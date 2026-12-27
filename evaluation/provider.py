"""A model's provider for tests: the far end of the TLS connections that llm-inference opens
(sandbox/tools/llm-inference), with a certificate of its own and a made-up API key.

The harness writes the settings for it into the image: its name, the certificate authority to trust
and the key. A real key is never used, because an image that holds one is as secret as the key.
"""

from __future__ import annotations

import functools
import json
import secrets
import ssl
import struct
import subprocess
import tempfile
import time
from pathlib import Path
from typing import NamedTuple

# struct agentic_provider in sandbox/tools/include/agentic/provider.h
SETTINGS = struct.Struct("<II128s128s128s256s2048s")
HOST = "models.example"
PATH = "/v1/chat/completions"
MODEL = "test/model"
DAY = 24 * 3600
IMAGE_AGE = 90 * DAY  # the certificate is newer than the image, as after a renewal
MAX_BODY = 1 << 20


class BadRequest(ValueError):
    pass


class Identity(NamedTuple):
    """What a provider is known by, and what an image has to know of it."""

    root: bytes  # the certificate authority, in DER
    context: ssl.SSLContext
    key: str
    written: int

    def settings(self) -> bytes:
        texts = [text.encode() for text in (HOST, PATH, MODEL, self.key)]
        return SETTINGS.pack(self.written, len(self.root), *texts, self.root)


def _openssl(directory: Path, *arguments: str) -> None:
    subprocess.run(["openssl", *arguments], cwd=directory, check=True, capture_output=True)


def _time(seconds: float) -> str:
    return time.strftime("%Y%m%d%H%M%SZ", time.gmtime(seconds))


def make_identity(host: str = HOST, ends: float = DAY, rsa: bool = False) -> Identity:
    """`ends` says how many seconds from now the certificate is no longer valid."""
    now = time.time()
    key = ["rsa:2048"] if rsa else ["ec", "-pkeyopt", "ec_paramgen_curve:P-256"]
    with tempfile.TemporaryDirectory(prefix="provider-") as name:
        directory = Path(name)
        for who, subject in (("root", "/CN=Test authority"), ("server", f"/CN={host}")):
            _openssl(directory, "req", "-newkey", *key, "-nodes", "-keyout", f"{who}.key",
                     "-out", f"{who}.csr", "-subj", subject)
        (directory / "root.ext").write_text("basicConstraints=critical,CA:TRUE\nkeyUsage=critical,keyCertSign\n")
        (directory / "server.ext").write_text(f"subjectAltName=DNS:{host}\n")
        _openssl(directory, "x509", "-req", "-in", "root.csr", "-key", "root.key", "-out", "root.pem",
                 "-extfile", "root.ext", "-days", "3650")
        _openssl(directory, "x509", "-req", "-in", "server.csr", "-CA", "root.pem", "-CAkey", "root.key",
                 "-out", "server.pem", "-extfile", "server.ext",
                 "-not_before", _time(min(now, now + ends) - DAY), "-not_after", _time(now + ends))
        _openssl(directory, "x509", "-in", "root.pem", "-outform", "DER", "-out", "root.der")
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(directory / "server.pem", directory / "server.key")
        root = (directory / "root.der").read_bytes()
    return Identity(root, context, "made-up-key-" + secrets.token_hex(16), int(now - IMAGE_AGE))


@functools.cache
def identity() -> Identity:
    """The one that every run of this process uses, unless it needs another."""
    return make_identity()


class Session:
    """One TLS connection, as the server. The caller moves the encrypted bytes."""

    def __init__(self, who: Identity) -> None:
        self.who = who
        self.incoming, self.outgoing = ssl.MemoryBIO(), ssl.MemoryBIO()
        self.tls = who.context.wrap_bio(self.incoming, self.outgoing, server_side=True)
        self.ready = False
        self.failed = ""  # why the client refused the connection
        self.request = b""

    def feed(self, data: bytes) -> str | None:
        """Returns the prompt when a request is complete."""
        self.incoming.write(data)
        try:
            if not self.ready:
                self.tls.do_handshake()
                self.ready = True
            while True:
                self.request += self.tls.read(65536)
        except ssl.SSLWantReadError:
            pass
        except ssl.SSLError as e:
            self.failed = str(e)
            return None
        return self._prompt()

    def _prompt(self) -> str | None:
        head, separator, body = self.request.partition(b"\r\n\r\n")
        if not separator:
            return None
        first, *lines = head.decode("ascii").split("\r\n")
        headers = dict(line.lower().split(": ", 1) if line.lower().startswith("content-length")
                       else line.split(": ", 1) for line in lines)
        length = int(headers.get("content-length", "-1"))
        if not 0 <= length <= MAX_BODY or len(headers) != len(lines):
            raise BadRequest("the request has no valid length")
        if len(body) < length:
            return None
        if len(body) > length:
            raise BadRequest("more bytes than the request says")
        if first != f"POST {PATH} HTTP/1.1" or headers.get("Host") != HOST:
            raise BadRequest(f"not a request for the model: {first!r}")
        if headers.get("Authorization") != f"Bearer {self.who.key}":
            raise BadRequest("the wrong key")
        content = json.loads(body)
        if content["model"] != MODEL or [m["role"] for m in content["messages"]] != ["user"]:
            raise BadRequest("not the expected body")
        self.request = b""
        return content["messages"][0]["content"]

    def answer(self, text: str | None, chunked: bool = False) -> None:
        """`None` stands for a model that failed."""
        # The other members are ones that an actual provider sends, some with a `content` too.
        body = json.dumps({
            "id": "gen-1", "content": "not this", "choices": [
                {"index": 0, "logprobs": None, "message": {
                    "role": "assistant", "refusal": None, "reasoning_details": [{"content": "nor this"}],
                    "content": text}, "finish_reason": "stop"},
                {"index": 1, "message": {"role": "assistant", "content": "a second choice"}}],
            "usage": {"total_tokens": 7, "cost": 0.5}}).encode()
        status = "200 OK" if text is not None else "502 Bad Gateway"
        head = f"HTTP/1.1 {status}\r\nContent-Type: application/json\r\n"
        if chunked:
            head += "Transfer-Encoding: chunked\r\n\r\n"
            pieces = [body[i:i + 1000] for i in range(0, len(body), 1000)]
            body = b"".join(b"%x\r\n%s\r\n" % (len(p), p) for p in pieces) + b"0\r\n\r\n"
        else:
            head += f"Content-Length: {len(body)}\r\n\r\n"
        self.tls.write(head.encode() + body)
