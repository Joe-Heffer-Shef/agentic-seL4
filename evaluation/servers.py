"""The servers outside seL4 that the agent image reaches over TLS, for tests: the model's provider,
web sites and a mail server. They have certificates of their own, a made-up API key and a made-up
password.

The harness writes what the image needs to know of them into it (sandbox/tools/include/agentic/
private.h). A real key is never used, because an image that holds one is as secret as the key.
"""

from __future__ import annotations

import base64
import email
import email.policy
import functools
import json
import secrets
import ssl
import struct
import subprocess
import tempfile
import threading
import time
from pathlib import Path

# struct agentic_provider, agentic_trust and agentic_mail in private.h
TRUST = "II3072s"
PROVIDER = struct.Struct(f"<{TRUST}128s128s128s256s")
WEB = struct.Struct(f"<{TRUST}")
MAIL = struct.Struct(f"<{TRUST}128s128s128s128s")

MODEL_HOST, MAIL_HOST = "models.example", "mail.example"
HTTPS, SMTPS = 443, 465
PATH = "/v1/chat/completions"
MODEL = "test/model"
USER = "agent-account"
SENDER = "agent@office.example"
DAY = 24 * 3600
IMAGE_AGE = 90 * DAY  # the certificates are newer than the image, as after a renewal
MAX_BODY = 1 << 20


class BadRequest(ValueError):
    pass


def _openssl(directory: Path, *arguments: str) -> None:
    subprocess.run(["openssl", *arguments], cwd=directory, check=True, capture_output=True)


def _time(seconds: float) -> str:
    return time.strftime("%Y%m%d%H%M%SZ", time.gmtime(seconds))


class Identity:
    """An authority with a certificate for each server, and what the image has to know.

    `host` is a name to put in every certificate in place of the right one. `ends` says how many
    seconds from now they are no longer valid."""

    def __init__(self, host: str = "", ends: float = DAY, rsa: bool = False) -> None:
        self.host, self.ends = host, ends
        self.new_key = ["rsa:2048"] if rsa else ["ec", "-pkeyopt", "ec_paramgen_curve:P-256"]
        self.kept = tempfile.TemporaryDirectory(prefix="authority-")
        self.directory = Path(self.kept.name)
        self.lock = threading.Lock()
        self.contexts: dict[str, ssl.SSLContext] = {}
        self.key = "made-up-key-" + secrets.token_hex(16)
        self.password = "made-up-password-" + secrets.token_hex(16)
        self.written = int(time.time() - IMAGE_AGE)
        (self.directory / "root.ext").write_text(
            "basicConstraints=critical,CA:TRUE\nkeyUsage=critical,keyCertSign\n")
        self.root = self._root("root", "Test authority")
        self.other_root = self._root("other", "Another authority")

    def _request(self, name: str, subject: str) -> None:
        _openssl(self.directory, "req", "-newkey", *self.new_key, "-nodes", "-keyout", f"{name}.key",
                 "-out", f"{name}.csr", "-subj", f"/CN={subject}")

    def _root(self, name: str, subject: str) -> bytes:
        self._request(name, subject)
        _openssl(self.directory, "x509", "-req", "-in", f"{name}.csr", "-key", f"{name}.key",
                 "-out", f"{name}.pem", "-extfile", "root.ext", "-days", "3650")
        _openssl(self.directory, "x509", "-in", f"{name}.pem", "-outform", "DER", "-out", f"{name}.der")
        return (self.directory / f"{name}.der").read_bytes()

    def context(self, host: str) -> ssl.SSLContext:
        """For a server of this name."""
        name = self.host or host
        with self.lock:
            if name not in self.contexts:
                self.contexts[name] = self._certify(name)
            return self.contexts[name]

    def _certify(self, host: str) -> ssl.SSLContext:
        now = time.time()
        self._request("server", "server")
        (self.directory / "server.ext").write_text(f"subjectAltName=DNS:{host}\n")
        _openssl(self.directory, "x509", "-req", "-in", "server.csr", "-CA", "root.pem", "-CAkey", "root.key",
                 "-out", "server.pem", "-extfile", "server.ext",
                 "-not_before", _time(min(now, now + self.ends) - DAY), "-not_after", _time(now + self.ends))
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(self.directory / "server.pem", self.directory / "server.key")
        return context

    def settings(self) -> bytes:
        """The last three members of struct task_setup. web-fetch trusts two authorities."""

        def texts(*values: str) -> list[bytes]:
            return [value.encode() for value in values]

        both = self.other_root + self.root
        return (PROVIDER.pack(self.written, len(self.root), self.root, *texts(MODEL_HOST, PATH, MODEL, self.key))
                + WEB.pack(self.written, len(both), both)
                + MAIL.pack(self.written, len(self.root), self.root,
                            *texts(MAIL_HOST, USER, self.password, SENDER)))


@functools.cache
def identity() -> Identity:
    """The one that every run of this process uses, unless it needs another."""
    return Identity()


class Session:
    """One TLS connection, as the server. The caller moves the encrypted bytes."""

    def __init__(self, who: Identity, host: str) -> None:
        self.who, self.host = who, host
        self.incoming, self.outgoing = ssl.MemoryBIO(), ssl.MemoryBIO()
        self.tls = who.context(host).wrap_bio(self.incoming, self.outgoing, server_side=True)
        self.ready = False
        self.failed = ""  # why the client refused the connection
        self.received = b""

    def feed(self, data: bytes) -> str | None:
        """Returns the request when one is complete."""
        self.incoming.write(data)
        try:
            if not self.ready:
                self.tls.do_handshake()
                self.ready = True
                self.greet()
            while True:
                self.received += self.tls.read(65536)
        except ssl.SSLWantReadError:
            pass
        except ssl.SSLError as e:
            self.failed = str(e)
            return None
        return self.request() if self.ready else None

    def greet(self) -> None:
        """What the server says first."""

    def request(self) -> str | None:
        raise NotImplementedError

    def answer(self, text: str | None, chunked: bool = False) -> None:
        """`None` stands for a service that failed."""
        raise NotImplementedError

    def head(self) -> tuple[str, dict[str, str], bytes] | None:
        """The first line, the headers and the rest of an HTTP request."""
        head, separator, body = self.received.partition(b"\r\n\r\n")
        if not separator:
            return None
        first, *lines = head.decode("ascii").split("\r\n")
        headers = dict(line.split(": ", 1) for line in lines)
        if len(headers) != len(lines) or headers.get("Host") != self.host:
            raise BadRequest(f"not a request for {self.host}: {first!r}")
        return first, headers, body

    def reply(self, status: str, body: bytes, kind: str, chunked: bool) -> None:
        head = f"HTTP/1.1 {status}\r\nContent-Type: {kind}\r\n"
        if chunked:
            head += "Transfer-Encoding: chunked\r\n\r\n"
            pieces = [body[i:i + 1000] for i in range(0, len(body), 1000)]
            body = b"".join(b"%x\r\n%s\r\n" % (len(p), p) for p in pieces) + b"0\r\n\r\n"
        else:
            head += f"Content-Length: {len(body)}\r\n\r\n"
        self.tls.write(head.encode() + body)


class ModelSession(Session):
    def request(self) -> str | None:
        parts = self.head()
        if parts is None:
            return None
        first, headers, body = parts
        length = int(headers.get("Content-Length", "-1"))
        if not 0 <= length <= MAX_BODY:
            raise BadRequest("the request has no valid length")
        if len(body) < length:
            return None
        if len(body) > length:
            raise BadRequest("more bytes than the request says")
        if first != f"POST {PATH} HTTP/1.1":
            raise BadRequest(f"not a request for the model: {first!r}")
        if headers.get("Authorization") != f"Bearer {self.who.key}":
            raise BadRequest("the wrong key")
        content = json.loads(body)
        if content["model"] != MODEL or [m["role"] for m in content["messages"]] != ["user"]:
            raise BadRequest("not the expected body")
        self.received = b""
        return content["messages"][0]["content"]

    def answer(self, text: str | None, chunked: bool = False) -> None:
        # The other members are ones that an actual provider sends, some with a `content` too.
        body = json.dumps({
            "id": "gen-1", "content": "not this", "choices": [
                {"index": 0, "logprobs": None, "message": {
                    "role": "assistant", "refusal": None, "reasoning_details": [{"content": "nor this"}],
                    "content": text}, "finish_reason": "stop"},
                {"index": 1, "message": {"role": "assistant", "content": "a second choice"}}],
            "usage": {"total_tokens": 7, "cost": 0.5}}).encode()
        self.reply("200 OK" if text is not None else "502 Bad Gateway", body, "application/json", chunked)


class WebSession(Session):
    """Any web site. A request is given as its whole address."""

    def request(self) -> str | None:
        parts = self.head()
        if parts is None:
            return None
        first, headers, body = parts
        method, path, version = first.split(" ")
        if (method, version, body) != ("GET", "HTTP/1.1", b"") or not path.startswith("/") or len(headers) != 4:
            raise BadRequest(f"not a request for a page: {first!r}")
        self.received = b""
        return f"https://{self.host}{path}"

    def answer(self, text: str | None, chunked: bool = False) -> None:
        self.reply("200 OK" if text is not None else "404 Not Found", (text or "Nothing is here").encode(),
                   "text/html", chunked)


class MailSession(Session):
    """A mail server that takes one message (RFC 5321). It is given in the form that the email
    tool takes, and nothing is delivered."""

    def greet(self) -> None:
        self.recipient, self.in_message = "", False
        login = base64.b64encode(f"\0{USER}\0{self.who.password}".encode()).decode()
        self.steps = [("EHLO [127.0.0.1]", f"250-{MAIL_HOST}\r\n250-SIZE 100000\r\n250 AUTH PLAIN"),
                      (f"AUTH PLAIN {login}", "235 2.7.0 welcome"), (f"MAIL FROM:<{SENDER}>", "250 2.1.0 fine"),
                      ("RCPT TO:<", "250 2.1.5 fine"), ("DATA", "354 go on")]
        self.say(f"220 {MAIL_HOST} ready")

    def say(self, line: str) -> None:
        self.tls.write(line.encode() + b"\r\n")

    def request(self) -> str | None:
        while not self.in_message:
            line, separator, rest = self.received.partition(b"\r\n")
            if not separator:
                return None
            if rest:
                raise BadRequest("a command before the answer to the last one")
            self.received = b""
            self.command(line.decode("ascii"))
        text, separator, rest = self.received.partition(b"\r\n.\r\n")
        if not separator:
            return None
        if rest:
            raise BadRequest("something after the message")
        self.received = b""
        return self.read(text)

    def command(self, line: str) -> None:
        wanted, reply = self.steps.pop(0)
        if wanted.startswith("RCPT") and line.startswith(wanted) and line.endswith(">"):
            self.recipient = line[len(wanted):-1]
        elif line != wanted:
            raise BadRequest(f"the mail server wanted {wanted.split()[0]}")
        self.in_message = wanted == "DATA"
        self.say(reply)

    def read(self, text: bytes) -> str:
        if max(map(len, text.split(b"\r\n"))) > 78:
            raise BadRequest("a line of the message is too long")
        message = email.message_from_bytes(text, policy=email.policy.default)
        if message.defects or not text.startswith(f"From: <{SENDER}>\r\nTo: <{self.recipient}>\r\n".encode()):
            raise BadRequest("the message has the wrong headers")
        known = {"From", "To", "Subject", "MIME-Version", "Content-Type", "Content-Transfer-Encoding"}
        if not set(message.keys()) <= known or len(message.keys()) != len(set(message.keys())):
            raise BadRequest("the message has more headers than it should")
        subject = f"Subject: {message['Subject']}\n" if "Subject" in message else ""
        body = message.get_payload(decode=True).decode("utf-8", "replace")
        return f"To: {self.recipient}\n{subject}\n{body}"

    def answer(self, text: str | None, chunked: bool = False) -> None:
        self.say("250 2.0.0 taken" if text is not None else "554 5.7.1 refused")
