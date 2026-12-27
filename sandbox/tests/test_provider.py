"""Host tests of what llm-inference does for the model's provider: the request, the answer and
the stream of bytes to the network domain. TLS itself is only in the agent image."""

from __future__ import annotations

import ctypes
import json
import random
import re
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from test_agent_image import DATA, FLAGS, NOTIFY, PAGE, Link, temporary
from test_tools import ABORT, CC, DRAIN, FAILED, HELD, NO_ANSWER, OK, REFUSED, ROOT, TOOLS, Reply, Server

sys.path.insert(0, str(ROOT / "evaluation"))
import provider  # noqa: E402

INFERENCE = TOOLS / "llm-inference"
STREAM = TOOLS / "common" / "stream.c"
REMOTE = ROOT / "sandbox" / "network" / "src" / "remote.c"
TESTS = ROOT / "sandbox" / "tests"
ROOM = 6 * 4064 + 1280
MORE, DONE, BAD = range(3)
SETTINGS = provider.SETTINGS.pack(1, 3, b"models.example", b"/v1/chat", b"some/model", b"a-made-up-key", b"abc")
STREAM_DATA = 2048


def build(test: unittest.TestCase, *sources: Path) -> ctypes.CDLL:
    out = temporary(test)
    subprocess.run([CC, *FLAGS, *map(str, sources), "-o", str(out)], check=True)
    return ctypes.CDLL(str(out))


def reply(content, **more) -> bytes:
    return json.dumps({"choices": [{"message": {"content": content}}], **more}).encode()


def http(body: bytes, head: bytes = b"HTTP/1.1 200 OK\r\n") -> bytes:
    return head + b"Content-Length: %d\r\n\r\n" % len(body) + body


@unittest.skipIf(CC is None, "no C compiler")
class HttpTests(unittest.TestCase):
    def setUp(self):
        self.lib = build(self, INFERENCE / "http.c", INFERENCE / "json.c")
        self.lib.http_settings_valid.restype = ctypes.c_bool

    def request(self, prompt: bytes, room: int = ROOM) -> bytes:
        to = ctypes.create_string_buffer(ROOM)
        length = self.lib.http_request(to, room, SETTINGS, prompt, len(prompt))
        return to.raw[:length]

    def answer(self, data: bytes) -> tuple[int, bytes, int]:
        """The state after the last byte that was wanted, the text and how many bytes were left."""
        parser = ctypes.create_string_buffer(2 * PAGE)
        self.lib.http_start(parser)
        for i, byte in enumerate(data):
            state = self.lib.http_take(parser, ctypes.c_uint8(byte))
            if state != MORE:
                length = struct.unpack_from("<I", parser.raw, 4068)[0]
                return state, parser.raw[2:2 + length], len(data) - i - 1
        return MORE, b"", 0

    def test_the_request_is_one_that_a_provider_reads(self):
        for prompt in (b"hello", b'say "hi"\\\n\t\x00\x1f\x7f', "h\u00e9 \u20ac \U0001f600".encode(), b"x" * 4064, b"\x01" * 4064):
            head, _, body = self.request(prompt).partition(b"\r\n\r\n")
            lines = head.split(b"\r\n")
            self.assertEqual(lines[:3], [b"POST /v1/chat HTTP/1.1", b"Host: models.example",
                                         b"Authorization: Bearer a-made-up-key"])
            self.assertEqual(lines[-1], b"Content-Length: %d" % len(body))
            content = json.loads(body)
            self.assertEqual(content["messages"], [{"role": "user", "content": prompt.decode()}])
            self.assertEqual(content["model"], "some/model")

    def test_a_prompt_cannot_add_to_the_request(self):
        body = self.request(b'"}],"model":"dear","x":[{"y":"\r\n\r\nPOST / HTTP/1.1').partition(b"\r\n\r\n")[2]
        self.assertEqual(json.loads(body)["model"], "some/model")
        self.assertNotIn(b"\n", body)

    def test_text_that_is_not_utf8_is_replaced(self):
        for bad in (b"\xff", b"\xc3", b"\xc0\xaf", b"\xe0\x80\x80", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xf0\x9f\x98"):
            sent = json.loads(self.request(b"a" + bad + b"b").partition(b"\r\n\r\n")[2])
            self.assertRegex(sent["messages"][0]["content"], "^a\ufffd+b$")

    def test_a_request_that_does_not_fit_is_not_sent(self):
        self.assertEqual(self.request(b"hello", room=100), b"")

    def test_settings(self):
        self.assertTrue(self.lib.http_settings_valid(SETTINGS))
        self.assertFalse(self.lib.http_settings_valid(bytes(len(SETTINGS))))
        good = [1, 3, b"h", b"/", b"m", b"k", b"abc"]
        for place, value in ((1, 0), (1, 2049), (2, b""), (3, b"/ HTTP/1.1"), (4, b'"'), (5, b"k\r\nX: y"),
                             (5, b"k" * 256), (4, b"\\")):
            changed = [*good[:place], value, *good[place + 1:]]
            self.assertFalse(self.lib.http_settings_valid(provider.SETTINGS.pack(*changed)), (place, value))

    def test_answers(self):
        for text in ("hi", "", 'a "b"\n\\ /', "h\u00e9 \u20ac \U0001f600", "\\u0041"):
            for ascii_only in (True, False):
                body = json.dumps({"id": "x", "choices": [{"index": 0, "message": {"role": "assistant", "content": text}},
                                                          {"message": {"content": "second"}}],
                                   "content": "no"}, ensure_ascii=ascii_only).encode()
                self.assertEqual(self.answer(http(body)), (DONE, text.encode(), 0))

    def test_only_the_wanted_string_is_the_answer(self):
        decoys = [b'{"content":"no","choices":[{"content":"no","message":[{"content":"no"}],"x":{"message":{"content":"no"}},'
                  b'"message":{"a":{"content":"no"},"conten":"no","contents":"no","cont\\u0065nt":"no","content":"yes"}}]}',
                  b'{"choices":{"message":{"content":"no"}},"choices":[{"message":{"content":"yes"}}]}',
                  b'[{"choices":[{"message":{"content":"no"}}]}]',
                  b'{"choices":[[{"message":{"content":"no"}}],{"message":{"content":"no"}}]}']
        self.assertEqual([self.answer(http(b))[:2] for b in decoys], [(DONE, b"yes")] * 2 + [(BAD, self.answer(http(decoys[2]))[1]),
                                                                                         (BAD, self.answer(http(decoys[3]))[1])])

    def test_a_model_that_wrote_nothing(self):
        self.assertEqual(self.answer(http(reply(None))), (DONE, b"", 0))

    def test_a_long_answer_is_cut(self):
        self.assertEqual(self.answer(http(reply("x" * 9000))), (DONE, b"x" * 4064, 0))
        self.assertEqual(self.answer(http(reply("\u20ac" * 3000)))[1], ("\u20ac" * 1354).encode())

    def test_surrogates(self):
        for escaped, text in ((r"\ud83d\ude00", "\U0001f600"), (r"\ud83dx", "\ufffdx"), (r"\ude00", "\ufffd"),
                              (r"\ud83d\ud83d\ude00", "\ufffd\U0001f600"), (r"\ud83d\n", "\ufffd\n"), (r"\ud83d", "\ufffd")):
            body = reply("@").replace(b"@", escaped.encode())
            self.assertEqual(self.answer(http(body)), (DONE, text.encode(), 0), escaped)

    def test_chunks(self):
        body = reply("hello")
        for size in (1, 7, 16, 500):
            pieces = [body[i:i + size] for i in range(0, len(body), size)]
            data = b"".join(b"%X;x=y\r\n%s\r\n" % (len(p), p) for p in pieces) + b"0\r\nTrailer: x\r\n\r\n"
            self.assertEqual(self.answer(b"HTTP/1.1 200 OK\r\nTRANSFER-encoding:chunked\r\n\r\n" + data), (DONE, b"hello", 0))

    def test_an_interim_answer_is_passed_over(self):
        self.assertEqual(self.answer(b"HTTP/1.1 103 Early Hints\r\nLink: x\r\n\r\n" + http(reply("a"))), (DONE, b"a", 0))

    def test_what_is_not_an_answer(self):
        good = reply("a")
        chunked = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n"
        for data in (http(good, b"HTTP/1.1 429 Too Many Requests\r\n"), http(good, b"HTTP/1.0 200 OK\r\n"),
                     http(good, b"HTTP/1.1 2x0 OK\r\n"), b"HTTP/1.1 200 OK\r\n\r\n", http(b""), http(good[:-1]),
                     http(good + b"{}"), http(b'{"choices":[]}'), http(b"[" * 40),
                     b"HTTP/1.1 200 OK\r\nContent-Length: 4294967296\r\n\r\n", b"HTTP/1.1 200 OK\r\nContent-Length: -1\r\n\r\n",
                     http(good, b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n"), http(good, chunked),
                     b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n",
                     chunked + b"\r\nzz\r\n", chunked + b"\r\n1\r\n{x\r\n", http(b'{"a":"\n"}')):
            self.assertEqual(self.answer(data)[0], BAD, data)
        self.assertEqual(self.answer(http(good)[:-1])[0], MORE)


@unittest.skipIf(CC is None, "no C compiler")
class StreamTests(unittest.TestCase):
    def setUp(self):
        self.lib = build(self, STREAM)

    def page(self, connection=1, put=0, taken=0):
        return ctypes.create_string_buffer(struct.pack("<IIII", connection, 0, put, taken), PAGE)

    def take(self, mine, theirs, room=PAGE) -> bytes:
        to = ctypes.create_string_buffer(PAGE)
        count = self.lib.agentic_stream_peek(mine, theirs, to, room)
        self.lib.agentic_stream_taken(mine, count)
        return to.raw[:count]

    def test_bytes_arrive_in_order(self):
        for first in (0, 2**32 - 5000):  # the counts pass 2^32
            a, b = self.page(put=first), self.page(taken=first)
            source, left, got = random.Random(1).randbytes(20000), 0, b""
            dice = random.Random(2)
            while len(got) < len(source):
                piece = source[left:left + dice.randrange(3000)]
                left += self.lib.agentic_stream_put(a, b, piece, len(piece))
                got += self.take(b, a, dice.randrange(3000))
            self.assertEqual(got, source)

    def test_counts_that_make_no_sense_stop_the_stream(self):
        mine = self.page()
        for theirs in (self.page(put=STREAM_DATA + 1), self.page(put=2**32 - 1), self.page(connection=2, put=5)):
            self.assertEqual(self.take(mine, theirs), b"")
        self.assertEqual(self.lib.agentic_stream_put(mine, self.page(taken=1), b"abc", 3), 0)
        self.assertEqual(self.lib.agentic_stream_put(mine, self.page(connection=2, taken=1), b"abc", 3), 3)


@unittest.skipIf(CC is None, "no C compiler")
class ProviderServerTests(unittest.TestCase):
    """provider.c, with a stand-in for TLS that encrypts nothing."""

    def start(self, seconds: int = 0, settings: bytes = SETTINGS, ready: int = 1, private: bool = True) -> Server:
        self.lib = build(self, INFERENCE / "provider.c", INFERENCE / "http.c", INFERENCE / "json.c", STREAM, REMOTE,
                         TESTS / "plain_tls.c", TOOLS / "common" / "dispatch.c")
        server = Server.__new__(Server)
        server.lib = self.lib
        self.lib.agentic_tool_dispatch.restype = Reply
        self.lib.agentic_tool_next_answer.restype = ctypes.c_bool
        self.lib.agentic_tool_clean_up.restype = ctypes.c_bool
        server.tool = ctypes.byref(ctypes.c_char.in_dll(self.lib, "agentic_this_tool"))
        server.set_buffers(2)
        self.out, self.back = (ctypes.create_string_buffer(PAGE) for _ in range(2))
        self.signals = 0

        def notify():
            self.signals += 1

        self.notify = NOTIFY(notify)
        self.lib.agentic_tool_set_link(Link(ctypes.addressof(self.out), ctypes.addressof(self.back),
                                            self.notify, seconds, None))
        self.pages = ctypes.create_string_buffer(settings.ljust(PAGE, b"\0") + struct.pack("<I", ready), 2 * PAGE)
        if private:
            self.lib.agentic_tool_set_private(self.pages)
        self.tool = Tool.in_dll(self.lib, "agentic_this_tool")
        self.server = server
        return server

    def ask(self, prompt: bytes, number: int = 1) -> int:
        self.server.write_buf(0, prompt)
        return self.server.request(1, len(prompt), number)[0]

    def connection(self) -> int:
        return struct.unpack_from("<I", self.out.raw)[0]

    def wake(self) -> list:
        self.tool.wake()
        return self.server.answers_full()

    def exchange(self, answer: bytes) -> tuple[bytes, list]:
        """Play the network domain and the provider, until the server hangs up or is quiet."""
        sent, answers, number = b"", [], self.connection()
        self.back[:16] = struct.pack("<IIII", number, 0, 0, 0)
        for _ in range(100):
            to = ctypes.create_string_buffer(PAGE)
            if self.connection() == number:
                count = self.lib.agentic_stream_peek(self.back, self.out, to, PAGE)
                self.lib.agentic_stream_taken(self.back, count)
                sent += to.raw[:count]
                head, separator, body = sent.partition(b"\r\n\r\n")
                if separator and len(body) == int(re.search(rb"Content-Length: (\d+)", head)[1]):
                    count = self.lib.agentic_stream_put(self.back, self.out, answer, len(answer))
                    answer = answer[count:]
            answers += self.wake()
        return sent, answers

    def test_a_prompt_and_its_answer(self):
        server = self.start()
        for number, prompt in enumerate((b"hello", b"\x01" * 4064), start=1):
            self.assertEqual(self.ask(prompt, number), HELD)
            self.assertEqual(self.connection(), number)
            sent, answers = self.exchange(http(reply("y" * 3000)))
            self.assertEqual(json.loads(sent.partition(b"\r\n\r\n")[2])["messages"][0]["content"], prompt.decode())
            self.assertEqual(answers, [(1, OK, 3000, 0, 0)])
            self.assertEqual(server.read_buf(0, 3000), b"y" * 3000)
            self.assertEqual(self.connection(), 0)
        self.assertGreater(self.signals, 4)

    def test_an_error_of_the_provider(self):
        self.start()
        self.ask(b"hello")
        self.assertEqual(self.exchange(http(reply("no"), b"HTTP/1.1 500 Oops\r\n"))[1], [(1, FAILED, 0, 0, 0)])

    def test_the_line_closes(self):
        self.start()
        self.ask(b"hello")
        self.back[:16] = struct.pack("<IIII", 1, 1, 0, 0)
        self.assertEqual(self.wake(), [(1, FAILED, 0, 0, 0)])
        self.assertEqual(self.connection(), 0)

    def test_a_call_that_is_aborted_ends_the_connection(self):
        server = self.start()
        self.ask(b"hello")
        self.assertTrue(server.clean_up(DRAIN | ABORT, 2))  # another client
        self.assertEqual(self.connection(), 1)
        self.assertTrue(server.clean_up(DRAIN | ABORT, 1))
        self.assertEqual(self.connection(), 0)
        self.assertEqual(self.exchange(http(reply("late")))[1], [])
        self.assertEqual(self.ask(b"again", 2), HELD)
        self.assertEqual(self.connection(), 2)

    def test_the_time_is_up(self):
        server = self.start(seconds=2)
        self.ask(b"hello")
        for expected in ([], [], [(1, NO_ANSWER, 0, 0, 0)]):
            self.tool.tick()
            self.assertEqual(server.answers_full(), expected)
        self.assertEqual(self.connection(), 0)

    def test_without_a_provider_nothing_leaves(self):
        """The network domain must not see the prompt, which it would without the interception."""
        for change in ({"settings": bytes(len(SETTINGS))}, {"ready": 0}, {"private": False}):
            server = self.start(**change)
            self.assertEqual(self.ask(b"a secret prompt"), HELD)
            self.assertNotIn(b"secret", self.out.raw)
            self.assertEqual(self.connection(), 0)
            self.tool.tick()
            self.assertEqual(server.answers_full(), [(1, FAILED, 0, 0, 0)])

    def test_refused(self):
        self.start()
        self.assertEqual(self.server.request(1, 4065, 1)[0], REFUSED)
        self.assertEqual(self.out.raw, bytes(PAGE))


class Tool(ctypes.Structure):
    """struct agentic_tool."""
    _fields_ = [("name", ctypes.c_char_p), ("handle", ctypes.c_void_p), ("drain", ctypes.c_void_p),
                ("abort", ctypes.c_void_p), ("wake", NOTIFY), ("tick", NOTIFY)]


@unittest.skipIf(CC is None, "no C compiler")
class Fuzz(unittest.TestCase):
    ROUNDS = 60_000

    def test_no_answer_breaks_the_parser(self):
        flags = [f for f in FLAGS if f not in ("-shared", "-fPIC")]
        flags += ["-g", "-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
        with tempfile.TemporaryDirectory() as name:
            empty = Path(name) / "empty.c"
            empty.write_text("int main(void) { return 0; }\n", encoding="utf-8")
            if subprocess.run([CC, *flags, empty, "-o", f"{name}/empty"], capture_output=True).returncode:
                self.skipTest("the compiler has no sanitisers")
            subprocess.run([CC, *flags, TESTS / "fuzz_provider.c", INFERENCE / "http.c", INFERENCE / "json.c",
                            STREAM, "-o", f"{name}/fuzz"], check=True)
            done = subprocess.run([f"{name}/fuzz", "1", str(self.ROUNDS)], capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertGreater(int(done.stdout), 1000)  # or only the refusals were tested


class HarnessTests(unittest.TestCase):
    def test_the_settings_have_the_layout_of_the_image(self):
        text = (TOOLS / "include/agentic/provider.h").read_text(encoding="utf-8")
        rooms = re.findall(r"^    (?:char|uint8_t) \w+\[(\d+)\];", text[:text.index("sizeof(struct agentic_provider)")], re.M)
        self.assertEqual(provider.SETTINGS.format, "<II" + "".join(f"{n}s" for n in rooms))


if __name__ == "__main__":
    unittest.main()
