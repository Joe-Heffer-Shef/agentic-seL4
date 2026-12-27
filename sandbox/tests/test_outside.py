"""Host tests of what the networked tools do for the servers outside: the requests, the answers and
the stream of bytes to the network domain. TLS itself is only in the agent image."""

from __future__ import annotations

import base64
import ctypes
import email
import email.policy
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
import servers  # noqa: E402

INFERENCE, WEB, EMAIL, TLS = (TOOLS / name for name in ("llm-inference", "web-fetch", "email", "tls"))
STREAM = TOOLS / "common" / "stream.c"
REMOTE = ROOT / "sandbox" / "network" / "src" / "remote.c"
TESTS = ROOT / "sandbox" / "tests"
ROOM = 6 * 4064 + 1280
MORE, DONE, OTHER, BAD = range(4)
SETTINGS = servers.PROVIDER.pack(1, 3, b"abc", b"models.example", b"/v1/chat", b"some/model", b"a-made-up-key")
MAIL_SETTINGS = servers.MAIL.pack(1, 3, b"abc", b"mail.example", b"some-user", b"a-made-up-password", b"agent@office.example")
STREAM_DATA = 2048
TAKE_BODY = ctypes.CFUNCTYPE(ctypes.c_bool, ctypes.c_uint8)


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
        self.lib = build(self, INFERENCE / "request.c", INFERENCE / "json.c", TLS / "http.c", TLS / "writer.c")
        for name in ("request_settings_valid", "json_take", "json_done"):
            getattr(self.lib, name).restype = ctypes.c_bool

    def request(self, prompt: bytes, room: int = ROOM) -> bytes:
        to = ctypes.create_string_buffer(ROOM)
        length = self.lib.request_write(to, room, SETTINGS, prompt, len(prompt))
        return to.raw[:length]

    def answer(self, data: bytes) -> tuple[int, bytes, int]:
        """The state after the last byte that was wanted, the text and how many bytes were left."""
        parser, found = ctypes.create_string_buffer(256), ctypes.create_string_buffer(2 * PAGE)
        take_body = TAKE_BODY(lambda byte: self.lib.json_take(found, ctypes.c_uint8(byte)))
        self.lib.json_start(found)
        self.lib.http_start(parser, take_body)
        for i, byte in enumerate(data):
            state = self.lib.http_take(parser, ctypes.c_uint8(byte))
            if state != MORE:
                length = struct.unpack_from("<I", found.raw, 4068)[0]
                if state == DONE and not self.lib.json_done(found):
                    state = BAD
                return state, found.raw[2:2 + length], len(data) - i - 1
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
        self.assertTrue(self.lib.request_settings_valid(SETTINGS))
        self.assertFalse(self.lib.request_settings_valid(bytes(len(SETTINGS))))
        good = [1, 3, b"abc", b"h", b"/", b"m", b"k"]
        for place, value in ((3, b""), (4, b"/ HTTP/1.1"), (5, b'"'), (6, b"k\r\nX: y"), (6, b"k" * 256),
                             (5, b"\\")):
            changed = [*good[:place], value, *good[place + 1:]]
            self.assertFalse(self.lib.request_settings_valid(servers.PROVIDER.pack(*changed)), (place, value))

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
        self.assertEqual(self.answer(http(good, b"HTTP/1.1 429 Too Many Requests\r\n"))[0], OTHER)
        for data in (http(good, b"HTTP/1.0 200 OK\r\n"),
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


class ServerTests(unittest.TestCase):
    """A tool of the agent image, with a stand-in for TLS that encrypts nothing."""

    SOURCES: tuple[Path, ...] = ()
    SETTINGS = SETTINGS

    def start(self, seconds: int = 0, settings: bytes | None = None, ready: int = 1, private: bool = True,
              allowed: bytes | None = None) -> Server:
        settings = self.SETTINGS if settings is None else settings
        self.lib = build(self, *self.SOURCES, TLS / "outside.c", TLS / "writer.c", STREAM, REMOTE,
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
                                            self.notify, seconds, allowed))
        self.pages = ctypes.create_string_buffer(settings.ljust(PAGE, b"\0") + struct.pack("<I", ready), 2 * PAGE)
        if private:
            self.lib.agentic_tool_set_private(self.pages)
        self.tool = Tool.in_dll(self.lib, "agentic_this_tool")
        self.server = server
        return server

    def ask(self, request: bytes, number: int = 1) -> int:
        self.server.write_buf(0, request)
        return self.server.request(1, len(request), number)[0]

    def connection(self) -> int:
        return struct.unpack_from("<I", self.out.raw)[0]

    def place(self) -> tuple[bytes, int]:
        """The host and the port that the server asks the network domain for."""
        return self.out[20:276].split(b"\0")[0], struct.unpack_from("<I", self.out.raw, 16)[0]

    def wake(self) -> list:
        self.tool.wake()
        return self.server.answers_full()

    def talk(self, answer, rounds: int = 100) -> tuple[bytes, list]:
        """Play the network domain and the server outside, until the tool hangs up or is quiet.
        `answer` gets everything that was sent, and returns what to send next."""
        sent, left, answers, number = b"", b"", [], self.connection()
        self.back[:16] = struct.pack("<IIII", number, 0, 0, 0)
        for _ in range(rounds):
            to = ctypes.create_string_buffer(PAGE)
            if self.connection() == number:
                count = self.lib.agentic_stream_peek(self.back, self.out, to, PAGE)
                self.lib.agentic_stream_taken(self.back, count)
                sent += to.raw[:count]
                left += answer(sent)
                left = left[self.lib.agentic_stream_put(self.back, self.out, left, len(left)):]
            answers += self.wake()
        return sent, answers

    def exchange(self, answer: bytes) -> tuple[bytes, list]:
        """One HTTP request and its answer."""
        waiting = [answer]

        def reply_once(sent: bytes) -> bytes:
            head, separator, body = sent.partition(b"\r\n\r\n")
            length = re.search(rb"Content-Length: (\d+)", head)
            complete = separator and len(body) == (int(length[1]) if length else 0)
            return waiting.pop() if complete and waiting else b""

        return self.talk(reply_once)


@unittest.skipIf(CC is None, "no C compiler")
class ProviderTests(ServerTests):
    SOURCES = (INFERENCE / "provider.c", INFERENCE / "request.c", INFERENCE / "json.c", TLS / "http.c")

    def test_a_prompt_and_its_answer(self):
        server = self.start()
        for number, prompt in enumerate((b"hello", b"\x01" * 4064), start=1):
            self.assertEqual(self.ask(prompt, number), HELD)
            self.assertEqual(self.connection(), number)
            self.assertEqual(self.place(), (b"models.example", 443))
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


@unittest.skipIf(CC is None, "no C compiler")
class WebTests(ServerTests):
    SOURCES = (WEB / "fetch.c", WEB / "address.c", TLS / "http.c")
    SETTINGS = servers.WEB.pack(1, 3, b"abc")

    def test_a_page(self):
        server = self.start()
        for number, (address, place, path, host) in enumerate((
                (b"https://a.example/x?y=1&z=#part", (b"a.example", 443), b"/x?y=1&z=", b"a.example"),
                (b"https://a.example", (b"a.example", 443), b"/", b"a.example"),
                (b"https://a-b.example:8443/", (b"a-b.example", 8443), b"/", b"a-b.example:8443")), start=1):
            self.assertEqual(self.ask(address, number), HELD)
            self.assertEqual(self.place(), place)
            sent, answers = self.exchange(http(b"<p>hello"))
            self.assertEqual(sent.split(b"\r\n")[:2], [b"GET " + path + b" HTTP/1.1", b"Host: " + host])
            self.assertEqual(answers, [(1, OK, 8, 0, 0)])
            self.assertEqual(server.read_buf(0, 8), b"<p>hello")

    def test_a_long_page_is_cut(self):
        server = self.start()
        self.ask(b"https://a.example/")
        self.assertEqual(self.exchange(http(b"x" * 100_000))[1], [(1, OK, 4064, 0, 0)])
        self.assertEqual(server.read_buf(0, 4064), b"x" * 4064)
        self.assertEqual(self.connection(), 0)

    def test_the_client_learns_another_status(self):
        server = self.start()
        for number, status in enumerate((b"404 Not Found", b"301 Moved Permanently"), start=1):
            self.ask(b"https://a.example/", number)
            self.assertEqual(self.exchange(http(b"no", b"HTTP/1.1 " + status + b"\r\n"))[1], [(1, OK, 15, 0, 0)])
            self.assertEqual(server.read_buf(0, 15), b"HTTP status " + status[:3])

    def test_what_is_not_an_answer(self):
        self.start()
        self.ask(b"https://a.example/")
        self.assertEqual(self.exchange(b"220 mail ready\r\n")[1], [(1, FAILED, 0, 0, 0)])

    def test_what_is_not_an_address_is_refused(self):
        self.start()
        for number, address in enumerate((
                b"http://a.example/", b"https:/", b"https://", b"https:///x", b"https://me@a.example/",
                b"https://a.example\\@b.example/", b"https://A.example/", b"https://a.example:/", b"https://a.example:0/",
                b"https://a.example:65536/", b"https://a.example:44x/", b"https://a.example?x", b"https://a.example/ x",
                b"https://a.example/\r\nX: y", b"https://a.example/\xe9", b"https://" + b"a" * 256 + b"/",
                b"https://a.example/" + b"x" * 512), start=1):
            self.assertEqual(self.ask(address, number), REFUSED, address)
        self.assertEqual(self.connection(), 0)

    def test_the_policy_still_holds(self):
        self.start(allowed=b"https://a.example/")
        for number, address in enumerate((b"https://b.example/", b"https://a.example:444/", b"https://a.example"), start=1):
            self.assertEqual(self.ask(address, number), REFUSED)
        self.assertEqual(self.ask(b"https://a.example/x", 9), HELD)


@unittest.skipIf(CC is None, "no C compiler")
class MailTests(ServerTests):
    SOURCES = (EMAIL / "smtp.c", EMAIL / "message.c")
    SETTINGS = MAIL_SETTINGS
    LOGIN = base64.b64encode(b"\0some-user\0a-made-up-password")
    GREETING = b"220 mail.example ready\r\n"
    STEPS = ((b"EHLO [127.0.0.1]", b"250-mail.example\r\n250-SIZE 9\r\n250 AUTH PLAIN\r\n"),
             (b"AUTH PLAIN " + LOGIN, b"235 welcome\r\n"), (b"MAIL FROM:<agent@office.example>", b"250 ok\r\n"),
             (b"RCPT TO:<sam@office.example>", b"250 ok\r\n"), (b"DATA", b"354 go on\r\n"))

    def converse(self, message: bytes, last: bytes = b"250 taken\r\n", steps=STEPS, number: int = 1) -> tuple[bytes, list]:
        """Returns the message as the mail server gets it, and what the client is told."""
        self.assertEqual(self.ask(message, number), HELD)
        self.assertEqual(self.place(), (b"mail.example", 465))
        left, said = [*steps], [self.GREETING]

        def answer(sent: bytes) -> bytes:
            if said:
                return said.pop()
            commands = b"".join(command + b"\r\n" for command, _ in steps[:len(steps) - len(left) + 1])
            if left and sent == commands:
                return left.pop(0)[1]
            if not left and sent.endswith(b"\r\n.\r\n") and last not in done:
                done.append(last)
                return last
            return b""

        done: list[bytes] = []
        sent, answers = self.talk(answer)
        return sent.partition(b"DATA\r\n")[2], answers

    def test_a_message(self):
        self.start()
        subject = "Caf\u00e9 hours, " + "\u20ac" * 100
        body = "Sunday: 11:15\n.\n\nh\u00e9\n" + "x" * 2000
        sent, answers = self.converse(f"To: sam@office.example\nSubject: {subject}\n\n{body}".encode())
        self.assertEqual(answers, [(1, OK, 0, 0, 0)])
        self.assertLessEqual(max(map(len, sent.split(b"\r\n"))), 76)
        read = email.message_from_bytes(sent.removesuffix(b".\r\n"), policy=email.policy.default)
        self.assertEqual((read["Subject"], read["From"], read["To"]), (subject, "agent@office.example", "sam@office.example"))
        self.assertEqual(read.get_payload(decode=True).decode(), body)

    def test_every_length_fits(self):
        server = self.start()
        for number, (subject, body) in enumerate(((0, 1), (0, 4064 - 24), (4000, 28), (2000, 2028), (45, 57), (46, 58)), start=1):
            head = b"To: sam@office.example\n" + (b"Subject: " + b"s" * subject + b"\n" if subject else b"") + b"\n"
            sent, answers = self.converse((head + b"b" * body)[:4064], number=number)
            self.assertEqual(answers, [(1, OK, 0, 0, 0)], (subject, body))
            self.assertTrue(sent)
        self.assertEqual(server.answers_full(), [])

    def test_a_server_that_refuses(self):
        self.start()
        message = b"To: sam@office.example\n\nhi"
        for number in range(1, 6):
            steps = [*self.STEPS]
            steps[number - 1] = (steps[number - 1][0], b"550 no\r\n")
            self.assertEqual(self.converse(message, steps=steps, number=number), (b"", [(1, FAILED, 0, 0, 0)]))
        self.assertEqual(self.converse(message, last=b"554 no\r\n", number=9)[1], [(1, FAILED, 0, 0, 0)])

    def test_a_message_that_may_have_been_taken(self):
        self.start()
        self.converse(b"To: sam@office.example\n\nhi", last=b"25")
        self.back[4:8] = struct.pack("<I", 1)  # the line closes in the middle of the answer
        self.assertEqual(self.wake(), [(1, NO_ANSWER, 0, 0, 0)])

    def test_an_answer_before_its_question(self):
        self.start()
        steps = [(self.STEPS[0][0], self.STEPS[0][1] + b"235 welcome\r\n"), *self.STEPS[1:]]
        self.assertEqual(self.converse(b"To: sam@office.example\n\nhi", steps=steps), (b"", [(1, FAILED, 0, 0, 0)]))

    def test_without_an_account_nothing_leaves(self):
        for settings in (bytes(4096), servers.MAIL.pack(1, 3, b"abc", b"mail.example", b"u", b"p w", b"a@b"),
                         servers.MAIL.pack(1, 0, b"", b"mail.example", b"u", b"p", b"a@b")):
            server = self.start(settings=settings)
            self.assertEqual(self.ask(b"To: sam@office.example\n\na secret"), HELD)
            self.assertNotIn(b"secret", self.out.raw)
            self.tool.tick()
            self.assertEqual(server.answers_full(), [(1, FAILED, 0, 0, 0)])

    def test_random_answers(self):
        self.start()
        dice = random.Random(3)
        parts = (b"220 a\r\n", b"250 a\r\n", b"250-", b"235 ", b"354\r\n", b"\n", b"\xff", b"2", b"550 x\r\n")
        for number in range(1, 200):
            self.ask(b"To: sam@office.example\n\nhi", number)
            _, answers = self.talk(lambda _: b"".join(dice.choices(parts, k=2)), rounds=60)
            if not answers:
                self.assertTrue(self.server.clean_up(DRAIN | ABORT, 1))
            else:
                self.assertIn(answers[0][1], (OK, FAILED, NO_ANSWER))
            self.assertEqual(self.connection(), 0)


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
            subprocess.run([CC, *flags, TESTS / "fuzz_outside.c", INFERENCE / "request.c", INFERENCE / "json.c",
                            TLS / "http.c", TLS / "writer.c", WEB / "address.c", EMAIL / "message.c", STREAM, "-o", f"{name}/fuzz"], check=True)
            done = subprocess.run([f"{name}/fuzz", "1", str(self.ROUNDS)], capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertGreater(int(done.stdout), 1000)  # or only the refusals were tested


class HarnessTests(unittest.TestCase):
    def test_the_settings_have_the_layout_of_the_image(self):
        text = (TOOLS / "include/agentic/private.h").read_text(encoding="utf-8")
        structs = dict(re.findall(r"^struct (agentic_\w+) \{(.*?)^\};", text, re.M | re.S))
        rooms = {name: "".join(f"{n}s" for n in re.findall(r"^    (?:char|uint8_t) \w+\[(\d+)\];", body, re.M))
                 for name, body in structs.items()}
        trust = "<II" + rooms["agentic_trust"]
        self.assertEqual(servers.WEB.format, trust)
        self.assertEqual(servers.PROVIDER.format, trust + rooms["agentic_provider"])
        self.assertEqual(servers.MAIL.format, trust + rooms["agentic_mail"])


if __name__ == "__main__":
    unittest.main()
