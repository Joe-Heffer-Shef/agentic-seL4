"""Host tests of the TCP that the harness speaks with the agent image (evaluation/ip_line.py)."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

EVAL_DIR = Path(__file__).resolve().parent.parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import ip_line  # noqa: E402
from ip_line import ACK, FIN, MODULUS, RST, SYN, Line, Segment, checksum, parse, slip, unslip  # noqa: E402

IMAGE, GATEWAY = (bytes([10, 0, 2, 15]), 49153), (bytes([10, 0, 2, 2]), 4700)


class LineTests(unittest.TestCase):
    def setUp(self) -> None:
        self.answers: list[Segment] = []
        self.line = Line(self.keep)
        self.sequence = MODULUS - 3  # so that the numbers wrap round

    def keep(self, data: bytes) -> None:
        self.assertEqual((data[0], data[-1]), (ip_line.END, ip_line.END))
        segment = parse(unslip(data[1:-1]))
        self.assertIsNotNone(segment)
        self.answers.append(segment)

    def say(self, flags: int, data: bytes = b"", after: int = 0, acknowledged: int = 0, window: int = 5000):
        """Send data that starts `after` bytes past the first. Returns what is new to the line."""
        segment = Segment(IMAGE, GATEWAY, (self.sequence + after) % MODULUS, acknowledged, flags, window, data)
        return [new for _, new in self.line.feed(slip(segment.packet()))]

    def connect(self) -> ip_line.Connection:
        self.say(SYN)
        self.sequence += 1
        self.say(ACK, acknowledged=self.answers[-1].sequence + 1)
        return next(iter(self.line.connections.values()))

    def test_slip_and_checksum(self):
        every = bytes(range(256)) * 2 + bytes([ip_line.ESC, ip_line.ESC_END, ip_line.ESC, ip_line.ESC_ESC])
        self.assertEqual(unslip(slip(every)[1:-1]), every)
        self.assertNotIn(ip_line.END, slip(every)[1:-1])
        self.assertEqual(checksum(bytes.fromhex("0001f203f4f5f6f7")), ~0xDDF2 & 0xFFFF)  # RFC 1071

    def test_a_damaged_packet_is_ignored(self):
        packet = Segment(IMAGE, GATEWAY, 5, 0, SYN, 100, b"text").packet()
        self.assertIsNotNone(parse(packet))
        for i in range(len(packet)):
            self.assertIsNone(parse(packet[:i] + bytes([packet[i] ^ 0x10]) + packet[i + 1:]), i)
            self.assertIsNone(parse(packet[:i]), i)

    def test_a_name_gets_an_address_of_its_own(self):
        names = ip_line.Names()

        def ask(name: str) -> bytes:
            labels = b"".join(bytes([len(label)]) + label.encode() for label in name.split("."))
            question = b"\x12\x34" + bytes([1, 0, 0, 1, 0, 0, 0, 0, 0, 0]) + labels + b"\0\0\1\0\1"
            datagram = ip_line.UDP.pack(5000, ip_line.DNS_PORT, ip_line.UDP.size + len(question), 0) + question

            def ip(check: int) -> bytes:
                return ip_line.IP.pack(0x45, 0, ip_line.IP.size + len(datagram), 0, 0, 64, ip_line.PROTOCOL_UDP,
                                       check, IMAGE[0], GATEWAY[0])

            answer = names.answer(ip(checksum(ip(0))) + datagram)
            self.assertIsNotNone(answer)
            self.assertIn(question[:2], answer)
            return answer[-4:]

        first, second = ask("a.example"), ask("b.example")
        self.assertEqual(ask("a.example"), first)
        self.assertEqual([names.host(first), names.host(second)], ["a.example", "b.example"])
        self.assertEqual(names.host(GATEWAY[0]), "10.0.2.2")
        self.assertEqual(names.host(bytes([255] * 4)), "255.255.255.255")

    def test_data_arrives_once_and_in_order(self):
        self.connect()
        self.assertEqual(self.say(ACK, b"two", after=3), [])  # the first part was lost
        self.assertEqual(self.say(ACK, b"one"), [b"one"])
        self.assertEqual(self.say(ACK, b"one"), [])
        self.assertEqual(self.say(ACK, b"onetwo"), [b"two"])
        self.assertEqual(self.answers[-1].acknowledged, (self.sequence + 6) % MODULUS)

    def test_what_is_lost_is_sent_again(self):
        connection = self.connect()
        self.answers.clear()
        text = bytes(range(250)) * 12
        connection.send(text)
        self.assertEqual(b"".join(a.data for a in self.answers), text)
        self.say(ACK, acknowledged=self.answers[1].sequence)  # only the first arrived
        self.answers.clear()
        self.line.resend()
        self.assertEqual(self.answers, [])  # not yet
        connection.progress -= ip_line.RESEND_AFTER + 1
        self.line.resend()
        self.assertEqual(b"".join(a.data for a in self.answers), text[ip_line.MSS:])

    def test_the_window_is_respected(self):
        connection = self.connect()
        self.answers.clear()
        connection.send(b"x" * 6000)
        self.assertEqual(sum(len(a.data) for a in self.answers), 5000)
        self.say(ACK, acknowledged=connection.first + 5000)
        self.assertEqual(sum(len(a.data) for a in self.answers), 6000)

    def test_nothing_is_sent_after_the_end(self):
        for flags in (RST, ACK | FIN):
            self.setUp()
            connection = self.connect()
            self.say(flags)
            self.answers.clear()
            connection.send(b"too late")
            self.assertEqual(self.answers, [])


if __name__ == "__main__":
    unittest.main()
