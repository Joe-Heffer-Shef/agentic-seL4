"""The far end of a serial line that carries IP packets (SLIP, RFC 1055), with just enough
TCP to accept the connections that the network domain opens (sandbox/network/src/relay.c), and just
enough DNS to give every name an address.

It runs in this process and needs no network interface or privilege, so the tests can use it
in a container and in CI. It is test equipment: it accepts data only in order, and sends
whatever is not acknowledged again after a second.
"""

from __future__ import annotations

import struct
import time
from collections.abc import Callable
from typing import NamedTuple

END, ESC, ESC_END, ESC_ESC = 0xC0, 0xDB, 0xDC, 0xDD
FIN, SYN, RST, PSH, ACK = 1, 2, 4, 8, 16
IP = struct.Struct("!BBHHHBBH4s4s")
TCP = struct.Struct("!HHIIBBHHH")
UDP = struct.Struct("!HHHH")
PROTOCOL_TCP, PROTOCOL_UDP = 6, 17
DNS_PORT = 53
FIRST_ADDRESS = 0xC6336401  # 198.51.100.1, one for documentation
MTU = 1500
MSS = MTU - IP.size - TCP.size
WINDOW = 0xFFFF
RESEND_AFTER = 1.0  # seconds
MODULUS = 1 << 32


def slip(packet: bytes) -> bytes:
    escaped = packet.replace(bytes([ESC]), bytes([ESC, ESC_ESC])).replace(bytes([END]), bytes([ESC, ESC_END]))
    return bytes([END]) + escaped + bytes([END])


def unslip(data: bytes) -> bytes:
    return data.replace(bytes([ESC, ESC_END]), bytes([END])).replace(bytes([ESC, ESC_ESC]), bytes([ESC]))


def checksum(data: bytes) -> int:
    """The Internet checksum. 0 for data that includes its own correct checksum."""
    data += b"\0" * (len(data) % 2)
    total = sum(struct.unpack(f"!{len(data) // 2}H", data))
    while total >> 16:
        total = (total & 0xFFFF) + (total >> 16)
    return ~total & 0xFFFF


class Segment(NamedTuple):
    source: tuple[bytes, int]
    destination: tuple[bytes, int]
    sequence: int
    acknowledged: int
    flags: int
    window: int
    data: bytes = b""
    options: bytes = b""

    def packet(self) -> bytes:
        def tcp(check: int) -> bytes:
            return TCP.pack(self.source[1], self.destination[1], self.sequence, self.acknowledged,
                            (TCP.size + len(self.options)) // 4 << 4, self.flags, self.window, check, 0,
                            ) + self.options + self.data

        def ip(check: int) -> bytes:
            return IP.pack(0x45, 0, IP.size + len(tcp(0)), 0, 0, 64, PROTOCOL_TCP, check,
                           self.source[0], self.destination[0])

        pseudo = struct.pack("!4s4sHH", self.source[0], self.destination[0], PROTOCOL_TCP, len(tcp(0)))
        return ip(checksum(ip(0))) + tcp(checksum(pseudo + tcp(0)))


def parse(packet: bytes) -> Segment | None:
    """None if this is not a whole TCP segment with correct checksums."""
    if len(packet) < IP.size + TCP.size:
        return None
    version, _, length, _, fragment, _, protocol, _, source, destination = IP.unpack_from(packet)
    start = (version & 15) * 4
    if (version >> 4 != 4 or start < IP.size or length > len(packet) or length < start + TCP.size
            or fragment & 0x3FFF or protocol != PROTOCOL_TCP or checksum(packet[:start])):
        return None
    tcp = packet[start:length]
    if checksum(struct.pack("!4s4sHH", source, destination, protocol, len(tcp)) + tcp):
        return None
    sport, dport, sequence, acknowledged, offset, flags, window, _, _ = TCP.unpack_from(tcp)
    data = (offset >> 4) * 4
    if not TCP.size <= data <= len(tcp):
        return None
    return Segment((source, sport), (destination, dport), sequence, acknowledged, flags, window,
                   tcp[data:], tcp[TCP.size:data])


def _question(packet: bytes) -> tuple[bytes, str] | None:
    """The UDP datagram of a look-up of one name, and the name. None if this is not one."""
    if len(packet) < IP.size + UDP.size + 12 or packet[0] != 0x45 or packet[9] != PROTOCOL_UDP:
        return None
    datagram = packet[IP.size:]
    if checksum(packet[:IP.size]) or UDP.unpack_from(datagram)[1] != DNS_PORT:
        return None
    labels, at = [], UDP.size + 12
    while at < len(datagram) and datagram[at]:
        labels.append(datagram[at + 1:at + 1 + datagram[at]].decode("ascii"))
        at += 1 + datagram[at]
    return (datagram, ".".join(labels)) if datagram[at + 1:at + 5] == b"\0\1\0\1" else None


class Names:
    """Gives each name that somebody asks for an address of its own."""

    def __init__(self) -> None:
        self.known: list[str] = []

    def host(self, address: bytes) -> str:
        """The name with this address, or the address as text if nobody asked for it."""
        number = int.from_bytes(address, "big") - FIRST_ADDRESS
        return self.known[number] if 0 <= number < len(self.known) else ".".join(map(str, address))

    def answer(self, packet: bytes) -> bytes | None:
        found = _question(packet)
        if found is None:
            return None
        datagram, name = found
        if name not in self.known:
            self.known.append(name)
        address = (FIRST_ADDRESS + self.known.index(name)).to_bytes(4, "big")
        source, _, _, _ = UDP.unpack_from(datagram)
        question = datagram[UDP.size:]
        message = (question[:2] + struct.pack("!HHHHH", 0x8180, 1, 1, 0, 0) + question[12:]
                   + struct.pack("!HHHIH", 0xC00C, 1, 1, 3600, 4) + address)

        def ip(check: int) -> bytes:
            return IP.pack(0x45, 0, IP.size + UDP.size + len(message), 0, 0, 64, PROTOCOL_UDP, check,
                           packet[16:20], packet[12:16])

        # IPv4 allows a datagram without a checksum of its own.
        return ip(checksum(ip(0))) + UDP.pack(DNS_PORT, source, UDP.size + len(message), 0) + message


class Connection:
    """One that the other end opened. `send` queues data for it."""

    def __init__(self, line: Line, syn: Segment) -> None:
        self.line = line
        self.here, self.there = syn.destination, syn.source
        self.port = syn.destination[1]
        self.host = line.names.host(syn.destination[0])
        self.expected = (syn.sequence + 1) % MODULUS  # the next byte from the other end
        self.first = 1000       # the sequence number of the first byte in `unacknowledged`
        self.unacknowledged = b""
        self.sent = 0           # how much of that has been sent
        self.window = syn.window
        self.established = False
        self.started = time.monotonic()
        self.open = True
        self.progress = time.monotonic()
        self._reply(SYN | ACK, sequence=self.first - 1, options=struct.pack("!BBH", 2, 4, MSS))

    def _reply(self, flags: int, data: bytes = b"", sequence: int | None = None, options: bytes = b"") -> None:
        if sequence is None:
            sequence = (self.first + self.sent) % MODULUS
        self.line.transmit(Segment(self.here, self.there, sequence, self.expected, flags, WINDOW,
                                   data, options).packet())

    def send(self, data: bytes) -> None:
        self.unacknowledged += data
        self._push()

    def send_late(self, data: bytes) -> None:
        """Once, and also if the other end has closed the connection."""
        self._reply(ACK | PSH, data)

    def _push(self) -> None:
        while self.open and self.established:
            size = min(MSS, len(self.unacknowledged) - self.sent, self.window - self.sent)
            if size <= 0:
                return
            data = self.unacknowledged[self.sent:self.sent + size]
            self._reply(ACK | PSH, data)
            self.sent += size

    def take(self, segment: Segment) -> bytes:
        """Returns the data that is new."""
        if segment.flags & RST:
            self.open = False
            return b""
        if segment.flags & SYN:  # our answer was lost
            self._reply(SYN | ACK, sequence=self.first - 1, options=struct.pack("!BBH", 2, 4, MSS))
            return b""
        self.established = True
        self.window = segment.window
        done = (segment.acknowledged - self.first) % MODULUS
        if 0 < done <= len(self.unacknowledged):
            self.first = segment.acknowledged
            self.unacknowledged = self.unacknowledged[done:]
            self.sent = max(self.sent - done, 0)
            self.progress = time.monotonic()
        new = b""
        seen = (self.expected - segment.sequence) % MODULUS  # how much of it came before
        length = len(segment.data)
        if seen <= length:
            new = segment.data[seen:]
            self.expected = (self.expected + len(new)) % MODULUS
            if segment.flags & FIN:
                self.expected = (self.expected + 1) % MODULUS
                self._reply(ACK | FIN)
                self.open = False
        if self.open and (length or segment.flags & FIN):
            self._reply(ACK)
        self._push()
        return new

    def resend(self) -> None:
        if self.open and self.unacknowledged and time.monotonic() - self.progress > RESEND_AFTER:
            self.progress = time.monotonic()
            self.sent = 0
            self._push()


class Line:
    """Turns bytes from the line into data on connections. `write` puts bytes on the line.
    `loses` says whether to lose the next packet, in either direction."""

    def __init__(self, write: Callable[[bytes], None], loses: Callable[[], bool] = lambda: False) -> None:
        self.write = write
        self.loses = loses
        self.buffer = b""
        self.names = Names()
        self.connections: dict[tuple, Connection] = {}

    def transmit(self, packet: bytes) -> None:
        if not self.loses():
            self.write(slip(packet))

    def feed(self, data: bytes) -> list[tuple[Connection, bytes]]:
        *packets, self.buffer = (self.buffer + data).split(bytes([END]))
        received = []
        for packet in packets:
            packet = unslip(packet)
            if not packet or self.loses():
                continue
            found = self.names.answer(packet)
            if found is not None:
                self.transmit(found)
            segment = parse(packet)
            if segment is None:
                continue
            key = (segment.source, segment.destination)
            connection = self.connections.get(key)
            if connection is None or (not connection.open and segment.flags & SYN):
                # A segment that belongs to no connection gets no answer.
                if segment.flags & (SYN | ACK) == SYN:
                    self.connections[key] = Connection(self, segment)
                continue
            new = connection.take(segment)
            if new:
                received.append((connection, new))
        return received

    def resend(self) -> None:
        """Call this from time to time."""
        for connection in self.connections.values():
            connection.resend()
