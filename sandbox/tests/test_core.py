"""Run the monitor's C core and the reference model on the same requests.

The core is compiled with fake_platform.c in place of the kernel and driven
through ctypes, so this needs only a C compiler. It covers what the core
decides. It says nothing about seL4: platform_sel4.c is not involved.
"""

from __future__ import annotations

import ctypes
import random
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SANDBOX = Path(__file__).resolve().parent.parent
MONITOR = SANDBOX / "monitor"
HEADER = MONITOR / "include" / "agentic" / "monitor.h"
sys.path.insert(0, str(SANDBOX / "model"))

from agentic_model import Denied, Monitor, Obj  # noqa: E402

CC = shutil.which("cc")
CONSTANTS = {name: int(value) for name, value in
             re.findall(r"AGENTIC_(\w+) = (\d+),", HEADER.read_text(encoding="utf-8"))}
OPS = {k.removeprefix("OP_").lower(): v for k, v in CONSTANTS.items() if k.startswith("OP_")}
OK, CLEANUP_FAILED, KERNEL_ERROR, BAD_REQUEST = (
    CONSTANTS[k] for k in ("OK", "CLEANUP_FAILED", "KERNEL_ERROR", "BAD_REQUEST"))

RIGHTS = ("read", "write", "call", "grant")
LABELS = ("credentials", "personal")
KINDS = ("buffer", "store", "tool", "sanitiser")
PDS = ("agent", "helper", "server")
# name, kind, label, clearance (None admits everything), has a server
OBJECTS = (
    ("scratch", "buffer", (), None, True),
    ("private", "buffer", LABELS, None, True),
    ("mixed", "buffer", LABELS, ("credentials",), False),
    ("vault", "store", ("credentials",), None, False),
    ("people", "store", ("personal",), None, False),
    ("net", "tool", (), (), True),
    ("internal", "tool", (), None, True),
    ("partial", "tool", (), ("credentials",), True),
    ("inbox", "tool", ("personal",), None, True),
    ("provider", "tool", ("credentials",), ("credentials",), True),
    ("closed", "tool", ("credentials",), (), True),  # cut off as soon as it is minted
    ("clean", "sanitiser", (), None, True),
)
# The badges with which the server uses each buffer. Badges above these select none.
SELECTED_BY = {"scratch": (1, 10), "private": (11, 20)}
MAX_BADGE = 40
_build = None
lib = None


def bits(names, order):
    return sum(1 << order.index(n) for n in names)


def setUpModule():
    global _build, lib
    if CC is None:
        raise unittest.SkipTest("no C compiler")
    _build = tempfile.TemporaryDirectory()
    out = Path(_build.name) / "libcore.so"
    # An index beyond the end of a table ends the process, instead of changing the next one.
    subprocess.run([CC, "-std=c11", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
                    "-fsanitize=undefined", "-fsanitize-undefined-trap-on-error",
                    f"-I{MONITOR / 'include'}", str(MONITOR / "src" / "core.c"),
                    str(SANDBOX / "tests" / "fake_platform.c"), "-o", str(out)], check=True)
    lib = ctypes.CDLL(str(out))
    lib.fake_taint.restype = ctypes.c_uint64
    for name in ("add_pd", "add_object", "set_badges", "running", "failed", "live", "mapped", "dirty",
                 "fail_pending"):
        getattr(lib, f"fake_{name}").restype = ctypes.c_bool


def tearDownModule():
    if _build is not None:
        _build.cleanup()


class Pair:
    """The core and the model, set up alike and given the same requests."""

    def __init__(self, max_badge=MAX_BADGE, selected_by=None):
        self.max_badge = max_badge
        selected_by = selected_by or {}
        self.model = Monitor()
        lib.fake_reset()
        for pd in PDS:
            self.model.add_pd(pd)
            assert lib.fake_add_pd()
        for name, kind, label, clearance, served in OBJECTS:
            self.model.add_object(Obj(
                name, kind, label=frozenset(label),
                clearance=None if clearance is None else frozenset(clearance),
                server="server" if served else None, sink="net" if kind == "sanitiser" else None,
                selected_by=selected_by.get(name)))
            assert lib.fake_add_object(
                KINDS.index(kind), ctypes.c_uint64(bits(label, LABELS)),
                ctypes.c_uint64(2**64 - 1 if clearance is None else bits(clearance, LABELS)),
                PDS.index("server") if served else 2**32 - 1)
        self.names = [o[0] for o in OBJECTS]
        for name, (first, last) in selected_by.items():
            assert lib.fake_set_badges(self.names.index(name), first, last)

    def core(self, op, *args):
        value = ctypes.c_uint64()
        array = (ctypes.c_uint64 * max(len(args), 1))(*args)
        status = lib.fake_request(ctypes.c_uint64(op), array, len(args), ctypes.byref(value))
        return status, value.value

    def request(self, op, holder, target, *rest):
        """Returns ((core allowed, value), (model allowed, value))."""
        args = [PDS.index(holder)]
        if op == "taint":
            args.append(bits(target, LABELS))
            call = lambda: self.model.taint(holder, target)  # noqa: E731
        elif op in ("narrow", "revoke"):
            args.append(target)
            if op == "narrow":
                args.append(bits(rest[0], RIGHTS))
            call = lambda: getattr(self.model, op)((holder, target), *rest)  # noqa: E731
        else:
            args.append(self.names.index(target))
            args += [bits(r, RIGHTS) if isinstance(r, frozenset) else r for r in rest]
            call = lambda: getattr(self.model, op)(holder, target, *rest)  # noqa: E731
        status, value = self.core(OPS[op], *args)
        try:
            result = call()
        except Denied:
            return (status == OK, None), (False, None)
        if op in ("grant", "mint", "declassify"):
            result = result[1]
        elif op == "taint":
            result = bits(result, LABELS)
        else:
            result = 0
        return (status == OK, value), (True, result)

    def core_state(self):
        caps = {(pd, s): lib.fake_rights(i, s) for i, pd in enumerate(PDS)
                for s in range(1, lib.fake_slots(i) + 1) if lib.fake_live(i, s)}
        return {
            "taint": {pd: lib.fake_taint(i) for i, pd in enumerate(PDS)},
            "running": {pd: lib.fake_running(i) for i, pd in enumerate(PDS)},
            "caps": caps,
            "mapped": {o: {pd for i, pd in enumerate(PDS) if lib.fake_mapped(n, i)}
                       for n, o in enumerate(self.names)},
            "dirty": {o for n, o in enumerate(self.names) if lib.fake_dirty(n)},
            "queued": self._messages(lib.fake_queued),
            "inflight": self._messages(lib.fake_inflight),
        }

    # The server is left out: it has its buffers mapped from the start.
    def mapped_access(self):
        return {(pd, o): lib.fake_access(n, i) for i, pd in enumerate(PDS) if pd != "server"
                for n, o in enumerate(self.names)}

    def granted_access(self):
        """What the model's capabilities to buffers allow each domain together."""
        access = dict.fromkeys(self.mapped_access(), 0)
        for c in self.model.caps.values():
            if (c.holder, c.obj) in access and self.model.objects[c.obj].kind == "buffer":
                access[c.holder, c.obj] |= bits(c.rights & {"read", "write"}, RIGHTS)
        return access

    def _messages(self, count):
        return sorted((o, b) for n, o in enumerate(self.names)
                      for b in range(1, self.max_badge + 1) for _ in range(count(n, b)))

    def model_state(self):
        m = self.model
        return {
            "taint": {pd: bits(m.pds[pd].taint, LABELS) for pd in PDS},
            "running": {pd: m.pds[pd].running for pd in PDS},
            "caps": {c.id: bits(c.rights, RIGHTS) for c in m.caps.values() if c.holder in PDS},
            "mapped": {o: set(m.objects[o].mapped) for o in self.names},
            "dirty": {o for o in self.names if m.objects[o].contents},
            "queued": sorted((o, q[0]) for o in self.names for q in m.objects[o].queue),
            "inflight": sorted((o, q[0]) for o in self.names for q in m.objects[o].inflight),
        }

    def disturb(self, rng):
        """Leave shared state behind, as agents and servers would."""
        n = rng.randrange(len(self.names))
        o = self.model.objects[self.names[n]]
        if o.kind in ("buffer", "store"):
            o.contents = "data"
            lib.fake_write(n)
            return
        live = [c for c in self.model.caps.values() if c.obj == o.name and c.badge]
        if live:
            cap = rng.choice(live)
            if "write" in cap.rights:
                o.queue.append((cap.badge, cap.holder, "message"))
                lib.fake_queue(n, cap.badge)
            if "call" in cap.rights:
                o.inflight.append((cap.badge, cap.holder, "call"))
                lib.fake_hold(n, cap.badge)


def held_rights(holder, slot):
    held = lib.fake_rights(PDS.index(holder), slot)
    return frozenset(r for i, r in enumerate(RIGHTS) if held >> i & 1)


def random_request(rng, live):
    op = rng.choice(tuple(OPS))
    holder = rng.choice(PDS)
    rights = frozenset(r for r in RIGHTS if rng.random() < 0.5)
    if op == "taint":
        return op, holder, frozenset(rng.sample(LABELS, rng.randint(0, 1)))
    if op in ("narrow", "revoke"):
        slot = rng.randint(1, 8)
        if live and rng.random() < 0.8:
            holder, slot = rng.choice(live)
        if op == "revoke":
            return op, holder, slot
        if live and rng.random() < 0.5:
            rights &= held_rights(holder, slot)
        return op, holder, slot, rights
    target = rng.choice(OBJECTS)[0]
    if op == "grant":
        return op, holder, target, rights
    badge = rng.randint(0, MAX_BADGE)
    return (op, holder, target, rights, badge) if op == "mint" else (op, holder, target, badge)


class CoreMatchesModel(unittest.TestCase):
    def test_random_requests(self):
        allowed = dict.fromkeys(OPS, 0)
        for seed in range(120):
            rng = random.Random(seed)
            # Half of the runs have badges that select a buffer.
            pair = Pair(selected_by=SELECTED_BY if seed % 2 else None)
            history = []
            for _ in range(40):
                pair.disturb(rng)
                request = random_request(rng, sorted(pair.core_state()["caps"]))
                history.append(request)
                core, model = pair.request(*request)
                self.assertEqual(core, model, (seed, history))
                self.assertEqual(pair.core_state(), pair.model_state(), (seed, history))
                self.assertEqual(pair.mapped_access(), pair.granted_access(), (seed, history))
                self.assertEqual(lib.fake_unsafe_waits(), 0, (seed, history))
                self.assertEqual(pair.model.check_invariants(), [], (seed, history))
                allowed[request[0]] += core[0]
        # Guards against a generator whose requests are all refused.
        for op, count in allowed.items():
            self.assertGreater(count, 50, op)


class Refusals(unittest.TestCase):
    """Why a request is refused. The model says only that it is."""

    READ, WRITE, CALL, GRANT = (1 << i for i in range(4))

    def assert_refused(self, pair, expected, op, *args):
        before = pair.core_state()
        self.assertEqual(pair.core(OPS[op], *args), (CONSTANTS[expected], 0), (op, args))
        self.assertEqual(pair.core_state(), before, (op, args))

    def test_each_refusal_says_why_and_changes_nothing(self):
        pair = Pair(selected_by=SELECTED_BY)
        n = {name: i for i, name in enumerate(pair.names)}
        self.assertEqual(pair.core(OPS["mint"], 0, n["internal"], self.CALL, 30), (OK, 1))
        self.assertEqual(pair.core(OPS["taint"], 1, 3)[0], OK)
        for expected, op, *args in (
                ("BAD_RIGHTS", "grant", 0, n["vault"], 0), ("BAD_RIGHTS", "grant", 0, n["vault"], 16),
                ("DENIED", "grant", 0, n["internal"], self.WRITE), ("DENIED", "grant", 0, n["vault"], self.CALL),
                ("DENIED", "grant", 1, n["people"], self.CALL | self.READ),
                ("DENIED", "grant", 1, n["mixed"], self.WRITE),  # tainted
                ("BAD_RIGHTS", "grant", 0, n["vault"], 2**32 - 1),
                ("BAD_RIGHTS", "mint", 0, n["internal"], 0, 31), ("BAD_RIGHTS", "mint", 0, n["internal"], 16, 31),
                ("DENIED", "mint", 0, n["vault"], self.CALL, 31), ("DENIED", "mint", 0, n["clean"], self.CALL, 31),
                ("BADGE_IN_USE", "mint", 0, n["internal"], self.CALL, 30),
                ("DENIED", "mint", 0, n["internal"], self.CALL, 0),
                ("DENIED", "mint", 0, n["internal"], self.CALL, 256),
                ("DENIED", "mint", 0, n["internal"], self.CALL, 1),  # selects a buffer
                ("DENIED", "mint", 1, n["net"], self.CALL, 31),  # tainted
                ("DENIED", "declassify", 0, n["internal"], 31), ("DENIED", "declassify", 0, n["clean"], 0),
                ("DENIED", "declassify", 0, n["clean"], 1),
                ("NO_SUCH_SLOT", "narrow", 0, 2, 0), ("NO_SUCH_SLOT", "narrow", 0, 0, 0),
                ("BAD_RIGHTS", "narrow", 0, 1, self.CALL | self.WRITE),
                ("NO_SUCH_SLOT", "revoke", 0, 2), ("NO_SUCH_SLOT", "revoke", 0, 0)):
            self.assert_refused(pair, expected, op, *args)
        # The highest badge there is.
        self.assertEqual(pair.core(OPS["mint"], 0, n["internal"], self.CALL, 255), (OK, 2))

    def test_what_does_not_exist(self):
        for pd, target in ((len(PDS), len(OBJECTS)), (16, 32)):  # and with the tables full
            pair = Pair()
            for _ in range(pd - len(PDS)):
                self.assertTrue(lib.fake_add_pd())
            for _ in range(target - len(OBJECTS)):
                self.assertTrue(lib.fake_add_object(KINDS.index("store"), ctypes.c_uint64(0),
                                                    ctypes.c_uint64(0), 2**32 - 1))
            if pd == 16:
                self.assertFalse(lib.fake_add_pd())
                self.assertFalse(lib.fake_add_object(KINDS.index("store"), ctypes.c_uint64(0),
                                                     ctypes.c_uint64(0), 2**32 - 1))
                self.assertEqual(pair.core(OPS["mint"], 15, pair.names.index("internal"), self.CALL, 9), (OK, 1))
                self.assertEqual(pair.core(OPS["grant"], 15, pair.names.index("scratch"), self.READ), (OK, 2))
                self.assertEqual(pair.core(OPS["grant"], 0, pair.names.index("scratch"), self.READ), (OK, 1))
                self.assertEqual(lib.fake_access(pair.names.index("scratch"), 15), 0)
            for holder, thing in ((pd, 0), (0, target), (pd, target), (2**32 - 1, 0), (0, 2**32 - 1)):
                self.assert_refused(pair, "NO_SUCH_OBJECT", "grant", holder, thing, self.READ)
                self.assert_refused(pair, "NO_SUCH_OBJECT", "mint", holder, thing, self.CALL, 1)
                self.assert_refused(pair, "NO_SUCH_OBJECT", "declassify", holder, thing, 1)
            for holder in (pd, 2**32 - 1):
                self.assert_refused(pair, "NO_SUCH_OBJECT", "taint", holder, 1)
                self.assert_refused(pair, "NO_SUCH_SLOT", "narrow", holder, 1, 0)
                self.assert_refused(pair, "NO_SUCH_SLOT", "revoke", holder, 1)

    def test_a_domain_with_every_slot_in_use(self):
        pair = Pair()
        vault = pair.names.index("vault")
        for slot in range(1, 65):
            self.assertEqual(pair.core(OPS["grant"], 0, vault, self.READ), (OK, slot))
        self.assert_refused(pair, "NO_SPACE", "grant", 0, vault, self.READ)


class ManyGrants(unittest.TestCase):
    """Every slot of every domain is a grant of one tool, and each grant has a message
    queued and a call in flight. A client on seL4 has one call at a time, so this is
    more than the kernel would allow."""

    SLOTS = int(re.search(r"AGENTIC_MAX_SLOTS (\d+)u", (MONITOR / "include" / "agentic" / "core.h")
                          .read_text(encoding="utf-8"))[1])

    def fill(self):
        pair = Pair(max_badge=self.SLOTS * len(PDS))
        net = pair.names.index("net")
        rights = frozenset({"write", "call"})
        for badge in range(1, pair.max_badge + 1):
            holder = PDS[badge % len(PDS)]
            core, model = pair.request("mint", holder, "net", rights, badge)
            self.assertEqual(core, model)
            self.assertTrue(core[0])
            pair.model.objects["net"].queue.append((badge, holder, "message"))
            pair.model.objects["net"].inflight.append((badge, holder, "call"))
            lib.fake_queue(net, badge)
            lib.fake_hold(net, badge)
        self.assertEqual(pair.core_state(), pair.model_state())
        return pair

    def test_each_change_touches_its_own_messages_only(self):
        pair = self.fill()
        rng = random.Random(66)
        grants = sorted(pair.core_state()["caps"])
        rng.shuffle(grants)
        for holder, slot in grants[:len(grants) // 2]:
            request = rng.choice((("revoke", holder, slot),
                                  ("narrow", holder, slot, frozenset({"write"})),
                                  ("narrow", holder, slot, frozenset())))
            self.assertEqual(*pair.request(*request), request)
            self.assertEqual(pair.core_state(), pair.model_state(), request)
        # One request that cuts off everything that the agent has left.
        others = [m for m in pair.core_state()["inflight"] if PDS[m[1] % len(PDS)] != "agent"]
        self.assertEqual(*pair.request("taint", "agent", frozenset({"credentials"})))
        state = pair.core_state()
        self.assertEqual(state, pair.model_state())
        self.assertGreater(len(others), 0)
        self.assertEqual(state["inflight"], others)
        for holder, slot in grants:
            pair.request("revoke", holder, slot)
        state = pair.core_state()
        self.assertEqual((state["caps"], state["queued"], state["inflight"]), ({}, [], []))
        self.assertTrue(all(state["running"].values()))
        self.assertEqual(lib.fake_unsafe_waits(), 0)

    def test_one_failure_does_not_spare_the_other_grants(self):
        # Suspend, cut off, ask the server and resume, for each of the agent's grants.
        for call in (*range(1, 9), 2 * self.SLOTS):
            pair = self.fill()
            net = pair.names.index("net")
            lib.fake_fail_after(call)
            self.assertEqual(pair.core(OPS["taint"], 0, 1)[0], CLEANUP_FAILED, call)
            # Calls 1 and 5 suspend the agent. If that fails, nothing can stop it.
            self.assertEqual(lib.fake_running(0), call in (1, 5), call)
            self.assertTrue(lib.fake_failed(0), call)
            kept = [s for s in range(1, self.SLOTS + 1) if lib.fake_rights(0, s)]
            self.assertLessEqual(len(kept), 1, call)
            left = [b for b in range(1, pair.max_badge + 1)
                    if PDS[b % len(PDS)] == "agent" and lib.fake_inflight(net, b)]
            self.assertLessEqual(len(left), 1, call)
            for pd in (1, 2):
                self.assertTrue(lib.fake_running(pd), call)


class Suspension(unittest.TestCase):
    """A suspended domain repeats a call it has in flight, so the core suspends
    one only when it has to wait for that domain's tool server."""

    def suspends(self, pair, op, *args):
        before = lib.fake_suspends()
        self.assertEqual(pair.core(OPS[op], *args)[0], OK)
        return lib.fake_suspends() - before

    def test_only_when_a_server_must_answer(self):
        pair = Pair()
        read, write, call = (1 << RIGHTS.index(r) for r in ("read", "write", "call"))
        private, internal, clean, net = map(pair.names.index, ("private", "internal", "clean", "net"))
        self.assertEqual(self.suspends(pair, "mint", 0, internal, write | call, 1), 0)
        self.assertEqual(self.suspends(pair, "declassify", 0, clean, 1), 0)
        self.assertEqual(self.suspends(pair, "grant", 0, private, read | write), 0)
        # Taking the buffer from 0 also takes its two endpoints of the same server.
        self.assertEqual(self.suspends(pair, "grant", 1, private, read), 1)
        self.assertEqual([lib.fake_rights(0, s) for s in (1, 2)], [0, 0])
        self.assertEqual(self.suspends(pair, "narrow", 1, 1, 0), 0)
        self.assertEqual(self.suspends(pair, "revoke", 1, 1), 0)
        self.assertEqual(self.suspends(pair, "mint", 0, internal, write | call, 2), 0)
        self.assertEqual(self.suspends(pair, "narrow", 0, 4, write), 1)
        self.assertEqual(self.suspends(pair, "revoke", 0, 4), 1)
        # A taint that cuts off a tool. PDS[2] has no taint yet.
        self.assertEqual(self.suspends(pair, "mint", 2, net, call, 1), 0)
        self.assertEqual(self.suspends(pair, "taint", 2, 1), 1)

    def test_losing_only_call_still_drains(self):
        # seL4 lets the holder of `call` send, so messages can be queued.
        pair = Pair()
        internal = pair.names.index("internal")
        pair.core(OPS["mint"], 0, internal, 1 << RIGHTS.index("call"), 1)
        lib.fake_queue(internal, 1)
        self.assertEqual(pair.core(OPS["revoke"], 0, 1)[0], OK)
        self.assertEqual(lib.fake_queued(internal, 1), 0)

    def test_a_failed_change_stops_a_domain_that_was_not_suspended(self):
        for call in (1, 2, 3):  # revoke, unmap, wipe
            pair = Pair()
            private = pair.names.index("private")
            pair.core(OPS["grant"], 0, private, 3)
            lib.fake_fail_after(call)
            self.assertEqual(pair.core(OPS["revoke"], 0, 1)[0], CLEANUP_FAILED)
            self.assertFalse(lib.fake_running(0))


class BufferTakenAway(unittest.TestCase):
    """A domain that loses a buffer loses the endpoints of the buffer's server."""

    def setUp(self):
        self.pair = Pair()
        for request in (("grant", "agent", "scratch", frozenset({"read", "write"})),
                        ("mint", "agent", "internal", frozenset({"write", "call", "grant"}), 1),
                        ("mint", "helper", "internal", frozenset({"write", "call"}), 2)):
            self.assertEqual(*self.pair.request(*request))
        internal = self.pair.names.index("internal")
        for badge, holder in ((1, "agent"), (2, "helper")):
            self.pair.model.objects["internal"].queue.append((badge, holder, "message"))
            self.pair.model.objects["internal"].inflight.append((badge, holder, "call"))
            lib.fake_queue(internal, badge)
            lib.fake_hold(internal, badge)

    def test_every_way_to_lose_it(self):
        for request in (("revoke", "agent", 1), ("narrow", "agent", 1, frozenset()),
                        ("grant", "helper", "scratch", frozenset({"read"}))):
            with self.subTest(request):
                self.setUp()
                self.assertEqual(*self.pair.request(*request))
                state = self.pair.core_state()
                self.assertEqual(state, self.pair.model_state())
                self.assertEqual(state["caps"]["agent", 2], bits({"grant"}, RIGHTS))
                self.assertEqual(state["caps"]["helper", 1], bits({"write", "call"}, RIGHTS))
                self.assertEqual((state["queued"], state["inflight"]), ([("internal", 2)],) * 2)
                self.assertEqual(lib.fake_unsafe_waits(), 0)

    def test_a_buffer_that_is_kept_is_not_wiped(self):
        scratch, read = self.pair.names.index("scratch"), frozenset({"read"})
        for client in ("agent", "helper"):
            self.setUp()
            first = self.pair.request("grant", client, "scratch", read | {"write"})[0][1]
            self.assertEqual(self.pair.request("grant", client, "scratch", read)[0], (True, first + 1))
            self.pair.model.objects["scratch"].contents = "draft"
            lib.fake_write(scratch)
            steps = [(("revoke", client, first + 1), True), (("narrow", client, first, read), True),
                     (("revoke", client, first), False)]
            if client == "agent":  # which has had it since setUp
                steps.insert(0, (("revoke", client, 1), True))
            for request, dirty in steps:
                self.assertEqual(*self.pair.request(*request))
                self.assertEqual(self.pair.core_state(), self.pair.model_state(), request)
                self.assertEqual(lib.fake_dirty(scratch), dirty, request)

    def test_a_grant_that_gives_no_access_is_taken_away_too(self):
        pair = Pair()  # the helper has nothing else
        self.assertEqual(*pair.request("grant", "helper", "private", frozenset({"grant"})))
        self.assertEqual(*pair.request("grant", "agent", "private", frozenset({"read"})))
        self.assertEqual(pair.core_state(), pair.model_state())
        self.assertEqual(lib.fake_rights(1, 1), 0)

    def test_a_buffer_that_is_kept_costs_nothing(self):
        for request in (("narrow", "agent", 1, frozenset({"read"})),
                        ("grant", "agent", "scratch", frozenset({"read"}))):
            self.assertEqual(*self.pair.request(*request))
            self.assertTrue(self.pair.core_state()["caps"]["agent", 2] & bits({"call"}, RIGHTS))

    def test_a_failure_in_any_step_is_reported(self):
        # Cut off the buffer, unmap it, suspend, cut off the endpoint, ask the server,
        # resume and wipe the buffer.
        scratch = self.pair.names.index("scratch")
        for call in range(1, 8):
            self.setUp()
            lib.fake_fail_after(call)
            self.assertEqual(self.pair.core(OPS["grant"], 1, scratch, 1)[0], CLEANUP_FAILED, call)
            self.assertFalse(lib.fake_live(1, 2), call)  # the next client has nothing
            self.assertEqual(lib.fake_failed(0), call < 7, call)

    def test_a_domain_that_had_failed_does_not_block_the_next_client(self):
        scratch = self.pair.names.index("scratch")
        lib.fake_fail_after(2)  # unmap
        self.assertEqual(self.pair.core(OPS["narrow"], 0, 1, 0)[0], CLEANUP_FAILED)
        self.assertEqual(self.pair.core(OPS["grant"], 1, scratch, 1)[0], OK)
        self.assertEqual(lib.fake_rights(0, 2), bits({"grant"}, RIGHTS))

    def test_a_domain_that_had_failed_must_still_lose_the_buffer(self):
        # The first failure leaves the buffer mapped. Then: cut off the buffer, unmap it,
        # suspend, cut off the endpoint and ask the server.
        scratch = self.pair.names.index("scratch")
        for call in range(1, 6):
            self.setUp()
            lib.fake_fail_after(1)
            self.assertEqual(self.pair.core(OPS["narrow"], 0, 1, 0)[0], CLEANUP_FAILED)
            self.assertTrue(lib.fake_mapped(scratch, 0))
            lib.fake_fail_after(call)
            self.assertEqual(self.pair.core(OPS["grant"], 1, scratch, 1), (CLEANUP_FAILED, 0), call)
            self.assertFalse(lib.fake_mapped(scratch, 1), call)

    def test_a_grant_to_a_domain_that_had_failed_says_so(self):
        lib.fake_fail_after(1)
        self.assertEqual(self.pair.core(OPS["narrow"], 0, 1, 0)[0], CLEANUP_FAILED)
        vault = self.pair.names.index("vault")
        # Write does not taint, so nothing else in this grant can fail.
        self.assertEqual(self.pair.core(OPS["grant"], 0, vault, 1 << RIGHTS.index("write"))[0], CLEANUP_FAILED)
        self.assertFalse(lib.fake_running(0))

    def test_a_grant_that_can_be_neither_mapped_nor_undone(self):
        scratch = self.pair.names.index("scratch")
        # Cut off, unmap, suspend, cut off, ask, resume, wipe, install, map, revoke.
        lib.fake_fail_after(9)
        self.assertEqual(self.pair.core(OPS["grant"], 1, scratch, 1), (KERNEL_ERROR, 0))
        self.assertEqual((lib.fake_live(1, 2), lib.fake_running(1)), (False, True))
        self.setUp()
        lib.fake_fail_after(9)
        lib.fake_fail_twice()
        self.assertEqual(self.pair.core(OPS["grant"], 1, scratch, 1), (CLEANUP_FAILED, 0))
        self.assertEqual((lib.fake_live(1, 2), lib.fake_running(1)), (True, False))


class BadgesThatSelectABuffer(unittest.TestCase):
    """A tool server finds a client's buffer from the badge, so only the domain that has
    the buffer is given such a badge."""

    READ, CALL = frozenset({"read"}), frozenset({"call"})

    def setUp(self):
        self.pair = Pair(selected_by=SELECTED_BY)

    def ask(self, *request):
        core, model = self.pair.request(*request)
        self.assertEqual(core, model, request)
        self.assertEqual(self.pair.core_state(), self.pair.model_state(), request)
        self.assertEqual(self.pair.model.check_invariants(), [], request)
        return core[0]

    def test_the_buffer_has_to_come_first(self):
        for op, target in (("mint", "internal"), ("declassify", "clean")):
            with self.subTest(op):
                self.setUp()
                rights = (self.CALL,) if op == "mint" else ()
                self.assertFalse(self.ask(op, "agent", target, *rights, 1))
                self.assertTrue(self.ask("grant", "agent", "scratch", self.READ))
                self.assertFalse(self.ask(op, "agent", target, *rights, 1))  # used up
                self.assertTrue(self.ask(op, "agent", target, *rights, 2))
                self.assertFalse(self.ask(op, "agent", target, *rights, 11))  # the other buffer
                self.assertFalse(self.ask(op, "helper", target, *rights, 3))
                self.assertTrue(self.ask(op, "helper", target, *rights, 21))  # selects none
                self.assertTrue(self.ask(op, "server", target, *rights, 4))

    def test_the_limits_of_a_range(self):
        for badge, allowed in ((1, False), (10, False), (11, True), (20, True), (21, True)):
            self.setUp()
            self.assertTrue(self.ask("grant", "agent", "private", self.READ))
            self.assertEqual(self.ask("mint", "agent", "inbox", self.CALL, badge), allowed, badge)

    def test_the_next_client_takes_the_badges_over(self):
        self.assertTrue(self.ask("grant", "agent", "scratch", self.READ))
        self.assertTrue(self.ask("mint", "agent", "internal", self.CALL, 1))
        self.assertTrue(self.ask("grant", "helper", "scratch", self.READ))
        self.assertEqual(lib.fake_rights(0, 2), 0)
        self.assertFalse(self.ask("mint", "agent", "internal", self.CALL, 2))
        self.assertTrue(self.ask("mint", "helper", "internal", self.CALL, 3))

    def test_set_up_refuses_a_range_that_makes_no_sense(self):
        scratch, vault = map(self.pair.names.index, ("scratch", "vault"))
        for args in ((scratch, 0, 5), (scratch, 6, 5), (scratch, 1, 256), (vault, 1, 5),
                     (len(OBJECTS), 1, 5)):
            self.assertFalse(lib.fake_set_badges(*args), args)
        self.assertTrue(lib.fake_set_badges(scratch, 1, 255))
        self.assertTrue(lib.fake_set_badges(scratch, 5, 5))


class SetUp(unittest.TestCase):
    def test_more_domains_than_the_table_has(self):
        lib.agentic_set_up.restype = ctypes.c_bool
        for domains, fits in ((16, True), (17, False)):
            memory = ctypes.create_string_buffer(1 << 20)  # more than a monitor needs
            self.assertEqual(lib.agentic_set_up(memory, domains, None, 0, True), fits, domains)


class FailureHandling(unittest.TestCase):
    """The model never fails, so these check the specification directly."""

    def test_failed_clean_up_leaves_the_holder_suspended(self):
        agent, internal = PDS.index("agent"), [o[0] for o in OBJECTS].index("internal")
        # suspend, revoke, ask the server, resume
        for call in (1, 2, 3, 4):
            pair = Pair()
            self.assertEqual(pair.core(OPS["mint"], agent, internal, 1 << RIGHTS.index("call"), 1), (OK, 1))
            lib.fake_fail_after(call)
            self.assertEqual(pair.core(OPS["revoke"], agent, 1)[0], CLEANUP_FAILED)
            self.assertTrue(lib.fake_failed(agent))
            # No later request resumes it.
            pair.core(OPS["revoke"], agent, 1)
            pair.core(OPS["taint"], agent, 1)
            self.assertEqual(lib.fake_running(agent), call == 1)  # call 1: suspend itself failed

    def test_failed_install_issues_nothing(self):
        pair = Pair()
        lib.fake_fail_after(1)
        internal = pair.names.index("internal")
        self.assertEqual(pair.core(OPS["mint"], 0, internal, 1 << RIGHTS.index("call"), 1), (KERNEL_ERROR, 0))
        self.assertEqual(lib.fake_slots(0), 0)

    def test_every_single_failure_in_a_mint_that_taints_is_reported(self):
        call = 1 << RIGHTS.index("call")
        reported = 0
        for nth in range(1, 20):
            pair = Pair()
            pair.core(OPS["mint"], 0, pair.names.index("net"), call, 1)
            lib.fake_fail_after(nth)
            status, slot = pair.core(OPS["mint"], 0, pair.names.index("inbox"), call, 1)
            if status == OK:
                break
            reported += 1
            if nth == 1:  # nothing was issued, so nothing was tainted
                self.assertEqual((status, slot, lib.fake_taint(0)), (KERNEL_ERROR, 0, 0))
                self.assertEqual(lib.fake_rights(0, 1), call)
            else:
                self.assertEqual((status, slot), (CLEANUP_FAILED, 2))
                self.assertEqual(lib.fake_taint(0), bits(("personal",), LABELS))
                # A failure to suspend it is reported, and it is never resumed.
                self.assertTrue(lib.fake_failed(0))
        # install, suspend, cut off, ask the server, resume
        self.assertEqual(reported, 5)

    def test_every_single_failure_in_a_grant_is_reported(self):
        reported = 0
        for call in range(1, 20):
            pair = Pair()
            buffer = pair.names.index("mixed")
            pair.core(OPS["grant"], 1, buffer, 3)
            pair.core(OPS["mint"], 0, pair.names.index("net"), 1 << RIGHTS.index("call"), 1)
            lib.fake_fail_after(call)
            status, _ = pair.core(OPS["grant"], 0, buffer, 3)
            if status == OK:
                break
            reported += 1
            self.assertIn(status, (KERNEL_ERROR, CLEANUP_FAILED))
            # A domain that holds an outbound right it should have lost is stopped.
            if lib.fake_taint(0) and lib.fake_rights(0, 1):
                self.assertFalse(lib.fake_running(0))
        self.assertGreater(reported, 8)
        self.assertLess(reported, 19)

    def test_no_operation_hides_a_failure(self):
        """Any platform call of any request can fail, and the caller is always told."""
        reported = dict.fromkeys(OPS, 0)
        for seed in range(400):
            rng = random.Random(seed)
            pair, history = Pair(), []
            for _ in range(rng.randint(0, 12)):
                history.append(random_request(rng, sorted(pair.core_state()["caps"])))
                pair.request(*history[-1])
            last = random_request(rng, sorted(pair.core_state()["caps"]))
            for nth in range(1, 100):
                pair = Pair()
                for request in history:
                    pair.request(*request)
                lib.fake_fail_after(nth)
                (allowed, _), _ = pair.request(*last)
                if lib.fake_fail_pending():
                    break
                self.assertFalse(allowed, (seed, nth, history, last))
                reported[last[0]] += 1
        for op, count in reported.items():
            self.assertGreater(count, 0, op)

    def test_malformed_requests_are_refused(self):
        pair = Pair()
        for op, args in ((0, ()), (0, (0,)), (7, (0,)), (7, (0, 0)), (OPS["grant"], (0, 0)), (OPS["taint"], (0,)),
                         (OPS["grant"], (2**32, 0, 1)), (OPS["grant"], (0, 0, 2**32 + 1)),
                         (OPS["revoke"], (0, 2**32 + 1))):
            self.assertEqual(pair.core(op, *args), (BAD_REQUEST, 0), (op, args))


class LabelledTools(unittest.TestCase):
    def test_mint_with_call_taints_and_cuts_off(self):
        pair = Pair()
        write, call = (1 << RIGHTS.index(r) for r in ("write", "call"))
        net, inbox = map(pair.names.index, ("net", "inbox"))
        self.assertEqual(pair.core(OPS["mint"], 0, net, write | call, 1), (OK, 1))
        lib.fake_queue(net, 1)
        # A message sent one way gets no reply.
        self.assertEqual(pair.core(OPS["mint"], 0, inbox, write, 1), (OK, 2))
        self.assertEqual(lib.fake_taint(0), 0)
        self.assertEqual(pair.core(OPS["mint"], 0, inbox, call, 2), (OK, 3))
        self.assertEqual(lib.fake_taint(0), bits(("personal",), LABELS))
        self.assertEqual([lib.fake_rights(0, s) for s in (1, 2, 3)], [0, write, call])
        self.assertEqual(lib.fake_queued(net, 1), 0)
        self.assertTrue(lib.fake_running(0))
        self.assertEqual(lib.fake_taint(1), 0)


class StoreOperations(unittest.TestCase):
    def test_concurrent_readers_taint_cutoff_and_no_wipe(self):
        pair = Pair()
        read, write, call = (1 << RIGHTS.index(r) for r in ("read", "write", "call"))
        vault = pair.names.index("vault")
        net = pair.names.index("net")
        lib.fake_write(vault)
        self.assertEqual(pair.core(OPS["mint"], 0, net, call, 1), (OK, 1))
        self.assertEqual(pair.core(OPS["grant"], 0, vault, read | write), (OK, 2))
        self.assertTrue(lib.fake_taint(0) & bits(("credentials",), LABELS))
        self.assertEqual(lib.fake_rights(0, 1), 0)  # net cut off
        # Second concurrent reader does not evict or wipe.
        self.assertEqual(pair.core(OPS["grant"], 1, vault, read), (OK, 1))
        self.assertEqual(lib.fake_rights(0, 2), read | write)
        self.assertTrue(lib.fake_dirty(vault))
        # Narrowing and taint cut-off reduce rights without wiping.
        self.assertEqual(pair.core(OPS["taint"], 0, bits(("personal",), LABELS))[0], OK)
        self.assertEqual(lib.fake_rights(0, 2), read)
        self.assertEqual(pair.core(OPS["narrow"], 1, 1, 0)[0], OK)
        self.assertTrue(lib.fake_dirty(vault))
        # Revoking removes access without wiping.
        self.assertEqual(pair.core(OPS["revoke"], 0, 2)[0], OK)
        self.assertEqual(pair.core(OPS["revoke"], 1, 1)[0], OK)
        self.assertFalse(lib.fake_live(0, 2))
        self.assertFalse(lib.fake_live(1, 1))
        self.assertTrue(lib.fake_dirty(vault))


if __name__ == "__main__":
    unittest.main()
