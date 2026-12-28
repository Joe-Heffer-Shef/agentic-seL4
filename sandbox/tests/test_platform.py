"""Run the monitor's kernel calls and its start on the host, against a stand-in for seL4.

test_core.py checks what the core decides, and replaces platform_sel4.c. Here the real core,
platform_sel4.c and start.c run together on fake_kernel.c. After every request, what each
domain can do according to the kernel has to be what the core has on record. That is what
the refinement proofs assume of the platform (proofs/refinement/Agentic_C_Plat.thy), and
nothing proves it. proofs/calls/ proves only which kinds of call this code makes.

The stand-in follows the rules of the pinned kernel as we read them, so this does not
replace the tests in QEMU. It can do what those cannot: make each kernel call fail, and
give the monitor a system that its loader set up wrongly.

    python3 sandbox/tests/test_platform.py --runs 2000    # a longer random search
"""

from __future__ import annotations

import argparse
import ctypes
import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_core import CLEANUP_FAILED, CONSTANTS, KERNEL_ERROR, OK, OPS, RIGHTS, SANDBOX  # noqa: E402

CC = shutil.which("cc")
DENIED = CONSTANTS["DENIED"]
READ, WRITE, CALL, GRANT = (1 << RIGHTS.index(r) for r in ("read", "write", "call", "grant"))
# As in fake_kernel.c.
CLIENTS, SERVERS = range(3), (3, 4)
SCRATCH, PRIVATE, SHARED, VAULT, PEOPLE, NET, INTERNAL, INBOX, CLEAN = range(9)
OBJECTS = 9  # the first number that names nothing
BUFFERS, STORES, TOOLS = (SCRATCH, PRIVATE, SHARED), (VAULT, PEOPLE), (NET, INTERNAL, INBOX)
SERVER_OF = {SCRATCH: 3, PRIVATE: 4}
FREE_BADGES = 121  # the first badge that selects no buffer
GRANT_SLOTS = 12
ENDPOINT, NOTIFICATION, FRAME, VSPACE, CNODE, THREAD = range(1, 7)
# As in system.h and core.h: where a domain finds grant n, for call and for send.
CALL_SLOT, SEND_SLOT = 64, 128
SEND_RIGHT, CALL_RIGHTS = 1, 9  # write, and write with grant-reply. Never read or grant
CACHEABLE = {"x86": 0, "arm": 3 | 4}  # the default attributes, and on Arm execute-never
DRAIN, ABORT = 1, 2  # as in tool.h
MAX_SLOTS, MAX_DOMAINS, MAX_OBJECTS, MAX_FREE_SLOTS = 64, 16, 32, 64  # as in core.h and platform_sel4.c
FATAL, FATAL_AT_LOW_PRIORITY, NOT_REACHED, WRONG = 3, 4, 10, 11
_tmp = None
_count = 0


def setUpModule():
    global _tmp
    if CC is None:
        raise unittest.SkipTest("no C compiler")
    _tmp = tempfile.TemporaryDirectory()
    sources = ("tests/fake_kernel.c", "monitor/src/core.c", "monitor/src/platform_sel4.c",
               "system/src/start.c")
    includes = ("tests/kernel", "monitor/include", "system/include", "tools/include")
    # An index beyond the end of a table ends the process, instead of changing the next one.
    checks = ("-fsanitize=undefined", "-fsanitize-undefined-trap-on-error")
    for arch, flags in (("x86", ()), ("arm", ("-DCONFIG_ARCH_ARM",))):
        subprocess.run([CC, "-std=c11", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
                        "-Dmain=monitor_main", *checks, *flags, *(f"-I{SANDBOX / i}" for i in includes),
                        *(str(SANDBOX / s) for s in sources), "-o", f"{_tmp.name}/{arch}.so"],
                       check=True)


def tearDownModule():
    if _tmp is not None:
        _tmp.cleanup()


class System:
    """One monitor, from its start. Each has a copy of the library, for its own variables."""

    def __init__(self, arch="x86", start=True):
        global _count
        _count += 1
        path = Path(_tmp.name) / f"{_count}.so"
        shutil.copy(Path(_tmp.name) / f"{arch}.so", path)
        self.lib = ctypes.CDLL(str(path))
        path.unlink()
        for name in ("kernel_ready", "kernel_has_message", "kernel_runs", "kernel_agents_ran",
                     "core_failed"):
            getattr(self.lib, name).restype = ctypes.c_bool
        for name in ("suspend", "resume", "install", "revoke", "narrow", "cut_off", "map", "unmap",
                     "wipe", "ask_server"):
            getattr(self.lib, f"agentic_plat_{name}").restype = ctypes.c_bool
        self.lib.core_taint.restype = ctypes.c_uint64
        self.arch = arch
        self.messages = set()  # (tool, badge)
        self.stops_unseen = False  # may a domain be stopped before the core knows?
        self.lib.kernel_load()
        if start:
            self.lib.monitor_main()
            self.originals = Counter(row[1:] for row in self.caps(CLIENTS.stop))

    def request(self, op, *args):
        value = ctypes.c_uint64()
        array = (ctypes.c_uint64 * len(args))(*args)
        status = self.lib.kernel_request(ctypes.c_uint64(OPS[op]), array, len(args),
                                         ctypes.byref(value))
        return status, value.value

    def caps(self, domain):
        """(slot, type, object, badge, rights) of what the kernel has in a CSpace."""
        rows = (ctypes.c_uint64 * 5 * 256)()
        return [tuple(row) for row in rows[:self.lib.kernel_caps(domain, rows)]]

    def access(self, page, domain):
        return self.lib.kernel_access(page, domain, ctypes.c_uint64(CACHEABLE[self.arch]))

    def record(self, domain):
        """{slot: (object, badge, rights)} of the core's live capabilities."""
        found, row = {}, (ctypes.c_uint64 * 4)()
        for slot in range(1, self.lib.core_slots(domain) + 1):
            self.lib.core_cap(domain, slot, row)
            if row[0]:
                found[slot] = tuple(row[1:])
        return found

    def stopped(self, domain):
        return self.lib.core_failed(domain) \
            or self.stops_unseen and not self.lib.kernel_runs(domain)

    def problems(self):
        """How the kernel differs from the core's record. A domain that a failure stopped may
        have more than is on record, because it never runs again."""
        found = []
        middles = Counter()
        stopped = False
        for domain in CLIENTS:
            record = self.record(domain)
            want = set()
            pages = dict.fromkeys((*BUFFERS, *STORES), 0)
            for slot, (target, badge, rights) in record.items():
                if target in pages:
                    pages[target] |= rights & (READ | WRITE)
                    continue
                middles[ENDPOINT, target, badge, CALL_RIGHTS] += 1
                if rights & CALL:
                    want.add((CALL_SLOT + slot, ENDPOINT, target, badge, CALL_RIGHTS))
                if rights & WRITE:
                    want.add((SEND_SLOT + slot, ENDPOINT, target, badge, SEND_RIGHT))
            have = set(self.caps(domain))
            seen = {page: self.access(page, domain) for page in pages}
            failed, runs = self.stopped(domain), self.lib.kernel_runs(domain)
            stopped = stopped or failed
            if not failed:
                if not runs:
                    found.append(f"domain {domain} was left stopped")
                if have != want or seen != pages:
                    found.append(f"domain {domain}: {have ^ want}, pages {seen}, not {pages}")
            elif runs and (have - want or any(seen[p] & ~pages[p] for p in pages)):
                found.append(f"domain {domain} runs with {have - want}, pages {seen}, not {pages}")
        for page, server in SERVER_OF.items():
            if [self.access(page, s) for s in SERVERS] != [(READ | WRITE) * (s == server) for s in SERVERS]:
                found.append(f"page {page} is not mapped for its server alone")
        spare = Counter(row[1:] for row in self.caps(CLIENTS.stop))
        spare.subtract(self.originals + middles)
        if any(spare.values()) and not stopped:
            found.append(f"the monitor has {spare} too many")
        if self.lib.kernel_agents_ran():
            found.append("agents ran while the monitor waited")
        return found

    # Random runs -------------------------------------------------------------

    def disturb(self, rng):
        for page in (*BUFFERS, *STORES):
            self.lib.kernel_write(page)
        domain = rng.choice(CLIENTS)
        for target, badge, rights in self.record(domain).values():
            if target >= NET and rights & (WRITE | CALL):
                self.lib.kernel_message(target, badge, bool(rights & CALL))
                self.messages.add((target, badge))

    def left_over(self, before):
        """Checks the messages after a request that succeeded."""
        found = []
        rights = self.outbound()
        for target, badge in sorted(self.messages):
            has = self.lib.kernel_has_message(target, badge)
            now, then = rights.get((target, badge), 0), before.get((target, badge), 0)
            if has and now == 0:
                found.append(f"a message with badge {badge} outlived its capability")
            if not has and now == then != 0:
                found.append(f"the message with badge {badge} was lost")
            if not has:
                self.messages.discard((target, badge))
        return found

    def outbound(self):
        return {(target, badge): rights & (WRITE | CALL) for d in CLIENTS
                for target, badge, rights in self.record(d).values() if target >= NET}

    def random_request(self, rng):
        op = rng.choice(("grant", "grant", "mint", "mint", "mint", "declassify", "narrow",
                         "narrow", "revoke", "revoke", "taint"))
        domain = rng.choice(CLIENTS)
        if op == "taint":
            return op, domain, rng.choice((0, 0, 1, 2))
        if op in ("narrow", "revoke"):
            live = self.record(domain)
            slot = rng.choice(sorted(live)) if live else 1
            if op == "revoke":
                return op, domain, slot
            return op, domain, slot, rng.choice((0, READ, WRITE, CALL, live[slot][2] if live else 0))
        if op == "grant":
            return op, domain, rng.choice((*BUFFERS, *STORES, *STORES)), rng.choice((READ, READ | WRITE, WRITE))
        badge = rng.choice((rng.randint(1, FREE_BADGES - 1), rng.randint(FREE_BADGES, 255)))
        if op == "declassify":
            return op, domain, CLEAN, badge
        # Now and then a right that no domain may have to an endpoint.
        rights = rng.choice((WRITE, CALL, WRITE | CALL) * 5 + (READ | CALL, GRANT | CALL))
        return op, domain, rng.choice(TOOLS), rights, badge

    def leaves_write_alone(self, op, domain, slot=None, kept=0, *_):
        """Would this leave a domain write without read on a page? No hardware offers that,
        so the clean-up fails, and the domain stops (docs/spec/sandbox.md)."""
        record = self.record(domain)
        if op not in ("narrow", "revoke") or slot not in record or record[slot][0] >= NET:
            return False
        page, _, held = record[slot]
        if kept & ~held:
            return False
        others = [r for s, (o, _, r) in record.items() if o == page and s != slot]
        return held & ~kept and any(r & WRITE for r in (kept, *others)) \
            and not any(r & READ for r in (kept, *others))

    def step(self, rng):
        """Make one random request. Returns the request, its status and what is wrong."""
        self.disturb(rng)
        before = self.outbound()
        request = self.random_request(rng)
        had_failed = self.stopped(request[1])
        must_fail = self.leaves_write_alone(*request)
        status, _ = self.request(*request)
        found = self.problems()
        if not had_failed and (status == CLEANUP_FAILED) != bool(must_fail):
            found.append(f"status {status}")
        for store in STORES:
            if self.lib.kernel_dirty(store) != 2:
                found.append(f"store {store} was changed")
        if status == OK:
            found += self.left_over(before)
            if request[0] == "grant" and request[2] in BUFFERS and self.lib.kernel_dirty(request[2]):
                found.append("the buffer was not wiped")
        return request, status, found


def in_child(action):
    """The exit status of a process that does this. A fatal error ends it with FATAL."""
    child = os.fork()
    if child == 0:
        status = WRONG
        try:
            status = action()
        finally:
            os._exit(status)
    return os.waitstatus_to_exitcode(os.waitpid(child, 0)[1])


def random_run(test, seed, arch, steps=40):
    rng, system, history = random.Random(seed), System(arch), []
    system.lib.kernel_servers(rng.choice((0, 1, 60)), False)
    test.assertEqual(system.problems(), [], "after the start")
    for _ in range(steps):
        request, status, found = system.step(rng)
        history.append((request, status))
        test.assertEqual(found, [], (seed, arch, history))
    done = Counter(request[0] for request, status in history if status == OK)
    done["failed"] = sum(status == CLEANUP_FAILED for _, status in history)
    return done


class KernelMatchesTheCore(unittest.TestCase):
    def test_random_requests(self):
        allowed = Counter()
        for seed in range(200):
            allowed += random_run(self, seed, ("x86", "arm")[seed % 2])
        for op in OPS:  # guards against a generator whose requests are all refused
            self.assertGreater(allowed[op], 50, op)
        self.assertGreater(allowed["failed"], 20)  # see leaves_write_alone

    def test_a_domain_without_a_place_for_an_object_cannot_have_it(self):
        system = System()
        server = SERVERS[0]  # the loader gives servers no CNode, and frames of their own buffer only
        for request in (("grant", server, SHARED, READ | WRITE), ("grant", server, VAULT, READ),
                        ("mint", server, INTERNAL, CALL, 200), ("declassify", server, CLEAN, 200)):
            self.assertEqual(system.request(*request), (KERNEL_ERROR, 0), request)
            self.assertEqual(system.problems(), [], request)
            self.assertEqual(system.record(server), {}, request)
        self.assertEqual([system.access(p, server) for p in (SHARED, VAULT)], [0, 0])

    def test_a_full_monitor_refuses_and_recovers(self):
        system = System()
        for badge in range(GRANT_SLOTS):
            self.assertEqual(system.request("mint", 0, INTERNAL, CALL, FREE_BADGES + badge)[0], OK)
        self.assertEqual(system.request("mint", 1, INTERNAL, CALL, 200), (KERNEL_ERROR, 0))
        self.assertEqual(system.problems(), [])
        self.assertEqual(system.request("revoke", 0, 5)[0], OK)
        self.assertEqual(system.request("mint", 1, INTERNAL, CALL, 201), (OK, 1))
        self.assertEqual(system.problems(), [])

    def test_a_domain_whose_slots_are_used_up_gets_nothing(self):
        system = System()
        for _ in range(64):
            self.assertEqual(system.request("grant", 0, VAULT, READ)[0], OK)
        self.assertEqual(system.request("grant", 1, SCRATCH, READ | WRITE)[0], OK)
        self.assertEqual(system.problems(), [])
        status, _ = system.request("grant", 0, SCRATCH, READ)
        self.assertNotEqual(status, OK)
        self.assertEqual((system.access(SCRATCH, 0), system.access(SCRATCH, 1)), (0, 0))
        self.assertEqual(system.lib.kernel_dirty(SCRATCH), 0)
        self.assertEqual(system.problems(), [])


    def test_the_last_slot_counts_like_the_others(self):
        system = System()
        for _ in range(MAX_SLOTS - 1):
            self.assertEqual(system.request("grant", 0, VAULT, READ)[0], OK)
        self.assertEqual(system.request("grant", 0, VAULT, READ | WRITE), (OK, MAX_SLOTS))
        self.assertEqual(system.request("revoke", 0, 1)[0], OK)
        self.assertEqual(system.access(VAULT, 0), READ | WRITE)
        self.assertEqual(system.problems(), [])
        for request in (("grant", SCRATCH, READ), ("mint", INTERNAL, WRITE | CALL, 200)):
            system = System()
            for _ in range(MAX_SLOTS - 1):
                self.assertEqual(system.request("grant", 0, VAULT, READ)[0], OK)
            self.assertEqual(system.request(request[0], 0, *request[1:]), (OK, MAX_SLOTS))
            self.assertEqual(system.problems(), [], request)
            self.assertEqual(system.request("revoke", 0, MAX_SLOTS)[0], OK)
            self.assertEqual(system.problems(), [], request)


class WhatTheCoreNeverAsks(unittest.TestCase):
    """The core checks each request before it calls the platform layer, which checks again.
    Requests through the core therefore do not reach these checks."""

    def setUp(self):
        self.system = System()
        self.before = [self.system.caps(domain) for domain in range(CLIENTS.stop + 1)]

    def plat(self, name, *args):
        return getattr(self.system.lib, f"agentic_plat_{name}")(*args)

    def assert_nothing_changed(self, what):
        self.assertEqual([self.system.caps(d) for d in range(CLIENTS.stop + 1)], self.before, what)
        self.assertEqual(self.system.problems(), [], what)

    def test_installations_that_are_refused(self):
        client, server = CLIENTS[0], SERVERS[0]
        for holder, target, rights, badge in (
                (client, NET, READ | CALL, 200), (client, NET, GRANT | CALL, 200),
                (client, NET, CALL, 0), (client, NET, CALL, 256), (server, NET, CALL, 200),
                (client, VAULT, READ | CALL, 0), (client, VAULT, WRITE, 0), (client, VAULT, READ | GRANT, 0),
                (server, VAULT, READ, 0), (server, VAULT, 0, 0), (server, SHARED, READ, 0),
                (client, SCRATCH, READ | GRANT, 0), (client, OBJECTS, READ, 0)):
            what = (holder, target, rights, badge)
            self.assertFalse(self.plat("install", holder, 1, target, rights, badge), what)
            self.assertFalse(self.plat("revoke", holder, 1), what)
            self.assert_nothing_changed(what)

    def test_no_slot_is_revoked_twice(self):
        for target, rights in ((NET, CALL), (VAULT, READ), (SCRATCH, READ)):
            self.assertTrue(self.plat("install", 0, 1, target, rights, 200), target)
            self.assertTrue(self.plat("revoke", 0, 1), target)
            self.assertFalse(self.plat("revoke", 0, 1), target)
            self.assertFalse(self.plat("narrow", 0, 1, 0), target)
            self.assert_nothing_changed(target)

    def test_a_change_never_adds_a_kind_of_right(self):
        for change in ("narrow", "cut_off"):
            for target, had, wanted in ((NET, CALL, READ), (NET, CALL, GRANT), (NET, CALL, CALL | READ),
                                        (NET, CALL, CALL | GRANT), (VAULT, READ, READ | CALL),
                                        (SCRATCH, READ, READ | CALL), (SCRATCH, READ, GRANT)):
                self.setUp()
                self.assertTrue(self.plat("install", 0, 1, target, had, 200))
                before = self.system.caps(0), self.system.access(VAULT, 0)
                self.assertFalse(self.plat(change, 0, 1, wanted), (change, target, wanted))
                self.assertEqual((self.system.caps(0), self.system.access(VAULT, 0)), before)

    def test_a_store_that_would_be_left_with_write_alone_is_unmapped(self):
        self.assertTrue(self.plat("install", 0, 1, VAULT, READ | WRITE, 0))
        self.assertFalse(self.plat("narrow", 0, 1, WRITE))
        self.assertEqual(self.system.access(VAULT, 0), 0)

    def test_pages_and_servers_that_do_not_exist(self):
        for name, *args in (("map", SERVERS[0], VAULT, READ), ("map", 0, SCRATCH, WRITE), ("map", 0, NET, READ),
                            ("unmap", SERVERS[0], VAULT), ("unmap", 0, NET), ("wipe", NET), ("wipe", VAULT),
                            ("suspend", MAX_DOMAINS - 1), ("resume", MAX_DOMAINS - 1),
                            ("ask_server", SCRATCH, 0, True, True)):
            self.assertFalse(self.plat(name, *args), (name, args))
            self.assert_nothing_changed((name, args))

    def test_a_description_beyond_the_tables_is_left_out(self):
        def describe_too_much():
            for objects, domain in ((MAX_OBJECTS, 0), (0, MAX_DOMAINS), (MAX_OBJECTS, MAX_DOMAINS)):
                self.plat("set_frame", objects, domain, 1, 1, 0)
            self.plat("set_tcb", MAX_DOMAINS, 1)
            self.plat("set_cspace", MAX_DOMAINS, 1, 8, 64)
            self.plat("set_buffer", MAX_OBJECTS, None)
            self.plat("set_store", MAX_OBJECTS)
            self.plat("set_endpoint", MAX_OBJECTS, 1, 1, None)
            for _ in range(MAX_FREE_SLOTS + 1):
                self.plat("add_slot", 1)
            return 0
        self.assertEqual(in_child(describe_too_much), 0)
        # A CNode that ends before the last slot for grants does not replace the one it has.
        self.plat("set_cspace", 0, 1, 7, 64)
        self.plat("set_cspace", 0, 1, 8, 128)
        self.assertTrue(self.plat("install", 0, 1, NET, CALL, 200))


class FailedCalls(unittest.TestCase):
    """The kernel refuses calls. The monitor has to report it, and no domain may go on
    running with more than the monitor has on record."""

    def fail_from(self, system, seed, nth, count=1):
        def action():
            rng = random.Random(seed)
            system.disturb(rng)
            request = system.random_request(rng)
            before = system.lib.kernel_calls()
            system.lib.kernel_fail(nth, nth + count - 1)
            status, _ = system.request(*request)
            if system.lib.kernel_calls() - before < nth:
                return NOT_REACHED
            system.lib.kernel_fail(0, 0)
            found = [] if status in (KERNEL_ERROR, CLEANUP_FAILED) else [f"status {status}"]
            found += system.problems()
            for _ in range(5):  # what a failure leaves behind must not matter later
                found += system.problems() if system.step(rng) else []
            if found:
                print(f"seed {seed}, {count} from call {nth} of {request} fail: {found}", file=sys.stderr, flush=True)
            return WRONG if found else 0
        return in_child(action)

    def test_every_single_failure(self):
        failures = 0
        for seed in range(250):
            rng, system = random.Random(seed), System(("x86", "arm")[seed % 2])
            for _ in range(rng.randint(0, 15)):
                system.step(rng)
            nth = 1
            while (status := self.fail_from(system, seed, nth)) != NOT_REACHED:
                # The monitor stops the system if it cannot get its priority back.
                self.assertIn(status, (0, FATAL_AT_LOW_PRIORITY), (seed, nth))
                failures += 1
                nth += 1
        self.assertGreater(failures, 250)

    def test_several_failures_in_a_row(self):
        """The undo of a failed change can fail too. Without a way to stop a domain, nothing
        could be promised then."""
        failures = 0
        for seed in range(150):
            rng, system = random.Random(seed), System(("x86", "arm")[seed % 2])
            system.lib.kernel_can_stop()
            system.stops_unseen = True
            for _ in range(rng.randint(0, 15)):
                system.step(rng)
            for count in (2, 3, 100):
                nth = 1
                while (status := self.fail_from(system, seed, nth, count)) != NOT_REACHED:
                    self.assertIn(status, (0, FATAL, FATAL_AT_LOW_PRIORITY), (seed, nth, count))
                    failures += 1
                    nth += 1
        self.assertGreater(failures, 500)

    def test_a_slot_is_lost_only_while_it_is_in_use(self):
        """The copy for the domain fails. The monitor takes its own copy back and can use the
        slot again. If that fails too, it has to use another one."""
        for last, spare in ((2, GRANT_SLOTS), (4, GRANT_SLOTS - 1)):
            system = System()
            system.stops_unseen = True
            system.lib.kernel_fail(2, 2)
            if last == 4:  # the copy fails, the revocation works, the deletion fails
                system.lib.kernel_fail_also(4)
            self.assertEqual(system.request("mint", 0, INTERNAL, CALL, 200)[0], KERNEL_ERROR)
            system.lib.kernel_fail(0, 0)
            granted = 0
            while system.request("mint", 1, INTERNAL, CALL, 201 + granted)[0] == OK:
                granted += 1
            self.assertEqual(granted, spare)

    def test_an_installation_that_cannot_be_undone(self):
        """The copy for calls is made. The copy for sends fails, and so does the undo."""
        system = System()
        system.stops_unseen = True
        system.lib.kernel_fail(3, 4)
        self.assertEqual(system.request("mint", 0, NET, WRITE | CALL, 200)[0], KERNEL_ERROR)
        system.lib.kernel_fail(0, 0)
        self.assertEqual([row[0] for row in system.caps(0)], [CALL_SLOT + 1])
        self.assertFalse(system.lib.kernel_runs(0))
        # It stays stopped, and the core learns of it when it tries to resume the domain.
        self.assertEqual(system.request("grant", 0, SCRATCH, READ), (OK, 1))
        self.assertEqual(system.request("mint", 0, INTERNAL, CALL, 201), (OK, 2))
        self.assertFalse(system.lib.core_failed(0))
        self.assertEqual(system.request("revoke", 0, 2)[0], CLEANUP_FAILED)
        self.assertTrue(system.lib.core_failed(0))
        self.assertFalse(system.lib.kernel_runs(0))


class WaitingForAServer(unittest.TestCase):
    def setUp(self):
        self.system = System()
        for domain in (0, 1):
            self.assertEqual(self.system.request("mint", domain, INTERNAL, CALL, 200 + domain), (OK, 1))

    def test_an_answer_counts_only_in_time(self):
        for delay, expected in ((0, OK), (90, OK), (150, CLEANUP_FAILED)):
            self.setUp()
            self.system.lib.kernel_servers(delay, False)
            self.assertEqual(self.system.request("revoke", 0, 1)[0], expected, delay)
            self.assertEqual(self.system.lib.kernel_runs(0), expected == OK, delay)
            self.assertEqual(self.system.problems(), [], delay)

    def test_the_server_is_asked_for_what_is_removed(self):
        for held, kept, steps in ((CALL, 0, DRAIN | ABORT), (WRITE, 0, DRAIN), (WRITE | CALL, WRITE, ABORT),
                                  (WRITE | CALL, CALL, DRAIN)):
            system = System()
            self.assertEqual(system.request("mint", 0, INTERNAL, held, 200), (OK, 1))
            self.assertEqual(system.request("narrow", 0, 1, kept)[0], OK)
            self.assertEqual(system.lib.kernel_asked(INTERNAL), steps, (held, kept))

    def test_a_refusal_is_a_failure(self):
        self.system.lib.kernel_servers(0, True)
        self.assertEqual(self.system.request("revoke", 0, 1)[0], CLEANUP_FAILED)
        self.assertFalse(self.system.lib.kernel_runs(0))

    def test_a_late_answer_is_not_taken_for_the_next(self):
        self.system.lib.kernel_servers(150, False)
        self.assertEqual(self.system.request("revoke", 0, 1)[0], CLEANUP_FAILED)
        # The answer to that comes while the monitor waits for this one.
        self.assertEqual(self.system.request("revoke", 1, 1)[0], CLEANUP_FAILED)
        self.assertFalse(self.system.lib.kernel_runs(1))


class Start(unittest.TestCase):
    """start.c refuses a system that differs from its description."""

    def start(self, change=None):
        def action():
            system = System(start=False)
            if change:
                change(system.lib)
            system.lib.monitor_main()
            return 0 if system.lib.kernel_ready() else WRONG
        return in_child(action)

    def test_a_system_as_described_starts(self):
        self.assertEqual(self.start(), 0)
        self.assertEqual(System().problems(), [])

    def test_the_core_is_told_what_the_description_says(self):
        for page in (*BUFFERS, *STORES):  # every domain has a place for every page
            for domain in CLIENTS:
                self.assertEqual(System().request("grant", domain, page, READ)[0], OK, (page, domain))
        for no_labels in (False, True):
            system = System(start=False)
            if no_labels:
                system.lib.kernel_no_labels()
            system.lib.monitor_main()
            for tool, rights, badge in ((NET, CALL, 1), (INBOX, CALL, 61)):  # these select a buffer
                self.assertEqual(system.request("mint", 0, tool, rights, badge)[0], DENIED)
            for target, taint in ((SCRATCH, 0), (PRIVATE, 1), (PEOPLE, 3)):
                self.assertEqual(system.request("grant", 0, target, READ)[0], OK)
                self.assertEqual(system.lib.core_taint(0), 0 if no_labels else taint, target)
            for tool, status in ((INTERNAL, OK), (NET, OK if no_labels else DENIED)):
                self.assertEqual(system.request("mint", 0, tool, CALL, 200)[0], status, tool)

    def test_a_description_that_the_core_refuses(self):
        for target in (SCRATCH, CLEAN):  # the first object and the last
            self.assertEqual(self.start(lambda lib: lib.kernel_unknown_server(target)), FATAL)
        for target in (SCRATCH, NET):
            self.assertEqual(self.start(lambda lib: lib.kernel_impossible_badges(target)), FATAL)

    def test_a_domain_that_has_run(self):
        for domain in (*CLIENTS, *SERVERS):
            self.assertEqual(self.start(lambda lib: lib.kernel_move_counter(domain)), FATAL, domain)

    def test_a_capability_too_many_or_too_few(self):
        self.assertEqual(self.start(lambda lib: lib.kernel_spare_cap(100)), FATAL)
        self.assertEqual(self.start(lambda lib: lib.kernel_spare_cap(127)), FATAL)  # the last slot
        self.assertEqual(self.start(lambda lib: lib.kernel_lose_cap(3)), FATAL)

    def test_a_kernel_call_that_fails(self):
        system = System()
        for nth in range(1, system.lib.kernel_calls() + 1):
            self.assertEqual(self.start(lambda lib: lib.kernel_fail(nth, nth)), FATAL, nth)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--runs", type=int, help="random runs, in place of the tests")
    parser.add_argument("--seed", type=int, default=1000)
    args = parser.parse_args()
    if args.runs is None:
        unittest.main(argv=sys.argv[:1])
    setUpModule()
    try:
        for seed in range(args.seed, args.seed + args.runs):
            random_run(unittest.TestCase(), seed, ("x86", "arm")[seed % 2])
        print(f"{args.runs} runs, no difference between the kernel and the core")
    finally:
        tearDownModule()


if __name__ == "__main__":
    main()
