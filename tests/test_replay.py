"""Fast integrity tests for the publisher-independent reproduction entry."""
from contextlib import redirect_stderr
from dataclasses import replace
import gzip
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from replicate import arguments, candidate, check_commands
from tools.replay_plan import (PARTS, FULL, MORE, describe, inventory, plan_order,
                               select, executable_groups)
from tools.replay_log import (check_cached, inspected, read, record, restore, sha,
                              sources, ticket_name)
from tools.towpath import Invalid


class Inventory(unittest.TestCase):
    def test_totals(self):
        plan = describe(inventory())
        self.assertEqual(plan["controllers"], FULL)
        self.assertEqual((plan["runs"], plan["flow_programs"], plan["auxiliary_cases"]),
                         (774, 533, 29))
        self.assertEqual([sum(1 for j in inventory() if j.fee == k) for k in PARTS],
                         [102, 37, 184, 73, 179, 13, 37, 142, 7])
        self.assertEqual(sum(map(int, PARTS)), 2671)

    def test_selected_support(self):
        for k in PARTS:
            group = select([k])
            self.assertEqual([j for j in inventory() if j.fee == k], list(group))
            done = set()
            for j in group:
                self.assertLessEqual(set(j.needs), done)
                done.add(j.name)
        self.assertEqual(len(select(smoke=True)), 3)

    def test_bill_assignment(self):
        group = {j.name: j for j in inventory()}
        self.assertIn("audit.linchpin6.sead", group["audit.casement6.awake"].needs)
        self.assertEqual(set(group["flow.prism2.x2"].supplied), {"base", "x1"})
        self.assertIn("tow.j2", group["tow.j3"].needs)
        self.assertIn("tow.postj", group["tow.j3"].needs)
        self.assertIn("tow.focusC", group["tow.j3"].needs)
        self.assertEqual(group["flow.passage.extended"].fee, "47")
        self.assertEqual(group["more.perturb12"].command[-1], "--all")

    def test_reject_open_graph(self):
        a, b = select(smoke=True)[:2]
        with self.assertRaises(Invalid):
            plan_order([a, a])
        with self.assertRaises(Invalid):
            plan_order([replace(a, needs=(b.name,))])
        with self.assertRaises(Invalid):
            plan_order([replace(a, needs=(b.name,)), replace(b, needs=(a.name,))])
        with self.assertRaises(Invalid):
            executable_groups(PARTS, "more", set(MORE) | {"unknown"})

    def test_options_cannot_expand_scope(self):
        self.assertTrue(arguments(["209", "--plan"]).plan)
        self.assertTrue(arguments(["--smoke"]).smoke)
        self.assertEqual(arguments([]).fees, [])
        for args in (["--all", "209"], ["--proofs", "319"], ["--smoke", "--all"],
                     ["47", "47"], ["2887"], ["--resume"], ["--json", "--all"],
                     ["--work", "existing"], ["--jobs", "0"]):
            with self.subTest(args=args), redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                arguments(args)
        self.assertEqual([k for k, _, _ in check_commands("lean", False)],
                         ["tests", "ledger", "archive"])
        self.assertEqual([k for k, _, _ in check_commands(None, True)], ["ledger"])

    def test_schedule(self):
        a = next(j for j in inventory() if j.name == "flow.prism2.base")
        b = next(j for j in inventory() if j.name == "flow.prism2.x1")
        c = select(smoke=True)[0]
        self.assertEqual(candidate([b, a], set(), [], 1), a)
        self.assertIsNone(candidate([b], {a.name}, [replace(a, slots=1)], 3))
        self.assertIsNone(candidate([c], set(), [replace(a, slots=28)], 2))
        self.assertEqual(candidate([c], set(), [replace(a, slots=1)], 2), c)


class Receipts(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.d = Path(temp.name)
        for p in ("done", "logs", "cache"):
            (self.d/p).mkdir()
        self.job = select(smoke=True)[0]

    def emit(self, j, register=False):
        f = self.d/"logs"/(j.name + ".example.log")
        text = [f"Supplied {j.group} {k}" for k in j.supplied]
        text.extend(s + " 10" for s in j.stamps)
        text.append(j.last)
        f.write_text("\n".join(text) + "\n", encoding="ascii")
        if register:
            record(ticket_name(self.d, j), {"key": "manifest", "returncode": 0,
                                           "job": j.name, "digest": inspected(f, j),
                                           "log": f.name})
        return f

    def test_independent_markers(self):
        for j in inventory():
            if j.kind == "more" or j in select(smoke=True):
                f = self.emit(j)
                inspected(f, j)
                raw = f.read_bytes()
                for altered in (raw.replace(j.stamps[0].encode(), b"wrong"),
                                raw.replace(j.last.encode(), b"not done"), raw + b"bad\n"):
                    f.write_bytes(altered)
                    with self.assertRaises(Invalid):
                        inspected(f, j)

    def test_cache_is_not_execution(self):
        j = next(j for j in inventory() if j.name == "flow.prism2.x2")
        f = self.emit(j)
        inflated = f.read_bytes().replace(b"Rebuilt prism2 x2", b"Supplied prism2 x2")
        f.write_bytes(inflated)
        with self.assertRaises(Invalid):
            inspected(f, j)

    def test_truncated_cache(self):
        j = select(smoke=True)[1]
        folder = self.d/"cache"/j.group
        folder.mkdir()
        ref = {"key": j.key, "id": sha(b"good"), "size": 4}
        contract = {j.group: {"jobs": {j.key: {"outputs": {"a": ref, "b": ref}}}}}
        f = folder/(ref["id"] + ".gz")
        with patch("tools.replay_log.networks", return_value=contract):
            f.write_bytes(gzip.compress(b"good"))
            self.assertEqual(check_cached(self.d, [j]), (1, 4))
            for payload in (b"surplus", b"bad!", b""):
                f.write_bytes(gzip.compress(payload))
                with self.assertRaises(Invalid):
                    check_cached(self.d, [j])

    def test_no_ticket_no_success(self):
        self.emit(self.job)
        self.assertEqual(restore(self.d, "manifest", [self.job]), set())
        f = self.emit(self.job, True)
        self.assertEqual(restore(self.d, "manifest", [self.job]), {self.job.name})
        with self.assertRaises(Invalid):
            restore(self.d, "other", [self.job])
        f.write_bytes(b"start\n" + f.read_bytes())
        with self.assertRaises(Invalid):
            restore(self.d, "manifest", [self.job])

    def test_missing_parent(self):
        j = next(j for j in inventory() if j.name == "flow.prism2.x2")
        self.emit(j, True)
        with self.assertRaises(Invalid):
            restore(self.d, "manifest", inventory())

    def test_immutability(self):
        f = self.d/"new.json"
        record(f, {"f": 1})
        with self.assertRaises(FileExistsError):
            record(f, {"f": 2})
        self.assertEqual(read(f), {"f": 1})

    def test_evidence_tree(self):
        for d in ("data", "derivations", "lean", "networks", "packages", "tables",
                  "cases", "tools", "tests"):
            (self.d/d).mkdir()
        before = sources(self.d)
        (self.d/"tools"/"x.pyc").write_bytes(b"non-source")
        self.assertEqual(sources(self.d), before)
        (self.d/"tables"/"body.lx").write_bytes(b"source")
        self.assertNotEqual(sources(self.d), before)


if __name__ == "__main__":
    unittest.main()
