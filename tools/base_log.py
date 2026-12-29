"""Inspect a historical base run. A log is neither a proof of execution nor a new calculation."""
from __future__ import annotations

import argparse
from datetime import datetime, timedelta
import json
from pathlib import Path
import tempfile

from . import replay_log as log, replay_plan as plan
from .atlas.network import networks, pathkey
from .towpath import ROOT, require, sha


BASE = "5d013e6df5b4010b6eebabb51ad3b87ce39bebdc"
SEAL = "9ea6320cd75c3c948088f81749c12a58e06b108e0c997870e61acc69a6a7d045"
HISTORY = "0d33a4b8f6eaa275498b0614dcb5258579cf22829caf71050c57e4c8b92689ed"
EXTRA = "ef88d75ab17e7dc38705818b6935ed364a3e3c7c66560887d0bd4aefc9384434"
UNFINISHED = "flow.strake6a.V_67_114_121_138_60_1"
GAP = "flow.foundry6.highB2"


def read(name, key):
    b = (ROOT/"book/runs"/name).read_bytes()
    require(sha(b) == key, "base archive changed: "+name)
    return json.loads(b)


def manifest(jobs):
    """Count declared frontiers, not files present on the reader's machine."""
    tables = networks()
    emitted = set()
    for j in jobs:
        if j.kind != "flow":
            continue
        for r in tables[j.group]["jobs"][j.key]["outputs"].values():
            emitted.add((j.group, pathkey(r), r["size"]))
    return [len(emitted), sum(k[2] for k in emitted)]


def when(value):
    t = datetime.fromisoformat(value)
    require(t.utcoffset() == timedelta(0), "expected UTC")
    return t


def normal(s):
    """Only the elapsed field of completed flow stages is variable in the two checks."""
    return [r.rsplit(" ", 1)[0] if r.startswith(("Compared ", "Rebuilt ")) else r
            for r in s.splitlines()]


def record(row, j, out):
    name, reuse, begin, end, elapsed, digest, stdout = row
    require(name == j.name and type(reuse) is int and reuse in (0, 1), "wrong base receipt")
    require(type(elapsed) is int and elapsed >= 0 and type(stdout) is str and stdout.isascii(),
            "malformed base receipt")
    out.write_bytes(stdout.encode("ascii"))
    require(log.inspected(out, j) == digest, "base log digest: "+name)
    seconds = (when(end)-when(begin)).total_seconds()
    require(seconds >= 0, "reversed UTC interval")
    return round(seconds*100)-elapsed


def inspect(data, extra):
    jobs = plan.select()
    require(data["commit"] == BASE and data["source"] == SEAL, "wrong base source")
    seal = dict(schema=1, input=data["source"], plan=plan.describe(jobs),
                smoke=False, lean=None, tools=data["environment"])
    require(sha(log.as_bytes(seal)) == data["run"], "wrong job graph or environment")
    require(manifest(jobs) == data["cache"], "wrong frontier manifest")
    rows = data["rows"]
    require(len(rows) == len(jobs) == 774, "incomplete base run")
    require(all(type(row) is list and len(row) == 7 for row in [*rows, *extra]),
            "base log fields")
    require([r[0] for r in extra] == [GAP, UNFINISHED], "cross-check scope")
    seen, copied, gaps, elapsed = {}, set(), {}, 0
    with tempfile.TemporaryDirectory(prefix="base-log-") as tmp:
        out = Path(tmp)/"stdout"
        for j, row in zip(jobs, rows):
            residual = record(row, j, out)
            if abs(residual) > 100:
                gaps[j.name] = residual
            require(j.name not in seen and set(j.needs) <= seen.keys(), "base dependency")
            require(all(when(seen[k][3]) <= when(row[2]) for k in j.needs), "parent order")
            if row[1]:
                require(set(j.needs) <= copied, "resumed child without parent")
                copied.add(j.name)
            require(when(row[3]) <= when(data["closed"]), "unclosed work")
            elapsed += row[4]
            seen[j.name] = row
        require(len(copied) == 651 and UNFINISHED not in copied, "incorrect resume inventory")
        require(gaps == {GAP: 2654829}, "unreported clock difference")
        require(max(when(r[3]) for r in rows if r[1]) <= min(when(r[2]) for r in rows if not r[1]),
                "overlap across resume")
        match = {j.name: j for j in jobs}
        last = when(data["closed"])
        for entry in extra:
            name = entry[0]
            require(not entry[1] and abs(record(entry, match[name], out)) <= 100,
                    "second run or clock")
            require(last <= when(entry[2]), "second run order")
            last = when(entry[3])
            require(normal(entry[-1]) == normal(seen[name][-1]), "different second run")
        name, digest, partial = data["incomplete"]
        require(name == UNFINISHED and sha(partial.encode("ascii")) == digest, "fragment")
        require(normal(partial) == normal(seen[name][-1])[:5] and
                partial.splitlines()[-1] == "Run strake6a V_67_114_121_138_60_1 audit",
                "unexpected fragment result")
    return len(seen), len(copied), len(seen)-len(copied), elapsed


def check():
    return inspect(read("base.json", HISTORY), read("repeat.json", EXTRA))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tree", type=Path, help="optional independent extracted tree at "+BASE)
    args = p.parse_args()
    if args.tree:
        require(log.sources(args.tree.resolve()) == SEAL, "not the recorded source")
        print("Historical source files match.")
    n, reused, new, summed = check()
    print(f"Inspected {n} logs, {reused} from the first part and {new} from the continuation.")
    print(f"Sum of monotonic durations: {summed/100:.2f}s, NOT wall or gameplay time.")
    print("One clock discrepancy and one interrupted log; separate full logs for both.")
    print("No C++ tasks executed by this command.")


if __name__ == "__main__":
    main()
