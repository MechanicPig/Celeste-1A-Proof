"""Raise the short R3 fee by re-dating the entire necessary-projection chain."""
from __future__ import annotations

import argparse
import json
import subprocess
from pathlib import Path
import tempfile

from . import pier
from .network import networks, order, run, compile_program, load_frontier
from .store import ROOT, raw, require, sha
from .spool import stream

INDEX = "fb75c0452b8af87646fde556cfc0a2d4962ffdb02b98f7dd36e53cd04dfdbc77"
BASE = ("eaves3b", "rim3b", "pane3b", "quad3b", "eve3b", "stern3b")
STEPS = tuple("up"+c for c in "ABCDEF")
LEAVES = ("noLock", "noSign", "rise")
NAMES = STEPS + LEAVES
FIRST = [84, 86, 90, 91, 91, 91]
LIVE = [75, 75, 50, 50, 43, 8]


def build(key, role, base, latest=38):
    s = base.decode("ascii")
    if key == "upB" and role == "source":
        return stream(s).encode("ascii")
    if key in STEPS:
        return base
    require(key in LEAVES, "Rise program")
    if key != "noSign":
        line = "    int lo=-down(neg),hi=down(pos);"
        s = pier.replace(s, line, line + """
    if(a.r<=0)hi=min(0,hi);
    if(a.l<=0)lo=max(0,lo);""")
    if key != "noLock":
        line = "    s.u=45*YS+2;s.d=80*YS+1;"
        s = pier.replace(s, line, line + """
    if(day>=36&&day<=41&&x>=118&&x<=124&&y>=94&&y<=103)
        s.u=0;""")
    line = "        if(!z.a.i1&&!z.a.leg)continue;"
    s = pier.replace(s, line, line +
                     f'\n        if(day>=36&&day<={latest})req(phase(k)!=C,"pre-existing climb");')
    if key == "rise" and role == "source":
        # Visit day 92 explicitly, even on an empty frontier.
        s = pier.replace(s, "        if(dst->z.empty()&&!recordArcs)break;\n", "")
    return s.encode("ascii")


def assemble():
    data = (ROOT / "cases/rise/index.json").read_bytes()
    require(sha(data) == INDEX, "Rise receipts changed")
    idx = json.loads(data)
    jobs = networks()["lamina"]["jobs"]
    require(tuple(idx) == NAMES and not jobs.keys() & idx.keys(), "Rise scope")
    # Only top3b and tilt3b have long enough horizons (96,92).
    parent = "tilt3b"
    for i, key in enumerate(NAMES):
        j = idx[key]
        former = jobs[BASE[i] if key in STEPS else "signed3"]
        programs = {}
        args = ["cells", "92", "320", "0", "bank" if key in STEPS else "-", "-", "guide"]
        for role in (("source",) if key in LEAVES[:2] else ("source", "audit")):
            old = raw(former["programs"][role]["kernel"])
            code = build(key, role, old)
            require(sha(code) == j[role]["kernel"], "Rise reconstruction " + key + role)
            if role == "audit":
                code = pier.instrument(code)
            programs[role] = dict(kernel=code, ledger=j[role]["ledger"], flags=pier.FLAGS, args=args)
        supply = jobs[parent]["outputs"]["bank"]
        jobs[key] = dict(inputs=former["inputs"], parents={"guide": supply},
                         programs=programs, outputs=j.get("exports", {}))
        if key in STEPS:
            parent = key
    require(order(jobs, NAMES) == ["top3b", "tilt3b", *NAMES], "short ancestor")
    return jobs


def inspect(key, node):
    programs = node["programs"]
    roots = 75 if key in STEPS[:2] else 50
    src, a = pier.read_rows(programs["source"], 92, roots)
    goals = [int(s.split()[1]) for s in src if s.startswith("Goal ")]
    if key in LEAVES[:2]:
        require(goals == [92] and src[-1].startswith("Goal 92 275 5 "), "missing foil")
        return 0
    aud, b = pier.read_rows(programs["audit"], 92, roots)
    require(a == b and all(len(r) == 23 for r in a), "Rise counts")
    reply = aud[-1].split()
    require(reply[::2] == ["Cleared", "red", "tainted", "support", "terminal"], "Rise fields")
    edges, red, tainted, pages, exits = map(int, reply[1::2])
    require(edges >= roots + sum(sum(r[2:5]) for r in a) + exits and
            0 <= tainted <= sum(r[1] for r in a) and 0 <= red <= edges, "Rise total")
    if key in STEPS:
        i = STEPS.index(key)
        painted = [list(map(int, v.split()[1:])) for v in reversed(src) if v.startswith("V ")]
        require([v[:2] for v in painted] == [[t, r[1]] for t, r in enumerate(a)], "Rise dates")
        require(goals == list(range(FIRST[i], 93)) and exits > 0 and red > 0, "Rise transfer")
        require(painted[0][3] == LIVE[i] and src[-1] == f"root {LIVE[i]} {roots}", "Rise roots")
        require(pages == sum(v[2] for v in painted[1:]) and
                node["outputs"]["bank"]["size"] == 4*92 + 32*pages, "Rise packet shape")
    else:
        require(not goals and src[-1] == "excluded 92" and
                red == tainted == pages == exits == 0 and edges == 4602658, "climb path")
    return edges


def check():
    jobs = assemble()
    results = [inspect(key, jobs[key]) for key in NAMES]
    return dict(jobs=len(results), contributions=sum(results), end=results[-1])


def bill(z=None):
    z = pier.bill() if z is None else z
    fast = min(93 + 40, 138, 148)
    wide = min(88 + 40, 138, 148)
    four = min(z["first3"]+fast, 120+149+wide)
    change = four - z["first4"]
    require(four == 397 and change == 1, "Rise charge")
    out = dict(z)
    for key in ("first4", "first5", "firstK", "first9", "lower", "west"):
        out[key] += change
    out.update(ms=17*out["lower"], westMs=17*out["west"], gap=out["upper"]-out["lower"])
    return out


def challenge(jobs, cache):
    """Extending the 'no earlier Climb' assertion by one day must fail."""
    job = jobs["rise"]
    base = jobs["signed3"]["programs"]["source"]["kernel"]
    query = job["programs"]["source"]
    rows = raw(query["ledger"]).splitlines(keepends=True)
    bad = build("rise", "source", raw(base), latest=39)
    with tempfile.TemporaryDirectory(prefix="rise-control-") as tmp:
        work = Path(tmp)
        (work / "cells").write_bytes(raw(job["inputs"]["cells"]))
        load_frontier(cache, job["parents"]["guide"], work / "guide")
        exe = compile_program({**query, "kernel": bad}, work)
        result = subprocess.run(["prlimit", "--as=7500000000", "--", str(exe), *query["args"]],
                                cwd=work, capture_output=True, timeout=90)
        require(result.returncode == 4 and result.stderr == b"pre-existing climb\n" and
                result.stdout == b"".join(rows[:38]), "missing climb witness")
    print("Rejected overextended day-39 assertion after 38 unchanged rows.", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--export", type=Path)
    args = ap.parse_args()
    print("Rise ledger:", check(), flush=True)
    jobs = assemble()
    if args.export:
        args.export.mkdir()
        for k in NAMES:
            for role, prog in jobs[k]["programs"].items():
                (args.export / (k+"-"+role+".cpp")).write_bytes(prog["kernel"])
    if args.run:
        with tempfile.TemporaryDirectory(prefix="rise-") as tmp:
            cache = args.cache or Path(tmp)
            run("lamina", jobs, NAMES, cache)
            challenge(jobs, cache)
    print("Conditional on Pier and the R3 physical inclusions:", bill())


if __name__ == "__main__":
    main()
