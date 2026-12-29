"""Pier: price the first two upward handoffs; --run compiles the actual kernels."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import tempfile

from .network import networks, order, run
from .store import ROOT, raw, require, sha
from .west9 import check as west9
from ..prices import read_ledger, summarize

INDEX = "bf659abb581c2d231699f5e8f2f3b2e7a05c316720d01c1438078699a1ced94a"
NAMES = ("ink0", "ink1", "foil", "lip", "wake", "wind", "turn", "raw")
TOTALS = {"lip": 129129257, "wake": 189649225, "wind": 354226512, "turn": 85865339,
          "raw": 247022230, "bare": 899066066}
BARE = {"source": "391b2ee0898e5f7a7b38c2069abf390fea039cc746958a1e3874b2f4ea7f4a4f",
        "audit": "9245c9e66d3e863aaaa28938c04a1963c855004604ae0876b435eb9165040326"}
FLAGS = ["-ffp-contract=off", "-march=x86-64-v3"]
PARTS = {
    "wind": [(29, 57, "r/79 ax/370 ay/361 high jump u/150 half"),
             (62, 90, "u/150 d/320 ay/140 by/240 jump high kick")],
    "turn": [(25, 42, "r/79 ax/370 ay/361 high jump u/150 half"),
             (50, 86, "jump half high wr[0]/111 u/150 ay/226 r/90")],
}


def replace(s, a, b):
    require(s.count(a) == 1, "unknown source form: " + a)
    return s.replace(a, b)


def partition(lo, hi, terms):
    pushes = ''.join('push(a.' + field + ');' for field in terms.split())
    return """    if(day>=%d && day<=%d){
        // An optional partition. The cell still represents the whole joined box.
        key &= (K(1)<<30)-1;
        key |= K(a.grace)<<30;
        key |= K(a.clk)<<33;
        key |= K(a.leg+2*a.i1)<<37;
        unsigned h=1079U;
        auto push=[&](int t){h=(h^unsigned(t))*1103515245U + 12345U;};
        push(a.attack!=0);push(a.wr[0]!=0);
        %s
        h^=h>>13; h*=190081U; h^=h>>15;
        key|=K(h>>9)<<39;
    }
""" % (lo, hi, pushes)


def build(key, role, base):
    """All physics changes are here; the input is a frozen controller."""
    require(key in NAMES and role in ("source", "audit"), "Pier unit")
    s = base.decode("ascii")
    if key.startswith("ink"):
        # No earlier admission to f<=5 (including crouched) by Iris.
        # Now seek any marked admission on exactly that same line by 80.
        s = replace(s, "if(y<=EV){", "if(y<=EV){ if(!a.mark)return;")
        if role == "audit":
            s = replace(s, "stopAt==79", "stopAt==80")
    elif key == "raw":
        hit = "            auto ww=d<0?b.wr:b.wl;"
        s = replace(s, hit, hit + '\n            if(y<=10)req(ww[0]<=1295,"raw inbound");')
    elif key != "foil":
        at = "        swept(j,y,q,b);"
        s = replace(s, at, "        if(day>=20&&day<=29&&q==N&&y>=145&&y<=160&&x==108&&d<0&&j>=104)"
                    "for(auto& w:b.wr)w=cl(w,170*XS);\n" + at)
        if key != "lip":
            s = replace(s, "for(int m=0;m<2;m++){", "for(int m=0;m<1;m++){")
        if key in PARTS:
            at = "    key=(key&~(K(1)<<62))"
            split = "".join(partition(*row) for row in PARTS[key])
            s = replace(s, at, split + at)
    return s.encode("ascii")


def inventory():
    data = (ROOT / "cases/pier/index.json").read_bytes()
    require(sha(data) == INDEX, "Pier receipts changed")
    return json.loads(data)


def instrument(code):
    """Reconcile the independent incoming-edge count with actual insertions.

    trans[0] counts calls BEFORE choosing a snap and trans[1] counts even
    discarded sweeps. Neither is an insertion counter.
    """
    s = code.decode("ascii")
    s = replace(s, "long long trans[5];", "long long trans[5];\nuint64_t pushed=0;")
    at = "    for(day=1;day<=stopAt;day++){"
    s = replace(s, at, "    pushed=src->z.size();\n" + at)
    for prefix in ["    firstTab.put(", "    lastTab.put(", "    dst->put("]:
        s = replace(s, prefix, "    ++pushed;\n" + prefix)
    at = '    cout<<"Cleared "'
    return replace(s, at, '    req(pushed+exits==probed,"insertions");\n' + at).encode("ascii")


def assemble():
    """No external paths or commands in the patch format. Freeze every final source."""
    iris = json.loads((ROOT / "packages/iris1.json").read_bytes())["tasks"]
    jobs = networks()["lamina"]["jobs"]
    idx = inventory()
    require(tuple(idx) == NAMES and not jobs.keys() & idx.keys(), "Pier scope")
    for key, slot in idx.items():
        parents = {}
        programs = {}
        ink = key.startswith("ink")
        if ink:
            inputs = {"cells": iris["before0"]["inputs"]["g"]}
            if key == "ink1":
                parents["guide"] = jobs["ink0"]["outputs"]["bits"]
        elif key == "raw":
            inputs = jobs["pass2"]["inputs"]
        else:
            inputs = jobs["roof2"]["inputs"]
            parent = {"wind": "wake", "turn": "wind", "wake": "wing2b"}.get(key, "tow2b")
            parents["guide"] = jobs[parent]["outputs"]["bank"]
        outputs = slot.get("exports", {})
        for role in (("source",) if key == "foil" else ("source", "audit")):
            spec = slot[role]
            gen = role == "source"
            if ink:
                old = iris[("before" if gen else "after") + key[-1]]
                # Stored runs have only insignificant end-of-line spaces removed.
                base = raw(old["kernel"])
                base = b"\n".join(t.rstrip(b" ") for t in base.split(b"\n"))
                args = ["cells", "80", "64" if key == "ink0" else "67"]
                if gen:
                    args += ["0"]
                args += ["bits", "guide" if parents else "-", "colors"]
            else:
                old = jobs["pass2" if key == "raw" else "roof2"]["programs"][role]
                base = raw(old["kernel"])
                if key == "raw":
                    args = old["args"]
                else:
                    days = 102 if key in ("foil", "lip") else 103
                    args = ["cells", str(days), "320", "0", "bank" if outputs else "-", "-", "guide"]
            code = build(key, role, base)
            require(sha(code) == spec["kernel"], f"{key} {role} reconstruction")
            if role == "audit" and not ink:
                code = instrument(code)
            programs[role] = {"kernel": code, "ledger": spec["ledger"], "flags": FLAGS, "args": args}
        jobs[key] = dict(inputs=inputs, parents=parents, programs=programs, outputs=outputs)
    require("bare" not in jobs, "duplicate bare")
    bare = jobs["bare"] = {**jobs["turn"], "parents": jobs["wake"]["parents"],
                           "programs": {}}
    for role, digest in BARE.items():
        ledger = dict(id=digest, file=f"cases/pier/bare-{role}.out")
        bare["programs"][role] = {**jobs["turn"]["programs"][role], "ledger": ledger}
    order(jobs, (*NAMES, "bare"))
    return jobs


def geometry(board):
    """Check the replacement's entire integer footprint, not just spring-centre distance."""
    lines = board.decode("ascii").splitlines()
    n = int(lines[0])
    rows = lines[1+n:]
    require(n == 3 and len(rows) == 33 and all(len(r) == 46 and set(r) <= set("01") for r in rows),
            "Pier geometry format")

    def blocked(x, y, height):
        return any(rows[(j+24)//8][(i+24)//8] == "1"
                   for i in range(x-4, x+4) for j in range(y-height, y))

    cells = [(x, y, h) for x in range(104, 109) for y in range(140, 161) for h in (6, 11)]
    require(not any(blocked(*p) for p in cells), "west step obstructed")
    require(all(blocked(x, 161, h) for x in range(104, 109) for h in (6, 11)), "floor")
    require(all(blocked(109, y, h) for y in range(145, 161) for h in (6, 11)), "east wall")
    # Hurtbox is at most as wide as the body. The stationary floor spring
    # occupies [112,128), so even x=108 has no positive horizontal overlap.
    require(all(x+4 <= 112 for x, _, _ in cells), "spring overlap")
    return len(cells)


def read_rows(program, days, roots):
    lines = raw(program["ledger"]).decode("ascii").splitlines()
    rows = [list(map(int, v.split())) for v in lines if v[0].isdigit()]
    require([v[0] for v in rows] == list(range(1, days+1)) and rows[0][1] == roots and
            all(x[4] == y[1] for x, y in zip(rows, rows[1:])), "Pier calendar")
    return lines, rows


def receipt(key, node):
    ink = key.startswith("ink")
    roots = 1 if ink else (66 if key in ("wake", "wind", "turn", "bare") else 99)
    days = 80 if ink else (108 if key == "raw" else 102 if key in ("foil", "lip") else 103)
    programs = node["programs"]
    lines, rows = read_rows(programs["source"], days, roots)
    alarms = [int(v.split()[1]) for v in lines if v.startswith("Goal ")]
    require(alarms == {"foil": [102], "ink0": [79, 80], "wake": [103],
                       "wind": [103]}.get(key, []), "Pier admissions " + key)
    if key == "foil":
        require(lines[-1].startswith("Goal 102 ") and not node["outputs"], "missing control")
        return 0
    checks, run_rows = read_rows(programs["audit"], days, roots)
    require(all(a[:5] == b[:5] for a, b in zip(rows, run_rows)), "stage mismatch " + key)
    if not ink:
        require(rows == run_rows and all(len(z) == 23 for z in rows), "account mismatch")
    exports = node["outputs"]
    if exports:
        live = [list(map(int, v.split()[1:])) for v in reversed(lines) if v.startswith("V ")]
        require([v[:2] for v in live] == [[i, v[1]] for i, v in enumerate(rows)],
                "reverse dates")
        keep = int(key != "ink1")*roots
        require(lines[-1] == (f"root {keep}" if ink else f"root {keep} {roots}") and
                live[0][3] == keep, "root return")
        count = sum(v[2] for v in live[1:])
        if ink:
            colors = sum(4+(n+7)//8 for r in rows for n in r[1:4])
            require(exports["colors"]["size"] == colors and exports["bits"]["both"]
                    and exports["bits"]["size"] == 4*(days+count), "Iris archive")
            require([r[5] for r in run_rows] == [v[2] for v in live], "paint census")
            totals = run_rows[-1][6:]
            require(list(map(int, checks[-1].split()[1:])) == [keep, *totals], "Iris ledger")
            if not keep:
                require(totals[2] == 0 and totals[0] == totals[1] and count == 0, "mark survives")
            return totals[0]
        require(exports["bank"]["size"] == 4*days + 32*count, "StampL length")
    else:
        count = 0
        require(lines[-1] == f"excluded {days}", "Pier open leaf")
    last = checks[-1].split()
    require(last[::2] == ["Cleared", "red", "tainted", "support", "terminal"], "audit fields")
    edges, red, tainted, pages, exits = map(int, last[1::2])
    require(pages == count and 0 <= tainted <= sum(r[1] for r in rows)
            and 0 <= red <= edges and edges == TOTALS[key] and
            edges >= roots + sum(sum(r[2:5]) for r in rows) + exits,
            "audit totals " + key)
    if not exports:
        require(red == tainted == exits == 0, "nonempty leaf " + key)
    else:
        require(exits > 0 and red > 0, "vacuous necessity test " + key)
    return edges


def check():
    jobs = assemble()
    cells = geometry(raw(jobs["lip"]["inputs"]["cells"]))
    payments = {k: receipt(k, jobs[k]) for k in NAMES}
    direct = receipt("bare", jobs["bare"])
    # Lock the pre-clip audit to the *same* dates, populations and expenses
    # as pass2; a changed reply needs a new proof, not a looser tolerance.
    for role, prog in jobs["raw"]["programs"].items():
        require(raw(prog["ledger"]) == raw(jobs["pass2"]["programs"][role]["ledger"]),
                "handoff drift " + role)
    return {"body placements": cells, "jobs": len(payments),
            "forward contributions": sum(payments.values()), "direct control": direct}


def bill(ledger=None, west=None):
    z = summarize(read_ledger()) if ledger is None else ledger
    w = west9() if west is None else west
    first = 80 + 40
    cheap = min(104 + 40, 28-2+84+40, 3*37+7+33-2)
    all_inlets = min(103 + 40, 28-2+84+40, 3*37+7+33-2)
    # A slow run cannot claim the faster exit on room 2 without
    # paying the *same history's* room 1 fee.
    two = min(first+cheap, first+1+all_inlets)
    early = min(92+40, 138, 148)
    broad = min(88+40, 138, 148)
    four = min(two+early, first+149+broad)
    five = four + 233
    k = five + (z["firstK"] - 627)
    nine = k + z["K9"]
    price = nine + z["after9"][0]
    west_first = nine + (w["west"] - z["first9"])
    require([two, four, five, k, nine, price, west_first] ==
            [264, 396, 629, 948, 1723, 2673, 2728], "Pier bill")
    return dict(first3=two, first4=four, first5=five, firstK=k, first9=nine,
                lower=price, ms=price*17, west=west_first, westMs=west_first*17,
                upper=z["upper"], gap=z["upper"]-price, optimal=False)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--run", action="store_true", help="rebuild all eight updates")
    ap.add_argument("--direct", action="store_true", help="add the large bypass of wake and wind")
    ap.add_argument("--export", type=Path, help="emit the reconstructed sources to a NEW directory")
    args = ap.parse_args()
    print("Receipt checks:", check(), flush=True)
    jobs = assemble()
    if args.export:
        args.export.mkdir()
        for k in (*NAMES, "bare"):
            for role, p in jobs[k]["programs"].items():
                (args.export / (k + "-" + role + ".cpp")).write_bytes(p["kernel"])
    if args.run:
        with tempfile.TemporaryDirectory(prefix="pier-") as tmp:
            run("lamina", jobs, (*NAMES, "bare") if args.direct else NAMES, args.cache or Path(tmp))
    print("Conditional on the physical inclusions:", bill())


if __name__ == "__main__":
    main()
