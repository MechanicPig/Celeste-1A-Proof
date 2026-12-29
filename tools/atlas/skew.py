"""A cost curve on two doors, a split of a continuous velocity interval, and a late branch."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import tempfile

from . import pier, rise
from .network import networks, order, run
from .store import ROOT, raw, sha, require
from .spool import stream

INDEX = {
    "early": "75dadf5d297e21eda4844c91c51809fb64a8bde83e314c51782d818e4481b917",
    "along": "5387089e3d3bcc30f8d510e09c1ad64f2cd5e3885c0126688de004cca2f44e29",
    "late": "b68d7cbbc47429ed361583d203ec43941fdad6257aa4cf97a76802477a1a0814",
}
EARLY = tuple("ink"+str(i) for i in range(4))
BANKS = tuple("line"+v for v in "ABCDEFGHIJKLM")
FIRST = (97, 97, 97, 101, 101, 101, 103, 103, 103, 104, 104, 104, 104)
BASE = ("lens2b", "front2b", "arch2b", "cross2b", "leaf2b", "wing2b")
ALONG = BANKS + ("loose", "leanRay")
GROUPS = {"early": EARLY, "along": ALONG, "late": ("longWay",)}
BASEKEY = "    key=(key&~(K(1)<<62))"

PARTS = {
    "a": "jump half high wr[0]/111 u/150 ay/226 r/90",
    "v": "u/150 d/320 ay/140 by/240 jump high kick",
    "p": "r/79 ax/370 ay/361 high jump u/150 half",
    "t": "r/105 wr[0]/122 u/460 ay/605 high jump half",
    "x": "r/38 l/73 wr[0]/39 wr[1]/42 ax/544 bx/720 refund",
    "f": "r/50 l/65 ax/270 bx/360 wr[0]/44 wr[2]/65 u/249 ay/270 jump high half",
}
CUTS = {
    "lineH": "a34:54 v63:88",
    "lineI": "p30:46 f51:82",
    "lineJ": "p24:36 a37:62 v69:99",
    "lineK": "v24:46 p47:70",
    "lineL": "t17:34 f37:62 p69:98",
    "lineM": "x22:34 f35:54 v72:91",
    "longWay": "v17:36 p41:60",
}


def refine(s, key):
    cuts = []
    for spec in CUTS[key].split():
        lo, hi = map(int, spec[1:].split(":"))
        cuts.append(pier.partition(lo, hi, PARTS[spec[0]]))
    return pier.replace(s, BASEKEY, "".join(cuts)+BASEKEY)


def ray(s):
    s = pier.replace(s, BASEKEY, """    if(q==B&&day>=23&&day<=45){
        key&=(K(1)<<30)-1;
        key|=K(a.grace)<<30;
        key|=K(a.leg+2*a.i1)<<33;
        key|=K(a.r+30000)<<35;
        key|=K((a.l+30000)%2048)<<51;
    }
""" + BASEKEY)
    return pier.replace(s, "            v.u=10183;v.d=-10182;prepare(x,y,B,v);",
                        """            v.u=10183;v.d=-10182;
            if(sign==1&&day>=23&&day<=35){
                int low=-v.l;
                req(low<=v.r,"wind");
                while(low<=v.r){
                    Sky u=v;
                    int top=low>=3000?v.r:cl(v.r,low+54);
                    u.r=top;u.l=-low;prepare(x,y,B,u);
                    if(top==v.r)break;
                    low=top;
                }
            }else prepare(x,y,B,v);""")


def build(key, role, base):
    s = base.decode("ascii")
    if key in EARLY:
        s = "\n".join(x.rstrip(" ") for x in s.split("\n"))
        s = pier.replace(s, "if(y<=EV){", "if(y<=EV){ if(!a.mark&&!a.charged&&q!=F)return;")
        if role == "audit":
            s = pier.replace(s, "stopAt==79", "stopAt==82")
    if key in ALONG[6:]:
        # Same spring guard and 66 roots as Pier, no optional split yet.
        s = pier.build("wake", role, base).decode("ascii")
        h = "    int lo=-down(neg),hi=down(pos);"
        v = "    int lo=-down(dn),hi=down(up);"
        s = pier.replace(s, h, h + """
    if(a.r<=0)hi=min(0,hi);
    if(a.l<=0)lo=max(0,lo);""")
        s = pier.replace(s, v, v + """
    if(a.u<=0)hi=min(0,hi);
    if(a.d<=0)lo=max(0,lo);""")
    if key in CUTS:
        s = refine(s, key)
    if key == "leanRay":
        s = ray(s)
        if role == "source":
            s = pier.replace(s, "        if(dst->z.empty()&&!recordArcs)break;\n", "")
    if key in ("lineD", "lineF", "lineI") and role == "source":
        s = stream(s)
    return s.encode("ascii")


def date(key):
    if key in EARLY:
        return 82, 1
    if key == "longWay":
        return 88, 75
    i = ALONG.index(key)
    return 105 if i < 3 else 104, 99 if i < 6 else 66


def assemble(group):
    b = (ROOT / ("cases/skew/"+group+"/index.json")).read_bytes()
    require(sha(b) == INDEX[group], "Skew index altered")
    info = json.loads(b)
    iris = json.loads((ROOT / "packages/iris1.json").read_bytes())["tasks"]
    jobs = networks()["lamina"]["jobs"]
    require(tuple(info) == GROUPS[group] and not info.keys() & jobs.keys(), "Skew scope")
    parent = None
    for i, (key, entry) in enumerate(info.items()):
        programs = {}
        parents = {}
        outputs = entry.get("exports", {})
        days, _ = date(key)
        if key in EARLY:
            inputs = {"cells": iris["before0"]["inputs"]["g"]}
            if parent:
                parents["guide"] = jobs[parent]["outputs"]["bits"]
            outputs["bits"]["both"] = True
        else:
            ancestor = ("atrium3" if key == "longWay" else BASE[i] if i < 6 else "roof2")
            inputs = jobs[ancestor]["inputs"]
            if key == "longWay":
                parents = jobs[ancestor]["parents"]
            elif parent:
                parents["guide"] = jobs[parent]["outputs"]["bank"]
        for role in (("source",) if key == "loose" else ("source", "audit")):
            gen = role == "source"
            if key in EARLY:
                task = iris[("before" if gen else "after")+str(i)]
                args = ["cells", str(days), "67" if i == 1 else "64"]
                if gen:
                    args += ["0"]
                args += ["bits", "guide" if parent else "-", "colors"]
            else:
                task = jobs[ancestor]["programs"][role]
                args = ["cells", str(days), "320", "0", "bank" if outputs else "-",
                        "cut" if key == "lineA" else "-", "guide" if parents else "-"]
            code = build(key, role, raw(task["kernel"]))
            require(sha(code) == entry[role]["kernel"], "Skew source: "+key+" "+role)
            if not gen and key not in EARLY:
                code = pier.instrument(code)
            programs[role] = dict(kernel=code, ledger=entry[role]["ledger"], flags=pier.FLAGS, args=args)
        jobs[key] = dict(inputs=inputs, parents=parents, programs=programs, outputs=outputs)
        if key != "loose":
            parent = key
    order(jobs, GROUPS[group])
    return jobs


def inspect(key, job):
    days, roots = date(key)
    p = job["programs"]
    text, a = pier.read_rows(p["source"], days, roots)
    alarms = [int(v.split()[1]) for v in text if v.startswith("Goal ")]
    if key == "loose":
        require(alarms == [104] and text[-1].startswith("Goal 104 "), "missing loose control")
        return 0
    logs, b = pier.read_rows(p["audit"], days, roots)
    require([v[:5] for v in a] == [v[:5] for v in b], "Skew stage counts "+key)
    projected = job["outputs"]
    if projected:
        live = [list(map(int, v.split()[1:])) for v in reversed(text) if v.startswith("V ")]
        require([r[:2] for r in live] == [[i, r[1]] for i, r in enumerate(a)], "archive dates")
        stamps = sum(r[2] for r in live[1:])
        if key in EARLY:
            first = [76, 79, 81, 83][EARLY.index(key)]
            kept = int(first < 83)
            require(text[-1] == f"root {kept}" and live[0][3] == kept and
                    alarms == list(range(first, 83)), "first-line alarm")
            colors = sum(4+(n+7)//8 for r in a for n in r[1:4])
            require(projected["bits"]["size"] == 4*(days+stamps) and
                    projected["bits"]["both"] and projected["colors"]["size"] == colors,
                    "Iris projections")
            require([z[5] for z in b] == [v[2] for v in live], "Iris census")
            paid = b[-1][6:]
            require(logs[-1].split() == ["checked", *map(str, [kept, *paid])], "Iris dates")
            if not kept:
                require(paid[0] == paid[1] and paid[2] == 0 and stamps == 0, "early alarm")
            return paid[0]
        require(projected["bank"]["size"] == 4*days+32*stamps and
                text[-1] == f"root {roots} {roots}" and live[0][3] == roots,
                "Skew projected returns")
        require(alarms == list(range(FIRST[BANKS.index(key)], days+1)), "Skew live alarm")
    else:
        stamps = 0
        require(text[-1] == f"excluded {days}" and not alarms, "Skew terminal")
    require(a == b, "daily controller mismatch")
    line = logs[-1].split()
    require(line[::2] == ["Cleared", "red", "tainted", "support", "terminal"], "format")
    visits, red, tainted, total, terminal = map(int, line[1::2])
    require(total == stamps and 0 <= red <= visits and 0 <= tainted <= sum(r[1] for r in a)
            and visits >= roots+terminal+sum(sum(r[2:5]) for r in a), "Skew census")
    if projected:
        require(terminal > 0 and red > 0, "lost projection")
    else:
        require(terminal == red == tainted == 0, "Skew failed")
    return visits


def ceiling(board):
    """Both poses in the R1 column: no intervening support before the second extra read."""
    lines = board.decode("ascii").splitlines()
    tiles = lines[1+int(lines[0]):]
    require(len(tiles) == 33 and all(len(x) == 46 for x in tiles), "R1 board")

    def open_at(x, f, h):
        return all(tiles[(y+24)//8][(i+24)//8] == "0"
                   for i in range(x-4, x+4) for y in range(f-h, f))

    n = 0
    for f in range(3, 14):
        for h in (6, 11):
            for x in range(252, 285):
                require(open_at(x, f, h) and open_at(x, f+1, h), "R1 support")
                n += 1
            require(not open_at(251, f, h) and not open_at(285, f, h), "R1 wall")
    return n


def check():
    values = {}
    for group, names in GROUPS.items():
        jobs = assemble(group)
        if group == "early":
            require(ceiling(raw(jobs["ink0"]["inputs"]["cells"])) == 726, "shaft domain")
        values[group] = sum(inspect(k, jobs[k]) for k in names)
    return values


def bill(parent=None):
    z = rise.bill() if parent is None else parent
    # A true d<=82 exit need not be the first contact with f<=5.
    # The last two reads are covered by the R1 shaft argument.
    a, b = 120, 105 + 40
    pair = min(a+b, 123+143, a+149, a+150)
    small = min(93+40, 138, 148)
    broad = min(89+40, 138, 148)
    four = min(pair+small, a+149+broad)
    require((pair, four) == (265, 398), "Skew price")
    extra = four-z["first4"]
    require(extra == 1, "Skew wrong base")
    new = dict(z, first3=pair)
    for key in ("first4", "first5", "firstK", "first9", "lower", "west"):
        new[key] += extra
    new.update(ms=17*new["lower"], westMs=17*new["west"], gap=new["upper"]-new["lower"])
    return new


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--group", choices=list(GROUPS), help="limit compilation to this segment")
    ap.add_argument("--export", type=Path)
    args = ap.parse_args()
    print("Skew ledger:", check(), flush=True)
    if args.export:
        args.export.mkdir()
    with tempfile.TemporaryDirectory(prefix="skew-") as tmp:
        for g in ([args.group] if args.group else GROUPS):
            jobs = assemble(g)
            if args.export:
                for k in GROUPS[g]:
                    for role, p in jobs[k]["programs"].items():
                        f = args.export / (k+"-"+role+".cpp")
                        f.write_bytes(p["kernel"])
            if args.run:
                run("lamina", jobs, GROUPS[g], args.cache or Path(tmp))
    print("Conditional on the preceding results and the Skew inclusions:", bill())


if __name__ == "__main__":
    main()
