"""A one-date toll on the R2/R3 seam. Larger calendar tables are never extrapolated."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
from struct import Struct
import tempfile

from . import pier, skew, sill
from .network import networks, order, run, load_frontier
from .store import ROOT, raw, require, sha
from .spool import stream


@dataclass(frozen=True)
class Wave:
    tag: str
    days: int
    bases: tuple
    count: tuple
    first: tuple
    live: tuple
    digest: str

    @property
    def names(self):
        return tuple(self.tag+str(i) for i in range(len(self.bases)))


WAVES = {
    "pillar": Wave("deck", 105, skew.BASE[3:], (66,)*3, (104,)*3, (66,)*3,
                   "31168bd762cb6df8d76cf92a35d383b336f6aa2fbb8ac13023bf6b676f26914e"),
    "width": Wave("loose", 89, ("atrium3",)*3, (75,)*3, (88, 89, 90), (75, 54, 0),
                  "e2185930cb255af24a008be544a38f3e3d2288fa7b69bba4b4d471c56b9011b3"),
    "upper": Wave("flight", 94,
                  ("tilt3b", "eaves3b", "rim3b", "pane3b", "quad3b", "eve3b", "stern3b", "signed3"),
                  (75,)*3+(50,)*5, (83, 84, 86, 90, 91, 91, 91, 92),
                  (75, 75, 75, 50, 50, 50, 42, 18),
                  "e07c8ca6c3730ab99f6d69865128a8deb0210c72668810be3629e7c30944605e"),
    "foil": Wave("wider", 93, ("signed3",)*2, (50,)*2, (92, 93), (18, 14),
                 "057bf940b95e8989d0093468d1634db7b69265210062dc538a823aeabc7ab61b"),
    "edge": Wave("edge", 93, ("signed3",)*2, (50,)*2, (93, 94), (18, 0),
                 "a8288cef2c9c1a96641eb5403e3dd15715281542a957183f9da8afb1b831ac0e"),
}

# Number, f min/max, then minimum f for x<=298 with r>780 (99 means absent).
BAND = ((687, 13, 23, 19), (576, 11, 20, 18), (490, 9, 17, 16),
        (426, 8, 14, 14), (386, 6, 11, 99), (202, 6, 8, 99))
WIRE = Struct("<I6h16B")
FACES = "r/30 l/30 ax/360 bx/360 wr[0]/30 wr[2]/30 u/180 d/180 ay/180 by/180"
FACES += " jump high half attack refund hop"


def split(s, lo, hi):
    # Optional hash. Age of climbing is NOT stored here.
    at = skew.BASEKEY
    terms = "".join("f(a."+v+");" for v in FACES.split())
    p = """    if(day>=%d&&day<=%d){
        key&=(K(1)<<30)-1;
        key|=K(a.grace)<<30;
        key|=K(a.clk)<<33;
        key|=K(a.leg+2*a.i1)<<37;
        unsigned h=947;
        auto f=[&](int u){h=(h^unsigned(u))*16777619U;};
        %s
        h^=h>>17;h*=102391U;h^=h>>16;
        key|=K(h>>9)<<39;
    }
""" % (lo, hi, terms)
    return pier.replace(s, at, p + at)


def grip(s):
    at = "K address(int x,int y,int q,Sky a,int ph){"
    s = pier.replace(s, at, """// Age counts completed ClimbUpdate calls, AFTER this step, saturated.
constexpr int untouched=5;
int latch=0;
bool freshGrip=false;
"""+at)
    at = "    return key;\n}\nint X(K k)"
    s = pier.replace(s, at, "    if(q==C)key=(key&~(K(7)<<52))|(K(latch)<<52);\n"+at)
    for op in ("bank", "horizontal", "vertical"):
        at = op+"(X(k),Y(k),phase(k),z.a);"
        enter = ("freshGrip=phase(k)==C&&was<untouched;\n        "
                 "latch=phase(k)==C?min(untouched,was+1):0;" if op == "bank" else
                 "latch=phase(k)==C?was:0;")
        s = pier.replace(s, at, "const int was=int((k>>52)&7);\n        "+enter+"\n        "+at)
    at = "    s.u=45*YS+2;s.d=80*YS+1;"
    s = pier.replace(s, at, at+"\n    if(latch<=untouched&&latch>=1&&freshGrip){s.u=0;s.d=48*YS+1;}")
    at = "    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=2;"
    return pier.replace(s, at, "    if(freshGrip)return;\n"+at)


def build(group, i, role, base):
    """Patch the frozen originals. An independent digest is checked on each product."""
    source = role == "source"
    s = base.decode("ascii")
    if group == "pillar":
        s = skew.build("lineG", role, base).decode("ascii")
    if group == "width":
        if i == 1:
            s = skew.refine(s, "longWay")
        if i == 2:
            at = "    if(inlet&&day<=3){"
            s = pier.replace(s, at, """    if(inlet&&day<=4){
        int top=day==1?1261:(day==4?1896:1081);
        a.r=cl(a.r,top);a.l=cl(a.l,top);
        if(a.r+a.l<0)return;
        for(int k=0;k<4;k++){
            a.wr[k]=cl(a.wr[k],1896);a.wl[k]=cl(a.wl[k],1896);
        }
    }
""" + at)
            if source:
                s = pier.replace(s, "        if(dst->z.empty()&&!recordArcs)break;\n", "")
    if group == "upper" and i == 5:
        s = pier.replace(s, "if(day>=53&&day<=91){", "if(day>=53&&day<=73){")
    if group in ("edge", "foil"):
        if group == "edge":
            s = pier.replace(s, "if(x>=41)a.wr[i]=1295;", "if(x>=41)a.wr[i]=1212;")
            at = "    if(inlet&&day<=4&&day>=1){"
            s = pier.replace(s, at, at + """
        if(day==4){
            a.r=cl(a.r,1428);
            if(a.r+a.l<0)return;
            for(int i=0;i<4;i++)a.wr[i]=cl(a.wr[i],1428);
        }""")
        at = "    int lo=-down(neg),hi=down(pos);"
        s = pier.replace(s, at, at + "\n    if(a.r<=0)hi=min(0,hi);\n    if(a.l<=0)lo=max(0,lo);")
        at = "    int lo=-down(dn),hi=down(up);"
        s = pier.replace(s, at, at + "\n    if(a.u<=0)hi=min(0,hi);\n    if(a.d<=0)lo=max(0,lo);")
        if i:
            s = split(split(grip(s), 42, 52), 56, 77)
    if source and (group in ("upper", "edge", "foil") or group == "pillar" and i != 1):
        s = stream(s)
    return s.encode("ascii")


def assertions(code):
    """Recompute the shaft report over the entire warrant before using its colours."""
    anchor = "    selectDay();if(day>1){warrant.load();claimed+=warrant.raw.size();}"
    nums = ", ".join("{"+",".join(map(str, row))+"}" for row in BAND)
    s = pier.replace(code.decode("ascii"), anchor, anchor + """
    const int t=day-1;
    if(t>=99&&t<=104){
        constexpr int bill[6][4]={""" + nums + """};
        int low=99,high=-1,fast=99,maxr=-30000,west=400,east=-1;
        for(auto &p:warrant.raw){
            const int x=X(p.id()), y=Y(p.id());
            req((p.id()>>17)==0&&!p.hop&&!p.charged&&!p.attack&&!p.grace&&!p.kick,"shaft state");
            west=min(west,x);east=max(east,x);
            low=min(low,y);high=max(high,y);
            maxr=max(maxr,int(p.right));
            if(x<=298&&p.right>780)fast=min(fast,y);
        }
        req(maxr==1080&&west==276&&east==300,"shaft range");
        auto b=bill[t-99];
        req(int(warrant.raw.size())==b[0]&&low==b[1]&&high==b[2]&&fast==b[3],"shaft pages");
    }""")
    return s.encode("ascii")


def columns(page):
    require(len(page) > 0 and len(page) % WIRE.size == 0, "Arch layout")
    west, east, low, high, fast, speed = 400, -1, 99, -1, 99, -30000
    for word, r, *rest in WIRE.iter_unpack(page):
        x, y = word & 511, (word >> 9) & 255
        timers = rest[5:]
        require(not ((word >> 17) & 127) and not any(timers[i] for i in (5, 6, 11, 12, 14)),
                "Arch controller outside bare shaft")
        west, east = min(west, x), max(east, x)
        low, high, speed = min(low, y), max(high, y), max(speed, r)
        if x <= 298 and r > 780:
            fast = min(fast, y)
    require((west, east, speed) == (276, 300, 1080), "Arch column range")
    return len(page)//WIRE.size, low, high, fast


def open_band(path):
    with path.open("rb") as f:
        for t in range(1, 106):
            n = f.read(4)
            require(len(n) == 4, "Arch short date")
            size = int.from_bytes(n, "little")*WIRE.size
            if t < 99:
                f.seek(size, 1)
            elif t == 105:
                require(not size and not f.read(1), "Arch extra pages")
            else:
                require(size == BAND[t-99][0]*WIRE.size and
                        columns(f.read(size)) == BAND[t-99], "Arch wrong page")


def assemble(group):
    """Only tables listed as parents are inherited; earlier prices are separate hypotheses."""
    if group == "pillar":
        jobs = skew.assemble("along")
        parent = skew.BANKS[2]
    elif group in ("edge", "foil"):
        jobs = assemble("upper")
        parent = WAVES["upper"].names[-1]
    else:
        jobs = networks()["lamina"]["jobs"]
        parent = "atop3b" if group == "width" else "top3b"
    wave = WAVES[group]
    data = (ROOT / f"cases/arch/{group}/index.json").read_bytes()
    require(sha(data) == wave.digest, "Arch manifest "+group)
    info = json.loads(data)
    require(tuple(info) == wave.names and not jobs.keys() & info.keys(), "Arch scope")
    for i, (k, entry) in enumerate(info.items()):
        base = jobs[wave.bases[i]]
        outputs = entry.get("exports", {})
        require(bool(outputs) == (k != "loose2"), "Arch bank")
        args = ["cells", str(wave.days), "320", "0", "bank" if outputs else "-", "-", "guide"]
        progs = {}
        for role in ("source", "audit"):
            code = build(group, i, role, raw(base["programs"][role]["kernel"]))
            require(sha(code) == entry[role]["kernel"], "Arch kernel "+k+" "+role)
            if role == "audit":
                if k == "deck2":
                    code = assertions(code)
                code = pier.instrument(code)
            progs[role] = dict(kernel=code, args=args, flags=pier.FLAGS, ledger=entry[role]["ledger"])
        jobs[k] = dict(inputs={"cells": base["inputs"]["cells"]}, programs=progs,
                       parents={"guide": jobs[parent]["outputs"]["bank"]}, outputs=outputs)
        parent = k
    order(jobs, wave.names)
    return jobs


def inspect(wave, i, task):
    roots, first, live = wave.count[i], wave.first[i], wave.live[i]
    p, days = task["programs"], wave.days
    text, a = pier.read_rows(p["source"], days, roots)
    log, b = pier.read_rows(p["audit"], days, roots)
    require(a == b and all(len(v) == 23 for v in a), "Arch daily size")
    alarms = [int(v.split()[1]) for v in text if v.startswith("Goal ")]
    require(alarms == list(range(first, days+1)) and bool(live) == bool(alarms), "Arch horizon")
    has = task["outputs"]
    if has:
        rows = [list(map(int, v.split()[1:])) for v in reversed(text) if v.startswith("V ")]
        require([v[:2] for v in rows] == [[t, r[1]] for t, r in enumerate(a)] and
                rows[0][3] == live and text[-1] == f"root {live} {roots}", "Arch census")
        total = sum(v[2] for v in rows[1:])
        require(has["bank"]["size"] == 4*days+32*total, "Arch wire count")
        if wave.tag == "deck" and i == 2:
            require([v[2] for v in rows[99:]] == [v[0] for v in BAND], "Arch shaft count")
    else:
        total = 0
        require(text[-1] == f"excluded {days}", "Arch early stop")
    bill = log[-1].split()
    require(bill[::2] == ["Cleared", "red", "tainted", "support", "terminal"], "Arch bill")
    visits, red, tainted, n, wins = map(int, bill[1::2])
    require(total == n and roots+sum(sum(v[2:5]) for v in a)+wins <= visits and
            0 <= red <= visits and 0 <= tainted <= sum(v[1] for v in a), "Arch edges")
    require((wins > 0) == bool(live) == (n > 0) and (has or red == tainted == 0), "Arch goal")
    return visits, wins


def corridor(raw2, raw3):
    def solid(grid):
        lines = grid.decode("ascii").splitlines()
        tiles = lines[1+int(lines[0]):]
        require(len(tiles) == 33 and all(len(r) == 46 and set(r) <= set("01")
                                       for r in tiles), "Arch geometry")

        def clear(x, y, height):
            return all(tiles[(f+24)//8][(u+24)//8] == "0"
                       for f in range(y-height, y) for u in range(x-4, x+4))
        return clear

    two, three = solid(raw2), solid(raw3)
    count = 0
    for h in (6, 11):
        for f in range(1, 26):
            for x in range(271, 306):
                require(two(x, f, h) == (276 <= x <= 300), "Arch shaft seal")
                count += 1
        for f in range(165, 176):
            for x in range(19, 50):
                require(three(x, f, h) == (20 <= x and (f <= 168 or x <= 44)), "Arch lip")
                count += 1
    return count


def margins():
    dt = Fraction(4473933, 2**28)
    e = Fraction(1, 10000)
    age = Fraction(3, 10**8)
    require(4*(dt-age) > Fraction(6, 100)+age and 5*(dt+age) < Fraction(1, 10)-age,
            "four checks; no early climb")
    require(3*(dt+age) < Fraction(6, 100)-age, "keep the fourth check")
    require(4*dt*900+e < 105, "no fall at the entrance")
    require(160*dt+e < Fraction(2670, 1000) and 105*dt+e < Fraction(1751, 1000)
            and 166*dt-e > 2, "two columns and the rise budget")
    # 1/1000 in speed is more than the rounding error in these operations.
    require(40-260*dt+Fraction(1, 1000) < Fraction(3567, 100), "air increment")
    require(Fraction(1681, 6)+Fraction(3567, 100) < 316 and
            202+Fraction(3567, 100) < 238, "inlet bounds")
    deficits = []
    for t, (_, _, _, f) in enumerate(BAND[1:5], 100):
        require(f >= 218-2*t, "dated price")
        need = 1000*f-6000
        available = 2670+(104-t)*1751
        require(available < need, "double tap")
        if f != 99:
            deficits.append(need-available)
    return tuple(deficits)


def check():
    bounds = {}
    verified = {}
    for g, wave in WAVES.items():
        jobs = assemble(g)
        paid = [inspect(wave, i, jobs[k]) for i, k in enumerate(wave.names)]
        bounds[g] = (sum(value for value, _ in paid), paid[-1][1])
        verified[g] = jobs[wave.names[-1]]
    require(bounds["edge"][1] == bounds["width"][1] == 0 and bounds["foil"][1] > 0,
            "Arch empty sides or missing foil")
    require(WAVES["edge"].days == WAVES["foil"].days <= WAVES["upper"].days and
            WAVES["pillar"].days == 105 and WAVES["width"].days == 89, "Arch clocks")
    for g in ("foil", "edge", "width"):
        require(verified[g]["inputs"]["cells"] == verified["upper"]["inputs"]["cells"],
                "Arch shared room")
    n = corridor(*(raw(verified[k]["inputs"]["cells"]) for k in ("pillar", "upper")))
    require(n == 2432 and margins() == (2326, 2077, 1828), "Arch geometry or costs")
    return bounds


def price():
    # The cases below cover the possible costs of reaching room 4, NOT optimal examples.
    short = WAVES["edge"].days+1+40
    late = WAVES["width"].days+1+40
    return (265+short, 266+133, 120+149+late, 265+138, 265+148)


def bill(parent=None):
    z = sill.bill() if parent is None else parent
    require(z["first3"] == 265 and z["first4"] == 398 and
            (z["first5"], z["lower"]) in ((633, 2677), (634, 2678)), "Arch parent")
    new = dict(z)
    gain = min(price())-z["first4"]
    for k in ("first4", "first5", "firstK", "first9", "lower", "west"):
        new[k] += gain
    new.update(ms=17*new["lower"], westMs=17*new["west"], gap=new["upper"]-new["lower"])
    return new


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--group", choices=tuple(WAVES))
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    print("Arch (checks, final alarms):", check(), flush=True)
    if args.export:
        args.export.mkdir()
    with tempfile.TemporaryDirectory(prefix="arch-") as tmp:
        store = args.cache or Path(tmp)
        for g in ([args.group] if args.group else WAVES):
            jobs = assemble(g)
            wave = WAVES[g]
            if args.export:
                for k in wave.names:
                    for role, p in jobs[k]["programs"].items():
                        (args.export / (k+"-"+role+".cpp")).write_bytes(p["kernel"])
            if args.run:
                run("lamina", jobs, wave.names, store)
                if g == "pillar":
                    path = Path(tmp)/"stamps"
                    load_frontier(store, jobs["deck2"]["outputs"]["bank"], path)
                    open_band(path)
                    print("Shaft pages", BAND)
    print("Necessary prices at 4:", price())
    print("Conditional on Arch and earlier physical inclusions:", bill())


if __name__ == "__main__":
    main()
