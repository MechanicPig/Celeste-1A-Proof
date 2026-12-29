"""The last high east deposit in room 4 and its dated consequences in 3b."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
import tempfile

from . import exchange, pier, skew
from .chain import certificate
from .network import networks, order, run
from .store import ROOT, raw, sha, require
from .spool import stream


@dataclass(frozen=True)
class Group:
    # Horizon, upper bound in sixths, optional key changes, audit controls.
    days: int
    amount: int
    steps: tuple[str, ...]
    first: tuple[int, ...]
    live: tuple[int, ...]
    digest: str
    # Every main layer starts from the complete physical inlet.
    @property
    def control(self):
        return self.live[-1] != 0

    @property
    def general(self):
        return self.amount >= 3300

    def horizon(self, step):
        return 75 if self.amount == 30000 and not self.control and step == 0 else self.days


TILES = ("", "a36:41 v42:55 x56:75", "p22:39 v40:54 x55:74",
         "t10:27 a28:46 p47:64 v65:75", "f22:42 v44:48 x50:61 a62:72",
         "v13:36 l38:47 a48:66", "v6:18 x19:32 v34:50 f51:66",
         "a10:27 p29:48 t50:63 f64:74")
BANDS = dict(skew.PARTS, l="r/75 wr[0]/60 u/350 d/480 ay/441 high jump")
GROUPS = {
    "apex": Group(80, 1294, TILES,
                  (78, 79, 79, 79, 79, 80, 80, 81), (50, 50, 50, 43, 43, 43, 38, 0),
                  "e54aa691ae1faa6e8661e56d7810e6c900844fd13eb51bac63db7bbaf52e0579"),
    "brim": Group(79, 1336, TILES[:4], (78, 79, 79, 80), (50, 50, 50, 0),
                  "1adb35508973d9a78d1a2bcb103dba0ed6a457e48ec90ff4a7adf56af432478d"),
    "cap": Group(78, 1430, TILES[:6], (76, 78, 78, 78, 78, 79), (50, 50, 50, 12, 12, 0),
                 "ad77eb7e9203e1a4282b6320c7b00f1d73613bee1175a337b60c9dba80c03584"),
    "east": Group(74, 3300, ("", "v32:49 p50:62"), (73, 75), (75, 0),
                  "09a4f4a4f8378ab947ca7332faefcfe3f1adbc0265098504fb1e3f2f867a27e8"),
    "foil": Group(74, 30000, ("", "v32:49 p50:62"), (73, 74), (75, 14),
                  "33c10346fbea8db20c00483c887bb2715244080c8eeda770912051ac633e7760"),
    "free": Group(73, 30000, ("", "", "v26:52 p53:67"), (73, 73, 74), (75, 14, 0),
                  "e4ba30dc80da64d2cb45b7ab539edc69263f9ca0dc5800baccd975d2d96887d2"),
}


def build(group, i, role, base):
    s = base.decode("ascii")
    old = "x==60?1336:(x>=57?1336:0);"
    edge = 54 if group.general else 57
    c = group.amount
    s = pier.replace(s, old, f"x==60?{c}:(x>={edge}?{c}:0);")
    if group.general:
        s = pier.replace(s, "x<=39?", "x<=42?")
        s = pier.replace(s, "for(int m=0;m<1;m++){", "for(int m=0;m<2;m++){")
    # No early speed limit, no motion changes except the two sign bounds.
    h = "    int lo=-down(neg),hi=down(pos);"
    v = "    int lo=-down(dn),hi=down(up);"
    s = pier.replace(s, h, h + """
    if(a.r<=0)hi=min(0,hi);
    if(a.l<=0)lo=max(0,lo);""")
    s = pier.replace(s, v, v + """
    if(a.u<=0)hi=min(0,hi);
    if(a.d<=0)lo=max(0,lo);""")
    cuts = []
    for date in group.steps[i].split():
        lo, hi = map(int, date[1:].split(":"))
        cuts.append(pier.partition(lo, hi, BANDS[date[0]]))
    if cuts:
        s = pier.replace(s, skew.BASEKEY, "".join(cuts) + skew.BASEKEY)
    if role == "source":
        s = stream(s)
    return s.encode("ascii")


def keys(name):
    return [name+str(i) for i in range(len(GROUPS[name].steps))]


def assemble(name):
    group = GROUPS[name]
    b = (ROOT / f"cases/sill/{name}/index.json").read_bytes()
    require(sha(b) == group.digest, "Sill index altered")
    data = json.loads(b)
    tasks = networks()["gable4"]["jobs"]
    root = tasks["t80x"]
    chain = keys(name)
    require(chain == list(data) and not data.keys() & tasks.keys(), "Sill scope")
    for i, k in enumerate(chain):
        row = data[k]
        parents = {}
        inputs = dict(root["inputs"])
        if i:
            parents["guide"] = tasks[chain[i-1]]["outputs"]["bank"]
        elif name == "cap":
            inputs["cut"] = tasks["capv230b"]["inputs"]["cut"]  # b80
        elif group.general:
            inputs["cut"] = tasks["t75x"]["inputs"]["cut"]  # g75
        else:
            parents = root["parents"]  # capv230b
        days = group.horizon(i)
        args = ["cells", str(days), "320", "0", "bank",
                "cut" if "cut" in inputs else "-", "guide" if parents else "-"]
        progs = {}
        for role in ("source", "audit"):
            buf = build(group, i, role, raw(root["programs"][role]["kernel"]))
            require(sha(buf) == row[role]["kernel"], "Sill code: "+k+" "+role)
            if role == "audit":
                buf = pier.instrument(buf)
            progs[role] = dict(kernel=buf, ledger=row[role]["ledger"], flags=pier.FLAGS, args=args)
        tasks[k] = dict(inputs=inputs, parents=parents, programs=progs, outputs=row["exports"])
    old = ["capv230b"] if name in ("apex", "brim") else []
    require(order(tasks, chain) == old + chain, "Sill parents")
    return tasks


def inspect(group, i, node):
    days = group.horizon(i)
    roots = 75 if group.general else 50
    p = node["programs"]
    src, a = pier.read_rows(p["source"], days, roots)
    log, b = pier.read_rows(p["audit"], days, roots)
    require(a == b and all(len(v) == 23 for v in a), "two Sill walks")
    alarms = [int(v.split()[1]) for v in src if v.startswith("Goal ")]
    live = group.live[i]
    require(alarms == list(range(group.first[i], days+1)) and bool(alarms) == bool(live),
            "Sill horizon")
    rows = [list(map(int, v.split()[1:])) for v in reversed(src) if v.startswith("V ")]
    require([r[:2] for r in rows] == [[d, x[1]] for d, x in enumerate(a)] and
            src[-1] == f"root {live} {roots}" and rows[0][3] == live, "Sill backwards")
    total = sum(r[2] for r in rows[1:])
    report = log[-1].split()
    require(report[::2] == ["Cleared", "red", "tainted", "support", "terminal"], "Sill fields")
    visits, red, tainted, n, wins = map(int, report[1::2])
    require(roots+sum(sum(m[2:5]) for m in a)+wins <= visits and
            0 <= red <= visits and 0 <= tainted <= sum(m[1] for m in a), "Sill edges")
    require(total == n and node["outputs"]["bank"]["size"] == 4*days+32*n,
            "Sill delivery")
    require(bool(live) == (wins > 0) == (n > 0) and
            bool(live) == (i < len(group.steps)-1 or group.control), "Sill discharge")
    return visits


def roof(grid):
    """Exact placements, not the visible outline; no assets or player traces."""
    rows = grid.decode("ascii").splitlines()
    tiles = rows[1+int(rows[0]):]
    require(len(tiles) == 33 and all(len(row) == 46 for row in tiles), "Sill grid")
    require(rows[:2] == ["1", "80 109 16 3"], "high hazard")

    def clear(x, g, h):
        return all(tiles[(f+24)//8][(i-712)//8] == "0"
                   for i in range(x-4, x+4) for f in range(552-g-h, 552-g))
    n = 0
    for h, middle, neck in ((6, 515, 523), (11, 510, 518)):
        for g in range(495, 556):
            right = 956 if g < middle else 948 if g < neck else 932
            for x in range(893, 968):
                require(clear(x, g, h) == (908 <= x <= right), "Sill shaft")
                n += 1
    return n


def margins():
    """Check rounded inequalities used in the conditional high-deposit lemma."""
    dt = Fraction(4473933, 2**28)
    require(11*4 + 2*12 < 175-106 and 14+8+29+31 > 81, "early reverse")
    require(5*dt < Fraction(1,10) and 29*dt < Fraction(1,2)
            and 29*2*dt < 1 and 30*2*dt > 1, "car timeline")
    # At most 12 future follower reads. Even systematic 0.03 us extra
    # per subtraction is enough separation, also for the wait coroutines.
    e = Fraction(3, 10**8)
    require(12*(dt-e) > Fraction(1,5)+e and 29*(dt+e) < Fraction(1,2)
            and 29*(2*dt+2*e) < 1, "one extra read")
    require(522000+6*4001 < 547000, "short suffix")
    require(547000-7*4001 > 482000+9*4001, "stale lift")
    require(547000-4*4001 > 482000+12*4001, "late follower")
    # Use minimum directed speeds at the three free moves, in reverse.
    low = 550
    distances = []
    for _ in range(3):
        low -= 41
        q = low * dt - Fraction(1, 10000)
        distances.append(int(q))
    require(distances == [8, 7, 7], "east steps")
    require(932-distances[0] < 932-6 and 908+distances[-1] > 908+5,
            "east deposit access")
    # In the interior, the last two of the three cannot add another 40.
    margin = 3*(509*dt-Fraction(1, 10000))-25
    require(margin > Fraction(11,25), "insufficient air corridor")
    return margin


def controls(terms):
    require(len(terms) == 6 and all(0 <= t for t in terms), "Sill dates")
    for name, start, stop in (("apex", 0, 1), ("brim", 1, 2), ("cap", 2, 6)):
        g = GROUPS[name]
        require(max(terms[start:stop]) <= g.amount <= (1381 if stop <= 2 else 1430),
                "Sill origin")
    require(GROUPS["free"].amount == 30000,
            "missing unrestricted cover")
    lhs = GROUPS["east"]
    rhs = GROUPS["foil"]
    require(lhs.steps == rhs.steps and rhs.control and rhs.amount == 30000 and
            not lhs.control and lhs.amount == 550*6 and lhs.days == rhs.days == 74,
            "Sill contrast")


def check():
    old = networks()["gable4"]["jobs"]
    controls(exchange.feeds(old, certificate("vane3b")))
    require(roof(raw(old["trunk4b"]["inputs"]["cells"])) == 9150, "shaft count")
    margins()
    values = {}
    for group, spec in GROUPS.items():
        jobs = assemble(group)
        values[group] = sum(inspect(spec, i, jobs[k]) for i, k in enumerate(keys(group)))
    return values


def dues(use_east=True):
    def fee(k):
        return min(GROUPS[k].days + 1 + 40, 128, 148)
    regular = [75+40+fee("apex"), 76+40+fee("brim"), 77+40+fee("cap"),
               81+40+fee("east" if use_east else "free"), 82+40+fee("free")]
    rebuilt = 28-2+56+40
    returned = 3*37+7+min(7, 28)-2
    return regular + [rebuilt+fee("free"), returned+fee("free")]


def bill(parent=None, use_east=True):
    z = skew.bill() if parent is None else parent
    require(z["first5"]-z["first4"] == 233 and z["lower"] == 2675, "Sill parent")
    new = dict(z)
    rate = min(dues(use_east))
    for k in ("first5", "firstK", "first9", "lower", "west"):
        new[k] += rate-233
    new.update(ms=17*new["lower"], westMs=17*new["west"], gap=new["upper"]-new["lower"])
    return new


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--group", choices=tuple(GROUPS))
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    print("Sill ledger:", check(), flush=True)
    if args.export:
        args.export.mkdir()
    with tempfile.TemporaryDirectory(prefix="sill-") as tmp:
        for g in ([args.group] if args.group else GROUPS):
            jobs = assemble(g)
            if args.export:
                for k in keys(g):
                    for role, p in jobs[k]["programs"].items():
                        (args.export / (k+"-"+role+".cpp")).write_bytes(p["kernel"])
            if args.run:
                run("gable4", jobs, keys(g), args.cache or Path(tmp))
    print("Prices without and with the extra condition on day 81:", dues(False), dues())
    print("Conditional on Sill and earlier physical inclusions:", bill())


if __name__ == "__main__":
    main()
