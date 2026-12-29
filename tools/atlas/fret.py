"""12a, strengthening the two simultaneous last-leg tests. See book/fret.md."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path
import re

from . import needle, relay
from .layers import summary
from .physical import process
from .pier import replace
from .store import ROOT, manifests, raw, require, sha

FLAGS = ["-ffp-contract=off", "-march=x86-64-v3"]
# Every case starts at the full entrance, without a mask.
STEP = {"ridgeQ": 2, "ridgeEmpty": 2}
FIELDS = {
    "C": "d>=0 high jump half refund>0 attack r>780 l>780 d/900",
    "W": "r/120 l/120 ay/900 d/899 high attack jump refund>0",
    "F": "l/300 r/300 ay/1200 attack high jump refund>=1 kick%128",
}


def locked(s):
    """An unknown initial climb may be arbitrarily old, including a timed injection."""
    s = replace(s, "K address(", "int grip=5;\nbool locked=false;\nK address(")
    at = "    return key;\n}\nint X"
    s = replace(s, at, "    if(q==C)key|=K(grip)<<59;\n"+at)
    timed = "void service(" in s
    for fn in ("service" if timed else "bank", "horizontal", "vertical"):
        at = fn+"(X(k),Y(k),phase(k),z.a);"
        op = ("locked=phase(k)==C&&age<5;grip=phase(k)==C?min(5,age+1):0;"
              if fn in ("bank", "service") else "grip=age;")
        s = replace(s, at, "{int age=(k>>59)&7;"+op+at+"}")
    if timed:
        s = replace(s, "if(x==10){incoming();return;}",
                    "if(x==10){grip=5;locked=false;incoming();return;}")
    at = "if(t.can1[0]||t.can1[1])prepare(x,y,C,s);"
    s = replace(s, at, "if(locked&&y<=127&&oldLift()==0)s.u=0;\n    "+at)
    at = "    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;"
    s = replace(s, at, "    if(locked&&y<=127&&oldLift()==0)return;\n"+at)
    at = "if(!rock(x+d*2,y-i,1))continue;"
    return replace(s, at, at+"""
                if(y<=127 && ((i>=1&&rock(x+2*d,y,1))||(i==2&&rock(x+2*d,y-1,1))))continue;
                if(y<=127 && (d==1?a.r:a.l)<0)continue;""")


def split(s, mask):
    """Only unused key bits. A hash collision keeps both boxes via the ordinary join."""
    if mask == "-":
        return s
    k = mask[0]
    y, x = map(int, mask[1:].split(":"))
    require(0 < y < 256 and 0 < x < 420 and k in FIELDS, "Fret key")
    at = "    return key;\n}\nint X"
    terms = "".join("f(a."+v+");" for v in FIELDS[k].split())
    return replace(s, at, """    if(y<=%d&&x<=%d){
        K mix=0;auto f=[&](int k){mix=mix*137+K(k);};
        %s
        key|=(mix&16383)<<34;
        key|=((mix>>14)&31)<<49;
    }
""" % (y, x, terms)+at)


def early(s, lo, hi):
    # Split only the final supply. Preserve the full motion calendar.
    start, stop = map(int, re.search(r"!press\|\|day<(\d+)\|\|day>(\d+)", s).groups())
    require(start <= lo <= hi <= stop, "Fret date")
    s = replace(s, f"!press||day<{start}||day>{stop}", f"!press||day<{lo}||day>{hi}")
    s = replace(s, f"if(day<{stop})firstTab", f"if(day<{hi})firstTab")
    # Preserve the *later* expiration; only the maximum old lift changes.
    amt = max(min(130, v) for v in needle.VX[:hi+3])
    heat = re.search(r"constexpr int heat=(\d+)\*YS;", s)
    require(amt <= int(heat.group(1)), "Fret earlier lift")
    return replace(s, heat.group(), f"constexpr int heat={amt}*YS;")


def build(k, mask, dates=None):
    item = manifests()["needle12a"]["tasks"][k]
    body = raw(item["kernel"]).decode("ascii")
    old = int(item["args"][1])
    require(old == needle.labels[k]["n"] and item["args"][2:] == ["67","0","-","-"],
            "Fret base")
    step = STEP.get(k, 3)
    s = replace(body, "if(1000*(g+1)<cost[day])",
                f"if(day>{step}&&1000*(g+1)<cost[day-{step}])")
    if dates:
        require(k in needle.hotN, "Fret timed roots")
        s = early(s, *dates)
    if k == "ridgeAge":
        s = replace(s, "for(int y=125;y<=129;y++)", "for(int y=127;y<=129;y++)")
        s = replace(s, "a.u=11100;a.d=0;", "a.u=7200;a.d=0;")
        s = replace(s, "a.high=5;", "a.high=0;")
    if mask.startswith("g"):
        s = locked(s)
        mask = mask[1:]
    return split(s, mask).encode("ascii"), old+step


def heat(k, dates):
    if k not in needle.hotN:
        return 0, 0
    fields = needle.hotN[k].split(".")
    end = int(fields[2])
    return end, min(130, max(needle.VX[:(dates[-1] if dates else end)+3]))


def budgets(k, dates, code, horizon):
    """Test the largest disallowed INTEGER credit at each charged step.

    The permissive check uses all independent jump-through and snap heights.
    No assistance after the last effective ascent. This audit, not the old
    time bound alone, justifies addressing the old profile at a new date.
    """
    data, = re.findall(r"cost\[\]=\{([0-9,]+)\};", code.decode("ascii"))
    prices = list(map(int, data.split(",")))
    gap = STEP.get(k, 3)
    require(len(prices) == horizon-gap+1 and prices[-1] == 3019000, "Fret time horizon")
    end, rate = heat(k, dates)
    heights = []
    for i in range(horizon+1):
        if k == "ridgeQ":
            v = 290-14*i
        else:
            v = 160+rate-14*max(0, i-end-24)
        heights.append(needle.height(max(240, v)))
    require(max(heights) <= 5000, "Fret velocity limit")
    upper = 0
    for day in range(1+gap, horizon+1):
        credit = (prices[day-gap]-1)//1000*1000
        for step in range(day+1, horizon+1):
            credit = needle.bonus(credit)+heights[step]
        upper = max(upper, credit)
    require(upper < 3019000, "Fret unsafe budget "+k)
    return upper


def columns(data, n, initial):
    lines = data.decode("ascii").splitlines()
    require(len(lines) == n+1 and all(x.isdigit() for s in lines[:-1] for x in s.split()),
            "Fret missing day")
    rows = [list(map(int, line.split())) for line in lines[:-1]]
    require(all(len(row) == 20 and row[0] == i+1 for i, row in enumerate(rows)),
            "Fret day sequence")
    require(rows[0][1] and all(a[4] == b[1] for a, b in zip(rows, rows[1:])), "Fret link")
    require(all(all(x <= y for x, y in zip(a[15:], b[15:]))
                for a, b in zip(rows, rows[1:])), "Fret cumulative traffic")
    require(1 <= initial <= n and rows[initial-1][15] and not any(v[15] for v in rows[:initial-1]),
            "Fret calendar")
    bill = summary(lines[-1])
    require(bill["Cleared"] > 0 and
            bill == {"Cleared": bill["Cleared"], "red": 0, "tainted": 0,
                     "support": 0, "terminal": 0}, "Fret alarm")
    return bill["Cleared"], max(max(row[1:5]) for row in rows)


def certify(label, row, where):
    k, mask, dates, kernel, ledger = row
    spec = manifests()["needle12a"]["tasks"][k]
    require(k in needle.labels and spec["kernel"]["id"] == needle.labels[k]["code"] and
            spec["inputs"]["g"]["id"] == needle.labels[k]["world"] and
            not spec["outputs"] and not any(needle.labels[k][f] for f in ("prior", "masks")),
            "Fret ancestor")
    require(label == k+("x"+str(dates[0]) if dates else ""), "Fret name")
    source, n = build(k, mask, dates)
    data = (where/(label+".out")).read_bytes()
    require(sha(source) == kernel and sha(data) == ledger, "Fret digest "+label)
    first = (dates[0] if dates else int(k[1:])) if k in needle.hotN else (16 if k=="shadow" else 1)
    total, peak = columns(data, n, first)
    return total, peak, budgets(k, dates, source, n)


# A different grouping alone admits paths, with the same physical rules.
# name -> grouping, first open day, SHA-256 of all preceding stdout
CONTROLS = {
    "shadow": ("gC112:195",73,"7f8d3f512abbdc34807ff51db0bd9aef4f6a0b8a72c5cba4a2c10a2954ec3977"),
    "shaft5": ("gC106:165",66,"343d2bda218e2afc4bdd54d1713c53563f11ed4aced8498377dab711b9cc0fff"),
    "n16": ("gC119:226",74,"adef2ccc26486df24707e38f855392a74a36b67f847a5815cef9771c76166baf"),
}


def execute(label, row, where, control=False):
    import platform
    import subprocess
    import tempfile
    import time
    require(platform.system() == "Linux" and platform.machine() == "x86_64", "Linux x86-64")
    certify(label, row, where)
    k, mask, dates, kernel, ledger = row
    if control:
        mask, day, before = CONTROLS[label]
    code, n = build(k, mask, dates)
    board = manifests()["needle12a"]["tasks"][k]["inputs"]["g"]
    start = time.monotonic()
    print("Counterexample" if control else "Start", label, n, flush=True)
    with tempfile.TemporaryDirectory(prefix="fret-") as tmp:
        p = Path(tmp).resolve()
        (p/"g").write_bytes(raw(board))
        (p/"law.cc").write_bytes(code)
        cmd = ["g++", "-std=c++20", "-O3", "-msse4.1", "-Wall", "-Wextra", "-Werror",
               "-fmax-errors=3", *FLAGS, "law.cc", "-o", "law"]
        subprocess.run(cmd, check=True, cwd=p, timeout=180)
        args = ["g", str(n), "67", "0", "-", "-"]
        if control:
            trial = subprocess.run(["prlimit", "--as=3200000000", "--", str(p/"law"), *args],
                                   capture_output=True, cwd=p, timeout=900)
            require(trial.returncode == 5 and
                    trial.stderr == f"failed clearance {day} 0 1\n".encode("ascii") and
                    sha(trial.stdout) == before and len(trial.stdout.splitlines()) == day-1,
                    "Fret control mismatch "+label)
            print("Open in relaxation:", label, day, flush=True)
            return
        result = process(p/"law", p, args, limit=900)
    require(result == (where/(label+".out")).read_bytes() and sha(result) == ledger,
            "Fret result "+label)
    print("Verified", label, ledger, round(time.monotonic()-start, 2), flush=True)


INDEX = "a91630b4211fe72c75e3e38c733ca03b9061a04d0308ceb71eca23dc8aea171e"
FOLDER = ROOT/"cases/fret"


def index():
    data = (FOLDER/"index.json").read_bytes()
    require(sha(data) == INDEX, "Fret original index")
    return json.loads(data)


def expense(k):
    return needle.labels[k]["n"]+STEP.get(k, 3)+1


def calendar(rows):
    """Partition by *actual* last supply day. Even unproductive dates stay assigned."""
    actual = Counter()
    expected = Counter()
    for k in needle.hotN:
        _, lo, hi, *_ = needle.hotN[k].split(".")
        for day in range(int(lo), int(hi)+1):
            expected[k, day] += 1
    for k, _, dates, *_ in rows.values():
        if k not in needle.hotN:
            require(not dates and k in needle.labels, "Fret standalone entry")
            continue
        _, lo, hi, *_ = needle.hotN[k].split(".")
        i, j = dates or (int(lo), int(hi))
        require(int(lo) <= i <= j <= int(hi), "Fret payment dates")
        for day in range(i, j+1):
            actual[k, day] += 1
    require(actual == expected and len(actual) == 112, "Fret date payment")
    require({r[0] for r in rows.values()} == set(needle.labels)-{"ridgeFresh"},
            "Fret population")
    return len(actual)


def interference():
    """Give the first returning H displacement its earliest possible placement."""
    from struct import Struct
    old = needle.turnN()
    require(old["earliest"] == 67 and old["trace"][-2:] == [[10,1962,0], [11,2374,1]],
            "H return")
    fp = Struct("<f")
    def rounded(v):
        return fp.unpack(fp.pack(v))[0]
    t = 0
    for _ in range(10):
        t = rounded(t+rounded(float(needle.DT)/2))
    require(F(rounded(rounded(1.5707963267948966)*t)) < F(131, 1000) and
            28*F(131,1000)**2+F(1,100) < F(1,2), "tenth return phase")
    end = 107-21
    first = old["earliest"]+10
    phases = end-first
    require((first,end,phases) == (77,86,9) and 84-21 < 67, "new return horizon")
    path = needle.DX
    best = max(path[i]-path[j] for i in range(len(path))
               for j in range(max(i-phases,0),i+1))
    high = 2826+1+(phases+1)*5+best
    require(best == 29 and high == 2906 and high < 2911, "H can still reach the high gate")
    return first, end, best, high


def descent():
    """The possible old strong jump has to survive not just the cut, but the return."""
    t = F(1, 2**25)   # one ULP even at the strong-jump initialization
    require(15*(needle.DT-t) > F(1,4)+t and 5*(needle.DT+t) < F(1,10)-t, "Fret timers")
    require(8*4001+1000 < 34000 and 6+9-1+1 >= 15, "Fret high return")
    require(15*(F(80)*needle.DT+F(1,1000))+1 < 34 and
            120*needle.DT+F(1,1000) < 3, "Fret old jump")
    # At alpha, a positive climb nudge can have no new wall. Model width
    # rechecked here, rather than extrapolating a single column.
    tests = 0
    for y in (2909, 2910):
        for x in range(3824,4144):
            if not needle.atW(x, y, 11):
                continue
            for s in (-2,2):
                for i in (1,2):
                    require(needle.atW(x+s, y, 11) == needle.atW(x+s, y+i, 11),
                            "Fret upper grip")
                    tests += 1
    require(tests > 0, "Fret empty grip")
    return tests


def return_prices():
    old = needle.lowClockN()["sales"]
    rows = needle.timingsO()["clock"]
    branch = []
    def steps(v, length):
        return (1000*length-1)//needle.height(v)+1
    for (p,d,h,y,v,drop,l,east), w in zip(rows, old, strict=True):
        require((p,d,drop) == tuple(w[:3]), "Fret low phase")
        # Inventory maintained, no intervening recharge or strong lift jump.
        power = max(185,105+v)
        first = min(drop+steps(power,119), 12+steps(power,84))
        base = d+min(l+drop,12+east)
        reach = (2911-y-1+4)//5
        branch.append([
            d+first+needle.labels["ridgeFresh"]["n"]+1,
            min(w[4],w[8])+expense("ridgeEmpty"),
            min(w[6],w[8])+expense("ridgeQ"),
            d+w[9]+34+36,
            d+reach+4+12+17+30,
            d+reach+4+16+24+21,
            base+4+7+1+30,
        ])
    values = tuple(map(min, zip(*branch, strict=True)))
    require(len(rows) == 27 and min(values) >= 85, "Fret lower excursion")
    return values


def anchors():
    clocks = needle.coldClockN()
    cold = [start+expense(k) for k,j,start,_ in clocks["price"]]
    cold.extend(44+9+1+expense(k) for k in ("ridgeAge","ridgeEmpty"))
    carry = min(expense(k) for k in [*needle.hotN, "shadow"])+10
    return min(cold), min(carry,*return_prices())


def price(prior, dates):
    require(prior["limits"] == [120,135,143] and prior["prices"] == (305,331,337),
            "Fret prefix")
    a, b, c = prior["limits"]
    frost, hot = dates
    body = min(a+108,b+frost,c+hot)
    require(body == 228 and body-1-a <= 107 and body-1-b <= 92 and body-1-c <= 84,
            "Fret joint price")
    return min(body+80, *prior["prices"][1:])


def check(prior=None):
    if prior is None:
        from . import network, return12
        prior = return12.check(network.networks(), manifests())
    rows = index()
    paid = calendar(rows)
    values = [certify(key, v, FOLDER) for key,v in rows.items()]
    total, peak, limit = zip(*values)
    new = anchors()
    require(new == (93,85), "Fret new windows")
    return dict(checks=len(rows), slots=paid, edges=sum(total), peak=max(peak),
                rejected=max(limit), stock=descent(), late=interference(),
                returns=return_prices(), windows=new, amount=price(prior, new))


def tail(amount):
    from ..prices import suffix
    return [suffix(x,y,ordinary=amount+47) for x,y in ((419,601),(474,527))]


def bill(parent=None, amount=308):
    z = relay.bill() if parent is None else parent
    old = tail(305)
    require(z["upper"] == 2887 and z["first9"] in (1729,1730) and
            [min(v) for v in old] == [z[k]-z["first9"] for k in ("lower","west")],
            "Fret history split")
    new = dict(z)
    e,w = map(min,tail(amount))
    new.update(ordinary=amount,lower=z["first9"]+e,west=z["first9"]+w)
    new.update(ms=17*new["lower"],westMs=17*new["west"],gap=new["upper"]-new["lower"])
    return new


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run", action="store_true", help="compile and compare the selected cases")
    p.add_argument("--control", action="store_true", help="with --run: compare alarm examples only")
    p.add_argument("--export", type=Path, help="new directory for generated C++ and grid")
    p.add_argument("keys", nargs="*", help="default: every case")
    a = p.parse_args()
    result = check()
    print("Fret:", result, flush=True)
    data = index()
    if a.control:
        require(a.run and not a.export, "use --control with --run only")
        data = {k: data[k] for k in CONTROLS}
    todo = a.keys or list(data)
    require(len(set(todo)) == len(todo) and set(todo) <= data.keys(), "Fret case selection")
    if a.export:
        a.export.mkdir()
        (a.export/"g").write_bytes(raw(manifests()["needle12a"]["tasks"]["purse"]["inputs"]["g"]))
    for key in todo:
        row = data[key]
        if a.export:
            (a.export/(key+".cpp")).write_bytes(build(row[0], row[1], row[2])[0])
        if a.run:
            execute(key, row, FOLDER, control=a.control)
    print("Conditional:", bill(amount=result["amount"]))


if __name__ == "__main__":
    main()
