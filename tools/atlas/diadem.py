"""12a + end: classify every short frontier before charging the last room."""
from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
import platform
import re
from struct import Struct
import subprocess
import tempfile

from . import crest, fret, needle
from .pier import replace
from .store import ROOT, manifests, raw, require, sha

FOLDER = ROOT / "cases" / "diadem"
SEAL = "103e367f0a05f17f5ba4c6e35a43df0e7358ca93162cc3fc910758bc9516fbd3"
FLAGS = ["-std=c++20", "-O3", "-msse4.1", "-Wall", "-Wextra", "-Werror",
         "-fmax-errors=3", "-ffp-contract=off", "-march=x86-64-v3"]
EXT = "39cf5b4abf8e854d621957eed41c334a938f185c565083064de68679715b8602"
SOCKET = "80da289608b4c74e78c1059c7ebbca85a95a88d79b3efa959029a78730e65e87"
PACK = Struct("<4i16h16B")

# Observe BEFORE the last relaxation join. Keep all escaped-domain failures.
TEETH = r'''ofstream teeth("fin",ios::binary);
static_assert(sizeof(Sky)==48);
void receipt(int x,int y,int q,Sky a){
   int r[4]={day,x,y,q};
   teeth.write((char*)r,16);teeth.write((char*)&a,48);
   req(x>=92&&x<=108&&day>0,"near gate");
   exits++;tally(parent);
}
'''


def observe(s):
    head = 'void settle(int x,int y,int q,Sky a){'
    s = replace(s, head, TEETH+head)
    s = replace(s, '    if(y<=21){\n        terminal();',
                '    if(y<=21){\n        receipt(x,y,q,a);')
    return replace(s, '    cout<<"Cleared "',
                   '    teeth.flush();req(teeth.good(),"teeth");\n    cout<<"Cleared "')


def sweep(label, row, more=1):
    k, mask, dates, kernel, _ = row
    base, n = fret.build(k, mask, dates)
    require(sha(base) == kernel and label == k+("x"+str(dates[0]) if dates else ""),
            "Diadem predecessor")
    gap = fret.STEP.get(k, 3)
    def guard(d):
        return f"if(day>{d}&&1000*(g+1)<cost[day-{d}])"
    s = replace(base.decode("ascii"), guard(gap), guard(gap+more))
    require("enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};" in s and
            "int16_t r,l,u,d,ax,bx,ay,by;" in s and "int16_t wr[4],wl[4];" in s and
            "uint8_t clk,grace,mark,attack,jump,half,high,refund,hop,ground,"
            "charged,leg,kick,extra,i1,i2;" in s and
            "constexpr int Q=3600, XS=6, YS=60," in s, "Diadem layout")
    code = observe(s).encode("ascii")
    job = manifests()["needle12a"]["tasks"][k]
    require(fret.FLAGS == FLAGS[-2:] and job["inputs"]["g"]["id"] == needle.labels[k]["world"]
            and not job["outputs"] and not (needle.labels[k]["prior"] or needle.labels[k]["masks"]),
            "Diadem full roots")
    return code, raw(job["inputs"]["g"]), ["g", str(n+more), "67", "0", "-", "-"]


def budgets(k, dates, code, horizon, more=1):
    """Reconstruct the maximum rejected calendar at the extended horizon."""
    data, = re.findall(rb"cost\[\]=\{([0-9,]+)\};", code)
    prices = list(map(int, data.split(b",")))
    gap = fret.STEP.get(k, 3)+more
    require(len(prices)+gap == horizon+1 and prices[-1] == 3019000,
            "Diadem time support")
    end, rate = fret.heat(k, dates)
    allowance = []
    for i in range(horizon+1):
        v = 290-14*i if k == "ridgeQ" else 160+rate-14*max(0, i-end-24)
        allowance.append(needle.height(max(v, 240)))
    require(max(allowance) <= 5000, "Diadem speed")
    upper = 0
    for day in range(1+gap, horizon+1):
        credit = (prices[day-gap]-1)//1000*1000
        for step in range(day+1, horizon+1):
            credit = needle.bonus(credit)+allowance[step]
        upper = max(upper, credit)
    require(upper < 3019000, "Diadem unsafe date cutoff "+k)
    return upper


def columns(data, n, first):
    # Don't weaken Fret's zero-terminal test for the unextended cases.
    head, last, empty = data.rsplit(b"\n", 2)
    m = re.fullmatch(rb"Cleared ([1-9][0-9]*) red 0 tainted 0 support 0 terminal ([0-9]+)", last)
    require(not empty and m is not None, "Diadem incomplete or escaped run")
    days = head.decode("ascii").splitlines()
    require(len(days) == n and all(v.isdigit() for d in days for v in d.split()),
            "Diadem unsigned traffic")
    rows = [list(map(int, line.split())) for line in days]
    require(all(len(row) == 20 and i == row[0] for i, row in enumerate(rows,1)) and
            rows[0][1] and 1 <= first <= n and rows[first-1][15] and
            all(not r[15] for r in rows[:first-1]), "Diadem injection")
    for x, y in zip(rows, rows[1:]):
        require(x[4] == y[1] and all(a <= b for a,b in zip(x[15:], y[15:], strict=True)),
                "Diadem broken links")
    return int(m.group(1)), max(max(row[1:5]) for row in rows), int(m.group(2))


def frontier(b, n, count):
    require(len(b) == PACK.size*count, "Diadem incomplete frontier")
    return Counter(classify(q, n) for q in PACK.iter_unpack(b))


def line(rows):
    return (str(len(rows))+"\n"+"".join(" ".join(map(str,row))+"\n" for row in rows)).encode("ascii")

# The handoff below is one-way inclusion, not a quotient by position.
# Active U keeps the entire extended refund/hop lease. For the cold
# group import the full far-bank split and all four ages, both directions.
# 'right' is the original narrower diagnostic, NOT the final coverage.
END = ("plain", "right", "climb", "east", "far", "lease", "westMark", "eastMark", "upper")
LEFT = range(3892, 3896)
RIGHT = range(3905, 3909)
HOT = range(3904, 3909)


def end_rows(label):
    if label == "westMark":
        return [(t,x,a,33,r,v,j,s) for t,x,a,_,r,v,j,s in end_rows("plain")]
    if label == "eastMark":
        return [(0,x,0,29,0,650,j,0) for x in RIGHT for j in range(1,5)]
    if label == "plain":
        return [(0, x, 0, 25, 0, -650, i, 0)
                for x in LEFT for i in range(1,5)] + [
                    (0, x, 0, 25, 0, 0, 0, 0) for x in range(3892,3909)]
    if label == "far":
        return [(0,x,0,10,0,v,n,0) for x in (*range(3896,3899),*range(3902,3905))
                for v in (650 if x>3900 else -650,) for n in range(1,5)]
    if label in ("east","lease"):
        return [(0,x,0,13 if label=="east" else 21,0,650,n,0)
                for x in RIGHT for n in range(1,5)]
    if label == "right":
        return [(0, x, 0, 13, 0, 170 if x < 3908 else 250, n, 0)
                for x in RIGHT for n in range(1, 4 if x < 3908 else 5)]
    require(label in ("climb","upper"), "Diadem end group")
    return []  # generated internally by -2, see end_task


def end_task(label):
    hot = label in ("climb","upper")
    k = "hot" if hot else ("gap6" if label == "far" else ("pure23" if label.endswith("Mark") else "pure15"))
    spec = manifests()["mull"]["tasks"][k]
    require(spec["flags"] == FLAGS[-2:], "Diadem end options")
    b = raw(spec["kernel"])
    crest.body(b)
    if hot:
        old = b"for(int x=3892;x<=3908;x++){\n            State z=seed({x,18,0,0,0,0,0});"
        require(b.count(old) == 1 and b"z.be=z.bw=12;z.hop=3;" in b and
                HOT == range(3904, 3909), "Diadem full attack")
        b = b.replace(old, old.replace(b"3892", b"3904" if label=="climb" else b"3900"))
        return b, b"", ["47", "7", "-2", "0", "1"]
    args = ["47", "7", "0", "0", "1"]
    rows = sorted(end_rows(label))
    if label == "far":
        require(line(rows) == raw(spec["stdin"]), "Diadem gap 4-6 roots")
    if label in ("plain","westMark"):
        y, *old = raw(spec["stdin"]).splitlines()
        require(int(y) == len(old) and
                rows == [tuple(map(int,x.split())) for x in old if int(x.split()[5]) <= 0],
                "Diadem old cold rows")
    return b, line(rows), args


def classify(q, n):
    """Deadline signature for payment. Do NOT read q[12:20].

    The incoming room resets main speed before the next old-wall check.
    Hence we even allow a bank where the earlier room's speed projection
    no longer needed one.
    """
    day, x, y, mode = q[:4]
    mark, atk, refund, flat = q[22], q[23], q[27], q[33]
    X = 3800+x
    require(day == n and 12 <= y <= 21 and 3892 <= X <= 3908,
            "Diadem early or unknown exit")
    require(mark <= 1 and refund <= 12, "Diadem marker")
    if mode == 3:
        require(X >= 3900 and 1 <= atk <= 18 and not (flat or mark), "Diadem hot column")
        return "climb"
    require(mode in (0,4) and not atk, "Diadem cold expiry")
    return "ridge" if X in RIGHT else "tube"


def diagnostic(q, n):
    """Only describes the controller fields. No transfer lemma for their amounts."""
    day, x, y, mode = q[:4]
    east, west = q[12:16], q[16:20]
    mark, atk, refund, hop, flat = q[22], q[23], q[27], q[28], q[33]
    X = 3800+x
    require(day == n and 12 <= y <= 21 and 3892 <= X <= 3908,
            "Diadem early or unknown exit")
    require(min(*east, *west) >= 0 and not mark and refund <= 12, "Diadem resource")
    if mode == 3:
        require(X in HOT and 1 <= atk <= 18 and
                not any(east+west) and not flat, "Diadem unsold attack")
        return "climb"
    require(mode in (0,4) and not atk and flat <= 18, "Diadem unsold mode")
    require(not any(west) or (X in LEFT and max(west) <= 650*6), "Diadem west bank")
    if any(east):
        require(X in RIGHT and not any(west) and not (hop or flat) and
                ((X < 3908 and max(east) <= 170*6 and east[3] == 0) or
                 (X == 3908 and max(east) <= 250*6)), "Diadem east bank")
        return "right"
    return "plain"


@lru_cache(None)
def tasks():
    rows = fret.index()
    require(fret.calendar(rows) == 112 and not rows.keys() & set(END), "Diadem scope")
    return rows


def prepare(label):
    return end_task(label) if label in END else sweep(label, tasks()[label])


def item(code, data, cmd, ledger, fin):
    return {"code":sha(code), "input":sha(data), "args":cmd, "stdout":sha(ledger),
            "frontier":sha(fin) if fin else None}


def index():
    b = (FOLDER/"index.json").read_bytes()
    require(sha(b) == SEAL, "Diadem case file")
    extra = (FOLDER/"extension.json").read_bytes()
    require(sha(extra) == EXT, "Diadem full reopening")
    primary, more = json.loads(b), json.loads(extra)
    require(not (primary.keys() & more.keys()) and set(more) == {"far","east"},
            "Diadem independent extension")
    patch = (FOLDER/"socket.json").read_bytes()
    require(sha(patch) == SOCKET and set(json.loads(patch)) == {"lease","westMark","eastMark","upper"},
            "Diadem no-hop interface")
    return primary | more | json.loads(patch)


def read(label, ticket):
    table = (FOLDER/(label+".out")).read_bytes()
    path = FOLDER/(label+".bin")
    fin = path.read_bytes() if path.is_file() else b""
    require(path.exists() == bool(fin) and item(*prepare(label), table, fin) == ticket,
            "Diadem witness "+label)
    return table, fin

def control():
    """Crest's positive bank without any of the new handoff information."""
    spec = manifests()["mull"]["tasks"]["pure15"]
    rows = [(0,x,0,25,0,650,i,0) for x in RIGHT for i in range(1,5)]
    y, *old = raw(spec["stdin"]).splitlines()
    require(len(old) == int(y) and
            rows == [tuple(map(int,x.split())) for x in old if int(x.split()[5]) > 0],
            "Diadem wide entries")
    log = (FOLDER/"loose.out").read_bytes()
    require(sha(log) == "53d2277f8e1a472da66f11667dff309ceb2dc62976236b737b762743b84e7ed1"
            and sha(line(rows)) == "24d1a46517c4a3f84039a057c591c5543fc1144c53b54d2d0e3a6b194c806d43",
            "Diadem loose control")
    return line(rows), log


def execute(label, ticket, loose=False):
    """No warm masks, no shared scratch and no acceptance of a truncated table."""
    require(platform.system() == "Linux" and platform.machine() == "x86_64",
            "Diadem needs Linux x86-64")
    expected, certificates = read(label, ticket)
    code, data, args = prepare(label)
    body = label not in END
    if loose:
        require(label == "right" and not certificates, "Diadem control only on right")
        data, expected = control()
        label = "loose"
    print("Start", label, *args, flush=True)
    with tempfile.TemporaryDirectory(prefix="diadem-") as temp:
        p = Path(temp).resolve()
        exe = str(p/"check")
        subprocess.run(["g++", *FLAGS, "-x", "c++", "-", "-o", exe],
                       cwd=p, input=code, check=True, timeout=200)
        if body:
            (p/"g").write_bytes(data)
        cmd = ["prlimit", "--as="+("4800000000" if body else "3600000000"),
               "--fsize="+("200000000" if body else "20000000"), "--", exe, *args]
        result = subprocess.run(cmd, cwd=p, input=b"" if body else data, capture_output=True,
                                timeout=1200, check=True)
        out = p/"fin"
        require(out.is_file() == body and result.stdout == expected and
                (not body or out.read_bytes() == certificates),
                "Diadem differing receipt "+label)
    print("Verified", label, sha(expected), len(certificates)//PACK.size, flush=True)


def verify_table(label, ticket):
    t, tiles = read(label, ticket)
    if label in END:
        require(not tiles, "Diadem end files")
        return [first for first, _ in crest.closure(t, 47, 7)]
    k, _, dates, _, _ = tasks()[label]
    code, _, args = prepare(label)
    n = int(args[1])
    first = ((dates[0] if dates else int(k[1:])) if k in needle.hotN
             else (16 if k == "shadow" else 1))
    total, maximum, count = columns(t, n, first)
    reach = budgets(k, dates, code, n)
    return total, maximum, reach, frontier(tiles, n, count)


def replay(labels):
    db = index()
    require(db.keys() == tasks().keys() | set(END), "Diadem inventory")
    keys = labels or list(db)
    require(len(keys) == len(set(keys)) and set(keys) <= db.keys(), "Diadem selection")
    for label in keys:
        verify_table(label, db[label])
        execute(label, db[label])

def check(prefix=None, high=None, summit=None):
    from . import diadem_clock as clocks
    if prefix is None or summit is None:
        from . import network, return12
        full = network.networks()
        if prefix is None:
            prefix = return12.check(full, manifests())
        if summit is None:
            summit = crest.check(full, manifests())
    if high is None:
        high = fret.check(prefix)
    db = index()
    require(db.keys() == tasks().keys() | set(END), "Diadem incomplete suite")
    hop = clocks.socket()
    control()  # separate, NOT used to close any layer
    covered = {k:verify_table(k, db[k]) for k in END}
    require(covered == {"plain":[42,47,0],"right":[42,47,0],"climb":[41,43,45,47,0],
                        "east":[42,47,0],"far":[41,47,0],
                        "lease":[42,47,0],"westMark":[41,47,0],
                        "eastMark":[41,45,47,0],"upper":[41,43,45,47,0]},
            "Diadem terminal stages")
    sold = Counter()
    full = {}
    edges = peak = risk = 0
    for key, (root, *_) in tasks().items():
        total, width, cut, counter = verify_table(key, db[key])
        sold.update(counter)
        edges += total
        peak = max(peak, width)
        risk = max(risk, cut)
        price = int(db[key]["args"][1])+1
        require(full.setdefault(root,price) == price, "Diadem different injection dates")
    require(sold == Counter(tube=5928, ridge=1444, climb=82) and
            {"plain","lease","westMark","eastMark","far","upper"} <= covered.keys(),
            "Diadem transfer count")
    cold, low, windows = clocks.dates(full)
    return dict(tables=len(db), traffic=edges, peak=peak, budget=risk,
                receipts=dict(sold), hop=hop, phases=clocks.overlap(), end=covered,
                returns=[a+b for a,b in low], cold=[a+b for a,b in cold],
                windows=windows, amount=clocks.bound(prefix, high, summit, windows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", action="store_true", help="repeat selected cases on Linux")
    parser.add_argument("--loose", action="store_true", help="rerun the open east-bank control only")
    parser.add_argument("--export", type=Path, help="new directory for controller sources and inputs")
    parser.add_argument("keys", nargs="*", help="default all 42 arrival and 9 end cases")
    args = parser.parse_args()
    db = index()
    if args.loose:
        require(not (args.keys or args.run or args.export), "use --loose alone")
        execute("right", db["right"], loose=True)
        return
    require(not args.keys or args.run or args.export, "use --run or --export")
    keys = args.keys or list(db)
    require(len(keys) == len(set(keys)) and set(keys) <= db.keys(), "Diadem selection")
    print("Diadem:", check(), flush=True)
    if args.export:
        args.export.mkdir()
        for k in keys:
            b, data, flags = prepare(k)
            (args.export/(k+".cc")).write_bytes(b)
            (args.export/(k+(".in" if k in END else ".grid"))).write_bytes(data)
            (args.export/(k+".args")).write_text(" ".join(flags)+"\n", encoding="ascii")
    if args.run:
        replay(keys)


if __name__ == "__main__":
    main()
