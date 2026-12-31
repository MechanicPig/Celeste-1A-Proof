"""Price the entire 12a/end interface, not one deadline at a time."""
from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
import platform
import re
import subprocess
import tempfile

from . import crest, diadem, fret, lancet, needle, ogee_screen
from .pier import replace
from .store import ROOT, manifests, raw, require, sha

FOLDER = ROOT / "cases" / "ogee"
DIGEST = "6419eccd65150006b76fba65d9e718c70306526b6b9ceaa29bace58baa68117b"
END = lancet.NEAR | {"farCheck", "upper"}
CONTROL = {"farCheck", "oldA", "oldC"}
REUSE = {"purse", "ridgeQ"} | {k for k in needle.labels if k.startswith("shaft")}
VERTICAL = {k for k in needle.hotN if k.startswith("u")}
MIXED = {"a10", "a12", "a15", "a19"}


def tariff(x, hot):
    require(3892 <= x <= 3908, "Ogee location")
    if not hot or x >= 3904:
        return 50
    if x >= 3898:
        return 49
    return 47 if x in (3895,3896) else 48


def price(n, arrivals):
    """Real step beyond n costs at least n+1+47. A record may cost more."""
    best = n+1+47
    for t, x, cold, possible in arrivals:
        require(1 <= t <= n and min(cold,possible) >= 0 and cold+possible > 0,
                "Ogee transfer")
        if cold:
            best = min(best, t+tariff(x,False))
        if possible:
            best = min(best, t+min(tariff(x,True),tariff(x,False)))
    return best


def finish(k):
    require(k in END, "Ogee end case")
    if k == "upper":
        spec = manifests()["mull"]["tasks"]["hot"]
        require(spec["flags"] == diadem.FLAGS[-2:], "Ogee flags")
        code = raw(spec["kernel"])
        crest.body(code)
        data = diadem.line([(0,x,18,0,0,0,0,0) for x in range(3904,3909)])
    else:
        code,data,args = lancet.finish("gap" if k=="farCheck" else k)
        require(args == ["48","8","0","0","1"], "Ogee intake")
    return code,data,["49","8","0","0","1"]


def stages(k, report):
    require(k in END, "Ogee end key")
    if k == "farCheck":
        # Deliberately NOT a clearance. Pin all seven non-empty layers.
        v = [list(map(int,line.split()[::2])) for line in report.splitlines()]
        a = tuple(r[1] for r in v)
        require([r[0]for r in v]==list(range(1,8)) and a==(41,47,48,48,48,48,49) and
                v[-1][4]==99840, "Ogee remote wall control")
        return a
    return tuple(t for t,_ in crest.closure(report,49,8))


@lru_cache(None)
def tasks():
    prior = lancet.tasks()
    present = {}
    for k in prior:
        if k in VERTICAL | REUSE:
            continue
        if k in MIXED:
            present[k+"Jump"] = (k, "spent")
            present[k+"Up"] = (k, "retired")
        else:
            present[k] = (k, "regular")
    present["oldA"] = ("a19", "regular")
    present["oldC"] = ("c22", "control")
    present["outside"] = ("c22", "control")
    return present


def family(s, mode):
    old = "a.attack=a.extra=a.i2=18;a.hop=1;a.refund=12;a.grace=5;"
    if mode == "spent":
        return replace(s,old,old.replace("a.attack=a.extra", "a.attack=0;a.extra"))
    if mode == "retired":
        return replace(s,old,"a.attack=7;a.extra=a.i2=18;a.zap();a.r=a.l=90*XS;a.grace=5;")
    require(mode in ("regular","control"), "Ogee combination")
    return s

def prepare(label):
    if label in END:
        return finish(label)
    root,mode = tasks()[label]
    k,mask,dates = lancet.tasks()[root]
    code,n,delta = lancet.ramp(k,mask,dates,3)
    s = family(code.decode("ascii"),mode)
    narrow = label in ("c22","outside")
    if narrow:
        s = ogee_screen.screen(s, label=="outside")
    b = s.encode("ascii")
    diadem.budgets(k,dates,b,n,delta)
    # Includes the checks of the old kernel, grid and absence of masks.
    _,data,old = lancet.describe(root)
    require(n == 1+int(old[1]), "Ogee relative horizon")
    if narrow:
        data += ogee_screen.data()
    return b,data,["g",str(n),"67","0","-","-"]


def normalize(report):
    # Restore the baseline flags only for the day-by-day identity check.
    b,c = re.subn(rb" red [1-9][0-9]* tainted [1-9][0-9]* support 0 ",
                  b" red 0 tainted 0 support 0 ", report)
    require(c==1, "Ogee OR flags not propagated")
    return b


def inspect(label, report, grid):
    root,_ = tasks()[label]
    k,_,dates = lancet.tasks()[root]
    _,_,args = prepare(label)
    n = int(args[1])
    first = ((dates[0] if dates else int(k[1:])) if k in needle.hotN
             else (16 if k == "shadow" else 1))
    if label == "outside":
        report = normalize(report)
    traffic, peak, count = diadem.columns(report,n,first)
    rows = list(lancet.arrivals(grid,n,count))
    return n,traffic,peak,count,rows


def index():
    b = (FOLDER/"index.json").read_bytes()
    require(sha(b)==DIGEST, "Ogee case manifest")
    data = json.loads(b)
    require(set(data) == set(tasks()) | END, "Ogee case list")
    return data


def read(k, ticket):
    a = (FOLDER/(k+".out")).read_bytes()
    path = FOLDER/(k+".grid")
    b = path.read_bytes() if path.is_file() else b""
    require(path.exists()==bool(b) and diadem.item(*prepare(k),a,b)==ticket,
            "Ogee receipt "+k)
    return a,b


def execute(k,ticket,report,grid):
    require(platform.system()=="Linux" and platform.machine()=="x86_64", "Ogee requires Linux x86-64")
    code,data,args = prepare(k)
    body = k not in END
    require(diadem.item(code,data,args,report,grid)==ticket, "Ogee replay "+k)
    print("Control" if k in CONTROL else "Start",k,*args,flush=True)
    with tempfile.TemporaryDirectory(prefix="ogee-") as temp:
        p = Path(temp).resolve()
        exe = str(p/"check")
        subprocess.run(["g++", *diadem.FLAGS, "-x", "c++", "-", "-o", exe],
                       cwd=p,input=code,check=True,timeout=240)
        if body:
            (p/"g").write_bytes(data)
        cmd = ["prlimit", "--as="+("4900000000" if body else "3650000000"),
               "--fsize=20000000","--",exe,*args]
        result = subprocess.run(cmd,cwd=p,input=b"" if body else data,capture_output=True,
                                timeout=1200,check=True)
        gate = p/"fin"
        require(gate.is_file()==body and result.stdout==report and
                (not body or gate.read_bytes()==grid), "Ogee output "+k)
    print("Verified",k,sha(report),sha(grid),flush=True)

def check_keys():
    prior = lancet.tasks()
    roots = {k for k,_,_ in prior.values()}
    require(roots==needle.labels.keys() and VERTICAL=={"u01","u07","u10","u12","u15","u19"},
            "Ogee inlet groups")
    pairs = Counter(v for k,v in tasks().items() if k not in CONTROL|{"outside"})
    want = [(k,m) for k in prior if k not in REUSE|VERTICAL
            for m in (("spent","retired") if k in MIXED else ("regular",))]
    require(pairs==Counter(want) and not (VERTICAL & REUSE) and len(REUSE)==9,
            "Ogee missing origin")
    require(lancet.suite()=={"pure15":49,"pure23":49,"gap6":24},"Ogee re-opened roots")
    # Unit prices for the C++ poison test: the printed day and X-3800.
    for x in range(3892,3909):
        for hot in (False,True):
            dx = x-3800
            in_flag = (50 if dx>=104 else 49 if dx>=98 else
                       47 if dx in (95,96) else 48) if hot else 50
            require(in_flag==tariff(x,hot) and in_flag<=tariff(x,False),
                    "Ogee tariff direction")


def verify_cases(data):
    require(set(data)==set(tasks())|END, "Ogee missing control or slice")
    check_keys()
    summary = {}
    cost = {}
    stages_seen = {}
    old = {}
    marked = []
    for label,ticket in data.items():
        report,grid = read(label,ticket)
        if label in END:
            require(not grid, "Ogee end arrivals")
            stages_seen[label] = stages(label,report)
            continue
        n,work,peak,count,rows = inspect(label,report,grid)
        quote = price(n,rows)
        if label in CONTROL|{"outside"}:
            require(quote==n+47, "Ogee lost control")
            old[label]=(normalize(report) if label=="outside" else report,grid)
            if label=="outside":
                marked=[(t,x,h) for t,x,_,h in rows if h and t+tariff(x,True)<n+48]
            continue
        if label=="c22":
            alive=[int(line.split()[4])for line in report.splitlines()[:-1]]
            require(not count and n==77 and alive[63]==20 and not any(alive[64:]),
                    "Ogee inside gate")
        require(quote==n+48, "Ogee cheap gate "+label)
        root = lancet.tasks()[tasks()[label][0]][0]
        require(cost.setdefault(root,quote)==quote, "Ogee two clocks")
        summary[label]=(work,peak,count,sum(h for t,x,c,h in rows))
    require(stages_seen.keys()==END and old.keys()=={"oldA","oldC","outside"} and
            old["outside"]==old["oldC"] and marked==[(77,3895,2),(77,3896,2)] and
            "c22" in summary, "Ogee constrained case")
    previous = lancet.index()
    for k in REUSE:
        report,grid = lancet.read(k,previous[k])
        n,_,_,count,*_ = lancet.inspect(k,report,grid)
        rows = list(lancet.arrivals(grid,n,count))
        require(k not in cost and price(n,rows)==n+48, "Ogee reusable date")
        cost[k]=n+48
    require(set(cost)==needle.labels.keys()-VERTICAL, "Ogee incomplete pricing")
    return cost, summary, stages_seen, marked


def check(prefix=None, previous=None):
    from . import ogee_clock as clock
    if prefix is None:
        from . import network, return12
        prefix = return12.check(network.networks(),manifests())
    if previous is None:
        previous = lancet.check(prefix)
    cost,summary,ends,q = verify_cases(index())
    traffic,peak,counts,hot = zip(*summary.values(),strict=True)
    return dict(tables=len(summary),work=sum(traffic),peak=max(peak),arrivals=sum(counts),
                possible=sum(hot),armed=q,stages=ends,prices=clock.components(cost)[-1],
                grace=clock.last_jump(),strip=clock.shaft(),motor=clock.motor(),
                amount=clock.aggregate(prefix,previous,cost))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--run",action="store_true",help="Recompute evidence, including controls")
    cli.add_argument("--export",type=Path,help="Emit sources, input and arguments to a fresh directory")
    cli.add_argument("keys",nargs="*")
    a = cli.parse_args()
    data = index()
    todo = a.keys or list(data)
    require(not a.keys or a.run or a.export, "Use --run or --export")
    require(set(todo)<=data.keys() and len(todo)==len(set(todo)), "Ogee label")
    print("Ogee:",check(),flush=True)
    if a.export:
        a.export.mkdir()
    for k in todo:
        if a.export:
            code,b,args = prepare(k)
            (a.export/(k+".cc")).write_bytes(code)
            (a.export/(k+(".in" if k in END else ".grid"))).write_bytes(b)
            (a.export/(k+".args")).write_text(" ".join(args)+"\n",encoding="ascii")
        if a.run:
            execute(k,data[k],*read(k,data[k]))


if __name__ == "__main__":
    main()
