"""Upper shaft: expose all near-exits by column, time and possible up attack."""
from __future__ import annotations

import argparse
from functools import lru_cache
import json
import platform
from pathlib import Path
import subprocess
import tempfile

from . import crest, diadem, fret, needle
from .pier import replace
from .store import ROOT, manifests, raw, require, sha

FOLDER = ROOT / "cases" / "lancet"
DIGEST = "2172662f64f2f370f8ddda9689878af37779027c7403318aa944c13d38151377"
TRANSFER = r'''uint64_t front[112][17][2]{};
static_assert(sizeof(Sky)==48);
void receipt(int x,int y,int q,Sky a){
   req(y>=12&&y<=21&&x>=92&&x<=108&&day>0&&day<112,"near gate");
   int h=(q==U||q==T||a.attack);
   front[day][x-92][h]++;
   exits++;tally(parent);
}
void flushGates(){
   ofstream f("fin");
   for(int t=1;t<=stopAt;t++)for(int j=0;j<17;j++)
     if(front[t][j][0]||front[t][j][1]){
       f<<t<<' '<<3892+j<<' '<<front[t][j][0]<<' '<<front[t][j][1]<<'\n';
     }
   f.close();req(f.good(),"write gates");
}
'''


def open_gate(s):
    """Only y<=18 crosses for BOTH postures. Leave 19..21 in the walk."""
    head = "void settle(int x,int y,int q,Sky a){"
    s = replace(s, head, TRANSFER+head)
    s = replace(s, '''    if(y<=21){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }''', '''    if(y<=21){
        receipt(x,y,q,a);
        if(day==stopAt||y<=18)return;
    }''')
    return replace(s, '    cout<<"Cleared "', '    flushGates();\n    cout<<"Cleared "')


def ramp(k, mask, dates, extra):
    code, old = fret.build(k,mask,dates)
    require(extra >= 1 and (k != "ridgeFresh" or extra >= 2), "Lancet scope")
    gap = fret.STEP.get(k,3)
    shift = gap+extra if k != "ridgeFresh" else extra-1
    def guard(d):
        return f"if(day>{d}&&1000*(g+1)<cost[day-{d}])"
    s = replace(code.decode("ascii"), guard(gap), guard(shift))
    require("enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};" in s and
            "    if(!permitted(x,y,q,a))return;" in s and "exit(5);" in s,
            "Lancet mechanics")
    return open_gate(s).encode("ascii"), old+shift-gap, shift-gap


@lru_cache(None)
def tasks():
    prior = diadem.tasks()
    items = {key: (k,mask,dates) for key,(k,mask,dates,_,_) in prior.items()}
    require(items["c22"] == ("c22","-",[]) and "ridgeFresh" not in items,
            "Lancet upstream")
    items["c22"] = ("c22","gC115:195",[])
    items["ridgeFresh"] = ("ridgeFresh","-",[])
    return items


def describe(key):
    k,mask,dates = tasks()[key]
    code,n,add = ramp(k,mask,dates,2)
    job = manifests()["needle12a"]["tasks"][k]
    require(job["kernel"]["id"] == needle.labels[k]["code"] and
            job["inputs"]["g"]["id"] == needle.labels[k]["world"] and
            not job["outputs"] and not needle.labels[k]["masks"] and not needle.labels[k]["prior"],
            "Lancet clear start")
    diadem.budgets(k,dates,code,n,add)
    return code,raw(job["inputs"]["g"]),["g",str(n),"67","0","-","-"]


def arrivals(data, n, count):
    """A sparse table does not assert availability at missing days."""
    lines = data.decode("ascii").splitlines()
    total = 0
    old = (0,0)
    for line in lines:
        fields = line.split()
        require(len(fields) == 4 and all(w.isdigit() for w in fields), "Lancet gate fields")
        t,x,c,h = map(int,fields)
        require((t,x) > old and 1 <= t <= n and 3892 <= x <= 3908 and c+h > 0,
                "Lancet gate order")
        total += c+h
        old = (t,x)
        yield t,x,c,h
    require(total == count and total < 2**64, "Lancet lost arrivals")


def inspect(label,t,fin):
    k,_,dates = tasks()[label]
    _,_,args = describe(label)
    n = int(args[1])
    first = ((dates[0] if dates else int(k[1:])) if k in needle.hotN
             else (16 if k == "shadow" else 1))
    bills,peak,count = diadem.columns(t,n,first)
    rows = list(arrivals(fin,n,count))
    hot = sum(h for _,_,_,h in rows)
    tail = min((x for day,x,_,h in rows if h and day==n), default=3909)
    before = min((x for day,x,_,h in rows if h and day<n), default=3909)
    return n,bills,peak,count,hot,tail,before

# A, B, C are not different physics: partition Crest's inputs into
# neutral, west and east. Drop only the bit whose premise we check.
KIND = ("flat", "mark")
GROUPS = ("Z","L","R")
NEAR = {m+s for m in KIND for s in GROUPS}
END = NEAR | {"gap", "rightU", "middleU", "shortU", "leftU"}


def near(label):
    require(label in NEAR, "Lancet end group")
    bits = 21 if label.startswith("flat") else 29
    if label.endswith("Z"):
        return [(0,x,0,bits,0,0,0,0) for x in range(3892,3909)]
    left = label.endswith("L")
    return [(0,x,0,bits,0,-650 if left else 650,n,0)
            for x in (diadem.LEFT if left else diadem.RIGHT) for n in range(1,5)]


def finish(label):
    require(label in END, "Lancet end key")
    if label in NEAR:
        k = "pure15" if label.startswith("flat") else "pure23"
        code = raw(manifests()["mull"]["tasks"][k]["kernel"])
        data = diadem.line(near(label))
    elif label == "gap":
        code,data,_ = diadem.end_task("far")
    elif label == "rightU":
        code,data,_ = diadem.end_task("climb")
    else:
        code = raw(manifests()["mull"]["tasks"]["hot"]["kernel"])
        xs = {"middleU":range(3898,3904),"shortU":[3897],"leftU":range(3892,3895)}[label]
        data = diadem.line([(0,x,18,0,0,0,0,0) for x in xs])
    crest.body(code)
    args = ["47" if label in ("leftU","shortU") else "48", "8",
            "-2" if label=="rightU" else "0", "0", "1"]
    return code,data,args


def suite():
    full = {}
    for mark,k in zip(KIND, ("pure15","pure23"), strict=True):
        full[k] = [(t,x,a,b+4,u,v,n,post) for s in GROUPS
                   for t,x,a,b,u,v,n,post in near(mark+s)]
    full["gap6"] = diadem.end_rows("far")
    count = crest.intake(range(3892,3909),full)
    for k in full:
        job = manifests()["mull"]["tasks"][k]
        require(raw(job["stdin"]) == diadem.line(sorted(full[k])),
                "Lancet original coverage")
    return count


def check_end(label,ledger):
    _,_,args = finish(label)
    price,passes = map(int,args[:2])
    return tuple(t for t,_ in crest.closure(ledger,price,passes))


def prepare(key):
    if key in END:
        return finish(key)
    if key == "comparison":
        code,n,m = ramp("c22","-",[],2)
        diadem.budgets("c22",[],code,n,m)
        return code,describe("c22")[1],["g",str(n),"67","0","-","-"]
    return describe(key)


def index():
    b = (FOLDER/"index.json").read_bytes()
    require(sha(b)==DIGEST, "Lancet case manifest")
    data = json.loads(b)
    require(set(data) == set(tasks()) | END | {"comparison"}, "Lancet coverage")
    return data


def read(key,entry):
    table = (FOLDER/(key+".out")).read_bytes()
    path = FOLDER/(key+".grid")
    fin = path.read_bytes() if path.is_file() else b""
    require(path.exists() == bool(fin) and diadem.item(*prepare(key),table,fin)==entry,
            "Lancet receipt "+key)
    return table, fin


def execute(key,ticket,ledger,fin):
    require(platform.system()=="Linux" and platform.machine()=="x86_64", "Lancet requires Linux x86-64")
    code,data,args = prepare(key)
    body = key not in END
    require(diadem.item(code,data,args,ledger,fin)==ticket, "Lancet replay "+key)
    print("Start" if key!="comparison" else "Control",key,*args,flush=True)
    with tempfile.TemporaryDirectory(prefix="lancet-") as temp:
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
        require(gate.is_file()==body and result.stdout==ledger and
                (not body or gate.read_bytes()==fin), "Lancet output "+key)
    print("Verified",key,sha(ledger),sha(fin),flush=True)

def clean_band(rows):
    # A release at the LAST permitted date gets 47 more updates, at
    # an earlier date allow 48. This is a necessary, not sufficient,
    # column test. Do not require a receipt at every date.
    return all((not hot or (x >= (3897 if t==n else 3898)))
               for n,t,x,hot in rows)


def verify_cases(data):
    timers = {}
    stats = []
    points = []
    stages = {}
    for label,ticket in data.items():
        ledger,fin = read(label,ticket)
        if label in END:
            require(not fin, "Lancet unexpected arrivals")
            stages[label] = check_end(label,ledger)
            continue
        if label == "comparison":
            n,_,_,_,_,x,_ = inspect("c22",ledger,fin)
            require(n==76 and x==3892 and
                    any(t==76 and X in (3895,3896) and hot
                        for t,X,cold,hot in arrivals(fin,n,int(ledger.split()[-1]))),
                    "Lancet control lost risky columns")
            continue
        k = tasks()[label][0]
        r = inspect(label,ledger,fin)
        n,_,_,count,_,_,_ = r
        require(timers.setdefault(k,n)==n, "Lancet unequal days")
        stats.append(r)
        points.extend((n,t,x,hot) for t,x,cold,hot in arrivals(fin,n,count))
    require(stages.keys()==END and
            stages["shortU"] == (44,0) and stages["leftU"] == (41,47,47,0)
            and stages["middleU"] == (43,48,0), "Lancet terminal population")
    require(clean_band(points), "Lancet hit a cheap entrance")
    return timers, stats, stages


def check(prefix=None, fret_prior=None, receipt=None):
    from . import lancet_clock as cost
    if prefix is None:
        from . import network, return12
        prefix = return12.check(network.networks(),manifests())
    if fret_prior is None:
        fret_prior = fret.check(prefix)
    if receipt is None:
        receipt = diadem.check(prefix,fret_prior)
    timers,stats,stages = verify_cases(index())
    return dict(tables=len(stats),sales=sum(s[1] for s in stats),peak=max(s[2] for s in stats),
                exits=sum(s[3] for s in stats),armed=sum(s[4] for s in stats),
                east=(min(s[5] for s in stats), min(s[6] for s in stats)),
                clocks=[cost.fees(timers,e) for e in (47,48)], motor=cost.motor(), socket=cost.socket(),
                groups=suite(), stages=stages,
                amount=cost.aggregate(prefix,fret_prior,receipt,timers))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--run",action="store_true",help="compile and replay, default all cases including the comparison")
    cli.add_argument("--export",type=Path,help="write sources and grids to a new directory")
    cli.add_argument("keys",nargs="*")
    a = cli.parse_args()
    data = index()
    todo = a.keys or list(data)
    require(not a.keys or a.run or a.export, "use --run or --export")
    require(set(todo)<=data.keys() and len(todo)==len(set(todo)), "Lancet key")
    print("Lancet:",check(),flush=True)
    if a.export:
        a.export.mkdir()
    for label in todo:
        if a.export:
            code,b,args = prepare(label)
            (a.export/(label+".cc")).write_bytes(code)
            (a.export/(label+(".in" if label in END else ".grid"))).write_bytes(b)
            (a.export/(label+".args")).write_text(" ".join(args)+"\n",encoding="ascii")
        if a.run:
            execute(label,data[label],*read(label,data[label]))


if __name__ == "__main__":
    main()
