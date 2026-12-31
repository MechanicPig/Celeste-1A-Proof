"""Cantor. A compact forward certificate of the two tariffs for 5 -> 6."""
from __future__ import annotations

import json

from . import cantor_code as code, dove
from .store import ROOT, raw, require, sha

FOLDER = ROOT / "cases" / "cantor"
DIGEST = "ec15cde650e008da5f2c6bd84747889c368e9e8fe511278cca531ee0a1cf8413"

# Table lengths deliberately overlap the calendar exclusions.  The early group
# includes T=19 in the computation but real first rides start at T>=20.
STOCK = {
    "left": ("smallD",20,"source"), "leftCheck": ("smallD",20,"audit"),
    "normal": ("launchD",46,"source"), "normalCheck": ("launchD",46,"audit"),
}
# name: (law, days, preceding observations, partition change)
STATIC = {
    "root0": ("contact",19,"",0), "root1": ("contact",19,"root0",1),
    "root2": ("contact",19,"root1",2), "root3": ("contact",19,"root2",3),
    "first": ("guard",85,"",0), "east": ("guard",85,"first",42),
    "spare": ("rebuild",59,"",0),
}
# name: (first cohort, last cohort, horizon, base program, stock stream)
COHORTS = {
    "infant": (15,19,94,"infant","left"),
    "late": (26,45,120,"tail","normal"),
    "early": (19,25,119,"hot0","short"),
}
# No hash of a completed state is ever used as a cross-machine key.  All these
# tests start from the complete corresponding rider stream.
MOTION = {
    "infant": ("infant","","infant"),
    "late0": ("late","","tail"),
    "late1": ("late","late0","hot1"),
    "late2": ("late","late1","wall"),
    "drive": ("early","","hot0"),
    "coast": ("early","drive","hot1"),
    "ramp": ("early","coast","wall"),
    "aisle": ("early","ramp","aisle"),
    "step41": ("early","aisle","threshold",41,430),
    "step35": ("early","step41","threshold",35,395),
    "car": ("early","step35","car",5),
    "low": ("early","car","final","low",5),
    "slow": ("early","car","final","slow",5),
    "needle": ("early","car","final","needle",5),
}
# Proposed stamps. Store a contiguous set of pages; the unchanged prefix
# and suffix are taken from the named table. Days here start at one.
PATCH = {
    "root0": ("",1,19), "root1": ("",1,19), "root2": ("",1,19),
    "first": ("",1,85),
    "late0": ("",1,94), "late1": ("",1,94),
    "drive": ("",1,100), "coast": ("",1,100), "ramp": ("",1,100),
    "aisle": ("ramp",34,100), "step41": ("aisle",33,40),
    "step35": ("step41",26,34), "car": ("step35",26,100),
    "needle": ("car",25,100),
}
KEYS = (*STOCK,*STATIC,*MOTION)
FLAGS = ["-std=c++20","-O3","-msse4.1","-Wall","-Wextra","-Werror","-fmax-errors=3"]


def index():
    b = (FOLDER/"index.json").read_bytes()
    require(sha(b)==DIGEST, "Cantor register")
    z = json.loads(b)
    require(tuple(z)==KEYS and {k for k in z if "patch" in z[k]}==PATCH.keys(),
            "Cantor inventory")
    return z


def read(name,row):
    out = (FOLDER/(name+".out")).read_bytes()
    require(sha(out)==row["out"], "Cantor record "+name)
    return out


def pages(b,n,limit):
    a = memoryview(b).cast("I")
    rows = []
    for _ in range(n):
        require(a and a[0]<limit and a[0]<len(a), "Cantor count")
        end = 1+a[0]
        rows.append(a[:end])
        a = a[end:]
    require(not a, "Cantor trailer")
    return rows


def combine(k,b,base=b""):
    parent,lo,hi = PATCH[k]
    days = STATIC[k][1] if k in STATIC else (94 if k.startswith("late") else 100)
    bound = 8000000 if k in STATIC else 16000000
    delta = pages(b,hi-lo+1,bound)
    if parent:
        a = pages(base,days,bound)
        a[lo-1:hi] = delta
    else:
        require(not base and (lo,hi)==(1,days),"Cantor root span")
        a = delta
    require(a[-1][0]==0 and len(a)==days, "Cantor final stamp")
    return b"".join(a)


def supports(data):
    tables = {}
    for k,(parent,_,_) in PATCH.items():
        spec = data[k]["patch"]
        require(spec["file"]=="cases/cantor/"+k+".lx" and "lens" in spec, "Cantor path")
        b = combine(k,raw(spec),tables.get(parent,b""))
        require(sha(b)==data[k]["offer"], "Cantor offer "+k)
        tables[k] = b
    return tables


def source(k):
    if k in STOCK:
        base,n,side = STOCK[k]
        return code.kernel(base,side),base,n
    if k in STATIC:
        law,days,_,change = STATIC[k]
        if law=="contact":
            return code.contact(change),"launchD",days
        return code.cold(law,days+35,change),law,days
    group,_,program,*params = MOTION[k]
    lo,_,end,grid,_ = COHORTS[group]
    if program in ("infant","tail","hot0","hot1","wall"):
        s = code.motion(program)
    elif program=="aisle":
        s = code.aisle()
    else:
        s = code.router(program,*params)
    return s,grid,end-lo


def build(k,tables):
    s,grid,n = source(k)
    files = {"cells":code.board(grid)}
    feed = ""
    if k in STOCK:
        args = ["cells",str(n),"320","0","-","-","-",
                "shadow" if k.endswith("Check") else "riders"]
    else:
        if k in STATIC:
            previous = STATIC[k][2]
            args = ["cells",str(n),"320","0"]
        else:
            group,previous = MOTION[k][:2]
            lo,hi,end,_,feed = COHORTS[group]
            files["due"] = dove.fees()
            args = ["cells","due","feed",str(lo),str(hi),str(end),"0","0","1"]
        for name,owner in (("test",k if k in PATCH else ""),("kept",previous)):
            if owner:
                files[name] = tables[owner]
            args.append(name if owner else "-")
    return s.encode("ascii"),files,args,feed


def feed_info(data):
    early = code.reference("launchD")["outputs"]["riders"]
    return {"left":data["left"]["stream"], "normal":data["normal"]["stream"],
            "short": early["id"]}


def ticket(work,streams):
    s,files,args,feed = work
    ids = {k:sha(v) for k,v in files.items()}
    if feed:
        ids["feed"] = streams[feed]
    return dict(code=sha(s),inputs=ids,args=args)


def measure(b,n):
    p = pages(b,n,16000000)
    return sum(row[0] for row in p)


def records(k,out):
    _,_,n = source(k)
    lines = out.decode("ascii").splitlines()
    require(len(lines)==n+(1 if k in STATIC else 2), "Cantor days "+k)
    z = [tuple(map(int,line.split())) for line in lines[:n]]
    count = 18 if k in MOTION else 23
    require(all(len(row)==count and row[0]==j and min(row[1:])>=0
                for j,row in enumerate(z,1)) and z[0][1]>0 and
            all(u[4]==v[1] for u,v in zip(z,z[1:])), "Cantor continuity "+k)
    return z,lines[n:]

def census(k,data,rows,tail):
    base,n,side = STOCK[k]
    table = data[k]["volume"]
    require(n+1==len(table) and min(table)>=0 and table[n]>0 and
            tail[1]=="riders "+str(sum(table)), "Cantor riders "+k)
    old = dove.certificate("dovetail5")["stock"][base]
    require(table[:old["days"]+1]==old["receipts"] and
            rows[0][1]==(1 if base=="smallD" else 75), "Cantor stock prefix")
    if side=="source":
        require(tail[0]=="excluded "+str(n), "Cantor collection exit")
    else:
        peer = k.removesuffix("Check")
        require(table==data[peer]["volume"] and rows==records(peer,read(peer,data[peer]))[0],
                "Cantor stock order")
        work,*rest = dove.summary(tail[0]).values()
        require(work>0 and not any(rest), "Cantor static alarm")


def audit_static(k,rows,last,counts):
    work,red,taint,claim,exits = dove.summary(last).values()
    require(rows[0][1]==(1 if k=="spare" else 75) and
            work>=sum(rows[-1][15:18])>0 and claim==counts.get(k,0),
            "Cantor cold "+k)
    if k in PATCH:
        require(min(claim,red,taint,exits)>0,"Cantor missing static challenge")
    else:
        require(not(red or taint or claim or exits),"Cantor static exit")
    return work,exits


def audit_motion(k,rows,tail,counts,data):
    group,prior = MOTION[k][:2]
    lo,hi,end,_,owner = COHORTS[group]
    volume = (data["normal"]["volume"][:44] if owner=="short" else data[owner]["volume"])
    selected = sum(volume[lo:hi+1])
    require(len(rows)==end-lo and selected>0 and hi<len(volume) and
            tail[0].startswith("Charges ") and tail[1].startswith("OK "), "Cantor cohort")
    alarms,first,red,taint,old,new = map(int,tail[0].split()[1:])
    inputs,n,a,b,hits,drops = map(int,tail[1].split()[1:])
    require(inputs==sum(volume) and n==a==b==selected and
            all(z[15]==n for z in rows) and hits==rows[-1][16] and drops==0 and
            all(u[16]<=v[16] for u,v in zip(rows,rows[1:])) and hits>0 and
            old==counts.get(prior,0) and new==counts.get(k,0), "Cantor movement "+k)
    if k in PATCH:
        require(min(red,taint,new,alarms)>0 and 1<=first<=end-lo, "Cantor no challenge")
        if k in ("step41","step35","needle"):
            require((alarms,first)=={"step41":(5587,41),"step35":(7427,35),"needle":(12,36)}[k],
                    "Cantor checkpoints")
    else:
        require(first==999 and not (alarms or red or taint or new), "Cantor hot exit")
    return hits,alarms


def inspect(data,tables):
    counts = {k:measure(b,STATIC[k][1] if k in STATIC else (94 if k.startswith("late") else 100))
              for k,b in tables.items()}
    streams = feed_info(data)
    costs = {}
    peak = 0
    for k,row in data.items():
        require(ticket(build(k,tables),streams)==row["job"], "Cantor job "+k)
        rows,tail = records(k,read(k,row))
        peak = max(peak,max(max(z[1:5]) for z in rows))
        if k in STOCK:
            census(k,data,rows,tail)
        elif k in STATIC:
            costs[k] = audit_static(k,rows,tail[0],counts)
        else:
            costs[k] = audit_motion(k,rows,tail,counts,data)
    require(set(costs)==set(STATIC)|set(MOTION) and
            {k for k,(w,n) in costs.items() if n>0}==PATCH.keys(), "Cantor ends")
    require(set(COHORTS)=={"infant","late","early"} and
            {k:v[:3] for k,v in COHORTS.items()}==
            {"early":(19,25,119),"late":(26,45,120),"infant":(15,19,94)},
            "Cantor horizons")
    return sum(v[0] for v in costs.values()), peak, counts


def check(previous=None):
    from . import cantor_word
    if previous is None:
        from .network import networks
        from .store import manifests
        previous = dove.check(networks(),manifests())
    require(previous["minimum"]==319 and previous["legs"]==[[157,162],[153,166],[153,170]]
            and previous["late"][:3]==(4535,101,3514), "Cantor legacy")
    data = index()
    tables = supports(data)
    work,peak,counts = inspect(data,tables)
    tariff = cantor_word.pair(tables)
    return dict(jobs=len(data),offers=len(counts),peak=peak,work=work,
                labels=sum(counts.values()),pin=cantor_word.focus(tables),
                jam=cantor_word.motor(),calendar=cantor_word.late(),
                starts=tariff,amount=cantor_word.socket(tariff))
