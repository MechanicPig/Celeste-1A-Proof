"""10a through the two gates, one clock, no mid-room restart."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from .store import ROOT, raw, require, sha, manifests
from . import plumb as p
from . import weir, drift
from ..prices import suffix

FOLDER = ROOT/"cases"/"span"
INDEX = "470bd5cbf9343060af7c62829a3fb00d68b4a3b142b2ed1736ba8c4e97ca993e"
ROWS = [
    ("mistb",178,46,"pair"),
    ("velvetb",178,46,"pair"),
    ("ribb",178,46,"pair"),
    ("weaveb",178,49,"pair"),
    ("silverb",178,49,"pair"),
    ("alpineb",178,49,"pair"),
    ("rimeb",178,49,"pair"),
    ("irisbb",178,49,"pair"),
    ("dew",170,49,"closed"),
]


def index():
    data = (FOLDER/"index.json").read_bytes()
    require(sha(data)==INDEX,"Span index")
    return json.loads(data)


def inspect(j,rows,ref,root):
    """Only a cleared leaf or an independently audited proposal may be spent."""
    require(rows and rows==[tuple(z) for z in ref["plan"]],"Span order")
    require(len({v[0] for v in rows})==len(rows) and
            all(169<=n<=178 and h in (46,49) for _,n,h,_ in rows),"Span dates")
    stats = p.inspect_group(j,"direct",rows,ref["proof"],root)
    peaks,opened,term = [],[],[]
    for name,n,h,role in rows:
        key = "check" if role=="pair" else "close"
        data = (root/f"direct-{name}-{key}.out").read_bytes()
        days,_,alarm,_ = p.measure(data,key,n,68)
        require(all(a[4]==b[1] for a,b in zip(days,days[1:])),"Span link")
        peaks.append(max(max(d[1:5]) for d in days))
        term.append(alarm)
        if key=="check":
            opened.append(ref["proof"][name]["first"])
    require(len(opened)==len(rows)-1 and not term[-1],"Span closure")
    require(rows[-2:]==[("irisbb",178,49,"pair"),("dew",170,49,"closed")],"Span seam")
    side = drift.check(j,ref)
    return dict(stats,peaks=peaks,first=opened,alarms=term,automatic=rows[-1][1]+1,
                coast=side,body=rows[-1][1]+2)


def plate(plumb, body):
    require(plumb["rise"]==49 and plumb["reset"]==219 and
            plumb["arms"]==[258,219,250],"Span prerequisites")
    require(170<=body<=179,"Span direct body")
    return [body+40,plumb["reset"],*plumb["arms"]]


def tail(amount):
    # Only the east-first prefix WITHOUT a visit to Z spends the new price.
    return [suffix(a,b,ordinary=308+47) for a,b in ((209+amount,601),(474,527))]


def check(prior=None):
    if prior is None:
        prior = p.check()
    j = manifests()["archway10"]["tasks"]
    stats = inspect(j,ROWS,index(),FOLDER)
    offers = plate(prior,stats["body"])
    return dict(stats,prices=offers,amount=min(offers),tails=tail(min(offers)))


def bill(parent=None, amount=None):
    ledger = weir.bill() if parent is None else parent
    if amount is None:
        amount = check()["amount"]
    require(ledger["upper"]==2887 and ledger["ordinary"]==308 and
            ledger["first9"] in (1730,1731) and
            [ledger[k]-ledger["first9"] for k in ("lower","west")]==list(map(min,tail(210))),
            "Span previous ledger")
    require(amount==min(ROWS[-1][1]+2+40,219),"Span settlement")
    east,west = map(min,tail(amount))
    n = ledger["first9"]+east
    w = ledger["first9"]+west
    return dict(ledger, gate10=amount, lower=n, west=w, ms=17*n, westMs=17*w,
                gap=ledger["upper"]-n)


def steps(rows):
    return [(i,leg) for i,(*_,kind) in enumerate(rows)
            for leg in (("offer","check") if kind=="pair" else ("close",))]


def material(dest, file, digest):
    # Check the exact bytes the run will consume, not just the cache name.
    with file.open("rb") as src, dest.open("xb") as out:
        shutil.copyfileobj(src,out)
    require(p.digest(dest)==digest,"Span cached page")


def keep(src,file,digest):
    require(p.digest(src)==digest,"Span regenerated page")
    if file.exists():
        require(p.digest(file)==digest,"Span stale page")
    else:
        material(file,src,digest)


def ticket(cache,meta):
    return cache/("span-"+meta["mask"]+".bid")


def run_one(j,rows,ref,root,cache,i,leg,control=False):
    row = rows[i]
    name,n,_,_ = row
    meta = ref["proof"][name]
    src = p.build(j,"direct",row)[leg]
    want = (root/f"direct-{name}-{leg}.out").read_bytes()
    require(meta[leg]==[sha(src),sha(want)],"Span identity")
    print("Run",name,leg,n,flush=True)
    with tempfile.TemporaryDirectory() as d:
        w = Path(d)
        (w/"g").write_bytes(raw(j["low"]["inputs"]["g"]))
        if i:
            old = ref["proof"][rows[i-1][0]]
            material(w/"prev",ticket(cache,old),old["mask"])
        if leg=="check":
            material(w/"bid",ticket(cache,meta),meta["mask"])
        app = p.engine(src,w)
        out = p.process(app,w,p.cmd(n,leg,i>0),limit=5400)
        require(out==want,"Span output "+name+" "+leg)
        if leg=="offer":
            if name=="irisbb":
                require(drift.project((w/"bid").read_bytes())==drift.window(),"Span corridor")
            keep(w/"bid",ticket(cache,meta),meta["mask"])
        print("Verified",name,leg,sha(out),flush=True)
        if control and (name,leg)==("rimeb","check"):
            pressure(w,app,want)


def raise_one(file):
    """Delay one west-side Climb price; do not change a coordinate or file length."""
    with file.open("r+b") as f:
        for _ in range(139):
            n = int.from_bytes(f.read(4),"little")
            f.seek(4*n,1)
        require(int.from_bytes(f.read(4),"little")==3236,"Span pressure page")
        start = f.tell()
        v = f.read(4*3236)
        words = [x[0] for x in struct.iter_unpack("<I",v)]
        stamp = 68+104*512+(1<<17)
        i = words.index(stamp+(171<<24))
        require(sum(x>>24==171 for x in words)==21,"Span earliest cohort")
        f.seek(start+4*i+3)
        f.write(bytes([172]))


def pressure(w,app,want):
    require(len(want.splitlines())==179,"Span control horizon")
    raise_one(w/"bid")
    require(p.digest(w/"bid")==
            "c18288934ac03c46ccdbf4136d385f0ec8bd166ca94e9cf31f52fbba5404ec9e",
            "Span changed control")
    x = subprocess.run(["prlimit","--as=14800000000","--",str(app),*p.cmd(178,"check",True)],
                       cwd=w,capture_output=True,timeout=5400,
                       env={**os.environ,"MALLOC_ARENA_MAX":"6"})
    require(x.returncode==5 and x.stderr==b"failed clearance 171 172 6\n" and
            x.stdout==b"".join(want.splitlines(keepends=True)[:170]),
            "Span missed single overbid")
    print("Control:",x.stderr.decode("ascii").strip(),flush=True)


def choose(rows,items):
    keys = {rows[i][0]+":"+key:(i,key) for i,key in steps(rows)}
    require(len(items)==len(set(items)) and all(a in keys for a in items),"Span selection")
    return [keys[a] for a in items] if items else list(keys.values())


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--run",action="store_true",help="compile and recompute")
    cli.add_argument("--control",action="store_true",help="also raise a single price on rimeb")
    cli.add_argument("--cache",type=Path,help="persistent directory for generated bids")
    cli.add_argument("stages",nargs="*",help="name:offer, name:check, final:close; default all")
    flags = cli.parse_args()
    require((not flags.stages or flags.cache) and
            (flags.run or not flags.cache),"run subsets using --run --cache PATH")
    todo = choose(ROWS,flags.stages)
    require(not flags.control or
            (flags.run and any(ROWS[i][0]=="rimeb" and leg=="check" for i,leg in todo)),
            "control requires rimeb:check")
    print("Span:",check(),flush=True)
    if flags.run:
        j = manifests()["archway10"]["tasks"]
        with tempfile.TemporaryDirectory() as d:
            cache = flags.cache or Path(d)
            cache.mkdir(exist_ok=True,parents=True)
            for i,leg in todo:
                run_one(j,ROWS,index(),FOLDER,cache,i,leg,flags.control)


if __name__=="__main__":
    main()
