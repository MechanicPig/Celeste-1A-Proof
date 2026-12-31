"""Reed: price-bound observation sets, checked from scratch in both directions."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import platform
import subprocess
import tempfile

from . import crest, diadem, lancet, needle, ogee, reed_channel
from .pier import replace
from .store import ROOT, manifests, require, sha

FOLDER = ROOT / "cases" / "reed"
DIGEST = "c781a38e315ee0f9267325f617a44a8743e1aacd2905fd9518d4e70f239cfe88"
END = ogee.END - {"farCheck"}
REUSE = ogee.REUSE - {"ridgeQ"}
SPECIAL = {"a10","a12","n10","n13","n16","c14"}
# Every triple describes the depth of the candidate observation set
# and the partition to use on the FOLLOWING pass, not while testing it.
CHANNELS = {
    "a07": [(64,"room",14)],
    "a10Up": [(64,"room",1)],
    "a12Jump": [(64,"room",1)],
    "a12Up": [(64,"room",1)],
    "a15Jump": [(64,"room",14)],
    "a15Up": [(64,"room",14)],
    "a19Jump": [(64,"room",14)],
    "a19Up": [(64,"room",14)],
    "c01": [(58,"room",12)],
    "c08x9": [(40,"room",1),(64,"room",3)],
    "c11": [(35,"room",1),(64,"room",14),(64,"core",24)],
    "c14": [(34,"room",1),(64,"room",14)],
    "c19": [(62,"room",24)],
    "c22": [(41,"room",1)],
    "n01": [(64,"room",14)],
    "n10": [(64,"room",14),(64,"core",26)],
    "n13": [(64,"room",14),(64,"room",3)],
    "n16": [(64,"room",14),(64,"room",3)],
    "n22": [(64,"room",14)],
    "shadow": [(48,"room",1)],
}


def tariff(x, hot):
    old = ogee.tariff(x,hot)
    return old + int(old==50)


def price(n, arrivals):
    best = n+48
    for t,x,cold,possible in arrivals:
        require(1<=t<=n and min(cold,possible)>=0 and cold+possible>0,"Reed gate")
        if cold:
            best = min(best,t+tariff(x,False))
        if possible:
            best = min(best,t+min(tariff(x,True),tariff(x,False)))
    return best


def finish(k):
    require(k in END,"Reed end group")
    code,data,args = ogee.finish(k)
    require(args == ["49","8","0","0","1"],"Reed predecessor end")
    return code,data,["50",*args[1:]]


def stages(report):
    return tuple(t for t,_ in crest.closure(report,50,8))


def roots():
    sold = ogee.tasks()
    return {k:sold[k] for k in sold if k not in ogee.CONTROL|{"outside"}} | {
        "ridgeQ": ("ridgeQ","regular")}


def label(root,number):
    return root if number==len(CHANNELS.get(root,())) else f"{root}Gate{number}"


def tasks():
    return {label(k,i):(k,i)
            for k in roots() for i in range(len(CHANNELS.get(k,()))+1)}


def appendix(root,number):
    return FOLDER/(label(root,number)+".xz")


def cross(s,key):
    if key=="ridgeEmpty":
        s = replace(s,"for(int q:{U,B,L,T})for(int j=1;j<=10;j++){",
                    "for(int q:{B,L})for(int j=1;j<=10;j++){")
        s = replace(s,"for(int y=125;y<=129;y++)","for(int y=126;y<=129;y++)")
    if key=="ridgeQ":
        s = replace(s,"a.r=30000;a.l=30000;a.u=17400;a.d=0;",
                    "a.r=30000;a.l=30000;a.u=13200;a.d=0;")
    return s


def base(root):
    key,mode = roots()[root]
    k,mask,dates = lancet.tasks()[key]
    if key in SPECIAL:
        mask = "gC115:195"
    code,n,delta = lancet.ramp(k,mask,dates,5)
    s = cross(ogee.family(code.decode("ascii"),mode),k)
    _,data,old = lancet.describe(key)
    require(n==3+int(old[1]),"Reed horizon")
    return k,dates,n,delta,s,data


def prepare(name):
    if name in END:
        return finish(name)
    root,i = tasks()[name]
    steps = CHANNELS.get(root,())
    k,dates,n,delta,s,data = base(root)
    before, after, policy = 0,0,None
    offset = len(data)
    if i:
        before,*policy = steps[i-1]
        data += reed_channel.read(appendix(root,i-1),before)
    if i<len(steps):
        after = steps[i][0]
        data += reed_channel.read(appendix(root,i),after)
    s = reed_channel.screen(s,n,offset,before,after,policy).encode("ascii")
    diadem.budgets(k,dates,s,n,delta)
    return s,data,["g",str(n),"67","0","-","-"]


def inspect(name,report,grid):
    root,i = tasks()[name]
    k,dates,n,*_ = base(root)
    first = ((dates[0] if dates else int(k[1:])) if k in needle.hotN
             else (16 if k=="shadow" else 1))
    if name!=root:
        report = ogee.normalize(report)
    work,peak,count = diadem.columns(report,n,first)
    return n,work,peak,count,list(lancet.arrivals(grid,n,count))


def execute(name,ticket,report,grid):
    require(platform.system()=="Linux" and platform.machine()=="x86_64",
            "Reed requires Linux x86-64")
    code,data,args = prepare(name)
    body = name not in END
    require(diadem.item(code,data,args,report,grid)==ticket, "Reed input "+name)
    print("Start",name,*args,flush=True)
    with tempfile.TemporaryDirectory(prefix="reed-") as temp:
        p = Path(temp).resolve()
        exe = str(p/"check")
        subprocess.run(["g++",*diadem.FLAGS,"-x","c++","-","-o",exe],input=code,
                       cwd=p,timeout=240,check=True)
        if body:
            (p/"g").write_bytes(data)
        cmd = ["prlimit","--as="+("5500000000" if body else "3650000000"),
               "--fsize=20000000","--",exe,*args]
        result = subprocess.run(cmd,cwd=p,input=b"" if body else data,capture_output=True,
                                check=True,timeout=1200)
        path = p/"fin"
        require(path.is_file()==body and report==result.stdout and
                (not body or grid==path.read_bytes()),"Reed output "+name)
    print("Verified",name,sha(report),sha(grid),flush=True)


def read(name,ticket):
    a = (FOLDER/(name+".out")).read_bytes()
    path = FOLDER/(name+".grid")
    b = path.read_bytes() if path.is_file() else b""
    require(path.exists()==bool(b) and diadem.item(*prepare(name),a,b)==ticket,
            "Reed changed evidence "+name)
    return a,b


def index():
    b = (FOLDER/"index.json").read_bytes()
    require(sha(b)==DIGEST,"Reed index")
    data = json.loads(b)
    require(set(data)==set(tasks())|END,"Reed case list")
    return data


def check_keys():
    ogee.check_keys()
    require(END==lancet.NEAR|{"upper"} and
            REUSE=={"purse","shaft1","shaft3","shaft5","shaft6","shaft7","shaft8","shaft9"},
            "Reed reuse")
    require(CHANNELS.keys()<=roots().keys() and
            set(v for v,_ in roots().values())==lancet.tasks().keys()-REUSE-ogee.VERTICAL and
            len(tasks())==len(roots())+sum(map(len,CHANNELS.values())), "Reed scope")
    require(SPECIAL<={key for key,_ in roots().values()},"Reed hash scope")
    for x in range(3892,3909):
        i = x-3800
        for hot in [False,True]:
            price_in_controller = (51 if i>=104 else 49 if i>=98 else
                                   47 if i in (95,96) else 48) if hot else 51
            require(price_in_controller==tariff(x,hot)<=tariff(x,False),
                    "Reed risk test")


def verify_cases(data,prior):
    check_keys()
    require(set(data)==set(tasks())|END,"Reed missing pass")
    end,summary,cost,marks = {},{},{},{}
    sizes = 0
    for name,ticket in data.items():
        t,grid = read(name,ticket)
        if name in END:
            require(not grid, "Reed end log")
            end[name] = stages(t)
            continue
        root,i = tasks()[name]
        n,work,peak,count,records = inspect(name,t,grid)
        summary[name] = work,peak,count
        quote = price(n,records)
        if name!=root:
            # Such a pass is NOT required to close the price target.
            # It has checked every cheap receipt for a dirty ancestor.
            require(quote<n+48, "Reed lost positive "+name)
            marks[name] = quote-n
            sizes += appendix(root,i).stat().st_size
            continue
        require(quote==n+48, "Reed underpriced terminal "+name)
        key = lancet.tasks()[roots()[root][0]][0]
        require(cost.setdefault(key,quote)==quote, "Reed mismatched groups")
    require(set(marks)==tasks().keys()-roots().keys() and end.keys()==END,
            "Reed checking passes")
    require(REUSE.isdisjoint(cost) and REUSE<=prior.keys(),"Reed repeated entry")
    cost.update((k,prior[k]) for k in REUSE)
    require(cost.keys()==needle.labels.keys()-ogee.VERTICAL, "Reed missing entry")
    return summary,end,cost,marks,sizes


def check(prefix=None,previous=None):
    from . import reed_clock as clock
    if prefix is None:
        from . import network, return12
        prefix = return12.check(network.networks(),manifests())
    if previous is None:
        previous = ogee.check(prefix)
    prior = ogee.verify_cases(ogee.index())[0]
    summary,end,cost,marks,sizes = verify_cases(index(),prior)
    visits,peaks,receipts = zip(*summary.values(),strict=True)
    return dict(tables=len(summary),passes=len(marks),size=sizes,work=sum(visits),
                peak=max(peaks),arrivals=sum(receipts),stages=end,
                prices=clock.components(cost,prior)[-1],returning=clock.motor(),
                tunnel=clock.lintel(),first=clock.high(),strip=clock.slab(),
                amount=clock.aggregate(prefix,previous,cost,prior))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run",action="store_true",help="Compile and compare both outputs")
    p.add_argument("--export",type=Path,help="Write complete inputs to a fresh folder")
    p.add_argument("keys",nargs="*")
    a = p.parse_args()
    data = index()
    todo = a.keys or list(data)
    require(not a.keys or a.run or a.export, "Reed: use --run or --export")
    require(set(todo)<=data.keys() and len(todo)==len(set(todo)), "Reed label")
    print("Reed:",check(),flush=True)
    if a.export:
        a.export.mkdir()
    for name in todo:
        if a.export:
            code,b,args = prepare(name)
            (a.export/(name+".cc")).write_bytes(code)
            (a.export/(name+(".in" if name in END else ".grid"))).write_bytes(b)
            (a.export/(name+".args")).write_text(" ".join(args)+"\n",encoding="ascii")
        if a.run:
            execute(name,data[name],*read(name,data[name]))


if __name__=="__main__":
    main()
