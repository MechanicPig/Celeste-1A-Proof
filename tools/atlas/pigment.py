"""Recover first dates and full closure accounting for Prism, Helix and Shatter.

Both traversals start from the entire advertised inlet. Page i carries the
projected states AFTER i+1 paid updates; page d-1 is empty. A shorter
consumer gets a real prefix terminated by a new empty page, not a different
run whose coordinates merely happen to agree.
"""
import json
from .store import require, raw, sha
from .network import records


def vector(x):
    return sha(json.dumps(x,separators=(",",":")).encode("ascii"))


def accounts(job,days,initial):
    f,a=records(job,"source")
    g,b=records(job,"audit")
    require(len(a)==len(b)==days and len(g)==days+1,"length")
    core=[r[:5] for r in a]
    require(core==[r[:5] for r in b] and
            [r[0] for r in core]==list(range(1,days+1)) and
            [r[1] for r in core]==[initial]+[r[4] for r in core[:-1]],"chain")
    require(all(len(x)==20 and len(y)==9 and min(x[1:5])>=0 and min(y[1:])>=0
                for x,y in zip(a,b)),"columns")
    label=[list(map(int,s.split()[1:])) for s in f if s.startswith("V ")][::-1]
    goals=[int(s.split()[1]) for s in f if s.startswith("Goal ")]
    require(len(label)==days and len(f)==2*days+len(goals)+1 and
            all(len(v)==6 and v[0]==i and v[1]==row[1] and v[2]==row[5] and
                all(0<=x<=y for x,y in zip(v[3:],row[1:4]))
                for i,(v,row) in enumerate(zip(label,b))),"label calendar")
    require(f[-1].startswith("root ") and g[-1].startswith("checked "),"missing audit")
    live,total=map(int,f[-1].split()[1:])
    read=list(map(int,g[-1].split()[1:]))
    require(read==[live,total,*b[-1][6:]] and 0<=live<=total==initial and
            bool(goals)==bool(live)==bool(b[0][5]) and b[0][5]<=live,"root accounting")
    days_seen=[row[0]for row in b if row[8]]
    require(min(goals,default=0)==min(days_seen,default=0),"first release")
    counts=[row[5] for row in b]
    require(all(0<=row[5]<=row[1] for row in b),"open boxes")
    data=dict(first=min(goals,default=0),roots=[live,total,counts[0]],slots=sum(counts[1:]),
              peak=max(v[1] for v in b),count=[sum(v[i] for v in b) for i in (1,2,3)],
              fields=vector(counts),sizes=vector(core))
    dye=job["outputs"]["dye"]
    require(dye["size"]==sum(4+(n+7)//8 for r in core for n in r[1:4]),"flag size")
    for name,ref in job["outputs"].items():
        if name=="dye":
            continue
        depth=ref.get("prefix",days)
        require(ref.get("both") and 1<=depth<=days and
                ref["size"]==4*(depth+sum(counts[1:depth])),"projection size")
    return data,read[2:]


EARLY={"escapement5":("closure",[75,1,75,75,75,75])}
SETS={"skylift4":("closure",[1]),
      "prism2":("stages",[1]+[99]*5),
      "helix3":("admission",[1]+[75]*4+[50]*2),
      "shatter3b":("closure",[1]+[75]*5)}


def history(jobs,label,document):
    section,starts={**SETS,**EARLY}[label]
    d=document[section]
    keys=["renew"] if label=="skylift4" else list(d["data"])
    require(keys==list(jobs) and len(jobs)==len(starts),"root set")
    costs=[0]*3
    dates=[]
    cells=None
    for (key,job),roots in zip(jobs.items(),starts):
        z=d["data"][key]
        a=z["entry"]
        review=z["checked"]
        scenario,days,mode=a["scenario"]
        grid=job["inputs"]["cells"]
        if cells is None or key=="winter94":
            cells=grid["id"]
        require(grid["id"]==cells and raw(grid),"cell cover")
        guide=job["parents"].get("guide")
        require(a["incoming"]==(guide["id"] if guide else None),"changed guide")
        parent="guide" if guide else "-"
        for side,definition,body in (("source",a["production"],a["producer"]),
                                      ("audit",a["review"],review["hash"])):
            operator=job["programs"][side]
            args=["cells",str(days),str(mode)]+(["0"] if side=="source" else [])
            args+=["bank",parent,"dye"]
            require(operator["args"]==args and operator["kernel"]["id"]==definition and
                    operator["ledger"]["id"]==body,"clock/law")
        out=job["outputs"]
        require(out["dye"]["id"]==a["plain"] and
                out["bank"]["id"]==a["projection"]==d["pins"][key+".bin"],"emissions")
        info,amount=accounts(job,days,roots)
        require(info==a["data"] and amount==review["checks"],"different audit")
        costs=[x+y for x,y in zip(costs,amount,strict=True)]
        dates.append((info["first"],info["slots"],days))
    require([p for p,_,_ in dates]==d["first"][:len(jobs)] and
            [q for _,q,_ in dates]==d["survivors"][:len(jobs)] and
            (label=="skylift4" or costs==d["checks"]),"incomplete invoice")
    return [day or limit+1 for day,_,limit in dates],costs[0]
