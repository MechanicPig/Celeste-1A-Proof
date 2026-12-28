"""Dated interface records for the original R9 low shaft and R9b consumers."""
from collections import Counter
import struct

from .store import raw, require, sha
from .layers import parse, COLUMNS

WIDTH=60
# Calendar leading offset. Empty inputs before the first birth still count.
OFFSETS={"claim23":68, "claim28":68, "take35":68, "take40":68,
         "pc25arcb":70, "pc25xb":70, "pc31ab":69, "pc31qb":69}


def dates(name, data, n):
    require(len(data)%WIDTH==0, "transcript size")
    count=Counter()
    for t, in struct.iter_unpack("<i56x",data):
        d=t-OFFSETS[name]
        require(1<=d<=n,"unscheduled arrival")
        count[d]+=1
    return count


def arm(spec, word):
    q,n,id0 = word
    require(spec["row"]==WIDTH and spec["size"]==WIDTH*n and spec["id"]==id0,
            "delivery header "+q)
    b=raw(spec)
    require(all(b[i-WIDTH:i]<=b[i:i+WIDTH] for i in range(WIDTH,len(b),WIDTH)),
            "noncanonical wire "+q)
    return b


def links(k,name,j,entry,packages):
    if k=="balcony9":
        x=entry["wire"]
        sent,got=(x,None) if x and x[0]==name else (None,x)
    else:
        sent,got=entry["wire"],entry["ancestor"]
    require(bool(sent)==bool(j["outputs"]) and bool(got)==("g.arm" in j["inputs"]) and
            bool(got)==("supplier" in j),"missing delivery "+name)
    if sent:
        out,=j["outputs"].values()
        require(sent[0]==name,"unknown seller")
        arm(out,sent)
    if got:
        g,q=j["supplier"]
        other=packages[g]["tasks"][q]
        out,=other["outputs"].values()
        require(got[0]==q and out==j["inputs"]["g.arm"],"missing seller "+name)
        arm(out,got)


def supplied(name,j,stream):
    """Recognize the seed and Post records, not just the last Cleared line."""
    lines=stream.splitlines(keepends=True)
    ledger=[]
    seeds=[]
    posts=[]
    for v in lines:
        if v.startswith(b"Seeds "):
            seeds.append(list(map(int,v.split()[1:])))
        elif v.startswith(b"Post "):
            parts=list(map(int,v.split()[1:]))
            require(len(parts)==17 and len(ledger)>0 and parts[0]==j["days"]-len(ledger)
                    and 0<=parts[1]<6 and parts[2]>0,"invalid Post")
            key=(len(ledger),parts[1])
            require(not posts or key>posts[-1],"reordered Post")
            posts.append(key)
        else:
            ledger.append(v)
    expected={"g1":6,"g2":4,"g5":2,"g6":4,"g7":6,"uproof":2,
              "claim23":10,"claim28":9,"pc25arcb":12,"take35":4,"pc31ab":15}
    require(len(posts)==expected.get(name,0), "post count "+name)
    require(len(seeds)==int("g.arm" in j["inputs"]), "delivery multiplicity")
    arrivals=None
    if name in OFFSETS:
        arrivals=dates(name,raw(j["inputs"]["g.arm"]),j["days"])
        require(seeds==[[sum(arrivals.values())]],"wire day count")
    rows,t=parse(b"".join(ledger),j["days"],deliveries=arrivals)
    if seeds and arrivals is None:
        require(len(seeds[0])==2 and seeds[0][1]==rows[0][1], "inlet size")
    return rows,t


def seller(name,j,e):
    stream=raw(j["ledger"])
    blocks=stream.split(b"Seeds ")
    require(blocks.pop(0)==b"" and j["launches"]==e["stages"],"sale index")
    require(j["kernel"]["id"]==e["code"] and j["inputs"]["g"]["id"]==e["world"]
            and j["inputs"]["keep"]["id"]==e["priorMask"] and
            j["requires"]==[e["prior"]] and e["q"]==name and e["n"]==j["days"],
            "sale sources")
    require(j["args"]==["g",str(e["n"]),str(e["m"]),"0","-","keep",
                       "1",str(e["n"]),"a","b"],"sale calendar")
    rows=[]
    total=0
    for desc,block in zip(j["launches"],blocks,strict=True):
        seed,content=block.split(b"\n",1)
        count,made=map(int,seed.split())
        require(desc["lo"]==len(rows)+1 and sha(b"Seeds "+block)==desc["report"],"sale log")
        z,t=parse(content,desc["hi"]-len(rows),first=len(rows)+1)
        require((not rows and count>0 and made==z[0][1]) or
                (rows and made==count==0 and rows[-1][4]==z[0][1]),"seller continuity")
        require((z[0][1],z[-1][4],max(max(v[1:5]) for v in z))==
                (desc["first"],desc["last"],desc["peak"]), "sale count")
        require(t["Cleared"]==desc["hits"] and all(t[v]==0 for v in COLUMNS[1:]),
                "seller alarm")
        total+=t["Cleared"]
        rows.extend(z)
    require(len(rows)==e["n"] and total==e["summary"]["Cleared"] and
            max(max(v[1:5]) for v in rows)==e["peak"],"seller ledger")
    return total

MOTOR={"H0":("XA",51,56),"H1":("XA",57,62),"H2":("XA",63,109),"HB":("XB",53,83),
       "cam":("ordered",58,67),"port":("ordered",58,67),"rare":("ordered",58,60),
       "last":("ordered",61,67),"early":("ordered",53,57),
       "late":("XA",68,109),"again":("XB",53,83)}


def pressure(name,job,info,packages):
    """Check the whole pressure multiset, not just the number of passengers."""
    grid=job["inputs"]["g"]
    lines=raw(job["ledger"]).splitlines()
    starter=name in {"XA","XB","ordered"}
    require(starter==("g.arm" in job["outputs"]) and
            (name in MOTOR)==("g.arm" in job["inputs"]),"motor wire "+name)
    ref=info.get("extra") or {}
    if starter:
        output=job["outputs"]["g.arm"]
        size,id0,_=ref["wire"] if name=="ordered" else info["using"][name]
        require(size%60==0,"wire width")
        delivered=arm(output,(name,size//60,id0))
        days=Counter(t for (t,) in struct.iter_unpack("<i56x",delivered))
        rows,_=parse(raw(job["ledger"]),job["days"],sensors=days)
        require(sum(days.values())==sum(d[18] for d in rows) and
                all(d[18]==days[d[0]] for d in rows), "sensor dates")
        if name=="ordered":
            require(sorted([t,m] for t,m in days.items())==ref["schedule"],"ordered schedule")
    elif name in MOTOR:
        q,lo,hi=MOTOR[name]
        group="harp11" if q!="ordered" else "vernier11"
        seller=packages[group]["tasks"][q]
        require(job["supplier"]==[group,q] and seller["outputs"]["g.arm"]==job["inputs"]["g.arm"]
                and grid==seller["inputs"]["g"],"unverified producer")
        size,id0,_=ref["bill"] if ref else info["using"][q]
        require(size%60==0,"motor size")
        w=arm(job["inputs"]["g.arm"],(q,size//60,id0))
        sold=sum(lo<=t<=hi for (t,) in struct.iter_unpack("<i56x",w))
        require(sold==int(lines[0].split()[1])>0,"arrival gap")
        if ref:
            require(ref["owner"]==q and ref["window"]==[lo,hi] and ref["seeds"]==sold,
                    "incorrect sensor time")


def pressure_days(job):
    w=raw(job["outputs"]["g.arm"])
    return Counter(t for (t,) in struct.iter_unpack("<i56x",w))


def early_motor(name,job,data):
    """Translate Harp's earlier name and frame ledger to the scalar schema."""
    masks={}
    for q,(size,digest,archive) in data["using"].items():
        if q in ("XA","XB"):
            continue
        require(size%4==0,"motor mask size")
        masks[q]=[archive,digest,size//4-data["n"]]
    old,=list(set(masks)-{name}) or [None]
    stream=raw(job["ledger"])
    lines=[list(map(int,x.split())) for x in stream.splitlines() if x[:1].isdigit()]
    require(data["first"]==[next((z[0] for z in lines if z[5+i]),0) for i in range(10)],
            "Harp day column")
    return dict(q=data["stage"],n=data["n"],m=data["mode"],prior=old,
                world=job["inputs"]["g"]["id"],code=data["source"],masks=masks,
                summary=data["audit"],peak=data["peak"],report=data["output"])
