"""Outer bounds at the two 6b stairs. No 6a Foundry transition is used.

The files called city.arm under inputs are *challenges*, not states taken
from the game. At each date the scalar program proves inclusion of every
contributing box into a packet, checking modes, ages and interval endpoints.
Only then can that exact byte stream stand as premises for a later job.
"""
from struct import Struct
from .chain import certificate
from .store import require as need, sha

DATE=Struct("<i")
WARM=("arcD6","arcY8","arcM","arcD7","arcY9","arcF10","arcF11")
DUE={"lowA":("arcCA",),"lowB":("arcCB",),"highA":("blue","arcVA"),
     "highB":WARM,"westC":("arcCA","arcCB"),"westA":("arcVA","arcA78"),"westB":WARM}
QUOTES={"lowA":219,"lowB":220,"highA":223,"highB":223,
        "westC":191,"westA":197,"westB":197}


def dates(data):
    need(data and len(data)%64==0,"partial packet")
    first=last=DATE.unpack_from(data)[0]
    for i in range(0,len(data),64):
        d=DATE.unpack_from(data,i)[0]
        need(last<=d,"reversed release dates")
        last=d
    return first,last


def take(data,due):
    first,last=dates(data)
    cut=next((i for i in range(0,len(data),64) if DATE.unpack_from(data,i)[0]>due),
             len(data))
    return first,last,data[:cut]


def tariff(tag):
    return tag.rstrip("01234")


def deliver(work,tag):
    group=tariff(tag)
    spec=certificate("foundry6")["static"][tag]["extra"]
    if group=="highA":
        a,b=[(work/name).read_bytes() for name in DUE[group]]
        need(sha(a)==spec["early"] and sha(b)==spec["western"][2] and
             dates(a)==(170,195) and dates(b)==(171,195),"A groups")
        bundle=a+b
        need(sha(bundle)==spec["archive"],"A transfer")
    else:
        arms=[]
        for key,a,b,n,digest,_ in spec["rows"]:
            data=(work/key).read_bytes()
            i,j,crop=take(data,spec["through"])
            need(sha(data)==digest and (i,j,len(crop))==(a,b,n*64),"ladder origin")
            arms.append(crop)
        bundle=b"".join(arms)
        need(sha(bundle)==spec["tape"] and len(bundle)==64*spec["gross"],
             "lower delivery")
    with (work/"city.arm").open("xb") as f:
        f.write(bundle)

def rule(tag,jobs,cost,first,through):
    import re
    from .store import raw
    p=jobs[tag]
    group=tariff(tag)
    need(tuple(p["parents"])==DUE[group] and "city.arm" not in p["inputs"],
         "incomplete seller set")
    for parent,recipe in p["parents"].items():
        need(recipe==jobs[parent]["outputs"]["city.arm"],"different dispatch")
    source=raw(p["programs"]["source"]["kernel"])
    stamps=re.findall(rb"req\(w\.t>=(\d+)&&w\.t<=(\d+),",source)
    need(stamps==[(str(first).encode(),str(through).encode())],"unread day")
    # For west, f > cut-9 pays by itself using w>=8. Upstairs, all
    # omitted deliveries are after day 189 so at least 29 remain.
    if group.startswith("west"):
        need(through==cost-9,"west tail")
    else:
        need(through>=189 and through+1+29>=cost,"late C coverage")


def roots(ns):
    from .north6 import paired, scalar
    z=certificate("chicane6c")["layers"]["rows"]["top"]
    panel=ns["chicane6c"]["jobs"]["top"]
    info=paired(panel,z,49*5*150)
    world=certificate("chicane6c")["walls"]["tags"]
    need(info[:4]==("cove6",20,1,0) and z["checked"]["checks"][2]==0 and
         panel["inputs"]["cells"]["id"]==world[1],"last C")
    total=info[-1]
    s=certificate("quarry6")["ledger"]["tests"]
    jobs=ns["foundry6"]["jobs"]
    for i,term in enumerate(("cap0","cap1")):
        q=s[term]
        need(q["world"]==world[1] and q["n"]==30-2*i and q["m"]==67 and
             q["prior"]==("cap0" if i else None),"C horizon")
        total+=scalar(jobs[term],q,27930)[0]
    need(jobs["cap0"]["inputs"]["test"]==jobs["cap1"]["inputs"]["keep"] and
         s["cap0"]["summary"]["terminal"]==10156 and s["cap1"]["summary"]["terminal"]==0,
         "dropped cold candidate")
    return total,[info[1]+1,s["cap1"]["n"]+1]


def sources(jobs):
    from .store import raw
    from .north6 import scalar
    src=certificate("vault6")
    early=src["ledger"]["items"]
    world=certificate("chicane6c")["walls"]["tags"][0]
    headers={n:(T,horizon,last) for n,_,T,horizon,_,_,_,last in src["feeds"]["start"]}
    headers["blue"]=(150,45,150)
    wanted={k for v in DUE.values() for k in v}
    need(set(headers)==wanted and len(wanted)==12,"uncovered carrier")
    total=issued=receipts=0
    for key,(T,horizon,last) in headers.items():
        p=jobs[key]
        if key=="blue":
            record=certificate("quarry6")["ledger"]["tests"][key]
            z=record["extra"]
            n,fp,probes=z["count"],z["bytes"],z["paid"]
            need(z["cap"]==525 and z["fromDate"]==170 and z["through"]==195,"525 arm")
            count=6750
        else:
            record=early[key]
            z=record["extra"]
            n,_,fp=z["stock"]
            probes=z["issues"]
            count=record["roots"]
            need(n==z["N"] and z["T"]==T and z["limit"]==22+T+horizon,"wrong shelf")
        need((record["m"],record["n"],record["world"])==(67,horizon,world) and
             p["inputs"]["city.arm"]["size"]==n*64 and not p["parents"] and
             p["outputs"]["city.arm"]=={"id":fp,"key":key,"size":n*64} and
             p["inputs"]["city.arm"]["id"]==fp,"different claims")
        price,info=scalar(p,record,count,True)
        body=raw(p["programs"]["source"]["kernel"])
        need(info==[probes,n] and probes>=n>0 and
             f"p.t==day+{T}&&".encode() in body and
             f"int rel=w.t-{T};".encode() in body and
             b"req(it!=claims.end()" in body and
             b"req(sA[k]<=sB[k]" in body and b"req(uA[k]<=uB[k]" in body,
             "unchecked packet")
        total+=price
        issued+=probes
        receipts+=n
    return headers,total,issued,receipts


def invoices(jobs,headers):
    from .north6 import scalar
    all_checks=0
    c=certificate("foundry6")["static"]
    expected=set(headers)|{"cap0","cap1"}
    bridges={}
    for name,payment in QUOTES.items():
        depth={"lowA":5,"highB":4}.get(name,1)
        prior=None
        for i in range(depth):
            tag=name+str(i) if depth>1 else name
            expected.add(tag)
            claim=c[tag]
            p=jobs[tag]
            need(claim["world"]==certificate("chicane6c")["walls"]["tags"][1]
                 and claim["prior"]==prior and claim["m"]==67 and
                 (i+1==depth)==(claim["summary"]["terminal"]==0),"unfinished upper leg")
            if prior:
                need(p["inputs"]["keep"]==jobs[prior]["inputs"]["test"] and
                     p["parents"]==jobs[prior]["parents"] and
                     c[prior]["n"]>=claim["n"],"unmatched layer")
            if name=="highA":
                start,limit=170,195
            else:
                extra=claim["extra"]
                start,limit=extra["first"],extra["through"]
                rows=extra["rows"]
                need(tuple(a[0] for a in rows)==DUE[name] and
                     sum(a[3] for a in rows)==extra["gross"] and min(a[1] for a in rows)==start,
                     "joining separate gates")
                for label,a,b,count,fp,t in rows:
                    d,n,hot=headers[label]
                    need(d<a<=limit<=b==d+n and 0<count and hot==t and
                         p["parents"][label]["id"]==fp,"expired transfer")
            cost=start+claim["n"]+1
            rule(tag,jobs,cost,start,limit)
            all_checks+=scalar(p,claim,1)[0]
            prior=tag
        need(cost==payment,"altered invoice")
        bridges[name]=cost
    need(set(jobs)==expected,"extra or missing warm entry")
    return all_checks,bridges


def check(ns):
    closed,cost=roots(ns)
    jobs=ns["foundry6"]["jobs"]
    headers,prefix,gross,net=sources(jobs)
    suffix,price=invoices(jobs,headers)
    a,b,r=price["lowA"],price["lowB"],min(price["highA"],price["highB"])
    w,z=price["westC"],min(price["westA"],price["westB"])
    # Recompute all four old short return cases, then compare the old
    # and revised obligations on the *same* time axis.
    early=[a-135,b-119,r-147+8,r-150+8]
    side=[w-135,w-119,z-150,z-147]
    late=[early[0]+8,early[1],early[2]+11,early[3]+11]
    strake=certificate("strake6a")["returns"]
    watershed=certificate("watershed6")
    need(early==strake["low"][:4] and side==strake["west"][:4] and
         min(early)>=80 and min(side)>=40 and late==watershed["returns"]["low"] and
         min(late)>=92 and r+200-147==watershed["costs"]["cases"][-1] and
         z+28>=304-80 and cost==[21,29],"recalled rates")
    return dict(terminal=cost,raw=gross,paid=net,checks=closed+prefix+suffix,
                turns=[a,b,r,w,z])
