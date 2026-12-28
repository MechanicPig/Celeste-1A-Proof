"""Trace every numerical premise used in the 9 / 9b joint deadline.

'Cleared' excludes only the alarms specified by that controller. The
physical meanings and domain restrictions of the alarms remain lemmas.
"""
from collections import Counter
import json
from pathlib import Path
import struct

from .store import raw, require, location
from .chain import certificate
from .apex import barriers

PACKET=struct.Struct("<iQ16h16B")


def days(job):
    return [list(map(int,t.split())) for t in raw(job["ledger"]).splitlines()
            if t[:1].isdigit()]


def basin(bal):
    """Static horizon, then cover *every* possible first integer motor phase."""
    cfg=certificate("balcony9")["obligations"]
    limit={}
    arrivals=[]
    for key,stop,first,points in [
        ("coldI",68,22,[22,25,28,31,35,40,47,57]),
        ("coldR",50,17,[17,25,34])]:
        root=bal[key]
        feed=raw(root["outputs"]["g.arm"])
        counts=Counter()
        for d,w,*a in PACKET.iter_unpack(feed):
            x=w&511
            y=(w>>9)&255
            phase=(w>>17)&15
            require((x in (84,116) and 72<y<=122 and
                    (phase==1 or (phase==0 and a[28]>=128))) or
                    (84<x<116 and y==72), "unfunded motor")
            counts[d]+=1
        rows=days(root)
        seen=min(r[0] for r in rows if r[5])
        require(seen==min(counts)==first and max(counts)==root["days"]>=stop-10,
                "omitted sensor range")
        initial=key=="coldI"
        fence="frame68" if initial else "reset50"
        require(bal[fence]["days"]==stop and bal[fence]["role"]=="closed",
                "static aperture")
        windows=[]
        if initial:
            arrivals.append(min(r[0] for r in rows if r[9]))
        for lo,b in zip(points,points[1:]+[stop-9],strict=True):
            parent=("z" if initial else "r")+str(lo)
            last=("j"+str(lo)) if initial and lo<=31 else parent
            job=bal[parent]
            require(lo<b and sum(counts[t] for t in range(lo,b))>0 and
                    job["supplier"]==["balcony9",key] and job["days"]==stop-lo and
                    bal[last]["days"]==stop-lo and bal[last]["role"]=="closed",
                    "unclosed schedule")
            time=lo+min(r[0] for r in days(job) if r[9]) if initial else 0
            if initial:
                arrivals.append(time)
            windows.append([lo,b-1,stop-lo,time])
        require(cfg["arms"][key]==dict(cases=windows,first=seen,last=max(counts),
                                         observations=sum(counts.values())),"phase list")
        limit[key]=stop+1
    # After a 24-tick discounted reset, even 18 free five-pixel moves starting
    # at 1930 get only 2020. Use the tighter continuous 4.001 bound before
    # reaching 2014: after 19 updates it is still below 2014.
    require(1930000+19*4001<2014000,"relocated low step")
    k=min([24+20,*arrivals])
    require(k==cfg["firstGate"]==43,"upper shaft cut")
    return min(limit["coldI"],24+limit["coldR"]),k


def boundary(packages):
    bal=packages["balcony9"]["tasks"]
    hab=packages["harbor9"]["tasks"]
    first,k=basin(bal)
    cut=days(bal["sale"])
    fresh=min(r[0] for r in cut if r[5])
    require(first==69 and fresh==12 and len(cut)==33 and cut[0][1]==9375,"shaft exits")
    offers=list(PACKET.iter_unpack(raw(bal["sale"]["outputs"]["g.arm"])))
    require(len(offers)==len({z[1] for z in offers})==21802, "sale roots")
    tally=Counter()
    for t,w,*z in offers:
        phase=(w>>17)&15
        require(fresh<=t<=28 and 36<=w&511<=60 and 165<=(w>>9)&255<=184
                and phase<10 and z[4:8]==[1800]*4 and z[8:16]==[0]*8
                and not z[17] and z[26]==1 and z[16]==(w>>38)&15 and
                z[18]==(w>>28)&1, "bad transfer")
        tally[phase]+=1
    require([tally[q] for q in range(10)]==certificate("balcony9")["exposure"]["controller"],
            "issued states")
    supplier=hab["extend"]
    invoices=days(supplier)
    dates=Counter(t for t,*_ in PACKET.iter_unpack(raw(supplier["outputs"]["g.arm"])))
    require(min(v[0] for v in invoices if v[5])==fresh and
            min(dates)==fresh and max(dates)==supplier["days"]==91-k and
            sum(dates.values())==18592,"unpriced late sale")
    consumer=hab["g10"]
    require(consumer["supplier"]==["harbor9","extend"] and consumer["role"]=="closed"
            and consumer["days"]==41,"missing 48-day complement")
    require(hab["born"]["supplier"]==consumer["supplier"] and
            hab["born"]["days"]==13 and hab["born"]["role"]=="closed","early checkpoint")
    return first,k,fresh,consumer["days"]


def reserve(tables, demand):
    """All seven original Cam intake tests, including the unrestricted one."""
    cam=certificate("cam9")
    observed=[]
    for name,j in tables.items():
        data=json.loads(raw(j["record"]))
        require(cam["files"][Path(j["record"]["file"]).name]==j["record"]["id"],
                "foreign receipt")
        require(data["src"]==[s["id"] for s in
                [j["inputs"]["t.inc"],j["inputs"]["g"],j["kernel"]]], "aperture program")
        n,x,h,v,opt=data["args"]
        require(j["args"]==["g",*map(str,data["args"])] and
                n==j["days"] and j["role"]=="aperture", "aperture options")
        table=raw(j["inputs"]["t.inc"]).decode()
        require(table.count(",".join(map(str,demand)))>=2, "missing minimum envelope")
        rows=days(j)
        require(data["body"]==rows and [line[0] for line in rows]==list(range(1,n+1)),
                "aperture days")
        for r in rows:
            require(len(r)==19 and not any(r[i] for i in [1,2,3,14,15]) and r[9]<2187
                    and r[13]<2188 and r[16]<=13,"early opening")
        observed.append([n,x,h,v,opt,max(r[9] for r in rows),max(r[10] for r in rows),
                         max(r[17] for r in rows),rows[-1][-1]])
    require(sorted(observed)==sorted(cam["receivers"]),"aperture results")
    [last]=[a for a in observed if a[1:5]==[3868,2063,32767,3109]]
    return last[0]+1


def check(packages):
    need=barriers()
    general=reserve(packages["cam9"]["tasks"],need)
    token=",".join(map(str,need))
    sources=[location(j["kernel"]["file"]) for k in ("balcony9","harbor9")
             for j in packages[k]["tasks"].values()]
    sources+=list(location("cases/towpath/README.md").parent.rglob("*.cc"))
    found=[f for f in sources if "roofB[]=" in f.read_text(encoding="utf8").replace(" ","")]
    require(len(found)==63 and all(token in f.read_text(encoding="utf8") for f in found),
            "inverse barriers do not reach the consumers")
    first,k,after,h=boundary(packages)
    require(general==36 and 87+h+1>=129 and 100+general>=129, "missing late date")
    return first,k,after,general,h,len(need),len(found)
