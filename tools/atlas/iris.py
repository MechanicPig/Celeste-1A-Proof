"""Replay ledger for the 14 reverse proposals and 14 independent checks."""
import json
import struct

from .store import raw, require, sha
from .chain import certificate
from .lip import price


def digest(rows):
    return sha(json.dumps(rows,separators=(",",":")).encode())


def summary(job):
    lines=raw(job["ledger"]).decode("ascii").splitlines()
    data=[list(map(int,line.split())) for line in lines if line[0].isdigit()]
    require([v[0] for v in data]==list(range(1,80)) and
            all(a[4]==b[1] for a,b in zip(data,data[1:])), "Iris dates")
    cube=[v[:5] for v in data]
    if job["role"]=="pullback":
        require(lines[-1]=="root 1", "Iris origin")
        alerts=[int(line.split()[1]) for line in lines if line.startswith("Goal ")]
        first=min(alerts+[80])
        reaches=[list(map(int,line.split()[1:])) for line in reversed(lines)
                 if line.startswith("V ")]
        require([r[:2] for r in reaches]==[[d-1,n] for d,n,*_ in cube],"projection dates")
        counts=[v[2] for v in reaches]
        bill=None
    else:
        require(job["role"]=="forward" and lines[-1].startswith("checked "), "method")
        bill=list(map(int,lines[-1].split()[1:]))
        require(bill==[1,*data[-1][6:]] and len(bill)==4, "forward counts")
        first=min([z[0] for z in data if z[-1]]+[80])
        counts=[z[5] for z in data]
    require(counts[0]==1,"missing start")
    result=dict(first=first,initial=1,slots=sum(counts[1:]),
                peak=max(v[1] for v in data),banks=[sum(v[i] for v in data) for i in (1,2,3)],
                geometry=digest(cube),maskCounts=digest(counts))
    return result,bill


def labels(z):
    i=0
    for _ in range(3*79):
        require(i+4<=len(z),"flag prefix")
        n=struct.unpack_from("<I",z,i)[0]
        i+=4+(n+7)//8
        require(n<=1<<26 and i<=len(z),"flag bits")
    require(i==len(z),"flag suffix")


def check(jobs,heavy=False):
    iris=certificate("iris1")
    passes=iris["passes"]
    grid=iris["proof"]["shapes"]["foreground"]
    previous=None
    totals=[0,0,0]
    require(len(passes["stages"])==14 and len(jobs)==28,"Iris inventory")
    for i,entry in enumerate(passes["stages"]):
        a,b=jobs["before"+str(i)],jobs["after"+str(i)]
        r=entry["record"]
        h=r["files"]
        require(a["outputs"]["labels"]==b["inputs"]["labels"] and
                a["outputs"]["next"]==b["outputs"]["next"],"flag substitution")
        if heavy:
            labels(raw(b["inputs"]["labels"]))
        for task,pull in ((a,True),(b,False)):
            require(task["inputs"].get("parent")==previous and
                    r["input"]==(previous["id"] if previous else "-"),"Iris handoff")
            argv=["g","79",str(r["mode"])]
            if pull:
                argv+=["0"]
            argv+=["next","parent" if previous else "-","labels"]
            require(task["step"]==i and task["args"]==argv and
                    task["inputs"]["g"]["id"]==grid and task["days"]==79,"Iris run order")
            require(h["program" if pull else "reference"]==task["kernel"]["id"] and
                    task["ledger"]["id"]==(h["tally"] if pull else entry["check"]["audit"]),
                    "Iris provenance")
            info,v=summary(task)
            require(info==r["info"] and info["first"]==passes["active"][i],"activation")
            if not pull:
                require(v==entry["check"]["bill"],"review counts")
                totals=[x+y for x,y in zip(totals,v[1:],strict=True)]
        previous=b["outputs"]["next"]
        require(previous["id"]==h["output"] and previous["lens"]==79 and
                previous["stamps"]==passes["sizes"][i],"wrong viable set")
    require(totals==passes["totals"],"forward actions")
    stamp=price(raw(previous),raw(b["inputs"]["g"]))
    require(json.loads(json.dumps(stamp))==iris["proof"]["control"] and
            stamp["grid"]["at65"]>53500000, "open last aperture")
    return totals[0], stamp["grid"]["margin"]
