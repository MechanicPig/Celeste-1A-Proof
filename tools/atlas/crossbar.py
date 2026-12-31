"""Checked dated bridge receipts. See book/crossbar.md for the induction."""
from __future__ import annotations

from collections import Counter
from functools import lru_cache
import json
import re
import struct

from . import crosskern as ck, dock, network, north6
from .store import raw, require, sha

HERE = ck.HERE
DAYS = {"bands":150,"total":238}
SPECIAL = ("d","f","g",*ck.RICH)
ALL = (*ck.BASE,*ck.STEPS,*ck.TAIL)
SCALE = 5
LAST = {"A":125,"W":129}
HASH = "dbe1a9ddf3783b880a40682b82333dfcf2a94b1e0e922a1221e028b26278bec8"


@lru_cache(maxsize=1)
def index():
    data = (HERE/"index.json").read_bytes()
    require(sha(data)==HASH, "Crossbar manifest")
    result = json.loads(data)
    require(tuple(result)==ALL, "Crossbar set and order")
    return result


def basic(net,k):
    job = ck.node(net,k)
    old = net["casement6"]["jobs"][ck.BASE[k]]
    m = LAST[k]
    before = job["inputs"]["projection"]
    require(before["lens"]==m and before["id"]==old["inputs"]["test"]["id"]
            and old["inputs"]["g"]["id"]==job["inputs"]["cells"]["id"]
            and old["programs"]["source"]["args"][1:3]==[str(m),"320"],
            "Casement root mismatch")
    return before


def parent(net,k):
    require(k in SPECIAL, "not an external book")
    src = ck.EDGE[k]
    j = ck.node(net,k)
    p = ck.node(net,src)
    if k in ck.RICH:
        ref = p["outputs"]["warrant"]
        t = j["parents"]["previous"]
        require(t["key"]==src and t["id"]==ref["id"], "Crossbar prior")
    else:
        ref = p["outputs"]["bank"]
        edge = j["parents"]["guide"]
        require(edge["key"]==src and edge["prefix"]==int(j["programs"]["source"]["args"][1])
                and edge in p["outputs"].values(), "Crossbar scalar pages")
    return ref


def prefix(data,depth,width):
    require(width in (4,32) and 0<depth<=240, "invalid prefix request")
    pos = 0
    for _ in range(depth):
        require(pos+4<=len(data), "short Crossbar header")
        n, = struct.unpack_from("<I",data,pos)
        pos += 4+width*n
        require(pos<=len(data), "short Crossbar value")
    return data[:pos]


def extract(net,k,full,depth):
    """Authenticate the entire publisher before extracting a cached prefix."""
    spec = parent(net,k)
    require(len(full)==spec["size"] and sha(full)==spec["id"], "Crossbar wrong parent")
    if k in ck.RICH:
        inv = dock.books()
        t = inv[k]
        start,stop,prev,step = t["cfg"][:4]
        require(start==0 and stop>depth and prev==ck.EDGE[k], "prior window")
        published = dock.pages(prev,full,inv)
        stream = b"".join(published[i] if i%step==0 else bytes(4)
                          for i in range(1,stop))+bytes(4)
        require(sha(stream)==t["prior"], "Crossbar wrong atlas")
        return prefix(stream,depth,32)
    ref = ck.node(net,k)["parents"]["guide"]
    shortened = prefix(full,ref["prefix"]-1,4)+bytes(4)
    require(depth<ref["prefix"] and sha(shortened)==ref["id"], "wrong clipped scalar")
    return prefix(shortened,depth,4)


def packed(net,k,rec):
    spec = rec["patch"]
    require(spec["file"]=="cases/crossbar/"+k+".xz" and
            rec["parent"]==parent(net,k)["id"], "patch origin")
    data = raw(spec)
    require(len(data)>4 and data==prefix(data,rec["end"],32 if k in ck.RICH else 4),
            "unused data")
    return data


def lens(net,k,rec):
    if k in SPECIAL:
        return packed(net,k,rec)
    if k not in ck.EDGE:
        return b""
    job = ck.node(net,k)
    if k in ck.BANK:
        anchor = {"c":"late", "e":"early0"}[k]
        spec = ck.node(net,anchor)["inputs"]["keep"]
        guide = job["parents"]["guide"]
        full = raw(spec)
        require(spec["id"]==ck.node(net,ck.EDGE[k])["outputs"]["bank"]["id"] and
                sha(prefix(full,guide["prefix"]-1,4)+bytes(4))==guide["id"],
                "copied mask")
    else:
        spec = job["inputs"]["keep"]
        up = ck.EDGE[k]
        old = ck.node(net,up)
        book = old["outputs"]["bank"] if up in ck.BANK else old["inputs"]["test"]
        require(spec["id"]==book["id"], "missing day proof")
        full = raw(spec)
    return prefix(full,rec["end"],4)


def inputs(net,k,rec):
    """No search outputs are substituted into the game."""
    j = ck.node(net,k)
    if k in ck.BASE:
        m = str(LAST[k])
        return ({"cells":raw(j["inputs"]["cells"]), "prior":raw(basic(net,k))},
                ["cells",m,"320","0","-","prior","1",m,"-","-"])
    if k in ck.TAIL:
        return {"land":raw(j["inputs"]["land"])}, ["land",str(DAYS[k]),"spare"]
    data = lens(net,k,rec)
    grid = raw(ck.node(net,"b")["inputs"]["cells"])
    other = next(v for q,v in j["inputs"].items() if q in ("ground","city","cells","grid"))
    require(sha(grid)==other["id"] and bool(data)==(k in ck.EDGE),"unequal maps or lenses")
    carry = {"cells":grid}
    if data:
        carry["guide"]=data
    return carry,["cells",str(rec["end"]),"guide" if data else "-","seed" if data else "first"]


def text(k,rec):
    data = (HERE/(k+".out")).read_bytes()
    require(sha(data)==rec["out"], "changed Crossbar output "+k)
    return data.decode("ascii").splitlines()


def starts(net,k,rec,lines):
    basic(net,k)
    require(len(lines)==LAST[k]+2 and lines[-2]=="Price 0 absent 0","open first phase")
    prev = 17 if k=="A" else 34
    for t,line in enumerate(lines[:-2],1):
        row = list(map(int,line.split()))
        require(len(row)==20 and row[:2]==[t,prev] and min(row)>=0,"broken first calendar")
        prev = row[4]
    require(not prev,"still at a first stage")
    count = sum(u for _,u in rec["dates"])
    res = re.fullmatch(r"Cleared (\d+) red (\d+) tainted (\d+) support 0 terminal (\d+)",lines[-1])
    require(res and int(res[4])==count and int(res[1])==int(res[2]) and
            int(res[3])==sum(int(l.split()[1]) for l in lines[:-2]),
            "lost K crossings")
    dates = Counter()
    for t,n in rec["dates"]:
        d = t-(LAST[k]+1)
        require(-SCALE<=d<0 and n>0 and d not in dates,"premature alarm")
        dates[d]=n
    return dates


def arrivals(net,k,rec,lines,incoming):
    parent = ck.EDGE.get(k)
    j = ck.node(net,k)
    horizon = int(j["programs"]["source"]["args"][1])
    end = rec["end"]
    start = 0 if parent else -SCALE
    require(rec["supply"]==(parent or "A+W") and 0<end<=48 and end<horizon and
            len(lines)==end-start+2, "Crossbar unfinished timeline "+k)
    raw0 = raw(j["programs"]["source"]["ledger"]).decode("ascii")
    dated = [l.split() for l in raw0.splitlines() if re.match(r'^\d+ ',l)]
    old = {int(v[0]):int(v[4]) for v in dated}
    if k in ck.STR:
        require("if(x>=99)census(0,x);" in ck.kernel(net,k) and
                max(int(v[5]) for v in dated if int(v[0])<=end)<157, "previous refill")
    got = Counter()
    read = added = missed = split = probes = 0
    gap = None
    for d,line in enumerate(lines[:-1],start):
        row = list(map(int,line.split()))
        require(len(row)==11 and row[0]==d and min(row[1:])>=0,"shifted row")
        _,p,paid,total,alive,miss,done,x,a,b,loose = row
        require(p==(old[d] if d>0 else 18375),"old forward count")
        read += incoming[d]
        added += a+b
        probes += total
        missed += miss
        split += b
        require(paid==read and done==added and total==alive+miss+a+b and loose<=total
                and (20<=x<206 if alive else not x),"shadow ledger")
        require((d>=0 or a+b==0) and (d>0 and parent or miss==0),"premature catch")
        if k in ck.RICH and d%dock.books()[k]["cfg"][3]:
            require(miss==0,"off-page rejection")
        if d==0:
            gap = (total,alive,loose)
        if a+b:
            got[d]=a+b
    require(added>0 and read==sum(incoming.values()) and alive==0 and
            lines[-1]==f"Caught {read} {added} {missed} {end}","incomplete catch")
    return got,dict(incoming=read,deadline=end,matched=added,split=split,missing=missed,
                    examined=probes,at0=gap)


def late(net,tables,shift):
    require(0<=shift<=min(DAYS["bands"]-136,DAYS["total"]-224), "overdrawn range")
    records = {}
    heights = []
    for k,h in (("bands",136),("total",224)):
        t = tables[k]
        j = ck.node(net,k)
        o = raw(j["programs"]["source"]["ledger"]).decode("ascii").splitlines()
        require(t[0]==f"{DAYS[k]} 20090 20090" and o[1:]==t[1:len(o)],"wrong long prefix")
        body = []
        for line in t[1:]:
            if line.startswith("c "):
                require(k=="bands","unexpected bands")
                heights.append(list(map(int,line.split()[1:])))
            else:
                v = list(map(int,line.split()))
                require(len(v)==12 and v[0]==len(body)+1 and min(v)>=0 and
                        v[5]<=2023 and v[6]<=1210 and v[7]<=872,"late totals")
                body.append(v)
        require(len(body)==DAYS[k],"lost day")
        records[k]=body
    top = records["total"]
    require(records["bands"]==top[:DAYS["bands"]] and
            [v[:2] for v in heights]==[[t,g]for t in range(123,151) for g in range(1128,1211)],
            "late profiles")
    tariff = north6.bands(north6.full(ck.node(net,"bands"),136))
    # The caps are cumulative; apply the 119 tariff up through 136+shift.
    # Expose, rather than hide, the first subsequent failure.
    over = []
    last = {}
    for t,g,x,v,s in heights:
        require(min(x,v,s)>=0 and (g not in last or
                all(y>=z for y,z in zip((x,v,s),last[g]))),"not cumulative")
        last[g]=(x,v,s)
        _,_,_,mx,w = next(row for row in tariff if row[1]<=g<=row[2])
        if x>mx or 1+max(v,s)>w:
            over.append((t,g,x,1+max(v,s),mx,w))
    require(over and over[0]==(147,1208,2013,502,2013,501) and 136+shift<over[0][0],
            "height band overrun")
    require(max(v[8] for v in top[136:224+shift])<=1131 and top[-1][9]==0,
            "late universal width")
    return over[0]


def check(tables=False):
    net = network.networks()
    proofs = index()
    expected = {k for k,j in net["strake6a"]["jobs"].items()
                if b"for(int x=44;" in raw(j["programs"]["source"]["kernel"])}
    require(expected==set(ck.STR),"unaccounted K query")
    require(set(ck.STEPS)-set(ck.EDGE)=={"b","year","panel6b","union90"},
            "Crossbar roots")
    receipts = {}
    days = Counter()
    sent = {}
    footer = {}
    for k,rec in proofs.items():
        lines = text(k,rec)
        require(sha(ck.build(net,k))==rec["code"], "Crossbar source drift "+k)
        require(k in ck.TAIL or re.fullmatch(r"[0-9a-f]{64}",rec["targets"]),"handoff id")
        if tables:
            inputs(net,k,rec)
        elif k in SPECIAL:
            packed(net,k,rec)
        if k in ck.BASE:
            days.update(starts(net,k,rec,lines))
        elif k in ck.STEPS:
            incoming = sent[ck.EDGE[k]] if k in ck.EDGE else days
            sent[k],receipts[k] = arrivals(net,k,rec,lines,incoming)
        else:
            footer[k]=lines
    price = late(net,footer,SCALE)
    charge = [LAST[k]+1 for k in ck.BASE]
    require(charge==[126,130] and set(days)==set(range(-SCALE,0)) and
            sum(days.values())==492990 and len(receipts)==26, "missing ingress")
    require(all(receipts[k]["at0"]==(121648,53062,17703)
                for k in ("panel6b","b","year")),"missed deep-credit cases")
    return dict(virtual=charge, alarms=sum(days.values()), queries=len(receipts),
                last=max(v["deadline"] for v in receipts.values()),
                split=sum(v["split"] for v in receipts.values()),
                examined=sum(v["examined"] for v in receipts.values()), fail=price)


def bill(summary,starts5,front,middle,after,upper):
    require(starts5==(160,156) and front==638 and middle==777 and
            after==(965,1013) and upper==2887,"Crossbar factors")
    a,w = summary["virtual"]
    # For the early crossing this prices the COMBINED interval; the
    # crossing itself need not be 126/130 steps into the room.
    prices = [starts5[0]+a+40, starts5[1]+w+40, min(starts5)+170]
    require(prices==[326,326,326],"unsupported translation")
    span = min(prices)+middle
    first9 = front+span
    low,west = [first9+m for m in after]
    return dict(first5=front,span=span,first9=first9,lower=low,west=west,
                ms=low*17,westMs=west*17,gap=upper-low,upper=upper)
