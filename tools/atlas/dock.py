"""Lossless interfaces for K -> first 6b entry -> first possible H/V effects.

Only the unconditional Year register and the original 116-day Panel are
inherited from Foundry. Never read a Foundry consumer panel. Rates at
the 6b door are *necessary*, not prices of a recorded solution.
"""
from __future__ import annotations

from collections import Counter
from struct import Struct

from .chain import certificate
from .store import require, sha

BODY=Struct("<4i16h16B")
SIZE=Struct("<I")
LAST="V_67_114_121_138_60_1"
EARLY=("dawn","cusp","bar","zap","dive","t110")


def books():
    k=certificate("strake6a")["passage"]["products"]
    p=certificate("parapet6a")["transfers"]
    return {**{n:p[n] for n in EARLY},**k}


def actual(name):
    return "beamt" if name=="beam" else name


def pages(name,data,inventory):
    if name=="panel6b":
        # Legacy: starts at the end of day 1. The K inlet is not a page.
        begin,stop,stride,base=1,116,6,0
    else:
        begin,stop,_,_,stride,*_=inventory[actual(name)]["cfg"]
        base=begin
    result={}
    view=memoryview(data)
    pos=0
    for day in range(begin,stop+1):
        require(pos+4<=len(data),"missing date "+name)
        n,=SIZE.unpack_from(view,pos)
        end=pos+4+32*n
        require(end<=len(data) and (not n or day<stop and (day-base)%stride==0),
                "unknown day "+str(day)+" "+name)
        result[day]=view[pos:end]
        pos=end
    require(pos==len(data),"extra dates "+name)
    return result


def collect(data,lo,hi,discount):
    # Absolute calendar, before any motor responds. Remove fields unused
    # by the consumer only. Retain phase, mark, and dash age in particular.
    require(len(data)%64==0 and 0<discount<=3 and 105<=lo<=hi<=121,"price interval")
    for row in BODY.iter_unpack(data):
        date=min(hi,row[0]-discount)
        if date<lo:
            continue
        x,h,q=row[1:4]
        require(2012<=x<=2023 and 1128<=h<=1210 and 0<=q<8,"motion aperture")
        yield (date, *row[1:8], *(0,)*12, row[20] if q else 0, row[21], row[22], *(0,)*13)


def encode(rows):
    # Struct order is signed for positions and speed bounds; lexicographic
    # order of the 64 little-endian bytes would sort these differently.
    return b"".join(BODY.pack(*t) for t in sorted(set(rows)))


def price_window(word,names):
    flag,start,stop,amount=word.split(".")
    start,stop,amount=map(int,(start,stop,amount))
    require(word in ("w.111.114.3","w.115.120.3","v.115.120.137"),"unpriced word")
    for name in names:
        target,_,t0,t1,*_=name.split("_")
        if flag=="v" and name!=LAST:
            continue
        lo=max(start,int(t0))
        hi=min(stop,int(t1))
        if lo<=hi:
            yield name,lo,hi,(amount if target=="H" else 1)


def offer(key,read):
    inv=books()
    order=inv[key]["cfg"][7]
    prices=certificate("strake6a")["passage"]["prices"]
    return encode(row for name,a,b,fee in price_window(order,prices)
                  for row in collect(read(name),a,b,fee))


def supply(work,key):
    inv=books()
    if key not in inv:
        return
    d=inv[key]
    start,stop,prev,step,stride,style,flag,want,limit,supplier,bits=d["cfg"]
    ask=prior=initial=b""
    if prev:
        published=pages(prev,(work/"previous").read_bytes(),inv)
        empty=bytes(4)
        prior=b"".join(published[t] if (t-start)%step==0 else empty
                       for t in range(start+1,stop))+empty
        if bits&64:
            initial=published[start]
    if want.startswith(("w.","v.")):
        ask=offer(key,lambda k:(work/k).read_bytes())
    elif want:
        ask=pages(want,(work/"buyer").read_bytes(),inv)[stop]
    # Checked even on omitted items: absence is not an unvalidated pass.
    for tag,data,path in (("prior",prior,"prior"),("first",initial,"init"),("ask",ask,"ground.ask")):
        require(sha(data)==d[tag],"day identity "+key+" "+tag)
        if data:
            with (work/path).open("xb") as f:
                f.write(data)


def passage(data,key):
    seen=set()
    for row in BODY.iter_unpack(data):
        t,x,g,q,r,l,u,d=row[:8]
        require(105<=t<=127 and 2012<=x<=2023 and 1128<=g<=1210 and
                q in (0,4,5,6,7) and l<=0 and not any(row[12:20]),"ineligible west transfer")
        require(not row[26] and row[27]<12,"old refund or forced clock")
        seen.add(row)
    size,count,dates,digest=certificate("strake6a")["passage"]["stats"][key]
    require(len(data)==64*size and len(seen)==count and
            sorted(Counter(x[0] for x in seen).items())==[tuple(t) for t in dates],"calendar counts")
    return b"".join(BODY.pack(*t) for t in sorted(seen))


def release(work,key,label):
    if label=="west":
        answer=passage((work/"ground.port").read_bytes(),key)
        with (work/label).open("xb") as f:
            f.write(answer)
    if label=="warrant":
        pages(key,(work/label).read_bytes(),books())
