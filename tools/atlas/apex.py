"""Reconstruct the height inequalities used by Cam and the R9b controllers.

The integer motion relation is the one from Switch and Alcove, not a path
extracted from the speedrun. No arrival-specific t=1,2 roof restriction
is used for the uniform reverse barrier. Numbers are millipixels.
"""
from functools import lru_cache
import functools
import json

from .store import require as need
from .chain import certificate


GO=2187000
PAY=(2040,2088,2104,2112,2120,2126,2128,2160)
SHELF=(2040,2048,2072,2088,2104,2112,2120,2128,2136,2144,2176)
BOARDS=((2040,2088,2104,2160),(2088,2128))
# Bank 0: x<=3836, projecting the segment x<=3612 to min(H,2126).
# Bank 1: x>=3837. We target E. Even some bogus starts in R are allowed.
def push(h):return max(h,2121000) if h>=2118000 else h
def pay(h):
    return max([2041000]+[min(h,s*1000+1000)for s in PAY if h>=s*1000])
def corner(h):
    return max([h]+[min(h+4001,s*1000+1000)for s in SHELF if h+4000>=s*1000])
def face(z,h,snap):
    if not z:h=push(h)
    b=h
    for s in BOARDS[z]:
        p=s*1000
        if h+16000>=p:b=max(b,min(p+1000,h+1000))
        if snap and h+6000>=p:b=max(b,min(p+1000,h+7000))
    return b
def age(k):return k if k<=11 else (k-12)%10+1
# 0 requested; 1..10 pure up; 11 ordinary free;
# 12..21 angle; 22..31 canceled; 32..41 flat, blocked or down.
# Motion codes 0..5 normal, request, launch up, up, jump from snap,
# and (horizontal) corner instead of a main rise.
@lru_cache(None)
def arrows(k,c):
    a=age(k);rows=[]
    for paynow in range(2 if not c and a>=5 else 1):
        have=max(c,paynow)
        def add(n,p,d=have):rows.append((n,d,paynow,p))
        if k==11:
            add(11,0)
            if have:add(0,1,0)
        elif not k:
            add(1,2);add(12,4);add(22,4);add(32,5)
        else:
            add(11 if a==10 else a+22,4 if k>=32 else 0)
            if a==10:
                if k>=32:add(11,5)
            elif k<=10:
                if not paynow:add(k+1,3)
            elif k<=21:
                add(k+1,0);add(k+21,5)
            elif k>=32:add(k+1,5)
    return rows
@lru_cache(None)
def edge(z,target,bill,p,h):
    a=face(z,pay(push(h))if bill else h,p in (2,4,5))
    y=corner(a)if p==5 else a+(3000,0,4001,4001,3000)[p]
    if target!=z and y<2125000:y=min(y,2088000)
    if not target:y=push(y)
    return y
def targets(k):
    if k==0 or k==11:return [k]
    return ([k,k+11,k+21,k+31]if k<11 else [k,k+10,k+20])
def start(credits):
    r={}
    for i,h in enumerate(credits):
        if h>0:
            for k in targets(i):
                for b in range(2):r[k,1,b]=max(r.get((k,1,b),0),max(2041,h)*1000)
    return r
def advance(credits,n=37):
    states=start(credits)
    hist=[max(states.values())]
    for t in range(1,n+1):
        nxt={}
        for (k,c,z),h in states.items():
            for a,b,j,p in arrows(k,c):
                for w in range(2):
                    key=a,b,w
                    nxt[key]=max(nxt.get(key,0),edge(z,w,j,p,h))
        states=nxt
        hist.append(max(states.values()))
        if hist[-1]>=GO:break
    return (len(hist)-1 if hist[-1]>=GO else n+1),hist


WIDTH=252
def slot(k,c,z):return (2*k+c)*3+z
def row(i):return i//6,i//3%2,i%3
BDS=((2040,2088),(2088,2128),(2104,2160))
PAYG=((2040,2088,2112,2120,2126),(2088,2128),(2104,2160))
@functools.lru_cache(None)
def step(z,target,b,p,h):
    if z==0:h=push(h)
    if b:
        if b==2:h=min(h,2126000)
        h=max([2041000]+[min(h,s*1000+1000)for s in PAYG[z]if h>=s*1000])
    if z==0:h=push(h)
    v=h
    for s in BDS[z]:
        if h>=s*1000-16000:v=max(v,min(s*1000+1000,h+1000))
        if p in(2,4,5)and h>=s*1000-6000:v=max(v,min(s*1000+1000,h+7000))
    y=corner(v) if p==5 else v+(3000,0,4001,4001,3000)[p]
    if (z==1)!=(target==1) and y<2128000:y=min(y,2088000)
    if target==0:y=push(y)
    return y
def capstone(t,p):
    return (t in(1,2)and p==3)or (t==1 and p==2)
def value(t,i,h,j,b,p):
    v=step(i%3,j%3,b,p,h)
    return min(v,2059000) if capstone(t,p)else v
def graph(road=True,head=True):
    g=[]
    for i in range(WIDTH):
        k,c,z=row(i)
        e=[]
        for a,d,b,p in arrows(k,c):
            bb=b+int(head and b and k in range(1,11))
            for w in range(3):
                if road and p in (2,3)and (z==0)!=(w==0):continue
                e.append((slot(a,d,w),bb,p))
        g.append(e)
    return g


@functools.lru_cache(None)
def rev(t,z,w,b,p,y):
    if capstone(t,p)and y>2059000:return GO
    lo=0;hi=GO
    while lo<hi:
        m=(lo+hi)//2
        if step(z,w,b,p,m)>=y:hi=m
        else:lo=m+1
    return lo
def before_row(g,a,t):
    return [min(rev(t,i%3,j%3,b,p,a[j])for j,b,p in e)for i,e in enumerate(g)]
def checkrow(g,r,a,t):
    need(len(r)==len(a)==len(g)==WIDTH and all(0<=v<=GO for v in r),'dimension')
    n=0
    for i,e in enumerate(g):
        ok=False
        for j,b,p in e:
            need(0<=j<WIDTH and b in range(3) and p in range(6),'link')
            need(not r[i]or value(t,i,r[i]-1,j,b,p)<a[j],'predecessor')
            ok|=value(t,i,r[i],j,b,p)>=a[j]
            n+=1
        need(ok or r[i]==GO,'not tight')
    return n


def respawns():
    v=certificate("switch9")["terrain"]
    seats=v['respawns']
    def nearest(x,y):
        t=[(x-u)**2+(y-v)**2 for u,v in seats]
        need(t.count(min(t))==1,'tie')
        return seats[t.index(min(t))]
    counts=0
    for x in range(3564,3716):
        for h in range(2012,2064):
            need(nearest(x,-h)==[3608,-2040],'all early')
            counts+=1
    ch=[nearest(*t['nodes'][0])for t in v['changes']]
    need(ch==[[3872,-2128],[3608,-2040]],'assigned')
    t=v['changes'][0]
    need([t[k]for k in ['x','y','width','height']]==[3832,-2152,32,40],'first high trigger')
    need(2063+2*12<2152-40-11,'first two')
    # All early selected respawns. To change, visit the trigger first.
    a=advance([2042]*22,17);b=advance([2130]*22,13)
    need(a[0]==18 and a[1][-1]<2187000 and b[0]==14 and b[1][-1]<2187000,'cold')
    need(2162000+7*3000<2187000 and 2162000+6*4001<2187000 and
         2176-2063>2063-2040,'high')
    fees=[55+26+18,55+3+26+14,63+26+8,26+41+36-2,52+41+8]
    need(min(fees)==97,'rebuilt')
    return dict(locations=counts,initial=seats[0],changes=ch,bands=[a[1],b[1]],fees=fees)

def barriers():
    model=certificate("alcove9")
    g=graph()
    need(json.loads(json.dumps(g))==model["graph"],"edge relation")
    rows=[[GO]*WIDTH]
    total=0
    for _ in range(32):
        q=before_row(g,rows[-1],0)
        total+=checkrow(g,q,rows[-1],0)
        rows.append(q)
    need(rows==model["profile"]["steady"] and total==57056,"height inequalities")
    demand=[min(x)//1000 for x in rows]
    need(dict(checked=total,need=demand,width=WIDTH)==certificate("cam9")["barrier"],
         "height floor")
    need(demand==certificate("harbor9")["basis"]["barrier"],"relay floor")
    born=respawns()
    need(born==certificate("cam9")["reset"] and born["locations"]==7904, "reset origins")
    return demand
