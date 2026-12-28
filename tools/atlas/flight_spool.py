"""Charge reachable columns from the last propulsion, before the aisle."""
import hashlib
import json
from functools import lru_cache as memo

from . import flight_motion as win
from .store import require as need

N=85
TARGET=1019000
ARM=824000
EAST=899000
TOLL=TARGET-EAST


def sha(k):
    return hashlib.sha256(k.encode()).hexdigest()


def barrier(day):
    # column minima; 5 of the far-west columns may be free after day 59
    return 108 if day<=57 else 103 if day<=59 else 99


def extra(day):return 10 if day<=59 else 5


def motor(j,i,p,d):
    return win.base(i)+1000*win.credit(j,i,p,d)


@memo(None)
def speed(i,d):
    # Cold, with i=0, never needs a spring boost in the no-spring case.
    return max(160,160+win.speed[i]-14*max(0,d-24),185 if i and d<=14 else 0)


@memo(None)
def fee(i,d,r):
    return min(win.slope(speed(i,d)),5000 if d<=r else 4001)


@memo(None)
def sky(i,d,r):
    return d*4001+win.bonus(i,min(d,r))


@memo(None)
def tail(i,l,u,r):
    """All 12 starting ages. Allow permanent stock and any reset to
    a slower motion.  No free F0.  The first ten active moves are fast."""
    if u<l:return 0
    a=[0]*12
    for d in range(l,u+1):
        v=fee(i,d,r)
        a=[a[11]]+[x+max(4001,v)for x in a[:10]]+[max(a[10:])+v]
    return max(a)


@memo(None)
def limit(i,t,r):
    # Last c which can possibly fit the residual bill. Can always
    # spend zero height in an extra step (grant every initial age).
    l,u=0,t+1
    while l+1<u:
        m=(l+u)//2
        if tail(i,m,t,r)>=TOLL:l=m
        else:u=m
    return l


def earliest(j,i,p,t,r):
    return next((d for d in range(1,t+1)
        if motor(j,i,p,d)+sky(i,d-1,r)+2000>=ARM),t+1)


@memo(None)
def step(e,k,rate):
    if e==0:return 0
    if e>24:return 320
    k=min(k,max(0,e-12))
    if rate==1:u=(205+49*k)*1000
    elif rate==2:u=(325+49*k)*1000
    else:u=(325+40*k)*(1201 if e>12 else 1000)
    return (u*16667+10000+10**9-1)//10**9


def families(q,p,r,c):
    if not r:
        if p<=1:
            yield 'quiet',False
            yield 'open',True
        else:yield 'open',False
        return
    if q>=34 and r+p<=11:yield 'old',False
    if r+p>=4:
        yield 'one',p<=1
        if c>=14-p:yield 'two',p<=1
    if p>=6 and p+r>=16:yield 'late',True


def capacity(i,t,r,p,c,H,skip=0):
    # Cheapest possible jumps first; applying Jump requires a non-F0
    # motion. Replacing it with an envelope step retains the same clock.
    k=0;tax=0
    for d in range(c,max(10,13-p,r),-1):
        if d==skip:continue
        tax+=min(4001,fee(i,d,r))-2001
        if tax>H-TARGET:break
        k+=1
    return k


@memo(None)
def width(p,r,a,c,k,kind):
    widths=[]
    for d in range(a,c+1):
        e=p+d-1
        free=max(0,min(d,10)-(13-p))
        earned=min(k,max(0,d-max(r,10)))
        rate=1 if kind=='quiet'and d<=10 or kind=='one'or kind=='two'and e<=12 else (2 if kind=='two' else 0)
        v=step(e,free+earned,rate)
        if d<=r and (kind=='old'or d>=10):v=min(5,v)
        widths.append(v)
    # A later pure U issuing the hot source has F0 in [14-p,8].
    if kind=='late'and a<=14-p and c>=8:return sum(widths)-min(widths)
    if kind=='two'and a<=14-p:return sum(widths)-min(widths[14-p-a:])
    return sum(widths)


def second(i,t,p,r,a,c,H):
    """Refine only survivors of 'two' with e<=24 and p<=2. The actual
    second F0 is u. Grant all initial phases again on BOTH sides of u."""
    need(p<=2 and p+c-1<=24 and a<=14-p,'second request scope')
    out=[]
    for u in range(14-p,c+1):
        h=H+tail(i,11,u-1,r)+tail(i,u+1,t,r)-tail(i,11,t,r)
        if h<TARGET:
            out.append([u,h,-1,-1]);continue
        k=capacity(i,t,r,p,c,h,u)
        x=0
        for d in range(a,c+1):
            if d==u:continue
            v=max(0,d-max(13-p,r)-int(r<u<=d))
            rate=1 if d<u else 2
            w=step(p+d-1,min(k,v),rate)
            if 10<=d<=r:w=min(5,w)
            x+=w
        out.append([u,h,k,x])
    return out


def families5(n=N):
    # For the no-spring branch c can be at most n-23. Include j=61.
    for j in range(29,n-22):
        for i in range(3,min(30,j-20)+1):
            for p in range(min(j-29,12)+1):
                yield j,i,p


def sweep(n=N):
    offers=signs=0;dead=bad=0;rows=[];front={};late=0;worst={};reject=[];first=[];count=0
    for j,i,p in families5(n):
        offers+=1
        t=n-j+1
        B=motor(j,i,p,t)
        if B+sky(i,t,27)<TARGET:continue
        signs+=1
        for r in range(28):
            M=B+sky(i,10,r)+tail(i,11,t,r)
            if M<TARGET:continue
            a=earliest(j,i,p,t,r)
            z=limit(i,t,r)
            if a>z:continue
            late=max(late,j+z-1)
            first.append([j,i,p,r,a,z,M])
            for c in range(a,z+1):
                day=j+c-1
                D=barrier(day)+(extra(day) if a>1 else 0)
                for kind,hit in families(j-p,p,r,c):
                    count+=1
                    H=M-4001*hit
                    if H<TARGET:dead+=1;continue
                    k=capacity(i,t,r,p,c,H)
                    x=width(p,r,a,c,k,kind)
                    front[kind]=front.get(kind,0)+1
                    paid=[x-D,j,i,p,r,a,c,day,k,kind,H,D]
                    if x<D:
                        worst[kind]=max(worst.get(kind,[]),paid)
                        continue
                    if kind!='two' or p>2 or p+c-1>24 or a>14-p:
                        reject.append(paid);continue
                    finer=second(i,t,p,r,a,c,H)
                    rows.append([paid,finer])
                    if not finer or max(o[3]for o in finer)>=D:reject.append(paid)
    return dict(offers=offers,kept=signs,dates=len(first),dayHash=sha(json.dumps(first,separators=(',',':'))),
        latest=late,classes=front,most=worst,count=count,dead=dead,lateOrders=rows,unresolved=reject)
