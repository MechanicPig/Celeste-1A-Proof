"""Reconstruct the east-aisle subproof and check the remaining 101 cases."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache as memo
import itertools
import json
import struct

from .chain import certificate
from .store import require as need
from . import flight_lower as lower5
from .flight_spool import TARGET, barrier, extra, fee, motor, sha, speed, sweep, tail

cert_dt=certificate("switchback")["physics"]["dt"]


def f32(value):
    return struct.unpack("<f",struct.pack("<f",float(value)))[0]


def inc(u):return (u*1000+59)//60+1


def pre(x):
    return max(x,899000,936000 if x>=935500 else 0)


def post(y):
    return max(y,966000 if y>=965500 else 0,971000 if y>=970500 else 0)


def rise(h,v,a):return post(pre(h)+(max(4001,v)if a<10 else v))


def moves(h,v,k):
    a,s=divmod(k,2)
    for b in range(2 if not s and a>=5 and h>=935500 else 1):
        x=min(h,936500)if b else h
        yield min(11,a+1)*2+s+b,rise(x,v,a)
        if a==11 and s+b:yield 0,pre(x)


def advance(rates):
    rows=[[899000]*24]
    for f in rates:
        nxt=[899000]*24
        for k,x in enumerate(rows[-1]):
            for b,y in moves(x,f,k):nxt[b]=max(nxt[b],y)
        rows.append(nxt)
    return rows


def rewind(rates):
    # First height from which a path can reach P=1018.500 or more.
    def back(x,p):
        for y in p:
            if y-500<x<=y:x=y-500
        return x
    req=[[1018500]*24]
    for v in reversed(rates):
        r=req[-1];s=[]
        for k in range(24):
            A=k//2
            def target(charged):
                y=back(r[min(k//2+1,11)*2+charged],(971000,966000))
                m=y-v
                if A<10:m=min(m,y-4001)
                if k>=22 and charged:m=min(m,r[0])
                m=back(m,(936000,))
                return 0 if m<=899000 else m
            m=target(k%2)
            if k%2==0 and k>=10 and target(1)<=936500:
                m=min(m,max(935500,target(1)))
            s.append(min(1018500,m))
        req.append(s)
    return req[::-1]


def shots(p,c):
    # Enumerate complete schedules (from q+1) up to the crossing.
    def walk(w,d):
        yield w
        for u in range(d,c+1):
            yield from walk(w+(u,),u+12)
    yield from walk((),2-p)


def order(s):
    _,j,i,p,r,a,c,day,k,kind,H,D=s
    for w in shots(p,c):
        early=any(1<=u<=10 for u in w)
        if kind=='quiet'and early:continue
        if kind=='open'and p<=1 and not early:continue
        if kind in ('quiet','old','open'):yield w,None;continue
        if kind=='one'and len(w)!=1 or kind=='two'and len(w)<2:continue
        for n,u in enumerate(w):
            if (kind=='late')!=(n>=1):continue
            # U direction before actual jump, at most 17 after request.
            # impulse s needs u+2..u+17, d<=10 and s+17>=r.
            low=max(r-17,u+2)
            high=min(10,r,u+17,w[n+1]-1 if n+1<len(w)else 10)
            if low<=high:yield w,u+1


def size(e,p,w,src,k):
    # No new dash sampled: low retained speeds, including pre-existing
    # marker. First pure-U, or a non-U before 2: no extra multiplier.
    n=sum(u+p-1<=e for u in w)
    if not e:return 0
    if e>36:return 320
    if n==0 or (n==1 and src==w[0]+1):return 1+(205+49*k)//60
    if n==1:
        v=max(Fraction(325+49*k),Fraction(1201,1000)*(205+49*k))
        return 1+int(v*Fraction(16667,10**6)+Fraction(1,10**5))
    if n==2 and src==w[0]+1:return 1+(325+49*k)//60
    # standard Pulley for all remaining cases beyond 24
    v=(325+40*k)*Fraction(1201,1000)**((e-1)//12)
    return 1+int(v*Fraction(16667,10**6)+Fraction(1,10**5))


def quote(s,w,src,n=87):
    _,j,i,p,r,a,c,day,k0,kind,H,D=s
    t=n+1-j
    shots=set(w)
    # t1..10 no longer need a nominal fee; price every actual request.
    gain=[0 if d in shots else 4001 if d==src else 2001 if p==0 and d==1 else max(4001,fee(i,d,r))for d in range(1,c+1)]
    A=motor(j,i,p,t)+sum(gain)+tail(i,c+1,t,r)
    A=min(A,H)
    if A<TARGET:return
    # prefix only; no jump taxes yet
    def gate(h):
        return next((d for d in range(1,c+1) if motor(j,i,p,d)+sum(gain[:d-1])+2000>=h),c+1)
    a=max(a,gate(824000));b=gate(872000)
    D=barrier(day)+(extra(day)if a>1 else 0)
    if a>c or b>c:return
    # only tax extra jumps AFTER 10 and r. If some requests fall after d=10
    # then the unsegmented global height H still funds <=k0 of them.
    slots=[d for d in range(1,c+1) if p+d-1>=13 and d>max(r,10)and d not in shots]
    k=min(k0,(A-TARGET)//2000)if min([fee(i,d,r)for d in slots]+[4001])>=4001 else k0
    widths=[]
    for d in range(a,c+1):
        e=p+d-1
        if d in shots or d==src:widths.append(0);continue
        free=sum(u not in shots for u in range(14-p,min(10,d)+1))
        paid=min(k,sum(u<=d for u in slots))
        x=size(e,p,w,src,free+paid)
        if d<=r and (d>=10 or kind=='old'):x=min(x,5)
        widths.append(x)
    if sum(widths)<D or sum(widths[b-a:])<54:return
    return [w,src,a,b,k,A,sum(widths)-D,sum(widths[b-a:])-54,widths]


@memo(None)
def runup(v):
    return max(map(max,advance(v)))


def covers(v,w):
    return len(v)<=len(w)and all(h<=m for h,m in zip(v,w))


def matrix(v):
    hi=advance(v);lo=rewind(v)
    for j,(up,down)in enumerate(zip(hi,lo,strict=True)):
        need(all(a<b for a,b in zip(up,down,strict=True)),'gap')
        if j==len(v):continue
        for k,y in enumerate(down):
            def can(x):
                return any(g>=lo[j+1][l]for l,g in moves(x,v[j],k))
            need(can(y)and not can(y-1),'reverse edge')
    return dict(t=len(v),rates=list(v),front=hi,back=lo,best=runup(v),req=min(lo[0]))


def front():
    a=sweep(87);b=lower5.reverse(87)
    need([a[k]for k in ('offers','kept','dates','count','dead','latest')]==
         [b[k]for k in ('offers','kept','dates','cases','dead','latest')]==
         [9269,2082,25897,617178,39705,61],'first budget')
    need(sorted(k[1:7]for k,v in a['lateOrders'])==b['second'] and len(b['second'])==589 and
         sum(len(v)for k,v in a['lateOrders'])==b['remainders']==6566,'secondary charges')
    A=a['unresolved'];B=b['unresolved']
    need(len(A)==4636 and len(B)==5070 and len({tuple(x[1:7]+[x[9]])for x in A})==4636 and
        {tuple(x[1:7]+[x[9]])for x in A}=={tuple(x[:7])for x in B},'same index')
    profiles={}
    for s in A:
        _,j,i,p,r,l,c,day,k,kind,H,D=s
        v=tuple(inc(min(speed(i,d),290 if d<=r else 240))for d in range(c,89-j))
        need(len(v)==88-day,'duration')
        profiles.setdefault(v,[]).append(s)
    safe=sorted([v for v in profiles if runup(v)<1018500],reverse=True)
    top=[w for w in safe if not any(w!=x and covers(w,x)for x in safe)]
    need([len(profiles),len(safe),len(top)]==[151,103,13],'antichain')
    groups=[];left=[];counts=Counter()
    for v,arr in sorted(profiles.items()):
        code=next((k for k,w in enumerate(top)if covers(v,w)),-1)
        need((code!=-1)==(v in safe),'matched')
        counts[code]+=len(arr)
        if code<0:left.extend(arr)
        groups.append([code,len(arr),list(v),sha(json.dumps(arr))])
    tabs=[matrix(v)for v in top]
    need(len(left)==101 and sum(counts[k]for k in range(13))==4535 and max(q['best']for q in tabs)<1018500,'front')
    return dict(H=sha(json.dumps(a,sort_keys=True)),reverse=sha(json.dumps(b,sort_keys=True)),
          counts=[counts[k]for k in range(13)],pages=tabs,groups=groups,left=left)


def lists(s):
    _,j,i,p,r,a,c,day,K,mode,H,D=s
    need(c+p-1<37 and c>10,'finite')
    for n in range(4):
        for e in itertools.combinations(range(1,p+c),n):
            if any(t+12>z for t,z in zip(e,e[1:])):continue
            w=tuple(t-p+1 for t in e)
            if not r:
                front=any(1<=t<=10 for t in w)
                if mode==('quiet'if p<=1 and not front else 'open'):yield w,None
            elif mode=='old':yield w,None
            else:
                for k,u in enumerate(w):
                    label='late'if k else 'one'if n==1 else 'two'
                    if label!=mode:continue
                    # Dated at s0 = WB. U stays eligible at most through age 17.
                    if any(u+2<=s0<=u+17 and 0<=r-s0<=17
                           and not any(u<d<=s0 for d in w)for s0 in range(u+2,min(10,r)+1)):
                        yield w,u+1


def rate(e,k,n,up):
    if e==0:return Fraction(0)
    if not n or (n==1 and up):return Fraction(205+49*k)
    if n==1:return max(Fraction(325+49*k),Fraction((205+49*k)*1201,1000))
    if n==2 and up:return Fraction(325+49*k)
    return Fraction(325+40*k)*Fraction(1201,1000)**((e-1)//12)


@memo(None)
def step87(e,k,n,up):
    v=rate(e,k,n,up)
    if not e:return 0
    q=v*Fraction(16667,10**6)+Fraction(1,10**5)
    size1=1+q.numerator//q.denominator
    dt=Fraction(cert_dt)
    need(Fraction(f32(f32(v)*dt))+Fraction(1,2**17)<=size1,'round')
    return size1


def book(s,w,src,relax=False):
    _,j,i,p,r,a,c,day,K,mode,H,D=s
    # Do not advance a, tighten the pillar toll, or assume high steps
    # take place simultaneously. Each actual launch removes a height step.
    upper=lower5.cash(i)+lower5.finger(j,i,p,88-j)+TARGET-lower5.due(i,r,c+1,88-j)
    for d in range(1,c+1):
        if d in w:continue
        if d==1 and p==0 and not relax:upper+=2001
        elif d==src:upper+=4001
        else:upper+=max(4001,lower5.curve(i,d,r))
    y=min(upper,H)
    if y<TARGET:return [0,TARGET-y]
    slots=lower5.available(p,r,c,None)
    slots=[d for d in slots if d not in w]
    need(src is None or src<=9,'jump slot')
    amounts=sorted(min(lower5.curve(i,d,r),4001)-2001 for d in slots)
    def width(m):
        gross=0
        for d in range(a,c+1):
            if d in w or d==src:continue
            free=sum(1 for l in range(1,min(d,10)+1)if l>=14-p and l not in w)
            paid=min(m,sum(h<=d for h in slots))
            n=sum(u<=d for u in w)
            u=step87(p+d-1,free+paid,n,src is not None and src==w[0]+1)
            if d<=r and (mode=='old'or d>=10):u=min(u,5)
            gross+=u
        return gross
    limit=min(K,len(amounts))
    if width(limit)<D:return [1,D-width(limit)]
    m=next(z for z in range(limit+1)if width(z)>=D)
    return [2,TARGET+sum(amounts[:m])-y]


def trial(left):
    entries=[];res=[];loose=[];ctr=Counter();extrema={}
    for s in left:
        L=list(lists(s))
        need(L and sorted(L)==sorted(order(s)),'calendar pair')
        for w,u in L:
            r=book(s,w,u)
            ctr[r[0]]+=1
            extrema[r[0]]=min(r[1],extrema.get(r[0],10**6))
            if r[1]<=0:res.append([s,w,u,r])
            if book(s,w,u,True)[1]<=0:loose.append([s,w,u])
            entries.append([w,u,r])
        need(all(quote(s,w,u)is None for w,u in L),'auxiliary calendar')
    return dict(checked=len(entries),signature=sha(json.dumps(entries)),counts=[ctr[k]for k in range(3)],
          margins=[extrema.get(k)for k in range(3)],unresolved=res,withoutHop=loose)


def check():
    doc=certificate('stair5')
    x=front()
    y=trial(x['left'])
    fresh=json.loads(json.dumps([x,y]))
    need(fresh==[doc['profiles'],doc['orders']], 'stair prices')
    return sum(x['counts']), len(x['left']), y['checked'], y['margins']
