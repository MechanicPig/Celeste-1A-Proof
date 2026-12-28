"""Gable, narrow entrance. Same dynamics, two different sweeps.

X in [0,24] after translating the shaft, no drift in X. Pairs of directed
bounds are in units of 1/60 speed and 1/3600 position. Do not replace
the infinity symbol by an actual speed. Only use the six-read result
on the no-vertical-attack branch. See derivations/gable4/MOVING.md.
"""
import collections
import json
from .store import require as need, sha


Q=3600;I=10**10
def coin(f,v,side):
    if abs(v)==I:return v
    d=90*side*60
    rate=260 if side*v>5400 else 650
    if v<=d: return min(d,v+rate+f)
    return max(d,v-rate+f)
def uadd(n,x):return n if abs(n)==I else n+x
def load0(width,near=3,imp=None):
    for x in range(width+1):
        for r in (0,1,-1,2,-2):
            for h in (0,1,-1):
                for d in (0,1,-1):
                    if d and ((x if d==-1 else width-x)>near):continue
                    for a in (range(1,5)if d else[0]):
                        yield (x,r,h,d,a,0,0,0,0,(I if imp is None else imp*60)if d else 0)
def banks(v,w):
    x,r,h,d,a,l,u,p,f,e=v
    lo,up,nr=l,u,r
    wall=x==w if d==1 else x==0
    if not d:yield (nr,h,0,0,lo,up,0)
    if d:
        neg,hi=(lo,up)if d>0 else(-up,-lo)
        if neg<0:
            y,z=neg,min(hi,0)
            yield (nr,h,0,0,y if d>0 else -z,z if d>0 else -y,0)
        if hi>=0:
            if not wall:
                yield (nr,h,0,0,0 if d>0 else -e,e if d>0 else 0,0)
            else:
                y,z=max(0,neg),hi
                yield (nr,h,d if a>1 else 0,a-1,y if d>0 else -z,z if d>0 else -y,e if a>1 else 0)
def press(x,w,u):
    r,h,d,a,l,b,e=u
    if min(h*l,h*b)<0:yield r,0,d,a,l,b,e
    if not h or (x==w if h>0 else x==0):
        yield r,h,d,a,l,b,e
    elif max(h*l,h*b)>=0:yield r,0,d,a,6000*h,6000*h,e
def control(r,l,b,x,w):
    for m in (-1,0,1):
        p=coin(-1,l,m);q=coin(1,b,m)
        # The stored moveX used by the next refund check is this m.
        # -2/+2 are a possible refund at the following tick, no new timer.
        yield 2*r if r==m else r,p,q
        if m and (x if m<0 else w-x)<=2:
            yield 0,uadd(p,2400*m-1),uadd(q,2400*m+1)
        if not m:
            for g in (-1,1):
                if (x if g<0 else w-x)<=2:
                    yield -g,p,q
                    yield 0,-g*7800,-g*7800
def edges(v,w):
    x,r,h,d,a,l,b,p,f,e=v
    for j in banks(v,w):
        for nr,nh,nd,na,lo,up,amount in press(x,w,j):
            for r1,z,k in control(nr,lo,up,x,w):
                vmin=max(-w-2,(p+z-5+1800)//Q)
                vmax=min(w+2,(f+k+5+1800)//Q)
                if vmin < -x and z<0:
                    yield (0,r1,nh,nd or -1,na or 4,0,0,0,0,amount if nd else -z)
                if vmax > w-x and k>0:
                    yield (w,r1,nh,nd or 1,na or 4,0,0,0,0,amount if nd else k)
                for dx in range(max(vmin,-x),min(vmax,w-x)+1):
                    m=Q*dx
                    rlo=max(-1800,p+z-m-5);rhi=min(1800,f+k-m+5)
                    vlow=max(z,m-1800-f-5);vhi=min(k,m+1800-p+5)
                    if rhi>=rlo and vhi>=vlow:
                        yield (x+dx,r1,nh,nd,na,vlow,vhi,rlo,rhi,amount)
def expand(v,w):
    x,r,h,d,a,l,b,p,f,e=v
    if r in (-2,2):
        # Either take the still-live payment with the already chosen direction
        # before the wall check, or let it expire.
        for c in (0,r//2*7800):
            yield from edges((x,0,h,d,a,c if c else l,c if c else b,p,f,e),w)
    else:
        # No matching previous movement: keep only the unpaid branch.
        yield from edges(v,w)
def key(v,res):
    x,r,h,d,a,l,b,p,f,e=v
    return x,r,h,d,a,(l>0)-(b<0),l//900,b//900, p//res,f//res
def flatten(s,res):
    m={}
    for v in s:
        g=key(v,res)
        if g in m:
            p=m[g]
            m[g]=p[:5]+(min(v[5],p[5]),max(v[6],p[6]),min(v[7],p[7]),max(v[8],p[8]),max(v[9],p[9]))
        else:m[g]=v
    return sorted(m.values())


B=10**10
def receipts(w,near=3):
    q=sorted(load0(w,near))
    yield q
    for _ in range(6):
        q=flatten((y for v in q for y in expand(v,w)),3600)
        yield q
def controlsG(x,v1,v2,refund,width):
    def delta(s,d,j):
        if abs(s)>=B:return s
        dest=5400*d
        u=260 if d and d*s>5400 else 650
        return min(max(dest,s-u+j),s+u+j)
    for d in (1,0,-1):
        l=delta(v1,d,-1);h=delta(v2,d,1)
        yield l,h,refund+int(d==refund)*refund
    for side,dist in ((1,width-x),(-1,x)):
        if dist>2:continue
        yield -7800*side,-7800*side,0
        yield delta(v1,0,-1),delta(v2,0,1),-side
        lo=delta(v1,side,-1);hi=delta(v2,side,1)
        yield max(-B,lo+2400*side-1)if lo!=-B else -B,min(B,hi+2400*side+1)if hi!=B else B,0
def auditS(first,nexts,width,idx):
    # Weighted by number of actual address probes, not the source proposals.
    old=collections.defaultdict(list)
    for row in nexts:
        old[row[:5]].append(row[5:])
    def enclosed(x,r,h,d,n,l,u,p,f,v):
        for z,t,a,b,e in old[(x,r,h,d,n)]:
            if z<=l and t>=u and a<=p and b>=f and v<=e:return True
        raise ValueError(('shaft omission',idx,x,r,h,d,n,l,u,p,f,v))
    n=0
    for x,r,h,d,life,l,u,a,b,e in reversed(first):
        need((d!=0)==(life>0) and 0<=life<=4 and -1800<=a<=b<=1800 and l<=u
             and (not life or e>=0),'entry')
        choices=[]
        if abs(r)==2:choices.extend([(l,u,0),(3900*r,3900*r,0)])
        else:choices.append((l,u,r))
        for low,high,left in choices:
            # Bypass negative wall balances on the opposing half even
            # when there is no representable smallest negative speed.
            cases=[]
            if not life:cases.append((low,high,0,0,0))
            else:
                if d>0 and low<0:cases.append((low,min(0,high),0,0,0))
                if d<0 and high>0:cases.append((max(0,low),high,0,0,0))
                if (high>=0 if d==1 else low<=0):
                    if (x==0 if d==-1 else x==width):
                        i=max(0,low)if d>0 else low
                        j=min(0,high)if d<0 else high
                        cases.append((i,j,0 if life==1 else d,life-1,0 if life==1 else e))
                    else:cases.append((-e if d==-1 else 0,e if d==1 else 0,0,0,0))
            for i,j,side,clock,value in cases:
                possible=[]
                if h==0:possible.append((i,j,0))
                elif min(h*i,h*j)<0:
                    if h<0:possible.append((max(0,i),j,0))
                    else:possible.append((i,min(0,j),0))
                if h and max(h*i,h*j)>=0:
                    if (x==width if h==1 else x==0):
                        possible.append((max(i,0) if h==1 else i,min(j,0)if h<0 else j,h))
                    else:possible.append((6000*h,6000*h,0))
                for i0,j0,hop in possible:
                    for lo,hi,token in controlsG(x,i0,j0,left,width):
                        # Strict errors < 5: integer feasibility via open ends.
                        if lo<0 and a+lo-5 < -x*3600-1800:
                            n+=enclosed(0,token,hop,side or -1,clock or 4,0,0,0,0,value if side else -lo)
                        if hi>0 and b+hi+5 > (width-x)*3600+1800:
                            n+=enclosed(width,token,hop,side or 1,clock or 4,0,0,0,0,value if side else hi)
                        for destination in range(width,-1,-1):
                            center=(destination-x)*3600
                            if a+lo-5>=center+1800 or b+hi+5<=center-1800:continue
                            n+=enclosed(destination,token,hop,side,clock,max(lo,center-b-1805),min(hi,center-a+1805),
                                       max(a+lo-center-5,-1800),min(b+hi-center+5,1800),value)
    return n
def shaftG(width=24):
    q=list(receipts(width))
    label=[]
    need(len(q[0])==15*(width+1+32),'roots')
    for k,z in enumerate(q):
        n=auditS(q[k-1],z,width,k)if k else 0
        label.append([len(z),n,sha(json.dumps(z).encode()),max(j[6]for j in z),max(j[9]for j in z)])
    for x,r,h,d,a,l,u,p,f,e in q[6]:
        need(-9942<=l<=u<=9942 and e<=12084 and
            (x==0 or l>=-7800)and(x==width or u<=7800)and
            (d==0 or x in ((width,width-2)if d==1 else(0,2))),'final shaft cut')
    return label
