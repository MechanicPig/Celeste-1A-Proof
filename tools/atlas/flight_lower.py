"""Independent reverse prices, from the Pulley calculation."""
from functools import lru_cache
from math import floor
from .flight_motion import lo,hi,speed as vcaps

cache=lru_cache(None)


def cash(i):
    return ((766 if hi[i]>=35 else 761)+hi[i])*1000


@cache
def curve(i,d,r):
    v=max(160,185 if d<=14 and i>0 else 160,160+vcaps[i]-14*max(0,d-24))
    h=1000*(v//60)+min(1000,(100*(v%60)+2)//3+1)
    return h if d<=r else min(h,4001)


def finger(j,i,p,length):
    # Enumerate the two possible extra car ticks at the boundary
    # using the stored motor position s, plus the absolute phase.
    due=0
    for lag in ([0] if p==0 else range(min(2,i)+1)):
        s=i-lag
        last=min(j+min(length-1,12-p)-20,30,s+13,s+14-p,i+length)
        due=max(due,hi[last]-lo[s])
    return 1000*due


@cache
def debt(i,r,t):
    # Cost-to-go threshold at the beginning of each day, by incoming
    # cooldown. Negative allowed. Python ints. No saturating subtraction.
    rows=[[1019000]*12]
    for d in range(t,0,-1):
        p=rows[-1]
        v=curve(i,d,r)
        rows.append([p[a+1]-max(v,4001)for a in range(10)]+[p[11]-v,min(p[11]-v,p[0])])
    return [[0]]+list(reversed(rows))


@cache
def due(i,r,a,b):
    return min(debt(i,r,b)[a])if b>=a else 1019000


@cache
def fast(i,r,l):
    return sum(max(4001,curve(i,d,r)) for d in range(1,l+1))


def categories(q,p,r,c):
    out=[]
    if r==0:
        out.append(('open',int(p<2)))
        if p<2:out.append(('quiet',0))
    else:
        if q>=34 and r<=11-p:out.append(('old',0))
        if p+r-1>=3:
            out.append(('one',int(p<2)))
            if p+c-1>12:out.append(('two',int(p<2)))
        if p>=6 and p+r-1>=15:out.append(('late',1))
    return out


def available(p,r,c,omit):
    return [d for d in range(1,c+1)if d>10 and p+d-1>=13 and d>r and d!=omit]


@cache
def lens(e,used,ty):
    if e>24:return 320
    if e<=0:return 0
    u=min(used,max(e-12,0))
    rate=(325+40*u)*(1201 if e>12 else 1000)
    if ty==1:rate=(205+49*u)*1000
    if ty==2:rate=(325+49*u)*1000
    return 1+rate//60000


@cache
def cover(p,r,a,c,count,name,s):
    active=available(p,r,c,s)
    length=0;loss=321
    for d in range(a,c+1):
        if s==d:continue
        x=p+d-1
        total=min(count,sum(1 for w in active if w<=d))+max(0,p+min(d,10)-13)
        ty=0
        if name=='quiet' and d<=10 or name=='one':ty=1
        if name=='two':ty=1 if (d<s if s else x<=12)else 2
        n=lens(x,total,ty)
        if d<=r and (d>=10 or name=='old'):n=min(n,5)
        if not s and (name=='two'and a<=14-p and x>12 or name=='late'and a<=14-p and c>=8):
            loss=min(loss,n)
        length+=n
    return length-(loss if loss!=321 else 0)


def invert(p,r,a,c,kind,hole,i,height,D):
    slots=available(p,r,c,hole)
    # Solve for required additional jumps even when all dates are
    # relaxed. Separately sort their fees, independently of X timing.
    if cover(p,r,a,c,len(slots),kind,hole)<D:return 'width',D-cover(p,r,a,c,len(slots),kind,hole)
    n,m=0,len(slots)
    while n<m:
        k=(n+m)//2
        if cover(p,r,a,c,k,kind,hole)<D:n=k+1
        else:m=k
    fee=sorted(min(4001,curve(i,d,r))-2001 for d in slots)
    shortage=sum(fee[:m])-height
    return 'height',shortage


def reverse(n=85):
    offers=0;cases=0;survive=0;second=[];best={};groups={};rejected=0;kept=0;tokens=0;exc=[];last=0
    def note(label,v):
        groups[label]=groups.get(label,0)+1
        best[label]=min(v,best.get(label,v))
    for q in range(29,n-22):
        for p in range(13):
            j=q+p
            t=n-j+1
            if t<24:continue
            for i in range(3,min(j-19,31)):
                offers+=1
                base=cash(i)
                gross=base+finger(j,i,p,t)
                if gross+fast(i,27,t)<1019000:continue
                kept+=1
                for r in range(28):
                    surplus=gross+fast(i,r,10)-due(i,r,11,t)
                    if surplus<0:continue
                    admitted=False
                    for c in range(t,0,-1):
                        if min(debt(i,r,t)[c])>899000:continue
                        a=1
                        while a<=c and base+finger(j,i,p,a)+fast(i,r,a-1)<822000:a+=1
                        if a>c:break
                        if not admitted:survive+=1;admitted=True
                        day=j+c-1;last=max(last,day)
                        D=(118 if day<=57 else 113 if day<=59 else 104)
                        if a<=1:D-=10 if day<=59 else 5
                        for kind,req in categories(q,p,r,c):
                            cases+=1
                            free=surplus-4001*req
                            if free<0:rejected+=1;continue
                            label,shortage=invert(p,r,a,c,kind,0,i,free,D)
                            if shortage>0:note(label,shortage);continue
                            key=[j,i,p,r,a,c]
                            if kind!='two' or p>2 or c+p-1>24 or a>14-p:
                                exc.append(key+[kind]);continue
                            second.append(key)
                            for f0 in range(14-p,c+1):
                                tokens+=1
                                rest=(free+due(i,r,11,t)+1019000-due(i,r,11,f0-1)-due(i,r,f0+1,t))
                                if rest<0:note('F0',-rest);continue
                                k,L=invert(p,r,a,c,kind,f0,i,rest,D)
                                note('second '+k,L)
                                if L<=0:exc.append(key+[kind,f0,L])
    return dict(offers=offers,kept=kept,dates=survive,latest=last,cases=cases,dead=rejected,
        second=sorted(second),remainders=tokens,nearest=best,groups=groups,unresolved=exc)
