# flywheel · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

- [base.py](#src-base-py)
- [foot.py](#src-foot-py)
- [masks.py](#src-masks-py)
- [power.py](#src-power-py)
- [seats.py](#src-seats-py)
- [shifts.py](#src-shifts-py)
- [sites.py](#src-sites-py)

<a id="src-base-py"></a>
## base.py

[回到本节](README.md)

~~~~~~python
"""Offline numeric preconditions: search for an outward invariant, not a route."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter,defaultdict,deque
from functools import cache
from itertools import product
import sys,re,math,json
D=Path(__file__).resolve().parent;P=D.parent;R=P.parent
sys.path.insert(0,str(P/'sieve'))
import socketcut as pri
from socketcut import atlas,read,cert,sh,need,KB,dt,box,waits,f32
def save(n,d,write=False):
    p=D/(n+'.json')
    data=(json.dumps(d,indent=1,ensure_ascii=False)+'\n').encode()
    if write:p.write_bytes(data)
    need(p.read_bytes()==data,n)
M,r,a,F=atlas()
def rect(p):return (p['x'],p['y'],p['width'],p['height'])
def rooms():
    for k,w in r.items():
        yield k,w,[p for p in w['entities']if p['type']in ('spring','zipMover','fallingBlock','crumbleBlock','dashBlock')]
if __name__=='__main__':
    for k,w,z in rooms():
        if z:print(k,*rect(w),' '.join(f"{p['type'][:3]}({p['x']},{p['y']};{p.get('width',0)},{p.get('height',0)};{p.get('nodes',[])})" for p in z))
~~~~~~

<a id="src-foot-py"></a>
## foot.py

[回到本节](README.md)

~~~~~~python
from sites import *
def supports(k,stat):
    z=r[k]
    l,t,w,h=rect(z)
    tile=set()
    for y in range(t+8,t+h,8):
        for x in range(l+4,l+w-3):
            if not rock(x,y) and rock(x,y+1):tile.add((x,y))
    sl=[p for p in z['entities']if p['type']in ('jumpThru','dashBlock','crumbleBlock')]
    for p in sl:
        y=p['y']
        for x in range(p['x']-3,p['x']+p['width']+4):
            if not rock(x,y):tile.add((x,y))
    return tile
def runs(S):
    return ','.join(str(i)if i==j else f'{i}-{j}'for i,j in zip(sorted(i for i in S if i-1 not in S),sorted(j for j in S if j+1 not in S)))
if __name__=='__main__':
    for k,w,z in rooms():
        for p in z:
            if p['type']not in ('zipMover','fallingBlock'):continue
            x,y,u,v=rect(p);r1,s=p.get('nodes',[(x,w['y']+w['height'])])[0]
            if p['type']=='fallingBlock':
                s=y
                while s<w['y']+w['height']and not box(x,s+v,u,1)&F:s+=1
            xx=range(min(x,r1),max(x,r1)+1)
            L=supports(k,False)
            out=[]
            for d in (-1,1):
                vals=set(a-4 if d==1 else a+u+4 for a in xx)
                q={(a,b)for a,b in L if a in vals and b>=min(y,s)-9 and b<=max(y,s)+v+14}
                row=' '.join(str(b)+':'+runs({a for a,j in q if j==b})for b in sorted(set(j for _,j in q)))
                out.append(row if row else '_')
            print(k,(x,y),r1,s,out)
~~~~~~

<a id="src-masks-py"></a>
## masks.py

[回到本节](README.md)

~~~~~~python
"""Geometry diagnostics. Optional pieces charged by screen and source."""
from seats import *
def live(k,y,x):
    # Could a player act here? Top or bottom: require stay or transfer;
    # forbid only an unsourced, already departed, position.
    l,t,w,h=rect(r[k])
    if y-6>=t and y<t+h:return True
    # at the portal both standing and ducked before action
    if y<t-18 or y>t+h+15:return False
    if y<t+3 and any(a['x']<=x<a['x']+a['width'] and a['y']<=y-17.5<=y-15<a['y']+a['height']for a in r.values()):return False
    return True
def ladder(k,x,y,d):
    # Any ledge affecting the column at the aligned stop, or just above.
    z=footprint(k)
    return any(b[0]-3<=x<=b[0]+b[2]+3 and y-16<=b[1]<y for b in z)
def spring(k,x,y):
    return any(b['type']=='spring'and abs(b['x']-x)<12 and abs(b['y']-y)<=8 for b in r[k]['entities'])
def static_hits(k,d,first=False):
    l,t,wi,h=rect(r[k]);right=l+wi
    st=list(mods(r[k]))
    roots1=feet(k) if first else roots(k,d)
    out=defaultdict(set)
    rays={}
    for x,y in sorted(roots1):
        if not live(k,y,x) or y%8:continue
        if not l+4<=x<=right-4:continue
        if(y,x)not in rays:
            j=span(x,y,d)
            for a in range(x,j+d,d):rays[y,a]=j
        u=rays[y,x]
        if u in (8000,-8000):continue
        if not l+4<=u<=right-4:
            q='transfer'if y-6>=t and y<t+h and any(a['x']<=u+8*d<a['x']+a['width']and a['y']<=y-3<a['y']+a['height']for a in r.values())else'clamp'
        elif spring(k,u,y):q='spring'
        elif ladder(k,u,y,d):q='slat'
        elif not t+3<=y<=t+h:q='out'
        else:q='static'
        out[q].add((u,y))
    return out
if __name__=='__main__':
    for k in sorted(r):
        a={d:{k1:sorted(v)for k1,v in static_hits(k,d,True).items()if k1 not in ('transfer','static')}for d in (-1,1)}
        if a[1]or a[-1]:print(k,a)
~~~~~~

<a id="src-power-py"></a>
## power.py

[回到本节](README.md)

~~~~~~python
"""Preliminary cover for axis-aligned rooms. Not yet an admissibility
certificate: uses an aligned pre-release as a necessary test for G."""
from masks import *
def valid(k,x,y):
    l,t,w,h=rect(r[k])
    return l+4<=x<=l+w-4 and live(k,y,x)
def pieces(k):
    z=list(mods(r[k]))
    horiz=[b for b in z if b[2]>b[4]]
    return z,horiz
@cache
def stops(x,y,d,h=6):
    if rock(x,y,h):return x
    A=x
    while not rock(A+d,y,h):
        A+=d
        if A not in range(-32,4232):return d*8000
    return A
def lift(k,x,y,b):
    # ridden if top at y and strictly overlapping
    l,t,w,h,u,v,_=b
    return l-3<=x<=l+w+3 and t<=y<=t+h-v
def cradle(b,x,y):
    i,j,w,h,wi,hi,k=b
    return i-4<=x<=i+w+4 and j-8<=y<=j+h+19
def last(k,d,x,y,arrival=False):
    w=r[k];l,t,wi,h=rect(w)
    if x<l+4 or x>l+wi-4 or y-3<t or y>=t+h+1:
        if (x<l+4 or x>l+wi-4)and t+6<=y<t+h and any(b['x']<=x+d*8<b['x']+b['width']and b['y']<=y-3<b['y']+b['height']for b in r.values()):
            return 'door'
        return 'endclip'
    if y%8:return 'offset'
    if spring(k,x,y):return 'spring'
    if any(b[0]-3<=x<=b[0]+b[2]+3 and b[1]+8==y for b in footprint(k)):return 'slat'
    if any(cradle(b,x,y)for b in mods(w)if b[-1]not in ('dashBlock','crumbleBlock')):return 'vehicle'
    return 'dud'
def by(k,d,fn):
    start=fn(k,d)
    z,h=pieces(k)
    records=defaultdict(set)
    for x,y in start:
        if not valid(k,x,y):continue
        u=stops(x,y,d)
        if abs(u)<5000:
            typ=last(k,d,u,y)
            records[typ].add((x,y,u))
        for b in z:
            l,t,w,h,w0,h0,n=b
            if not t<y<t+h+6:continue
            end=l-4 if d==1 else l+w+4
            for a in range(end,end+(w-w0+1)*d,d):
                if (a-x)*d>=0 and (u-a)*d>=0:
                    records[n].add((x,y,a))
    return records
def delay(k,d):
    z,hh=pieces(k)
    a=[]
    l,t,w,h=rect(r[k]);fee=feet(k)
    for x in range(l+4,l+w-3,8):
        for y in range(t-18,t+h+16):
            if rock(x,y,11) or rock(x+d,y):continue
            if not rock(x+d,y,11)and not any(touch(b,x,y,d,11)for b in z):continue
            if all((x,y+j)not in fee for j in range(0,5)):continue
            if not any((x-d*j,y)in fee for j in range(0,w)):continue
            a.append((x,y))
    return a
def candidates(k,d):
    gs=by(k,d,roots)
    v={t:q for t,q in gs.items()if t not in ('door','dud','dashBlock')}
    origin=defaultdict(set)
    for k0,p in v.items():
        for x,y,u in p:
            a,b=x*d,u*d
            origin[a,b,k0].add(y)
    return origin
if __name__=='__main__':
    for k in sorted(r):
        if pieces(k)[1]:continue
        for d in (-1,1):
            a=candidates(k,d)
            # same columns in signed space
            t=[(x*d,k0,runs(gs))for (x,y,k0),gs in a.items()if x==y]
            ends={y*d for x,y,k0 in a}
            c=delay(k,d)
            if a or c:print(k,d,len(a),'land',sorted(ends),'same',t,'V',len(c),flush=True)
~~~~~~

<a id="src-seats-py"></a>
## seats.py

[回到本节](README.md)

~~~~~~python
"""Pilot of a charge-only spatial invariant. X is represented as a signed
centre and Y as ordinary (down-positive) player foot, no trial-film source."""
from foot import *
def mods(w):
    for p in w['entities']:
        k=p['type']
        if k not in ('zipMover','crumbleBlock','fallingBlock','dashBlock'):continue
        x,y,u,h=p['x'],p['y'],p['width'],p.get('height',8)
        a,b=p.get('nodes',[(x,y)])[0]
        if k=='fallingBlock':
            while b<w['y']+w['height']+40 and not box(x,b+h,u,1)&F:b+=1
        yield [min(x,a),min(y,b),u+abs(x-a),h+abs(y-b),u,h,k]
def side(b,x,d):
    l,t,w,h,u,v,k=b
    return l-4<=x<=l+w-u-4 if d==1 else l+u+4<=x<=l+w+4
def touch(b,x,y,d,H=11):
    l,t,w,h,u,v,k=b
    return side(b,x,d)and t<y<t+h+H
def near(b,x,y,ex,ey):
    l,t,w,h,u,v,k=b
    return l-4-ex<=x<=l+w+4+ex and t-ey<=y<=t+h+11+ey
def feet(k):
    w=r[k];l,t,rw,h=rect(w)
    z=list(mods(w))
    f=supports(k,None)
    upper=t-24;lower=t+h+20
    for b in z:
        a,y,c,d,_,v,q=b
        if q in ('crumbleBlock','dashBlock'):continue
        for px in range(a-3,a+c+4):
            for py in range(y,y+d-v+1):
                if not rock(px,py):f.add((px,py))
    # Allow sites above the top unless we actually verify the portal.
    for y in range(upper//8*8,lower+8,8):
        if t+8<=y<t+h:continue
        for x in range(l+4,l+rw-3):
            if not rock(x,y)and rock(x,y+1):f.add((x,y))
    return f
def footprint(k):
    return [(v['x'],v['y'],v['width'],5)for v in r[k]['entities']if v['type']=='jumpThru']
def roots(k,d,slack=48):
    w=r[k]
    l,t,wd,h=rect(w);z=list(mods(w))
    rows=set()
    # Can there be a previous collision facing d at x?
    def prior(x,y):
        return any(touch(b,x,y,d)for b in z)or (x%8==4 and any(
           not rock(x,y,h)and rock(x+d,y,h)for h in (6,11)))
    for x,y in feet(k):
        if (x%8!=4 and not any(side(b,x,d) for b in z)):continue
        if not any(prior(x,y+j) for j in range(-slack,slack+1)):continue
        # If the wall remains immutable, the adjacent column must have
        # been empty at the sign check to start a new armed dash here.
        dy=3
        if any(near(b,x,y,0,18)for b in z if b[3]>b[5]):dy=22
        if all(rock(x+d,y+j)for j in range(-dy,dy+1)):continue
        rows.add((x,y))
    return rows
def slats(g,d):
    by=defaultdict(set)
    for x,y in g:by[y].add(x)
    return ' '.join(f'{y}:{runs(q)}'for y,q in sorted(by.items()))
if __name__=='__main__':
    for k in sorted(r):
        a,b=roots(k,1),roots(k,-1)
        print(k,*(len(set(x for x,y in m))for m in (a,b)),*(len(m)for m in(a,b)))
~~~~~~

<a id="src-shifts-py"></a>
## shifts.py

[回到本节](README.md)

~~~~~~python
"""Conservative event stamps at an aligned X. G = first multiplied diagonal,
D = held diagonal whose high horizontal speed persists *after* landing.
Input geometry uses (position y, height) for the adjacent tile, with 8-grid x.
No runtime simulation or memory."""
from power import *
import subprocess
@cache
def abscissa():
    v=json.loads(subprocess.check_output(['pwsh','-NoProfile','-File',P/'gateway/zipaudit.ps1'],text=True,encoding='utf8'))
    a,b=[[Q(s['e'])for s in v if s['s']==r]for r in (2,.5)]
    need(len(a)==31 and len(b)==121,'zip')
    return a,b
def zipcurve(s,t):
    a,b=abscissa()
    # First 7 updates: t=1...7. First movement index 9.
    p=[Q(s)]*9+[s+(t-s)*x for x in a[1:]]+[Q(t)]*31+[t+(s-t)*x for x in b[1:]]+[Q(s)]*31
    return p
@cache
def qpos(x):
    bound=Q(1,64)
    return range(math.ceil(x-bound-Q(1,2)),math.floor(x+bound+Q(1,2))+1)
def fallcurve(s,t):
    # Only applicable to a fall to a static obstacle or the void.
    speed=f32(0);y=f32(0);a=[s]*14
    for i in range(140):
        speed=min(160,f32(speed+f32(500*dt)))
        y=f32(y+f32(speed*dt))
        h=s+round(y)
        a.append(min(t,h))
        if h>=t:break
    return [Q(x)for x in a+[t]*5]
@cache
def aligned(k):
    w=r[k];l,t,wi,h=rect(w)
    return [(x,y)for x,y in feet(k)if x%8==4 and l+4<=x<=l+wi-4 and live(k,y,x)]
def cells(k):
    return [(x,y)for x,y in supports(k,False)if x%8==4]
def nearvert(b,x,y,gap=3):
    i,j,w,h,u,v,*_=b
    return i-3<=x<=i+w+3 and j-gap<=y<=j+h+11+gap
def over(b,x):
    return b[0]-3<=x<=b[0]+b[2]+3
def adj(b,x,d):
    return not over(b,x)and over(b,x+d)
def hit(b,y):
    return b[1]<y<b[1]+b[5]+6
def surf(k,x,y,z):
    if rock(x,y):return False
    return bool(rock(x,y+1) or any(over(b,x)and b[1]<=y<=b[1]+b[3]-b[5]for b in z)
               or any(p[1]==y and over(p,x)for p in footprint(k)))
def springs(k):return [(z['x'],z['y'])for z in r[k]['entities']if z['type']=='spring']
def tall(b,x,y,d):
    return adj(b,x,d)and b[1]+b[5]+6<=y<=b[1]+b[5]+10
def D_in_place(k,d,X,y,now,old,allz):
    # Prototype: G in-place at the handoff column x, only 1 variable object
    assert now[2]==now[4]
    dy=abs(now[1]-old[1])
    prob=False
    if adj(now,X,d):
        # At contact later w/ clear six early
        if now[1]<y<now[1]+now[5]+6 and not rock(X,y):
            prob=any(not rock(X+d,u) and not hit(old,u) for u in range(y-3,y+2))
    elif over(now,X):
        # old/new support or vertical shove beneath active player
        if y<now[1]-dy-6 or y>now[1]+now[5]+dy+17:return False
        if y!=now[1]and not rock(X,y+1) and not any(over(o,X)and o[1]==y for o in footprint(k)+allz):return False
        if now[1]<y<now[1]+now[5]+6:return False
        qty=dy+(5 if dy else 0)
        if rock(X+d,y) and any(not rock(X+d,u)for u in range(y-3-qty,y+2+qty)):
            prob=True
        # board alignment inward
        for o in footprint(k):
            if over(o,X)and 0<y-o[1]<=6 and rock(X+d,o[1]):prob=True
    return prob
def windows(k,d,b,debug=False):
    w=r[k];allz,_=pieces(k)
    l,t,rw,h=rect(w)
    x0,y0,w0,h0,w1,h1,kind=b
    if kind=='zipMover':
        p=next(p for p in w['entities']if p['x']==x0 and p['type']==kind)
        curve=zipcurve(p['y'],p['nodes'][0][1])
    else:
        curve=fallcurve(y0,y0+h0-h1)
    acts=[(x,y)for x,y in aligned(k)if near(b,x,y,0,15)]
    ans=defaultdict(list)
    def instant(y):return (x0,y,w1,h1,w1,h1,kind)
    for t,e0 in enumerate(curve):
        for shift in qpos(e0):
            if t==0:continue
            if shift%8==0 and all(v==shift for j in range(max(0,t-2),t)for v in qpos(curve[j])):continue
            at=instant(shift)
            for x,y in acts:
                for u in set(v for j in range(max(0,t-2),t+1)for v in qpos(curve[j])):
                    if D_in_place(k,d,x,y,at,instant(u),allz):
                        ans[x].append(t);break
    return ans
def cnt(s):
    out=[]
    for j in sorted(s):
        if not out or j>=out[-1]+12:out.append(j)
    return len(out)
if __name__=='__main__':
    for k,w,z in rooms():
        for b in mods(w):
            if b[2]!=b[4] or b[3]==b[5]:continue
            for d in [-1,1]:
                a=windows(k,d,b)
                if a:print(k,d,b[0],[(x,runs(set(i)),cnt(i))for x,i in a.items()])
~~~~~~

<a id="src-sites-py"></a>
## sites.py

[回到本节](README.md)

~~~~~~python
"""Experimental sites for a late, high, grounded launch."""
from base import *
def objs(z,choice='mid'):
    for p in z:
        if p['type']=='spring':continue
        x,y,w,h=p['x'],p['y'],p['width'],p.get('height',8)
        if p['type']=='zipMover':
            l,t=p['nodes'][0]
            if choice=='target':x,y=l,t
            if choice=='mid':
                w+=abs(l-x);h+=abs(t-y)
                x,y=min(x,l),min(y,t)
        if p['type']=='fallingBlock'and choice=='mid':h=228
        yield x,y,w,h,p['type']
def recthit(x,y,H,b):
    i,j,w,h=b[:4]
    return i<x+4 and x-4<i+w and j<y and y-H<j+h
@cache
def rock(x,y,h=6):return any((i,j)in F for i in range((x-4)//8,(x+3)//8+1)for j in range((y-h)//8,(y-1)//8+1))
def span(x,y,d,h=6):
    for j in range(x,5000 if d>0 else -800,d):
        if rock(j+d,y,h):return j
    return 8000*d
def staticmap(k,M='none'):
    w=r[k];l,t,wi,h=rect(w);a=l+wi
    b=[p for p in w['entities']if p['type']in ['zipMover','crumbleBlock','dashBlock','fallingBlock']]
    sl=[(p['x'],p['y'],p['width'],5)for p in w['entities']if p['type']=='jumpThru']
    springs=[(p['x']-8,p['y']-6,16,6)for p in w['entities']if p['type']=='spring']
    z=list(objs(b,'start')) if M!='none'else []
    def blocked(x,y,H=6):return rock(x,y,H) or any(recthit(x,y,H,v) for v in z)
    def floor(x,y):return blocked(x,y+1)or any(recthit(x,y+1,6,v) and v[1]==y for v in sl)
    rays={}
    def send(x,y,d):
        table=rays.setdefault((y,d),{})
        j=x
        while j not in table and not blocked(j+d,y) and -32<=j<=4232:
            j+=d
        hit=table.get(j,j if -32<=j<=4232 else 8000*d)
        for i in range(x,j+d,d):table[i]=hit
        return hit
    v=set()
    for y in range((t-18+7)//8*8,t+h+16,8):
        for x in range(l+4,a-3):
            if not blocked(x,y)and floor(x,y)and (y>=t+4 or not any(b['x']<=x<b['x']+b['width']and b['y']<=y-15<b['y']+b['height']for b in r.values())):
                for d in [-1,1]:
                    u=send(x,y,d)
                    if abs(u)>4600:continue
                    group='ordinary'
                    if not l+4<=u<=a-4:
                        group='transfer'if t+6<=y<t+h and any(b['x']<=u+8*d<b['x']+b['width']and b['y']<=y-3<b['y']+b['height']for b in r.values())else'clamp'
                        i=max(l+4,min(a-4,u))
                        if group=='clamp'and floor(i,y):group='bind'
                    elif y-3<t or y>t+h:group='topbot'
                    elif any(recthit(u,y,11,p)for p in sl):group='slat'
                    elif any(recthit(u,y,11,p)for p in springs):group='spring'
                    v.add((group,d,u,y))
    return v
if __name__=='__main__':
    for k in sorted(r):
        v=staticmap(k)
        w=sorted(p for p in v if p[0] not in ['ordinary','transfer'])
        if w:print(k,*w)
~~~~~~
