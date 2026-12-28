# stair5 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Stair.lean](Stair.lean)

- [balances.py](#src-balances-py)
- [columns.py](#src-columns-py)
- [flight87.py](#src-flight87-py)
- [stair_kernel.py](#src-stair-kernel-py)
- [verify_stair.py](#src-verify-stair-py)

<a id="src-balances-py"></a>
## balances.py

[回到本节](README.md)

~~~~~~python
from flight87 import *

def high(F,a):
    # From phase 27 onwards, an overlap caused by upwards motion
    # necessarily starts with the feet at or above the old car top.
    # Walls ending exactly at the lower edge cannot newly oppose it.
    assertY=win.lo[26]+760
    need(assertY==823 and all(win.lo[k]>=63 for k in range(26,31)),'last four')
    need(not box(1121,-851,46,27)&F,'new obstacle')
    cnt=0
    for x in range(1125,1164):
        for g in range(assertY,841):
            for h in (6,11):
                if box(x-4,-g-h,8,h)&F:continue
                need(not box(x-4,-840-h,8,h+840-g)&F,'late collision')
                cnt+=1
    v=[]
    for j in range(21,65):
        for i in range(1,min(31,j-19)):
            y=win.base(i)+tail(i,1,88-j,27)
            need(y==lower5.cash(i)+TARGET-lower5.due(i,27,1,88-j),'bare')
            v.append([y-(5000 if i>=27 else 0),j,i,y])
    need(max(v)[0]==1018282 and max(x[-1]for x in v)==1020013,'bare bound')
    front=max([motor(j,i,p,65-j)+sky(i,65-j,27),j,i,p]for j,i,p in families5(87))
    need(front==[981735,39,19,1]and a['cliffs']['last'][0]+17+25*5<1019,'horizon')
    for end,cap in ((57,947000),(59,957000)):
        need(max(motor(j,i,p,end-j+1)+sky(i,end-j+1,27)for j,i,p in families5(87)if j<=end)==cap,'unchanged')
    tab=pages()[1]
    need(tab['t']==34 and min(tab['rates'])>=inc(160) and a['cold']['east']==1277 and 87-54+1==34,
         'no lift')
    return dict(pairs=cnt,late=win.norm(v),high=front,old=max(x[-1]for x in v))

def slip(F,roll):
    need(roll==slips(carCorners(F)) and roll['first']==47,'same slide')
    for i,y,g,x,h,v,z in roll['steps']:
        need(x+z==1164 and y==g and v==-1 and
            not box(x-4,-g-h,8+z,h)&F and not box(1160,-g-h+1,8,h)&F,'clear slide')
    # If the sliding dash starts on day a, pre-existing hot sources
    # were acquired at or before a-1. Allow their effects beginning
    # already on a+11 (age >=12), until age 17. A fresh WB requires
    # a fresh F0, only one possible while the old lift survives.
    waves=[win.slope(290-14*max(0,d-14))-4001 for d in range(18)]
    oldmax=sum(waves[12:]);newmax=sum(waves)
    empty=840000+40*4001+oldmax
    hot=840000+39*4001+oldmax+newmax
    need((oldmax,newmax,hot)==(4997,16985,1018021)and max(empty,hot)<TARGET,'heat budget')
    need(win.slope(290-14*4)<=4001 and 87-47==40,'last premium')
    # Also enumerate every timing of the old request and the latest
    # thermal acquisitions assuming a movable zero at the launch.
    trial=[]
    for a in range(-10,0):
        for v in [None]+list(range(a-17,a)):
            for u in [None]+list(range(1,8)):
                if u and u<a+12:continue
                for src in ([None]if not u else range(u+2,10)):
                    t=840000
                    for d in range(1,41):
                        if d==u:continue
                        b=0
                        if v is not None and d>=a+11 and d-v<18:b=waves[d-v]
                        if src is not None and 0<=d-src<18:b=max(b,waves[d-src])
                        t+=4001+b
                    trial.append([t,a,v or -99,u or 0,src or 0])
    need(max(trial)[0]<=hot and hot+1000>=TARGET,'exact end')
    return dict(waves=waves,old=oldmax,fresh=newmax,free=empty,hot=hot,dates=win.norm(trial))

def lastspring(e,b):
    need(e['extra']==15 and b['lag']==12 and b['first'][0]==50,'rack spring')
    rows=[];audit=[]
    for j,i,p in families5(87):
        if j>57:continue
        a=earliest(j,i,p,88-j,27)
        for d in range(1,59-j):
            if a>d or motor(j,i,p,d)+sky(i,d,27)<886000:continue
            D=123+(6 if a>1 else 0)
            h=win.span(p+a-1,d-a+1)
            if h<D:continue
            rows.append([j+d-1,j,i,p,d,a,h-D])
            if j+d-1>50:continue
            need(p+d-1==21 and p+a-1<=8 and D==129,'pulse band')
            offers=[]
            for w in shots(p,d):
                x=sum(step87(l+p-1,max(0,l+p-13),sum(u<=l for u in w),False)
                      for l in range(a,d+1) if l not in w)
                need(x<D,'extra column')
                offers.append([x,list(w)])
            audit.append([rows[-1],len(offers),max(offers)])
    need(len(rows)==2519 and len(audit)==7 and min(t[0]for t in rows)==50 and
         max(q[2][0]for q in audit)==127 and min(t[4]for t in rows)>=12,'first spring')
    early=bounce()['noGrip']
    need(early['first'][0]==52 and early['lag'][:2]==[57,8] and 51+37==88,'late spring')
    # No fresh WB after a spring. After 18 further moves even a
    # residual ordinary lift jump is <=185; no second spring here.
    need(8+3>10 and 235-14*4<=185 and win.slope(185)==3168,'spring heat')
    costs=[]
    for n in range(31):
        for u in range(n+1):
            cold=max(0,n-18-u*11)
            need(cold<=n-u,'charged reads')
            costs.append([903000+(n-u-cold)*4001+cold*3168,n,u,cold])
    need(max(costs)[0]<TARGET,'after old lift')
    return dict(early=audit,late=win.norm(costs),remaining=len(rows)-len(audit))

def alternatives(a):
    # First five updates allow at most 52 pixels; trigger on 6,
    # motor ticks start on 14. No minimum age between spring events used.
    need(a['reset']['bounds']==[0,8,17,27,38,52,67]and 52<68,'sensor')
    v=[]
    for j in range(14,62):
        for i in range(1,min(j-12,31)):
            reach=max(win.hi[min(30,j-1,s+13)]-win.lo[s]for s in range(max(i-2,0),i+1))
            v.append([(766+win.hi[i]+reach+17)*1000+sky(i,62-j,27),j,i])
    still=778000+max(4001*60,3168*61)
    need(max(v)[0]==1017008 and still==1018060 and 26+62+40==128,'reset')
    need(a['detour']==circles() and 903+9*5+5<1019 and win.hi[:3]==[0,0,0] and
         3*40+10-2==128 and min(a['detour']['price'][1:])>128,'via')
    return dict(motion=win.norm(v),stationary=still,terms=[128,128])
if __name__=='__main__':
    a=read(Q5/'certificate.json');r=read(R5/'certificate.json');f=atlas()[3]
    print(high(f,a));print(slip(f,a['terrain']['car']));print(lastspring(geometryEast(f),r['other']['spring']));print(alternatives(a))
~~~~~~

<a id="src-columns-py"></a>
## columns.py

[回到本节](README.md)

~~~~~~python
"""Post-Rack5 experiment. Not a certificate. Price every actual F0 from q
up to c, the frame of pure-U direction, and the 1221 pillar."""
from pathlib import Path
import sys,itertools
D5=Path(__file__).resolve().parent
sys.path.insert(0,str(D5.parent/'rack5'))
from hoist import *
def cases(n=87):
    z=sweep(n)
    out=[]
    for s in z['unresolved']:
        _,j,i,p,r,a,c,day,k,kind,H,D=s
        m=max(advance([inc(min(speed(i,d),290 if d<=r else 240))for d in range(c,n+2-j)])[-1])
        if m>=1018500:out.append(s)
    return out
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
def go(n=87):
    rows=cases(n);out=[];total=0
    for s in rows:
        good=[]
        for w,u in order(s):
            total+=1
            z=quote(s,w,u,n)
            if z is not None:good.append(z)
        if good:out.append([s,good])
    print(n,len(rows),total,len(out),sum(len(t)for _,t in out),Counter(x[9]for x,_ in out))
    for ty in sorted(set(x[9]for x,_ in out)):
        print(ty,max((y[6],x,y)for x,t in out if x[9]==ty for y in t))
    return out
if __name__=='__main__':go()
~~~~~~

<a id="src-flight87-py"></a>
## flight87.py

[回到本节](README.md)

~~~~~~python
"""Cover all first-filter keys by upward profiles or charged horizontal orders.
The proof replay enumerates shot positions and tests widths independently
of the exploratory columns.quote(), including the omitted-pillar variant."""
from columns import *
import rack_kernel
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

# Derive all lists of F0 dates by selecting 0..3 dates, then the F0
# responsible for the last hot move, and then the actual WB date.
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
    need(Fraction(co5.portals.f32(co5.portals.f32(v)*dt))+Fraction(1,2**17)<=size1,'round')
    return size1
cert_dt=cert('switchback')['physics']['dt']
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
if __name__=='__main__':
    a=front()
    print(a['counts'],max(s['best']for s in a['pages']))
    t=trial(a['left']);print(t['counts'],t['margins'],len(t['unresolved']),t['unresolved'][:1],len(t['withoutHop']))
~~~~~~

<a id="src-stair-kernel-py"></a>
## stair_kernel.py

[回到本节](README.md)

~~~~~~python
from flight87 import *
import re
def source(q):
    s,names=rack_kernel.source(q['pages'])
    for old,new in [('87+40','88+40'),('26+61+40','26+62+40'),('127 ≤ t','128 ≤ t'),
                    ('2063 ≤','2064 ≤'),('2144 ≤','2145 ≤')]:
        need(s.count(old)==1,old)
        s=s.replace(old,new)
    p=s.split('#print axioms')[0].replace('namespace Rack','namespace Stair')
    p+="""
theorem seriesCheck : 840000 + 39*4001 + (4*999+734+267) +
    (16*999+734+267) < 1019000 := by decide

theorem finalSpring (u c n : Nat) (bu : n ≤ 30) (cap : c+18+11*u ≥ n)
    (actual : c+u ≤ n) :
    903000 + (n-c-u)*4001 + c*3168 < 1019000 := by omega

theorem widthTax (h adv k : Nat) (need : 1019000+2000*k ≤ adv)
    (enough : adv ≤ h) : 2000*k ≤ h-1019000 := by omega
"""
    names=re.findall(r'^theorem (\w+)',p,re.M)
    return p+'\n'.join(['#print axioms '+k for k in names]+['end Stair','']),names
def kernel(q,write=False):
    f=D5/'Stair.lean'
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    s,names=source(q)
    if write:f.write_bytes(s.encode())
    need(f.read_bytes()==s.encode() and len(names)==35,'proof')
    x=subprocess.run([exe,'-DwarningAsError=true','-j3',f],capture_output=True,encoding='utf8',timeout=415)
    lines=x.stdout.strip().splitlines()
    if x.returncode or x.stderr or len(names)!=len(lines):
        print(x.stdout[:980],x.stderr[:355]);raise ValueError('Lean')
    n=0
    for key,line in zip(names,lines,strict=True):
        need(line.startswith("'Stair."+key+"'")and 'sorryAx'not in line and 'ofReduceBool'not in line,'declaration')
        if key.endswith('Check'):
            need('does not depend on any axioms'in line,'no axiom')
            n+=1
    need(n==14,'proofs')
    return dict(src=sh(f),bin=sh(exe),checks=n,log=lines)
if __name__=='__main__':
    q=front();g=kernel(q,'--write'in sys.argv)
    print(g['checks'],g['src'])
~~~~~~

<a id="src-verify-stair-py"></a>
## verify_stair.py

[回到本节](README.md)

~~~~~~python
"""Read-only by default. The previous 86-body price is an ancestor;
the 87-body normal, rebuild and detour alternatives all need new checks."""
import copy
from balances import *
import verify_rack,stair_kernel
def chain(live):
    f=R5/'certificate.json'
    need(sh(f)=='a349f0d33c2a8287587e7c41b339c0476a529fea3cf5a934f334fa9582368e92','Rack')
    r=read(f)
    need(all(sh(R5/k)==v for k,v in r['files'].items()),'files')
    if live:need(json.loads(json.dumps(verify_rack.verify(False,True)))==r,'parent replay')
    a,par=verify_rack.pinned(False)
    need(par==r['parents'] and r['bill']['lower']==2063 and r['bill']['terms5']==[127]*3,'prior')
    need(geometryEast(atlas()[3])==r['terrain'] and pages()==r['main']['pages'],'door cuts')
    film=read(R5/'film.json')
    need(film['file']==sh(R5/'doorfilm.py')and film['rack']==sh(f) and
         [film['total'],film['shelf']['steps']]==[742,140],'film')
    return a,r,{**par,'rack5':sh(f)}
def references():
    p=co5.rails.KB
    lists=[
     ('Player',['private int NormalUpdate()','if (Speed.Y >= 0f && Math.Sign(Speed.X) != 0 - Facing)',
       'private void ClimbBegin()', 'Speed.X = 0f;', 'Speed.Y *= 0.2f;', 'private int ClimbUpdate()',
       'WallBooster wallBooster = WallBoosterCheck();','num = -45f;', 'else if (SlipCheck())','ClimbHop();',
       'private void ClimbHop()', 'Speed.Y = Math.Min(Speed.Y, -120f);']),
     ('Player',['public void Rebound(', 'varJumpSpeed = Speed.Y;', 'StateMachine.State = 0;',
       'private void OnCollideV','if (Speed.Y > 0f)','&& !dashStartedOnGround)',
       'if (Speed.X >= -0.01f)','if (!OnGround(Position + new Vector2(i, 0f)))','MoveHExact(i);','MoveVExact(1);']),
     ('Player',['private int DashUpdate()', 'SuperJump();','SuperWallJump(-1);','ClimbJump();','WallJump(-1);',
       'return 2;', 'private IEnumerator DashCoroutine()', 'yield return 0.15f;','StateMachine.State = 0;']),
     ('Solid',['public override void MoveVExact','GetRiders();','float top = Top;', 'Y += move;',
       'CollideCheck(entity, Position)', 'entity.MoveVExact(moveV, entity.SquishCallback, this);',
       'else if (riders.Contains(entity))','entity.MoveVExact(move);'])]
    rows=[]
    for k,words in lists:
        f=p/(k+'.cs')
        rows.append([k,sh(f),old.parent.hem.terms3.pl.order(f.read_text(encoding='utf-8-sig'),words)])
    return rows

def aggregate(r,b,q,m):
    need(len(q['left'])==101 and sum(q['counts'])==4535 and len(q['pages'])==13 and
         all(max(map(max,t['front']))<1018500 and min(t['back'][0])>899000 for t in q['pages']),'east')
    need(m['checked']==3514 and m['counts']==[1207,2272,35]and m['margins']==[253,1,949]and
         len(m['withoutHop'])==15 and not m['unresolved'],'joint')
    need(b['noGrip']['late'][1][0]<TARGET<=b['noGrip']['old'] and b['ride']['hot']<TARGET and
         b['ride']['free']<TARGET and b['ride']['dates'][1][0]<TARGET,'motor')
    need(b['spring']['late'][1][0]<TARGET and len(b['spring']['early'])==7 and
         all(row[1]==67 and row[2][0]<129 for row in b['spring']['early']),'bounce')
    need(b['rebuild']['motion'][1][0]<TARGET and b['rebuild']['stationary']<TARGET and
         b['rebuild']['terms']==[128,128],'alternatives')
    z=r['bill'].copy()
    terms=[88+40]+b['rebuild']['terms']
    z['terms5']=terms
    z['first6']=535+min(terms);z['first9']=z['first6']+z['mid']
    z['fork']=[z['first9']+x for x in z['segment']]
    z['lower']=z['first9']+min(z['after9']);z['west']=z['first9']+z['after9'][1]
    z.update(ms=z['lower']*17,westMs=z['west']*17,gap=2887-z['lower'])
    need([z[k]for k in ('first6','first9','lower','west','ms','westMs','gap','optimal')]==
         [663,1354,2064,2145,35088,36465,823,False],'global')
    return z
def bad(r,b,q,m,F,a):
    out={}
    def reject(name,msg,fn):
        try:fn()
        except ValueError as e:
            need(str(e)==msg,(name,e))
            out[name]=msg;return
        raise ValueError('missed '+name)
    for i,page in enumerate(q['pages']):
        x=copy.deepcopy(q)
        x['pages'][i]['back'][0][0]=899000
        reject('rate '+str(i),'east',lambda:aggregate(r,b,x,m))
    reject('old charge','joint',lambda:aggregate(r,b,q,{**m,'unresolved':m['withoutHop']}))
    x=copy.deepcopy(b);x['noGrip']['late'][1][0]=x['noGrip']['old']
    reject('free squish','motor',lambda:aggregate(r,x,q,m))
    x=copy.deepcopy(b);x['ride']['hot']+=1000
    reject('miss down step','motor',lambda:aggregate(r,x,q,m))
    x=copy.deepcopy(b);x['spring']['early'][0][2][0]=129
    reject('free launch','bounce',lambda:aggregate(r,x,q,m))
    x=copy.deepcopy(b);x['rebuild']['terms'][0]=127
    reject('prior fee','alternatives',lambda:aggregate(r,x,q,m))
    reject('high tile','new obstacle',lambda:high(F|{(143,-106)},a))
    return out
def verify(write=False,live=False):
    a,r,parents=chain(live)
    F=atlas()[3];sources=references()
    b=dict(noGrip=high(F,a),ride=slip(F,a['terrain']['car']),spring=lastspring(r['terrain'],r['other']['spring']),
           rebuild=alternatives(a))
    q=front();m=trial(q['left'])
    z=aggregate(r,b,q,m);neg=bad(r,b,q,m,F,a);sec=old.security(z)
    f=ROOT/'fork1/race_resume/result.json';u=read(f)
    need(sh(f)==sec['official']and u['recorded_from_start']and u['completed']and u['valid']
         and [u[k]for k in ('slot','map','side','paid_game_ticks','native_ticks_100ns')]==
         [14,'Celeste/1-ForsakenCity','A',2887,2887*170000],'incumbent')
    print('staircase',sum(q['counts']),len(q['left']),m['counts'],len(neg),flush=True)
    h=stair_kernel.kernel(q,write)
    names=['columns.py','flight87.py','balances.py','stair_kernel.py','Stair.lean','verify_stair.py']
    return dict(parents=parents,files={s:sh(D5/s)for s in names},sources=sources,side=b,profiles=q,orders=m,
                tests=neg,logic=h,security=sec,bill=z,liveGameAdvanced=False)
if __name__=='__main__':
    mk='--write'in sys.argv
    z=verify(mk,'--full'in sys.argv)
    f=D5/'certificate.json';data=(json.dumps(z,ensure_ascii=False,indent=1)+'\n').encode()
    if mk:f.write_bytes(data)
    need(f.read_bytes()==data,'certificate')
    print('verified',z['bill']['ms'],z['bill']['westMs'],sh(f))
~~~~~~
