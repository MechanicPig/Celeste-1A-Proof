# lock12 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Lock12.lean](Lock12.lean)

- [build12.py](#src-build12-py)
- [bundle9.py](#src-bundle9-py)
- [cliff.py](#src-cliff-py)
- [curve9.py](#src-curve9-py)
- [Cuts.lean](#src-cuts-lean)
- [door12.py](#src-door12-py)
- [gorge.cpp](#src-gorge-cpp)
- [gorge.py](#src-gorge-py)
- [junction.py](#src-junction-py)
- [law.py](#src-law-py)
- [notch.py](#src-notch-py)
- [recert9.py](#src-recert9-py)
- [touch.py](#src-touch-py)
- [verify_lock.py](#src-verify-lock-py)

<a id="src-build12-py"></a>
## build12.py

[回到本节](README.md)

~~~~~~python
from gorge import *
import argparse
jobs={'east':'A,59,393248','shaft':'S,59,393248','wild':'W,46,393248','fresh':'R,43,393248',
      'refined':'A,59,262176','refinedS':'S,59,262176'}
def file(k):return D12/('span-'+k+'.json')
def run(names,write=False):
    with tempfile.TemporaryDirectory(dir=D12)as p:
        exe=assemble(Path(p))
        for k in names:
            r=play(exe,jobs[k])
            w=(json.dumps(r,indent=1)+'\n').encode()
            if write:file(k).write_bytes(w)
            need(file(k).read_bytes()==w,'grid mismatch '+k)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true');p.add_argument('tags',nargs='*')
    a=p.parse_args();run(a.tags or list(jobs),a.write)
~~~~~~

<a id="src-bundle9-py"></a>
## bundle9.py

[回到本节](README.md)

~~~~~~python
"""Replacement for the approach to room 9b. Do NOT rely on the old
four-point eligibility condition anywhere for the moving car."""
from notch import *
import haul,ledger,stepbill,tally,rigfilm,certify,argparse
G=P/'gantry'
for lib in haul,ledger,stepbill,tally,rigfilm,certify:need(Path(lib.__file__).parent==G,'incorrect path')
jobs9={'all':'I,48,8531532,26','born':'R,34,8531532,21'}
def name9(k):return D12/('nine-'+k+'.json')
def start9(p):
    need(ledger.full==8535628 and ledger.full^4096==8531532,'upper carriage')
    k=haul.kernel()
    need(k.count('if(!(mode&4096))h.tow=32;')==1 and
         'h=457'not in k and k.count('x+direct+towstep')==1 and
         'int towstep=(mode&4096)?min(dx,move(min(30,int(p.tow)+1))):dx;'in k,'loan wiring')
    v=haul.build(p)
    need(v[2]==read(G/'run-live.json')['source'],'old engine')
    return v
def make(keys,write=False):
    with tempfile.TemporaryDirectory(dir=D12)as p:
        a=start9(Path(p))
        for k in keys:
            z=haul.trial(a,jobs9[k]);h=z['rows'][-2:]
            print('approach9',[(r[0],r[7],r[-1],r[15:37])for r in h],flush=True)
            if k=='all':
                print([(w['joint'],w['rest'])for w in
                      [stepbill.charge(stepbill.labels(v),z['rows'])for v in (False,True)]],flush=True)
            data=(json.dumps(z,indent=1)+'\n').encode()
            if write:name9(k).write_bytes(data)
            need(data==name9(k).read_bytes(),'replay '+k)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true');parser.add_argument('keys',nargs='*')
    t=parser.parse_args();make(t.keys or list(jobs9),t.write)
~~~~~~

<a id="src-cliff-py"></a>
## cliff.py

[回到本节](README.md)

~~~~~~python
"""Vertical passage in 12a after first reaching the sensor height.
Condition on the last source of vertical lift, not its first opportunity."""
from door12 import *
from clock11 import calendar
import notch
PLATES=(2944,2976,2984,2992)
def geom():
    _,r,a,F=atlas();z=r['12a'];old=cert('ridge')['terrain']['moving']
    need([e['type']for e in z['triggers']]==['cameraTargetTrigger'] and
         a['12a']['windPattern']=='None'and not a['12a'].get('space',False),'chamber')
    pieces=[]
    for name in ('zipMover','spring','jumpThru'):
        b=sorted([[e['x'],e['y'],e.get('width',0),e.get('height',0),*e.get('nodes',[])]
                   for e in z['entities']if e['type']==name])
        need(b==[t for t in old[name] if t[0]>=3824],('12a',name))
        pieces+=b
    need(not [e for e in z['entities']if e['type']not in ('zipMover','spring','jumpThru','spikesUp','wire')],'other forces')
    boards=[t for t in pieces if len(t)==4 and t[2]>0]
    need({-u[1]for u in boards}==set(PLATES)|{2736} and z['spawns']==[[3832,-2720]],'slats')
    # Slats at overlapping x must not share a drift and a snap on
    # a single tick, even placing the two tests favorably.
    for i,j in itertools.combinations(boards,2):
        if i[0]+i[2]+8<=j[0]or j[0]+j[2]+8<=i[0]:continue
        need(abs(i[1]-j[1])>=24,'combined gain')
    need(not box(4100,-2916,28,76)&F,'lift ceiling')
    need(not box(3824+16,-2828,80,57)&F,'horizontal motion')
    need(103-1-37<=65<1+8+30+30,'no reverse')
    roof=cert('landmarks')['conditionedRoof']['12a']
    need(roof['ok']and roof['upFloorXRanges']==[[3892,3908]] and z['y']==-3024,'top slit')
    k=notch.inspect()
    need(not k['vertical']['placements'] and k['vertical']['base']==5135
          and k['vertical']['blocked']==455,'tether')
    return pieces
def price(v):
    dt=Q(cert('switchback')['physics']['dt'])
    amt=max(240,min(130,v)+160)*dt+Q(1,2**18)
    return min(5000,math.ceil((4+2*(amt-4))*1000))
def before(h):
    y=h
    for p in PLATES:
        s=p*1000
        if h>=s-19000:y=max(y,min(h+1000,s+1000))
        if h>=s-6000:y=max(y,min(h+7000,s+1000))
    return y
def inverse(h):
    # Least input admitting grant >= h; no forward binary search.
    v=[h]
    for p in PLATES:
        s=p*1000
        if s+1000>=h:v.extend([max(s-19000,h-1000),max(s-6000,h-7000)])
    return min(v)
def climb(h,d):
    a=[h];goal=3019000
    while a[-1]<goal:a.append(before(a[-1])+d)
    m=[goal]
    for _ in a[1:]:
        b=m[-1]-d;c=inverse(b);need(before(c-1)<b<=before(c),'inverse boundary')
        m.append(c)
    need(m[-2]>h>=m[-1],'inverse height')
    return a,m
def altitude(heat,free=2801001):
    # First and second actual phases have no integer displacement
    # and all pickup speeds <= 80. If there is a later relevant action
    # p indexes the latest possible phase on its calendar day.
    y=heat['64'];need(y['high'][:3]==[0]*3 and max(y['speed'][:3])<=80,'initial boost')
    rows=[]
    for p in [0,*range(3,31)]:
        h=free if not p else 2842000+1000*y['high'][p]
        d=price(max(y['speed'][:p+1]))
        predicted=0 if not p else p+6
        z,m=climb(h,d)
        rows.append([p,predicted,h,d,len(z)-1,predicted+len(z)-1,z[-2],m[-2],m[-1]])
    best=min(r[5]for r in rows)
    need(best==48 and rows[0][5]==49,('last lift',best))
    return dict(rows=rows,minimum=best,steps=sum(r[4]for r in rows))
if __name__=='__main__':
    print(geom())
    a=altitude(calendar());print(a['minimum'],a['steps']);print([z for z in a['rows']if z[5]<=49])
~~~~~~

<a id="src-curve9-py"></a>
## curve9.py

[回到本节](README.md)

~~~~~~python
"""Use the prefix-closed motor table. No use of notch filtering."""
from bundle9 import *
small={'drive':'I,48,8531532,26','return':'R,34,8531532,21'}
def curve():
    t=timing.physical.schedule()
    need(t==cert('gantry')['physical']['timing'],'motion')
    v=t['samples']
    d=[q[2]for q in v]
    j=[max(q[4]for q in v[:i+1])for i in range(len(v))]
    l=[max(q[6]for q in v[:i+1])for i in range(len(v))]
    need(len(d)==len(j)==len(l)==31 and d==sorted(d) and d[:3]==[0,0,1],'calendar')
    return dict(distance=d,jump=j,lift=l)
def kernel9():
    v=curve();s=haul.kernel()
    def put(a,b):
        nonlocal s
        need(s.count(a)==1,a);s=s.replace(a,b)
    def look(tag):return 'static constexpr int bound[31]={'+','.join(map(str,v[tag]))+'};return bound[k];'
    put('return k==0?0:min(136,(187*k*k+999)/1000+1);',look('distance'))
    put('return min(span(k),min(16,(750*k+999)/1000+1));',look('jump'))
    put('int phase(A a)const{','int credit(int k)const{'+look('lift')+'}\n    int phase(A a)const{')
    put('min(250,23*phase(p)+2)','credit(phase(p))')
    # The broader, global occupancy grid is deliberately unchanged.
    put('int towstep=(mode&4096)?min(dx,move(min(30,int(p.tow)+1))):dx;', 'int towstep=dx;')
    i=s.index('if(!(mode&4096))h.tow=32;')
    j=s.index('}',s.index('if(x==148',i))
    s=s[:i]+'h.tow=32;'+s[j+1:]
    need('f==75' not in s and 'mode&4096' not in s,'remove notch rule')
    return s
def build9(p):
    src=G/'haul.cpp';e=p/'curve';m=haul.nine(p);h=p/'haul.inc'
    h.write_bytes(kernel9().encode())
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,src,'-o',e,capture=False)
    return e,m,[sh(k)for k in (h,m,src)]
def rescan(tags,write=False):
    with tempfile.TemporaryDirectory(dir=D12)as p:
        a=build9(Path(p))
        for k in tags:
            z=haul.trial(a,small[k]);h=z['rows'][-2:]
            print(k,[(r[0],r[7],r[-1],r[15:37])for r in h],flush=True)
            if k=='drive':
                print([(w['joint'],w['rest'])for w in
                      [stepbill.charge(stepbill.labels(v),z['rows'])for v in (False,True)]],flush=True)
            data=(json.dumps(z,indent=1)+'\n').encode()
            if write:name9(k).write_bytes(data)
            need(data==name9(k).read_bytes(),'replay '+k)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true');parser.add_argument('keys',nargs='*')
    t=parser.parse_args();rescan(t.keys or list(small),t.write)
~~~~~~

<a id="src-cuts-lean"></a>
## Cuts.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

namespace Lock12

-- A single supporting line for all first crossings; the constant is
-- not asserted reachable. Units are millipixels.
theorem clearEach {t h l f : Nat} (a : 40 ≤ t) (b : t ≤ l)
    (cap : h + 47*4001 ≤ 2767001 + t*4001)
    (rest : 1000*f ≤ max 2731000 h + (l-t)*4001) :
    40 ≤ l ∧ 1000*f + 47*4001 ≤ 2767001 + l*4001 := by
  omega

theorem low {t : Nat} (a : 40 ≤ t) : 2735001 + 47*4001 ≤ 2767001 + t*4001 := by omega

theorem fourteen {k g : Nat} (duration : k ≤ 14)
    (bound : g ≤ 4001 * min k 10 + 3170 * (k-10) ∨
             1 ≤ k ∧ g ≤ 4001*(k-1)) :
    g ≤ 4001*k ∧ g ≤ 52690 := by omega

theorem seam {l k f g : Nat} (a : 40 ≤ l)
    (bound : 1000*f + 47*4001 ≤ 2767001 + l*4001)
    (early : k ≤ 14 → g ≤ 4001*k ∧ g ≤ 52690)
    (land : 2797000 ≤ max 2744000 (1000*f + 1000) + g) : 55 ≤ l+k := by
  by_cases h : k ≤ 14
  · have := early h; omega
  · omega

theorem touch {m t : Nat} (a : 23 ≤ m) (b : m+15 ≤ t) :
    38 ≤ t := by omega
theorem down {u t : Nat} (a : 38 ≤ u) (b : u ≤ t)
    (cover : 2752 ≤ 2730 + 8*(t-u+1)) : 40 ≤ t := by omega
theorem carried {p t : Nat} (a : 37 ≤ p) (b : p ≤ t)
    (cover : 2776 ≤ 2730 + 14*(t-p+1)) : 40 ≤ t := by omega
theorem high {u t k : Nat} (a : 39 ≤ u) (b : u+15 ≤ t)
    (positive : 1 ≤ k) : 55 ≤ t+k := by omega

def add (x s : Nat) :=
  if s ≤ x+6000 then min (s+1000) (x+7000)
  else if s ≤ x+19000 then min (s+1000) (x+1000)
  else 0
def grants (x : Nat) : List Nat → Nat
  | [] => x
  | s::t => max (add x s) (grants x t)
def step (d x : Nat) := grants x [2944000,2976000,2984000,2992000] + d
def cap (h d : Nat) : Nat → Nat
  | 0 => h
  | n+1 => step d (cap h d n)

theorem mono {x y} (a : x ≤ y) (s : Nat) : add x s ≤ add y s := by
  unfold add; repeat' first | split | omega
theorem grow {x y} (a : x ≤ y) (l : List Nat) : grants x l ≤ grants y l := by
  induction l with
  | nil => exact a
  | cons s l ih => rw [grants,grants]; have := mono a s; omega
theorem taller (x : Nat) (l : List Nat) : x ≤ grants x l := by
  induction l with
  | nil => exact Nat.le_refl x
  | cons s l ih => rw [grants]; omega
inductive Can (h d : Nat) : Nat → Nat → Prop where
  | start {x} : x ≤ h → Can h d 0 x
  | move {i x y} : Can h d i x → y ≤ step d x → Can h d (i+1) y
theorem upper {h d t x} (p : Can h d t x) : x ≤ cap h d t := by
  induction p with
  | start a => exact a
  | move _ a ih =>
    rw [cap]
    exact Nat.le_trans a (Nat.add_le_add_right (grow ih _) _)
theorem ceiling {h d t u x} (p : Can h d t x) (n : t ≤ u) : x ≤ cap h d u := by
  induction n with
  | refl => exact upper p
  | @step k _ ih =>
    have := taller (cap h d k) [2944000,2976000,2984000,2992000]
    rw [cap]; unfold step; omega

-- (free prefix already paid, height ceiling, vertical step ceiling)
abbrev Supply := Nat × Nat × Nat
def rows : List Supply := [__ROWS__]
def pass (r : Supply) : Bool :=
  decide (cap r.2.1 r.2.2 (47-r.1) < 3019000)
theorem allCases : rows.all pass = true := by decide
theorem after {j h d t x} (s : (j,h,d) ∈ rows)
    (p : Can h d t x) (a : 3019000 ≤ x) : 48 ≤ j+t := by
  have h1 := List.all_eq_true.mp allCases (j,h,d) s
  simp only [pass, decide_eq_true_eq] at h1
  by_cases e : t ≤ 47-j
  · have := ceiling p e; omega
  · omega

theorem joint {l k r : Nat} (p : 55 ≤ l+k) (q : k+48 ≤ r) :
    183 ≤ l+r+80 := by omega
theorem alt {n : Nat}
    (h : 109+183 ≤ n ∨ 86+71+136 ≤ n ∨ 109+185 ≤ n ∨ 126+170 ≤ n) :
    292 ≤ n := by omega
theorem dark {t : Nat} (h : 3*37+5*37+104 ≤ t ∨ 3*37+7*37 ≤ t) :
    370 ≤ t := by omega
theorem westWall {t p k : Nat} (a : 2470 ≤ 2434+6*p) (b : k ≤ t-(p+7))
    (c : 19 ≤ k) : 32 ≤ t := by omega
theorem late {n : Nat} (h : 167+292+47 ≤ n ∨ 167+370 ≤ n ∨ 521 ≤ n) :
    506 ≤ n := by omega
theorem west {n : Nat} (h : 121+506 ≤ n ∨ 135+148+345 ≤ n) :
    627 ≤ n := by omega
theorem allPaid {d m e w : Nat} (a : 616 ≤ d) (b : 628 ≤ m)
    (c : d+m+157+506 ≤ e) (f : d+m+159+627 ≤ w) :
    1907 ≤ min e w ∧ 2030 ≤ w ∧ 32419 ≤ 17 * min e w ∧ 34510 ≤ 17*w ∧
    2887-1907=980 := by omega

__AXIOMS__
end Lock12
~~~~~~

<a id="src-door12-py"></a>
## door12.py

[回到本节](README.md)

~~~~~~python
"""Lateral seam from 12: exhaust all early east contacts and cap
subsequent height on the far side. Alternative contacts separately priced."""
from build12 import *
from clock11 import aq
from fractions import Fraction as Q
from summit import spurs
import itertools
def shaft():
    _,r,a,F=atlas()
    # The straight end of the previous room and the first 5 sweeps.
    lm=cert('sieve')['upperRooms']['geometry']['landing']
    need(min(t[0]for t in lm)==-2677 and all(t[3]==-2685 for t in lm),'vertical transfer')
    need(r['12']['spawns'][0]==[3440,-2696]and not r['12']['triggers'],'rebuild')
    for x in range(3436,3453):
        need(min(r['12']['spawns'],key=lambda p:(p[0]-x)**2+(p[1]+2685)**2)==r['12']['spawns'][0],'spawn')
    for y in range(-2677,-2644):
        legal=[x for x in range(3356,3757)if not box(x-4,y-6,8,6)&F]
        if y<=-2669:need(legal==list(range(3436,3453)),('neck',y))
        need(not any(box(x-4,y-5,8,6)&F for x in legal),'late grace')
    moving=cert('ridge')['terrain']['moving']
    need(not any(o['y']<=-2638 and not o['type'].startswith('spikes')for o in r['11']['entities'])
          and min(j[4][1]for j in moving['zipMover'][:2])==-2624,'old lift')
    for f,h in itertools.product(range(-2695,-2684),(6,11)):
        need(not box(3432,f-h,24,h)&F and
             all(box(x-4,f-h,8,h)&F for x in (3435,3453)),('sides',f,h))
    need(not box(3432,-2708,24,23)&F,'headroom')
    dt=Q(cert('switchback')['physics']['dt'])
    step=lambda v:v*dt+Q(1,2**18)
    pre=[math.floor(i*(step(105)+step(40))+step(40)+Q(1,2))for i in range(5)]
    post=[math.floor(i*(step(105)+step(40))+Q(1,2))for i in range(1,6)]
    need(pre==[1,3,6,8,10]and post==[2,5,7,10,12]and 170*dt<3<=4<=240*dt,'first five')
    need([math.ceil(n*1.201)for n in (240,280)]==[289,337],'reserve')
    return dict(x=[3436,3452],pre=pre,post=post,q=[1,36,38,40,42,44])
def barrier():
    _,r,a,F=atlas()
    need(r['12']['x']+r['12']['width']==3824 and r['12']['y']==-2912 and
         2912-247==2680-4-11,'footprint')
    seals=cert('ridge')['terrain']['sealed'][-5:]
    for x0,x1,f0,f1 in seals:
        for x in range(x0,x1+1):
            for f in range(f0,f1+1):
                need(bool(box(x-4,f-6,8,6)&F),('gate',x,f))
    need(seals==[[3565,3579,-2751,-2664],[3625,3668,-2759,-2747],
          [3625,3635,-2759,-2731],[3669,3675,-2930,-2747],[3813,3835,-2930,-2787]],'slits')
    need(3815+5<3821 and 3512+4+5+5<3565 and 3616+4+3<3625,'sorting')
    need(cert('capstan')['physics']['firstMove']==15,'motion date')
    # Vertical fall carried by a pointer cannot undo the first summit
    # before the first through date. Give two displacements per read.
    need(2752-2*(5+3)>2730 and 2776-3*(5+3+2*3)>2730,'early descent')
    return seals
def audit(v,src):
    dates={}
    for k,args in jobs.items():
        z=v[k];u,n,m=args.split(',');r=z['rows']
        need(z['key']==args and z['source']==src and z['head'][:3]==[ord(u),int(n),int(m)],'grid setup')
        need([s[0]for s in r]==list(range(6 if u=='S'else 1,int(n)+1))
             and all(len(s)==21 and not s[17]and s[10]<3815 for s in r),'shape or roof')
        for c in (1,2,3,4,5,6,7,8,9):
            end=r[-1][c]
            need(all(s[c]==(0 if s[0]<end else end)for s in r),'dates')
        for s in r:
            need(bool(s[16])==bool(s[20])and
                 s[20]==max(s[19],s[18]+4001 if s[18] else 0),'per phase')
        t=min(s[0]for s in r if s[16])
        dates[k]=r[-1][1:10]+[t]
        if k in ('east','shaft','refined','refinedS'):
            need(min(r[-1][1:3])>=23 and r[-1][5]>=36 and
                 r[-1][3]>=38 and r[-1][4]>=38 and t>=45,'arm or grip')
    return dates
def sensor():
    k=spurs.start12a()
    need(k==cert('sieve')['upperRooms']['sensor']and k[14]==52690 and k[15]>=53000,'entry prices')
    return [next(i for i,v in enumerate(k)if max(f+1,2744)*1000+v>=2797000)for f in range(2680,2793)]
def sleeve(t,h,f):
    # Earliest same-height bill. 2731 is available again if the
    # passage must be repeated because the trajectory goes back west.
    return t+max(0,math.ceil(Q(f*1000-max(2731000,h),4001)))
def table(v,dates):
    sensors=sensor()
    need(min(sensors)>=1 and all(x>=y for x,y in zip(sensors,sensors[1:])), 'seam ordering')
    rows={}
    for tag in ['east','shaft','refined','refinedS','wild']:
        w=v[tag]['rows'];fees=[]
        for s in w:
            if not s[16]:continue
            # Round every observation up even if its remaining credit
            # could never be this good. Pay the whole Y read on a sweep.
            frontier=max((s[18]//1000+1)*1000+4001,(s[19]//1000+1)*1000)
            fee,lev=min((sleeve(s[0],frontier,f)+u,f) for f,u in enumerate(sensors,2680))
            fees.append([s[0],frontier,fee,lev])
        rows[tag]=fees
    low=min(sleeve(40,2735001,f)+k for f,k in enumerate(sensors,2680))
    high=38+15+min(sensors) # earliest high read, tightened below
    # At t=37 the frozen scene remains exact, and even a gift of one
    # drift plus five cannot place a player at 2806 by the end of 38.
    prior=[next(r[11] for r in v[k]['rows']if r[0]==37) for k in ['east','shaft']]
    need(max(prior)<=2796 and max(prior)+1+1+5<2806 and max(prior)+1<2808-7,'high motion')
    high+=1
    need(all(dates[k][4]+1>=37 for k in ('east','shaft')),'mobile tracking')
    amounts=[min(w[2]for w in s) for s in rows.values()]
    body=min(low,high,60+min(sensors),*amounts[:2])
    need(body==55 and low>=55 and high>=55 and amounts[-1]<55,('12 price',amounts,low,high))
    line=[[40,2735001]]+[[t,h]for k in ('east','shaft')for t,h,*_ in rows[k]]
    margins=[(2767001+4001*(t-47))-h for t,h in line]
    need(min(margins)==0 and min(t for t,h in line)>=40,'support line')
    need(all(g<=min(4001*i,52690)for i,g in enumerate(spurs.start12a()[:15])),'switch cooldown')
    return dict(sensors=sensors,rates=rows,minimum=amounts,low=low,upper=high,before38=prior,price=body,
              offsets=margins,extreme=[w for w,m in zip(line,margins)if not m])
if __name__=='__main__':
    v={k:read(file(k)) for k in jobs}
    print(shaft(),barrier())
    dates=audit(v,v['east']['source']);s=table(v,dates)
    print(dates,s['minimum'],s['price'])
~~~~~~

<a id="src-gorge-cpp"></a>
## gorge.cpp

[回到本节](README.md)

~~~~~~cpp
#include "kernel.inc"
struct Report{
    int t=0,arm=0,first=0,high=0,roof=0,release=0,contact=0,grip=0;
    int east=0,g=0,near=0,crown=0,charge=0,pulse=0,fall=0;
    int done=0,warm=0,close=0;
    int cut=3815,post=0,interior=0;
} m;
static bool hit(int stage,int k,A b){
    if(!m.t)return false;
    int x=3408+k%W,h=2912-k/W%Y,q=k/N;
    if(x>=m.cut){
        int u=h*1000+max(0,2*int(b.cred)-1000);
        if(!stage)m.post=max(m.post,u);
        else m.interior=max(m.interior,u);
        m.close=max(m.close,u+(stage?4001:0));
        m.done++;return true;
    }
    m.east=max(m.east,x);
    if(h>=2749&&x>=3490&&x<=3518&&!m.first)m.first=m.t;
    if(h>=2805&&!m.roof)m.roof=m.t;
    if(x>=3565&&!m.contact)m.contact=m.t;
    if(x>=3625&&h<=2730&&!m.release)m.release=m.t;
    if(x>=3669&&!m.fall)m.fall=m.t;
    if(x>=3741&&!m.pulse)m.pulse=m.t;
    if(!stage){
        m.g=max(m.g,h);
        if(x>=3492&&x<=3516&&h>=2750&&!m.arm)m.arm=m.t;
        if(((x>=3516&&x<=3548&&h>=2838)||(x>=3588&&x<=3620&&h>=2806))&&!m.high)m.high=m.t;
        if((x==3492||x==3516)&&h>=2778&&h<2784&&normal(q)&&rate(q)<=3&&!m.grip)m.grip=m.t;
        if(x>=3484&&x<=3524){
            m.near=max(m.near,h);
            m.charge=max(m.charge,max(int(b.r),int(b.sr)));
        }
        if(x>=3565)m.crown=max(m.crown,h);
        if(x>=3625&&h<=2730)m.warm=max(m.warm,max(int(b.r),int(b.sr)));
    }
    return false;
}
int main(int argc,char**argv){
    require(argc==5,"grid lane deadline mode");
    ifstream f(argv[1]);Map w;w.read(f);
    char l=*argv[2];int n=atoi(argv[3]),mode=atoi(argv[4]);
    require(w.room==1&&w.bx==3408&&w.by==-2912&&n<=90,"region");
    auto a=make_unique<Game>(w,n,mode);auto& e=*a;
    e.prepared.stage=1;e.swept.stage=2;
    e.start.exact=e.prepared.exact=e.swept.exact=mode&262144;
    A b{};b.clk=1;b.cred=b.rx=b.lx=500;b.lease=12;
    if(l=='R'){b.clk=12;e.start.add(adr(w.sx,w.sy,1),b);}
    else if(l=='S'){
        e.tick=m.t=5;b.r=b.l=289;b.saveR(337);b.saveL(337);
        b.clk=6;b.cred=b.rx=b.lx=1000;
        for(int x=w.left;x<=w.right;x++)for(int y=w.foot-12;y<=w.foot;y++)
            for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),b);
    }
    else{
        require(l=='A'||l=='W'||l=='I',"lane");
        if(l!='W')b.attack=18;
        if(l!='A'){b.saveR(INF);b.saveL(INF);}
        for(int x=w.left;x<=w.right;x++)e.start.add(adr(x,w.foot,36),b);
    }
    vector<array<int,21>> logs;
    while(!e.won&&m.t<n){
        m.t++;m.near=m.charge=m.warm=m.post=m.interior=m.close=m.done=0;
        e.advance();
        logs.push_back({m.t,m.arm,m.first,m.high,m.roof,m.grip,m.contact,m.release,m.fall,m.pulse,m.east,m.g,m.near,m.charge,m.crown,m.warm,m.done,int(e.won),m.interior,m.post,m.close});
    }
    cout<<int(l)<<" "<<n<<" "<<mode<<" "<<e.rows<<endl;
    for(auto row:logs){for(auto k:row)cout<<k<<' ';cout<<endl;}
}
~~~~~~

<a id="src-gorge-py"></a>
## gorge.py

[回到本节](README.md)

~~~~~~python
"""Whole room 12. Fixed history measured separately from motion costs."""
from pathlib import Path
import sys
D12=Path(__file__).resolve().parent
sys.path.insert(0,str(D12.parent/'spout'))
from well11 import *
def field(p):
    _,r,a,F=atlas();z=r['12']
    need([z[k]for k in ('x','y','width','height')]==[3408,-2912,416,232],'room')
    need(a['12']['windPattern']=='None'and not a['12'].get('space',False)and not z['triggers'],'context')
    stones=[];slats=[]
    for o in z['entities']:
        k=o['type']
        if k.startswith(('wire','spikes','strawberry','fakeWall')):continue
        if k=='fallingBlock':
            b=[o[n] for n in ('x','y','width','height')]
            F=F|box(*b);stones.append(b)
        elif k=='jumpThru':
            slats.append([o['x']-3408,o['y']+2912,o['width'],5])
        else:raise ValueError(k)
    need(stones==[[3520,-2888,24,40],[3592,-2848,24,32],[3496,-2784,16,24]]and
        slats==[[24,216,24,5],[104,104,8,5],[320,200,16,5]],'map')
    lines=['1 3408 -2912 28 44 227 32 216 0 0','3 '+' '.join(str(k) for b in slats for k in b),'0','0','0']
    for j in range(-3,36):lines.append(''.join('1' if (426+i,j-364)in F else'0'for i in range(-3,55)))
    g=p/'ground';g.write_text('\n'.join(lines)+'\n',encoding='ascii');return g
def body():
    s=monitor()
    for a,b in [('W=320, Y=216, LO=4, HI=316','W=416, Y=264, LO=4, HI=413'),
                ('array<string,33>','array<string,39>'),('s.size()==46','s.size()==58'),
                ('if(f>195||','if(f>247||'),('y<196','y<248')]:
        need(s.count(a)==1,a);s=s.replace(a,b)
    return s
def assemble(p):
    mp=field(p)
    src=D12/'gorge.cpp';h=p/'kernel.inc';h.write_bytes(body().encode())
    exe=p/'body'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,src,'-o',exe,capture=False)
    return exe,mp,[sh(k)for k in (mp,h,src)]
def play(a,key):
    start=time.monotonic()
    try:raw=wsl(*a[:2],*key.split(','))
    except subprocess.CalledProcessError as e:
        print(e.stderr[:400]);raise
    rows=[list(map(int,x.split()))for x in raw.splitlines()]
    z=rows.pop(0);print(key,z,rows[-1],round(time.monotonic()-start,2),flush=True)
    return dict(head=z,rows=rows,key=key,source=a[-1])
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D12)as p:
        a=assemble(Path(p))
        for name in sys.argv[1:]:
            z=play(a,name)
            for row in z['rows']:
                if row[0]>=25 and row[0]%4==1:print(*row)
~~~~~~

<a id="src-junction-py"></a>
## junction.py

[回到本节](README.md)

~~~~~~python
"""Reopen the cassette and loop branches. Only the first pre-cassette
east chamber is separated; nothing is removed after a possible bubble."""
from cliff import *
from bundle9 import tally
import copy
def side(c):
    _,r,a,F=atlas()
    z=cert('forkcut')['room11'];w=cert('thimble')['bill']['westWall']
    need(z['westHighestPossibleAir']==-2584 and w['left']==3396 and w['body']==[23,12],'first west')
    need(z['restart']['west']==[[3400,-2432],[3568,-2432]] and
         z['sourceRanges'][0]['floorX']==[[3396,3412],[3580,3596]],'lower walls')
    need(2434+5*6<2470 and 31-(6+8)+1==18 and c['56']['high'][18]<=23,'west stroke')
    def closed(x,g,d):
        return bool(box(x-4,-g-6,8,6)&F) or (x+4>3360+d and x-4<3384+d and g+6>2480 and g<2504)
    top=0;edge=0
    # Same forbidden strip for ALL first positions through day 31.
    for i in range(24):
        for x in range(3382,3388):
            for g in range(2467,2585):
                need(closed(x,g,i),('upper edge',x,g,i));top+=1
    for x in range(3356,3388):
        for g in range(2467,2480):
            need(box(x-4,-g-6,8,6)&F,'lower edge');edge+=1
    need(box(3352,-2472,8,80)<=F and 3388-3382>5 and 2480-2466>5,'no exit below')
    need(28-2+6>=32 and 23+32+80<=148,'rebuild')
    return dict(start=6,phase=18,ceiling=23,moving=top,lip=edge,price=32)
def ward():
    _,r,a,F=atlas()
    z=cert('forkcut')['room11']
    e=z['eastRows'];w=z['westRows'];n=z['width']
    need(len(e)==len(w)and n==51 and sum(u.bit_count()for u in e)==545
         and sum(u.bit_count()for u in w)==454 and not any(i&j for i,j in zip(e,w)),'two rooms')
    ox,oy=z['tileOrigin'];pieces=[]
    # Check the exact four-connected east labels and the western edge.
    for j,k in enumerate(e):
        air=sum(1<<i for i in range(n)if (ox+i,oy+j)not in F)
        need(air==z['airRows'][j] and k&air==k and not k&1,'map')
        if j:need((k&z['airRows'][j-1])&~e[j-1]==0,'north')
        if j+1<len(e):need((k&z['airRows'][j+1])&~e[j+1]==0,'south')
        need(((k<<1|k>>1)&air)&~k==0,'side')
        pieces.extend(8*(ox+i)for i in range(n)if k&(1<<i))
    need(z['restart']['east']==[[3720,-2432]]and z['sourceRanges'][1]['source']=='10a','east gate')
    return dict(westmost=min(pieces),tiles=len(pieces),rows=len(e))
def tape():
    g=cert('bubblegate')['cut']['adj']
    late=copy.deepcopy(g);need('11z'in late['11:E'],'old loose edge')
    late['11:E'].remove('11z')
    s=tally.sealclock.steps
    c=[s(g,'11:E','11z'),s(late,'11:E','11z'),s(g,'11z','12'),s(g,'12','11z'),s(g,'11z','end')]
    need(c[0]==1 and c[1]>=2 and c[2:]==[5,2,7],'cassette')
    aft=cert('returngate')['bill']['from12ToEnd']
    need(aft==104 and s(g,'11:E','12')==1,'broad suffix')
    bounds=[37*(c[1]+c[2])+aft,37*(1+c[3]+c[4])]
    return dict(doors=c,bounds=bounds,minimum=min(bounds))
def comeback(c):
    # Last admission from 10a, no cold-timer assumption on this visit.
    need(2464+8*6<2517 and 20-(9+8)+1==4,'reentry trigger')
    d=c['64']['high'][4]
    cap=2464+20*6+2*d
    need(cap<2616 and 2619+10*5<2674,'reentry shoulder')
    # 21 before high +11 after low - one shared.
    need(28-2+5>=31,'rebuild')
    return dict(motion=d,cap=cap,high=21,body=31)
def calculate(nine,connect,up,side,late,bend):
    b=cert('spout')['bill'];old=cert('thimble')['bill'];r=cert('runnel')['upperRooms']
    need(nine==[157,159]and b['segment']==nine and b['first6']+b['mid']==b['first9']==1244,'prefix')
    need(old['side']['prices']==[90,91,108,109]and old['narrow']==170
        and r['more']==185 and r['four']==186,'alternative via 12')
    # 12 reset: old 108. 12a only reset: 37 + 28 - 2, then
    # still charged from the unique spawn below all movers.
    resetK=connect['sensors'][2720-2680]
    prices=[connect['price']+up,37+26+resetK+up,*old['side']['prices'][2:]]
    need(min(prices)==103 and 103-1-37<=65,'twin price')
    straight=min(109,r['reloadBody']+40)+min(80+min(prices),r['four'],r['more'])
    need(r['side']['floor']==56 and r['retreat']==273,'wide return')
    loop=min(6+80,3*37)+bend['body']+40+min(56+80,4*37)
    suffix=min(straight,loop)
    need([straight,loop,suffix]==[292,293,292],'ordinary')
    need(old['legs']['open']==167 and old['legs']['cold']==170 and b['post']==[493,493,521],'ten')
    def post(d):return [d+suffix+47,d+late['minimum'],b['post'][2]]
    e=post(167);u=post(170)
    first=min(80+23+side['price'],4*37)
    w=[121+min(e),first+148+345]
    need([min(e),min(u),min(w)]==[506,509,627],'short tape')
    p={k:b[k] for k in ('first6','mid','first9','fork','segment','upper')}
    tail=[min(e),min(w)]
    E,W=[i+j for i,j in zip(b['fork'],tail,strict=True)]
    need([E,W]==[1907,2030],'totals')
    return dict(**p,seams=prices,main=straight,retreat=loop,tape=first,E=e,U=u,W=w,tail=tail,
         after9=[v+k for v,k in zip(nine,tail)],lower=E,west=W,ms=17*E,westMs=17*W,gap=b['upper']-E,optimal=False)
def windows(b):
    w=tally.windows(b)
    old=cert('spout')['safety']
    need([b[k]for k in ('first9','fork','segment')]==[1244,[1401,1403],[157,159]],'prefix dates')
    # 157 / 159 with unchanged predecessor -> no extra elimination.
    return {**old,'windows':w}
if __name__=='__main__':
    c=calendar();b=side(c);t=tape();x=comeback(c)
    print(b,t,x,ward())
    z=calculate([157,159],dict(price=55,sensors=sensor()),48,b,t,x)
    print(z,windows(z)['windows']['early'])
~~~~~~

<a id="src-law-py"></a>
## law.py

[回到本节](README.md)

~~~~~~python
from cliff import *
NAMES='clearEach low fourteen seam touch down carried high mono grow taller upper ceiling allCases after joint alt dark westWall late west allPaid'.split()
def law(z):
    v=z['rows']
    need([q[0]for q in v]==[0,*range(3,31)] and z['minimum']==48,'dates')
    s=(D12/'Cuts.lean').read_text(encoding='utf8')
    need(s.count('__ROWS__')==s.count('__AXIOMS__')==1,'template')
    s=s.replace('__ROWS__',',\n  '.join('('+','.join(map(str,q[1:4]))+')'for q in v))
    return s.replace('__AXIOMS__','\n'.join('#print axioms '+t for t in NAMES))
def run(z,write=False):
    src=law(z).encode()
    with tempfile.TemporaryDirectory(dir=D12)as tmp:
        p=Path(tmp)/'Lock12.lean';p.write_bytes(src)
        a=subprocess.run([ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-DwarningAsError=true',p],
             encoding='utf8',capture_output=True,timeout=170)
        if a.returncode or a.stderr:print(a.stdout[:1300],a.stderr[:240],flush=True)
        rows=a.stdout.splitlines()
        need(not a.returncode and not a.stderr and len(rows)==len(NAMES) and
             all(l.startswith("'Lock12."+t+"'")for t,l in zip(NAMES,rows,strict=True))
             and not any(k in a.stdout for k in ('sorryAx','ofReduceBool')),'Lean')
    p=D12/'Lock12.lean'
    if write:p.write_bytes(src)
    need(p.read_bytes()==src,'Lean certificate')
    return rows
if __name__=='__main__':print(run(altitude(calendar()),'--write'in sys.argv)[-1])
~~~~~~

<a id="src-notch-py"></a>
## notch.py

[回到本节](README.md)

~~~~~~python
"""Source-correct test for the ledge blocker: second point uses 2*addY."""
from gorge import *
from clock11 import aq
timing=aq.spill.portals
def plates():
    p=timing.rails.KB/'Player.cs'
    s=p.read_text(encoding='utf-8-sig')
    body=s[s.index('private bool SlipCheck('):s.index('private bool ClimbHopBlockedCheck(')]
    need('4f + addY' in body and 'vector + Vector2.UnitY * (-4f + addY)' in body and
         'TopLeft - Vector2.UnitX' in body and 'TopRight + Vector2.UnitY' in body,'probe formula')
    need(timing.physical.anchors()==cert('gantry')['physical']['anchors'],'source hashes')
    return [sh(p),s.index(body)]
def corners(F,x,y,w,h,old=False):
    n=block=0;allowed=[]
    for d,i in [(1,x-4),(-1,x+w+4)]:
        for height in (6,11):
            for f in range(y+1,y+h+height):
                if box(i-4,f-height,8,height)&F or box(i-4,f-height-1,8,height)&F:continue
                n+=1
                ray=i+4 if d>0 else i-5
                def solid(k):return (ray//8,k//8)in F or (x<=ray<x+w and y<=k<y+h)
                def slip(a):
                    z=f-height+4+a
                    return not solid(z)and not solid(z-4+(0 if old else a))
                if not slip(0):continue
                overlap=i+d*8+4>x and i+d*8-4<x+w and f>y-3 and f-height<y
                if overlap and slip(-1):block+=1
                else:allowed.append([d,i,f,height])
    return n,block,allowed
def inspect():
    _,r,a,F=atlas();p=plates()
    g9=cert('gantry')['physical']['hop']
    out={}
    for name,room,x,y,w,h,horizontal,end,old in [('prior','9',3312,-2016,24,40,1,136,True),
             ('now','9',3312,-2016,24,40,1,136,False),('flat','12a',3840,-2816,16,24,1,56,False),
             ('vertical','12a',4104,-2840,24,32,0,64,False)]:
        shapes=[];a0=blocked=0
        need(sum(e['type']=='spikesUp'and (e['x'],e['y'],e['width'])==(x,y,w)for e in r[room]['entities'])==1,'attached')
        need(not box(x,y-2,w,3)&F,'floor')
        for e in r[room]['entities']:
            if e['type']in ('jumpThru','zipMover')and [e['x'],e['y']]!=[x,y]:
                need(y-3>=e['y']+e.get('height',5)or y+1<=e['y']or
                     x+w<=e['x']or e['x']+e['width']<=x,'extra host')
        for i in range(end+1):
            n,z,b=corners(F,x+horizontal*i,y-(1-horizontal)*i,w,h,old)
            a0+=n;blocked+=z;shapes+=[[i]+row for row in b]
        out[name]=dict(base=a0,blocked=blocked,placements=shapes)
    need([q[:4]for q in out['prior']['placements']]==g9['exceptions']and
         out['prior']['blocked']==g9['blocked']and out['prior']['base']==g9['poses'],'original reproduction')
    need(set(map(tuple,out['prior']['placements']))<=set(map(tuple,out['now']['placements']))
        and out['now']['blocked']==1498 and len(out['now']['placements'])==85,'nine recheck')
    need(not out['flat']['placements']and not out['vertical']['placements'],'a live pointer')
    return dict(source=p,**out)
if __name__=='__main__':
    v=inspect()
    for k in list(v)[1:]:
        a=v[k];print(k,a['base'],a['blocked'],len(a['placements']),a['placements'][:2])
~~~~~~

<a id="src-recert9-py"></a>
## recert9.py

[回到本节](README.md)

~~~~~~python
"""Corrected 9 -> 9b route family. The old four-point inference is never
used. Instead, prove the new interface is inside an already checked rectangle."""
from curve9 import *
def gates(a,v):
    for k in jobs9|small:
        c=v[k];lane,end,mode,start=(jobs9|small)[k].split(',')
        need(c['source']==a[k][2]and c['key']==(jobs9|small)[k],'switch engine')
        w=c['rows'];head=c['header']
        need(head[:4]==[ord(lane),int(end),int(mode),int(start)] and int(mode)&4096==0 and
             head[4]>0 and len(w)==int(end),'approach setup')
        stamp=0
        for i,r in enumerate(w,1):
            need(i==r[0] and len(r)==38,'day')
            if not stamp and any(r[15:37]):stamp=i
            need(r[7]==stamp,('first',k,i))
        u=read(ledger.dest('preR'if lane=='R'else'pre'))['rows']
        need(w[:len(u)]==u and len(u)+1==int(start)and u[-1][1]+7==int(start)
            and 0<u[-1][8]<2006,'stationary')
        if lane=='R':need(not stamp and not head[5]and len(w)==34,'return')
        else:need(stamp==47 and head[5]>0 and all(not r[37]for r in w[:47]),'socket day')
    w=v['drive']['rows']
    need(w[46][15:37]==[0]*11+[2053]+[0]*10 and w[47][15:37]==[2058]*22
        and w[47][37]==92 and w[47][14]==32,'new shape')
    # Outward rounded postcondition, NOT a call to the old motion rule.
    hi=[[0,0,2055]+[0]*8+[2054,0,2055]+[0]*8,[2059]*22]
    need(all(0<=z<=u for row,r in zip(w[46:],hi,strict=True)
             for z,u in zip(row[15:37],r,strict=True)),'transfer inclusion')
    b=read(ledger.dest('live'))['rows']
    need(all(not r[7] and not any(r[15:])for r in b[:46])and
        [r[15:37] for r in b[46:]]==hi and b[46][-1]==0 and b[47][-1]>0,'outer signature')
    return w,b
def combined(a,v,lean=True):
    w,b=gates(a,v)
    old=cert('gantry')
    back=[stepbill.labels(t)for t in (False,True)]
    need(back==old['calendars'],'suffix')
    paid=tally.prices({'spawn':v['return']['rows'][-1]},back,b,cert('bubblegate')['cut']['adj'])
    need(paid==old['bill']and paid['segment']==[157,159],'reprice')
    raw=[[stepbill.charge(e,v[k]['rows'])for e in back]for k in ('drive','all')]
    need([[x['joint']for x in group] for group in raw]==[[77,79],[76,78]],'calendar effect')
    if lean:need(certify.run(back,b)==old['logic'],'Lean')
    return dict(bound=paid['segment'],tails=raw,upper=[u[15:37]for u in b[46:]],proof=len(old['logic']))
def receipt(lean=True,film=True):
    q=inspect()
    need(timing.physical.shape()==cert('gantry')['physical'],'ancestral comparison')
    # This use reproduces the bad guard for comparison; do not take
    # any positive eligibility claim from it.
    with tempfile.TemporaryDirectory(dir=D12)as t:
        p=Path(t);u=p/'w';u.mkdir()
        old=start9(u);now=build9(p)
        a={k:old if k in jobs9 else now for k in jobs9|small}
        v={k:read(name9(k))for k in a}
        price=combined(a,v,lean)
        rejected={}
        import copy
        for tag,k,i,c,x,message in [('claim old rule','drive',46,26,2054,'new shape'),
                 ('skip motion','drive',46,37,1,'socket day'),('restart','return',33,7,34,'first')]:
            h=copy.deepcopy(v);h[k]['rows'][i][c]=x
            try:gates(a,h)
            except ValueError as e:
                need(message in str(e),('fault',tag,e));rejected[tag]=str(e)
            else:raise ValueError('accepted '+tag)
        if film:
            control=rigfilm.pull(p)
            need(control==cert('gantry')['checks'],'control film')
            rigfilm.test(now,p,control,8531532)
    return dict(notches=q,rails=curve(),price=price,failures=rejected,
                control=cert('gantry')['checks'] if film else None)
if __name__=='__main__':
    q=receipt()
    print(q['price']['bound'],q['failures'],q['price']['proof'],q['control']['unique'])
~~~~~~

<a id="src-touch-py"></a>
## touch.py

[回到本节](README.md)

~~~~~~python
"""Falsification probes from the two unmodified official entrances, and
earlier self-designed eastbound input. No live action. No root editing."""
from junction import *
from calibrate8 import f,recheck,rightful,wslpath
def trials():
    d,whole,steps,src=rightful.chapter()
    starts=read(f.START)['frame'];data={}
    for room in ('12','12a'):
        s=d/(room+'.state');snap=read(s);plan=d/(room+'.plan');u=read(plan)['inputs']
        raw=f.sim.expand(u);i=snap['frame']-starts;end=i+len(raw);t0=whole['times'][i-1]
        need(u in steps and t0//170000=={'12':2484,'12a':2659}[room],'input')
        _,m=f.runs([dict(state=wslpath(s)),dict(inputs=u,time=True,stop_on_room=False,track=['FallingBlock','ZipMover'])])
        need(m['events'][-1][1:]==['room','12a'if room=='12'else'end']and m['time']==135*170000
            and m['frames']==whole['frames'][i:end] and m['times']==[v-t0 for v in whole['times'][i:end]],'film')
        need(all(all(z[1:]==w[0][1:]for z in w)for w in m['tracked'].values()),'film static')
        data[room]=[i,t0//170000,len(raw),sh(s),sh(plan)]
        if room=='12':
            original,word,as12=m,raw,s
            p=next(q for q in snap['entities']if q['type']=='Celeste.Player')
            initial={**p['f'],'StateMachine.State':next(o['f']['state']for o in p['c']if o['type']=='Monocle.StateMachine')}
    a=f.sim.compress(word[:original['times'].index(26*170000)])+['14,U,X']
    b=[a+([str(k)+',L,G,U','36,R']if k<90 else ['92,L,G,U']) for k in [10,11,12,13,92]]
    _,r=f.runs([dict(state=wslpath(as12)),dict(batch=[dict(inputs=v,time=True,track=['FallingBlock'])for v in b])])
    choices=[]
    for o in r['results']:
        need(o['ok']and not o.get('warnings'),'marker')
        h=o['tracked']['Celeste.FallingBlock@12#21']
        motion=[t//170000 for t,w in zip(o['times'],h) if w[2]!=-2784]
        climb=[t//170000 for t,w in zip(o['times'],o['frames']) if len(w)>5 and w[5]=='Climb']
        choices.append([o['stop'],min(climb,default=0),min(motion,default=0),h[-1][2]])
    need([q[:3]for q in choices]==[['death',0,0]]*2+[['death',48,63]]*2+[['done',48,79]],('early marker',choices))
    head=ROOT/'continuation/elevator18.head'
    need(sh(head)==cert('ridge')['controls']['otherCar'],'original lift prefix')
    w=f.sim.expand(f.join(f.rows_from_receipt(head)));stem=w[:3853-starts]
    v,=f.runs([dict(inputs=f.sim.compress(stem)+['48,R,G,U'],time=True,track=['ZipMover','Spikes'],
                player=True,stop_on_room=False)])
    need(v['stop']=='done' and v['frames'][-1][0]==3901,'follow test')
    hit=[]
    for unit,spike in [(1,14),(6,13)]:
        ride=v['tracked']['Celeste.ZipMover@12a#'+str(unit)]
        z=v['tracked']['Celeste.Spikes@12a#'+str(spike)]
        need(ride==z,('detached',unit))
        hit.append([len(z),next(t for t,x,y in ride if [x,y]!=ride[0][1:]),ride[-1]])
    need(hit[1][1:]==[3863,[3901,4104,-2904]]and
        all(g[5]=='Climb' for g in v['frames']if g[0]>=3853),'static mover check')
    lift=[v['frames'][n-1-starts][:7]for n in (3853,3862,3863,3878,3892,3901)]
    clips=[];order=[]
    for i,key in enumerate(word):
        paid=original['times'][i]//170000
        if i and original['times'][i]==original['times'][i-1]:continue
        for j,press in enumerate(dict.fromkeys([key,'','R','L','R,G','G,U','L,G','R,J,K','L,J,K','U,X',
                                'R,U,Z','R,D,X','R,G,J,K','L,G,J,K','R,Z,J','R,X','L,X'])):
            clips.append(dict(inputs=f.sim.compress(word[:i]+[press]),time=True,player=True,rows='last'))
            order.append((i,paid,j))
    replies=f.runs([dict(state=wslpath(as12))]+[dict(batch=clips[i:i+96])for i in range(0,len(clips),96)])[1:]
    book=[recheck.state(initial,0)];pairs=[];count=[0,0,0,0];first5=None
    for (i,t,j),z in zip(order,(g for r in replies for g in r['results']),strict=True):
        need(z['ok']and not z.get('warnings'),'input check')
        if not j:need(z['frames'][-1]==original['frames'][i] and z['time']==170000*t,'pulse')
        if z['stop']=='death' or z['transitioning']:continue
        need(z['stop']=='done','missed stop')
        old=book[t-1];now=recheck.state(z['player'],1,old)
        if not j:
            need(len(book)==t,'order');book.append(now)
            if t==5:first5=now
        pairs.append(([0]+old[1:],now))
        count[0]+=int(t<=5);count[1]+=int(t>=38)
        count[2]+=int(old[1]<3625<=now[1]);count[3]+=int(now[1]>=3815)
    need(first5[3] in shaft()['q'] and first5[1:3]==[3447,-2697],'admission')
    return pairs,dict(sources=src,rooms=data,stone=choices,origin=a,other=sh(head),traces=hit,
              crouch=lift,first5=first5,tests=len(pairs),distinct=len(set(tuple(a+b)for a,b in pairs)),counts=count)
def probe(p):
    pairs,t=trials()
    c=p/'table';c.write_bytes((''.join(' '.join(map(str,w))+'\n'for pair in pairs for w in pair)).encode())
    mp=field(p);exe=p/'checker';src=p/'test.cpp'
    src.write_bytes((body()+'''
static bool hit(int,int,A){return false;}
int main(int c,char**v){
    require(c==3,"grid checks");Map m;ifstream z(v[1]),h(v[2]);m.read(z);
    auto k=make_unique<Game>(m,148,393248);k->start.exact=k->prepared.exact=k->swept.exact=true;
    k->probes(h);require(h.eof(),"check incomplete");
}
''').encode())
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',src,'-o',exe,capture=False)
    try:r=wsl(exe,mp,c).strip()
    except subprocess.CalledProcessError as e:
        print(e.stderr[:500]);raise
    need(r=='1 tested '+str(len(pairs)),'projection')
    return dict(**t,inputs=sh(c),challenge=sh(src))
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D12)as p:
        r=probe(Path(p));print({k:r[k]for k in ('stone','traces','counts','tests','distinct','first5')})
~~~~~~

<a id="src-verify-lock-py"></a>
## verify_lock.py

[回到本节](README.md)

~~~~~~python
"""Local-to-global verifier. First regenerate the finite movement tables
using bundle9.py, curve9.py, build12.py if full grid checking is wanted."""
from junction import *
import recert9,law,touch,clock11,notch,cliff,door12,junction,build12,gorge
def family():
    sp=cert('spout')
    need(clock11.aq.ancestry()==cert('aqueduct')['parents'],'earlier identities')
    for k,h in sp['parents'].items():need(sh(P/k/'certificate.json')==h,'certificate: '+k)
    for k in ['aqueduct','spout']:
        for z,h in cert(k)['files'].items():need(sh(P/k/z)==h,('scoped source',k,z))
    for q in recert9,law,touch,notch,cliff,door12,junction,build12,gorge:
        need(Path(q.__file__).parent.resolve()==D12,'workspace')
    return {**sp['parents'],'spout':sh(P/'spout'/'certificate.json')}
def counter(v,seq,src,c,g,b,s,t,z,up,route):
    bad={}
    def miss(label,tag,f):
        try:f()
        except ValueError as e:
            need(tag in str(e),('wrong test',label,e));bad[label]=str(e)[:96];return
        raise ValueError('accepted '+label)
    u=copy.deepcopy(v);u['east']['source'][0]='wrong'
    miss('grid','grid setup',lambda:audit(u,src))
    u=copy.deepcopy(v);u['shaft']['rows'][10][17]=1
    miss('over the top','shape or roof',lambda:audit(u,src))
    u=copy.deepcopy(v);r=u['east']['rows'][46]
    r[18]+=1000;r[20]+=1000
    miss('one pixel',"'12 price', [54, 55, 57, 56, 52]",lambda:table(u,seq))
    r[18]-=2000;r[20]-=2000
    miss('delete tangent','support line',lambda:table(u,seq))
    u=copy.deepcopy(v);u['shaft']['rows'][31][11]=2801
    miss('early high stone','high motion',lambda:table(u,seq))
    u=copy.deepcopy(c);u['64']['high'][1]=1
    miss('integer first','initial boost',lambda:altitude(u))
    u=copy.deepcopy(c);u['56']['high'][18]=24
    miss('west plug','west stroke',lambda:side(u))
    miss('retreat','ordinary',lambda:calculate(g,b,up,s,t,dict(z,body=29)))
    miss('tape','short tape',lambda:calculate(g,b,up,s,dict(t,minimum=326),z))
    miss('west tape','short tape',lambda:calculate(g,b,up,dict(s,price=30),t,z))
    miss('too late','ordinary',lambda:windows(dict(route,west=2193)))
    pair=[[i,i+6+len(climb(2842000+1000*c['64']['high'][i],5000)[0])-1] for i in (3,9,10)]
    need(pair==[[3,41],[9,46],[10,46]],'excess vertical lift')
    return dict(caught=bad,premature=pair)
def verify(write=False):
    fam=family()
    nine=recert9.receipt()
    arm=nine['price']['bound']
    need(arm==[157,159] and nine['price']['proof']==24,'new approach')
    print('renewed 9',arm,'witnesses',nine['control']['unique'],flush=True)
    v={k:read(file(k))for k in jobs}
    with tempfile.TemporaryDirectory(dir=D12)as tmp:
        p=Path(tmp)
        src=assemble(p)[-1]
        dates=audit(v,src);geom0=shaft();bars=barrier()
        fee=table(v,dates)
        real=touch.probe(p)
        need([real[k]for k in ('tests','distinct','counts')]==[2260,460,[85,1633,17,40]],'film')
    cal=calendar()
    need(cal==cert('spout')['motors'],'motor')
    checks=geom();climb12=altitude(cal);s=side(cal);w=ward();t=tape();z=comeback(cal)
    price=calculate(arm,fee,climb12['minimum'],s,t,z)
    nums=windows(price)
    print('joint',fee['price'],climb12['minimum'],price['lower'],price['west'],flush=True)
    challenges=counter(v,dates,src,cal,arm,fee,s,t,z,climb12['minimum'],price)
    logical=law.run(climb12)
    sources=['gorge.cpp','Cuts.lean','Lock12.lean']+[x+'.py'for x in
         'bundle9 curve9 recert9 notch build12 gorge door12 cliff junction law touch verify_lock'.split()]
    sources+=[file(k).name for k in jobs]+[recert9.name9(k).name for k in recert9.jobs9|recert9.small]
    return dict(parents=fam,files={k:sh(D12/k)for k in sources},replacement=nine,shaft=geom0,bands=bars,
          scans=dates,seam=fee,ceiling=climb12,lateRoom=checks,westWall=s,chamber=w,carve=t,back=z,
          bill=price,safety=nums,logic=logical,history=real,faults=challenges,advancedGame=False)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    t=p.parse_args();r=verify(t.write);dest=D12/'certificate.json'
    w=(json.dumps(r,ensure_ascii=False,indent=1)+'\n').encode()
    if t.write:dest.write_bytes(w)
    need(dest.read_bytes()==w,'certificate changed')
    print('verified',r['bill']['ms'],r['bill']['westMs'],len(r['logic']),
          len(r['faults']['caught'])+len(r['replacement']['failures']))
~~~~~~
