# wick · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Wick.lean](Wick.lean)

- [Charge.lean](#src-charge-lean)
- [echo_plate.py](#src-echo-plate-py)
- [fence5.py](#src-fence5-py)
- [fence_pass.py](#src-fence-pass-py)
- [spark5.py](#src-spark5-py)
- [verify_wick.py](#src-verify-wick-py)
- [weather5.py](#src-weather5-py)
- [wet5.py](#src-wet5-py)
- [wick_map.py](#src-wick-map-py)

<a id="src-charge-lean"></a>
## Charge.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
namespace Wick

def f (x : Nat) := (100001*x+99999)/100000 + 360
def m (x : Nat) := (1201*x+999)/1000

def scales (x : Nat) : Nat → Nat
 | 0 => x
 | i+1 => m (scales x i)

theorem grow {x y : Nat} (h : x ≤ y) : f x ≤ f y ∧ m x ≤ m y := by unfold f m; omega
theorem swap (x : Nat) : f (m x) ≤ m (f x) := by unfold f m; omega
theorem free (x : Nat) : x ≤ m x := by unfold m; omega
theorem through (x i : Nat) : f (scales x i) ≤ scales (f x) i := by
  induction i with
  | zero => exact Nat.le_refl (f x)
  | succ i ih =>
    rw [scales, scales]
    exact Nat.le_trans (swap _) (grow ih).2
theorem both {x y i j : Nat} (h : x ≤ y) (s : i ≤ j) :
    scales x i ≤ scales y j := by
  induction j generalizing i with
  | zero =>
    have z : i = 0 := by omega
    rw [z]; exact h
  | succ j ih =>
    rw [scales]
    cases i with
    | zero => exact Nat.le_trans (ih (i:=0) (by omega)) (free _)
    | succ i => rw [scales]; exact (grow (ih (by omega))).2

inductive Trace (seed : Nat) : Nat → Nat → Nat → Prop where
 | begin {x} : x ≤ seed → Trace seed 0 0 x
 | plain {i p x y} : Trace seed i p x → y ≤ f x → Trace seed (i+1) p y
 | take {i p x y} : Trace seed i p x → y ≤ m (f x) → Trace seed (i+1) (p+1) y

theorem shift {i p x : Nat} (h : i + 1 ≤ 1685)
    (r : x ≤ scales (340000+370*i) p) :
    f x ≤ scales (340000+370*(i+1)) p := by
  apply Nat.le_trans (grow r).1
  apply Nat.le_trans (through _ _)
  exact both (by unfold f; omega) (Nat.le_refl _)

theorem pay {i p x : Nat} (s : Trace 340000 i p x) (h : i ≤ 1685) :
    x ≤ scales (340000+370*i) p := by
  induction s with
  | begin a => exact a
  | plain _ z ih => exact Nat.le_trans z (shift h (ih (by omega)))
  | take _ z ih =>
    rw [scales]
    exact Nat.le_trans z (grow (shift h (ih (by omega)))).2

def ok (x : Nat) : Prop := 4473933*x+256*268435456 < 2147483647*268435456
theorem lowMany : scales (340000+370*1685) 59 = 47519049370 := by decide +kernel
theorem many : scales (340000+370*871) 66 = 117726776375 := by decide +kernel
theorem meter (p t q : Nat) (paid : t+37*q ≤ 1685)
    (gates : p ≤ 6+2*q+(q+1)/2)
    (space : p ≤ 1+(t+11)/12) :
    (t ≤ 1685 ∧ p ≤ 59) ∨ (t ≤ 871 ∧ p ≤ 66) := by omega

theorem signed {p t q x : Nat} (s : Trace 340000 t p x)
    (paid : t + 37*q ≤ 1685)
    (gates : p ≤ 6+2*q+(q+1)/2) (space : p ≤ 1+(t+11)/12) : ok x := by
  have h := pay s (by omega)
  unfold ok
  rcases meter p t q paid gates space with ⟨a,b⟩|⟨a,b⟩
  · have z := Nat.le_trans h (both (show 340000+370*t ≤ 340000+370*1685 by omega) b)
    rw [lowMany] at z
    omega
  · have z := Nat.le_trans h (both (show 340000+370*t ≤ 340000+370*871 by omega) b)
    rw [many] at z
    omega

theorem toll (q visits : Nat) (a : 2*visits ≤ q+2) :
    3+2+2*q+visits ≤ 6+2*q+(q+1)/2 := by omega
theorem close (a b c d : Int) (a1 : d-15 ≤ a) (a2 : a+12 ≤ b) (a3 : b+12 ≤ c)
    (a4 : c ≤ d) : False := by omega
theorem history (i q n : Nat) (early : 171 ≤ i)
    (prior : i ≤ n) (total : n+37*q+1056 ≤ 2886+25) :
    (n+1-i) + 37*q ≤ 1685 := by omega
theorem stroke (x dx : Int) (left : x ≤ 820) (slip : dx ≤ 1+11+5) :
    x+dx < 844 := by omega
theorem cave (p j : Int) (d : j ≤ 3) (moves : 1000*p ≤ 1000+2217*j) :
    p ≤ 7 := by omega

-- Actual use day, not request date. Unique affected request.
theorem window (m d a : Int) (before : m ≤ d) (hit : d ≤ m+5)
    (pending : a+1 ≤ m) (early : m ≤ a+10) : d-15 ≤ a ∧ a < d := by omega
theorem head (a b c d : Int) (lo : d ≤ a) (h1 : a+12 ≤ b)
    (h2 : b+12 ≤ c) (hi : c ≤ d+17) : False := by omega
theorem tail (a b d : Int) (lo : d ≤ a)
    (h1 : a+12 ≤ b) (hi : b ≤ d+9) : False := by omega
theorem entrance (first last n : Nat) (spec : first+12*last+1 ≤ n) :
    last+1 ≤ (n+11)/12 := by omega
~~~~~~

<a id="src-echo-plate-py"></a>
## echo_plate.py

[回到本节](README.md)

~~~~~~python
"""Orthogonal checks for Wick. Reconstruct all saturated casts by putting
integer centres in the chambers; do not use interval splitting here."""
from fence_pass import *
def zone5():
    need(dict([(k,border(k))for k in FRONT])=={
        '1':(4,316,-180,0),'2':(244,556,4,184),'3':(500,812,188,368),
        '4':(740,1052,372,552),'3b':(876,1188,556,736)},'zone')
    for k in FRONT:
        for x,y in city[k]['spawns']:
            need(atW(x,-y,11) and all(not coll(w,x,-y,11) for w in optW(k)), 'spawn '+k)
        for l,r,g in shelves(k):
            # No active body supported on a slightly lower surface may be snapped
            # half way to a slat by the DashUpdate that precedes the coroutine.
            for x in range(l+1,r):
                for q in range(g-6,g):
                    need(not atW(x,q) or atW(x,q-1),'paired floors')
                    for v in field(k):
                        a,z,b,h,t=v
                        if t=='zipMover':
                            need(r<=a or l>=z+72,'shelf over car')
                        elif a<x<z:need(b!=q,'partial snap')
    return {k:city[k]['spawns']for k in FRONT}
def flatW(k,m,x,g,h):
    rising=any(a<x<z and g==b for a,z,b in shelves(k))
    return (rising or not insideQ(k,g-1,m,x,h)) and insideQ(k,g,m,x,h)
def echo5(k,reference):
    r=set();other=set();n=0;l,e,b,t=border(k)
    # Build one line for each height of every obstacle and every potentially
    # distinct support. The tile grid itself supplies the multiple-of-8 tops.
    @functools.cache
    def row(g,h,bodies):
        a=[]
        def ground(x):return flatW(k,bodies,x,g,h)
        start=None;accept=False
        for x in range(l-1,e+2):
            if insideQ(k,g,bodies,x,h):
                if start is None:start=x
                if ground(x):accept=True
            elif start is not None:
                if accept:a.extend([(-1,start),(1,x-1)])
                start=None;accept=False
        return a
    for m in optW(k):
        for g in set(range(((b-15+7)//8)*8,t-2,8)) | {a[2]for a in m}:
            # Some 6/11 clearance and floor queries can see bodies off the
            # ground level. Include all these shapes for the relevant rows.
            vs=tuple(a for a in m if a[2]>=g-5 and a[2]-a[3]<g+11)
            for h in (6,11):
                n+=1
                for d,x in row(g,h,vs):
                    if h==6:
                        r.add((d,x,g))
                    elif insideQ(k,g,vs,x+d,6):
                        for y in range(g-5,g+1):
                            # Permit a floor below without requiring a free
                            # trajectory to it, as in the outer envelope.
                            if insideQ(k,y,vs,x,6)and flatW(k,vs,x,y,6):other.add((d,x,g,y))
    arcs=reference['wall'];pairs=reference['duck']
    need(sorted(r)==arcs and sorted(other)==[o[:4]for o in pairs],'independent row '+k)
    return [n,row.cache_info().misses,len(r),len(other)]
def backW(k,d,x,g):
    # True tick of the FIRST horizontal retreat. Positions after retreat
    # are tested even if there would already be a loss of the account.
    v=6 if k!='4' else 7 if d>0 else 11
    need(x%8==4,'first-wall alignment')
    cnt=0
    bodies=[field(k),[]]if k=='3b' else [[]]
    for m in bodies:
        for y in range(g-2,g+8):
            for h in (6,11):
                if not insideQ(k,y,m,x,h):continue
                # Cannot force a horizontal unDuck, or a ceiling slip
                # when x is still aligned.
                for hh,s in ((11,y),(h,y+1)):
                    if not insideQ(k,s,m,x,hh):
                        need(all(not insideQ(k,s,m,u,hh)for u in range(x-5,x+6)),'step')
                for step in range(v+1):
                    u=x-d*step
                    if not insideQ(k,y,m,u,h):
                        need(step==1,'reset at another wall')
                        break
                    need(not(k=='4' and 844<u<948 and y+11>456 and y<480),'motor')
                    need(not any(a<u<z and y>p-6 and y-h<p for a,z,p in bounces(k)), 'spring')
                    cnt+=1
    return [d,x,g,v,cnt]
def limits5(e):
    out={}
    for k in FRONT:
        w=e['shots'][k]
        ray=echo5(k,w)
        backs=[backW(k,d,x,g)for d,x,g in w['wall']]
        out[k]=dict(rays=ray,back=backs)
    return out
if __name__=='__main__':
    print(zone5())
    print({k:o['rays']for k,o in limits5(burner()).items()})
~~~~~~

<a id="src-fence5-py"></a>
## fence5.py

[回到本节](README.md)

~~~~~~python
"""Full-power impact analysis on the first five rooms. Grid arithmetic only."""
from wick_map import *
from bisect import bisect
FRONT=('1','2','3','4','3b')
def early_edges():
    adj=cert('bubblegate')['cut']['adj']
    out=[(k,sorted(adj[k]))for k in FRONT]
    need(all(set(adj[k])<=set(FRONT+('5',)) and k not in adj[k] or k=='1'and set(adj[k])<={'1','2'}for k in FRONT),'subgraph')
    need([k for k in FRONT if '5'in adj[k]]==['3b'],'last door')
    for k in FRONT:
        r=city[k]
        need(not r['triggers']and set(e['type']for e in r['entities'])<={'goldenBerry','strawberry','jumpThru','spikesLeft',
               'spikesUp','spikesRight','wire','zipMover','spring','crumbleBlock'},'objects')
        l,e,b,t=border(k)
        # Every living ready upright body, both heights, both sides.
        need(all(not atW(x,g)for g in range(b-15,t-2)for x in (l-1,l,e,e+1)),'curtain '+k)
        c=cert('landmarks')['conditionedRoof'][k]
        need(c['ok']and c['survivingFootAtLeast']==-t+3,'altitude')
    need([k for k in FRONT if case(k,'zipMover')]==['4']and [k for k in FRONT if case(k,'crumbleBlock')]==['3b'],'sum')
    need([k for k in FRONT if bounces(k)]==['2'],'springs')
    need(field('4')==[(844,876,472,16,'zipMover')] and case('4','zipMover')[0]['nodes']==[[920,-480]],'carrier')
    return out
def optW(k):
    if k=='4':
        for x in range(848,921):
            for g in range(472,481):yield ((x-4,x+28,g,16,'zipMover'),)
    else:
        b=field(k)
        for bits in range(1<<len(b)):yield tuple(w for i,w in enumerate(b)if bits>>i&1)
def rangesW(a):
    u=[]
    for j in a:
        if u and u[-1][-1]==j-1:u[-1][-1]=j
        else:u.append([j,j])
    return u
@functools.cache
def tilecut(k,g,h):
    l,r,_,_=border(k)
    return tuple(map(tuple,rangesW(x for x in range(l-72,r+73) if atW(x,g,h))))
@functools.cache
def base_pts(k,g):
    l,r,_,_=border(k)
    if g%8:return []
    return rangesW(x for x in range(l,r+1) if atW(x,g)and not atW(x,g-1))
def supportsW(k,g,m):
    return base_pts(k,g)+[(x+1,z-1)for x,z,t in shelves(k)if t==g]+[(x+1,z-1)for x,z,t,h,w in m if t==g]
def usableW(k,g,h,F):
    intervals=tilecut(k,g,h)
    for x,z,t,p,_ in F:
        if t-p>=g+h or t<=g:continue
        out=[]
        for a,b in intervals:
            if a<=x:out.append((a,min(b,x)))
            if b>=z:out.append((max(a,z),b))
        intervals=out
    return intervals
def coll(m,x,g,h):
    return any(l<x<r and t-p<g+h and g<t for l,r,t,p,w in m)
def insideQ(k,g,m,x,h):
    return atW(x,g,h)and not coll(m,x,g,h)
def stopW(k):
    origins=0;cases=set();late=set();patterns=0
    l,r,b,t=border(k)
    for m in optW(k):
        patterns+=1
        levels=set(range(((b-15+7)//8)*8,t-2,8)) | {z for a,d,z,i,n in m}
        # The slat align on the dash update can buy a new board top; it too is a grounded level.
        need(all(not (z%8) for a,d,z in shelves(k)),'board')
        for g in levels:
            ground=supportsW(k,g,m)
            if not ground:continue
            for h in (6,11):
                for xl,xr in usableW(k,g,h,m):
                    sources=[(max(a,xl,l),min(z,xr,r)) for a,z in ground if max(a,xl,l)<=min(z,xr,r)]
                    if not sources:continue
                    origins+=sum(hi-lo+1 for lo,hi in sources)
                    for d,x in ((-1,xl),(1,xr)):
                        need(l<=x<=r and insideQ(k,g,m,x,h) and not insideQ(k,g,m,x+d,h),'curtain')
                        # If already short, cannot shrink at an obstruction.
                        if h==11:
                            if not insideQ(k,g,m,x+d,6):continue
                            # DuckFreeAt is the sole non-horizontal way to preserve the giant
                            # component past MoveH. Next require an actual vertical hit.
                            for j in range(6):
                                if not any(a<=x<=z for a,z in supportsW(k,g-j,m)):continue
                                late.add((d,x,g,g-j,coll(m,x+d,g,11)))
                            continue
                        need(x%8==4 and not coll(m,x+d,g,h),'witness wall')
                        sources=[(a,z) for a,z in sources]
                        cases.add((d,x,g))
                        if k=='4' and d==-1 and x==820 and g>=472:
                            need(all(a>844 for a,z in sources),'revisit from left')
    return dict(patterns=patterns,starts=origins,wall=sorted(cases),duck=sorted(late))
def pilot():
    print(early_edges())
    for k in FRONT:
        a=stopW(k)
        print(k,a['patterns'],a['starts'],len(a['wall']),a['duck'][:10])
        if k=='4':print(a['wall'])
if __name__=='__main__':pilot()
~~~~~~

<a id="src-fence-pass-py"></a>
## fence_pass.py

[回到本节](README.md)

~~~~~~python
from spark5 import *
def lowerW():
    # Last down through each known return need not be the first attempt.
    ret={}
    for first,new in zip(FRONT,FRONT[1:]):
        f=cert('landmarks')['firstFrontiers'][new][0]
        a,z=f['floorX'][0];l,r,b,t=border(new);hi=border(first)[3]
        need(hi==b-4 and f['source']==first and f['mode']=='U','return')
        inside=city[first]['x']+city[first]['width']
        need(rangesW(x for x in range(l,inside)if any(atW(x,g)for g in range(b-12,b)))==[[a,z]],'hole '+new)
        # All routes into the down opening must have triggered by the
        # first strict low encounter. Others are separated even at side-overshoot.
        cnt=0
        for h in (6,11):
            for x in range(a,z+1):
                for g in range(b-12,b):
                    need(atW(x,g,h)and atW(x,g-4,h) and first in roomat(x,2*g+h-24),'purchase')
                    need(atW(x,hi-12,h),'target')
                    cnt+=1
        # From below the right portion cannot feed in laterally.
        cuts=[]
        for x in range(z+1,r-6):
            if not any(atW(q,g) for q in range(x,x+7)for g in range(b-25,b+1)):
                cuts.append(x)
        need(len(cuts)>0,'roof band')
        # Widen this if there is furniture at the bottom.
        need(all(g-h>=b+6 for x,y,g,h,v in field(new))and all(g>=b+6 for x,y,g in shelves(new)+bounces(new)),new)
        ret[new]=[a,z,cnt,cuts[0]]
    return ret
def earlyW():
    c=cert('tumbler')['inputs']
    seat=c['rest'][-2]
    # Don't use any unprotected signed side price here.
    need(c==oldPressure.predecessor.reservation()and seat==214 and c['tail']==[477,512,521],'unsigned suffix')
    pp=cert('passgraph')['prefix']['parts']
    need(pp==[77,78,85,64,84,66]and cert('isthmus')['bill']['to9']==513,'terms')
    need(66+513+min(c['tail'])==1056,'reserve')
    return dict(range=c['tail'],old=c['rest'],cover=1056)
def verifyTerm():
    b=burner();h=machine();q=short5();inlets=lowerW()
    a=earlyW();t=highWindow()
    need(t['max']==[24,797,66,68,66,631182,112200578280,277470102]and t['earliest']==171,'first')
    need(min(o[-1]for o in t['ledger'])>0,'rows')
    return dict(maps=b,slopes=h,shaft=q,admission=inlets,rest=a,begin=t)
if __name__=='__main__':print(verifyTerm()['admission'])
~~~~~~

<a id="src-spark5-py"></a>
## spark5.py

[回到本节](README.md)

~~~~~~python
"""Numerical pressure cannot be maintained up to the first 5.
This is a representability lemma, not an improvement in a movement price."""
from fence5 import *
sys.path.insert(0,str(P/'fuse'))
import fuse_meter as oldPressure
BOUND_W=340000
def burner():
    out=early_edges()
    need(all((q['x']|q['y']|q.get('width',8)|q.get('height',8))%8==0
               for f in FRONT for q in city[f]['entities'] if q['type'] in ('zipMover','crumbleBlock','jumpThru')),'alignment')
    s={k:stopW(k)for k in FRONT}
    holes=[(k,*t)for k,row in s.items()for t in row['duck']]
    need(holes==[('1',1,44,-24,-24,False),('2',-1,292,160,160,False)],'late')
    props=[]
    for k,d,x,g,R,_ in holes:
        need(g==R and atW(x+d,g) and not atW(x+d,g,11),'hitbox')
        need(not near_things(k,x,g),'mouth')
        needle=x
        while atW(needle+d,g):needle+=d
        need((d,needle,g)in s[k]['wall'],'new ray')
        props.append((k,x,needle,g))
    releases=[]
    for k,v in s.items():
        for d,x,g in v['wall']:
            if k=='4' and x==820 and g>=472:
                need(d==-1 and 472<=g<480,'car left')
                releases.append([d,x,g])
                continue
            l,r,b,t=border(k)
            need(l<=x<=r and b-15<=g<=t-3 and not near_things(k,x,g),('stamp',k,x,g))
            # Need more than five of effective rise and more than four down.
            need(all(not atW(x+d,y)for y in range(g-4,g+8)),('wall',k,x,g,d))
            if k=='4':
                # Even a move against the wall's stored sign cannot reach the car
                # (only its shallow end at 964 might raise a concern).
                need(x<=820 or x>=964,'4')
                need(all(atW(x,g,h)and
                    all(not(atW(x-d*u,g,h)and not atW(x-d*(u+1),g,h))for u in range(1,12))
                    or not atW(x,g,h)for h in (6,11))if x==964 else True,'reverse')
    need(releases==[[-1,820,g]for g in range(472,480)],'special')
    # invariant across the only productive height in 4
    count=0
    for g in range(345,578):
        for h in (6,11):
            for x in range(820,840):
                need(not atW(x,g,h)or atW(x+1,g,h),'trap')
                if x<825:need(not atW(x+1,g,h)or atW(820,g,h),'anchor')
                count+=1
    need(820+1+11+5<844 and 964-11-5>=948,'motion')
    return dict(graph=out,shots=s,western=releases,late=props,eastBlock=count)
def machine():
    oldPressure.ceilings()
    need(BOUND_W==340000,'assumption')
    big=BOUND_W*1000//1201-1000
    extent=[min(x for x,y in tiles)*8,(max(x for x,y in tiles)+1)*8]
    width=extent[1]-extent[0]
    need(extent==[-24,4224] and big*dtw-2>width+12,'blast')
    # width24 in H, every vector of the diagonal zip
    y0,y1=472,480;maxima=[]
    a=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(P/'gateway/zipaudit.ps1')],check=True,capture_output=True,text=True).stdout)
    for rate in (2,0.5):
        levels=[R(v['e'])for v in a if v['s']==rate]
        peak=lambda p:max(math.ceil((p*(v-u)+R(1,32))/dtw) for u,v in zip(levels,levels[1:]))
        maxima.append([peak(y1-y0),peak(72)])
    need(maxima[0][0]<=28 and maxima[1][0]<=28 and maxima[1][1]<=60,'slope')
    need(3*(133*dtw+R(1,10000))<7 and 3*16*dtw*2<2,'height')
    need((260+250)*R(5,4)*dtw<11 and (260+60)*R(5,4)*dtw<7,'reverse')
    need(480+5+10*5+8<547 and 456-5-10*5-8>372,'old influence')
    need(340000*R(1000,1201)-1000>205000,'large')
    return dict(map=extent,speed=big,ceilings=maxima)
def short5():
    t=736
    f=cert('landmarks')['firstFrontiers']['5']
    need(f==[dict(source='3b',dest='5',mode='U',floorX=[[1052,1076]],readyFloorY=[-741,-741],
        integerProvedBeforeThisFirstGate=True)],'shaft')
    need(shelves('5')==[(1044,1084,752),(1308,1340,752)],'launch')
    # Last moving ray in 3b, fifth check of 5. The board is not solid in X.
    count=0
    for h in (6,11):
        for g in range(t-16,t+16):
            for x in range(1047,1082):
                need(atW(x,g,h)==(1052<=x<=1076),'shaft')
                count+=1
    need(all(g<=680 for x,u,g,h,p in field('3b')),'static height')
    need(5+(105+40)*dtw*4+R(1,2)+R(1,1000)<16 and 5*16<105,'stay')
    need(5*(105+40)*dtw+R(1,2)<13 and 24+1076+12<1124,'no lift')
    need(2*6<24 and (600-41)*dtw>9,'block')
    # A very large *new* amount after an Up is from the old stored
    # sign; otherwise just allow five ordinary steps from a 900 seed.
    seed=oldPressure.digits(900,5,5)[-1]
    need(seed<1500,'five')
    return dict(face=f,stable=count,peak=seed,credit=1500)
def highWindow(begin=900,limit=2886,seats=1056,extra=25,B=BOUND_W):
    # A is the first read that can go above B. Use raw amounts thereafter,
    # including real factors only, not already unused permissions.
    a=oldPressure.digits(begin,0,420)
    start=next(i for i,x in enumerate(a)if x>B)
    n=limit-seats+extra
    rows=[]
    for q in range(n//37+1):
        room=n-37*q
        t=room-start+1
        if t<=0:break
        clocks=1+(t+11)//12
        # At most three at the head, two at tail, one visit to 4 per two transfers.
        cap=3+2+2*q+(q+2)//2
        j=min(cap,clocks)
        total=B
        for _ in range(t):total=oldPressure.grow(total,360)
        raw=total
        for _ in range(j):total=oldPressure.inc(total)
        rows.append([q,t,cap,clocks,j,raw,total,int(2147483647-256-total*dtw)])
    return dict(earliest=start,ledger=rows,max=max(rows,key=lambda v:v[-2]))
if __name__=='__main__':print(burner()['late'],machine(),short5(),highWindow()['max'])
~~~~~~

<a id="src-verify-wick-py"></a>
## verify_wick.py

[回到本节](README.md)

~~~~~~python
"""Chapter arithmetic at the front. Graph time is always *remaining*
unsigned time, not obtained by applying a price to an unprotected suffix."""
from echo_plate import *
from fractions import Fraction
import inspect
def debts5():
    source=['fuse','tumbler','sieve','landmarks','bubblegate','passgraph','isthmus','escapement5','wash6b']
    receipts={k:sh(P/k/'certificate.json')for k in source}
    need(receipts['wash6b']=='7a399379b51b229cb27f9af37181208871a4787d160e97bcc7e0c495e2063031','Wash')
    need(receipts['fuse']=='460408b496b7f2a4307a2cb10f0c3666a9ca7e4d1ea43dbffd20a4b4053b46e1','Fuse')
    ext=cert('iris1')['engine']
    need(all(sh(KB/(k+'.cs'))==x for k,x in ext.items()),'game')
    other=['CrumblePlatform','Spring','ZipMover','Solid','JumpThru','DashBlock','Session']
    engine={**ext,**{k:sh(KB/(k+'.cs'))for k in other}}
    inputs=[P/'gateway/zipaudit.ps1',P/'fuse/fuse_meter.py',P/'tumbler/ranges.py',Path(inspect.getsourcefile(atlas))]
    return dict(stamps=receipts,engine=engine,
                gates={str(f.relative_to(P)).replace(chr(92),'/'):sh(f)for f in inputs},
                tiles=hashlib.sha256(json.dumps(sorted(tiles)).encode()).hexdigest(),
                native={k:city[k]for k in FRONT+('5',)})
def ring5(t,excused=0):
    # Independent closed upper cuts for each number of swept doors.
    tape=t['ledger']
    need(len(tape)==46 and t['earliest']==171,'bands')
    lo=0;worst=0
    for q,r in enumerate(tape):
        i,j,cap,clk,n,base,m,margin=r
        T=1685-37*q
        need((i,j,cap,clk)==(q,T,6+2*q+q//2,1+(T+11)//12),'integer')
        n2=min(cap+excused,clk)
        x=340000
        for _ in range(T):
            x=math.ceil(Fraction(100001,100000)*x)+360
        need(x==base<=340000+370*T,'daily rate')
        for _ in range(n2):
            x=math.ceil(Fraction(1201,1000)*x)
        need(4473933*x+256*268435456<2147483647*268435456,'pressure range '+str(q))
        need(n==min(cap,clk) and 0<margin==int(2147483647-256-m*dtw),'threshold')
        if excused==0:need(x==m,'factor')
        if x>worst:lo=q;worst=x
    return [lo,worst]
def anchors5():
    a=oldPressure.digits(900,0,171)
    need(a[170:]==[335828,341469] and max(a[:171])<340000,'warm')
    need(1000*(133*dtw+Fraction(1,10000))<2217,'rise')
    clocks=[oldPressure.waits(x)for x in (.06,.1,.2,.25)]
    need(clocks==[4,6,12,15],'clocks')
    f=cert('escapement5')['bill']
    h=cert('wash6b')['parent']['bill']
    need(f['first5']==604 and h['first6']==738 and h['lower']==2351,'ancestry')
    need(2147483647-256-117726776375*dtw>185000000,'lean witness')
    return dict(warm=a[-2:],clocks=clocks,asOf=604,goalBudget=2886,moveAt=5,after=1500)
def challenges5(record):
    # Extra factor, loss of a terminal ray, omission of the two late starts
    # or an altered bound must not be accepted.
    import copy
    report={}
    def reject(tag,call,word):
        try:call()
        except Exception as ex:
            need(word in str(ex),'unexpected '+str(ex))
            report[tag]=str(ex);return
        raise AssertionError(tag)
    reject('one more',lambda:ring5(record['begin'],1),'pressure range 24')
    for k,group in [('1','duck'),('2','duck'),('3b','wall'),('4','wall'),('3','wall')]:
        z=copy.deepcopy(record['maps']['shots'][k]);z[group].pop()
        reject('remove '+k,lambda:echo5(k,z),'independent row')
    z=copy.deepcopy(record['begin']);z['ledger'][13][2]-=1
    reject('over-narrow',lambda:ring5(z),'integer')
    return report
def wcheck(write=False):
    path=WICK/'certificate.json'
    need(not(write and path.exists()),'immutable')
    debts=debts5()
    care=verifyTerm()
    trials=ring5(care['begin'])
    origin=anchors5()
    geometric=zone5()
    echo=limits5(care['maps'])
    neg=challenges5(care)
    lean=chan.panes.proofs(write,WICK,'Charge.lean','Wick')
    files=['wick_map.py','fence5.py','spark5.py','fence_pass.py','echo_plate.py','verify_wick.py','Charge.lean','Wick.lean']
    data=dict(record=debts,bounds=care,tests=trials,applies=origin,spawns=geometric,
        echo=echo,reject=neg,proof=lean,gameAdvanced=False,
        sources={f:sh(WICK/f)for f in files})
    keep(path,json.loads(json.dumps(data)),write)
    print('Wick',trials,sum(len(o['back'])for o in echo.values()),'terms',len(lean),'negative',len(neg),sh(path))
if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--write',action='store_true')
    wcheck(args.parse_args().write)
~~~~~~

<a id="src-weather5-py"></a>
## weather5.py

[回到本节](README.md)

~~~~~~python
"""Calendar of possible large factors on the vertical lift in 5.
Candidate map phase tests only (no chamber price inferred)."""
from wet5 import *
@functools.cache
def rain5(v,Y=760,quiet=False):
    # moving down with no positive lift. Give everyone the *next* five zip motions.
    release=[];late=[]
    for d,x,g,kind in grid5(v,v):
        A=(d,x,g,kind)
        if edge('5',x,g)in ('S','U','void'):continue
        if kind=='late':late.append(A);continue
        if x==1332 and g in (888,896):continue
        if kind=='V':
            if v-g>=18 or g+5>=Y:release.append(A)
            continue
        if kind=='brick':continue
        # right lip or slab over the impact point
        if near_things('5',x,g)&1:
            release.append(A);continue
        z=-4
        if 1124<x<1164 and (g==v or g==744):
            z=min(-4,Y-g)
        if any(atW(x+d,g+j) for j in range(z,6)):release.append(A)
    return release,late
def atmo():
    a=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(P/'gateway/zipaudit.ps1')],check=True,capture_output=True,text=True).stdout)
    from fractions import Fraction as R
    return [[R(v['e'])for v in a if v['s']==q] for q in (2,.5)]
def zspread(d,y0,y1):
    h=[y0+(y1-y0)*t for t in d]
    # more than covers Lerp, memory, and rounding.
    return [range(math.ceil(x-0.52),math.floor(x+0.52)+1)for x in h]
def rainrange(u=760,v=840):
    hi,lo=atmo()
    return zspread(hi,u,v),zspread(lo,v,u)
def wet5(shift=0):
    go,back=rainrange()
    # 1st upward step is on day 0; positions here are indexed by paid world updates.
    # Up lasts 30, then 30 wait+1 coroutine, then 120, then 30 wait, 1 trigger and 7 idle.
    t=len(go)-1+30+1
    span=t+120+30+1+7
    active=[]
    # index i: after i moves, before or after player (give +1).
    for f in range(span):
        if f<43 or f>=span-6:
            active.append(['any']);continue
        active.append([])
        for fc in [f,f+1]:
            day=max(0,min(120,fc-t+1))
            for y in back[day]:
                z=min(back[min(day+5,120)])
                a,b=rain5(y,z)
                if a:active[-1].append('now')
                if b:active[-1].append('late')
    usable=set()
    for i,s in enumerate(active):
        if s:usable.add((i-1)%span)
        if 'any'in s or 'late'in s:
            usable.update((i-k)%span for k in range(2,11))
    return [int(i in usable)for i in range(span)],active
def rle(a):
    n=0
    for x,v in itertools.groupby(a):
        j=len(list(v))
        if x:yield n,n+j-1
        n+=j
def pack(a):
    i=0;z=[]
    while i<len(a):
        if a[i]:z.append(i);i+=12
        else:i+=1
    return z
if __name__=='__main__':
    o=set()
    for v in range(760,841):
        a,b=rain5(v,max(760,v-6))
        if a:o.add(v)
    print(sorted(o))
    a,b=wet5();print(len(a),sum(a),list(rle(a)))
    print(len(pack(a*12)),pack(a))
~~~~~~

<a id="src-wet5-py"></a>
## wet5.py

[回到本节](README.md)

~~~~~~python
"""First hypothesis test. Instant lethal carrier cut for the isolated vertical rail."""
from wick_map import *
def supports(k,extras=()):
    l,r,b,t=border(k)
    s=collections.defaultdict(set)
    for g in range(b-20,t+19):
        if g%8==0:
            for x in range(l,r+1,8):
                if atW(x,g) and not atW(x,g-1):s[g].add(x)
    for a,z,y in [*shelves(k),*extras]:
        for x in range(a+8,z,8):
            if atW(x,y):s[y].add(x)
    return s
def grid5(V,G=760):
    # Physical G is positive upwards. Faces F = solid at fixed tile centers
    # and V. Potential dash brick contact optional.
    k='5'
    W=field(k)
    vL,vR,_,vH,_=W[0];dL,dR,dY,dH,_=W[1]
    s=supports(k,((dL,dR,dY),(vL,vR,G)))
    hits=set()
    def empty(x,g,h=6):
        return atW(x,g,h)and not(vL<x<vR and g<V and g+h>V-vH)
    def ground(x,g):
        return (not empty(x,g-1,6))or any(l<x<r and g==h for l,r,h in [*shelves(k),(dL,dR,dY)])
    for g,items in s.items():
        for x in items:
            if not empty(x,g):continue
            for d in [-1,1]:
                for z in (6,11):
                    if not empty(x,g,z):continue
                    h=x
                    while True:
                        if h==(dL if d>0 else dR)and g<dY and g+z>dY-dH:
                            if z==6:hits.add((d,h,g,'brick'))
                        v=h+8*d
                        if not -64<v<4300:break
                        if not empty(v,g,z):
                            if z==6:
                                label='tile' if not atW(v,g) else 'V'
                            else:
                                if not empty(v,g) or not any(ground(h,g-j)for j in range(4)):break
                                label='late'
                            hits.add((d,h,g,label));break
                        h=v
    return sorted(hits)
def screen5(v,g,hot=False,inset=0):
    out=[]
    for d,x,y,kind in grid5(v,g):
        phase=edge('5',x,y)
        if phase in ('S','U','void') and not near_things('5',x,y)&2:continue
        assert phase=='',(d,x,y,phase)
        if kind=='late' or kind=='V':out.append((d,x,y,kind));continue
        if 1124<=x<=1164 and y-12-inset<=v<=y+23+inset:out.append((d,x,y,'car'));continue
        if kind=='brick':continue
        if y>=870 and x>=1300:
            # Full blockage through the spring's rise.
            if (d,x,y)in[(1,1332,888),(1,1332,896),(-1,1332,888)]:continue
        if hot:continue
        if near_things('5',x,y) or any(atW(x+d,y+j)for j in [*range(-4,0),*range(1,7)]):
            out.append((d,x,y,'rise'))
    return out
if __name__=='__main__':
    c=collections.defaultdict(list)
    for v in range(760,841):
        for d,x,g,lab in screen5(v,v):
            c[d,x,lab].append((g,v))
    for k,w in c.items():print(k,len(w),min(w),max(w))
~~~~~~

<a id="src-wick-map-py"></a>
## wick_map.py

[回到本节](README.md)

~~~~~~python
"""Atlas of possible obstruction points after a saturated ground multiplication.
Signs not fixed between rooms. This module does not need any reference tape.
"""
import sys,itertools,math,collections,functools,hashlib,json
from pathlib import Path
sys.setrecursionlimit(max(9200,sys.getrecursionlimit()))
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'wash6b'))
from verify_wash import *
WICK=Path(__file__).resolve().parent
_,city,_,tiles=atlas()
def case(k,e):
    return [q for q in city[k]['entities'] if q['type']==e]
@functools.cache
def border(k):
    r=city[k];l,t=r['x']+4,-r['y']
    return l,l+r['width']-8,t-r['height'],t
def freeW(x,g,F=tiles,h=6):
    for i in range((x-4)//8,(x+3)//8+1):
        for j in range((-g-h)//8,(-g-1)//8+1):
            if (i,j)in F:return False
    return True
@functools.cache
def atW(x,g,h=6):return freeW(x,g,h=h)
@functools.cache
def field(k):
    obs=[]
    for t in city[k]['entities']:
        if t['type'] in ('crumbleBlock','dashBlock','fallingBlock','zipMover','cassetteBlock'):
            obs.append((t['x']-4,t['x']+t['width']+4,-t['y'],t.get('height',8),t['type']))
    return obs
@functools.cache
def shelves(k):
    return [(t['x']-4,t['x']+t['width']+4,-t['y']) for t in case(k,'jumpThru')]
@functools.cache
def bounces(k):return [(t['x']-12,t['x']+12,-t['y'])for t in case(k,'spring')]
def roomat(x,g2):
    return [h for h,r in city.items() if r['x']<=x<r['x']+r['width']and -2*r['y']>=g2> -2*(r['y']+r['height'])]
def edge(k,x,g,h=6):
    l,r,b,t=border(k)
    # pure horizontal no post-bounce
    if x<l or x>r:
        loc=x+(-8 if x<l else 8)
        if b<g<=t-h and any(n!=k for n in roomat(loc,2*g+h)):return 'S'
        x=max(l,min(r,x))
        if 2*g+h>2*t and any(n!=k for n in roomat(x,2*g+h+24)):return 'U'
        if g<b-h-4:return 'void'
        return 'clip'
    if 2*g+h>2*t and any(n!=k for n in roomat(x,2*g+h+24)):return 'U'
    if g<b-h-4:return 'void'
    if g>t+24-h:return 'head'
    return ''
def near_things(k,x,g):
    # During the first four bank checks, allow all support and overhang
    # interactions including hyper and another jump.
    a=any(l<x<r and g<h<=g+22 for l,r,h in shelves(k))
    b=any(l-7<x<r+7 and g-8<=h<=g+15 for l,r,h in bounces(k))
    return int(a)+2*int(b)
def obsim(k,include=('crumbleBlock','dashBlock','fallingBlock','zipMover')):
    # Facing signs and every grounded y. Static obstacles are optional.
    # offers use X aligned after an exact H collision.
    F=[o for o in field(k) if o[-1] in include];r=set()
    l,e,b,t=border(k)
    for g in range((b-23)//8*8,t+26,8):
        boards=shelves(k)+[(a,d,h)for a,d,h,m,u in F]
        for x in range(l,e+1,8):
            if not atW(x,g) or (atW(x,g-1)and not any(u<x<v and g==h for u,v,h in boards)):continue
            for d in (-1,1):
                # Work out every possible blocking face on the ray
                z=x
                while True:
                    for u,v,h,m,Ck in F:
                        if z==(u if d>0 else v) and g<h and g+6>h-m:r.add((Ck,d,z,g))
                    if not atW(z+8*d,g):
                        r.add(('wall',d,z,g));break
                    z+=8*d
                    if z<=-64 or z>=4300:break
    return sorted(r)
def group(k,include=()):
    dst=collections.defaultdict(list)
    for kind,d,x,g in obsim(k,include):
        e=edge(k,x,g)
        h=near_things(k,x,g)
        if e in ('S','U','void') and not h&2:dst['camera'].append((kind,d,x,g));continue
        if h or e:dst['exception'].append((kind,d,x,g,h,e))
        else:dst['inert'].append((kind,d,x,g))
    return dst
def report(inc=()):
    for k in city:
        q=group(k,inc)
        if q['exception']:print(k,len(q['exception']),q['exception'][:8])
if __name__=='__main__':
    report(tuple(sys.argv[1:]))
~~~~~~
