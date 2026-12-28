# surge · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Surge.lean](Surge.lean)

- [Bounds.lean](#src-bounds-lean)
- [count_sand.py](#src-count-sand-py)
- [shelf_visit.py](#src-shelf-visit-py)
- [sq_event.py](#src-sq-event-py)
- [surge_bill.py](#src-surge-bill-py)
- [surge_echo.py](#src-surge-echo-py)
- [surge_events.py](#src-surge-events-py)
- [surge_shore.py](#src-surge-shore-py)
- [surge_watch.py](#src-surge-watch-py)
- [verify_surge.py](#src-verify-surge-py)

<a id="src-bounds-lean"></a>
## Bounds.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
namespace Surge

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

def grant (c z : Nat) := (100001*z+99999)/100000+c

theorem front (x : Nat) :
    grant 325 (grant 125 x) ≤ grant 125 (grant 325 x) := by unfold grant;omega
theorem pair (x : Nat) :
    grant 325 (m (grant 125 x)) ≤ grant 125 (m (grant 325 x)) := by unfold grant m;omega
theorem premove (c z : Nat) (c0 : 52 ≤ c) :
    grant c (m z) ≤ m (grant c z) := by unfold grant m;omega

theorem cut (n i t q h : Nat) (time : n+40*q+604+990 ≤ 2886)
    (used : i+t ≤ n+1) (admit : h ≤ q)
    (startA : h=q → i≥272) (startB : h+1=q → i≥196) (startC : i≥170) :
    t+40*h ≤ 1057 := by omega

theorem range (d want m : Int) (near : d - m ≤ 5) (active : m - want ≤ 10)
    (bef : want ≤ d) : d - 15 ≤ want ∧ want ≤ d := by omega

theorem idle (x y r : Int) (b : x ≤ 180) (a : 0 ≤ y) (full : 219 ≤ r) :
    x+12 ≤ r+y := by omega
theorem shortWait (x y : Nat) (early : x < 18) (openDoor : y ≥ 30) :
    x+12 ≤ y := by omega
theorem earliest (j p prev : Nat) (truth : prev+12 ≤ p)
    (launch : ∀ x, prev+12 ≤ x → x < j → x ≠ p) : j ≤ p := by
  by_cases a : p < j
  · exact False.elim ((launch p truth a) rfl)
  · omega
theorem atMostTwo (x y z n : Int) (endBefore : z < n)
    (x1 : x+12 ≤ y) (x2 : y+12 ≤ z) : x < n-16 := by omega
theorem atMostOne (x y n s : Int) (endBefore : y+12 ≤ n+s) (early : s<8)
    (prior : x+12 ≤ y) : x<n-16 := by omega
theorem costTail (base j c : Int) (lead : base ≤ j)
    (n s : Int) (pay : j+12*c+12 ≤ n+s) :
    base+12*(c+1) ≤ n+s := by omega
theorem compose (a b k v n w : Nat)
    (left : a ≤ k) (right : b ≤ v)
    (acc : n ≤ a + b) (span : k+v ≤ w) : n ≤ w := by omega

def needed (h : Nat) : Nat :=
  if h=1 then 1047 else if h=2 then 1023 else if h=3 then 943 else
  if h=4 then 919 else if h=5 then 869 else if h=6 then 819 else 781
theorem tour (h : Nat) (stay : 0<h) : 1059 ≤ needed h + 40*h := by
  unfold needed
  repeat' first | omega | split
theorem cash (p t h : Nat) (stay : 0<h)
    (fee : t+40*h ≤ 1057) (visit : 67 ≤ p → needed h ≤ t) :
    p ≤ 66 ∧ t ≤ 1017 := by
  have z := tour h stay
  omega
theorem many : scales (340000+370*1017) 66 = 127329522937 := by decide +kernel
theorem safe {x p t h : Nat} (tr : Trace 340000 t p x) (stay : 0<h)
    (fee : t+40*h ≤ 1057) (visit : 67 ≤ p → needed h ≤ t) : ok x := by
  have z := cash p t h stay fee visit
  have a := pay tr (by omega)
  have b := Nat.le_trans a (both (show 340000+370*t ≤ 340000+370*1017 by omega) z.1)
  rw [many] at b
  unfold ok
  omega
~~~~~~

<a id="src-count-sand-py"></a>
## count_sand.py

[回到本节](README.md)

~~~~~~python
"""Price tests for weather. Not a geometry proof."""
from sq_event import *
from weather5 import pack,rle,rainrange
from functools import cache
def offers(mode=1):
 F=[0]*219;H=collections.defaultdict(list)
 _,v=rainrange()
 for f in range(219):
  day=max(0,min(120,f-60));u=min(v[min(120,day+5)])
  for g in v[day]:
   a=''
   if f<43 or f>=214 and mode>=2:a='hot'
   elif g in range(761,782) and u<=766 or g in range(825,841)and u<=830:a='wall'
   elif 803<=g<=823 and(g>=818 or u<=802):a='floor'
   elif g in range(782,787) and mode>=1:a='mouth'
   elif 798<=g<=802:a='mouth'
   if mode<=3:
    for d,x,z,w,s,e in gridS('5',(1128,g,0)):
     if z==g and w=='rock' and (x<1124 or x>1164):
      if any(atW(x+d,z+y)for y in range(-4,7)):a=a or 'other'
   if a:
    H[a].append(f)
    for j in range(2 if a=='mouth' else 1,11 if a=='mouth'or a=='hot' and mode==3 else 2):
     for r in range(0,2):F[(f-j+r)%219]=1
 _,x=rainrange(696,728);B=[0]*219
 for f in range(219):
  day=max(0,min(120,f-60))
  if f<43 or any(699<=g<=702 or 707<=g<=710 or 723<=g<=726 for g in x[day]):
   B[f]=B[f-1]=1
 return F,B
def head(a,n,first=18,end=16):
 # For every contiguous window: allow first few and last few days
 # to buy unconditionally and set a six-day worst lag elsewhere.
 clip=[0]*(n+1)
 for phase in range(len(a)):
  last=-12;q=0
  for i in range(0,n+1):
   # i mid days, length inclusive of left fringe.
   if i and last+12<i and (i<=first or a[(i+phase)%len(a)]):
    last=i;q+=1
   # last has 1-based index
   if i+end<=n:clip[i+end]=max(clip[i+end],q+max(0,(i+end-last)//12 if q else (end+11)//12))
 for i in range(end):clip[i]=(i+11)//12
 return clip
def lag0(clip):
 return [clip.index(i)for i in range(max(clip)+1)]
def fuse(A,B,n):
 D=[]
 for j in range(len(A)+len(B)-1):
  t=min(A[i]+B[j-i]for i in range(max(0,j+1-len(B)),min(j+1,len(A))))
  if t>n:break
  D.append(t)
 return D
def qp(rect,adjacent=None,n=1250,b=340000,front=18,back=16,fee=37,extra=0):
 if adjacent is None:adjacent=rect
 r=lag0(head(rect,n,front,back));a=lag0(head(adjacent,n,front,back))
 warm=next(i for i,x in enumerate(oldPressure.digits(1500,0,500))if x>b)
 cold=next(i for i,x in enumerate(oldPressure.digits(1500,500,500))if x>b)
 z=[0]
 Q=[]
 for q in range(1,12):
  z=fuse(z,r if q%2 else a,n)
  t=1292+extra-fee*q-(cold if q==1 else warm)+1
  p=min(sum(w<=t for w in z),1+(t+11)//12)
  x=b
  for _ in range(t):x=oldPressure.grow(x,52 if q==1 else 360)
  j=0
  while x*dtw+256<2147483647:x=oldPressure.inc(x);j+=1
  Q.append((q,t,p,j-1,j-p-1))
 return Q
if __name__=='__main__':
 for mode in [1,3,4]:
  a,b=offers(mode)
  print(mode,list(rle(a)),list(rle(b)),len(pack(a*10)),len(pack(b*10)))
  for f,h in ((18,16),(12,10)):
   print(f,h,qp(a,b,front=f,back=h)[:8])
~~~~~~

<a id="src-shelf-visit-py"></a>
## shelf_visit.py

[回到本节](README.md)

~~~~~~python
"""Pricing exploration. Durations & a one-sided cooldown."""
from count_sand import *
INF=100000
def kth(F,head,startCold,limit=100,count=12):
    # Price k (1…limit) requests in an unbounded room, no early departure at this stage.
    # First 'head' days unconstrained, charge on the first day of each new request.
    G=[]
    for c in range(count):
        g=[c-12]+[INF]*limit
        for rel in range(-int(not startCold)*(len(F)-1),head+12+1):
            u=c
            for i in range(1,limit+1):
                if u>=head:
                    while u<rel or not F[(u-rel)%len(F)]:u+=1
                if u<g[i]:g[i]=u
                u+=12
        G.append(g)
    return G
def arc(S,L,T=16):
    # prior minima for dates, next interest not before c.
    Z=[[INF]*12 for _ in range(len(S))]
    for i,R in enumerate(S):
        for c,u in enumerate(R):
            if u>=INF:continue
            for k in range(c+1):
                Z[i][k]=min(Z[i][k],u+c-k)
            g=L[c]
            for j in range(1,len(S)-i):
                r=Z[i+j]
                t=u+g[j]+12
                v=u+g[j-1]+24
                y=u+g[j-2]+36 if j>=2 else v
                for k in range(12):
                    z=t if 12-k>T else v if 24-k>T else y
                    if z-k<r[k]:r[k]=z-k
    return Z
def start0(lim=96):
    a=[[INF]*12 for _ in range(lim+1)]
    a[0][0]=0
    return a
def visitCosts(F,G,tail=7,seconds=12,na=96,sort='all'):
    import time
    h=18
    A=kth(F,h,False,na,1)
    B=kth(G,h,False,na,1)
    C=kth(F,seconds,True,na)
    D=kth(G,seconds,True,na)
    s1=start0(na);costs=[]
    def blend(x,y):return [[min(a,b)for a,b in zip(i,j)]for i,j in zip(x,y)]
    for q in range(1,10):
        if q==1:
            R=arc(s1,A,tail);Z=arc(s1,B,tail)
        else:
            R,Z=arc(Z,C,tail),arc(blend(R,Z),D,tail)
        # visits at most q. suffix with no uses pays nothing here.
        costs.append([min(r+z) for r,z in zip(R,Z)])
    return costs
def tally(costs,b=340000,fee=37,extra=0,B0=1500):
 warm=next(i for i,x in enumerate(oldPressure.digits(B0,0,500))if x>b)
 cold=next(i for i,x in enumerate(oldPressure.digits(B0,500,500))if x>b)
 Q=[]
 for q,z in enumerate(costs,1):
  t=1292+extra-fee*q-(cold if q==1 else warm)+1
  p=min(sum(w<=t for w in z),1+(t+11)//12)
  x=b
  for _ in range(t):x=oldPressure.grow(x,52 if q==1 else 360)
  j=0
  while x*dtw+256<2147483647:x=oldPressure.inc(x);j+=1
  Q.append((q,t,p,j-1,j-p-1))
 return Q
if __name__=='__main__':
 for mode in (1,2):
  F,G=offers(mode)
  for T in (7,12,16):
   P1=visitCosts(F,G,T,na=80)
   print(mode,T,tally(P1))
~~~~~~

<a id="src-sq-event-py"></a>
## sq_event.py

[回到本节](README.md)

~~~~~~python
"""Classify the necessary geometry of a giant *actual* multiplier in 5, 5z, 5a."""
import sys,functools,math,itertools
from pathlib import Path
sys.setrecursionlimit(max(9800,sys.getrecursionlimit()))
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'wick'))
from verify_wick import *
SURGE=Path(__file__).resolve().parent
def metal(k,a,b,c):
    if k=='5':
        return [(1124,1164,b,16,'V')]+([(1324,1356,784,32,'B')]if c else [])
    if k=='5a':return [(a-4,a+20,b,24,'H')]
    if k=='5z':return []
    raise NotImplementedError(k)
def cells(k):
    if k=='5':
        for g in range(760,841):
            for c in (1,0):yield (1128,g,c)
    if k=='5a':
        for g in range(696,729):
            for a in range(1456,1513):yield a,g,0
    if k=='5z':yield 0,0,0
@functools.cache
def heights(k):
    l,r,b,t=border(k)
    return tuple(range((b-15+7)//8*8,t+19,8))
@functools.cache
def plane(k,g,h,m):
    return usableW(k,g,h,m)
def gridS(k,coord):
    l,r,b,t=border(k)
    m=metal(k,*coord)
    for g in set(heights(k))|{z for a,b,z,h,q in m}:
        s=supportsW(k,g,m)
        if not s:continue
        for h in (6,11):
            mm=tuple(v for v in m if v[2]>g and v[2]-v[3]<g+h)
            for y,z in plane(k,g,h,mm):
                starts=[(max(a,y,l),min(u,z,r))for a,u in s if max(a,y,l)<=min(u,z,r)]
                if not starts:continue
                for d,x in ((1,z),(-1,y)):
                    # Intervals cut 72 columns from the camera. Find the actual
                    # solid or the map exterior, not the truncated endpoint.
                    while insideQ(k,g,m,x+d,h) and -32<=x<=4232:x+=d
                    ob=x+d
                    f=''
                    if not atW(ob,g,h):f='rock'
                    else:
                        for j in mm:
                            if coll((j,),ob,g,h):f=j[-1]
                    if h==6:
                        yield d,x,g,f,min(a for a,b in starts),max(b for a,b in starts)
                    elif insideQ(k,g,m,ob,6) and f:
                        for dy in range(6):
                            if any(a<=x<=u for a,u in supportsW(k,g-dy,m)):
                                yield d,x,g,'post_'+f,min(a for a,b in starts),max(b for a,b in starts)
                                break
def census(k):
    out=collections.defaultdict(set)
    for a,b,z in cells(k):
        for d,x,g,w,s,e in gridS(k,(a,b,z)):
            u=edge(k,x,g)
            if w.startswith('post')or not w:u+='_ask'
            if g==b and g:
                out[d,x,'platform',w,u].add(g)
            elif w in ('V','H'):out[d,g,'hit',w,u].add(b)
            else:out[d,x,'external',w,u].add(g)
    for k,v in sorted(out.items()):
        print(k,len(v),','.join(str(a)if a==b else f'{a}-{b}'for a,b in rangesW(sorted(v))))
if __name__=='__main__':
    for k in sys.argv[1:]:print('---',k);census(k)
~~~~~~

<a id="src-surge-bill-py"></a>
## surge_bill.py

[回到本节](README.md)

~~~~~~python
"""Numerical timing DP. Test demand: 66 *fresh* credited impulses,
with at most one additional preexisting multiplier. All times inclusive.
Use a pointwise envelope; meeting coordinates is not used as equivalence.
"""
from surge_events import *
import numpy as np
WIDTH=66
STEPS=12
EARLY=18
LATE=16
MAX=1057
INFQ=8000
def progS():
    d={k:dayS(k)for k in T5}
    need(d['5']['mask']==[[0,43],[69,119],[129,163],[169,180]] and
         d['5a']['mask']==[[0,43],[84,106],[145,155],[165,175]]
         and d['5z']['mask']==[],'calendars')
    for v in d.values():need(not v['mask']or 219-v['mask'][-1][1]>=12,'gap')
    return d
def envelopeS(mask,initial):
    # G[c,j]=minimum permissible zero-based date of event j in the
    # non-terminal portion (ignore the end date).
    gates=[any(a<=t<=b for a,b in mask)for t in range(219)]
    wait=[next(i for i in range(219)if gates[(j+i)%219])for j in range(219)]
    matrix=[]
    for c in range(1 if initial else STEPS):
        g=[c-STEPS]+[INFQ]*WIDTH
        for off in range(-218 if initial else 0,EARLY+STEPS+1):
            q=c
            for j in range(1,WIDTH+1):
                if q>=EARLY:
                    q=max(q,off)
                    q+=wait[(q-off)%219]
                if q<g[j]:g[j]=q
                q+=STEPS
        need(max(g)<INFQ and all(x+12<=y for x,y in zip(g,g[1:])),'time')
        matrix.append(g)
    return matrix
def envelopeRefS(mask,initial):
    # Tick sweep. Maintain the maximum number of charges through each
    # day, independently for every possible origin. Do not use next()
    # to align a greedy schedule.
    rel=np.arange(-218 if initial else 0,EARLY+STEPS+1)
    answers=[];n=0
    for c in range(1 if initial else STEPS):
        f=np.zeros((12,len(rel)),np.int16)
        marks=[c-STEPS]
        for i in range(INFQ):
            if i<c:continue
            age=i-rel
            fits=np.full(len(rel),i<EARLY)
            for a,b in mask:
                fits|=(age>=0)&(a<=age%219)&(age%219<=b)
            v=i%12
            f[v]=np.maximum(f[v-1],f[v]+fits)
            if np.max(f[v])>=len(marks):
                marks.append(i)
                if len(marks)>WIDTH:break
            n+=len(rel)
        need(len(marks)==WIDTH+1,'sweep')
        answers.append(marks)
    return answers,n
def clipS(g,j,s):
    # length with j demands; s counts days still closed at the new gate.
    # Last one or two may belong to the late window.
    c=g[0]+12
    if not j:return max(0,c-s)
    if 12-s>LATE:return g[j]+12-s
    if 24-s>LATE or j==1:return g[j-1]+24-s
    return g[j-2]+36-s
def singleS(matrix):
    # also verify with the literal cap on prefix and final 16 days.
    array=np.zeros((len(matrix),WIDTH+1,12),dtype=np.int64)
    s=np.arange(12)
    for c,g in enumerate(matrix):
        for j in range(WIDTH+1):
            array[c,j]=[clipS(g,j,k)for k in s]
            r=np.full(12,INFQ,dtype=np.int64)
            for l in range(max(j-2,0),j+1):
                # l prefix requests, j-l at end; ignore the prefix's ending
                # deadline even for a room too short to have a prefix.
                r=np.minimum(r,np.maximum(0,g[l]+12*(j-l+1)-s))
            # Reapply the last-window restriction for the two possible removals.
            expected=np.maximum(0,np.array([g[j-min(j,(LATE+k)//12)]+
                12*(min(j,(LATE+k)//12)+1)-k for k in s]))
            need(np.array_equal(array[c,j],expected)and np.all(r<=expected),'late')
    return array
def independentS(matrix):
    # Direct calculation for every length and allowed output delay. Capacity
    # at that length = maximum j respecting all spacing; a shorter prefix
    # cannot improve the optimum when the tail is freely scheduled.
    z=np.arange(0,2500)[:,None]
    s=np.arange(12)[None,:]
    m=z-12+s
    result=[]
    for c,g in enumerate(matrix):
        prefix=np.searchsorted(g[1:],np.minimum(m,z-LATE-1),side='right')
        # Maximum number in the free tail when ending as late as possible.
        first=np.maximum(z-LATE,np.asarray(g)[prefix]+12)
        hits=prefix+np.maximum(0,1+(m-first)//12)
        # In the j=0 case the inherited unavailability can't disappear.
        hits=np.where(c>z+s,-1,hits)
        v=[]
        for j in range(WIDTH+1):
            ok=hits>=j
            need(np.all(ok[-1]),'search reach')
            v.append(np.argmax(ok,axis=0))
        result.append(v)
    return np.asarray(result)
def appendS(price,single):
    z=np.full((WIDTH+1,12),INFQ,dtype=np.int64)
    for j in range(WIDTH+1):
        # s is an upper bound on the waiting time, not a requested real input.
        a=(price[j,:,None,None]+single[:,:WIDTH+1-j,:]).min(axis=0)
        z[j:]=np.minimum(z[j:],a)
    return z
def packS(spec,check=False):
    boxes={};gates={};ticks=0
    for label,k,initial in [('A','5',True),('B','5a',True),('C','5',False),('D','5a',False)]:
        mask=spec[k]['mask']
        m=envelopeS(mask,initial);gates[label]=m
        v=singleS(m)
        if check:
            ref,t=envelopeRefS(mask,initial)
            need(m==ref,'sweep '+k)
            r=independentS(ref)
            if not np.array_equal(v,r):
                w=np.nonzero(v!=r)
                x=tuple(map(int,np.array(w)[:,0]))
                raise ValueError(['tail',label,x,int(v[x]),int(r[x])])
            ticks+=t
        boxes[label]=v
    a,b=boxes['A'][0],boxes['B'][0];rows=[];detail=[]
    for h in range(1,7):
        x,y=int(a[WIDTH].min()),int(b[WIDTH].min())
        rows.append([h,x,y,min(x,y)+40*h])
        detail.append([a.tolist(),b.tolist()])
        # a is room 5. No adjacent a. b artificially includes every other vertex.
        a,b=appendS(b,boxes['C']),appendS(np.minimum(a,b),boxes['D'])
    return dict(first=gates,layers=detail,bounds=rows,checks=ticks)
def warmS():
    z={}
    for kind,screen in [('Z',[52]*272),('H',[325]*42+[125]*154),('F',[360]*170)]:
        # grow each available age independently, also check by the date of
        # the last granted mark.
        dp=[1500]*1+[0]*11;w=[1500]
        for i,c in enumerate(screen,1):
            nxt=[0]*12
            nxt[11]=oldPressure.inc(oldPressure.grow(dp[0],c))
            for j,x in enumerate(dp):
                if x:
                    h=max(0,j-1)
                    nxt[h]=max(nxt[h],oldPressure.grow(x,c))
            dp=nxt
            p=w[max(i-12,0)]
            for u in screen[max(i-12,0):i]:p=(100001*p+99999)//100000+u
            y=max((1201*p+999)//1000,(100001*w[-1]+99999)//100000+c)
            need(y==max(dp)and y>w[-1],'clock')
            w.append(y)
        need(w[-2]<=340000<w[-1],kind)
        z[kind]=w
    return z
def lastS():
    sig=340000+370*1017
    for _ in range(66):sig=oldPressure.inc(sig)
    need(sig==127329522937 and int(2147483647-256-sig*dtw)==25320532,'room')
    p=oldPressure.inc(sig)
    need(p*dtw+256>2147483647,'probe')
    return dict(worst=sig,spare=25320532,extra=p)
if __name__=='__main__':
    d=progS();print({k:a[-2:]for k,a in warmS().items()},lastS())
    t=packS(d,True);print(t['bounds'],t['checks'])
~~~~~~

<a id="src-surge-echo-py"></a>
## surge_echo.py

[回到本节](README.md)

~~~~~~python
"""Reverse audit of the chamber profiles.
Scan from each integer-supported body, not from a coalesced interval."""
from surge_bill import *
def directS(k):
    l,r,b,t=border(k)
    levels=range(b-15,t-2)
    floor={}
    for g in levels:
        for h in (6,11):
            floor[g,h]=[x for x in range(l,r+1)if atW(x,g,h) and
                (not atW(x,g-1,h) or any(a<x<e and g==z for a,e,z in shelves(k)))]
    @functools.cache
    def line(g,h,bodies):
        A=set(floor[g,h]);out=set()
        for a,z,y,p,q in bodies:
            if y==g:A.update(range(max(l,a+1),min(r+1,z)))
        # scan all tiles in the band plus the lateral passages
        if not A:return ()
        row=[];anchored=False;start=None
        def body(x,y,v):
            return next((q for a,z,j,p,q in bodies if a<x<z and y<j and y+v>j-p),None)
        for x in range(l-240,r+241):
            kind='rock'if not atW(x,g,h)else body(x,g,h)
            if kind:
                if anchored:row.append((start,x-1))
                anchored=False;start=None
            else:
                if start is None:start=x
                if x in A:anchored=True
        need(not anchored,'right clearance')
        for lo,hi in row:
            for d,x in ((-1,lo),(1,hi)):
                y=x+d
                q='rock' if not atW(y,g,h)else body(y,g,h)
                need(q,'left gap')
                if h==6:out.add((d,x,g,q));continue
                if not atW(y,g)or body(y,g,6):continue
                # Need support under the end position after the crouch.
                for v in range(g-5,g+1):
                    if (x in floor.get((v,6),[])or any(a<x<z and u==v for a,z,u,p,f in bodies)):
                        out.add((d,x,g,'post_'+q));break
        return tuple(out)
    entries=0;projections=0
    for a,b in rayS(k):
        variants=[metal(k,a,b,c)for c in ([0,1]if k=='5'else[0])]
        S=set()
        for M in variants:
            for g in levels:
                if not floor[g,6]and not any(p[2]==g for p in M):continue
                for h in (6,11):
                    mm=tuple(p for p in M if p[2]>=g-5 and p[2]-p[3]<g+h)
                    S.update(line(g,h,mm))
        entries+=len(S)
        projections+=1
        w=set(groups(k,a,b))
        need(w==S,('rows',k,a,b,sorted(w^S)[:2]))
    return [projections,entries,line.cache_info().misses]
def inspectS():
    return {k:directS(k)for k in T5}
if __name__=='__main__':print(inspectS())
~~~~~~

<a id="src-surge-events-py"></a>
## surge_events.py

[回到本节](README.md)

~~~~~~python
"""Enumerate where a sustained high mark can actually be cashed.
Time relative to the very first request to move a zip (not rider contact).
"""
from surge_shore import *
@functools.cache
def ratiosS():
    u=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(P/'gateway/zipaudit.ps1')],
        check=True,capture_output=True,text=True).stdout)
    phases=tuple(tuple(Fraction(z['e'])for z in u if z['s']==v)for v in (2,.5))
    need([len(z)for z in phases]==[31,121],'moves')
    rate=[]
    for x in phases:
        need(x[0]==0 and x[-1]==1 and sorted(x)==list(x),'path')
        speed=lambda p:max(math.ceil((p*(b-a)+Fraction(1,32))/dtw)for a,b in zip(x,x[1:]))
        rate.append([speed(d)for d in (72,56,32,80)])
    need(rate[0][0]<=228 and rate[1][0]<=60,'slope')
    need(oldPressure.waits(.16)==10 and oldPressure.waits(.5)==30 and oldPressure.waits(.1)==6,'grace')
    need(Fraction(1201,1000)*(228+40)+2<325 and Fraction(1201,1000)*(60+40)+2<125,'per step')
    return phases,rate
@functools.cache
def orbitS(k):
    (a,b),_=ratiosS()
    l,u,H,V={'5':(1128,760,0,80),'5a':(1456,696,56,32)}[k]
    pulse=a[1:]+31*(Fraction(1),)+tuple(1-i for i in b[1:])+38*(Fraction(0),)
    need(len(pulse)==219 and 30+31+120+30+1+6+1==219,'period')
    def possible(z):
        return range(math.ceil(z-Fraction(52,100)),math.floor(z+Fraction(52,100))+1)
    path=tuple(tuple(itertools.product(possible(l+H*i),possible(u+V*i)))for i in pulse)
    need(all(path)and path[0]==path[-1]==((l,u),),'start')
    return path
def spanS(k,f):
    return [q for i in range(f,f+6)for q in orbitS(k)[i%219]]
@functools.cache
def groups(k,a,b):
    z=[(a,b,c)for c in ([0,1]if k=='5'else [0])]
    W={(d,x,y,w)for c in z for d,x,y,w,s,p in gridS(k,c) if y<=border(k)[3]-3}
    for d,x,y,w in W:
        need(w and x%8==4,('align',k,d,x,y,w))
        if w=='B':need((k,d,x)==('5',1,1324),'brick')
        if w=='V':need(k=='5'and (d,x)in ((1,1124),(-1,1164)) and y in (760,824),'side')
        if w.startswith('post_'):
            need(k=='5'and((w=='post_V' and y==760 and 782<=b<=786)
                or(w=='post_rock'and y==b and 798<=b<=802)),('post',d,x,y,w))
        if not border(k)[0]<=x<=border(k)[1]:
            need(w=='rock' and all(edge(k,x+j*d,y+r,h)=='S' for j in (0,1) for h in (6,11)
                for r in range(-4,5)),('move',k,d,x,y))
    return sorted(W)
def rayS(k):
    return sorted({(a,b)for a,b,z in cells(k)})
def chartS(k):
    n=0;Y=set();extra=set()
    for a,b in rayS(k):
        for d,x,y,w in groups(k,a,b):
            n+=1
            if w.startswith('post'):Y.add((d,x,y,w))
            if not border(k)[0]<=x<=border(k)[1]:extra.add((d,x,y))
    return dict(positions=len(rayS(k)),visits=n,clamps=sorted(extra),late=sorted(Y))
@functools.cache
def coldS(k,d,x,g):
    # Contact at X before next horizontal reverse. Every horizontal face
    # is on a multiple of eight except H. H is checked by position later.
    need(x%8==4,'aligned endpoint')
    n=7 if k=='5a'else 6
    B=k=='5z'and x==828 and g==920
    C=k=='5'and x==1332 and g in (888,896)
    hi=16 if B else 6
    # The one apparently low plate starts 16 above the collision. With h=11
    # it cannot add anything within 3 pre-bank movements.
    plates=[p-g for l,r,p in shelves(k) if l<x<r and g<p]
    need(all(distance>=16 for distance in plates),'plates')
    work=0
    for y in range(g-2,g+hi+1):
        for h in (6,11):
            if not atW(x,y,h):continue
            # First motion. Reverse cannot finish on a new opposing face.
            for j in range(n+1):
                u=x-j*d
                if not atW(u,y,h):
                    need(j==1,'other wall');break
                need(not any(a<u<b and y>z-6 and y-h<z for a,b,z in bounces(k))or B or C,'spring')
                work+=1
    if B:
        need(d==-1 and not any(atW(x-1,y)for y in range(g-4,g+19)),'well')
        need(all(atW(r,y,11)for y in range(g,g+19)for r in range(x,x+7)),'headroom')
    if C:
        if g==888:
            need(all(not atW(x-1,y)for y in range(g-2,g+7)),'west top')
        else:
            need(d==1 and all(atW(u,y,11)for y in range(g,g+7)for u in range(x-6,x+1)),'cap')
            need(52>3*16,'old V')
    return work
def ageS(k,f):
    # f=0 first upward call. f=180 the last call returning to the start.
    near=spanS(k,f)if k!='5z'else [(0,0)]
    lo=min(t[1]for t in near)
    hot=k!='5z' and 0<=f<=42
    exceptions=set()
    for a,b in (orbitS(k)[f]if k!='5z'else [(0,0)]):
        for d,x,g,w in groups(k,a,b):
            if not border(k)[0]<=x<=border(k)[1]or w=='B':continue
            if w.startswith('post'):
                exceptions.add('late')
                continue
            if hot:
                exceptions.add('heat')
                continue
            if w=='V':
                if g+6>=lo:exceptions.add('snag');continue
                need(all(not atW(x+d,g-z)and not atW(x,g-z)for z in range(1,5)),'base')
                need(all(0<h-g<=21 for z,h in near),'V overlap')
            else:
                need(w=='rock','face')
                if k=='5a':
                    # x and g here are cold external. We rule out even reversal
                    # into the mover during the pre-release range by plain separation.
                    need(not any(v-4<=x+7 and x-7<=v+20 and
                        y>=g-3 and y-24<=g+6+11 for v,y in near),('H rider',d,x,g,a,b,f))
                if k=='5'and 1124<x<1164:
                    need(x in (1132,1156),'inner')
                    if g!=744:
                        need(b==g and 803<=g<=823,'track')
                        if g+6>=824 or lo<=802:
                            exceptions.add('pin');continue
                        need(all(not atW(x+d,z)for z in range(lo,g+7)),'carried')
                        need(all(not insideQ(k,g-z,metal(k,a,b,0),x+d,6)
                                 for z in range(1,5)),'no instant down')
                else:
                    if k=='5':need(not(1124-7<=x<=1164+7),'clear car')
                    if any(atW(x+d,y)for y in range(g-4,g+7)):
                        need(b==g and g%8,'not a moving level')
                        exceptions.add('lip');continue
                if k=='5'and g==744 and x in (1132,1156):
                    need(all(not atW(x+d,y) for y in range(g-4,g+7)) and not atW(x,g-1),'well')
            coldS(k,d,x,g)
    return tuple(sorted(exceptions))
def dayS(k):
    acts=[ageS(k,f)for f in range(219)]if k!='5z'else [ageS(k,0)]*219
    # date j=0 is the tick preceding first movement, j=218 two before the next.
    pay=set()
    for f,o in enumerate(acts):
        for w in o:
            for r in (range(1,11)if w=='late' else (1,)):
                for offset in (0,1):
                    j=f-r+1+offset
                    need(0<=j<219,'cycle')
                    pay.add(j)
    need(not acts[-1]and all(not a for a in acts[181:]),'idle')
    return dict(mask=rangesW(sorted(pay)),activations={a:rangesW([i for i,w in enumerate(acts)if a in w])
        for a in sorted({q for v in acts for q in v})},count=len(pay))
if __name__=='__main__':
    print(ratiosS()[1])
    for k in T5:print(k,chartS(k)['visits'],dayS(k))
~~~~~~

<a id="src-surge-shore-py"></a>
## surge_shore.py

[回到本节](README.md)

~~~~~~python
"""Static preconditions and the exceptional entries into 5."""
from sq_event import *
T5=('5','5a','5z')
def charts5():
    w=cert('wick')
    need(sh(WICK/'certificate.json')=='8dc365a2a8efac499ae33b72a79b130c6c660dd3e93e8d85729adcf2177ae33d','Wick')
    need(all(sh(WICK/f)==v for f,v in w['sources'].items()),'Wick source')
    need(w['applies']['asOf']==604 and w['applies']['after']==1500,'cut')
    old=debts5()
    need(w['record']==old,'origins')
    adj=cert('bubblegate')['cut']['adj']
    rooms={k:adj[k]for k in FRONT+T5}
    need(all(set(r)<=set(rooms)|{'6'}for r in rooms.values()),'fragment')
    need([k for k,v in rooms.items()if '6'in v]==['5']and '5'not in rooms['5'],'end')
    dr=cert('landmarks')['conditionedRoof']
    for k in T5:
        l,r,b,t=border(k)
        need(dr[k]['ok'] and dr[k]['survivingFootAtLeast']==-t+3,'bounds')
        need(all(v['type']=='cameraTargetTrigger'for v in city[k]['triggers']),'scripts')
        need(set(d['type']for d in city[k]['entities']) <= set('wire lightbeam strawberry jumpThru dashBlock spikesLeft spikesRight spikesUp zipMover spring'.split()),'objects')
    need(field('5')==[(1124,1164,760,16,'zipMover'),(1324,1356,784,32,'dashBlock')],'V')
    need(field('5a')==[(1452,1476,696,24,'zipMover')] and field('5z')==[],'H')
    need([case(k,'zipMover')[0]['nodes']for k in T5[:2]]==[[[1128,-840]],[[1512,-728]]],'nodes')
    need([bounces(k)for k in T5]==[[(1308,1332,896)],[],[(820,844,920)]],'springs')
    need(case('5','dashBlock')[0]['attrs']['canDash']==True,'brick')
    need(all(not v.get('attrs',{}).get('side')for k in T5 for v in case(k,'spring')),'floor')
    return dict(graph=rooms,first=dr['5'],source=old['tiles'],base=w['applies'],motor=case('5a','zipMover'),
                front=sh(WICK/'certificate.json'))
def endcheck5():
    # Check the actual side charge for every low horizontal opening. Even
    # a dive at a bottom-side corner must have entered through the strip.
    seen={};nodes={};bottom={}
    for k in T5:
        l,r,b,t=border(k)
        for x,y in city[k]['spawns']:
            need(atW(x,-y,11)and not coll(field(k)[:1],x,-y,11),'tile spawn')
        for v in field(k):
            a,z,g,h,w=v
            need(g-h>=b+6,'bottom body')
        need(all(y>=b+6 for a,z,y in shelves(k)+bounces(k)),'fixed')
        for a,z,p in shelves(k):
            need(not p%8 and a%8==z%8==4,'grid')
            for x in range(a+1,z):
                for y in range(p-6,p):
                    need(not atW(x,y)or atW(x,y-1),'partial')
            for x,e,y,h,T in field(k):
                if T=='dashBlock':need(y%8==0,'B-grid')
                else:need(x>=z or e+(56 if k=='5a'else 0)<=a or y+(32 if k=='5a'else 80)<p-6,'board-car')
        for d,x in ((-1,l-1),(1,r+1)):
            name=k+('>'if d>0 else '<')
            a=rangesW(z for z in range(b-22,t-2)if atW(x,z))
            # Higher tops beyond t-3 are not used for the bound. Exclude false
            # cells in the underlying gap through the whole normal band.
            lo=rangesW(z for z in range(b-18,t-2)if atW(x,z))
            if a!=lo:need(a==[[714,714]]+lo and name in ['5<','5z>'],'false side')
            if lo:seen[name]=lo
        # Preserve the first false positives. Only use exclusion after checking a separator.
        if k=='5':
            for g in range(715,744):
                need(rangesW(x for x in range(l-1,r+2)if atW(x,g))==[[1052,1076],[1252,1332]],'split bottom')
            need(721-3>=715 and 1252-1076>5,'no leak around separator')
        if k=='5z':
            need(all(not atW(x,g) for g in range(723,744)for x in range(l-1,r+2)),'full bottom')
        if k=='5a':
            need(all(not atW(x,g)for g in range(b-27,b+1)for x in (l-1,r+1)),'shaft sides')
        hit=set();extra=set()
        for f in range(b-27,b):
            for h in (6,11):
                for x in range(l,r+1):
                    if not atW(x,f,h):continue
                    rs=roomat(x,2*f+h-24)
                    if not rs:continue
                    if k=='5z' and f<723 or k=='5'and f<715:
                        extra.add((f,h,x));continue
                    need(rs==['3b']and k=='5'and 1052<=x<=1076,'hole')
                    need(atW(x,f-4,h)and atW(x,724,h)and not coll(field('3b'),x,724,h),'reentry')
                    hit.add((f,h,x))
        bottom[k]=[len(hit),len(extra)]
        if k!='5a':need(any(z==714 for z,h,x in extra),'first control')
    need(seen=={'5<':[[760,778]],'5>':[[752,778]],'5a<':[[752,778]],'5z>':[[760,778]]},'seams')
    # Once in the upper side port the old actor may go a long way before
    # a horizontal hit. Check all rooms the probe may address.
    count=0;block=set();zipper=set()
    for a,U in seen.items():
        k=a[:-1];d=1 if a[-1]=='>'else -1
        l,r,b,t=border(k)
        w=l-1 if d<0 else r+1
        Y,Z=U[0]
        # Use a band wider than the actual same-update displacement.
        # Exact east/west enclosing walls keep the query in the neighbour.
        x=LIM={'5<':940,'5>':1500,'5a<':1236,'5z>':1220}[a]
        side={'5<':'5z','5>':'5a','5a<':'5','5z>':'5'}[a]
        L,H,B,T=border(side)
        for h in (6,11):
            for y in range(Y,Z+1):
                if not atW(w,y,h):continue
                j=w
                while atW(j+d,y,h):j+=d
                need(d*j<=d*LIM,('column',a,h,j))
            for u in range(w,x+d*13,d):
                for y in range(Y-14,Z+15):
                    if not atW(u,y,h):continue
                    need(roomat(u+8*d,2*y+h)==[side],('side',u,y,h))
                    target=max(u,L) if d>0 else min(u,H-1)
                    need(L<=target<=H and y>B and y+h<=T,'head')
                    need(atW(target,y,h),'inside')
                    count+=1
                    if coll(field(side)[:1],target,y,h):
                        need(a=='5z>'and 1132<=target<=1156 and 744<=y<760,'V entry')
                        zipper.add((target,y,h))
                    if coll(field(side)[1:],target,y,h):
                        need(a=='5a<'and 1324<u<1356 and coll(field('5')[1:],u,y,h),'brick on load')
                        block.add((u,y,h))
    need(all(not atW(x,y)for x in range(1016,1033)for y in range(721,760)if x in (1028,1027)),'side bottom')
    return dict(low=seen,bottom=bottom,slots=count,inB=len(block),inV=len(zipper))
if __name__=='__main__':print(charts5()['source'],endcheck5())
~~~~~~

<a id="src-surge-watch-py"></a>
## surge_watch.py

[回到本节](README.md)

~~~~~~python
"""Original room entry: paid motion rather than freeze-time samples."""
from surge_events import *
def markerS(write=False):
    rows=g.ROW[5][:11]+['3,L','550']
    origin=m.game('5')
    key='Celeste.ZipMover@5#30'
    Z=list(m.bat('5',[dict(inputs=rows,time=True,track=['ZipMover'])]))
    need(len(Z)==1 and Z[0]['stop']=='done','sim')
    r=Z[0];trace={};free=0
    for z,t,line in zip(r['tracked'][key],r['times'],r['frames'],strict=True):
        need(z[0]==line[0]and t%170000==0 and z[1]==1128,'raw ticks')
        T=t//170000
        if T in trace:
            free+=1;need(trace[T][1]==-z[2],'freeze')
        else:trace[T]=[z[0],-z[2]]
    need(list(trace)==list(range(1,len(trace)+1)),'chronology')
    shell=orbitS('5')
    align=[t for t in range(1,65)if all((1128,y)in shell[(i-t)%219] if i>=t else y==760
      for i,(frame,y)in trace.items())]
    need(len(align)==1,'match')
    t=align[0]
    crest=[i for i in trace if trace[i][1]==840 and trace[i-1][1]!=840]
    need(len(crest)>=3 and all(b-a==219 for a,b in zip(crest,crest[1:])),'cycle')
    def fits(delta):
        return sum((1128,y)not in shell[(i-t)%delta]for i,(frame,y)in trace.items()if i>=t)
    need(free and fits(218)>0,'disrupt')
    d=dict(inputs=rows,state=sh(origin),identity=key,
        rows=len(r['frames']),paid=len(trace),freeze=free,first=t,peaks=crest,
        wrong=fits(218),result=hashlib.sha256(json.dumps(r,sort_keys=True).encode()).hexdigest(),
        height=[trace[i][1] for i in range(t,t+219)])
    need(not(write and (SURGE/'ride.json').exists()),'sealed')
    keep(SURGE/'ride.json',d,write)
    print('ride',d['paid'],t,crest,d['wrong'])
    return d
if __name__=='__main__':markerS('--write'in sys.argv)
~~~~~~

<a id="src-verify-surge-py"></a>
## verify_surge.py

[回到本节](README.md)

~~~~~~python
"""Independent local arithmetic guard. No game execution."""
from surge_echo import *
from surge_watch import markerS
def shore_bound():
    s=cert('sieve')
    _,rs,at,F=atlas()
    need(oldPressure.slots.geometry(F,rs,at)==s['slot'],'sieve shaft')
    need(oldPressure.slots.source_bound()==s['depth']and s['depth'][0]['depth']==9,'elapsed')
    gates=charts5()
    record=earlyW()
    f=cert('escapement5')['bill']
    need(f['first5']==604 and f['first6']==738 and min(f['five'])==134,'pulse')
    need(record['cover']-66==990,'reserve')
    need(sh(P/'sieve/certificate.json')=='6b6cd28c44806f29c5bee8e09429e77ae38f3bb0f4cce51d350cb41a04469491','sieve')
    for k in gates['graph']:
        need(at[k]['windPattern']=='None' and not at[k]['space'] and not at[k]['underwater'],'air')
    ext=['ZipMover','Platform','Session','Level','Solid','Actor','Player','CrumblePlatform','DashBlock','Spring',
        'JumpThru','Input','../Monocle/Coroutine','../Monocle/Entity','../Monocle/EntityList','../Monocle/Engine']
    return dict(gates=gates,reserves=record,curve=s['depth'][0],slots=s['slot']['bands'][0],
        at=endcheck5(),rate=ratiosS()[1],physics={k:sh(KB/(k+'.cs'))for k in ext},
        base={k:sh(P/k/'certificate.json')for k in ('sieve','wick','bubblegate','escapement5','returngate','wash6b')})
def spatial_guard():
    info={k:chartS(k)for k in T5}
    shaft=inspectS()
    for k in T5:
        need(shaft[k][0]==info[k]['positions']and shaft[k][1]==info[k]['visits'],'exhaust')
    need(sum(len(o['late'])for o in info.values())==12 and sum(v[1]for v in shaft.values())==33440,'late')
    # ceiling for the cold jump and the spring, including initial residual
    need((3*107*dtw+Fraction(1,10000))<6 and 2*107*dtw+11+1<Fraction(16),'slat')
    need(6+185*3*dtw+Fraction(1,10000)<16,'spring')
    need(3*32*dtw<2 and (260+60)*dtw*5/4<7 and 325*dtw<6,'bank')
    need(760<=min(p[1] for r in orbitS('5')for p in r) and
         min(p[1]for p in orbitS('5')[2])>760 and max(p[1] for p in orbitS('5')[1])==760,'V start')
    return dict(faces=info,columns=shaft,orbits={k:orbitS(k)for k in ('5','5a')},lifts=ratiosS()[1])
def sign_terms(table,cut=MAX,fee=40):
    need(2886-604-990==1292 and fee>=37,'payment')
    need(max(1292-271,1292-195-fee,1292-169-2*fee)<=cut,'budget')
    rows=[];layers=table['layers']
    for i,pair in enumerate(layers):
        s=[i+1]+[min(g[66])for g in pair]
        rows.append(s+[min(s[1:])+fee*s[0]])
    need(rows==table['bounds'],'fields')
    need(min(w[-1]for w in rows)>cut and 781+7*fee>cut,'separate')
    need(cut-fee<=1017,'cap')
    return dict(receipt=rows,price=min(w[-1]for w in rows),goal=2886,
        prior=604,next=738,expires=7000,mult=66,guard=lastS())
def challengesS(seq,table):
    from copy import deepcopy
    tests={}
    def catch(k,fn,msg):
        try:fn()
        except Exception as e:
            need(msg in str(e),'reason '+str(e));tests[k]=str(e);return
        raise ValueError('accepted '+k)
    catch('two more',lambda:sign_terms(table,1059),'separate')
    cheaper=deepcopy(table)
    for v in cheaper['bounds']:v[-1]-=v[0]
    catch('cheaper cameras',lambda:sign_terms(cheaper,1058,39),'separate')
    d=deepcopy(table);d['layers'][5][1][66][3]=800
    catch('bad layer',lambda:sign_terms(d),'fields')
    need(len(seq['5']['mask'])==4 and len(seq['5a']['mask'])==4,'calendar')
    for k,where in [('5',0),('5a',84),('5',119),('5',169),('5a',175)]:
        # A funded date must not silently vanish. Recheck by direct locations.
        a=deepcopy(seq[k]['mask']);key=k+'_'+str(where)
        for j,(l,r)in enumerate(a):
            if where==l:a[j][0]+=1
            if where==r:a[j][1]-=1
        catch(key,lambda:need(a==dayS(k)['mask'],'masked day'),'masked day')
    return tests
def sr_ledger(write=False,movie=False):
    path=SURGE/'certificate.json'
    need(not(write and path.exists()),'sealed')
    inputs=shore_bound()
    land=spatial_guard()
    seq=progS();table=packS(seq,True)
    schedule=sign_terms(table)
    warm=warmS()
    need([len(v)for v in warm.values()]==[273,197,171],'dates')
    need([v[-1]for v in schedule['receipt']]==[1087,1103,1063,1079,1069,1059],'bellman')
    sf=read(SURGE/'ride.json')
    need((sf['first'],sf['peaks'],sf['paid'],sf['rows'])==(29,[58,277,496],567,570)and
        all((1128,y)in orbitS('5')[i]for i,y in enumerate(sf['height'])),'zip control')
    if movie:need(markerS()==sf,'movie')
    challenge=challengesS(seq,table)
    ln=chan.panes.proofs(write,SURGE,'Bounds.lean','Surge')
    fs=['sq_event.py','surge_shore.py','surge_events.py','surge_echo.py','surge_bill.py','verify_surge.py',
        'Bounds.lean','Surge.lean','ride.json','surge_watch.py']
    res=dict(base=inputs,map=land,rates=seq,DP=table,clock=warm,proof=ln,guard=schedule,
        films=sf,negative=challenge,code={v:sh(SURGE/v)for v in fs},advanced=False)
    keep(path,json.loads(json.dumps(res)),write)
    print('Surge',schedule['price'],'vs',MAX,schedule['guard']['spare'],'ticks',table['checks'],len(ln),len(challenge),sh(path))
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--write',action='store_true');a.add_argument('--movie',action='store_true')
    b=a.parse_args();sr_ledger(b.write,b.movie)
~~~~~~
