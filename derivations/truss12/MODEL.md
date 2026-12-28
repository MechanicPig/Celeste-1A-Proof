# truss12 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Truss.lean](Truss.lean)

- [Steps.lean](#src-steps-lean)
- [ty_air.py](#src-ty-air-py)
- [ty_bill.py](#src-ty-bill-py)
- [ty_bound.py](#src-ty-bound-py)
- [ty_calendar.py](#src-ty-calendar-py)
- [ty_chart.py](#src-ty-chart-py)
- [ty_checks.py](#src-ty-checks-py)
- [ty_cold.py](#src-ty-cold-py)
- [ty_compact.py](#src-ty-compact-py)
- [ty_compass.py](#src-ty-compass-py)
- [ty_early.py](#src-ty-early-py)
- [ty_high.py](#src-ty-high-py)
- [ty_layers.py](#src-ty-layers-py)
- [ty_ledger.py](#src-ty-ledger-py)
- [ty_link.py](#src-ty-link-py)
- [ty_mast.py](#src-ty-mast-py)
- [ty_other.py](#src-ty-other-py)
- [ty_pier.py](#src-ty-pier-py)
- [ty_proofs.py](#src-ty-proofs-py)
- [ty_rays.py](#src-ty-rays-py)
- [ty_real.py](#src-ty-real-py)
- [ty_stem.py](#src-ty-stem-py)
- [ty_trade.py](#src-ty-trade-py)
- [ty_wind.py](#src-ty-wind-py)
- [tyrise.py](#src-tyrise-py)
- [verify_truss.py](#src-verify-truss-py)

<a id="src-steps-lean"></a>
## Steps.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 2300000
namespace Truss

/- The objects X can be concrete states with an arbitrary free suffix
   language. The classifier need not preserve the value of that
   language, only the safety of *one lower bound*. -/
theorem menu {X A : Type} (ordinary : X → Nat → Prop) (fee : A → Nat)
    (adm : X → A → Prop) (target : Nat)
    (priced : ∀ s a c, adm s a → ordinary s c → fee a ≤ c)
    (s : X) (c k : Nat) (fin : ordinary s c)
    (cover : ∃ a, adm s a ∧ target ≤ k + fee a) : target ≤ k+c := by
  obtain ⟨a,r,h⟩ := cover
  exact Nat.le_trans h (Nat.add_le_add_left (priced s a c r fin) k)
theorem replaceCover {X : Type} (i j : X → Prop) (f : X → Nat → Prop)
    (a b : Nat) (k : ∀ x, j x → i x) (p : ∀ x t, i x → f x t → a ≤ t)
    (q : b ≤ a) : ∀ x t, j x → f x t → b ≤ t := by
  intro x t z r
  exact Nat.le_trans q (p x t (k x z) r)
theorem useSameBudget (u v x y : Nat) (h : u≤x) (j : v≤y)
    (n : Nat) (t : n≤u+v) : n≤x+y := by omega
theorem removeTie (u v x : Nat) (h : u ≤ v) : u+x ≤ v+x := by omega
theorem finiteProjection {X Y : Type} (m : X → Y) (can : X → Nat → Prop)
    (price : Y → Nat) (sound : ∀ x n, can x n → price (m x) ≤ n)
    (x y : X) (same : m x = m y) (n : Nat) (ok : can x n) : price (m y) ≤ n := by
  rw [←same]
  exact sound x n ok

-- Sticky red, including all source vertices and mixed descendants.
inductive Path {X : Type} (edge : X → X → Prop) (sink : X → Prop) : X → List X → Prop
  | endHere (x : X) (q : sink x) : Path edge sink x [x]
  | thenStep (x y : X) (t : List X) (h : edge x y) (p : Path edge sink y t) :
      Path edge sink x (x :: t)
theorem exclusion {X : Type} (edge : X → X → Prop) (sink hit : X → Prop)
    (spread : ∀ x y, edge x y → hit x → hit y)
    (reject : ∀ x, hit x → ¬ sink x)
    {x t} (path : Path edge sink x t) : ¬hit x := by
  induction path with
  | endHere x q => exact fun r => reject x r q
  | thenStep x y _ h _ ih => exact fun r => ih (spread x y h r)
theorem filterSafe {X : Type} (edge : X → X → Prop) (sink hit keep : X → Prop)
    (spread : ∀ x y, edge x y → hit x → hit y)
    (reject : ∀ x, hit x → ¬ sink x)
    (mark : ∀ x, ¬keep x → hit x)
    {x t} (p : Path edge sink x t) : ∀ z ∈ t, keep z := by
  have step : ∀ y s, Path edge sink y s → keep y := by
    intro y s q
    exact Classical.byContradiction (fun lose =>
      exclusion edge sink hit spread reject q (mark y lose))
  induction p with
  | endHere a q => simpa using step a _ (.endHere a q)
  | thenStep a b t h q ih =>
    intro z href
    rcases List.mem_cons.mp href with rfl|hs
    · exact step _ _ (.thenStep _ _ _ h q)
    · exact ih _ hs

-- Last low crossing and upward crown
theorem coverD (g : Nat) (a : g≤2731000+16*4001 ∨ g≤2737000+15*4001 ∨
    g≤2744000+52690) : g < 2798000 := by omega
theorem deadlineD (d l a : Nat) (h : l+a ≤ 122) (k : d+16 ≤ l+a) : d≤106 := by omega
theorem lateFoot (g t : Nat) (left : 103≤t) (right : t≤106) (b : g≤2730+14*(107-t)) :
    g+11+6≤2803 := by omega
theorem wing (p u : Nat) (a : p≤106) (b : 69≤u) : p ≤ u+37 := by omega
theorem xGap (t : Nat) (b : t≤311) : 3820+t+8<4144 ∧ 3088+t+8≤3412 := by omega
theorem oldOrder (t u y : Nat) (a : t≤u) (b : 2≤y)
    (c : u+y≤122) : t+y≤122 ∧ t≤120 := by omega
theorem lastPoint (p a : Nat) (h : 103 ≤ p) (t : p+a≤122) : a≤19 := by omega
theorem heldTicket (x y : Nat) (p : 108≤x) (a : x+y≤122) : y≤14 := by omega
theorem plateau (v u : Nat) (c : u≤750*6) (d : v≤u) : v≤4500 := by omega
theorem expired (n : Nat) (h : n≥27) : n>7+16+3 := by omega
def allowance (p : Nat) : Nat := 3000*min 26 p+2001*(p-26)
theorem charged (p : Nat) (h : 2911000 ≤ 2801001+allowance p) : 42≤p := by
  unfold allowance at h
  omega
theorem ordinary (p : Nat) (h : 2911000≤2801001+3000*p+1001*min 10 p) : 34≤p := by omega
theorem north (a t : Nat) (e : 1≤a) (m : a≤10)
    (h : 2911000≤2801002+allowance t+4001*a) :
    (a≤5 → 38≤t+a+1) ∧ (a≤7 → 36≤t+a+1) ∧ 35≤t+a+1 := by
  unfold allowance at h
  omega
theorem stage (t n : Nat)
    (h : (34≤t ∧ 38≤n) ∨ (42≤t ∧ 33≤n) ∨ (38≤t ∧ 34≤n) ∨
      (36≤t ∧ 36≤n) ∨ (35≤t ∧ 37≤n)) : 72≤t+n := by omega
theorem drop (n : Nat) (h : n≤9) :
    (49*n+16*45)*4473933 + 268435456 < 22*268435456 := by omega
theorem comeBack (p t : Nat) (h : 44≤p) (k : p+8≤t) : 49<t := by omega
theorem earlyClimb (p t : Nat) (a : 39≤p) (b : t≤49) (c : p<t) : t-p-1≤9 := by omega
theorem lateCar (r t : Nat) (a : r≤85) (b : t+21≤r) : t≤64 := by omega
theorem shift (l a k r : Nat)
    (p : 115 ≤ l+k) (act : 123 ≤ l+a) (ord : k ≤ a) (short : l+r≤185) :
    let w := max k (124-l)
    k≤w ∧ w≤k+9 ∧ w≤a+1 ∧ r≤w+61 := by omega
theorem repay (t a p w : Nat) (z : w≤a+1) (e : a+7+p≤t) (b : 3≤p) :
    9+w≤t ∧ p+6+w≤t := by omega
theorem tower (r w k t : Nat) (z : w≤k+9) (h : r≤w+61)
    (a : t+21≤r) : t≤w+40 ∧ t≤k+49 := by omega
theorem combined (l r k : Nat) (h : 115≤l+k) (v : k+72≤r) : 187≤l+r := by omega
theorem offset (l r w : Nat) (h : 124≤l+w) (v : w+62≤r) : 186≤l+r := by omega
theorem lower (l r : Nat) (high : 100≤l) (z : r≥86 ∨ 186≤l+r ∨ 26+64≤r) :
    266≤l+r+80 := by omega
theorem loop (n : Nat) (h : 160+3+40+64≤n ∨ 160+100+7≤n ∨ 277≤n) :
    266≤n := by omega
theorem pricing (v : Nat) (h : v≥266) :
    872≤390+169+v+47 ∧ 940≤458+169+v+47 := by omega
theorem direct (t : Nat) (h : 872≤t ∨ 939≤t ∨ 1044≤t ∨ 1057≤t ∨
    1050≤t ∨ 1229≤t ∨ 1032≤t) : 2431≤1559+t := by omega
theorem firstWest (t : Nat) (h : 940≤t ∨ 1007≤t ∨ 1112≤t ∨ 993≤t ∨
    986≤t ∨ 1165≤t ∨ 968≤t) : 2499≤1559+t := by omega
theorem result (t : Nat) (h : 2431≤t ∨ 2499≤t) : 41327≤t*17 := by omega
theorem gap : 2887-2431=456 ∧ 2499*17=42483 ∧ 2887*17=49079 := by decide
~~~~~~

<a id="src-ty-air-py"></a>
## ty_air.py

[回到本节](README.md)

~~~~~~python
"""Generous horizontal screen up to the first arrival near the vertical zip.
A finite cover for all stock/air bands. Never reads a movie."""
from tyrise import *
from functools import lru_cache
@lru_cache(None)
def calY():return cert('spout')['motors']['56']
def grossY(u):return (1201*u+999)//1000
def dxY(u):return (u*1000+59)//60+2
def openY(v,N=26,fee=0):
    c=calY();tag=lambda x:(x+1)*1000
    X=tag(max(3828,3827+(v*16667+999999)//1000000))
    z=max(325,v+3)
    if fee:z=grossY(z)
    B={(0,1):[(X,z)]}
    top=[]
    for j in range(1,N+1):
        u=c['speed'][max(0,j-8)];lift=min(250,u);G=49+grossY(lift);V=325+grossY(grossY(lift))
        p=c['high'][max(0,j-8)]
        edge=tag(max(3890,3865+p));cap=tag(max(3890,3860+p+1))
        D={}
        def add(X,Z,d,q):
            bank=D.setdefault((d,q),[])
            for x,z in bank:
                if x>=X and z>=Z:return
            bank[:]=[(x,z)for x,z in bank if x>X or z>Z]
            bank.append((X,Z))
        for (d,m),items in B.items():
            for X,Z in items:
                for x0,big in ((X,0),(min(X,edge),1)):
                    if x0<=edge and not big:continue
                    q=1 if big else m
                    def move(u):
                        y=max(x0,min(x0,edge)+2000)+dxY(u)
                        return max(y,min(cap,y+6000),tag(3860+p) if j>=9 else 0)
                    if not d:add(move(0),Z+grossY(lift),-1,q)
                    t=10 if d<0 else max(0,d-1)
                    if d<0:
                        z=max(240,grossY(Z))
                        add(move(z),z,t,q)
                    z=max(Z,V)
                    add(move(z),z,t,q)
                    if q:
                        z=max(Z+G,V)
                        add(move(z),z,t,big)
        B=D
        top.append(max(x for a in B.values()for x,z in a))
    return top
def payY(lim=26,fee=0):
    price=[]
    for j in range(1,lim+1):
        x,y=-1,5000
        while x+1<y:
            h=(x+y)//2
            if openY(h,j,fee)[-1]>=4095000:y=h
            else:x=h
        price.append(y)
    return price
if __name__=='__main__':
    for t in (0,1):print(payY(25,t))
~~~~~~

<a id="src-ty-bill-py"></a>
## ty_bill.py

[回到本节](README.md)

~~~~~~python
"""Competing door histories. Only the two previously identified
non-flight columns may collect the improved common price."""
from ty_calendar import *
from ty_bound import *
import terrace_account as ta
def olderY():
    ids=dict(terrace12='18af61c0eedb8b865943b927b032d76146a0f59810f3c3efdef12199067e82fb',
      arc12a='81d44d766a2e5a54811b13cca8fcedee71340f90893290ee9f39ad25e2721ace',
      sluice12='56ec4c2ab98f231627e3fc2f5882d2fb364d13591d2a691ed646cb742994807d',
      gantry12a='d5dd4d1240e8f28e0937a1c571db4363b1cf089c3caf43bf7c3cb8b0ec5b851e',
      flintlock='170c3872399bf962db40c3d366d9ad517088171bafe07de6bf689edac5b80633',
      sieve='6b6cd28c44806f29c5bee8e09429e77ae38f3bb0f4cce51d350cb41a04469491',
      balcony9='33a87b560939633161817c74afa300ec8cb835fb4b97c0f4b6516087e5ff0234')
    need(all(sh(P/k/'certificate.json')==v for k,v in ids.items()),'prerequisite')
    return ids
def doorsY():
    z=cert('terrace12');old=ta.loopsT()
    need(z['loops']==old and [z['local'],z['common'],z['opening']]==[[100,115,177],257,169],'former')
    # Do not attach a first-use warm proof to the repeat. Instead,
    # last exit still requires more than six updates above all masts.
    h=[2920000]
    for _ in range(6):h.append(upstairs.bonus(h[-1])+5000)
    need(h[-1]<3019000 and 2904+16<=2920,'repeat')
    alt=[]
    for word,why,n in old['rows']:
        if n is None:need(why=='not below','lost edge')
        elif why=='first east':
            need(word==['12','12a','12','12a','end']and n==260,'return')
            n+=7
        elif why=='renewed':
            need(word==['12','11:E','12','12a','end']and n==264,'renewed')
            n+=3
        else:need(n>=277,'old detours')
        alt.append([word,why,n])
    need(len(alt)==110 and min(n for _,_,n in alt if n)==267 and 9*37>267,'door graph')
    return dict(rows=alt,prices=old['types'],rewind=h,minimum=267)
def totalY():
    u=parent12T();initial=u['bill'];z=doorsY()
    relevant=[100+86,115+72,123+1+62,100+26+64]
    common=min(min(relevant)+80,z['minimum'])
    need(common==266 and initial['first9']==1559,'common door')
    arms=[]
    for a in u['arms']:
        arms.append([v+9*int(i in (0,3))for i,v in enumerate(a)])
    need(arms==[[872,939,1044,1057,1050,1229,1032],[940,1007,1112,993,986,1165,968]],'column fees')
    primary=169+common+47
    need([r[0]-primary for r in arms]==[390,458],'through 11')
    nxt=[min(row)for row in arms];lo,west=[initial['first9']+k for k in nxt]
    trace=[[a,b,n+9*int(a=='12'),t,w-9*int(a=='12')]for a,b,n,t,w in u['official']]
    need([lo,west]==[2431,2499]and [sum(x[i]for x in trace)for i in (2,3,4)]==[lo,2887,456],'whole')
    film=read(ROOT/'fork1/race_resume/result.json')
    need(all(film[k]for k in ['completed','valid','recorded_from_start']) and
        [film[k]for k in ['map','side','slot','paid_game_ticks','native_ticks_100ns']]==
         ['Celeste/1-ForsakenCity','A',14,2887,2887*170000],'native')
    bill=dict(initial,after9=nxt,lower=lo,west=west,ms=lo*17,westMs=west*17,gap=2887-lo)
    need(0<bill['gap']==456 and not bill['optimal'],'open interval')
    return dict(loops=z,prices=relevant,core=primary,common=common,arms=arms,official=trace,
            prior=initial,bill=bill)
if __name__=='__main__':
    print(len(olderY()),totalY()['bill'])
~~~~~~

<a id="src-ty-bound-py"></a>
## ty_bound.py

[回到本节](README.md)

~~~~~~python
"""A sufficient velocity price at the first eastern Zip. Three checks:
(1) the two-observation threshold (4095,4100), (2) a cheaper read that
cannot have the delayed multiplier, and (3) structural reach and squish."""
from ty_wind import *
from fractions import Fraction as F
def stepsY():
    # A fresh request that ultimately buys a marker costs an action
    # without an additive +40. The last donation may be delayed.
    def one(n,start):
        result=[]
        for j in range((n-start)//12+2):
            # j rewarded fresh casts, n total updates. Last renewed
            # request occurs by n-1; two terms may meet on that day.
            cap=F(325);last=0
            limits=[n-12*i-1 for i in reversed(range(j))]+[n]
            for i,lim in enumerate(limits):
                # First j credits may be charged at the latest
                # replacement request. Each block through a request
                # skips an addition on the request itself.
                count=lim-last-int(i<j)
                need(count>=0,'calendar')
                cap=(cap+count*41)*F(1201,1000)
                last=lim
            dx=(cap*F(16667,1000000))
            rad=(dx.numerator+dx.denominator-1)//dx.denominator+8
            result.append([j,limits,cap.numerator,cap.denominator,rad])
        return result
    # For an exit relevant to L+a≤122, a≥2. Also audit through 121
    # before using the low overlap argument that rules out a=1.
    M=one(121-5,13-5);R=one(121-26,2)
    W=max(u[-1]for u in M+R)
    need(W<=311 and 3820+W+8<4144 and 3412-W-8>=3088,'seam probe')
    return dict(M=M,R=R,radius=W)
def windY():
    # If integer bound u in Sky ×6 failed the price, it was
    # ceil(u/6) < gate. A mono run from the inclusive maximum covers
    # every real-valued speed in the discarded interval.
    charts=[]
    for charge in (123,126):
        for p in range(100,charge-2):
            v=P0Y[charge-1-p]
            n=charge-1-p
            if v==0:continue
            r=tunnelY(v-1,n)
            need(n<=19 and max(r[:-1],default=0)<4095000 and r[-1]<4100000,'late rod')
            charts.append([p,n,v-1,r])
    mark=tunnelY(750,14,1,False)
    bad=tunnelY(750,14,1,True)
    small=tunnelY(460,17,1,False)
    premium=tunnelY(460,17,1,True)
    need(max(mark)<4095000<=bad[-1] and max(small)<4095000<=premium[-1],'value of the marker')
    # With n≤19, a floor below the room cannot be useful for a
    # counterexample: even a fresh spring to 2744 and never more
    # than 4.001 per step. Check the larger open band nevertheless.
    need(2792*1000+19*4001<2911000,'no upper')
    q=calY()
    edge=max(3890,3868+q['high'][12])
    need(edge==3890 and max(q['speed'][:13])<=110,'open strip')
    for y in range(2630,2892):
        for x in range(3885,4101):
            need(atW(x,y,11),'no solid')
    need(not any(3885<=u['x']<4103 and -u['y']<2891 and
        u['type']in ['spring','jumpThru','zipMover']for u in case('12a','jumpThru')+case('12a','spring')+case('12a','zipMover')),'no mover')
    return dict(curve=charts,without=mark,withMark=bad,light=small,expensive=premium,clock=q)
def jamCheckY():
    # Board obstructs pushing from below the first high stone. Solid is
    # the actual obstruction check used by OnSquish (not JumpThru).
    # Separate current height and forced target positions.
    rows=[]
    for down in range(1,43):
        base=2848-down
        for x in range(3517,3524):
            for h in (6,11):
                tar=base-h
                for dy in range(1,min(3,down)+1):
                    for old in range(tar+1,tar+dy+1):
                        if not old>=2808>tar or not atW(x,old,h):continue
                        # first vertical choice available before a
                        # horizontal wiggle. Only the raw flag is free.
                        need(atW(x,tar,h) and all(atW(x,g,h)for g in range(tar,old+1)),'fixed solid')
                        need(109<=2920-old<=112 and 1<=2808-tar<=3 and
                            30<=down<=42 and tar>=2805,'wiggle limit')
                        need(3516<x<3548 and base<2808+h and all(atW(x,2808,j)
                             for j in (6,11)),'standing')
                        rows.append([down,x,h,dy,old,tar])
    need(len(rows)==140,'price every #6 board contact')
    return rows
def limitY():
    dates=tw.machineT()['clock']
    # A shift beyond 42 of #6 would first matter via S102 -> P103.
    late=[]
    for t0 in range(103,107):
        d=dates[t0-64-1]
        floor=2848-d
        b=2730+14*(107-t0)
        need(b+11+6<=floor and b+4<2793,'not within live band')
        late.append([t0,d,floor,b])
    need(dates[37]==42 and dates[36]<=42 and 106-69-1==36,'other stone')
    # A 16-main-move last cut after read 106. After a reset at
    # 2736 (board), including that read leaves at most 15; after
    # a spring/low-credit event at most 14 remain.
    need(2731000+16*4001<2798000 and 2737000+15*4001<2798000 and
         2744000+52690<2798000,'D late')
    sensor=cert('sieve')['upperRooms']['sensor']
    need(sensor[:15]==[min(k,10)*4001+max(0,k-10)*3170 for k in range(15)],'short rise')
    return dict(cross=late,dates=dates,sensor=sensor[:15])
if __name__=='__main__':
    print(stepsY()['radius'],len(windY()['curve']),len(jamCheckY()),limitY()['cross'])
~~~~~~

<a id="src-ty-calendar-py"></a>
## ty_calendar.py

[回到本节](README.md)

~~~~~~python
"""Relative clocks before the five cold inspections and previously
sealed hot inspections. All numerical prices refer to the SAME history."""
from ty_pier import *
import upstairs,last_heat
from fractions import Fraction as Fr
def referenceY():
    p=cert('gantry12a')
    need(p['calendar']==dict(left=wheels.find(),right=last_heat.phases())and
       p['warm']==upstairs.cuts()and p['geometry']==json.loads(json.dumps(upstairs.geo_apex())),'prior proof')
    arms=p['layers']['keys']
    need(len(arms)==17 and arms[0][:2]==['A130_20_10',20],'universal prior')
    return dict(arms=arms,slats=list(gt.hi_slats),sizes=[len(p['calendar'][k][z]) for k,z in [('left','suppliers'),('right','cover')]])
def coldScheduleY():
    # a: last low-epoch height purchase b; horizons are RELATIVE.
    def coast(j):return 3000*min(j,26)+2001*max(j-26,0)
    def at(f,j):return next(t for t in range(j,61)if f(t)>=2911000)
    prices=[]
    def add(sign,day,word,tariff):
        need(day+tariff>=72,'short '+word)
        prices.append([sign,day,word,tariff])
    add(-1,at(lambda t:2801001+3000*t+1001*min(10,t),0),'nadir',38)
    add(0,at(lambda t:2801001+coast(t),0),'hold',33)
    for age in range(1,11):
        n=at(lambda t:2801002+coast(t-1-age)+4001*age,1+age)
        add(age,n,*((('north',34)if age<=5 else ('north6',36)) if age<=7 else ('north8',37)))
    # A crossing after spending a fresh dash but no longer in the
    # directional state inherits the same price 'nadir'.
    top=[];earliest=[]
    for paid in range(0,45):
        h=2801001;w=[]
        for u in range(1,45):
            if paid==0:
                d=4001 if u<=10 else 3000 if u<=38 else 2101
            else:d=1 if u==paid else 4001 if paid<u<=paid+10 else 3000
            h=upstairs.bonus(h)+d
            w.append(h)
        top.append(w)
    grid=[max(t)for t in zip(*top)]
    for cut in [2911000,2926000,2944000]:
        earliest.append(next(i+1 for i,v in enumerate(grid)if v>=cut))
    need(earliest==[34,39,44],'pre-pressure dates')
    need(7+16+3<=26 and 160-3*14<=120 and 178-4*14<=123 and 2*123-120==126,'expiry')
    return dict(sales=prices,first=earliest,profiles=grid)
def hotScheduleY():
    # Last V acting across P_a / S_a, not crossing a height line.
    rent=cert('spout')['motors']['64']
    need(rent['low']==rent['high'] and rent['high'][:4]==[0,0,0,1],'motion')
    masks=[]
    for ell in range(100,186):
        for r in range(2,186-ell):
            for k in range(max(2,115-ell),r-21):
                w=max(k,124-ell)
                # prior actual elapsed may be larger than the price ell
                if r-w>61:raise ValueError('shift')
                a=max(k,123-ell)
                if a+10>=r-21:continue
                need(a+1>=w and w<=k+9 and r<=85 and r-21<=64 and r-21<=k+49,'window')
                masks.append((ell,r,k,w,a,r-21))
    need(masks,'test coverage')
    # Prior cold trajectory possibly visits the hanging board before
    # the first effective assistance: elapsed 39, slack <=10, at most
    # nine reductions before the last re-crossing.
    up=Fr(4473933,1<<28)
    need((49*9+16*45)*up+1<22 and 2926-22==2904 and 44+8>49,'pre-energized turn')
    need(2944-8-5*5>2910,'no late recharge')
    # Retain the old phase allowance when indexing its fee at w, not k.
    compare=[]
    for shift in range(-1,41):
        for p in range(3,31):
            t=shift+p+7
            if t>=40:continue
            old,b,v=wheels.ramp(t)
            need(old>=p and b>=2842000+1000*rent['high'][p]and v>=min(130,rent['speed'][p]),'phase shift')
            compare.append([shift,p,t,old,b,v])
    return dict(count=len(masks),upper=[max(z)for z in zip(*masks)],
       lower=[min(z)for z in zip(*masks)],phase=compare,drop=str((49*9+16*45)*up+1))
def codeY():
    return [
      checklines('Player','private void SuperWallJump','varJumpTimer = 0.25f;', 'Speed.Y = -160f;',
           'varJumpSpeed = Speed.Y;', 'public override bool IsRiding(Solid solid)', 'climbTriggerDir != 0'),
      checklines('Player','dashAttackTimer -= Engine.DeltaTime;', 'varJumpTimer -= Engine.DeltaTime;',
          'Speed.Y = -120f;', 'private void DashBegin()','dashAttackTimer = 0.3f;'),
      checklines('ZipMover','Add(new Coroutine(Sequence()));','public override void Update()', 'base.Update();',
          'if (!HasPlayerRider())','yield return 0.1f;','yield return null;', 'MoveTo(vector);','yield return 0.5f;'),
      checklines('Platform','public override void Update()', 'base.Update();','LiftSpeed = Vector2.Zero;',
           'public void MoveV(float moveV)', 'if (num != 0)', 'MoveVExact(num);'),
      checklines('Solid','public override void Update()', 'base.Update();','MoveV(Speed.Y * Engine.DeltaTime);',
          'public override void MoveVExact(int move)','entity.MoveVExact(moveV, entity.SquishCallback, this);','entity.LiftSpeed = LiftSpeed;'),
      checklines('Player','protected override void OnSquish', 'Position = data.TargetPosition;', 'TrySquishWiggle(data, 3, 5)'),
      checklines('Actor','protected bool TrySquishWiggle','for (int i = 0; i <= wiggleX; i++)','for (int j = 0; j <= wiggleY; j++)',
          'public bool MoveVExact', 'CollideFirstOutside<JumpThru>', 'TargetPosition = targetPosition,')]
def clockY():return dict(cold=coldScheduleY(),hot=hotScheduleY(),old=referenceY(),code=codeY())
if __name__=='__main__':
    d=clockY();print(d['cold']['sales']);print(d['hot']['upper'],d['old']['sizes'])
~~~~~~

<a id="src-ty-chart-py"></a>
## ty_chart.py

[回到本节](README.md)

~~~~~~python
"""Project ALL threatening transfer cells, not just the first disagreement."""
from ty_stem import *
def shipY(base):
    a,b,s0,w={'first':('reed2',64,'A0',34),'last':('bluff2',69,'B1',36)}[base]
    n,m,s=southY(s0)
    s=glazeY(s,b)
    s=chan.inject(s,'void early(int x,int y,int q,Sky a){','''int chartY[128][248][2][2][2]{};uint64_t callsY;
void early(int x,int y,int q,Sky a){''')
    s=chan.inject(s,'    terminal();\n    if(victory<0)',r'''    int rise=max(0,(int(a.ay)+a.u+1)/Q);
    if(dash(q)&&q!=F&&a.u>=0&&a.d>=0)rise=max(rise,4);
    int h=max(2737, min(2792,2920-y+rise));
    req(h>=2700&&h<=2880&&g0<=120,"deposit");
    ++callsY;
    int j=a.mark||q==S;
    auto &slot=chartY[g0][h-2700][j][int(a.charged)][int(a.d>=0)];
    slot=max(slot, int(u));
    if(victory<0)''')
    s=tw.rainT(s)
    s=chan.inject(s,'    if(close!=stopAt){',r'''    for(int p=0;p<=120;p++)for(int y=0;y<248;y++)for(int j:{0,1})for(int stock:{0,1})for(int down:{0,1}){
        auto v=chartY[p][y][j][stock][down];
        if(v)cout<<"Ray "<<p<<' '<<2700+y<<' '<<j<<' '<<stock<<' '<<down<<' '<<v<<"\n";
    }
    cout<<"Cross "<<callsY<<endl;
    if(close!=stopAt){''')
    d=TP/(base+'.chart')
    start=time.monotonic();p=TP/(a+'.sky')
    need(sh(p)==read(YA/(a+'.entry.json'))['outgoing']and not d.exists(),'prior')
    with tempfile.TemporaryDirectory(dir=TP)as tmp:
        u=Path(tmp);f=u/'grid';f.write_bytes(t.geom12().encode())
        try:
            exe=chan.hall.compile(u,s)
            r=wsl(exe,f,str(n),str(m),'0','-','-',str(w+1),str(n),p,u/'out',timeout=511)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as exc:
            f=TP/(base+str(time.time_ns())+'.issue')
            f.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout))
            print(str(exc.stderr)[:174]);raise
    d.write_text(r)
    print(base,round(time.monotonic()-start,1))
    bank=collections.defaultdict(list)
    for l in r.splitlines():
        if l.startswith('Ray'):
            g0,h,mark,stock,down,v=map(int,l.split()[1:])
            bank[g0].append((h,v//6,mark,stock,down))
    for g0,items in bank.items():print(g0,len(items),max(items),max(items,key=lambda q:q[1]))
if __name__=='__main__':
    for name in sys.argv[1:]:shipY(name)
~~~~~~

<a id="src-ty-checks-py"></a>
## ty_checks.py

[回到本节](README.md)

~~~~~~python
"""Recheck two types of artifact: the predecessor label at a failed
terminal, and a frame-aligned native control for the later hot clock."""
from ty_other import *
from ty_real import *
from ty_bill import *
from ty_other import priceY as issuedPriceY
def ablateY(k):
    # Remove the after-order guard, or grant a multiplier even to a
    # record without an unpaid diagonal marker. Validation requires rejection, not a
    # new feasible path.
    if k=='joint':
        n,m,s,g,_,par=issuedPriceY('lip')
        steps=77
        src=issuedPriceY(k)[2]
        need(src.replace('    if(g0==105&&u<=460*XS&&!a.mark&&q!=S)return;\n','')==s,'one change')
    else:
        need(k in ('arch','blade'),'known branch')
        g=t.geom12();par=None
        if k=='arch':
            n,m,b=southY('B1')
            s=tw.rainT(glazeY(b,69))
            stem='bluff2';steps=39
        else:
            n,m,b=southY('A0')
            s=tw.rainT(b)
            stem='reed2';steps=45
    with tempfile.TemporaryDirectory(dir=TP)as tmp:
        d=Path(tmp);f=d/'grid';f.write_bytes(g.encode())
        extra=[]
        if par:
            prev=d/'parent';prev.write_bytes(gzip.decompress((YA/(par+'.gz')).read_bytes()))
        else:
            prev='-'
            a=read(YA/(stem+'.entry.json'));p=TP/(stem+'.sky')
            need(sh(p)==a['outgoing'],'wrong predecessor')
            extra=[str(a['right']+1),str(n),p,d/'out']
        exe=chan.hall.compile(d,s)
        try:wsl(exe,f,str(n),str(m),'0','-',prev,*extra,timeout=519)
        except subprocess.CalledProcessError as exc:
            need(exc.returncode==5 and exc.stderr.strip()==f'failed clearance {steps} 0 1',
                'unexpected error '+str(exc.stderr))
            aft=YA/((k if k=='joint' else k+'3')+'.out')
            lines=aft.read_text().splitlines()
            old=exc.stdout.splitlines()
            need(old==lines[:len(old)] and int(old[-1].split()[0])+1==steps,'prefix mismatch')
            return [5,exc.stderr.strip(),sh(aft),len(old)]
        raise ValueError('negative control accepted '+k)
def negativeY(k,act):
    z=TR/(k+'-test.json')
    if act=='read':
        a=read(z)
    else:
        a=ablateY(k);keep(z,a,act=='mark')
    name='lip' if k=='joint' else 'reed3' if k=='blade'else 'bluff3'
    p=next(TR.glob('reject-'+name+'-*.log'))
    r=p.read_text().splitlines()
    need(a[1] in r and a[0]==5 and len(a)==4,'first counterexample')
    return a
def windowsY():
    result={}
    for label,k,count in [('last','arch3',1472),('lip','joint',7),('first','blade3',0)]:
        f=TR/(label+'.chart');raw=f.read_bytes().decode().splitlines()
        rows=[r for r in raw if r[0].isdigit()]
        fixed=(YA/(k+'.out')).read_text().splitlines()
        # The full propagation through the same predecessor is equal,
        # only the counterexample oracle is changed.
        need(rows==fixed[:-1] and raw[-1]==fixed[-1] and raw[-2]=='Cross '+str(count),'same stages '+k)
        cells=[list(map(int,r.split()[1:])) for r in raw if r.startswith('Ray ')]
        if label=='last':
            need(len(cells)==43 and {p for p,*_ in cells}=={108,109}and
                  all(not e and v<=750*6 for p,y,e,c,d,v in cells)and max(z[5]for z in cells)==4458,'old credit')
        elif label=='lip':need(cells==[[105,2737,0,0,1,2746]],'short credit')
        else:need(not cells,'sensor')
        result[k]=dict(rays=cells,size=count,digest=sh(f))
    return result
if __name__=='__main__':
    for q in sys.argv[2:]:print(q,negativeY(q,sys.argv[1]),flush=True)
~~~~~~

<a id="src-ty-cold-py"></a>
## ty_cold.py

[回到本节](README.md)

~~~~~~python
"""Truss: cold tower inventory, late active age and first up-crossing."""
from ty_pier import *
coldY={'free':('G',35,0),'air':('N',37,0),'one':('U',33,1),'pair':('U',34,2),'five':('U',35,5),'eight':('U',36,8)}
def iceY(k):
    c,n,age=coldY[k]
    s=slopeY(f'{c}.{n}.0.185.{max(1,age)}.0')[2]
    # A remaining first/second-phase lease can increase a switch to an
    # old jump or WB, even though no fresh lifted jump remains available.
    s=chan.inject(s,'constexpr int heat=0*YS;', 'constexpr int heat=18*YS;')
    s=chan.inject(s,'n+(n==160*YS?0:lease(12))','n+lease(n==160*YS?15:12)')
    # permit any length of former ordinary leap retained at entry
    return n,0,s,br.terrain(),None
def testsY(k,recipe=iceY):
    n,m,s,grid,_=recipe(k)
    name='sample'+k
    trialsH(name,n,m,s,hist=True,folder=TP,footprint=grid)
if __name__=='__main__':
    for k in sys.argv[1:]:testsY(k)
quietY={'hold':('G',32,0),'nadir':('N',37,0),'north':('U',33,1),'north6':('U',35,6),'north8':('U',36,8)}
def coldQ(k):
    c,n,j=quietY[k]
    return slopeY(f'{c}.{n}.0.170.{max(1,j)}.0')
~~~~~~

<a id="src-ty-compact-py"></a>
## ty_compact.py

[回到本节](README.md)

~~~~~~python
"""Delta-coded arcs only for proposing the untrusted support sets.
No decoder is used in the forward proof."""
from ty_mast import *
def compactY(s):
    s=between(s,'struct Lists{','struct Arcs{',r'''struct Lists{
    vector<unsigned char> v;
    unsigned pos=0,tally=0;
    void push_back(unsigned k){
        req(k<0xffffffu||k==~0u,"index too wide");
        tally++;
        if(k==~0u){v.push_back(0);return;}
        const int delta=int(k)-int(pos); pos=k;
        unsigned b=unsigned(delta>=0?2*delta+1:-2*delta);
        while(b>=128){v.push_back(128+(b&127u)); b>>=7;}
        v.push_back(b);
    }
    unsigned take(size_t &at,unsigned &previous){
        unsigned b=v.at(at++);
        if(!b)return ~0u;
        unsigned k=b&127u,capacity=7;
        while(b>=128){req(capacity<=21,"width");
            b=v.at(at++);k|=(b&127u)<<capacity; capacity+=7;
        }
        previous=(k&1)?previous+(k/2):previous-k/2;
        req(previous<0xffffffu,"destination");
        return previous;
    }
};
''')
    return su.overlay(s,[
       ('unsigned count=(link.v.size()-last)/3;last=link.v.size();','unsigned count=link.tally-last;last=link.tally;'),
       ('size_t wi=0,j=0;', 'size_t wi=0,j=0;unsigned previous=0;'),
       ('auto k=link.get(j+u*3);','auto k=link.take(j,previous);'),
       ('{cold[i]=1;break;}','{cold[i]=1;}'),
       ('            j+=3*n;','')])
def trialCompact(k,fn=chargeY):
    name,tag,*prev=k.split(':')
    n,m,s=fn(tag)
    return trialsH(name,n,m,compactY(s),lens=not name.endswith('h'),hist=name.endswith('h'),
                   prior=TP/(prev[0]+'.bin') if prev else None,folder=TP,footprint=t.geom12(),timeout=522)
if __name__=='__main__':
    for k in sys.argv[1:]:trialCompact(k)
~~~~~~

<a id="src-ty-compass-py"></a>
## ty_compass.py

[回到本节](README.md)

~~~~~~python
from ty_cold import *
def iceD(q):
    k,cost,*opt=q.split('.')
    n=int(cost)
    z=coldQ('north' if k in 'UB' else 'nadir' if k=='N'else'hold')
    s=slopeY(f'{"U"if k in "UB" else k}.{n}.0.170.1.{opt[0] if opt else 0}')[2]
    if k in 'UB':
        s=chan.inject(s,'for(int q:{U,B,L,T})','for(int q:{'+('U,T'if k=='U'else'B,L')+'})')
    return n,0,s,z[3],None
if __name__=='__main__':
    for k in sys.argv[1:]:testsY(k,iceD if '.' in k else coldQ)
~~~~~~

<a id="src-ty-early-py"></a>
## ty_early.py

[回到本节](README.md)

~~~~~~python
"""Charge chronology at the high wall. N uncharged, R charged,
U = still in directional upward dash."""
from ty_high import *
def guardY(s,mode):
    if mode>=1:
        s=chan.inject(s,'    if(day<=6)key|=',r'''    key|=K(a.high)<<58;
    if(day<=6)key|=''')
    if mode>=2:
        s=chan.inject(s,'    if(day<=6)key|=',r'''    key|=K(min(11,int(a.clk)))<<38;
    key|=K(bool(a.attack))<<48;
    key|=K(a.d>=0&&a.u>0)<<47;
    if(day<=6)key|=''')
    return s
def slopeY(arg):
    label,n,m,high,q,level=arg.split('.')
    n,m,hi,u,v=map(int,(n,m,high,q,level));k=label[0]
    if k=='G':
        z=br.packet(k,0,n,0,48,5000,m,air=hi)
    else:
        z=br.track('E'if k=='N'else k,0,n,0,m,cap=5000,x=48,lock=5000,v0=hi*60,hold=14,low=u)
    s=guardY(z.source,v)
    if k=='N':s=between(s,'            for(int q:{U,B,L,T}', '#ifndef PROFILE','        }\n    }\n}\n')
    return n,m,s,br.terrain(),None
if __name__=='__main__':
    for v in sys.argv[1:]:trialY(v,slopeY)
~~~~~~

<a id="src-ty-high-py"></a>
## ty_high.py

[回到本节](README.md)

~~~~~~python
"""Last crossing g >=2911. Time sold to a full uncharged, a spent or
a generic family. No early clock reuse until the debit is explicit."""
from tyrise import *
import gate_top12 as gt
import bill_rise as br
def scenarioY(name):
    label,n,m,boost,rem,vel,slot=name.split('.')
    n,m,p,r,u,x=map(int,(n,m,boost,rem,vel,slot))
    if x>=3800:x-=3800
    need(48<=x<=332,'local window')
    k=label[0]
    if k=='G':a=br.packet('G',p,n,r,x,u,m)
    elif k=='N':a=br.packet('N',p,n,r,x,u,m)
    elif k=='W':a=br.packet('V',p,n,r,x,u,m)
    elif k=='A':a=br.packet('A',p,n,r,x,u,m)
    else:raise KeyError(k)
    return n,m,a.source,br.terrain(),None
def trialY(tag,recipe=scenarioY):
    key,arg,*prev=tag.split(':')
    return offerY(key,arg,*prev,recipe=recipe)
def offerY(tag,arg,prev=None,recipe=scenarioY):
    n,m,s,w,a=recipe(arg)
    need(not a,'input')
    return trialsH(tag,n,m,s,lens=arg.split('.')[0].endswith('b'),hist=arg.split('.')[0].endswith('h'),
            prior=TP/(prev+'.bin')if prev else None,folder=TP,footprint=w)
if __name__=='__main__':
    for k in sys.argv[1:]:trialY(k)
~~~~~~

<a id="src-ty-layers-py"></a>
## ty_layers.py

[回到本节](README.md)

~~~~~~python
"""Counterexample clock: if L+a<123 last low cut happened by 106.
Reopen only these east-clearance obligations."""
from ty_compact import *
import terrace_squash as tq
def northY(s,b,h=123):
    # Separate clocks for reaching 4095 and buying the motor.
    n=h-1-b;d=h-17-b
    s=t.mapJT(s,b,h-1)
    x=f'''    if(day>{n-15}&&max(2744,2921-y)*1000+4001*({n+1}-day)<2797000)return;
    terminal();'''
    w=','.join(map(str,P0Y))
    r=f'''    if(day>{d}&&max(2744,2921-y)*1000+4001*({n+1}-day)<2797000)return;
    constexpr int required[]={{{w}}};
    int g0=day+{b},u=max(int(a.r),int(a.wr[0]));
    if((u+5)/6<required[clamp({h}-1-g0,0,25)])return;
    terminal();'''
    s=chan.inject(s,x,r)
    s=chan.inject(s,f'    if(day>={n-15}){{',f'    if(day>={d}){{')
    return s
def rockY(b,h=123,bins=0,kind='light'):
    d=h-17-b
    s=tw.orderT(tw.shutterT(13))
    s=chan.inject(s,'    if((x==116||x==148)&&y<=42+far()&&day>=3)s.kick=13;', '''    if(((x==116||x==148)&&y<=42+far())||
        ((x==188||x==220)&&y<=82+far()))s.kick=13;''')
    s=tw.upperA(s,kind)
    if b==64:
        s=chan.inject(s,'for(int x:{148,188,220})for(int y=33;y<=114;y++)','for(int x:{148})for(int y=33;y<=114;y++)')
        s=chan.inject(s,'        a.kick=x==220?0:9;', '        a.kick=0;')
    else:
        need(b==69,'high')
        s=chan.inject(s,'for(int x:{148,188,220})for(int y=33;y<=114;y++)','for(int x:{220})for(int y=33;y<=114;y++)')
    s=chan.inject(s,'    int n=stopAt-day;',f'''    if(day<{d}&&(x<231||(x<269&&g>=2760))&&g>2730+14*({d}-day))return;
    int n=stopAt-day;''')
    s=northY(s,b,h)
    s=chan.inject(s,'day<=51,"calendar"','day<=63,"calendar"')
    if bins:
        s=chan.inject(s,'    return key;','''    if(day>=24&&x>=230&&y>=144){
        key|=K(clamp((int(max(a.r,a.wr[0]))-1600)/360,0,9))<<56;
        key|=K(a.d>=0)<<60;
    }
    return key;''')
    return s
def jamY(b,h=123):
    s=tq.wardT()
    j=t.mapJT('void early(int x,int y,int q,Sky a){\n    terminal();\n    if(victory<0)\n    int n=stopAt-day;',72)
    u,v=j.split('    if(victory<0)\n')
    s=chan.inject(s,u,u.split('{')[0]+'{\n    terminal();\n')
    s=chan.inject(s,v,'    int n=stopAt-day;')
    s=chan.inject(s,'day<=40,"calendar"', 'day<=64,"calendar"')
    s=chan.inject(s,'    req(x>=12&&x<=420&&y>=12,"body");','''    if(x<12){
        if(y>56||y<38){cerr<<"bad west "<<day<<" / "<<x<<" "<<y<<"\\n";exit(6);}
        return;
    }
    req(x<=420&&y>=12,"bounds");''')
    s=chan.inject(s,'                inDash(x,py,a,q,grace);','''                inDash(x,py,a,q,grace);
                if(py==112&&x>=116){
                    Sky v=a;v.zeroY();
                    for(int f=py;f<=y;f++)inDash(x,f,v,q,grace);
                }''')
    if b==97:
        s=chan.inject(s,'for(int y=227;y<=233;y++)for(int x=90;x<=118;x++)','for(int y=106;y<=120;y++)for(int x=112;x<=128;x++)')
        s=chan.inject(s,'for(int s=i?0:64;s<=d;s++)','for(int s=0;s<=d;s++)')
        s=chan.inject(s,'if((i||day<=6)&&width&&','if(width&&')
    else:need(b==72,'jam')
    return northY(s,b,h)
def hallY(k,h=123,m=0,role='pilot'):
    a=k[0];i=int(k[1:]or'0')
    if a in 'AB':
        b=64 if a=='A'else 69
        s=rockY(b,h,i%2,'bulk' if i>=2 else 'light')
    elif a in 'JK':
        b=72 if a=='J'else 97
        s=jamY(b,h)
    elif a=='S':
        b=0;s,m=ti.dryT(i)
        s=northY(s,b,h)
    elif a=='R':
        b=26;s=td.currentT(4,'east')if i else td.statT(4)
        s=northY(s,b,h)
    elif a in 'PQT':
        b={'P':28,'Q':30,'T':33}[a]
        s=td.rewrapT(t.spillT('plain',int(b==33)))
        if b<33:
            s=chan.inject(s,'    for(int y=137;y<=170;++y)',f'    for(int y={160 if a=="P" else 150};y<=170;++y)')
        s=td.colorT(s,'vapor')
        s=td.gaugeT(northY(s,b,h),role)
        m=69
    else:raise KeyError(k)
    return h-3-b,m or 64,s
if __name__=='__main__':
    for i in sys.argv[1:]:trialCompact(i,hallY)
~~~~~~

<a id="src-ty-ledger-py"></a>
## ty_ledger.py

[回到本节](README.md)

~~~~~~python
"""Production check: a tag owns a raw motion program, grid, fee horizon
and optionally (1) an untrusted projection and (2) a checked parent."""
from ty_mast import *
from ty_cold import *
YA=TR/'audit'
def fixedY(k):
    n,m,s,grid,_=coldQ(k)
    return n,m,redH(s),grid,None,None
def readProofY(q,recipe=fixedY,act='read',fn=None,sec=519):
    n,m,prog,grid,tag,prev=recipe(q)
    save=act=='mark'
    need(act in ('read','test','mark','probe') and (act=='probe')==(fn is not None),'mode')
    if save:YA.mkdir(exist_ok=True)
    key=YA/(q+'.entry.json')
    need(not save or not key.exists(),'sealed '+q)
    code=YA/(q+'.cpp')
    depositH(code,prog.encode(),save)
    t0=time.monotonic()
    summary={}
    dest=YA/(q+'.out')
    with tempfile.TemporaryDirectory(dir=TP) as temp:
        d=Path(temp);f=d/'grid';f.write_bytes(grid.encode())
        def table(k):
            if not k:return '-'
            p=YA/(k+'.gz');path=d/(k+'.lens')
            if save and k==q and not p.exists():
                b=(TP/(tag+'.bin')).read_bytes()
                p.write_bytes(gzip.compress(b,compresslevel=3,mtime=0))
            b=gzip.decompress(p.read_bytes());path.write_bytes(b)
            blocks=list(pagesH(b))
            need(len(blocks)>=n and blocks[-1][0]==0,'count '+k)
            summary[k]=[sh(p),sh(path),sum(j for j,_,_ in blocks)]
            if k!=q:
                origin=read(YA/(k+'.entry.json'))
                need(origin['masks'][k]==summary[k]and origin['summary']['terminal']>0,'parent '+k)
            return path
        params=[f,str(n),str(m),'0',table(q if tag else None),table(prev)]
        try:
            if act=='read':a=dest.read_bytes().decode()
            else:
                b=chan.hall.compile(d,prog)
                if fn:return fn(b,params)
                a=wsl(b,*params,timeout=sec)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as exc:
            p=TP/('reject-'+q+'-'+str(time.time_ns())+'.log')
            p.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(p.name,str(exc.stderr)[:210],str(exc.stdout)[-136:]);raise
    entry=decodeP(q,n,prog,m,prev,summary,prog,grid,a,bool(tag))
    need(bool(entry['summary']['terminal'])==bool(tag)==bool(entry['summary']['support']) and
         entry['peak']>0 and entry['summary']['Cleared']>0,'scope '+q)
    entry.pop('src')
    if save and tag:
        need(stripH(q,a)==stripH(tag,(TP/(tag+'.out')).read_text()),'order '+q)
    depositH(dest,a.encode(),save)
    keep(key,entry,save)
    if act!='read':print(q,round(time.monotonic()-t0,2),entry['summary'],entry['peak'],flush=True)
    return entry
def runProofY(argv,recipe=fixedY):
    w,*names=argv
    for k in names:readProofY(k,recipe,w)
if __name__=='__main__':runProofY(sys.argv[1:])
~~~~~~

<a id="src-ty-link-py"></a>
## ty_link.py

[回到本节](README.md)

~~~~~~python
"""Three non-dominated coordinates, actual kinematics of ascent relaxed.
No direction variable for ordinary motion. Proposals are common to all
East sale classes, not just to a particular candidate movie."""
from ty_bound import *
def flightsY(speed,H,n,mark):
    need(n<=20,'frontier')
    c=calY()
    tag=lambda x:(x+1)*1000
    x=max(3828,3827+(speed*16667+999999)//1000000)
    z=max(325,speed+4)
    if mark:z=grossY(z)
    B={(0,1):[(tag(x),z,1000*max(H,2744))]};row=[]
    for j in range(1,n+1):
        due=max(0,j-7)
        impulse=grossY(c['speed'][due]);G=49+impulse;V=326+grossY(impulse)
        p=c['high'][due]
        edge=tag(max(3890,3868+p));wall=tag(3861+p)
        D={};best=0
        def put(X,Z,H,d,q):
            nonlocal best
            if H+4001*(n-j)<2798000:return
            best=max(best,X)
            bank=D.setdefault((d,q),[])
            for x,z,h in bank:
                if x>=X and z>=Z and h>=H:return
            bank[:]=[(x,z,h)for x,z,h in bank if x>X or z>Z or h>H]
            bank.append((X,Z,H))
        for (d,m),items in B.items():
            for X,Z,h in items:
                for y,g in ((X,0),(min(X,edge),1)):
                    if y<=edge and not g:continue
                    q=1 if g else m
                    v=max(y,wall) if due else y
                    def move(u):
                        x=max(v,min(v,edge)+2000)+dxY(u)
                        return max(x,min(edge,x+6000))
                    if not d:put(move(0),Z+impulse,h+1,-1,q)
                    t=10 if d<0 else max(0,d-1)
                    if d<0:
                        z=max(240,grossY(Z))
                        put(move(z),z,h+1,t,q)
                    if d:put(move(0),Z,h+4001,t,q)
                    z=max(Z,V)
                    put(move(z),z,h+3170,t,q)
                    if q:
                        z=max(Z+G,V)
                        put(move(z),z,h+2000,t,g)
        row.append([j,best,sum(len(u)for u in D.values())])
        B=D
    return row
def testX(*args):
    r=flightsY(*args);print(args, max(z[1] for z in r),sum(z[2]for z in r),r[-1])
if __name__=='__main__':
    for v in [510,560,600]:
        for h in [2737,2750]:
            testX(v,h,17,False)
~~~~~~

<a id="src-ty-mast-py"></a>
## ty_mast.py

[回到本节](README.md)

~~~~~~python
"""Prototype: horizontal and height date tests on one terminal."""
from ty_air import *
import terrace_toll as t,terrace_dike as td,terrace_ring as ti
import terrace_west as tw
P0Y=[5000,5000,4677,3393,2674,2201,1849,1563,1328,1137,1012,908,798,717,649,581,515,458,413,364,0,0,0,0,0,0]
def goalY(s,b,bill=(126,117,103)):
    h,k,l=bill
    z=t.mapJT(s,b,h-1)
    # k and guard tests include the entire step before a putative late exit.
    w=','.join(map(str,P0Y))
    z=chan.inject(z,'    terminal();\n    if(victory<0)',f'''    const int p=day+{b},u=max(int(a.r),int(a.wr[0]));
    constexpr int wall[]={{{w}}};
    if(p>112&&u>900*XS){{terminal();}}
    else if(p<{l}|| (p<{k}&&max(2744,2921-y)*1000+4001*({k}-p)>=2797000)
               || (p<{h}&&((u+5)/6)>=wall[clamp({h}-1-p,0,25)]))terminal();
    else return;
    if(victory<0)''')
    return z
def chargeY(k,bill=(126,117,103),role='pilot'):
    h= bill[0];u=k[0];i=int(k[1:]);m=64
    if u=='S':s,m=ti.dryT(i);b=0
    elif u in 'WQ':
        b=28
        raw=t.rewrapT(t.spillT('plain',1))
        s=t.colorT(raw,['plain','hill','vapor','vapor'][i])
        if i==3:m=69
    elif u=='R':b=26;s=t.statT(4)
    elif u=='Z':b=72;s=td.trappedT()
    else:raise ValueError(u)
    s=goalY(s,b,bill)
    if u in 'WQ':s=td.gaugeT(s,role)
    return h-3-b,m,s
def trialMastY(k):
    name,tag,*prev=k.split(':');n,m,s=chargeY(tag)
    return trialsH(name,n,m,s,lens=not name.endswith('h'),hist=name.endswith('h'),
                   prior=TP/(prev[0]+'.bin') if prev else None,folder=TP,footprint=t.geom12(),timeout=525)
if __name__=='__main__':
    for k in sys.argv[1:]:trialMastY(k)
~~~~~~

<a id="src-ty-other-py"></a>
## ty_other.py

[回到本节](README.md)

~~~~~~python
from ty_stem import *
def priceY(k):
    if k=='joint':
        n,m,s,g,tag,prev=proofY('lip')
        s=chan.inject(s,'    if((u+5)/6<required','''    if(g0==105&&u<=460*XS&&!a.mark&&q!=S)return;
    if((u+5)/6<required''')
        return n,m,s,g,tag,prev
    if k=='seat':
        n,m,s=southY('J')
        return n,m,redH(s),t.geom12(),None,None
    return proofY(k)
if __name__=='__main__':runProofY(sys.argv[1:],priceY)
~~~~~~

<a id="src-ty-pier-py"></a>
## ty_pier.py

[回到本节](README.md)

~~~~~~python
"""Directional upper-band allowance tests, including a free east bank."""
from ty_early import *
import wheels,heater
def railY(arg):
    label,n,m,p,r,x,w,hl=arg.split('.')
    n,m,p,r,x,w,hl=map(int,(n,m,p,r,x,w,hl));c=label[0]
    need(3848<=x<=4132 and 0<w<=5000,'fee')
    z=br.packet({'H':'V','D':'N','S':'G','M':'A','Z':'N','X':'A'}.get(c,c),p,n,r,x-3800,w,m,hi=2915)
    s=z.source
    s=chan.inject(s,f'a.r={6*w};a.l={6*w};',f'a.r=HI;a.l={6*w};')
    s=chan.inject(s,f'a.wr[j]={6*w},a.wl[j]={6*w}',f'a.wr[j]=HI,a.wl[j]={6*w}')
    if c in 'MX':
        s=chan.inject(s,'if(q==U)w.vy(240*YS);','if(q==U)w.vy(240*YS);if(q==U||q==T){w.zap();w.vx(0);}'.replace(';if(q',';\n                if(q'))
        if c=='M':s=chan.inject(s,'c<=1','c<=0')
    if c in 'DSZ':
        if c in 'DZ':
            s=between(s,'            for(int q:{U,B,L,T}', '#ifndef PROFILE','        }\n    }\n}\n')
        s=chan.inject(s,'a.grace=5;','a.grace=5;')if False else s
    if c=='Z':s=chan.inject(s,'a.attack=18;','a.attack=0;')
    s=guardY(s,hl)
    return n,m,s,br.terrain(),None
if __name__=='__main__':
    for k in sys.argv[1:]:trialY(k,railY)
~~~~~~

<a id="src-ty-proofs-py"></a>
## ty_proofs.py

[回到本节](README.md)

~~~~~~python
from ty_layers import *
from ty_ledger import *
def proofY(k):
    if k in quietY:return fixedY(k)
    if k[:-1] in ['sun','pier']:
        i=int(k[-1]);q='S'if k[0]=='s'else'W'
        n,m,s=chargeY(q+str(i),role='red')
        code=redH if q=='S'else td.guardT
        return n,m,code(s),t.geom12(),k,k[:-1]+str(i-1)if i else None
    name={'flat':'S3','lip':'P','chute':'Q','late':'T','reborn':'R1',
          'board':'K','floor':'J','west':'A0','shore':'B1'}[k]
    n,m,s=hallY(name,role='red')
    gate=name in 'PQT'
    code=td.guardT if gate else redH
    return n,m,code(s),t.geom12(),None,'pier2'if gate else 'sun2'if k=='flat'else None
if __name__=='__main__':runProofY(sys.argv[1:],proofY)
~~~~~~

<a id="src-ty-rays-py"></a>
## ty_rays.py

[回到本节](README.md)

~~~~~~python
"""Every early payment eligible in the last low-stone layer."""
from ty_other import *
def raysY(k,tag=''):
    n,m,s,g,_,parent=priceY(k)
    s=chan.inject(s,'void early(int x,int y,int q,Sky a){','''int chartY[128][248][2][2][2]{};uint64_t callsY;
void early(int x,int y,int q,Sky a){''')
    s=chan.inject(s,'    terminal();\n    if(victory<0)',r'''    int rise=max(0,(int(a.ay)+a.u+1)/Q);
    if(dash(q)&&q!=F&&a.u>=0&&a.d>=0)rise=max(rise,4);
    int h=max(2737, min(2792,2920-y+rise));
    req(h>=2700&&h<=2880&&g0<=120,"deposit");
    ++callsY;
    int j=a.mark||q==S;
    auto &slot=chartY[g0][h-2700][j][int(a.charged)][int(a.d>=0)];
    slot=max(slot, int(u));
    if(victory<0)''')
    s=chan.inject(s,'    cout<<"Cleared "',r'''    for(int p=0;p<=120;p++)for(int y=0;y<248;y++)for(int j:{0,1})for(int stock:{0,1})for(int down:{0,1}){
        auto v=chartY[p][y][j][stock][down];
        if(v)cout<<"Ray "<<p<<' '<<2700+y<<' '<<j<<' '<<stock<<' '<<down<<' '<<v<<"\n";
    }
    cout<<"Cross "<<callsY<<endl;
    cout<<"Cleared "''')
    out=TP/(k+tag+'.chart')
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=TP)as temp:
        root=Path(temp);f=root/'grid';f.write_bytes(g.encode())
        prior=root/'mask';prior.write_bytes(gzip.decompress((YA/(parent+'.gz')).read_bytes()))
        try:
            exe=chan.hall.compile(root,s)
            r=wsl(exe,f,str(n),str(m),'0','-',prior,timeout=501)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
            o=TP/('scope'+str(time.time_ns())+'.log')
            o.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout));print(str(exc.stderr)[:150]);raise
        depositH(out,r.encode(),True)
    print(k, round(time.monotonic()-start,1),flush=True)
    b=collections.defaultdict(list)
    for l in r.splitlines():
        if l.startswith('Ray'):
            p,y,j,c,d,v=map(int,l.split()[1:]);b[p,j].append((y,(v+5)//6,c,d))
    for p,t in b.items():print(p,len(t),max(t),max(t,key=lambda a:a[1]))
if __name__=='__main__':
    for k in sys.argv[1:]:raysY(k)
~~~~~~

<a id="src-ty-real-py"></a>
## ty_real.py

[回到本节](README.md)

~~~~~~python
"""Holding and peeling off the second car in room 12a.
Use the actual uninterrupted prefix at every station, not an edited state."""
from ty_pier import *
def twoMotorsY(write=False,run=False):
    home=ROOT/'host_port'/'hawser'
    ref='elevator18.head'
    source=[home/'roots.gz',home/'control.json']
    i,w=read(source[1])[ref]
    fee,_,_,seq=json.loads(gzip.decompress(source[0].read_bytes()))[i]
    need(i==86 and fee==2659 and len(seq)==18,'paid motor study')
    h=g.join(seq,enter_after_last=True)
    p=len(g.sim.expand(h))
    x=g.sim.expand(w)
    need(x[74:77]==['L,J','R,G,K','R,K'] and p==2863,'trigger action')
    q=['1'+(','+k if k else '')for k in x[:76]]
    names=['base','late','no-action']
    tails=[w,w+['14,R,G'],q[:-1]+['18,L']]
    for t in range(18):
        for b in [0,1]:
            names.append(('hold' if not b else 'jump')+str(t))
            tails.append(q+([f'{t},R,G']if t else [])+(['1,L,J']if b else []))
    dest=TR/'motor.json'
    if not run:
        result=read(dest)
    else:
        movies=g.runs([dict(inputs=h+r,time=True,player=True,stop_on_room=False,track=['ZipMover'])for r in tails])
        result=[]
        for name,tail,a in zip(names,tails,movies,strict=True):
            need(a['ok'] and a['times'][p-1]==2659*170000,'time at entry')
            z=a['frames'][-1]
            seats=[a['tracked'][f'Celeste.ZipMover@12a#{i}'][40:]for i in (1,6)]
            pos=[[j//170000,x,y]for j,(_,x,_),(_,_,y)in zip(a['times'][p:],*seats,strict=True)]
            first=[next((q[0]for q in pos if q[k]!=u),None)for k,u in [(1,3840),(2,-2840)]]
            u=a['player'] or {}
            result.append(dict(label=name,stop=a['stop'],date=a['times'][-1]//170000,
              body=z[1:],car=pos[-1][1:],first=first,now=u.get('currentLiftSpeed'),old=u.get('lastLiftSpeed'),
              buttons=tail))
        keep(dest,result,write)
    need(len(result)==len(tails) and all((z['label'],z['buttons'])==(n,v)for z,n,v in zip(result,names,tails,strict=True)),'protocol')
    by={z['label']:z for z in result}
    need(by['base']['first']==[2686,2742] and by['late']['stop']=='death'and
         by['no-action']['first']==[2686,None],'original and controls')
    for t in range(18):
        a=by['hold'+str(t)];b=by['jump'+str(t)]
        need(a['date']==2732+t and b['date']==2733+t and a['stop']==b['stop']=='done','continuous witnesses')
        need(a['body'][4]=='Climb'and b['body'][4]=='Normal' and b['body'][2]==-130,'peeling')
        need(abs(b['body'][3]+105-a['old'][1])<.001,'inheritance on jump')
        for row in [a,b]:
            need(row['first'][1]==(None if row['date']<2742 else 2742),'one car timeline')
        if t<10:need(a['now']==a['old']==[0,0],'no fake subpixel lift')
    need(by['jump9']['car']==by['jump10']['car']==[3896,-2841]and
         by['jump9']['body'][3]==-105 and by['jump10']['body'][3]<-131,'one update later')
    return dict(tapes=len(result),sources=[sh(f)for f in source+[g.EXE,g.START,dest]],time=[2659,2732,2742])
if __name__=='__main__':print(twoMotorsY('--write'in sys.argv,True))
~~~~~~

<a id="src-ty-stem-py"></a>
## ty_stem.py

[回到本节](README.md)

~~~~~~python
"""Bounded verification jobs. Exchange unmodified joint labels, not
independently attainable x and y envelopes."""
from ty_trade import *
def glazeY(s,b):
    n=122-b
    # For the last fourteen slots the maximum grant from a reset low
    # platform cannot reach 2797. On the crossing itself there are no
    # pure ups. Credit from the top of the actual body.
    f=','.join(map(str,cert('sieve')['upperRooms']['sensor'][:15]))
    s=chan.inject(s,'    constexpr int required[]={',f'''    if({n}-day<=14){{
        int rise=max(0,(int(a.ay)+a.u+1)/Q);
        if(dash(q)&&q!=F&&a.u>=0&&a.d>=0)rise=max(rise,4);
        constexpr int after[]={{{f}}};
        if((2920-y+rise)*1000+after[{n}-day]<2798000)return;
    }}
    constexpr int required[]={{''')
    return s
def ladderY(k):
    if k=='reed':return 'A0',[0,22,28,34,56]
    if k in ('arch','bluff'):return 'B1',[0,26,31,36,51]
    if k=='blade':return 'A0',[0,22,28,34,56]
    raise KeyError(k)
def productionY(name,how):
    sign=name[:-1]; index=int(name[-1]); u,w=ladderY(sign)
    count,mode,s=southY(u)
    if sign in ('bluff','arch'):s=glazeY(s,69)
    if sign=='arch':
        need(index==3,'clock')
        s=chan.inject(s,'    if((u+5)/6<required','''    if(g0>=108&&u<=750*XS&&!a.mark&&q!=S)return;
    if((u+5)/6<required''')
    if sign=='blade':
        need(index==3,'exchange after 34')
        s=glazeY(s,64)
    need(count==w[-1] and 0<=index<len(w)-1,'bounds')
    previous=None
    if index:
        last=('reed' if sign=='blade' else 'bluff' if sign=='arch' else sign)+str(index-1);previous=TP/(last+'.sky')
        before=YA/(last+'.entry.json')
        if u[0]=='B'and index==1:
            before=tw.LAY/'weather0.entry.json'
            previous=tw.TER/'tmp'/'weather0.sky'
            need(read(before)['outgoing']=='15919cc3a0b3183bad9a3209e2877fcdc368f764c59d4b14210e063fd98b9615','old')
    save=how=='mark'
    lo=w[index]+1; hi=w[index+1]
    data=YA/(name+'.entry.json')
    f=YA/(sign+'.cpp');out=YA/(name+'.out')
    need(how in ['test','read','mark'] and not(save and data.exists()),'mode')
    prog=tw.rainT(s)
    depositH(f,prog.encode(),save)
    anchor=time.monotonic()
    if index:
        row=read(before);incoming=row['outgoing']
        need(incoming and row['right']==lo-1,'incoming')
        if how!='read':need(sh(previous)==incoming,'upstream proof state')
    else:incoming=None
    if how=='read':
        a=out.read_bytes().decode()
        outgoing=read(data)['outgoing']
    else:
        with tempfile.TemporaryDirectory(dir=TP)as tmp:
            d=Path(tmp);g=d/'grid';g.write_bytes(t.geom12().encode())
            result=d/'output'
            try:
                exe=chan.hall.compile(d,prog)
                a=wsl(exe,g,str(count),str(mode),'0','-','-',str(lo),str(hi),previous or '-',result,timeout=516)
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
                fail=TP/f'reject-{name}-{time.time_ns()}.log'
                fail.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
                print(fail.name,str(exc.stderr)[:233],str(exc.stdout)[-170:]);raise
            outgoing=sh(result)if hi<count else None
            if outgoing is not None:
                ticket=TP/(name+'.sky')
                if not save:need(outgoing==read(data)['outgoing'],'mismatching proof')
                if not ticket.exists():result.replace(ticket)
                need(sh(ticket)==outgoing,'changed checkpoint')
    x=a.splitlines()
    nums=[list(map(int,l.split()))for l in x[:-1]]
    last=x[-1].split();summary=dict(zip(last[::2],map(int,last[1::2]),strict=True))
    need(list(summary)==['Cleared','red','tainted','support','terminal']and
        summary['Cleared']>=sum(nums[-1][15:18])>0 and not sum(list(summary.values())[1:]),'endpoints')
    need(all(len(x)==20 for x in nums) and [x[0]for x in nums]==list(range(lo,hi+1)) and
        all(l[4]==r[1]for l,r in zip(nums,nums[1:])),'row shape')
    if index:need(row['lines'][1]==nums[0][1],'join')
    if outgoing:
        if how!='read':need(ticket.stat().st_size==8+64*nums[-1][4],'payload')
    else:need(hi==count,'missing payload')
    need(max(x[1]for x in nums)>0,'no roots')
    depositH(out,a.encode(),save)
    entry=dict(name=name,left=lo,right=hi,clock=count,m=mode,code=sh(f),report=sh(out),
       incoming=incoming,outgoing=outgoing,lines=[nums[0][1],nums[-1][4]],
       peak=max(max(l[1:5])for l in nums),sum=summary)
    keep(data,entry,save)
    if how!='read':print(name,round(time.monotonic()-anchor,1),entry['lines'],summary['Cleared'],flush=True)
    return entry
if __name__=='__main__':
    for k in sys.argv[2:]:productionY(k,sys.argv[1])
~~~~~~

<a id="src-ty-trade-py"></a>
## ty_trade.py

[回到本节](README.md)

~~~~~~python
"""Vertical pressure experiments with a conservative x-bill. Keep the west
threshold even if an intermediate class has a stronger test."""
from ty_proofs import *
def boardY(s):
    # A stopped downwards push from the bottom of #6 against a board:
    # actual X unchanged. Allow either height while collecting the carry.
    return chan.inject(s, '    int shift=direct+(b.kick?3:0);', '''    if(stop>=29&&x>=117&&x<=123&&y>=109&&y<=112)b.either();
    int shift=direct+(b.kick?3:0);''')
def southY(k):
    n,m,s=hallY(k)
    return n,m,boardY(s)if k[0]in'ABJ'else s
def offerJY(tag,k,prev=None,maxs=495,do=True):
    n,m,s=southY(k)
    return trialsH(tag,n,m,s,folder=TP,footprint=t.geom12(),hist=do,timeout=maxs,prior=TP/(prev+'.bin') if prev else None)
if __name__=='__main__':
    for x in sys.argv[1:]:
        key,arg,*prev=x.split(':')
        offerJY(key,arg,*prev)
~~~~~~

<a id="src-ty-wind-py"></a>
## ty_wind.py

[回到本节](README.md)

~~~~~~python
"""Reprice velocity using an optimistic restart of the horizontal clock."""
from ty_mast import *
def tunnelY(speed,n=25,guard=1,marker=True):
    # 1/1000 px ceiling for x+0.5+remainder. A new turn pays one
    # plus its actual skip window. No launch height is charged here.
    c=calY()
    cap=lambda x:(x+1)*1000
    x=max(3828,3827+(speed*16667+999999)//1000000)
    z=grossY(max(325,speed+4)) if marker else max(325,speed+4)
    B={(0,1):[(cap(x),z)]};row=[]
    for j in range(1,n+1):
        due=max(0,j-8+guard)
        impulse=grossY(c['speed'][due]);G=49+impulse;V=326+grossY(impulse)
        p=c['high'][due]
        edge=cap(max(3890,3868+p));wall=cap(3861+p)
        D={}
        def add(X,Z,d,q):
            bank=D.setdefault((d,q),[])
            if any(x>=X and z>=Z for x,z in bank):return
            bank[:]=[(x,z)for x,z in bank if x>X or z>Z]
            bank.append((X,Z))
        for (d,m),items in B.items():
            for X,Z in items:
                for y,g in ((X,0),(min(X,edge),1)):
                    if y<=edge and not g:continue
                    q=1 if g else m
                    v=max(y,wall) if due else y
                    def move(u):
                        x=max(v,min(v,edge)+2000)+dxY(u)
                        return max(x,min(edge,x+6000))
                    if not d:add(move(0),Z+impulse,-1,q)
                    t=10 if d<0 else max(0,d-1)
                    if d<0:
                        z=max(240,grossY(Z))
                        add(move(z),z,t,q)
                    z=max(Z,V)
                    add(move(z),z,t,q)
                    if q:
                        z=max(Z+G,V)
                        add(move(z),z,t,g)
        B=D
        row.append(max(x for a in B.values()for x,z in a))
    return row
def compareY(h=125):
    tested=[]
    for p in range(100,h):
        w=P0Y[125-p]
        if not w:continue
        r=tunnelY(w-1,h-1-p)
        tested.append((p,w,r[-1] if r else 0))
    return tested
if __name__=='__main__':print(compareY());print(compareY(126))
~~~~~~

<a id="src-tyrise-py"></a>
## tyrise.py

[回到本节](README.md)

~~~~~~python
"""Price from the height cut, not a finished western solution."""
from pathlib import Path
import sys
TR=Path(__file__).resolve().parent
sys.path.insert(0,str(TR.parent/'balcony9'))
import balcony
from verify_balcony import *
TP=TR/'tmp'
TP.mkdir(exist_ok=True)
def parent12T():
    need(sh(BAL/'certificate.json')=='33a87b560939633161817c74afa300ec8cb835fb4b97c0f4b6516087e5ff0234','predecessor')
    return cert('balcony9')
~~~~~~

<a id="src-verify-truss-py"></a>
## verify_truss.py

[回到本节](README.md)

~~~~~~python
"""Room 12+12a price certificate. Default: rebuild source, check
incidence tables and parents, run Lean. --job NAME reexecutes that
numeric charge; --probe is per native canary / one-cost ablation.
No game actions."""
from ty_checks import *
from ty_other import priceY as verifiedPriceY
import argparse
coldQY=['hold','nadir','north','north6','north8']
jobsQY=coldQY+' sun0 sun1 sun2 flat reborn pier0 pier1 pier2 joint chute late seat'.split()
lanesQY='reed0 reed1 reed2 blade3 bluff1 bluff2 arch3'.split()
def entryY(k,execute=False):
    task='test' if execute else 'read'
    need(k in jobsQY+lanesQY,'unknown scope')
    return (productionY(k,task)if k in lanesQY else readProofY(k,verifiedPriceY,task))
def ledgerY():
    cases={k:entryY(k)for k in jobsQY+lanesQY}
    need({f.name.split('.')[0]for f in YA.glob('*.entry.json')}==set(cases) and len(cases)==24,'fee ledger')
    counters=[]
    nodes=[]
    for q,d in cases.items():
        j=q in lanesQY
        e=d['sum'if j else 'summary']
        counters.append(e['Cleared']);nodes.append(e['support'])
        a=[list(map(int,u.split()))for u in (YA/(q+'.out')).read_text().splitlines()[:-1]]
        start=1 if not j else d['left']
        end=d['n'if not j else'right']
        need([r[0]for r in a]==list(range(start,end+1)) and
            all(len(r)==20 and min(r)>=0 for r in a)and all(l[4]==r[1]for l,r in zip(a,a[1:])),'chain '+q)
        need(e['Cleared']>=sum(a[-1][15:18]) and e['Cleared']>0,'inspection '+q)
        need(bool(e['terminal'])==(q.startswith('sun')or q.startswith('pier')),'uncovered '+q)
        if not j:
            d['rootCount']=a[0][1]
    need([cases[k]['rootCount'] for k in jobsQY]==[5300,5300,53000,26500,15900,68,68,68,68,1,
             136,136,136,44,84,136,23652],'all paid inlets')
    need([cases[k]['n']for k in jobsQY]==[32,37,33,35,36,123,123,123,120,94,95,95,95,92,90,87,48],'durations')
    need([cases[k]['prior']for k in jobsQY]==[None]*6+['sun0','sun1','sun2',None,None,'pier0','pier1']+['pier2']*3+[None],'support sets')
    for k,p in [('reed0',0),('reed1',22),('reed2',28),('blade3',34),('bluff1',26),('bluff2',31),('arch3',36)]:
        need(cases[k]['left']==p+1,'staged prefix')
    need(cases['reed0']['lines'][0]==200 and [cases[k]['right']for k in lanesQY]==[22,28,34,56,31,36,51],'new supports')
    for k in ['arch3','blade3']:
        need(not cases[k]['outgoing'] and cases[k]['lines'][-1]==0,'sealed wing')
    return dict(scopes=cases,cleared=sum(counters),labels=sum(nodes),peak=max(d['peak']for d in cases.values()))
def mainY(write=False):
    f=TR/'certificate.json'
    need(not write or not f.exists(),'sealed')
    old=olderY()
    bill=totalY()
    proofs=chan.panes.proofs(False,TR,'Steps.lean','Truss')
    need(len(proofs)==37,'conditional reasoning')
    sensors=clockY()
    contacts=dict(radial=stepsY(),pressure=windY(),late=limitY(),jam=jamCheckY())
    masks=ledgerY()
    control=dict(motor=twoMotorsY(),projection=windowsY(),reject={
        k:negativeY(k,'read')for k in ['blade','arch','joint']})
    refs={p.name:sh(p)for p in sorted(TR.iterdir()) if p.suffix in ['.py','.lean','.log','.chart','.json']and p!=f}
    evidence=dict(parents=old,files=refs,ledger=masks,motion=contacts,clocks=sensors,
        oracle=control,logic=proofs,**bill,gameAdvanced=False)
    keep(f,evidence,write)
    print(sh(f),len(proofs),len(masks['scopes']),masks['cleared'],masks['labels'])
    print(bill['bill'])
    return evidence
if __name__=='__main__':
    p=argparse.ArgumentParser()
    g1=p.add_mutually_exclusive_group()
    g1.add_argument('--job',choices=jobsQY+lanesQY)
    g1.add_argument('--probe',choices=['motor','blade','arch','joint'])
    g1.add_argument('--write',action='store_true')
    args=p.parse_args()
    if args.job:entryY(args.job,True)
    elif args.probe:
        if args.probe=='motor':print(twoMotorsY(False,True))
        else:print(negativeY(args.probe,'test'))
    else:mainY(args.write)
~~~~~~
