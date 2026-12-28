# siphon · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Siphon.lean](Siphon.lean)

- [Joint.lean](#src-joint-lean)
- [Kernel.lean](#src-kernel-lean)
- [layers6.py](#src-layers6-py)
- [loans6.py](#src-loans6-py)
- [reverse6.py](#src-reverse6-py)
- [siphon.py](#src-siphon-py)
- [slots6.py](#src-slots6-py)
- [sweep.inc](#src-sweep-inc)
- [tap.cpp](#src-tap-cpp)
- [tariffs6.py](#src-tariffs6-py)
- [verify_siphon.py](#src-verify-siphon-py)

<a id="src-joint-lean"></a>
## Joint.lean

[回到本节](README.md)

~~~~~~lean
theorem cold {w : Bool} {k h t b x : Nat}
    (p : Can w t k h) (j : k < 12) (u : h ≤ x) (mem : (b,x) ∈ cuts) : b < t := by
  cases w
  · exact exclude belowEdges p j u mem belowCuts
  · exact exclude aboveEdges p j u mem aboveCuts

theorem chart : (dates.all fun v =>
    decide (v.2 ∈ cuts ∧ 146 ≤ v.1 + (v.2.1 + 1))) = true := by decide

-- 'cold' is used only on ordinary, no-motor direct entrances. If the
-- early doorway is missed the late branch does not borrow a low spawn.
theorem calendar (t u : Nat)
    (path : (87 ≤ t ∧ 59 ≤ u) ∨ (77 ≤ t ∧ 69 ≤ u) ∨
      (∃ (w : Bool) (b x k h : Nat), (t,b,x) ∈ dates ∧ k < 12 ∧ h ≤ x ∧ Can w u k h)) :
    146 ≤ t+u := by
  rcases path with ⟨_,_⟩ | ⟨_,_⟩ | ⟨w,b,x,k,h,m,j,a,d⟩
  · omega
  · omega
  · have info : (b,x) ∈ cuts ∧ 146 ≤ t+(b+1) :=
      of_decide_eq_true (List.all_eq_true.mp chart (t,b,x) m)
    have := cold d j a info.1
    omega

-- 6: distinguish a fresh F0 from a horizontal dash able to snap
-- without a full directional move. Units 1/1000, upward positive.
def bonus (z s : Nat) :=
  if s ≤ z+16000 then min (z+1000) (s+1000) else 0
def drift (z : Nat) := max z (max (bonus z 1112000) (bonus z 1120000))
def snap (z c : Nat) :=
  max (if 1112000 ≤ z+6000 then 1112000+c else 0)
      (if 1120000 ≤ z+6000 then 1120000+c else 0)
def rise (z p : Nat) := max (drift z+4001) (max (snap z 3000) (snap p 5001))

theorem bonusMono (s : Nat) {z y : Nat} (h : z ≤ y) : bonus z s ≤ bonus y s := by
  unfold bonus; split <;> split <;> omega
theorem driftMono {z y : Nat} (h : z ≤ y) : drift z ≤ drift y := by
  have := bonusMono 1112000 h
  have := bonusMono 1120000 h
  unfold drift; omega
theorem snapMono (c : Nat) {z y : Nat} (h : z ≤ y) : snap z c ≤ snap y c := by
  have prior (s : Nat) :
      (if s ≤ z+6000 then s+c else 0) ≤ (if s ≤ y+6000 then s+c else 0) := by
    split <;> split <;> omega
  have := prior 1112000
  have := prior 1120000
  unfold snap; omega
theorem riseMono {z y p q : Nat} (a : z ≤ y) (b : p ≤ q) : rise z p ≤ rise y q := by
  have := driftMono a
  have := snapMono 3000 a
  have := snapMono 5001 b
  unfold rise; omega

def climb : Nat → Nat × Nat
  | 0 => (1095001,1095001)
  | i+1 => let x := climb i; (rise x.1 x.2,drift x.1)
theorem rim : ((List.range 7).all fun i => decide ((climb i).1 < 1128000)) = true := by decide

theorem shelf (H P : Nat → Nat) (h : H 0 ≤ 1095001) (p : P 0 ≤ 1095001)
    (z : ∀ i, i < 6 → H (i+1) ≤ rise (H i) (P i) ∧ P (i+1) ≤ drift (H i))
    (n : Nat) (v : n ≤ 6) : H n < 1128000 := by
  have cover (i : Nat) (a : i ≤ 6) : H i ≤ (climb i).1 ∧ P i ≤ (climb i).2 := by
    induction i with
    | zero => exact ⟨h,p⟩
    | succ t ih =>
      obtain ⟨g,k⟩ := ih (by omega)
      obtain ⟨r,d⟩ := z t a
      exact ⟨Nat.le_trans r (riseMono g k),Nat.le_trans d (driftMono g)⟩
  exact Nat.lt_of_le_of_lt (cover n v).1
    (of_decide_eq_true (List.all_eq_true.mp rim n (List.mem_range.mpr (by omega))))

-- A short correction cannot clear the full column. On the next
-- update a long sweep either requires the high line or ends short.
theorem turn (x7 x8 pre foot : Nat)
    (short7 : x7 ≤ 1596+2+1+5)
    (sweep : x8 ≤ 1604 ∨ 1128 ≤ pre)
    (move : x8 ≤ x7+8 ∨ pre ≤ foot+4)
    (intake : 1644 ≤ x8) : 1123 < foot := by omega

theorem first (n : Nat) (route :
    (82+1 ≤ n ∨ 74+9 ≤ n) ∨ (83 ≤ n ∨ 78+9 ≤ n) ∨
    26+57 ≤ n ∨ (1+26+55+1 ≤ n ∨ 1+26+48+9 ≤ n)) : 83 ≤ n := by omega
theorem five (s f : Int) (above : s ≤ -1124) (descent : f ≤ s+5)
    (crossed : -1123 ≤ f) : -1123 ≤ f ∧ f ≤ -1119 := by omega

-- Keep early resource prices attached to the proper branches.
theorem middle (m : Nat)
    (arms : (∃ a : Nat,
       (83+40 ≤ a ∨ 74+40+26 ≤ a ∨ 18+3*37 ≤ a+2 ∨ 4*37 ≤ a+2) ∧
       (a+146+120+280 ≤ m ∨ a+77+40+443 ≤ m)) ∨
       ((18+5*37 ≤ m+2-(19+40+412) ∨ 6*37 ≤ m+2-(19+40+412)))) :
    669 ≤ m := by
  rcases arms with ⟨a,_,_⟩ | _ <;> omega

theorem through (p m e t : Nat) (a : 653 ≤ p) (b : 669 ≤ m)
    (fork : (675 ≤ e ∨ 706 ≤ e ∨ 158+521 ≤ e) ∨ (159+min 634 628 ≤ e))
    (total : p+m+e ≤ t) : 1997 ≤ t := by omega
theorem west (p m e t : Nat) (a : 653 ≤ p) (b : 669 ≤ m)
    (fork : 159+min 634 628 ≤ e) (total : p+m+e ≤ t) : 2109 ≤ t := by omega

theorem window (g n : Nat) (h : g ≤ 2122)
    (cuts : n+222+513+4*37+7*37 ≤ g+20 ∨
            n+557+259+4*37+7*37 ≤ g+20+8 ∨
            n+1113+4*37+7*37 ≤ g+20) : n ≤ 1000 := by omega
~~~~~~

<a id="src-kernel-lean"></a>
## Kernel.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192
namespace Siphon

-- Terminal demands for cold 6c. After the last spring the state is Normal.
theorem spacing (p f s : Nat) (n : p + f + s ≤ 32)
    (fast : f ≤ 10*p) (rest : p ≤ s+1) : 4001*f+3170*s ≤ 114367 := by omega

theorem lowSpring (p f s : Nat) (n : p + f + s ≤ 36)
    (fast : f ≤ 10*p) (rest : p ≤ s+1) : 4001*f+3170*s < 131000 := by omega

theorem highSpring (p f s d j : Nat) (first : d ≥ 1)
    (touch : d = 1 → 1317000 ≤ 1000*(j+1)+4001)
    (paid : 115000 ≤ 4001*f+3170*s) (fast : f ≤ 10*p) (rest : p ≤ s+1) :
    35 ≤ d+p+f+s ∨ (34 ≤ d+p+f+s ∧ 1312 ≤ j) := by
  have h : 33 ≤ p+f+s := by
    by_cases g : p+f+s ≤ 32
    · have := spacing p f s g fast rest
      omega
    · omega
  omega

-- For a dry exit up to ten fast steps can have been prepaid. Split the
-- maximum at the last p for which all ten steps of each pulse can be used.
def qmax (n : Nat) :=
  let k := (n-10)/11
  min (4001*n) (max (3170*n+8310+5140*k) (4001*(n-(k+1))))

theorem dryLimit {n p f s : Nat} (clock : p+f+s ≤ n) (fast : f ≤ 10+10*p) :
    4001*f+3170*s ≤ qmax n := by
  unfold qmax
  dsimp only
  by_cases i : p ≤ (n-10)/11 <;> omega

inductive Finish (j : Nat) : Nat → Prop where
  | dry {n p f s : Nat} : p+f+s ≤ n → f ≤ 10+10*p →
      1451000 ≤ 1000*(j+1)+4001*f+3170*s → Finish j n
  | high {n : Nat} : 34 ≤ n → 1312 ≤ j → Finish j n
  | other {n : Nat} : 35 ≤ n → Finish j n

def needJ (n : Nat) :=
  max 1277 (min ((1451000-qmax n-1)/1000) (if 35 ≤ n then 1277 else if 34 ≤ n then 1312 else 1400))

theorem lowerJ {n j b : Nat} (x : Finish j n) (d : n ≤ b) (lo : 1277 ≤ j) :
    needJ b ≤ j := by
  unfold needJ
  cases x with
  | dry c f _ =>
    have := dryLimit (Nat.le_trans c d) f
    omega
  | high a h =>
    by_cases z : 35 ≤ b
    · rw [if_pos z]; omega
    · rw [if_neg z, if_pos (by omega)]; omega
  | other h => rw [if_pos (by omega)]; omega

def base (w : Bool) : Nat := if w then 1328000 else 1304000
def target (w : Bool) (b : Nat) :=
  if 1378 < needJ b then 1500000 else max (base w) (1000*needJ b)

theorem atDoor {w : Bool} {n j b h : Nat} (x : Finish j n) (d : n ≤ b) (lo : 1277 ≤ j)
    (hi : j ≤ 1378) (a : 1000*j ≤ h) (f : base w ≤ h) : target w b ≤ h := by
  have := lowerJ x d lo
  unfold target; rw [if_neg (by omega)]; omega

-- Conditional transfer above / below the pillar.
abbrev Rows := List (List Nat)
def cell (m : Rows) (t k : Nat) : Nat := (m.getD t []).getD k 0
def slat (x s : Nat) :=
  if s ≤ x+6000 then min (s+1000) (x+6000)
  else if s ≤ x+19000 then min (s+1000) (x+1000)
  else 0
def enter (w : Bool) (x : Nat) :=
  if w then max x (max (slat x 1288000) (slat x 1328000)) else x

theorem slatMono (s : Nat) {x y : Nat} (h : x ≤ y) : slat x s ≤ slat y s := by
  unfold slat
  split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem inc (w : Bool) {x y : Nat} (h : x ≤ y) : enter w x ≤ enter w y := by
  have := slatMono 1288000 h
  have := slatMono 1328000 h
  unfold enter
  split <;> omega

def edges (k : Nat) : List (Nat × Nat) :=
  if k < 10 then [(k+1,4001)] else
  if k = 10 then [(11,3170)] else [(11,3170),(0,0)]

-- t includes the 6c price after crossing at the very same integer j.
inductive Can (w : Bool) : Nat → Nat → Nat → Prop where
  | done {n k h j : Nat} : 1277 ≤ j → j ≤ 1378 → base w ≤ h → 1000*j ≤ h →
        Finish j n → Can w n k h
  | more {k h a j u n : Nat} : (j,a) ∈ edges k → u ≤ enter w h + a →
        Can w n j u → Can w (n+1) k h

def check (w : Bool) (r : Rows) (limit : Nat) :=
  (List.range (limit+1)).all fun b => (List.range 12).all fun k =>
    decide (cell r b k ≤ target w b) &&
    (if b = 0 then true else (edges k).all fun e =>
      decide (e.1 < 12 ∧ enter w (cell r b k - 1) + e.2 < cell r (b-1) e.1))

theorem demand {w : Bool} {r : Rows} {n k h : Nat}
    (ok : check w r 74 = true) (p : Can w n k h)
    (valid : k < 12) {b : Nat} (d : n ≤ b) (s : b ≤ 74) : cell r b k ≤ h := by
  have test (t j : Nat) (a : t ≤ 74) (e : j < 12) :=
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp
      (List.all_eq_true.mp ok t (List.mem_range.mpr (by omega))) j (List.mem_range.mpr e))
  induction p generalizing b with
  | done l g f a v =>
    exact Nat.le_trans (of_decide_eq_true (test b _ s valid).1) (atDoor v d l g a f)
  | @more k h a j u n mem small _ ih =>
    have pass := (test b k s valid).2
    rw [if_neg (by omega)] at pass
    have step := of_decide_eq_true (List.all_eq_true.mp pass (j,a) mem)
    have q := ih step.1 (b:=b-1) (by omega) (by omega)
    have absurd (bad : h < cell r b k) : False := by
      have z : h ≤ cell r b k - 1 := by omega
      have m := inc w z
      exact Nat.not_le_of_lt step.2 (Nat.le_trans q (Nat.le_trans small (Nat.add_le_add_right m _)))
    exact Nat.le_of_not_lt absurd

def protects (r : Rows) (c : List (Nat × Nat)) :=
  c.all fun v => decide (v.1 ≤ 74) && (List.range 12).all fun k => decide (v.2 < cell r v.1 k)

theorem exclude {w : Bool} {r : Rows} {k h t b x : Nat} {c : List (Nat × Nat)}
    (ok : check w r 74 = true) (p : Can w t k h) (j : k < 12)
    (u : h ≤ x) (mem : (b,x) ∈ c) (v : protects r c = true) : b < t := by
  have test := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp v (b,x) mem)
  have m := of_decide_eq_true (List.all_eq_true.mp test.2 k (List.mem_range.mpr j))
  by_cases a : t ≤ b
  · exact False.elim (Nat.not_le_of_lt m (Nat.le_trans (demand ok p j a (of_decide_eq_true test.1)) u))
  · omega
~~~~~~

<a id="src-layers6-py"></a>
## layers6.py

[回到本节](README.md)

~~~~~~python
"""Primary chronology and diagnostic saturation. Recompile and compare by default."""
from siphon import *
cases6={
    'A':('A',82,1),'W':('W',82,1),'both':('R',56,1),
    'low':('L',56,1),'drop':('f',86,1),
    'oldA':('A',82,0),'oldW':('W',82,0),'reset':('R',56,0),
    'fall':('f',86,0),'wide':('d',86,0),
    'pass':('f',86,16384),'dual':('I',82,0)}
def name6(k):return S6/('tally-'+k+'.json')
def interval(k,r):
    wet=k[0].islower()
    return dict(n=len(r),gate=r[-1][1],slab=r[-1][2],drop=r[-1][3],cap=r[-1][4],
                price=r[-1][12],touch=r[-1][-1],width=r[-1][7],
                approach=[u[:9] for u in r if u[1] or u[2]])
def audit6(k,v,sig):
    c,n,a=cases6[k]
    b=v['rows'];h=v['header']
    need(v['tag']==c and v['source']==sig and h[:3]==[ord(c),n,a]and h[3]==h[4]and h[3]==
         (68 if c in 'AWI'else 2 if c=='R'else 1 if c in 'HL'else 32144 if c=='d'else 20090),'stamp')
    need(len(b)==n and all(len(r)==15 and r[0]==j and min(r[9:12])>0 for j,r in enumerate(b,1)),'timeline')
    for i in (1,2,3,4,13,14):
        x=b[-1][i]
        need(0<=x<=n and [r[i]for r in b]==([0]*(x-1)+[x]*(n-x+1)if x else[0]*n),'date')
    for j in (5,6,7,8,10,11,12):
        u=[r[j]for r in b];need(u==sorted(u),'monotone')
    need(all(bool(r[2])==bool(r[12]) and bool(r[1])==bool(r[5])==bool(r[6])==bool(r[7])for r in b),'coverage')
    return interval(c,b)
def run(keys,threads,write):
    with tempfile.TemporaryDirectory(dir=S6) as t:
        art=compile6(Path(t),code())
        def job(k):
            z=trial6(art,*cases6[k])
            audit6(k,z,[*art[2],sh(art[1]['6a'if z['tag'].islower()else'6'])])
            wire=(json.dumps(z,separators=(',',':'))+'\n').encode()
            f=name6(k)
            if write:f.write_bytes(wire)
            need(f.read_bytes()==wire,'tally '+k)
        with ThreadPoolExecutor(threads)as workers:list(workers.map(job,keys))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('keys',nargs='*')
    p.add_argument('--threads',type=int,default=2)
    p.add_argument('--write',action='store_true')
    args=p.parse_args();run(args.keys or list(cases6),args.threads,args.write)
~~~~~~

<a id="src-loans6-py"></a>
## loans6.py

[回到本节](README.md)

~~~~~~python
"""Isolated imports of the earlier geometric and tower proofs."""
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'flume'))
import check_flume as fl
from sums import *

def high_after():
    # A high spring erases a pending dash phase; allow F0 on the very
    # next read. Even if all ground and crystal requirements are free,
    # two consecutive requests still need twelve paid player updates.
    rows=[]
    machine={11:0};gains=[]
    for n in range(38):
        v=[]
        for p in range(n+1):
            if p and 1+12*(p-1)>n:continue
            f=min(10*p,n-p-max(0,p-1))
            v.append([p,f,4001*f+3170*(n-p-f)])
        bound=max(w[-1]for w in v)
        need(max(machine.values())==bound,'clock decomposition')
        gains.append(bound)
        if n==32:rows=v
        new={}
        for i,h in machine.items():
            if i==11:new[0]=max(h,new.get(0,0))
            k=min(i+1,11);new[k]=max(new.get(k,0),h+(3170 if i>=10 else 4001))
        machine=new
    need(gains[32]==114367<115000<=gains[33]and gains[36]<131000<=gains[37],'spring spacing')
    return dict(gains=gains,actions=rows)
def reserve(total,b):
    # Reverse the invoice without reusing the forward break dates. How
    # high must one already be at the 6b seam for this split to work?
    out=[]
    for n in range(total+1):
        pay=total-n
        if pay>=40:x=1277
        else:
            plain=math.ceil(Q(1451000-loans.quota(pay),1000))-1
            wet=1400 if pay<34 else math.ceil(Q(1317000-4001,1000))-1 if pay==34 else 1277
            x=max(1277,min(wet,plain))
        low=fly(b,0,False)[n]//1000
        high=fly(b,0,True)[n]//1000
        y=min(1378,max(0,low if low>=1304 else 0,high if high>=1328 else 0))
        if pay>=40:need(y==0,'early budget still below both thresholds')
        need(y<x,('dual',total,b,n,x,y))
        out.append([n,pay,x,y])
    return out
def charge(n,h,x):
    need(77<=n<=86 and 1123<=h<=(1205 if n<86 else 1210)and x<=2031,'early arrival')
    base=max(1158,h+1)
    a=lists(0,base);s=[]
    for j,p,q,d,t,r,u,v,left,right in a:
        need(t in (33,34)and r>=38 and j<=1378,'after spring')
        z=min(40,d,t+1,r)
        s.append([j,p,q,d,t+1,r,z,p+z,q+z])
    # Tuple: total price, common physical j, 6b price, capped 6c price.
    prices=[min([x[pos+6],x[0],x[pos],x[6]]for x in s)for pos in (1,2)]
    u=min(z[0]for z in prices)
    need(u<=76,'cost cap')
    inv=reserve(u-1,base)
    return dict(t=n,upper=h,east=x,start=base,legs=prices,body=u,road=n+min(u,69),
                items=s,inverse=inv,minimumGap=min(x-y for _,_,x,y in inv))
def stages():
    old=cert('flume')
    need(fl.sources()==old['parents'],'ancestor')
    _,r,a,F=atlas()
    ps=fl.pillars
    need(ps.validate_source()==old['mechanics']and [ps.screen(F,r,a),ps.transfer(F,r)]==old['shapes'],'gift geometry')
    need(detours()==old['detours'],'walks')
    y=fl.well.charts()
    need(y==old['tower'] and fl.check_bounds(y)==old['prepaid']and towerTest(y)==old['inverse'],'towers')
    grids={k:read(Z/('grid-'+k+'.json'))for k in ['6','6a','reset']}
    c=pair(y,grids)
    need(c==old['joint'] and [c[x]for x in ['motor','lowReset','highReset']]==[69,69,59],'old side prices')
    graph=cert('landmarks')['projection']
    v=chain.short(graph,'6','6b',6,cut.early)
    need([q for q in v if len(q)<=5]==old['detours']['before']and len(v)==42,'before 6b')
    for q in v[1:]:
        need(q[-3:]==['6','6a','6b'] and q[0] in ('6z','6zb','6a','5','5a'),'extra path')
        if len(q)<=5:need('7zb'not in q,'spring')
        if len(q)==6:need(q[0]!='5a'and(q[0]!='5'or ['5','6']in [q[i:i+2]for i in range(4)]),'West')
    s=high_after()
    r0=read(HERE/'tally-drop.json')['rows']
    need(len(r0)==86 and r0[76][1]==77 and not any(x[1]for x in r0[:76]),'sill dates')
    front=[charge(t,r0[t-1][5],r0[t-1][7])for t in range(77,87)]
    late=min(c['motor'],c['lowReset'],c['highReset'],*[x[0] for x in summary(lists(0,1211))])
    least=min(*[f['road']for f in front],87+late)
    need(least==146 and late==59,'joined prices')
    return dict(contacts=s,towers=len(y['towers']),prices=[69,69,late],calendars=front,late=87+late,
                floor=least,alternatives=v,checks=old['shapes'][0],signed=old['lateWindow']['checks'])
if __name__=='__main__':
    z=stages()
    if '--json'in sys.argv:print(json.dumps(z,separators=(',',':')))
    else:print(z['floor'],[(j['t'],j['body'],j['road'],j['minimumGap']) for j in z['calendars']])
~~~~~~

<a id="src-reverse6-py"></a>
## reverse6.py

[回到本节](README.md)

~~~~~~python
"""Independent least-height price vectors. The Lean kernel checks
inequalities of the vectors, not the Python which proposed them."""
from tariffs6 import *
import re
def target(hi,n):
    dry=max(4001*f+3170*(n-f-p) for p in range(n+1)for f in [min(10*p+10,n-p)])
    j=max(1277,min((1451000-dry-1)//1000,1277 if n>=35 else 1312 if n==34 else 1400))
    if j>1378:return 1500000
    return 1000*max(j,1328 if hi else 1304)
def motion(hi,x):
    y=x
    if hi:
        for s in [1288000,1328000]:
            if x>=s-19000:y=max(y,min(s+1000,x+1000))
            if x>=s-6000:y=max(y,min(s+1000,x+6000))
    return y
def edges(i):
    if i<10:return [(i+1,4001)]
    if i==10:return [(11,3170)]
    return [(11,3170),(0,0)]
def threshold(hi,prior):
    # Exactly integer binary search, to one milli-unit.
    def back(req):
        a,b=0,req
        while a+1<b:
            c=(a+b)//2
            if motion(hi,c)<req:a=c
            else:b=c
        need(motion(hi,b-1)<req<=motion(hi,b),'frontier')
        return b
    v=[]
    for t in range(75):
        z=target(hi,t)
        v.append([min([z]+([back(v[-1][j]-fee)for j,fee in edges(i)] if t else [])) for i in range(12)])
    for a in prior:
        n=a['body']-1
        need(min(v[n])>1000*a['start'],'converse')
    return v
def build(c):
    lines=[(S6/'Kernel.lean').read_text(encoding='utf8')]
    def pack(xs):return ',\n  '.join(json.dumps(x,separators=(',',':'))for x in xs)
    chk=[(z['body']-1,z['start']*1000)for z in c]
    lines.append('def cuts : List (Nat × Nat) := '+str(chk))
    lines.append('def dates : List (Nat × Nat × Nat) := '+
                 str([(z['t'],p,u) for z,(p,u)in zip(c,chk,strict=True)]))
    scan={}
    for w,hi,k in [('below',False,'false'),('above',True,'true')]:
        r=threshold(hi,c)
        scan[w]=[[m+1,h,min(r[m]),min(r[m])-h]for m,h in chk]
        lines.extend([f'def {w} : Rows := [\n  '+pack(r)+']',
         f'theorem {w}Edges : check {k} {w} 74 = true := by decide',
         f'theorem {w}Cuts : protects {w} cuts = true := by decide'])
    lines.append((S6/'Joint.lean').read_text(encoding='utf8'))
    names=re.findall(r'^theorem (\w+)','\n'.join(lines),re.M)
    lines.extend(['#print axioms '+n for n in names]+['end Siphon',''])
    return '\n'.join(lines),names,scan
def formal(c,write):
    s,names,v=build(c)
    p=S6/'Siphon.lean'
    if write:p.write_bytes(s.encode())
    need(p.read_bytes()==s.encode(),'generated Lean')
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    t=subprocess.run([exe,'-DwarningAsError=true',p],capture_output=True,text=True,encoding='utf8',timeout=160)
    if t.returncode or t.stderr:
        print(t.stdout[:2400],t.stderr[:400],flush=True)
    a=t.stdout.splitlines()
    need(not t.returncode and not t.stderr and len(a)==len(names)and
         all(x.startswith("'Siphon."+n+"'")for x,n in zip(a,names,strict=True))and
         'sorryAx'not in t.stdout and 'ofReduceBool'not in t.stdout,'Lean check')
    return dict(log=a,**v)
if __name__=='__main__':
    q=formal(cold()['calendars'],'--write'in sys.argv)
    print('Lean',len(q['log']),q['above'])
~~~~~~

<a id="src-siphon-py"></a>
## siphon.py

[回到本节](README.md)

~~~~~~python
"""Use the proved Hem transfer, but price sideways stops and real slat descent."""
import sys,subprocess,tempfile,json,time,math,hashlib
from pathlib import Path
S6=Path(__file__).resolve().parent
P=S6.parent
sys.path.insert(0,str(P/'hem'))
from ledger10 import *
from config import atlas,box
import argparse
def sha(k):return hashlib.sha256(k.encode()).hexdigest()
def code(opt='xLh',stride=40):
    s=fall(opt,stride)if stride else three(opt)
    def sub(x,y,n=1):
        nonlocal s
        need(s.count(x)==n,('six',x,s.count(x)))
        s=s.replace(x,y)
    sub('W=320','W=400');sub('HI=316','HI=396')
    sub('s.size()==46','s.size()==56')
    sub('abs(x+m.bx-3928)<=11&&f+m.by>=-2327&&f+m.by<=-2302',
        'abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18',2)
    sub('y<225','y<240')
    # Slats: a physical main descent through a supporting pixel must stop;
    # if a dash lip correction is possible, a side displacement and one step.
    sub('if(at(x,f+i).inside)break;', 'if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;')
    sub('bool over=q!=2', '''if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2''')
    # Side and upper limits.
    sub('static bool hit(int,int,A);','''static bool hit(int,int,A);
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static void bump(int f);''')
    sub('for(int i=l;i<=r;i++){','''eastern(x,f,east/1000,r);
        for(int i=l;i<=r;i++){''')
    i=s.index('        int z=max(0,f);',s.index('    void submit('))
    j=s.index('        if(at(x,z).inside)',i)
    # Record over-the-line possible contacts before exits, even if moving
    # farther east would have been blocked. Allow both top-clamp positions.
    s=s[:i]+'''        if(margin(x,f))return;
        if(f>m.sy)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
'''+s[j:]
    i=s.index('        if(z<=5){won=true;')
    j=s.index('        if(!(mode&4096)',i)
    s=s[:i]+s[j:]
    sub('(at(x,z-1).stand||at(x,z).optional)', '(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)',2)
    # Standing clamp could convert an already flattened Y to zero.
    sub('if(flat(q)&&at(x,z).ground&&p.leg==1)', 'if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1)')
    # A diagonal stopped vertically by the upper boundary could keep
    # a wet horizontal phase despite its y speed being zero. Permit
    # the flat leg as well, and preserve that speed on natural end.
    sub('if(flat(source)&&!p.leg){z.r=z.l=160;z.fall=0;}',
        'if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}')
    # A side camera rounds a still-flying diagonal from 169.706 to
    # 170. Give this even to freshly cast diagonals. Cover the last
    # possible -120 rebound lease before a new ordinary jump as well.
    sub('diag(q)?2830:', 'diag(q)?(m.room==7?2835:2830):')
    sub('int k=rate(source);','''if(m.room==7&&tick<=10)plan(x,f,49+charge,z,false);
                int k=rate(source);''')
    # Explicitly guard the unused q slots when admitting subfamilies.
    sub('int k=key/N;', 'int k=key/N;require(k<53||k>=59,"reserved tier");')
    return s
def board(name):
    _,rs,_,F=atlas()
    z=rs[name];six=name=='6'
    x=z['x'];y=-1248
    need([x,z['width'],z['height']]==([1296,320,180]if six else[1616,392,192]),'map')
    def items(k):return [b for b in z['entities']if b['type']==k]
    r,=items('refill')
    def pack(l):return ' '.join(map(str,[len(l)]+[v for row in l for v in row]))
    b=[[l['x']-x,l['y']-y,l['width'],5]for l in items('jumpThru')]
    a=[[l['x']-x,l['y']-y-3,l['width'],3]for l in items('spikesUp')]
    top=z['y']-18-y;bottom=(-1028 if six else -1009)-y
    header=[6 if six else 7,x,y,4,z['width']-3,top,0,bottom,r['x']-x,r['y']-y]
    rows=[' '.join(map(str,header)),pack(b),pack(a),'0','0']
    for j in range(-3,34):
        rows.append(''.join('1'if (x//8+i,y//8+j)in F else'0'for i in range(-3,53)))
    return '\n'.join(rows)+'\n'
def compile6(d,s):
    inc=d/'t.inc';inc.write_bytes(s.encode())
    grids={}
    for k in ['6','6a']:
        g=d/k;g.write_bytes(board(k).encode());grids[k]=g
    prog=d/'siphon'
    file=S6/'tap.cpp'
    wsl('g++','-O3','-msse4.1','-std=c++20','-Wall','-Werror','-Wextra','-I',d,file,'-o',prog,capture=False,timeout=90)
    return prog,grids,[sh(inc),sh(file)]
def trial6(a,k,days,mode=0,q=None):
    rm='6a'if k.islower()else'6'
    t=time.monotonic()
    v=wsl(a[0],a[1][rm],k,str(days),str(mode),*([q]if q else []),timeout=510)
    if q:return v
    h,*b=[list(map(int,x.split()))for x in v.splitlines()]
    print(k,mode,h,b[-1],round(time.monotonic()-t,2),flush=True)
    return dict(tag=k,source=[*a[2],sh(a[1][rm])],header=h,rows=b)
def exploratory(ks,n=2,**opt):
    with tempfile.TemporaryDirectory(dir=S6)as t:
        a=compile6(Path(t),code(**opt))
        def task(r):
            k=r[0];n,m=map(int,r[1:].split(','))
            v=trial6(a,k,n,m)
            print(k,v['rows'][-4:],flush=True)
            return v
        with ThreadPoolExecutor(n)as pool:return list(pool.map(task,ks))
if __name__=='__main__':exploratory(sys.argv[1:])
~~~~~~

<a id="src-slots6-py"></a>
## slots6.py

[回到本节](README.md)

~~~~~~python
"""Counterexample harness. Form prefixes of real chapter inputs, never states."""
from layers6 import *
from draw10 import LF,extended
from collections import Counter
film=LF.film
pulses=[['4,R,G,J','6,R,J','1,R,G,K','5,R,K'],['6,R,D,X','1,R,G,J','7,R'],
    ['1,R,X','4,R,U','1,G,J','6,R,J'],['1,D,X','8,D','3,L','9,R'],['4,L,D','4,D','7,R,D'],
    ['1,U,Z','6,U','1,R,J','6,R,G,K','1,G,J'],['3,D','2,R,G','1,L,K','4,L,K','5,R,G,J'],
    ['2','1,R,J','2,R,G,J','1,G,K','7,R'],['3,D','2,R,D,Z','5,R','6,R,K','1,R,J'],
    ['18,D,X'],['17,D,R'],['14,D,L'],['22,R,X'],['11,R','3,D,J','15,R,D'],['16,R,D,X']]
splits={'6':(6,818,[0,12,25,40,47,60,69,88,99,113]),
        '6a':(7,973,[11,18,20,21,22,23,24,27,29,31,32,33,34,35,36,38,41,45,48,53,60,80,90,104,137])}
def root():
    r=read(film.D/'result.json')
    z=ROOT/r['source']
    T=film.rows_from_receipt(z)
    y,=film.runs([dict(inputs=film.join(T),time=True,stop_on_room=False)])
    need(y['time']==2887*170000 and y['events'][-1][1:]==['cutscene','end_city'] and y['stop']=='cutscene','full replay')
    return T,y,[sh(k) for k in [film.START,z,film.EXE]]
def alt(x,y,f):
    return (x[0]<1699 and x[1]<-1123 and y[0]<1699 and y[1]>=-1123 and f=='6a')
def emit(f,lines):
    f.write_bytes((''.join(' '.join(map(str,row))+'\n' for row in lines)).encode('ascii'))
def one(u,k,T,y):
    j,off,cuts=splits[k];src=film.D/(k+'.state');s=read(src)
    before=s['frame']-read(film.START)['frame']
    need(y['times'][before-1]==off*170000 and [s['frame'],'entered',k]in y['events'],'origin')
    e=next(t for t in s['entities']if t['type']=='Celeste.Player')
    idle,=[b['f']['state']for b in e['c']if b['type']=='Monocle.StateMachine']
    p0={**e['f'],'StateMachine.State':idle}
    raw=film.sim.expand(T[j]);words={};films=[]
    for cut,tag in [(-1,0)]+[(a,b)for a in cuts for b in range(len(pulses))]:
        plan=raw if cut<0 else raw[:cut]+film.sim.expand(pulses[tag])
        ids=[words.setdefault(tuple(film.sim.compress(plan[:ix+1])),len(words))for ix in range(len(plan))]
        films.append((cut,tag,ids))
    queries=[dict(inputs=list(w),rows='last',player=True,time=True,stop_on_room=False)for w in words]
    parts=film.runs([dict(state=LF.wslpath(src))]+[dict(batch=queries[i:i+96])for i in range(0,len(queries),96)])[1:]
    data=[z for b in parts for z in b['results']]
    need(len(data)==len(queries)and all(z['ok']and not z.get('warnings')for z in data),'records')
    checks=[];claims=[];seen=set();wrong=[];obs=set();pairs=set();angles=Counter();witness={}
    for cut,tag,ids in films:
        chain=[(p0,0)]
        for i,o in enumerate(ids):
            r=data[o]
            if cut==-1:
                need(r['frames'][-1]==y['frames'][before+i] and r['time']+off*170000==y['times'][before+i],'desync')
            if r['stop']!='done' or r['transitioning']:break
            if r['time']==(len(chain)-1)*170000:continue
            need(r['time']==len(chain)*170000,'phase')
            chain.append((r['player'],i+1))
        if cut==-1:
            need(len(chain)>100,'trunk')
        old=None;base=0
        for t,(p,rawend)in enumerate(chain):
            a=extended(p,t,old)
            if not t:
                old=a
                if k=='6a':base=-1
                continue
            b=old;old=a
            X,Y=a[1:3];x0,y0=b[1:3]
            if k=='6'and X>=1532 and Y>=-1100:break
            if k=='6a' and X<1699 and Y<-1123:base=-1
            if k=='6a' and alt((x0,y0),(X,Y),k):
                obs.add((X,Y))
                need(1644<=X<=1692 and -1123<=Y<=-1119,('line',cut,tag,t,x0,y0,X,Y))
                base=t
                if cut==-1:witness['intake']=[t,rawend,b,a]
            if base<0 or t==base:continue
            q=[t-base,*a[1:]];prior=[0,*b[1:]]
            if cut==-1 and k=='6a'and x0<1699<=X:witness['column']=[t,rawend,b,a]
            if cut==-1 and k=='6a'and y0<=-1080<Y:witness['lip']=[t,rawend,b,a]
            pair=tuple(prior+q)
            if pair in seen:continue
            seen.add(pair);pairs.add(tuple(prior[1:]+q[1:]))
            if 25<=a[3]<=34:angles[a[-1]]+=1
            z=q.copy()
            if q[0]>10 and ((a[4] and a[7]>205)or(a[5]and a[6]>205)):
                vx=p['Speed'][0];w=p['wallSpeedRetained']
                tick,boost,move,hop=[p[f]for f in ('wallBoostTimer','wallBoostDir','moveX','hopWaitX')]
                need(vx*w<0 and (tick<=0 or boost!=move or boost*w<0),'future refund')
                wrong.append([len(checks)//2,t,cut,tag,vx,w,tick,boost,move,hop])
                for i in [6,7,13,14,15,16,17,18]:z[i]=0
            checks.extend((prior,q));claims.extend((prior,z))
    f=u/(k+'.trace');g=u/(k+'.usable')
    emit(f,checks);emit(g,claims)
    return dict(size=len(checks)//2,mask=len(pairs),cases=len(films),states=len(data),loss=wrong,
                origins=sorted(map(list,obs)),angles=sorted([list(x)for x in angles.items()]),events=witness,
                stamps=[sh(src),sh(f),sh(g)])
def replay(p):
    T,y,ids=root()
    out={'sources':ids}
    for k in splits:
        c=one(p,k,T,y);out[k]=c
        print('issued',k,c['size'],c['mask'],len(c['origins']),len(c['loss']),c['angles'],flush=True)
    return out
def launch(a,p,v,tag,mode,suffix='trace'):
    k='6a'if tag.islower()else'6'
    try:r=trial6(a,tag,150,mode,p/(k+'.'+suffix)).split()
    except subprocess.CalledProcessError as x:
        print(x.stderr[:500],flush=True)
        raise
    need(r==['7'if k=='6a'else'6','tested',str(v[k]['size'])],'probe count')
def test(p,v):
    a=compile6(p,code())
    for tag in ['A','f']:
        launch(a,p,v,tag,131072|8388608)
        launch(a,p,v,tag,0,'usable')
    print('probed',flush=True)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=S6)as t:
        p=Path(t);v=replay(p);print(v['6a']['events'],flush=True);test(p,v)
~~~~~~

<a id="src-sweep-inc"></a>
## sweep.inc

[回到本节](README.md)

~~~~~~cpp
// Baton: permissive time-indexed controller, based on Stride.
// Every price is independent of witness inputs. The old branch that
// dropped a live varJumpSpeed on F0 is available as a negative control.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
#include <smmintrin.h>
using namespace std;

static void require(bool yes,const char* why){if(!yes){cerr<<why<<endl;exit(3);}}
constexpr int W=400, Y=248, LO=4, HI=396, N=Y*W, Q=213, INF=32767;
// q=0,1 normal incl Climb without/with stock; q=2 F0; q=3..12 U; q=13..22 diagonally up.
// 23/24 hot WB or spring; 25..34 other dashes. 35..48: launch/recent
// jump up to age 6; 49..56: launch/recent hyper up to age 3.
bool up(int q){return q>=3&&q<=12;}
bool diag(int q){return q>=13&&q<=22;}
bool flat(int q){return q>=25&&q<=34;}
bool hot(int q){return q==23||q==24||q==51||q==52;}
bool stuck(int q){return q>=59;}
bool normal(int q){return q<2||hot(q)||(q>=35&&q<59);}
bool locked(int q){return (q>=35&&q<59)||hot(q);}
bool stock(int q){return q==1||q==24||(q>=35&&q<59&&q%2==0);}
int rate(int q){return q>=49||hot(q)?7:q>=35?7-(q-35)/2:0;}
int tier(int k,bool full){return k==0?int(full):35+2*(7-k)+int(full);}
int age(int q){return stuck(q)?1+(q-59)%10:q==2?0:q>=25?q-24:(q-3)%10+1;}
int adr(int x,int f,int q=0){return (q*Y+f)*W+x;}
int cap(int u){return u>2400?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>2400?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    uint16_t fall,down,leg,pad[5];
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?sr2:0;sr2=right?sr3:0;sr3=right?sr4:0;sr4=0;
        sl=left?sl2:0;sl2=left?sl3:0;sl3=left?sl4:0;sl4=0;
    }
    // clk=1+min(11,age), plus 16 if a phase still in Dash has charge.
    bool grow(A t){
        struct Pair{__m128i x,y,z;};
        const auto a=bit_cast<Pair>(*this),b=bit_cast<Pair>(t);
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),176);
        auto e=_mm_max_epu16(a.y,b.y);
        auto f=_mm_max_epu16(a.z,b.z);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        change=_mm_or_si128(change,_mm_xor_si128(a.z,f));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e,f});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==48 && offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11);
A combine(A a,A b){a.grow(b);return a;}
static bool hit(int,int,A);
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static void bump(int f);
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j<79)return j;if(j>=165)return (j-165)%2;if(j>=145)return 25+(j-145)%10;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
struct Table{
    int stage=0;
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        if(hit(stage,key,p))return;
        arc++;
        int k=key/N;require(k<53||k>=59,"reserved tier");
        if(flat(k)){
            require(p.leg<=2,"leg");
            if(p.leg)key=key%N+N*(145+(p.leg-1)*10+k-25);
        }else p.leg=0;
        if(normal(k)){
            int z=(p.grace>0)+2*int(p.hot>0||p.late>0);
            if(k<2&&p.fall)key=key%N+N*(165+8*((p.fall-1)/40)+2*z+k);
            else if(z)key=key%N+N*(79+22*(z-1)+lane(k));
        }
        auto &u=m[key];
        bool unseen=testing&&!u.clk;
        if(u.grow(p)){
            if(unseen)touched.push_back(key);
            revised++;
            if(!queued[key]){queued[key]=1;list.push_back(key);}
        }
    }
    void clear_test(){
        for(int k:touched){m[k]={};queued[k]=0;}
        touched.clear();list.clear();
    }
    void all(){
        list.clear();
        for(int i=0;i<int(m.size());++i)if(m[i].clk){
            list.push_back(i);queued[i]=1;
        }
    }
    template<class F> void drain(F op){
        for(int i:list){
            queued[i]=0;
            int x=i%W,f=(i/W)%Y,q=unpack(i/N);
            op(x,f,q,m[i]); if(exact)m[i]={};
        }
        list.clear();
    }
};
struct Box{int x,y,w,h;
    bool hits(int X,int F,int k) const{return x<X+4&&X-4<x+w&&y<F&&F-k<y+h;}
};
struct Map{
    int room,bx,by,left,right,foot,sx,sy,gx,gy;
    vector<Box> plates,spikes,springs,crumble;
    array<string,37> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==56,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
        for(int y=(f-h+24)/8;y<=(f-1+24)/8;y++)
            for(int i=(x-4+24)/8;i<=(x+3+24)/8;i++)if(tiles[y][i]=='1')return true;
        return false;
    }
    bool plate(int x,int f,int h)const{
        for(auto &b:plates)if(b.hits(x,f,h))return true;
        return false;
    }
    bool onPlate(int x,int f)const{
        for(auto &b:plates)if(b.y==f&&b.hits(x,f+1,6))return true;
        return false;
    }
    bool bot(int x,int f)const{return rock(x,f+1,6)||onPlate(x,f);}
    bool spike(int x,int f)const{
        for(auto &b:spikes)if(b.hits(x,f,6))return true;
        return false;
    }
};
struct Cell{
    int xl=0,xr=0;
    bool barb=false;bool threeR=false,threeL=false,edge=false,inside=false,stand=false,ground=false,charge=false,
         wall=false,right=false,left=false,blockedR=false,blockedL=false,mayR=false,mayL=false,
         slip=false,optional=false,spring=false,snap=false,drift=false;
    int bar=0; bool lip=false,near=false;
    unsigned corner=0;
};
struct Game{
    Map m;
    vector<Cell> cells;
    Table start,prepared,swept;
    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=a.ground;
            for(auto b:m.spikes)if(y==b.y+3&&b.hits(x,y,6)&&!(mode&512))a.barb=true;
            a.blockedR=m.rock(x+1,y,6);
            a.blockedL=m.rock(x-1,y,6);
            a.mayR=(!a.stand&&m.rock(x+1,y,11))||a.blockedR;
            a.mayL=(!a.stand&&m.rock(x-1,y,11))||a.blockedL;
            a.xl=a.blockedL||x==LO?x:at(x-1,y).xl;
            for(int s:{y-1,y})if(m.bot(x,s)||m.rock(x,s,11)){
                    for(int i=-4;i<=4;i++)if(!m.bot(x+i,s))a.slip=true;
                }
                // Corrections that finish here vertically can originate
            // in contact with a ceiling at this very height.
            for(int i=1;i<=5;i++){
                a.left|=m.rock(x-i,y,a.stand?6:11);
                a.right|=m.rock(x+i,y,a.stand?6:11);
            }
            a.wall=a.left||a.right;
            a.threeR=m.rock(x+3,y,a.stand?6:11);
            a.threeL=m.rock(x-3,y,a.stand?6:11);
            for(int h:{6,11})if(m.rock(x,y,h)&&!m.rock(x,y+1,h)){
                for(int d:{-1,1})for(int j=1;j<=5;j++)if(!m.rock(x+d*j,y,h)){
                    a.corner|=1u<<(d*j+5);break;
                }
            }
            for(int i=0;i<4;i++)a.snap|=m.bot(x,y+i);
            a.drift=m.plate(x,y,11);
            for(auto &z:m.plates)if(z.hits(x,y,11)&&y<=z.y+6)a.bar=max(a.bar,y-z.y);
            for(auto &z:m.springs)if(z.hits(x,y,11))a.spring=true;
            for(auto &z:m.crumble){
                for(int i=1;i<=5;i++){
                    a.left|=z.hits(x-i,y,11);
                    a.right|=z.hits(x+i,y,11);
                }
                a.wall=a.left||a.right;
                if(z.hits(x,y-1,11))a.optional=true;
                if(x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y-5&&y<=z.y+z.h+15)a.lip=true;
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
                if(y<=z.y&&y>=z.y-3&&z.hits(x,z.y+1,6))a.snap=true;
                if((y==z.y||y==z.y+1)&&z.hits(x,z.y+1,6))a.slip=true;
                for(int h:{6,11}){
                    if(!z.hits(x,y,h)){
                        if(z.hits(x+1,y,h))a.mayR=a.lip=true;
                        if(z.hits(x-1,y,h))a.mayL=a.lip=true;
                    }
                    if(z.hits(x,y,h)&&!z.hits(x,y+1,h))a.corner=2047;
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+19)
                        a.corner=2047;
                }
            }
        }
        for(int y=0;y<Y;y++)for(int x=HI;x>=LO;x--){
            auto &a=at(x,y);
            if(y>3&&y<Y-4)for(int k=-3;k<=3;k++)
                for(int j=max(LO,x-5);j<=min(x+5,HI);j++)
                    if(at(j,y+k).wall)a.near=true;
            a.xr=a.blockedR||x==HI?x:at(x+1,y).xr;
        }
        // Ignore every possible slat/spring band when pricing the
        // remaining vertical distance to the socket. No x cost here.
        for(int f=5;f<Y;f++){
            int d=f-5;
            for(auto &s:m.plates)d-=clamp(f-(s.y-2),0,20);
            for(auto &s:m.springs)d-=clamp(f-(s.y-3),0,22);
            ceiling[f]=max(0,(d*1000-1000+4000)/4001);
        }
    }
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        if(margin(x,f))return;
        if(f>m.sy)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,stock(q)),p);
            if(stock(q))start.add(adr(x,z,0),p);
        }
        start.add(adr(x,z,q),p);
        // A supporting column does not require nonnegative vy at
        // next read. Never force a refill: include the spent copy.
        if(stock(q))start.add(adr(x,z,q-1),p);
    }
    void rise(int x,int f,int q,A p){
        submit(x,f,q,p);
        auto &a=at(x,max(0,f));
        if(a.spring){
            A b=p;
            b.r=b.l=0;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?(m.room==7?2835:2830):
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        int u=gain+p.cred;
        int down=p.down+((q<2||flat(q))?((1000*p.fall+59)/60+2):0);
        if(mode&128)down=5002;
        int y0=f-u/1000,y1=f+down/1000;
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            v.down=min(1000,down+(f-y)*1000);
            if(a.stand||at(x,max(0,y-1)).stand||a.ground||a.slip||a.corner)v.down=1000;
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
            int riseMin=up(q)?4:diag(q)?2:hot(q)?1:locked(q)&&rate(q)>=5?1:0;
            if((riseMin>0||(mode&2097152))&&f-y<riseMin&&!at(x,max(0,y-1)).stand&&!a.optional&&!a.inside)continue;
            if(over){
                A c=v;c.cred=max(500,int(c.cred));
                for(auto b=a.corner;b;b&=b-1)rise(clamp(x+countr_zero(b)-5,LO,HI),y,q,c);
            }
            if(under){v.cred=max(500,int(v.cred));v.rx=v.lx=1000;}
            if(under)for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
            else if(!a.inside)rise(x,y,q,v);
        }
        if((flat(q)&&p.leg==0)||stuck(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
            corrected.down=1000;
            corrected.rx=corrected.lx=1000;
            if(b.mayR)corrected.r=max(p.r,p.sr);
            if(b.mayL)corrected.l=max(p.l,p.sl);
            if(b.lip&&(b.mayR||b.mayL))for(int i=x-1;i<=x+1;i++)for(int j=f-4;j<=f+4;j++)
                rise(clamp(i,LO,HI),j,q,corrected);
            // Horizontal wall correction: dy<=4 instead of normal
            // vertical motion. Failed vertical prealignment permitted.
            for(int d:{-1,1})if(d<0?b.mayL:b.mayR)
                for(int h:{6,11})if(!m.rock(x,f,h)&&m.rock(x+d,f,h))
                    for(int v:{-1,1})for(int i=1;i<=4;i++){
                        int y=f+v*i;
                        if(m.rock(x+d,y,h)||!m.rock(x+d,y-v,h))continue;
                        int k=f;
                        while(k!=y&&!m.rock(x,k+v,h)&&!(v>0&&m.onPlate(x,k)))k+=v;
                        int z=m.rock(x+d,k,h)?x:clamp(x+d,LO,HI);
                        A t=corrected;t.clearWall();rise(z,k,q,t);
                    }
        }
    }
    void sweep(int x,int f,int q,A p){
        auto &o=at(x,f);
        if(q==2||up(q)||(stuck(q)&&q<69)){swept.add(adr(x,f,q),p);return;}
        int l=o.xl,r=o.xr;
        int east=p.rx+reach(p.r),west=p.lx+reach(p.l);
        if(!(mode&1)){l=max(l,x-west/1000);r=min(r,x+east/1000);}
        eastern(x,f,east/1000,r);
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            if(tick>5&&!(mode&8388608)&&e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(tick>5&&!(mode&8388608)&&e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            if(tick>10&&!(mode&131072)){
                if(e<0&&!a.mayL){
                    v.sr=min<int>(205,v.sr);v.sr2=min<int>(205,v.sr2);v.sr3=min<int>(205,v.sr3);v.sr4=0;
                }
                if(e>0&&!a.mayR){
                    v.sl=min<int>(205,v.sl);v.sl2=min<int>(205,v.sl2);v.sl3=min<int>(205,v.sl3);v.sl4=0;
                }
            }
            if(e>=0&&a.mayR){
                v.saveR(p.r);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedR)v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.saveL(p.l);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedL)v.l=p.l;
            }
            swept.add(adr(i,f,q),v);
        }
    }
    void plan(int x,int f,int q,A p,bool air=true){
        auto &a=at(x,f);

        if(a.snap||a.drift||a.stand)p.down=1000;
        auto put=[&](int y,A u){prepared.add(adr(x,y,q),u);};
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
        int before=p.cred;
        if(a.drift)p.cred=air?1000:min(1000,before+667);
        // If MoveVExact(3) hits the first pixel it may zero a positive
        // residue without changing the physical coordinate.
        if(a.ground)p.cred=max(500,int(p.cred));
        put(f,p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
            A v=p;v.cred=1000;put(f+i,v);
        }
        if(a.drift){
            int n=max(1,air?a.bar:0);
            for(int i=1;i<=n;i++){
                if(at(x,f-i).inside)break;
                if(!air&&before+667<1000)break;
                A v=p;v.cred=air?1000:before+667-1000;
                if(at(x,f-i).ground)v.cred=max(500,int(v.cred));
                put(f-i,v);
            }
        }
    }
    void begin(int x,int f,int source,A p){
        int ago=(p.clk&15)-1,t=min(11,ago+1);
        auto &a=at(x,f);
        bool active=!normal(source);
        bool floor=!a.barb&&a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.sr);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        if(v.hot)v.hot--;
        if(v.lease)v.lease--;
        if(v.late)v.late--;
        if(v.attack)v.attack--;
        v.grace=last;v.clk=t+1;
        v.fall=min(240,int(p.fall)+16);
        if(locked(source)||up(source)||diag(source)||stuck(source)||source==2)v.fall=16;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.fall=0;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}
            plan(x,f,2,c,false);
        }
        if(source==2){
            auto b=v;b.fall=0;b.clk=2+16*int(charge);
            b.r=max(170,int(v.r));b.l=max(170,int(v.l));
            plan(x,f,13,b);
            // F4: down-diagonal, straight down, horizontal including
            // a possible flattening of the diagonal at take-off.
            b.r=max(205,scale(v.r));b.l=max(205,scale(v.l));
            b.fall=170;b.leg=1;plan(x,f,25,b);
            b.l=b.r=0;b.fall=240;b.leg=2;plan(x,f,25,b);
            b.r=max(240,a.ground?scale(v.r):int(v.r));
            b.l=max(240,a.ground?scale(v.l):int(v.l));
            b.fall=0;b.leg=0;plan(x,f,25,b);
            b.r=b.l=0;b.clearWall();b.attack=17;
            plan(x,f,3,b);
        }else if(active&&age(source)<10){
            A b=v;
            if(flat(source)){b.fall=p.fall;}
            b.clk+=16*int(charge);
            plan(x,f,source+1,b,flat(source)&&!p.leg);
        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                auto cut=[&](A h,int v){

                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };
                if(m.room==7&&tick<=10)plan(x,f,49+charge,z,false);
                int k=rate(source);
                if(hot(source)){
                    // -160 ... -130 -> at least 105.007, or a new action.
                    A d=cut(z,source>=51?240:170);
                    if(!(mode&4194304))plan(x,f,49+charge,d,false);
                    plan(x,f,tier(7,charge),d,false);
                }else{
                    int lo=(k<=3&&a.near)?0:max(0,k-1);
                    int hi=(k<=3&&a.near)?3:k;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    if(p.lease&&k<7)plan(x,f,tier(7,charge),z,false);
                    if(p.lease&&k<=3)plan(x,f,tier(4,charge),z,false);
                    if(k<=3&&a.near){
                        A h=z;h.r=h.l=160;plan(x,f,49+charge,h,false);
                        h.hot=h.late=h.attack=h.grace=0;h.lease=12;h.r=h.l=205;
                        plan(x,f,tier(7,charge),h,false);
                    }
                }
                if(p.hot){
                    A h=cut(z,170);h.late=h.attack=h.lease=0;
                    plan(x,f,23+charge,h,false);
                }
                if(p.late){
                    A h=cut(z,240);h.late=min(6,int(h.late));h.hot=h.lease=0;
                    plan(x,f,51+charge,h,false);
                }
            }
        }
        if((p.attack&&a.wall)||(mode&8)){
            A z=c;z.fall=0;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,false);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||(flat(source)&&!p.leg));
        if(canL||canR||launch||align){
            int fixed=(active&&launch?260:205);
            A z=c;z.fall=0;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));
            plan(x,f,35+charge,z,align);
            if(active&&launch){
                z.r=z.l=325;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            z.down=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=z.down=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void advance(){
        tick++;
        if(mode&16)start.all();
        start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,24>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la>>a.fall>>a.down>>a.leg){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<240,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                start.add(old,pre);advance();
                auto v=start.m[k];
                if((normal(q)||flat(q))&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&start.m[ix].leg==a.leg&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }
                if((y<=5?!tops[x]:!a.le(v)||v.leg!=a.leg)){
                    cerr<<"sample "<<m.room<<" t="<<t<<" prev "<<old%W<<" "<<old/W%Y<<" "<<old/N<<" now "<<x<<" "<<y<<" "<<q<<" after "<<checks<<endl;
                    print(pre);print(a);print(v);exit(5);
                }
                checks++;
                start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
};
~~~~~~

<a id="src-tap-cpp"></a>
## tap.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Price{
    int read=0,exit=0,block=0,sill=0,crown=0,high=0,bottom=0,east=0,last=0;
    int bx=0,by=0,gate=0,mode=0;
    int shard=0,pre=0,west=0;
    size_t seeds=0;
    bool six=false,test=false;
    void bill(int x,int y,int before){
        if(!exit)exit=read;
        east=max(east,x+5*before);
        high=max(high,-y+5*before);
        bottom=max(bottom,2000+y+5*before);
    }
    void slab(int y,bool before){
        if(!block)block=read;
        shard=max(shard,(-y+1)*1000+4001*int(before));
    }
} o;
static void bump(int){
    if(!o.crown)o.crown=o.read;
}
static bool margin(int x,int f){
    if(o.test||!o.read)return false;
    int X=x+o.bx,F=f+o.by;
    if(o.six&&X>=1532&&F>=-1100){
        o.slab(F,false);
        return true;
    }
    if(X>=o.gate){o.bill(X,F,0);return true;}
    if(!o.six&&X<1699&&F<=-1124&&!(o.mode&128))return true;
    return false;
}
static void eastern(int x,int f,int distance,int right){
    if(!o.read||o.test)return;
    if(right+o.bx>=o.gate)o.bill(distance>400?100000:x+o.bx+distance,f+o.by,1);
}
static bool hit(int stage,int key,A){
    if(o.test||!o.read)return false;
    int x=key%W+o.bx,y=key/W%Y+o.by;
    if(o.six&&x>=1532&&y>=-1100){
        o.slab(y,stage!=0);
        return true;
    }
    if(o.six&&!o.west&&x<=1300&&y<=-1112)o.west=o.read;
    if(x>=o.gate){
        if(stage==1&&!o.pre)o.pre=o.read;
        o.bill(x,y,stage!=0);return true;
    }
    if(!stage&&!o.six&&x>=1699){
        if(!o.sill)o.sill=o.read;
        o.last=max(o.last,-y);
    }
    return false;
}
static void fill(Game& g,char k){
    Map& m=g.m;
    auto send=[&](int x,int y,int q,A a){
        int i=x-m.bx,f=y-m.by;
        require(i>=LO&&i<=HI&&f>=m.foot&&f<=m.sy,"source bounds");
        if(g.at(i,f).inside)return;
        g.start.add(adr(i,f,q),a);o.seeds++;
    };
    A p{};p.down=p.cred=p.rx=p.lx=500;
    if(o.six){
        if(k=='R'||k=='H'||k=='L'){
            p.clk=12;
            if(k!='H')send(1312,-1040,1,p);
            if(k!='L')send(1304,-1120,1,p);
        }else{
            require(k=='A'||k=='W'||k=='I',"normal entry");
            p.clk=1;p.lease=12;
            if(k!='W')p.attack=18;
            if(k!='A'){p.saveR(INF);p.saveL(INF);}
            for(int x=1308;x<=1324;x++)for(int y=-1036;y<=-1033;y++)send(x,y,36,p);
        }
    }else{
        if(k=='r'){p.clk=12;send(1624,-1128,1,p);return;}
        require(k=='d'||k=='f'||k=='g',"drop");
        p.down=p.cred=p.rx=p.lx=1000;
        p.r=p.l=INF;p.saveR(INF);p.saveL(INF);
        p.attack=p.hot=p.late=18;p.lease=12;p.grace=5;
        for(int x=1620;x<=1698;x++)for(int y=-1123;y<=(k=='d'?-1116:-1119);y++){
            p.clk=12;
            for(int q=0;q<79;q++){
                if(q>=53&&q<59)continue;
                A a=p;
                if(k=='g'&&y>-1123&&q!=1&&!flat(q))continue;
                if(normal(q)){
                    if(!stock(q))continue;
                    if(q==1)a.fall=240;
                    send(x,y,q,a);
                }else{
                    a.clk=17+age(q);
                    if(q==2||up(q)||(stuck(q)&&q<69))a.clearWall();
                    if(up(q)||(stuck(q)&&q<69))a.r=a.l=0;
                    send(x,y,q,a);
                    if(flat(q)){
                        a.leg=1;a.fall=170;send(x,y,q,a);
                        a.leg=2;a.fall=240;a.r=a.l=0;a.clearWall();send(x,y,q,a);
                    }
                }
            }
        }
    }
}
int main(int argc,char**argv){
    require(argc==5||argc==6,"grid tag days opt [sample]");
    ifstream in(argv[1]);Map m;m.read(in);
    char k=argv[2][0];int n=atoi(argv[3]),v=atoi(argv[4]);
    require(m.by==-1248&&n>=1&&n<=160,"map");
    o.six=m.room==6;o.bx=m.bx;o.by=m.by;o.gate=m.bx+m.right;o.mode=v;
    auto ptr=make_unique<Game>(m,n,32|v);
    Game& g=*ptr;g.prepared.stage=1;g.swept.stage=2;
    if(argc==6){
        o.test=true;
        ifstream probe(argv[5]);require(bool(probe),"sample");
        g.probes(probe);require(probe.eof(),"partial");
        return 0;
    }
    g.start.exact=g.prepared.exact=g.swept.exact=(v&1);
    g.mode&=~1;
    fill(g,k);
    auto count=g.start.list.size();
    vector<array<long long,15>> lines;
    while(g.tick<n){
        o.read=g.tick+1;
        g.advance();
        lines.push_back({o.read,o.exit,o.block,o.sill,o.crown,o.high,o.bottom,o.east,o.last,
                         (long long)g.start.list.size(),(long long)g.rows,(long long)g.start.arc,o.shard,o.pre,o.west});
        if((v&4)&&(o.block||o.exit))break;
    }
    cout<<int(k)<<' '<<n<<' '<<v<<' '<<o.seeds<<' '<<count<<endl;
    for(auto t:lines){for(auto x:t)cout<<x<<' ';cout<<endl;}
}
~~~~~~

<a id="src-tariffs6-py"></a>
## tariffs6.py

[回到本节](README.md)

~~~~~~python
"""Interfaces of Siphon. Supply optimistic dates to the NEXT layer.
No entry assumed jointly reachable and no current live-game dependency."""
from layers6 import *
import joins10 as hem
import struct,copy
sc=hem.tally.sealclock

def inherited():
    u=cert('hem')
    need(sh(H10/'certificate.json')=='466f2b258102e34fca816782508a0a251c5574ac1bdd0dfbab91ff9cce747f4b','parent pin')
    need(hem.provenance()==u['parents'] and hem.mechanics()==u['physical'],'ancestors')
    for k,h in u['files'].items():need(sh(H10/k)==h,'ancestor '+k)
    need(hem.dry(2134000)==u['dry']and hem.loops()==u['paths'],'ten')
    need(hem.amount(hem.book(),hem.prices10({k:read(hem.path10(k))for k in hem.cases}),u['paths'])==u['bill'],'old price')
    need(hem.safety(u['bill'])==u['safety'],'inherited windows')
    exe='import json,basin as b;print(json.dumps(b.bill(56,b.detours(56,b.bank()))))'
    prior=json.loads(subprocess.check_output([sys.executable,'-c',exe],cwd=P/'aqueduct',timeout=100))
    need(prior==cert('aqueduct')['bill'],'side prices')
    need(prior['from7']==280 and prior['cap']==40 and prior['spine']==412 and len(prior['census'])==102
         and prior['other6b']==[443,480,444],'prices at 6b and 6c')
    return {**u['parents'],'hem':sh(H10/'certificate.json')}

def source6():
    kb=hem.terms3.aq.spill.portals.rails.KB
    groups={
      'Actor':['public bool MoveV(float moveV','movementCounter.Y += moveV;',
               'Math.Round(movementCounter.Y, MidpointRounding.ToEven)','movementCounter.Y -= num;',
               'public bool MoveVExact(int moveV','if (moveV > 0 && !IgnoreJumpThrus)',
               'CollideFirstOutside<JumpThru>(Position + Vector2.UnitY * num)','movementCounter.Y = 0f;'],
      'Player':['private const float FastMaxFall = 240f;', 'public override void Update()',
                'dashCooldownTimer -= Engine.DeltaTime;', 'wallSpeedRetentionTimer > 0f','if (hopWaitX != 0)',
                'base.Update();','MoveV(-40f * Engine.DeltaTime);','DashDir.Y == 0f','MoveVExact(3);',
                'MoveH(Speed.X * Engine.DeltaTime, onCollideH);','MoveV(Speed.Y * Engine.DeltaTime, onCollideV);',
                'public bool TransitionTo','ZeroRemainderY();','Speed.Y = (int)Math.Round(Speed.Y);',
                'public void BeforeUpTransition()', 'varJumpSpeed = (Speed.Y = -105f);', 'dashCooldownTimer = 0.2f;',
                'public void SuperBounce(float fromY)','MoveV(fromY - Bottom);','StateMachine.State = 0;',
                'dashAttackTimer = 0f;', 'Speed.X = 0f;', 'varJumpSpeed = (Speed.Y = -185f);',
                'public void Rebound(', 'Speed.Y = -120f;', 'varJumpTimer = 0.15f;', 'StateMachine.State = 0;',
                'private void OnCollideH(', 'Rebound(-Math.Sign(Speed.X));','Speed.Y == 0f && Speed.X != 0f',
                'i <= 4;', 'CollideCheck<Solid>(vector2 - Vector2.UnitY * num)', 'MoveVExact(i * num);',
                'private void OnCollideV(', 'if (Speed.Y > 0f)','if (!OnGround(Position + new Vector2(num, 0f)))',
                'MoveVExact(1);','private int NormalUpdate()', 'Speed.Y >= 0f && Math.Sign(Speed.X)',
                'i <= 2;', 'MoveVExact(-i);','return 1;', 'float num5 = 240f;', 'private void ClimbBegin()',
                'Speed.X = 0f;', 'Speed.Y *= 0.2f;', 'lastClimbMove = 0;', 'private void DashBegin()',
                'dashCooldownTimer = 0.2f;', 'Speed = Vector2.Zero;', 'DashDir = Vector2.Zero;',
                'private int DashUpdate()', 'if (Math.Abs(DashDir.Y) < 0.1f)', 'Bottom - entity.Top <= 6f',
                'MoveVExact((int)(entity.Top - Bottom));','SuperJump();','if (SuperWallJumpAngleCheck)',
                'private IEnumerator DashCoroutine()', 'yield return null;', 'Vector2 speed = value * 240f;',
                'speed.X = beforeDashSpeed.X;', 'Speed = speed;', 'DashDir = value','yield return 0.15f;',
                'if (DashDir.Y <= 0f)', 'Speed = DashDir * 160f;'],
      'Spring':['new Hitbox(16f, 6f, -8f, -6f)','if (player.Speed.Y >= 0f)','player.SuperBounce(Top);'],
      'DashBlock':['OnDashCollide = OnDashed;','private DashCollisionResults OnDashed', 'Break(player.Center, direction);',
                   'return DashCollisionResults.Rebound;']}
    out={}
    for k,lst in groups.items():
        f=kb/(k+'.cs')
        out[k]=[sh(f),hem.terms3.pl.order(f.read_text(encoding='utf-8-sig'),lst)]
    f=lambda v:struct.unpack('f',struct.pack('f',v))[0]
    dt=f(cert('landmarks')['source']['unitDelta'])
    def expiry(w,n):
        a=[f(w)]
        for _ in range(n):a.append(f(a[-1]-dt))
        need(a[-2]>0>=a[-1],'expiry')
        return a
    out['cooldown']=expiry(.2,12);out['dash']=expiry(.15,9)
    out['dy']=[f(x*dt)for x in (240,170,120,105,185)]
    a,b,c,d,e=out['dy']
    need(4<a<4.00001 and f(a+.5)>4.5 and b<2.834 and c<2.00001 and d<1.751 and e<3.084,'rates')
    return out
def fixedMap(r,F):
    def ents(room,kind):
        return sorted([[p['x'],p['y'],p.get('width'),p.get('height')]for p in r[room]['entities']if p['type']==kind])
    geometry={k:ents(room,b)for k,room,b in [('boards','6','jumpThru'),('brick','6','dashBlock'),('slats','6a','jumpThru'),
                                            ('lip','6a','spikesUp'),('springs','6c','spring')]}
    need(geometry['boards']==[[1304,-1040,24,None],[1504,-1072,40,None],[1512,-1112,16,None],[1560,-1120,32,None]]
         and geometry['brick']==[[1544,-1096,16,24]],'first interaction')
    need(geometry['slats']==[[1640,-1128,24,None],[1664,-1080,32,None],[1816,-1136,40,None]]
         and geometry['lip']==[[1664,-1080,32,None]],'slat')
    need(geometry['springs']==[[2376,-1328,None,None],[2488,-1312,None,None]],'last spring')
    types={k:sorted({p['type']for p in r[k]['entities']}) for k in ['6','6z','6zb','6a','6c']}
    need(all(set(v)<=set('spikesUp spikesDown spikesRight jumpThru dashBlock wire checkpoint refill fakeWall strawberry bonfire npc crumbleBlock'.split())
             for k,v in types.items()if k!='6c')and set(types['6c'])=={'spring','wire','spikesUp','spikesDown','dashBlock'},'external support')
    geometry['types']=types
    resp,=r['6']['triggers']
    need([resp[y]for y in ('type','x','y','width','height')]==['changeRespawnTrigger',1320,-1168,56,48],'rebuild')
    def free(x,h,s=6):return not box(x-4,-h-s,8,s)&F
    # Fixed FG alone; no need to suppose the DashBlock persists.
    for x in range(1597,1644):
        for h in range(1008,1128):need(not free(x,h),'shelf')
    origins=[[x,-h] for x in range(1620,1699)for h in range(1119,1124)if free(x,h)]
    need(origins==[[x,-h]for x in range(1644,1693)for h in range(1119,1124)],'intake')
    fall=[]
    for s in (6,11):
        for x in range(1620,1699):
            tops=[g for g in range(1116,1132)if free(x,g,s)and not free(x,g-1,s)]
            if 1636<x<1668:tops.append(1128)
            need(all(g>=1128 for g in tops),'prior snap')
            fall.extend([[x,s,g] for g in tops])
    # Top-corner correction cannot also add a second slat bonus.
    need(1528+4<1560-4 and 1096<1112-6,'spacing')
    geometry.update(shelf=[1597,1643,1008,1127],heightTests=47*120,
                    firstPositions=origins,support=fall)
    return geometry

def layerPrices(v):
    out={}
    for k,(tag,n,mask)in cases6.items():
        lab=[sha(code()),sh(S6/'tap.cpp'),sha(board('6'if tag.isupper()else '6a'))]
        a=out[k]=audit6(k,v[k],lab)
        a['end']=v[k]['rows'][-1][9:12]
    rates={k:[d['gate'],d['slab'],d['drop'],d['cap']]for k,d in out.items()}
    need(rates=={'A':[82,74,0,63],'W':[0,78,0,68],'both':[55,48,0,39],'low':[0,0,0,0],
        'drop':[77,0,18,73],'oldA':[81,73,0,63],'oldW':[0,78,0,68],'reset':[55,48,0,39],
        'fall':[74,0,17,70],'wide':[71,0,15,68],'pass':[66,0,15,67],'dual':[81,73,0,63]},'first contacts')
    for k in ['A','W','both','low']:
        d=out[k]
        need(d['price']==(1095001 if k!='low' else 0)and d['width']<=1625,'slab height or early X')
    need(all(a[13]==0 and a[6]<=877 and a[7]<=2031 and a[5]<=(1205 if a[0]<=85 else 1210)
             for a in v['drop']['rows']),'fall to 6b')
    return out

def brick(limit):
    # p is a conditional height, for a fresh F0 at the end of this read.
    z=p=limit
    series=[[z,p]]
    for _ in range(7):
        u=m=z
        for s in [1112000,1120000]:
            if z>=s-16000:u=max(u,min(z+1000,s+1000))
            if z>=s-6000:m=max(m,s+3000)
            if p>=s-6000:m=max(m,s+5001)
        z,p=max(m,u+4001),u
        series.append([z,p])
    need(series[6][0]<1128000<=series[7][0],'six read obstruction')
    return series
def invoiceA(layers):
    L=brick(max(layers[k]['price']for k in ['A','W','both']))
    def end(k):
        d=layers[k]
        first=d['gate']or d['n']+1
        after=d['slab']+9 if d['slab']else d['n']+1
        return min(first+int(d['gate']>0),after)
    m=[end('A'),end('W'),end('low')+26,end('both')+27]
    loose=min([layers[k][p]or layers[k]['n']+1 for k in ('A','W')for p in ('gate','slab')]
              +[26+min(layers['both']['gate'],layers['both']['slab'])])
    need(m==[83,83,83,83]and loose==74,'before descent')
    return dict(band=L,parts=m,toFirst6a=loose,paid=min(m))

def cold():
    return json.loads(subprocess.check_output([sys.executable,str(S6/'loans6.py'),'--json'],timeout=120))
def ledger(tariff,gates,z):
    need(tariff['paid']==83 and tariff['toFirst6a']==74,'initial stage')
    rows=z['calendars']
    need([a['t']for a in rows]==list(range(77,87)) and z['late']==146 and z['prices']==[69,69,59],'calendar')
    need(z['checks']==dict(origins=392,phases=16856,x=[1644,1692],choices=4752,squaredGap=3680),'reset region')
    need(z['towers']==39 and z['contacts']['gains'][32]==114367,'cold assumptions')
    need([a['body'] for a in rows]==[75,70,69,68,65,64,64,63,62,62],'cold dates')
    for a,b in zip(rows,gates['drop']['approach'],strict=True):
        n=a['t'];u=a['body']
        need([a['t'],a['upper'],a['east']]==[b[0],b[5],b[7]] and a['start']==max(1158,b[5]+1),'seam height')
        need([e[0] for e in a['items']]==list(range(1277,1379))and
            [i[0]for i in a['inverse']]==list(range(u)),'exhaustive pairs')
        for j,l,h,d,hi,lo,fee,ll,hh in a['items']:
            need(hi in (34,35) and lo>=38 and fee==min(40,d,hi,lo) and
                 ll==fee+l and hh==fee+h and min(ll,hh)>=u,'body price')
        for side,(price,j,g,f) in enumerate(a['legs']):
            x=a['items'][j-1277]
            need([price,j,g,f]==[x[7+side],x[0],x[1+side],x[6]]and price==f+g==
                 min(w[7+side]for w in a['items']),'witness fees')
        need(len(a['legs'])==2,'side count')
        need(min(min(k[-2:])for k in a['items'])==u and
             all(s+t==u-1 and x>y for s,t,x,y in a['inverse']),'inverse failure')
        need(n+min(u,69)==a['road']>=146,'joint')
    joined=min([p['road']for p in rows]+[z['late']])
    need(joined==z['floor']==146,'forward')
    # The first 6b uses a new 6a leg even after returning from a side branch.
    walks=z['alternatives']
    need(walks[:9]==cert('flume')['detours']['before']and
        [sum(len(w)==i for w in walks)for i in range(2,7)]==[1,0,4,4,33],'room count')
    for w in walks:
        if len(w) in (4,6):
            need(w[0]in ('6z','6zb','6a') or w[0]=='5'and any(w[i:i+2]==['5','6']for i in range(4)),'first 18')
        if len(w)<6:need('7zb'not in w,'no early spring')
    prior=cert('aqueduct')['bill'];cap=prior['cap'];fr=prior['from7']
    side=min(prior['other6b'])
    need([cap,fr,side]==[40,280,443]and prior['spine']==412,'same cut')
    # All entries precede the last descent. No 7zb in these calls.
    prefix=[tariff['paid']+40,tariff['toFirst6a']+40+28-2,18+3*37-2,4*37-2]
    linked=[b+joined+120+fr for b in prefix]
    loop=[b+rows[0]['t']+40+side for b in prefix]
    far=[b+19+40+prior['spine']for b in [18+5*37-2,6*37-2]]
    need(linked==[669,686,673,692]and loop==[683,700,687,706]and far==[672,691],'alternate arms')
    return dict(pre=prefix,prices=linked,extra6b=loop,deep=far,mid=min(linked+loop+far),
                heights=sum(len(x['items'])for x in rows),reverse=sum(len(x['inverse'])for x in rows))
def total(c):
    a=cert('hem')['bill'];b=dict(a)
    need([a['first6'],a['mid'],a['first9'],a['segment'],a['after9'],a['upper']]==
         [653,628,1281,[158,159],[675,787],2887],'outer prices')
    k=c['mid'];p=a['first6']+k
    lo=p+min(a['east']);w=p+a['segment'][1]+min(a['westWays'])
    b.update(mid=k,first9=p,fork=[p+i for i in a['segment']],lower=min(lo,w),west=w,
             ms=min(lo,w)*17,westMs=w*17,gap=2887-min(lo,w))
    need([p,lo,w,b['ms'],b['westMs'],b['gap']]==[1322,1997,2109,33949,35853,890],'total')
    return b
def scope6(b,limit=2122):
    prev=cert('hem')['safety']
    v=sc.limits()
    need(v['uniform']==2192 and max(b['west'],b['lower'])<=limit<=2192,'range')
    # Failure of the *coarse estimate* is a regression test, never a
    # claim that such raw speeds are attainable from the chapter start.
    coarse=[b['fork'][1]-1-15*37+20,b['lower']-1-15*37-484+20,b['west']-1-17*37-484+20,
            b['west']-1-17*37-148-345+20]
    failed=[sc.peak(900,h)for h in coarse]
    need(coarse==[945,977,1015,1006]and [y[2]>0 for y in failed]==[True,True,False,False],'weak variant')
    try:hem.tally.windows(b)
    except ValueError as ex:need(str(ex)=='early sign','old estimator')
    else:raise ValueError('missing limitation')
    g=cert('bubblegate')['cut']['adj']
    dates=[sc.steps(g,a,y)for a,y in [('1','6'),('6','9'),('9','11z'),('11z','end')]]
    need(dates==[6,7,4,7]and v['otherHead']==[0,557,1113]and cert('isthmus')['bill']['to9']==513,'cuts')
    s,m,d,j=[37*q for q in dates]
    tail=[513+d+j,d+j-8,j];heads=v['otherHead']
    ev=[sc.peak(base,limit+20-x-y-h)for base,x,y,h in zip(v['seeds'],heads,tail,[s,m,d],strict=True)]
    need(all(z[-1]>0 for z in ev),'split sign')
    need(ev[0]==v['lastOK'][0]and sc.peak(900,ev[0][0]+1)==v['firstFail'][0],'horizon')
    return dict(ordinary=prev['ordinary'],late=prev['late'],unusable=failed,first11z=limit,
        graph=dates,cameras=[s,m,d],heads=heads,tail=tail,early=ev,oneMore=v['firstFail'][0],official=prev['official'])

if __name__=='__main__':
    print(len(inherited()),source6()['dy'])
    v=layerPrices({k:read(name6(k))for k in cases6})
    g=invoiceA(v);y=cold();print([(u['t'],u['body'],u['road'],u['minimumGap'])for u in y['calendars']])
    t=ledger(g,v,y);b=total(t)
    print(t,b,scope6(b)['early'])
~~~~~~

<a id="src-verify-siphon-py"></a>
## verify_siphon.py

[回到本节](README.md)

~~~~~~python
"""Quick replay (including C# original controls, C++ probes and Lean).
--full reruns the twelve day grids; no writes unless --write is given.
The separate layers6.py --write is the ONLY grid regeneration path."""
from tariffs6 import *
import slots6,reverse6

def probes(art,p,v):
    def refuse(tag,suffix,t,seq,flag=0):
        k='6a' if tag.islower()else '6'
        try:trial6(art,tag,150,flag,p/(k+'.'+suffix))
        except subprocess.CalledProcessError as err:
            head=err.stderr.splitlines()[0]
            need(err.returncode==5 and head.startswith('sample '+('7'if k=='6a'else'6')+' t='+str(t)+' prev ')
                 and head.endswith('after '+str(seq)),'meaning of negative control')
            return head
        raise ValueError('accepted forbidden '+suffix)
    refused={}
    for tag,k,t,seq in [('A','6',84,1030),('f','6a',17,819)]:
        slots6.launch(art,p,v,tag,131072|8388608)
        slots6.launch(art,p,v,tag,0,'usable')
        refused[k]=refuse(tag,'trace',t,seq)
    need([(v[k]['size'],v[k]['mask'],len(v[k]['loss']))for k in ['6','6a']]==
         [(1356,1339,4),(2299,2295,3)]and len(v['6a']['origins'])==15,'paid pairs')
    for k in ['6','6a']:
        lines=[list(map(int,a.split()))for a in (p/(k+'.trace')).read_text().splitlines()]
        gas=[list(map(int,a.split()))for a in (p/(k+'.usable')).read_text().splitlines()]
        need(len(lines)==2*v[k]['size']==len(gas),'length of tapes')
        ix={2*j+1 for j,*rest in v[k]['loss']}
        for i,(line,r) in enumerate(zip(lines,gas,strict=True)):
            if i in ix:
                need(line[0]>10 and (line[4]and line[7]>205 or line[5]and line[6]>205),'sign')
                for a in (6,7,13,14,15,16,17,18):line[a]=0
            need(len(line)==26 and line==r,'projection')
    e=v['6a']['events']
    need([e[k][:2]+e[k][3][1:3]for k in ['intake','lip','column']]==
        [[20,23,1668,-1123],[34,37,1660,-1078],[49,55,1699,-1040]],'measured events')
    _,_,b,a=e['lip']
    need(b[1:3]==[1661,-1082]and a[4:6]==[0,90],'moving leaf')
    for name,left,right in [('real',0,0),('wrong',0,1),('overlap',1,1)]:
        rows=[[0,*b[1:]],[e['lip'][0]-e['intake'][0],*a[1:]]]
        rows[0][1]+=left;rows[1][1]+=right
        dst=p/('6a.'+name)
        slots6.emit(dst,rows)
        for m in (0,16384):
            label=name+str(m)
            if name=='wrong' or name=='overlap'and not m:
                refused[label]=refuse('f',name,14,0,m)
            else:need(trial6(art,'f',150,m,dst).split()==['7','tested','1'],'pair '+label)
    return refused

def negatives(v,gate,a,z,b):
    red={}
    def test(label,msg,fn):
        try:fn()
        except ValueError as err:
            need(msg in str(err),('wrong failure',label,str(err)))
            red[label]=str(err)[:84]; return
        raise ValueError('bad variant passed '+label)
    def tweak(label,k,i,j,val,msg):
        u=copy.deepcopy(v);u[k]['rows'][i][j]=val
        test(label,msg,lambda:layerPrices(u))
    tweak('late brick','A',73,2,0,'date')
    tweak('gate at 76','drop',75,1,76,'date')
    tweak('left wall','W',30,1,31,'date')
    tweak('dormant','both',42,10,0,'timeline')
    tweak('far right','A',81,7,1644,'slab height')
    tweak('day 86 high','drop',85,5,1211,'fall to 6b')
    tweak('last brick height','W',81,12,1105001,'slab height')
    u=copy.deepcopy(v);u['drop']['rows'].pop(10)
    test('day missing','timeline',lambda:layerPrices(u))
    u=copy.deepcopy(v);u['drop']['header'][3]=20089
    test('lost phase','stamp',lambda:layerPrices(u))
    test('bad height','obstruction',lambda:brick(1105001))
    _,r,_,F=atlas()
    test('removed shelf','shelf',lambda:fixedMap(r,F-box(1600,-1128,8,8)))
    rr=copy.deepcopy(r);next(x for x in rr['6a']['entities']if x['type']=='jumpThru'and x['y']==-1080)['x']-=1
    test('plate changed','slat',lambda:fixedMap(rr,F))
    test('window too large','split sign',lambda:scope6(b,2123))
    test('no reload','initial stage',lambda:ledger(dict(a,paid=84),gate,z))
    def breaks(label,edit,msg):
        u=copy.deepcopy(z)
        edit(u)
        test(label,msg,lambda:ledger(a,gate,u))
    breaks('borrow late start',lambda u:u['calendars'][0].update(start=1211),'seam height')
    breaks('unpaid spring',lambda u:u['contacts']['gains'].__setitem__(32,115000),'cold assumptions')
    breaks('swap low and high prices',lambda u:u['calendars'][1]['items'][0].__setitem__(7,0),'body price')
    breaks('copied j instead of duration',lambda u:u['calendars'][0]['legs'][0].__setitem__(2,1277),'witness fees')
    breaks('skip height',lambda u:u['calendars'][6]['items'].pop(),'exhaustive pairs')
    breaks('intersection',lambda u:u['calendars'][3]['inverse'][0].__setitem__(3,1380),'inverse failure')
    breaks('lose 7zb path',lambda u:u['alternatives'].pop(),'room count')
    ab=copy.deepcopy(z['calendars']);ab[6].update(start=1201)
    test('overlap at milli scale','converse',lambda:reverse6.threshold(True,ab))
    return red
def verify(write,full,threads):
    parents=inherited()
    if full:run(list(cases6),threads,False)
    _,r,_,F=atlas()
    mech=source6();geom=fixedMap(r,F)
    v={k:read(name6(k))for k in cases6}
    gate=layerPrices(v);a=invoiceA(gate)
    z=cold()
    p=ledger(a,gate,z);b=total(p)
    clocks=scope6(b)
    print('costs',a['parts'],p,b['lower'],b['west'],flush=True)
    red=negatives(v,gate,a,z,b)
    law=reverse6.formal(z['calendars'],write)
    need(len(red)==22 and len(law['log'])==30,'regressions')
    print('guards',len(red),'lean',len(law['log']),flush=True)
    with tempfile.TemporaryDirectory(dir=S6) as t:
        path=Path(t);tapes=slots6.replay(path)
        art=compile6(path,code())
        need([*art[2],sh(art[1]['6'])]==v['A']['source']and [*art[2],sh(art[1]['6a'])]==v['drop']['source'],'program')
        neg=probes(art,path,tapes)
    need(len(neg)==5,'refused probes')
    names=['siphon','layers6','slots6','tariffs6','reverse6']
    for k in names:need(Path(sys.modules[k].__file__).parent==S6,'module '+k)
    items=[k+'.py'for k in names]+['loans6.py','verify_siphon.py','tap.cpp','Kernel.lean',
        'Joint.lean','Siphon.lean']+[name6(k).name for k in cases6]
    for fn,src in [('sweep.inc',code()),('room6.txt',board('6')),('room6a.txt',board('6a'))]:
        dest=S6/fn
        if write:dest.write_bytes(src.encode())
        need(dest.read_bytes()==src.encode(),'delivery '+fn)
        items.append(fn)
    return dict(files={k:sh(S6/k)for k in items},parents=parents,physical=mech,geometry=geom,
        layers=gate,first=a,joint=z,routes=p,bill=b,safety=clocks,failures=red,controls=tapes,
        negativeControls=neg,logic=law,liveGameAdvanced=False)

if __name__=='__main__':
    pr=argparse.ArgumentParser()
    pr.add_argument('--write',action='store_true');pr.add_argument('--full',action='store_true')
    pr.add_argument('--threads',type=int,default=2)
    arg=pr.parse_args()
    r=verify(arg.write,arg.full,arg.threads)
    dest=S6/'certificate.json'
    wire=(json.dumps(r,indent=1,ensure_ascii=False)+'\n').encode()
    if arg.write:dest.write_bytes(wire)
    need(dest.read_bytes()==wire,'certificate')
    print('verified',r['bill']['ms'],r['bill']['westMs'],len(r['logic']['log']),
          len(r['failures'])+len(r['negativeControls']),sum(r['controls'][k]['size']for k in ['6','6a']))
~~~~~~
