# windlass8 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Windlass.lean](Windlass.lean)

- [arc.hpp](#src-arc-hpp)
- [Claims.lean](#src-claims-lean)
- [ranges.py](#src-ranges-py)
- [Steps.lean](#src-steps-lean)
- [verify_windlass.py](#src-verify-windlass-py)
- [warc.py](#src-warc-py)
- [warp.py](#src-warp-py)
- [wbase.py](#src-wbase-py)
- [wbudget.cc](#src-wbudget-cc)
- [wcal.py](#src-wcal-py)
- [wcheck.py](#src-wcheck-py)
- [wclock.py](#src-wclock-py)
- [wfacts.py](#src-wfacts-py)
- [wfront.py](#src-wfront-py)
- [wgate.py](#src-wgate-py)
- [wguard.py](#src-wguard-py)
- [wkernel.py](#src-wkernel-py)
- [wmotor.cc](#src-wmotor-cc)
- [wnegative.py](#src-wnegative-py)
- [wpress.cc](#src-wpress-cc)
- [wrect.cc](#src-wrect-cc)
- [wreset.py](#src-wreset-py)
- [wsail.py](#src-wsail-py)
- [wsample.cc](#src-wsample-cc)
- [wsample.py](#src-wsample-py)
- [wsettle.cc](#src-wsettle-cc)
- [wspike.py](#src-wspike-py)
- [wtoll.py](#src-wtoll-py)

<a id="src-arc-hpp"></a>
## arc.hpp

[回到本节](README.md)

~~~~~~cpp
    // m[k-1] >= k*max(6*Speed.X,0) + 360*(.5-remX)
    // 65535 is unbounded, not an endpoint. F uses BeforeDashSpeed.X.
    static constexpr int I=65535;
    uint16_t m[8];
    static int sat(int x){return x>=I?I:x;}
    int credit()const{return (int(bx)+9)/10;}
    void resetX(){for(auto &v:m)v=I;}
    void unitX(int v){
        int t=credit();
        for(int i=1;i<=8;i++)m[i-1]=v>=HI?I:sat(max(0,v)*i+t);
    }
    void optionX(int v){
        int t=credit();
        for(int i=1;i<=8;i++)m[i-1]=v>=HI?I:sat(max(int(m[i-1]),max(0,v)*i+t));
    }
    void boundX(){
        if(r<=0){unitX(0);return;}
        int t=credit(),v=r;
        for(int i=1;i<=8;i++){
            int z=m[i-1];
            if(z<I)v=min(v,(z+i-1)/i);
        }
        // Don't alter the opposite endpoint on an inconsistent shadow.
        r=max(v,-int(l));
        if(r<HI)for(int i=1;i<=8;i++)m[i-1]=min(int(m[i-1]),i*r+t);
    }
    void shiftX(int v){
        for(int i=1;i<=8;i++)m[i-1]=sat(int(m[i-1])+i*v);
    }
    void amplifyX(){
        for(int i=1;i<=8;i++)m[i-1]=sat((1201*int(m[i-1])+999)/1000+i);
    }
    void brakeX(){
        int t=credit();
        for(int i=1;i<=8;i++)if(m[i-1]<I)
            m[i-1]=max(int(m[i-1])-25*i,91*XS*i+t);
    }
    void advanceX(const Sky &a,int d){
        if(d<0){unitX(0);return;}
        for(int i=1;i<=8;i++){
            int z=i==1?a.credit():a.m[i-2];
            m[i-1]=sat(max(360,z+360*d+1));
        }
        boundX();
    }
~~~~~~

<a id="src-claims-lean"></a>
## Claims.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 25000000
set_option maxRecDepth 9000
namespace Windlass

-- One of the eight half-spaces, on a common exact coordinate grid.
-- res is the free displacement rounding relation; no assumption that
-- the old box actually attains all of its endpoint values together.
theorem arcStep (k v b next d old : Nat)
    (res : next+v ≤ b+360*d+1) (cap : k*v+b ≤ old) :
    (k+1)*v+next ≤ old+360*d+1 := by
  rw [Nat.succ_mul]
  omega

theorem arcJoin (k x a b : Nat)
    (receipt : k*x ≤ a ∨ k*x ≤ b) : k*x ≤ max a b := by omega
theorem arcAxis (k y v b m : Nat) (h : k*v+b ≤ m)
    (a : 1 ≤ k) (l : m ≤ k*y) : v ≤ y := by
  have g : k*v ≤ k*y := by omega
  exact Nat.le_of_mul_le_mul_left g a
theorem arcFee (k b v u e m : Nat) (h : k*v+b ≤ m)
    (g : u ≤ v+e) : k*u+b ≤ m+k*e := by
  have a := Nat.mul_le_mul_left k g
  rw [Nat.mul_add] at a
  omega
theorem arcBrake (k b v u m : Nat) (h : k*v+b ≤ m)
    (g : u+25 ≤ v) : k*u+b+k*25 ≤ m := by
  have a := Nat.mul_le_mul_left k g
  rw [Nat.mul_add] at a
  omega
theorem arcSentinel (v m : Nat) (h : v ≤ m) :
    min m 65535 = 65535 ∨ v ≤ min m 65535 := by omega
theorem tiltWidth (a b d : Int) (r : -48 ≤ d ∧ d ≤ 48)
    (p : a≥0) (q : b≥0) :
    3600*d+b+5 ≥ -172800 ∧ -3600*d+a+5 ≥ -172800 := by omega
theorem tiltTrap : (3600*84-5)/10 > 30000 := by decide

-- A first activation is a price-paid skin, not a fresh chamber.
theorem firstOn (a b n : Nat) (r : a≤31 ∨ b≤31)
    (h : a≤31 ∨ b>31) (s : a≥20)
    (f : a≤n) : (20 ≤ a ∧ a ≤ 21) ∨ (22 ≤ a ∧ a ≤ 25) ∨
    (26 ≤ a ∧ a≤31 ∧ a≤n) := by omega

theorem stretch {a t n s : Nat} (lo : a≤t) (post : t+s≤n) :
    s≤n-a := by omega
theorem carrierRows (t e : Nat)
    (p : 20≤t ∧ t≤31) (h : t+e≤71) :
    (t≤21 ∧ e≤51) ∨ (22≤t ∧ t≤25 ∧ e≤49) ∨ (26≤t ∧ e≤45) := by omega
theorem releaseAfter (j w t : Nat)
    (delay : t+7≤w) (shift : w+3≤j) : t+10≤j ∧ w+12≤j+9 := by omega
theorem differentRails (a b : Int) (u : a≤3188) (e : 3233≤b)
    (p : b-a ≤ 3*14) : False := by omega
theorem foreignTime (v a b j p : Nat)
    (start : v+7≤p) (gap : p+3≤j)
    (d : b≤p+12) (e : b≤a) :
    v+10≤j ∧ b≤min a (j+9) := by omega
theorem afterLast (endH h carried ticks rate left : Nat)
    (r : endH≤h+carried+ticks*rate) (t : ticks≤left)
    (p : h+carried+left*rate<1899000) : endH<1899000 := by
  have := Nat.mul_le_mul_right rate t
  omega
theorem winchCold (v t c : Nat) (b : 72≤v) (w : 47≤t) (q : t+26≤c) :
    72≤min v c := by omega

-- Price shifting at the only terminal suffix. No comparison of
-- hypothetical states or assertion of equal optimal suffix times.
theorem reserve (a b c x : Nat) (floor : a≥1) (cross : b≥x)
    (lo : 23≤c) (ice : a≤12 → 43≤c) : 1+x+35≤a+b+c := by
  by_cases h : a≤12
  · have := ice h
    omega
  · omega
theorem lowWindow (g n : Nat) (start : g≤1548) (a : n≤3) :
    g+6+n*13 < 1667 := by omega
theorem highWindow (g n : Nat) (start : 1885≤g) (a : n≤3) :
    1856+8*n < g := by omega
theorem western (n g : Nat) (drop : 1844≤g) (h : n≤5) :
    1786+9*n < g := by omega
theorem absClock (n a : Nat) (closed : a≤1898000) (target : 1899000≤n)
    (h : n≤a) : False := by omega
~~~~~~

<a id="src-ranges-py"></a>
## ranges.py

[回到本节](README.md)

~~~~~~python
from wguard import *
def gather():
    records={}
    for t in jobs():
        d=read(auditdir()/(t+'.json'))
        need(names[t[0]][int(t[1:])]==d['task'] and len(d['measure'])==len(d['code'])==1,'check')
        hit=list(map(int,(auditdir()/(t+'-0.peak')).read_text().split()))
        need(d['measure']==[hit]and 1<=hit[0]<=83 and 0<hit[1]<=30000 and hit[2]>0,'body')
        records[t]=d
    layers=['lamina','gable4','vane3b','cistern5']
    parents={f:sh(P/f/'certificate.json') for f in layers}
    totals={}
    for k,dir in zip(names,layers):
        a=[q['measure'][0]for n,q in records.items() if n[0]==k]
        totals[dir]=[len(a),max(x[0] for x in a),sum(x[2] for x in a)]
    allbranches=sum(x['measure'][0][2]for x in records.values())
    need(len(records)==50 and max(v[1]for v in totals.values())==48,'list')
    v=priorW()['bill'];need(v['lower']==2508,'current')
    return dict(parents=parents,script=sh(WI/'wguard.py'),bounds=totals,
                free=allbranches,maxPenalty=360*48,replays=records)
if __name__=='__main__':
    j=WI/'bounds.json'
    a=gather()
    keep(j,a,'--write'in sys.argv and not j.exists())
    print(a['bounds'],a['free'],sh(j))
~~~~~~

<a id="src-steps-lean"></a>
## Steps.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 25000000
set_option maxRecDepth 9000
namespace Windlass

-- One of the eight half-spaces, on a common exact coordinate grid.
-- res is the free displacement rounding relation; no assumption that
-- the old box actually attains all of its endpoint values together.
theorem arcStep (k v b next d old : Nat)
    (res : next+v ≤ b+360*d+1) (cap : k*v+b ≤ old) :
    (k+1)*v+next ≤ old+360*d+1 := by
  rw [Nat.succ_mul]
  omega

theorem arcJoin (k x a b : Nat)
    (receipt : k*x ≤ a ∨ k*x ≤ b) : k*x ≤ max a b := by omega
theorem arcAxis (k y v b m : Nat) (h : k*v+b ≤ m)
    (a : 1 ≤ k) (l : m ≤ k*y) : v ≤ y := by
  have g : k*v ≤ k*y := by omega
  exact Nat.le_of_mul_le_mul_left g a
theorem arcFee (k b v u e m : Nat) (h : k*v+b ≤ m)
    (g : u ≤ v+e) : k*u+b ≤ m+k*e := by
  have a := Nat.mul_le_mul_left k g
  rw [Nat.mul_add] at a
  omega
theorem arcBrake (k b v u m : Nat) (h : k*v+b ≤ m)
    (g : u+25 ≤ v) : k*u+b+k*25 ≤ m := by
  have a := Nat.mul_le_mul_left k g
  rw [Nat.mul_add] at a
  omega
theorem arcSentinel (v m : Nat) (h : v ≤ m) :
    min m 65535 = 65535 ∨ v ≤ min m 65535 := by omega
theorem tiltWidth (a b d : Int) (r : -48 ≤ d ∧ d ≤ 48)
    (p : a≥0) (q : b≥0) :
    3600*d+b+5 ≥ -172800 ∧ -3600*d+a+5 ≥ -172800 := by omega
theorem tiltTrap : (3600*84-5)/10 > 30000 := by decide

-- A first activation is a price-paid skin, not a fresh chamber.
theorem firstOn (a b n : Nat) (r : a≤31 ∨ b≤31)
    (h : a≤31 ∨ b>31) (s : a≥20)
    (f : a≤n) : (20 ≤ a ∧ a ≤ 21) ∨ (22 ≤ a ∧ a ≤ 25) ∨
    (26 ≤ a ∧ a≤31 ∧ a≤n) := by omega

theorem stretch {a t n s : Nat} (lo : a≤t) (post : t+s≤n) :
    s≤n-a := by omega
theorem carrierRows (t e : Nat)
    (p : 20≤t ∧ t≤31) (h : t+e≤71) :
    (t≤21 ∧ e≤51) ∨ (22≤t ∧ t≤25 ∧ e≤49) ∨ (26≤t ∧ e≤45) := by omega
theorem releaseAfter (j w t : Nat)
    (delay : t+7≤w) (shift : w+3≤j) : t+10≤j ∧ w+12≤j+9 := by omega
theorem differentRails (a b : Int) (u : a≤3188) (e : 3233≤b)
    (p : b-a ≤ 3*14) : False := by omega
theorem foreignTime (v a b j p : Nat)
    (start : v+7≤p) (gap : p+3≤j)
    (d : b≤p+12) (e : b≤a) :
    v+10≤j ∧ b≤min a (j+9) := by omega
theorem afterLast (endH h carried ticks rate left : Nat)
    (r : endH≤h+carried+ticks*rate) (t : ticks≤left)
    (p : h+carried+left*rate<1899000) : endH<1899000 := by
  have := Nat.mul_le_mul_right rate t
  omega
theorem winchCold (v t c : Nat) (b : 72≤v) (w : 47≤t) (q : t+26≤c) :
    72≤min v c := by omega

-- Price shifting at the only terminal suffix. No comparison of
-- hypothetical states or assertion of equal optimal suffix times.
theorem reserve (a b c x : Nat) (floor : a≥1) (cross : b≥x)
    (lo : 23≤c) (ice : a≤12 → 43≤c) : 1+x+35≤a+b+c := by
  by_cases h : a≤12
  · have := ice h
    omega
  · omega
theorem lowWindow (g n : Nat) (start : g≤1548) (a : n≤3) :
    g+6+n*13 < 1667 := by omega
theorem highWindow (g n : Nat) (start : 1885≤g) (a : n≤3) :
    1856+8*n < g := by omega
theorem western (n g : Nat) (drop : 1844≤g) (h : n≤5) :
    1786+9*n < g := by omega
theorem absClock (n a : Nat) (closed : a≤1898000) (target : 1899000≤n)
    (h : n≤a) : False := by omega

-- Time-free cover of three stages. Finite C++ membership checks and
-- the containment of each real move are separate premises.
inductive Prefix {α : Type} (start : α → Prop) (run : α → α → Prop) : α → Prop where
  | boot {x} (p : start x) : Prefix start run x
  | more {x y} (p : Prefix start run x) (q : run x y) : Prefix start run y

theorem anyLength {α : Type} {start : α → Prop} {a b c : α → α → Prop}
    {gate mid late : α → Prop}
    (root : ∀ x, start x → gate x)
    (ab : ∀ x y, gate x → a x y → mid y)
    (bc : ∀ x y, mid x → b x y → late y)
    (ca : ∀ x y, late x → c x y → gate y)
    {u : α}
    (p : Prefix start (fun x y => ∃ v w, a x v ∧ b v w ∧ c w y) u) :
    gate u := by
  induction p with
  | boot h => exact root _ h
  | more _ h ih =>
    obtain ⟨v,w,e,f,g⟩ := h
    exact ca _ _ (bc _ _ (ab _ _ ih e) f) g

def band0 : List Nat := [1896540, 1895370, 1892369, 1890368, 1887367, 1885366, 1894029, 1892028, 1891027, 1888026, 1887025, 1885024, 1884023, 1887192, 1892542, 1895380, 1898000, 1895000, 1893000, 1891000, 1888000, 1886000, 1883000, 1880000, 1877000, 1874000, 1872000, 1869000, 1867000, 1869000, 1867000, 1864000, 1862000, 1859000, 1854000, 1878365, 1874364, 1872040, 1868870, 1866700, 1864530, 1862360, 1860190, 1858189, 1855188, 1853187, 1850186, 1848185, 1846184, 1844860, 1843690, 1842520, 1841350, 1840180, 1839010, 1838009, 1836008, 1835007, 1833006, 1832005, 1830004, 1829003, 1827002, 1823001]
theorem day0 : band0.all (fun e => decide (e < 1899000)) = true := by decide +kernel
theorem seen0 (d : Nat) (p : d∈band0) : d < 1899000 :=
    of_decide_eq_true (List.all_eq_true.mp day0 d p)
def band1 : List Nat := [1859700, 1858530, 1856360, 1855190, 1852189, 1850188, 1854019, 1852018, 1851017, 1848016, 1847015, 1845014, 1844013, 1843832, 1844522, 1843690, 1843000, 1839000, 1836000, 1833000, 1830000, 1827000, 1824000, 1821000, 1818000, 1843187, 1839186, 1836185, 1832184, 1829860, 1827690, 1825520, 1823350, 1822180, 1820010, 1818009, 1815008, 1813007, 1811006, 1809005, 1807004, 1805003, 1803002, 1801001]
theorem day1 : band1.all (fun e => decide (e < 1899000)) = true := by decide +kernel
theorem seen1 (d : Nat) (p : d∈band1) : d < 1899000 :=
    of_decide_eq_true (List.all_eq_true.mp day1 d p)
abbrev Edge := Nat × Nat × Nat
inductive Travel (es : List Edge) : Nat → Nat → Prop where
  | root : Travel es 0 0
  | buy {i j c f n : Nat} : Travel es i f → (i,j,c) ∈ es → f+c ≤ n → Travel es j n
def Prices (p : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (p e.2.1 ≤ p e.1 + e.2.2)
theorem paid {es : List Edge} (p : Nat → Nat) (z : p 0 = 0)
    (k : Prices p es = true) {i f : Nat} (walk : Travel es i f) : p i ≤ f := by
  unfold Prices at k
  induction walk with
  | root => exact Nat.le_of_eq z
  | @buy i j c a n _ h y ih =>
    have b : p j ≤ p i + c := of_decide_eq_true (List.all_eq_true.mp k (i,j,c) h)
    omega

def arrival : List Nat := [0, 226, 288, 354, 315, 263, 329, 329, 397, 329, 329, 395, 476, 356, 356, 385, 356, 300, 366, 366, 390, 377, 393, 457, 366, 337, 366, 366, 366, 366, 393, 366, 436, 517, 537, 598, 540, 555, 397, 417, 426, 481, 499, 440, 434, 520, 444, 512, 558, 566, 578, 554, 607, 596, 710, 566, 581, 522, 596, 493, 467, 568, 534, 621, 557, 510, 607, 634, 640, 635, 595, 648, 642, 563, 637, 615, 629, 575, 710, 598, 632, 656, 639]
def toll (i : Nat) : Nat := arrival.getD i 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 288),
  (0, 3, 354),
  (0, 4, 315),
  (1, 1, 0),
  (1, 5, 37),
  (2, 1, 0),
  (2, 6, 41),
  (2, 7, 41),
  (2, 8, 740),
  (2, 9, 41),
  (2, 10, 41),
  (3, 1, 0),
  (3, 11, 41),
  (3, 12, 122),
  (4, 1, 0),
  (4, 13, 41),
  (4, 14, 41),
  (4, 15, 70),
  (4, 16, 41),
  (5, 1, 0),
  (5, 17, 37),
  (6, 1, 0),
  (6, 18, 37),
  (6, 19, 37),
  (6, 13, 37),
  (7, 1, 0),
  (7, 13, 41),
  (7, 20, 61),
  (7, 21, 48),
  (8, 1, 0),
  (8, 13, 41),
  (8, 22, 41),
  (8, 23, 60),
  (8, 16, 41),
  (9, 1, 0),
  (9, 17, 37),
  (9, 24, 37),
  (9, 25, 37),
  (9, 26, 37),
  (9, 27, 37),
  (9, 13, 37),
  (9, 28, 37),
  (9, 29, 37),
  (9, 16, 37),
  (10, 1, 0),
  (10, 6, 37),
  (10, 13, 37),
  (10, 22, 737),
  (10, 30, 737),
  (10, 9, 37),
  (10, 31, 37),
  (11, 1, 0),
  (11, 13, 41),
  (11, 32, 41),
  (11, 21, 41),
  (12, 1, 0),
  (12, 33, 41),
  (12, 34, 61),
  (12, 35, 122),
  (12, 36, 64),
  (12, 37, 79),
  (13, 1, 0),
  (13, 6, 41),
  (13, 38, 41),
  (13, 8, 41),
  (13, 9, 41),
  (13, 16, 41),
  (14, 1, 0),
  (14, 13, 41),
  (14, 39, 61),
  (14, 21, 41),
  (15, 1, 0),
  (15, 13, 41),
  (15, 22, 41),
  (15, 40, 41),
  (15, 41, 96),
  (16, 1, 0),
  (16, 6, 37),
  (16, 13, 37),
  (16, 22, 37),
  (16, 30, 37),
  (16, 9, 37),
  (16, 31, 37),
  (17, 1, 0),
  (17, 5, 37),
  (17, 25, 37),
  (18, 1, 0),
  (18, 26, 37),
  (19, 1, 0),
  (19, 26, 37),
  (19, 18, 37),
  (19, 6, 37),
  (19, 28, 37),
  (19, 29, 37),
  (20, 1, 0),
  (20, 22, 41),
  (20, 42, 109),
  (21, 1, 0),
  (21, 13, 41),
  (21, 22, 41),
  (21, 43, 63),
  (21, 16, 41),
  (22, 1, 0),
  (22, 13, 41),
  (22, 44, 41),
  (22, 21, 41),
  (23, 1, 0),
  (23, 13, 41),
  (23, 22, 41),
  (23, 40, 41),
  (23, 45, 84),
  (24, 1, 0),
  (24, 25, 37),
  (24, 26, 37),
  (25, 1, 0),
  (25, 17, 37),
  (25, 24, 37),
  (26, 1, 0),
  (26, 24, 37),
  (26, 25, 37),
  (26, 18, 37),
  (26, 27, 37),
  (26, 19, 37),
  (27, 1, 0),
  (27, 17, 37),
  (27, 24, 37),
  (27, 25, 37),
  (27, 26, 37),
  (28, 1, 0),
  (28, 24, 37),
  (28, 25, 37),
  (28, 26, 37),
  (28, 27, 37),
  (28, 19, 37),
  (28, 29, 37),
  (28, 9, 37),
  (29, 1, 0),
  (29, 17, 37),
  (29, 24, 37),
  (29, 25, 37),
  (29, 27, 37),
  (29, 19, 37),
  (29, 6, 37),
  (29, 13, 37),
  (29, 28, 37),
  (29, 9, 37),
  (30, 1, 0),
  (30, 13, 41),
  (30, 22, 41),
  (30, 46, 51),
  (30, 16, 41),
  (31, 1, 0),
  (31, 24, 37),
  (31, 25, 37),
  (31, 26, 37),
  (31, 18, 37),
  (31, 27, 37),
  (31, 19, 37),
  (31, 6, 37),
  (31, 28, 37),
  (31, 29, 37),
  (31, 9, 37),
  (31, 16, 37),
  (32, 1, 0),
  (32, 22, 41),
  (32, 47, 76),
  (33, 1, 0),
  (33, 22, 41),
  (33, 48, 41),
  (34, 1, 0),
  (34, 49, 41),
  (34, 50, 41),
  (35, 1, 0),
  (35, 51, 41),
  (35, 52, 41),
  (35, 53, 41),
  (35, 54, 112),
  (35, 55, 41),
  (36, 1, 0),
  (36, 22, 41),
  (36, 49, 41),
  (36, 56, 41),
  (36, 57, 41),
  (36, 55, 41),
  (37, 1, 0),
  (37, 49, 41),
  (37, 51, 41),
  (37, 58, 41),
  (37, 53, 41),
  (38, 1, 0),
  (38, 13, 41),
  (38, 44, 55),
  (38, 21, 48),
  (39, 1, 0),
  (39, 22, 41),
  (39, 59, 76),
  (40, 1, 0),
  (40, 13, 41),
  (40, 22, 41),
  (40, 60, 41),
  (40, 16, 41),
  (41, 1, 0),
  (41, 22, 41),
  (41, 49, 87),
  (41, 61, 87),
  (41, 57, 41),
  (41, 55, 87),
  (42, 1, 0),
  (42, 62, 41),
  (42, 51, 61),
  (42, 63, 122),
  (42, 64, 64),
  (42, 55, 79),
  (43, 1, 0),
  (43, 13, 41),
  (43, 22, 41),
  (43, 40, 41),
  (43, 45, 84),
  (44, 1, 0),
  (44, 22, 41),
  (44, 65, 76),
  (45, 1, 0),
  (45, 22, 41),
  (45, 49, 46),
  (45, 66, 87),
  (45, 57, 41),
  (45, 55, 46),
  (46, 1, 0),
  (46, 13, 41),
  (46, 22, 41),
  (46, 40, 41),
  (46, 45, 76),
  (47, 1, 0),
  (47, 62, 41),
  (47, 51, 61),
  (47, 67, 122),
  (47, 64, 64),
  (47, 55, 79),
  (48, 1, 0),
  (48, 49, 41),
  (48, 51, 41),
  (48, 68, 82),
  (48, 53, 41),
  (48, 55, 41),
  (49, 1, 0),
  (49, 22, 41),
  (49, 52, 41),
  (50, 1, 0),
  (50, 49, 41),
  (50, 51, 41),
  (50, 69, 57),
  (50, 53, 41),
  (50, 55, 41),
  (51, 1, 0),
  (51, 49, 41),
  (51, 70, 41),
  (52, 1, 0),
  (52, 49, 41),
  (52, 51, 41),
  (52, 71, 41),
  (52, 53, 41),
  (52, 55, 41),
  (53, 1, 0),
  (53, 22, 41),
  (53, 49, 41),
  (53, 52, 41),
  (53, 57, 41),
  (53, 55, 41),
  (55, 1, 0),
  (55, 49, 41),
  (55, 51, 41),
  (55, 52, 41),
  (55, 53, 41),
  (56, 1, 0),
  (56, 49, 41),
  (56, 51, 41),
  (56, 72, 61),
  (56, 53, 41),
  (56, 55, 41),
  (57, 1, 0),
  (57, 13, 41),
  (57, 22, 41),
  (57, 40, 41),
  (57, 73, 41),
  (58, 1, 0),
  (58, 49, 41),
  (58, 51, 41),
  (58, 74, 41),
  (58, 53, 41),
  (58, 55, 41),
  (59, 1, 0),
  (59, 62, 41),
  (59, 51, 61),
  (59, 75, 122),
  (59, 64, 64),
  (59, 55, 79),
  (60, 1, 0),
  (60, 13, 41),
  (60, 22, 41),
  (60, 40, 41),
  (60, 45, 76),
  (61, 1, 0),
  (61, 49, 41),
  (61, 51, 41),
  (61, 76, 61),
  (61, 53, 41),
  (61, 55, 41),
  (62, 1, 0),
  (62, 22, 41),
  (62, 77, 41),
  (63, 1, 0),
  (63, 51, 41),
  (63, 52, 41),
  (63, 53, 41),
  (63, 78, 99),
  (63, 55, 41),
  (64, 1, 0),
  (64, 22, 41),
  (64, 49, 41),
  (64, 79, 41),
  (64, 57, 41),
  (64, 55, 41),
  (65, 1, 0),
  (65, 62, 41),
  (65, 51, 61),
  (65, 80, 122),
  (65, 64, 64),
  (65, 55, 79),
  (66, 1, 0),
  (66, 49, 41),
  (66, 51, 41),
  (66, 81, 49),
  (66, 53, 41),
  (66, 55, 41),
  (67, 1, 0),
  (67, 51, 41),
  (67, 52, 41),
  (67, 53, 41),
  (67, 78, 99),
  (67, 55, 41),
  (68, 1, 0),
  (68, 51, 41),
  (68, 52, 41),
  (68, 53, 41),
  (68, 78, 83),
  (68, 55, 41),
  (69, 1, 0),
  (69, 51, 41),
  (69, 52, 41),
  (69, 53, 41),
  (69, 78, 75),
  (69, 55, 41),
  (70, 1, 0),
  (70, 49, 41),
  (70, 51, 41),
  (70, 71, 57),
  (70, 53, 41),
  (70, 55, 41),
  (71, 1, 0),
  (71, 51, 41),
  (71, 52, 41),
  (71, 53, 41),
  (71, 78, 63),
  (71, 55, 41),
  (72, 1, 0),
  (72, 51, 41),
  (72, 52, 41),
  (72, 53, 41),
  (72, 78, 83),
  (72, 55, 41),
  (73, 1, 0),
  (73, 22, 41),
  (73, 49, 46),
  (73, 52, 46),
  (73, 57, 41),
  (73, 55, 46),
  (74, 1, 0),
  (74, 51, 41),
  (74, 52, 41),
  (74, 53, 41),
  (74, 78, 75),
  (74, 55, 41),
  (75, 1, 0),
  (75, 51, 41),
  (75, 52, 41),
  (75, 53, 41),
  (75, 78, 99),
  (75, 55, 41),
  (76, 1, 0),
  (76, 51, 41),
  (76, 52, 41),
  (76, 53, 41),
  (76, 78, 83),
  (76, 55, 41),
  (77, 1, 0),
  (77, 49, 41),
  (77, 51, 41),
  (77, 71, 82),
  (77, 53, 41),
  (77, 55, 41),
  (79, 1, 0),
  (79, 49, 41),
  (79, 51, 41),
  (79, 82, 41),
  (79, 53, 41),
  (79, 55, 41),
  (80, 1, 0),
  (80, 51, 41),
  (80, 52, 41),
  (80, 53, 41),
  (80, 78, 99),
  (80, 55, 41),
  (81, 1, 0),
  (81, 51, 41),
  (81, 52, 41),
  (81, 53, 41),
  (81, 78, 69),
  (81, 55, 41),
  (82, 1, 0),
  (82, 51, 41),
  (82, 52, 41),
  (82, 53, 41),
  (82, 78, 83),
  (82, 55, 41)]

theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem door {v t : Nat} (h : Travel routes v t) (j : v=54 ∨ v=78) : 710 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact a
theorem total (a b c d i : Nat) (via : Travel routes i c) (k : i=54 ∨ i=78)
    (first : 772≤a) (inlet : 157≤b) (tail : 882≤d) :
    2521 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem west (a b c d i : Nat) (via : Travel routes i c) (k : i=54 ∨ i=78)
    (first : 772≤a) (inlet : 157≤b) (tail : 950≤d) :
    2589 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem time : 2521*17=42857 ∧ 2589*17=44013 ∧ 2887-2521=366 := by decide
~~~~~~

<a id="src-verify-windlass-py"></a>
## verify_windlass.py

[回到本节](README.md)

~~~~~~python
from wnegative import *
from wkernel import logicW
def geometryW():
    _,m,_,_=r8.atlas()
    take=lambda k:sorted([j['type'],j['x'],-j['y'],j.get('width'),j.get('height'),j.get('nodes')] for j in m[k]['entities'] if j['type']=='zipMover')
    need([qbase.border(k)for k in ('8b','8zb','7a','9z')]==[(3020,3332,1724,1904),(2380,2692,1672,1888),
        (2860,3220,1456,1672),(2700,3012,1856,2048)],'bounds')
    need(take('8b')==[['zipMover',3152,1760,32,16,[[3152,-1808]]],['zipMover',3240,1752,48,16,[[3240,-1808]]]],'actuators')
    sp=sorted((j['type'],j['x'],-j['y'],j['height'])for j in m['8b']['entities']if j['type']in ('spikesLeft','spikesRight')and j['x']>=3260)
    need(sp==[('spikesLeft',3296,1856,48),('spikesRight',3264,1864,56)],'reach')
    need(m['8b']['spawns']==[[3024,-1808]]and not any(m[k]['triggers']for k in ('7a','9z','8b')),'respawn')
    root=cert('anchor8')
    need(not take('8zb')and not take('8') and not take('7'),'no rising source')
    for k in ('7a','9z'):
        need(all(j['type']in ('spikesDown','spikesUp','strawberry','wire','zipMover','coverupWall','jumpThru')for j in m[k]['entities']),'object')
        for j in m[k]['entities']:
            if j['type']=='jumpThru':
                need(-j['y']<=1592 if k=='7a'else -j['y']==1888,'slats')
    need(max(j[2]for j in take('7a'))==1536 and min(j[2]for j in take('9z'))==1920 and
         all(j[4]==(16 if k=='7a'else 24) and -j[5][0][1]>=j[2]for k in ('7a','9z')for j in take(k))
         and min(v[2]-v[4]-11 for v in take('9z'))==1885,'origin')
    need(not any(qbase.atW(x,h,6)for x in range(2677,2697)for h in range(1648,1915)
         if h<1768 or h>1786),'corridor')
    need(1844-5*9>1786 and 1548+6+3*13<1667 and 1885-3*8>1856,'short side')
    need(not any(qbase.atW(x,h,6) for x in range(3229,3268)for h in range(1803,1923)),'last gate')
    z=dict(positions={k:take(k)for k in ('7a','9z','8b')},spikes=sp,input=sh(AT/'first8.clean'),
        openings=bytesL(json.dumps(root['terrain'])),press=slabsW())
    return z
def totalW(menu):
    u=priorW();v=u['bill']
    b=menu['dfa']['proof']
    need(b['result']==[710,710,710] and b['stats']==[83,425,2,84] and b['term']==[[54,4],[78,-1]],'fee')
    need(v['toK']==157 and v['first6']==772 and v['mid']==157+697 and v['after9']==[min(w)for w in u['arms']]==[882,950]and
         v['lower']==2508,'source')
    need([menu['ablation'][k][0]for k in ('directOnly','restOnly')]==[698,697],'branch effects')
    need(len(menu['ablation']['isolated'])==11 and all(v[0]<710 for v in menu['ablation']['isolated'].values()),'reducible')
    f=ROOT/'fork1/race_resume/result.json';q=read(f)
    need(sh(f)==u['recorded']and [q[k]for k in ['map','side','slot','paid_game_ticks','native_ticks_100ns']]==
         ['Celeste/1-ForsakenCity','A',14,2887,2887*170000]and
         all(q[k]for k in ['recorded_from_start','valid','completed']),'feasible')
    inc=b['result'][0]-697;mid=v['mid']+inc;first9=v['first6']+mid
    ledger=[(k,r,x+(k=='7')*inc,y,z-(k=='7')*inc)for k,r,x,y,z in u['official']]
    amt,pb,gap=[sum(r[k]for r in ledger)for k in [2,3,4]]
    west=first9+950
    need(amt==first9+882 and [amt,west,pb,gap]==[2521,2589,2887,366] and max(amt,west)<cert('flintlock')['goal']==2886,'timer band')
    return dict(bill=dict(v,first9=first9,lower=amt,ms=17*amt,mid=mid,gap=gap,west=west,westMs=17*west,
         fork=[first9+x for x in v['segment']]),official=ledger,prior=v,arms=u['arms'],recorded=sh(f))
def verifyW(write=False,preview=False):
    d=WI/'certificate.json'
    need(not write or not d.exists(),'sealed')
    parents={k:sh(P/k/'certificate.json')for k in ('cistern5','quarry6','ramp8','anchor8','wafer8','keel8','capstan','gallery8','lamina')}
    a=transcriptW()
    print('recheck',a['deck']['count'],[w['entries']for w in a['mobile']],flush=True)
    g0=geometryW();z=rollW();rules=totalW(z)
    h=logicW(write)
    need(len(h)==32,'claims')
    trial=pilotW()
    keep(WI/'motion.json',trial,write and not (WI/'motion.json').exists())
    files={f.name:sh(f)for f in sorted(WI.iterdir())if f!=d and f.is_file() and
           f.suffix in ('.cc','.hpp','.lean','.py','.md','.json','.log')}
    v=dict(parents=parents,programs=controlsW(),timing=exactW(),early=lateW(),restart=lateW(47,18),
           surface=g0,ages=checkCalW(),handoff=a,monitor=z,logic=h,physics=trial['result'],
           puncture=spoilW(),controls=disjoinW(),audit=auditW(),files=files,gameAdvanced=False,**rules)
    if not preview:keep(d,v,write)
    return v
if __name__=='__main__':
    need(sys.argv[1:] in ([],['--preview'],['--write']),'invocation')
    z=verifyW('--write'in sys.argv,'--preview'in sys.argv)
    print('preview' if '--preview'in sys.argv else sh(WI/'certificate.json'),z['bill'])
~~~~~~

<a id="src-warc-py"></a>
## warc.py

[回到本节](README.md)

~~~~~~python
from wfront import *

def arcW(s,check=False):
    inc=(WI/'arc.hpp').read_text(encoding='ascii')
    s=mx.overlay(s,[
        ('    void vx(int n){r=n;l=-n;}',inc+'    void vx(int n){r=n;l=-n;unitX(n);}'),
        ('void fresh(int n){r=l=n;}','void fresh(int n){r=l=n;unitX(n);}'),
        ('void reverse(int n){r=', 'void reverse(int n){optionX(n);r='),
        ('void zeroX(){ax=bx=Q/2;}', 'void zeroX(){ax=bx=Q/2;resetX();}'),
        ('void freeX(){ax=bx=Q;}', 'void freeX(){ax=bx=Q;resetX();}'),
        ('__m128i a,b,c;', '__m128i a,b,c,d;'),
        ('_mm_max_epu8(v.c,w.c)', '_mm_max_epu8(v.c,w.c),_mm_max_epu16(v.d,w.d)'),
        ('sizeof(Sky)==48&&','sizeof(Sky)==64&&offsetof(Sky,m)==48&&'),
        ('val=max(val,w[0]);','if(s==1){b.optionX(w[0]);}val=max(val,w[0]);'),
        ('s.r=mul(s.r);','s.amplifyX();s.r=mul(s.r);'),
        ('swept(j,y,q,b);','b.advanceX(a,d);swept(j,y,q,b);'),
        ('void pose(int x,int f,int q,Sky a){','void pose(int x,int f,int q,Sky a){\n    a.boundX();'),
        ('b.r=friction(a.r,a.ground);','b.r=friction(a.r,a.ground);b.brakeX();'),
        ('z.r=add(b.r,240);','z.r=add(b.r,240);z.shiftX(241);'),
        ('a.r=679;a.l=-678;', 'a.unitX(679);a.r=679;a.l=-678;'),
        ('if(sign>0){h.r=upper;', '''if(sign>0){
                    if(lower==1221){h.optionX(1019);h.amplifyX();}
                    else h.optionX(lower==1440?1440:1019);
                    h.r=upper;''')])
    need(s.count('z.r=add(z.r,240);')==2,'taps')
    s=s.replace('z.r=add(z.r,240);','z.r=add(z.r,240);z.shiftX(241);').replace('array<uint64_t,6>>','array<uint64_t,8>>')
    if not check:return chan.inject(s,'stream.write((char*)&b.a,48);','stream.write((char*)&b.a,64);')
    return mx.overlay(s.replace('array<int16_t,24>>','array<int16_t,32>>').replace('array<unsigned char,48>>','array<unsigned char,64>>'),[
        ('f.read((char*)&z.a,48);','f.read((char*)&z.a,64);'),
        ('req(u[i]>=v[i],"byte inclusion");','''req(u[i]>=v[i],"byte inclusion");
        for(int i=0;i<8;i++)req(p.m[i]>=q.m[i],"moment inclusion");'''),
        ('auto tail=bit_cast<array<char,48>>(a);','auto tail=bit_cast<array<char,64>>(a);'),
        ('copy(tail.begin(),tail.end(),u.begin()+8);','copy(tail.begin(),tail.begin()+48,u.begin()+8);')])
def relW(sc,check=False):
    return arcW(a8.reread(sc)if check else a8.main_cpp(sc,a8.pair()),check)
def relRun(name,level,save=True,review=False):
    sc=highW(int(level));g=WT/(name+'.table');p=WT/(name+'.out')
    if not review:
        need(not p.exists()and not g.exists(),'existing')
        r=a8.compileQ(relW(sc),a8.cornergrid(sc.tag),[str(sc.mode),'45000',g if save else '-'],510,name,WT)
        p.write_bytes(r.encode());need('closed'in r,'worklist')
    if save:
        h=dict(a8.review.__globals__,reread=lambda sc:relW(sc,True))
        from types import FunctionType
        reviewFn=FunctionType(a8.review.__code__,h,'checkArc',a8.review.__defaults__,a8.review.__closure__)
        print(reviewFn(sc,key=name,write=True,folder=WT))
if __name__=='__main__':relRun(sys.argv[1],int(sys.argv[2]),*map(int,sys.argv[3:]))
~~~~~~

<a id="src-warp-py"></a>
## warp.py

[回到本节](README.md)

~~~~~~python
"""Calendar indexed reduction, retaining both trigger times and pointer identity."""
from wgate import *
from clatch import *
def inc(name):return (WI/name).read_text(encoding='utf8')
def motorsW():
    f=lambda v:float(np.float32(v))
    r=[]
    for x,H,n in [(152,1760,48),(240,1752,56)]:
        t=E=0.;u=[]
        for i in range(31):
            e=f(1-f(math.cos(f(f(math.pi/2)*t))))
            u.append([x,1936-H-int(round(e*n)),0,min(130,math.ceil(60*n*(e-E)+.35)) if i else 0])
            E=e;t=min(1.,f(t+f(2*f(.0166667))))
        r.append(u)
    return r
def sceneW():
    tiles=r8.atlas()[3]
    return '0\n'+'\n'.join(''.join('1' if (i,j)in tiles else '0' for i in range(372,434))for j in range(-245,-206))+'\n'
def jointW(review=False,level=0):
    m='constexpr Phase route[2][31]='+json.dumps(motorsW()).replace('[','{').replace(']','}')+';\n'
    s=latchC(review)
    s=subG(s,'constexpr Phase trip','// A raster cell',m+inc('wmotor.cc'))
    s=subG(s,'int gauge[10]','void emit(',inc('wsettle.cc'))
    s=subG(s,'template<class FN> void advanceC','// At this date P(',inc('wpress.cc'))
    s=subG(s,'        int n0=a.nudge','        s.attack=s.extra=0;','')
    s=safeW(hurdleW(shieldW(s)))
    s=mx.overlay(s,[
        ('W=320, H=248','W=432, H=244'),
        ('key|=K(motor)<<29;', '''key|=K(bAge)<<44;
    key|=K(a.ext[2])<<50;
    key|=K(a.u>15360)<<38;
    // Distinguish a real lock from a spent or imaginary one.
    if(ph==1)key|=K(a.ext[1])<<51;'''),
        ('return k>>29&31;','return k>>44&63;'),
        ('b.a.mark==a.mark','when(b.id)==bAge&&b.a.ext[2]==a.ext[2]&&(b.a.kick&15)==(a.kick&15)&&b.a.mark==a.mark'),
        ('x>=37&&x<=75?208:280','(void(x),280)'),
        ('board[31][H+4][W]','board[62][H+4][W]'),
        ('solid[38][46]', 'solid[39][62]'),
        ('return board[motor][y][x];','return board[build>=0?build:x>211?31+bPhase:motor][y][x];'),
        ('s.size()==46','s.size()==62'),('i<46;i++','i<62;i++'),
        ('    auto& p=at(x,y);\n    if(q==F||belted(q))','''    Meta p=at(x,y);
    if(x<=211){
        for(int h=0;h<2;h++)if(p.edge[h][1]>236&&blocks(1,bPhase,237,y,h))p.edge[h][1]=236;
    }else{
        for(int h=0;h<2;h++)if(p.edge[h][0]<188&&blocks(0,motor,187,y,h))p.edge[h][0]=188;
    }
    if(q==F||belted(q))'''),
        ('x+hi>=276&&p.edge[h0][1]>=276)early(276,y,q,a);','x+hi>=400&&p.edge[h0][1]>=400)req(false,"east cap");'),
        ('min({275,x+hi','min({399,x+hi'),
        ('if(b>=276){early(276,y,q,a);continue;}', 'req(b<400,"east obstacle");'),
        ('(n==3150?30:60)*trip[p.lease].up','(n==3150?30:60)*p.lease+int(p.lease>0)'),
        ('auto p=trip[motor];','int who=x>211;auto p=route[who][indexM(who)];'),
        ('if(motor<30&&y<=p.y+8','if(indexM(who)<30&&y<=p.y+8'),
        ('s.kick=0;\n    prepare','s.kick=0;s.ext[2]=0;\n    prepare'),
        ('s.vx(0);s.kick=12;','s.vx(0);s.kick=12;s.ext[2]=who;'),
        ('if(motor==30)b.kick&=240;','if(indexM(b.ext[2])==30)b.kick&=240;\n    if(!(b.kick&15))b.ext[2]=0;'),
        ('for(motor=0;motor<=30;motor++){\n        ifstream f(argv[1]);make_board(f);\n    }','''for(build=0;build<=61;build++){
        motor=bPhase=build%31;
        ifstream f(argv[1]);make_board(f);
    }
    build=-1;lightB(0);'''),
        ('ifstream fee(argv[2]);for(int &value:cold)req(bool(fee>>value),"fee");','req(stopAt<=60,"length");allowance();'),
        ('p.y==200&&p.x>=117&&p.x<=155','p.y>=176&&p.y<=202&&p.x>=148&&p.x<=188'),
        ('"intake5"','"intake8"'),
        ('while(day<stopAt-23','while(day<stopAt')])
    need(s.count('motor=when(k)')==2,'weather')
    s=s.replace('motor=when(k)','lightB(when(k))')
    s=s.replace('if(x>=276||y<=6){early(x,y,q,a);return;}','req(x<400&&y>17,"gate");')
    s=s.replace('if(x>=276||f<=6){early(x,f,q,a);return;}','req(x<400&&f>17,"hero");')
    need('trip['not in s and 'x>=276'not in s,'retired')
    return s

def clockW(spec,review=False,cap=510,mode=jointW,flags=()):
    label,front,t0,t1,n,level=spec.split(':')
    s=mode(review,int(level));h=label.endswith('h')and not review
    path=WT/(label+('.rem' if review else '.dyn'))
    tick=time.monotonic()
    with tempfile.TemporaryDirectory(dir=WT)as d:
        t=Path(d);r=t/'room';r.write_bytes(sceneW().encode())
        try:
            prog=chan.hall.compile(t,s,flags)
            z=wsl('/usr/bin/prlimit','--as=11894738920','--',prog,r,'-',WT/(front+'.rider'),
                  t0,t1,n,str(int(h)),'0','1',timeout=cap)
        except(subprocess.CalledProcessError,subprocess.TimeoutExpired)as a:
            p=WT/(label+'-'+str(time.time_ns())+'.log')
            p.write_text(str(a)+'\n'+str(a.stderr)+'\n'+str(a.stdout),encoding='utf8')
            print(p.name,str(a.stderr)[:520],str(a.stdout)[-185:]);raise
    if path.exists():need(path.read_bytes()==z.encode(),'same result '+spec)
    else:path.write_bytes(z.encode())
    l,u=samplesL(path)
    print(label,review,round(time.monotonic()-tick,1),max(max(row[1:5])for row in u),sum(row[1]for row in u),
        next((q for q in l if q.startswith('Goal ')),l[-1]),flush=True)
    return z
def bothW(text,mode=jointW,flags=()):
    v=text.lstrip('+!')
    if text[0]!='!':clockW(v,mode=mode,flags=flags)
    if text[0]in '!+':clockW(v,True,mode=mode,flags=flags)
if __name__=='__main__':
    for u in sys.argv[1:]:bothW(u)
~~~~~~

<a id="src-wbase-py"></a>
## wbase.py

[回到本节](README.md)

~~~~~~python
from pathlib import Path
import sys
WI=Path(__file__).resolve().parent
sys.path.insert(0,str(WI.parent/'cistern5'))
from cbase import *
import qbase
AT=P/'anchor8';WT=WI/'run';WT.mkdir(exist_ok=True)
def priorW():
    need(sh(CI/'certificate.json')=='c190592d881fa0d8a5de4dcd487a0d8c13bbd3ed7e64285a92ddbfeaa0c7375e','base')
    return cert('cistern5')
def graphW():
    b,p=qbase.profileQ()
    return b,b.bump(p,dict(upper=314,western=275,reverse=248))
def driveW(queries):
    b,p=graphW()
    return b.menu(b.build(p+[(tuple(word.split()),'new'+str(j),v)for j,(word,v)in enumerate(queries)]))

def queriesW(d=70,r=59,a=43,x=60,s=59):
    h=[('@ 7 8 8b 9',d),('6c 7 8 8b 9',d),('7z 8z 8zb 8 8b 9',r),('7a 8 8b 9',a),
       ('@ 7 8 9z',x),('6c 7 8 9z',x),('8zb 9z',1200),('8zb 7',1200),
       ('7 8zb 8 8b 9',s),('7 8 8zb 8 8b 9',s),('8 7 8 8b 9',s)]
    return h
def showW(h,w=4):
    return [(t,k) for t,k,_ in driveW(h)[:w]]
def waysW(h,T):
    b,p=graphW()
    rules=p+[(tuple(word.split()),'new'+str(j),v)for j,(word,v)in enumerate(h)]
    z=b.build(rules);d=b.sweep(z);out=[]
    def run(w,v,keys,k):
        if w==('9',):out.append((v,keys,k));return
        if v+d[w][0]>T:return
        for t,m,n,f in z[w]:
            if t!=w:run(t,v+m+n,keys+' '+t[-1]+':'+str(n),k+[f])
    run(('@',),0,'',[])
    return sorted(out)

def portsW():
    p=AT/'first8.clean';a=cert('anchor8')['band']
    need(sh(p)in a.values(),'ledger')
    dtype=np.dtype([('id','<u8')]+grainG.descr[4:])
    m=np.memmap(p,mode='r',dtype=dtype)
    need(len(m)==30398,'entries')
    return m,np.maximum(3020,2840+(m['id']&511).astype('i4')),1888-(m['id']>>9&255).astype('i4'),(m['id']>>17&15).astype('i4')

def reportW(label):
    dtype=np.dtype([('id','<u8')]+grainG.descr[4:])
    m=np.memmap(WT/(label+'.clean'),mode='r',dtype=dtype)
    x=2840+(m['id']&511).astype('i4')
    g=1888-(m['id']>>9&255).astype('i4')
    q=(m['id']>>17&15).astype('i4')
    return m,x,g,q
def cloudsW(label):
    m,x,u,q=reportW(label)
    for v in sorted(set(q.tolist())):
        i=(q==v)&(m['r']>=1950)
        if not i.any():continue
        z=np.where(i)[0]
        h=sorted(z,key=lambda j:-int(m[j]['r']))
        print('NCFUBRSDTL'[v],len(h),'max')
        for j in h[:1]:
            print(x[j],u[j],*[int(m[j][k]) for k in ('r','l','u','d','clk','mark','atk','j','h','w','leg','crouch','floor')])
        print(' '.join(str(y)+':'+str(max(m['r'][i&(u==y)])) for y in sorted(set(u[z].tolist()))[:14]))
~~~~~~

<a id="src-wbudget-cc"></a>
## wbudget.cc

[回到本节](README.md)

~~~~~~cpp
// Last paid source j for which there is still enough activity to get out.
// c==0 permits any future pointer departure; c==1 excludes pre-existing
// pointers and must first enter Climb; the two calendar indices stay coupled.
int gate[68][65][2][2];
void allowance(){
    for(int t=0;t<=stopAt;t++)for(int age=0;age<=t+1;age++){
        for(int b=(age?t+1-age:t+1);b<=(age?t+1-age:stopAt+1);b++){
            auto level=[&](int k,int j){return 1936-topM(k,clamp(j-(k?b:0)-8,0,30));};
            for(int j=t+1;j<=stopAt;j++)for(int k=0;k<=1;k++){
                int r=stopAt-j+1,top=level(k,j);
                int w=top+1+(top>1797?5:0)+5*r;
                for(int c=0;c<=1;c++){
                    int credit=0;
                    for(int e=0;e<=1;e++){
                        int lag=k==e?0:3;
                        if(c&&j<t+7+lag)continue;
                        credit=max(credit,level(e,min(stopAt,j+12-lag))-level(e,j-1));
                    }
                    if(w+credit>=1899)gate[t][age][c][k]=max(gate[t][age][c][k],j-t);
                }
            }
        }
    }
}
inline bool buy(int x,int lo,int hi,int n,const Sky&a){
    if(!n)return false;
    if((x>=lo&&x<=hi)||n>12)return true;
    int dist=max(lo-x,x-hi);
    if(dist<=n*20)return true;
    int v=max<int>(1950,x<lo?max(a.r,a.wr[0]):max(a.l,a.wl[0]));
    if(v>=HI)return true;
    return (dist-11*n)*72000LL<=150LL*n*(2*v+246*(n+1));
}
bool offer(int x,int y,int q,Sky a){
    int c=q!=C&&!(a.kick&15);
    auto& g=gate[day][bAge][c];
    if(buy(x,144,192,g[0],a)||buy(x,232,296,g[1],a))return true;
    int r=stopAt-day,i=a.ext[2],j=indexM(i);
    int n=min<int>(r,a.kick&15);
    int bonus=n?topM(i,j)-topM(i,min(30,j+n)):0;
    if(i&&!bAge&&n)bonus=3*n;
    int v=max({a.i2?a.source:0,(a.jump||a.high||a.half)?a.lease:0,0});
    int upper=max(160*YS+v*YS+1,int(a.u));
    int tick=max(4001,min(5000,(upper*2000+3599)/3600-3998));
    if((1937-y+bonus)*1000+tick*r<1899000)return false;
    if(x<268){
        int leave=r+1-((96-bonus)*1000+tick-1)/tick;
        if(leave<=0||!buy(x,268,332,leave,a))return false;
    }
    return true;
}
~~~~~~

<a id="src-wcal-py"></a>
## wcal.py

[回到本节](README.md)

~~~~~~python
from wfacts import *
# Compute temporal feasibility a different way: fix the actual east start,
# then list all possible last-direct marks and all writes still paying at
# the mark, expressly including an old pointer when c=0.
def calendarW(n,review=False):
    ys=[ [1936-w[1]for w in v]for v in motorsW() ]
    cells={}
    ctr=[0,0,0,0]
    for b in range(1,n+2):
        g=[[y[max(0,min(30,t-s-8))] for t in range(n+1)] for y,s in zip(ys,[0,b])]
        for k,heights in enumerate(g):
            rec=[]
            for t in range(n+1):
                age=max(0,t-b+1)
                # age<=t: the two initial sensors are disjoint
                for c in (0,1):
                    idx=(t,age,c,k)
                    cells.setdefault(idx,0)
            for j,Y in enumerate(heights):
                if not j:continue
                options=[(0,n+7)]
                for car,d in enumerate(g):
                    for w in range(max(0,j-12),j+1):
                        if car!=k and w+3>j:continue
                        gain=d[min(w+12,n)]-d[j-1]
                        options.append((gain,w))
                price=Y+1+int(Y>1797)*5+5*(n-j+1)
                earned=[w for bonus,w in options if price+bonus>=1899]
                if not earned:continue
                last=max(earned)
                for t in range(j):
                    a=max(0,t-b+1)
                    for c in (0,1):
                        idx=t,a,c,k
                        if c and t+7>last:continue
                        cells[idx]=max(cells[idx],j-t)
                        ctr[2*c+k]+=1
    return cells,ctr
def checkCalW(rev=False):
    code=stageW(rev,1).split('int main(')[0]+r'''int main(){
        for(int n:{51,49,45}){
            stopAt=n;fill_n(&gate[0][0][0][0],1,0);
            for(auto&r:gate)for(auto&f:r)for(auto&v:f)v[0]=v[1]=0;
            allowance();
            for(int t=0;t<=n;t++)for(int age=0;age<=t;age++)
                for(int c:{0,1})for(int k:{0,1})cout<<gate[t][age][c][k]<<' ';
            cout<<endl;
        }
    }'''
    with tempfile.TemporaryDirectory(dir=WT)as d:
        q=chan.hall.compile(Path(d),code)
        u=wsl(q).splitlines()
    rows=[]
    for v,n in zip(u,(51,49,45),strict=True):
        vals=list(map(int,v.split()))
        d,ctr=calendarW(n)
        need(vals==[d[k]for k in sorted(d)],'local price')
        spans=[]
        for k in [0,1]:
            spans.append([max((t for (t,a,b,i),fee in d.items() if b==c and i==k and fee),default=-1)for c in (0,1)])
        rows.append([n,len(d),ctr,spans,bytesL(v)])
    return dict(table=rows,program=bytesL(code))
if __name__=='__main__':print(checkCalW())
~~~~~~

<a id="src-wcheck-py"></a>
## wcheck.py

[回到本节](README.md)

~~~~~~python
from wcal import *
from wsample import sampleW,pilotW
from wreset import resetW
from wtoll import rollW
from warc import relW,relRun
import runpy
gather=runpy.run_path(str(WI/'ranges.py'),run_name='windlass_audit')['gather']
from collections import Counter
from types import FunctionType
sensor='earlyQ:31_31_67_arcA_1:1:'
rig=['rigA:earlyQ:20:21:71:1','rigB:earlyQ:22:25:71:1','rigC:earlyQ:26:31:71:1']
fixed=[('cleanW:47:1:',resetW),('arcKh:72_31_67_arcA:1:',thornW)]
def parts(n):
    m=highW(3)
    root,table,readout,receipt=(WT/(n+'.'+a)for a in ('out','table','read','clean'))
    z=root.read_text(encoding='ascii').splitlines()
    need('closed'in z and len(z)==z.index('closed')+12 and z[z.index('closed')-1].split()[2]=='0','closed')
    u=readout.read_text(encoding='ascii').splitlines()
    need(u[0]=='sources 72750'and len(u)==13,'sources')
    rows=[int(v)for v in u[1].split()[1:]]
    calls=[int(v)for v in u[2].split()[1:]]
    mom=n=='arcA'
    m0,x,g,q=reportW(n)
    need(list(map(int,z[z.index('closed')-1].split()[3:6]))==rows,'cube')
    need(len(m0)==calls[3]and tuple((k.min(),k.max()) for k in (g,x))[0]==(1808,1834)and x.min()>=3013 and x.max()<=3024,'handoff')
    phase=[[int(t)for t in a.split()[1:]] for a in u[3:]]
    need([v[0]for v in phase]==list(range(10)) and not np.any(m0['wr']) and not np.any(m0['wl']),'wall')
    need(max(w[1]for w in phase)==int(max(m0['r'])),'signed X')
    span=72 if mom else 56
    need(table.stat().st_size==sum(rows)*span+12,'encoding')
    c=[bytesL(relW(m,v))for v in (False,True)]if mom else [bytesL(a8.main_cpp(m,a8.pair())),bytesL(a8.reread(m))]
    return dict(bytes=[sh(root),digestL(table),sh(readout),sh(receipt)],programs=c,
        grid=bytesL(a8.cornergrid(m.tag)),slots=rows,flags=m.mode,arcs=calls,phase=phase)
def pairW(spec,fn,sales=False):
    key=spec.split(':')[0]
    a,b=(WT/(key+'.'+t)for t in (('outer','inner')if sales else('out','chk')))
    s,u=samplesL(a);j,v=samplesL(b)
    programs=[]
    for r in (False,True):
        name,n,m,z,geo,x,y=project['keysC'](spec,fn,r)
        need(name==key and not x and not y and m==67,'static')
        programs.append(bytesL(tapeW(z) if sales else z))
    need(len(v)==n and len(s)==len(u)+1+sales and len(j)==len(v)+1+sales and len(u)<=n and u==v[:len(u)],'replay')
    need([t[0]for t in v]==list(range(1,n+1)) and u[0][1]>0 and
          (len(u)==n or not u[-1][4] and all(not max(t[1:5])for t in v[len(u):])),'dates')
    need('excluded '+str(n)==s[len(u)] and re.fullmatch(r'Cleared \d+ red 0 tainted 0 support 0 terminal 0',j[n]),'clear '+name)
    y=dict(params=spec,duration=n,demand=j[n],programs=programs,grid=bytesL(geo.split('\n',1)[1]),data=[sh(a),sh(b)],
       visits=sum(w[1]for w in u),peak=max(max(w[1:5])for w in u),origins=u[0][1])
    if sales:
        p=WT/(key+'.rider')
        m=np.memmap(p,dtype=grainG,mode='r')
        need(p.stat().st_size==len(m)*64 and s[-1]==j[-1]=='riders '+str(len(m)),'invoice')
        A=np.bincount(m['t'])
        need(len(A)==32 and np.all(np.diff(m['t'])>=0) and all((z[7]!=0)==(A[z[0]]!=0)and z[8]==0 for z in v),'triggers')
        need(np.all((148<=m['x'])&(m['x']<=188)&(176<=m['y'])&(202>=m['y'])&(m['q']>=0)&(m['q']<=9))and np.min(m['t'])==20,'origin')
        y.update(hist=A.tolist(),count=int(len(m)),stream=sh(p))
    return y
def batchW(spec,prior):
    k,f,u,v,n,l=spec.split(':')
    t1,t2,n,l=map(int,(u,v,n,l))
    need(f==sensor.split(':')[0]and 20<=t1<=t2<=31 and n==71 and l==1,'census')
    a,b=(WT/(k+'.'+q)for q in ('dyn','rem'))
    z,t=samplesL(a)
    need(a.read_bytes()==b.read_bytes(),'actor ledger')
    need(len(z)==len(t)+1 and all(len(v)==18 for v in t)and z[-1].startswith('OK '),'result')
    c=list(map(int,z[-1].split()[1:]))
    need(c[0]==prior['count'] and c[1]==c[2]==c[3]==sum(prior['hist'][t1:t2+1]) and c[4]>0,'all roots')
    need([w[0]for w in t]==list(range(1,len(t)+1))and all(w[4]==j[1]for w,j in zip(t,t[1:]))and
        (len(t)==n-t1 or len(t)<n-t1 and t[-1][4]==0)and t[-1][15:17]==c[3:5],'relative...')
    return dict(text=spec,first=t1,last=t2,length=len(t),visits=sum(w[1]for w in t),entries=c[1],
        peak=max(max(w[1:5])for w in t),written=c[4],firstB=min((w[0]for w in t if w[7]),default=-1),
        programs=[bytesL(stageW(review,l))for review in (0,1)],log=sh(a))
def transcriptW():
    s={q:parts(q)for q in ('arcA','slate')}
    x=[pairW(v,f)for v,f in fixed]
    f=pairW(sensor,onsetW,True)
    t=[batchW(v,f)for v in rig]
    need([j for m in t for j in range(m['first'],m['last']+1)]==list(range(20,32)) and sum(m['entries']for m in t)==f['count'],'exact cover')
    return dict(aperture=s,static=x,deck=f,mobile=t,geometry=bytesL(sceneW()))
def rerun(labels):
    left=set(labels)
    for spec,fn in fixed:
        if spec.split(':')[0]in left:multiW('!'+spec,fn);left.remove(spec.split(':')[0])
    for spec in rig:
        k=spec.split(':')[0]
        if k in left:clockW(spec,True,mode=stageW);left.remove(k)
    if 'earlyQ'in left:frontW(sensor,True);left.remove('earlyQ')
    if 'arcA'in left:relRun('arcA',3,True,True);left.remove('arcA')
    if 'slate'in left:a8.review(highW(3),key='slate',folder=WT);left.remove('slate')
    if 'safety'in left:
        h=dict(a8.review.__globals__,reread=lambda sc:relW(sc,True))
        fn=FunctionType(a8.review.__code__,h,'check',a8.review.__defaults__,a8.review.__closure__)
        fn(highW(3),key='arcA',san=True,folder=WT)
        left.remove('safety')
    need(not left,sorted(left))
if __name__=='__main__':rerun(sys.argv[1:])
~~~~~~

<a id="src-wclock-py"></a>
## wclock.py

[回到本节](README.md)

~~~~~~python
from warp import *
def stageW(review=False,level=0):
    s=jointW(review,level)
    s=subG(s,'int drift(int k','void early(',inc('wbudget.cc'))
    s=chan.inject(s,'if(!offer(y,q,a))','if(!offer(x,y,q,a))')
    if level&1:s=s.replace('if(dist<=n*20)return true;','if(dist<=n*11)return true;')
    if level&2:s=s.replace('k==e?0:3','k==e?0:1')
    if level&4:s=s.replace('t+7+lag','t+6+lag')
    if level&8:s=chan.inject(s,'key|=K(bool(a.i2))<<39;', '''if(x>=206)key|=K(bool(a.i2))<<39;''')
    return s
if __name__=='__main__':
    for u in sys.argv[1:]:bothW(u,stageW)
~~~~~~

<a id="src-wfacts-py"></a>
## wfacts.py

[回到本节](README.md)

~~~~~~python
from wclock import *
import cfacts,rail_bill
from fractions import Fraction as Q
def controlsW():
    z=cfacts.tracesC()
    z += [
      checklines('Player','private bool WallJumpCheck(int dir)','int num = 3;',
        'DashDir.X == 0f && DashDir.Y == -1f','Spikes.Directions.Right : Spikes.Directions.Left',
        'CollideCheck(entity, Position + Vector2.UnitX * dir * 5f)','flag = false;', 'num = 5;'),
      checklines('Player','private void ClimbBegin()', 'Speed.X = 0f;','climbNoMoveTimer = 0.1f;',
        'private int ClimbUpdate()', 'climbNoMoveTimer -= Engine.DeltaTime;',
        'if (climbNoMoveTimer <= 0f)','else if (SlipCheck())','ClimbHop();',
        'private void ClimbHop()', 'climbHopSolid = CollideFirst<Solid>','climbHopSolidPosition = climbHopSolid.Position;',
        'forceMoveX = 0;','forceMoveXTimer = 0.2f;','private bool SlipCheck','4f + addY'),
      checklines('Player','private readonly Hitbox normalHurtbox','new Hitbox(8f, 4f, -4f, -6f)',
                 'if (wasDucking != Ducking)','wasDucking = Ducking;','public override bool IsRiding(Solid solid)',
                 'Position + Vector2.UnitX * (float)Facing','if (climbTriggerDir != 0)'),
      checklines('Spikes','Collider = new Hitbox(3f, size, -3f);','Collider = new Hitbox(3f, size);',
             'case Directions.Left:', 'if (player.Speed.X >= 0f)','if (player.Speed.X <= 0f)'),
      checklines('ZipMover','at = Calc.Approach(at, 1f, 2f * Engine.DeltaTime);','percent = Ease.SineIn(at);',
                 'Vector2.Lerp(start, target, percent)','MoveTo(vector);','StartShaking(0.2f);','yield return 0.5f;'),
      checklines('Platform','public void MoveToY(float y)','MoveV(y - ExactPosition.Y);',
             'public void MoveTo(Vector2 position)','MoveToX(position.X);','MoveToY(position.Y);')]
    return z
def anglesW():
    p=P/'gateway'/'zipaudit.ps1'
    cp=priorW()['motion']
    need(sh(p)==cp['path'],'clock')
    z=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(p)],text=True,capture_output=True,
        timeout=20,encoding='utf8',check=True).stdout)
    rows=[r for r in z if r['s']==2]
    need(bytesL(json.dumps(rows))==cp['angles'] and cp['wait']==[4,6,10,12,30],'positions')
    return rows
def exactW():
    rows=anglesW();res=motorsW();u=Q(1,2**13);pad=Q(1,4096)
    # Coordinates below 2048 for Y. Lerp targets also have denominator 8192.
    f=lambda x:float(np.float32(float(x)))
    need(56*Q(1,2**22)+u*Q(3,2)+4*Q(1,2**21)<pad,'guard')
    slack=[]
    for (x,H,l),tab in zip([(3152,1760,48),(3240,1752,56)],res,strict=True):
        a=b=Q(1);i0=0;py=999
        for i,(r,(col,y,vx,up)) in enumerate(zip(rows,tab,strict=True)):
            t=Q(r['a']);e=Q(r['e'])
            k=[(-1)**j*t**(2*j)/math.factorial(2*j) for j in range(10)]
            need(1-sum(k[:9])-Q(1,2**22)<=e<=1-sum(k)+Q(1,2**22),'cos')
            diff=Q(1,2)-abs(1936-y-H-l*e)
            need(diff>pad,'clearance')
            if diff<a:a=diff;i0=i
            need(col==x-3000 and not vx and f(f(f(1-e)*x)+f(e*x))==x and f(1-e)==1-e,'horizontal')
            need(round(f(f((1-e)*H)+f(e*(H+l))))==round(f(H+f(e*l)))==1936-y,'coordinate')
            if i:
                need(0<=py-y<=3,'motion')
                amt=(e-Q(rows[i-1]['e']))*l
                fee=(amt+2*pad)/Q(f(.0166667))+Q(1,16384)
                need(amt>2*pad and up>=min(130,fee)and up>=tab[i-1][3],'lift')
                if up<130:b=min(b,up-fee)
            else:need(1936-y==H and up==0,'origin')
            py=y
        need(a>pad and b>Q(3,10)and 1936-py==1808,'arm')
        slack.append([i0,float(a),float(b)])
    return dict(tables=res,test=slack,margin=str(pad))
def lateW(t=71,wait=32):
    near=cert('anchor8')['transit']
    w=near['cars']
    for i,b in enumerate(w):
        b['zero']=wait+8
        for slot,(x,y,dx,cap) in enumerate(motorsW()[i]):
            need(b['low'][slot]<=1936-y-(1760-8*i)<=b['high'][slot]and
                 b['rate'][slot]>=cap,'early bound')
    # Common last direct action bound. Also allow it one read early.
    z=rail_bill.transport(w,t,wait+5)
    q=cert('arcade6')['movement']['clock']
    free=[]
    for j in range(wait+11,t+1):
        top=max(rail_bill.growth(j,t,c)[1] for c in w)
        free.append([j,top,1000*(top+11)+q[t+1-j]])
    worst=lambda z:max(c[-1]for c in z)
    need(worst(z)<1899000 and worst(free)<1899000 and q[26]+1803000<1899000,'clock')
    return dict(T=wait,horizon=t,off=z,gap=free,cap=worst(z),void=worst(free),
        relaxed=worst(rail_bill.transport(w,t+1,wait+5)))
if __name__=='__main__':
    print(len(controlsW()),exactW()['test'])
    for z in [lateW(),lateW(47,18)]:print(z['cap'],z['void'],z['relaxed'])

def slabsW():
    s=stageW()
    base=s[:s.index('int main(')]
    a=s.index('    Meta p=at(x,y);')
    b=s.index('    if(q==F||belted(q))',a)
    src=base+chan.inject(inc('wrect.cc'),'// EDGE-CODE',s[a:b])
    z=a8.compileQ(src,sceneW(),[],220,"geometry",WT)
    v=list(map(int,z.split()))
    need(len(v)==13 and all(t>=0 for t in v),'rectangles')
    return dict(source=bytesL(src),numbers=v)
~~~~~~

<a id="src-wfront-py"></a>
## wfront.py

[回到本节](README.md)

~~~~~~python
from wbase import *
sys.path.insert(0,str(AT))
import anchor_seal as a8,receiver8 as r8,shore8 as s8
def chartW(name,sc=None,v=3900,mark=False):
    if sc is None:sc=a8.top8()
    s=a8.diagnose(sc,int(v))
    if mark:s=chan.inject(s,f'if(a.r>{v}&&',f'if((q==S||a.mark)&&a.r>{v}&&')
    p=WT/(name+'.explain')
    need(not p.exists(),'fresh')
    z=a8.compileQ(s,a8.cornergrid(),[str(sc.mode),'210','-'],370,name,WT)
    p.write_bytes(z.encode())
    return z
if __name__=='__main__':chartW('why',None,4065)

def safeW(s):
    u='b.r=cl(b.r,(Q*d+a.bx+5)/10);b.l=cl(b.l,(-Q*d+a.ax+5)/10);'
    return chan.inject(s,u,'''b.r=cap(cl(b.r,(Q*d+a.bx+5)/10));b.l=cap(cl(b.l,(-Q*d+a.ax+5)/10));''')
def keyWind(s,level=1):
    level=int(level)
    if level&1:s=safeW(tiltL(slopeV(s)))
    if level&2:
        s=chan.inject(s, '    if(day<=6)key', '''    if(max(int(a.r),int(a.wr[0]))>1440){
        key|=K(1)<<49;
        if(!dash(q)){
            key|=K(int(a.u)>105*YS)<<37;
            key|=K(bool(a.jump))<<38;
            key|=K(bool(a.half))<<39;
            key|=K(a.u<=0)<<40;
        }
        key|=K((a.ay>=1800)+2*(a.ay>3200))<<50;
    }
    if(day<=6)key''')
    if level&4:
        s=chan.inject(s,'    if(day<=6)key', '''    if(max(int(a.r),int(a.wr[0]))>1470){
        key|=K(min(7,max(0,int(a.r)-1425)/450))<<42;
        key|=K(a.wr[0]>1560)<<45;
        key|=K(a.i1+2*a.leg)<<46;
    }
    if(day<=6)key''')
    return s
def highW(level):
    z=a8.top8()
    return a8.Scheme(z.tag,z.ticks,z.mode,keyWind(z.source,level))
def rakeW(key,level,save=False):
    sc=highW(level)
    log=a8.craft(key,sc,600,save=save,sec=514,folder=WT)
    need('closed'in log,'worklist failed to converge')
    if save:print(a8.review(sc,key=key,write=True,folder=WT))
~~~~~~

<a id="src-wgate-py"></a>
## wgate.py

[回到本节](README.md)

~~~~~~python
from wspike import *
from cearly import observationsC
def tapeW(s):
    s=mx.overlay(s,[
        ('int gauge[10];','''struct NoteC{int t,x,y,q;Sky a;};
static_assert(sizeof(NoteC)==64);ofstream outC;long long membersC=0;
int gauge[10];'''),
        ('    if(A)census(2,x);','''    if(A){
        census(2,x);
        NoteC item{day,x,y,q,a};outC.write((char*)&item,sizeof(item));req(bool(outC),"ticket");++membersC;
    }'''),
        ('    req(argc>=4,"arg");', '''    req(argc>=9,"arg");outC.open(argv[8],ios::binary);req(outC.good(),"output");'''),
        ('}\n#endif','    req(victory<0,"escape");cout<<"riders "<<membersC<<endl;\n}\n#endif')])
    return s
def frontW(spec,do=0,debug=0):
    name,n,m,s,g,_,_=project['keysC'](spec,onsetW,do,lambda s,r,b:tapeW(ribbonsL(shieldW(s),r,b)))
    k=WT/(name+('.inner' if do else '.outer'))
    dest=WT/(name+'.rider')
    with tempfile.TemporaryDirectory(dir=WT)as d:
        t=Path(d);f=t/'geo';f.write_bytes(g.encode());u=t/'choices'
        tick=time.monotonic()
        try:
            x=chan.hall.compile(t,s,('-O2','-fsanitize=undefined','-fno-sanitize-recover=all')if debug else ())
            r=wsl('/usr/bin/prlimit','--as=10900000000','--',x,f,str(n),str(m),'0','-','-','-',u,timeout=433)
        except(subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            bad=WT/(name+'-'+str(time.time_ns())+'.log')
            bad.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(bad.name,str(ex.stderr)[:392],str(ex.stdout)[-140:])
            raise
        if not k.exists():k.write_bytes(r.encode())
        need(k.read_bytes()==r.encode()and r.strip().endswith('riders '+str(u.stat().st_size//64)),'response')
        if dest.exists():
            a=chan.hall.compile(t,chan.inject(fileG('gsort.cc'),'v[i][1]>=320||v[i][2]>=196',
                'v[i][1]<148||v[i][1]>188||v[i][2]<176||v[i][2]>202'))
            need(wsl(a,dest,u).strip()=='same '+str(u.stat().st_size//64),'pair')
        else:
            need(not do,'no fixed seller')
            u.rename(dest)
        print(name,do,round(time.monotonic()-tick,1),r.splitlines()[-1],flush=True)
    _,table=samplesL(k)
    z=np.memmap(dest,mode='r',dtype=grainG)
    print([(i[0],i[7],i[8],int((z['t']==i[0]).sum())) for i in table if i[7]or i[8]],flush=True)
if __name__=='__main__':
    for u in sys.argv[1:]:
        j=u.lstrip('+!')
        if not u.startswith('!'):frontW(j)
        if u[0]in '+!':frontW(j,True)
~~~~~~

<a id="src-wguard-py"></a>
## wguard.py

[回到本节](README.md)

~~~~~~python
"""An extra invariant at the original use of horizontal momentum credit.
No clamp or second-chance paths. Replay each unchanged validation task,
interrupt immediately at the first unsafe index, require the published output.
Run jobs in batches; do not combine outputs from multiple versions."""
from wbase import *
import verify_lamina as l,verify_gable as h,verify_vane as v,verify_cistern as c
import hashlib
names={
    'l':['arch2b','cross2b','leaf2b','wing2b','pane3b','quad3b','eve3b','stern3b','signed3','rich3b','atop3b','tow2b','atrium3','roof2'],
    'g':[u.split(':')[0]for _,u in h.staticG]+list(h.billsG),
    'v':['trunk4b']+['north'+i for i in v.BANDS]+['ledger'+i for i in v.BANDS]+['lensA']+[s.split(':')[0]for f,s in v.FOLLOW],
    'c':['jacketHh','portR','actual5','tagD','tagE']}
def jobs():
    return [k+str(i)for k,ns in names.items()for i in range(len(ns))]
def auditdir():return WT/'tilt'
phrase='b.r=cl(b.r,(Q*d+a.bx+5)/10);b.l=cl(b.l,(-Q*d+a.ax+5)/10);'
def instrument(s,p):
    need(s.count(phrase)==1,'credit')
    f='/mnt/'+p.drive[0].lower()+p.as_posix()[2:]
    need('"'not in f,'path')
    tr=f'''
#include <fstream>
struct OpLedger{{
    int far=0,unbounded=0;
    long long branches=0;
    ~OpLedger(){{std::ofstream r("{f}");r<<far<<' '<<unbounded<<' '<<branches<<'\\n';}}
}} probe;
'''
    return tr+chan.inject(s,phrase,r'''
        probe.branches++;
        probe.far=max(probe.far,abs(d));probe.unbounded=max(probe.unbounded,max(int(a.r),int(a.l)));
        if(min(int(b.r),(Q*d+a.bx+5)/10)<-HI||
           min(int(b.l),(-Q*d+a.ax+5)/10)<-HI||max(b.r,b.l)>HI){
            cerr<<"applying tilt at "<<x<<' '<<y<<' '<<d<<' '<<a.r<<' '<<a.l<<' '<<a.ax<<' '<<a.bx<<endl;
            exit(16);
        }
        '''+phrase)
def check(tag):
    k=tag[0];j=int(tag[1:]);u=names[k][j]
    path=auditdir();path.mkdir(exist_ok=True)
    target=path/(tag+'.json')
    srcs=[];recorded=[]
    old=chan.hall.compile
    def pipe(t,s,flags=()):
        if 'a.bx+5' in s:
            z=path/(tag+'-'+str(len(recorded))+'.peak')
            s0=instrument(s,z)
            srcs.append(bytesL(s))
            recorded.append(z)
            return old(t,s0,flags)
        return old(t,s,flags)
    print('checking',tag,u,flush=True)
    chan.hall.compile=pipe
    try:
        if k=='l':l.replayL([u])
        elif k=='g':h.replayG([u])
        elif k=='v':v.replayV([u])
        elif k=='c':
            if j<2:c.multiC('!'+c.coldSpecs[j])
            elif j==2:c.issueC('!'+c.frontSpec)
            else:c.replayC([u])
        else:raise ValueError(tag)
    finally:chan.hall.compile=old
    z=[list(map(int,f.read_text().split()))for f in recorded]
    need(z and all(len(q)==3 and q[2]>0 for q in z),'not measured '+tag)
    x=dict(task=u,code=srcs,measure=z)
    if target.is_file():
        a=read(target)
        # writeG builds an ofstream with the fresh temporary path in
        # two receiver jobs. Their .cc text is not a stable key.
        if tag in ('g4','v0'):
            need(a['measure']==z and a['task']==u,'event ranges')
        else:need(x==a,'fixed inputs')
    else:keep(target,x,True)
    print('ok',tag,z,flush=True)
if __name__=='__main__':
    for t in sys.argv[1:]:
        if '-'in t:
            k=t[0];i,r=map(int,t[1:].split('-'))
            for j in range(i,r+1):check(k+str(j))
        else:check(t)
~~~~~~

<a id="src-wkernel-py"></a>
## wkernel.py

[回到本节](README.md)

~~~~~~python
from wfacts import *
from wtoll import *
def genW():
    b=rollW()['dfa']['proof'];u,v=b['term']
    need(u==[54,4] and v==[78,-1] and b['result']==[710,710,710],'whole monitor')
    s=inc('Claims.lean')+'\n'
    z=(AT/'Fixed.lean').read_text(encoding='utf8')
    s+=z[:z.index('-- A held low')]
    for a,w in enumerate((lateW(),lateW(47,18))):
        seq=[row[-1]for row in w['off']+w['gap']]
        s+='def band'+str(a)+' : List Nat := '+str(seq)+'\n'
        s+=f'''theorem day{a} : band{a}.all (fun e => decide (e < 1899000)) = true := by decide +kernel
theorem seen{a} (d : Nat) (p : d∈band{a}) : d < 1899000 :=
    of_decide_eq_true (List.all_eq_true.mp day{a} d p)
'''
    z=(P/'ramp8'/'Rules.lean').read_text(encoding='utf8')
    s+=z[z.index('abbrev Edge :='):]+'\n'
    s+='def arrival : List Nat := '+str(b['pay'])+'\n'
    s+='def toll (i : Nat) : Nat := arrival.getD i 0\n'
    s+='def routes : List Edge := [\n  '+',\n  '.join(str(tuple(a)) for a in b['edges'])+']\n'
    s+="""
theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem door {v t : Nat} (h : Travel routes v t) (j : v=54 ∨ v=78) : 710 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact a
theorem total (a b c d i : Nat) (via : Travel routes i c) (k : i=54 ∨ i=78)
    (first : 772≤a) (inlet : 157≤b) (tail : 882≤d) :
    2521 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem west (a b c d i : Nat) (via : Travel routes i c) (k : i=54 ∨ i=78)
    (first : 772≤a) (inlet : 157≤b) (tail : 950≤d) :
    2589 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem time : 2521*17=42857 ∧ 2589*17=44013 ∧ 2887-2521=366 := by decide
"""
    return s
def logicW(write=False):
    s=genW()
    dest=WI/'Steps.lean'
    if write:dest.write_bytes(s.encode())
    need(dest.read_bytes()==s.encode(),'steps')
    return chan.panes.proofs(write,WI,'Steps.lean','Windlass')
if __name__=='__main__':print(len(logicW('write'in sys.argv)))
~~~~~~

<a id="src-wmotor-cc"></a>
## wmotor.cc

[回到本节](README.md)

~~~~~~cpp

// Physical clocks: west activation at relative 0, east stored as elapsed+1,
// except 0 = unactivated. Read-start scene uses the new phases already.
int motor,phaseLimit,phaseFloor;
int bAge,bPhase;
int build=-1;
constexpr int agePhase(int a){return clamp(a-9,0,30);}
void lightB(int a){
    req(a>=0&&a<64,"east");
    bAge=a;bPhase=agePhase(a);
}
inline int left(int k){return !k?152:240;}
inline int right(int k){return !k?184:288;}
inline int indexM(int k){return k?bPhase:motor;}
inline int topM(int k,int phase){return route[k][phase].y;}
inline int riseM(int k,int phase){return route[k][phase].up;}
inline bool blocks(int k,int i,int x,int y,int h){
    int p=topM(k,i);
    return x+4>left(k)&&x-4<right(k)&&y>p&&y-(h?11:6)<p+16;
}
inline bool atCar(int x,int y,int h){
    int k=x>211;
    if(build>=0&&k!=(build>=31))return false;
    return blocks(k,indexM(k),x,y,h);
}
int boostX(const Sky&){return 0;}
int boostU(const Sky&a){return a.i2?a.source*YS:0;}
void warmed(Sky&a,int k,int i){
    if(!i)return;
    a.source=max(int(a.source),riseM(k,i));a.i2=10;
}
void impulse(Sky&a,bool hyper=false,bool jump=true){
    if(jump)a.lease=a.i2?a.source:0;
    int c=boostU(a);
    if(c)a.u+=(hyper?(c+1)/2:c)+1;
}
void allowLift(int x,int y,Sky&a){
    int k=x>211;
    int i=indexM(k),p=topM(k,i);
    if(i&&(k?bAge<=39:day<=38)&&x>=left(k)-7&&x<=right(k)+7&&y>=p&&y<p+27)warmed(a,k,i);
}
~~~~~~

<a id="src-wnegative-py"></a>
## wnegative.py

[回到本节](README.md)

~~~~~~python
from wcheck import *
def spoilW():
    # Don't edit the real table or any of its digests.
    z=highW(3)
    raw=relW(z,True)
    s=chan.inject(raw,'    launch();\n    cout<<"sources "','''    req(t.slots[0].a.m[0]>0,"test");
    t.slots[0].a.m[0]=0;
    launch();
    cout<<"sources "''')
    with tempfile.TemporaryDirectory(dir=WT)as d:
        t=Path(d);f=t/'map';f.write_bytes(a8.cornergrid(z.tag).encode())
        prog=chan.hall.compile(t,s)
        try:wsl(prog,f,str(z.mode),WT/'arcA.table',t/'fault',timeout=193)
        except subprocess.CalledProcessError as ex:
            need(ex.returncode==4 and ex.stderr.strip()=='moment inclusion','specific')
            return dict(code=bytesL(s),result=[ex.returncode,ex.stderr.strip()])
    raise ValueError('erased moment accepted')
def disjoinW():
    u=[]
    for src,n,g0 in [('arcTh:68_15_67_arcA:1:',62,1),('slateKh:72_31_67_slate:1:',72,2),('arcMh:79_31_67_arcA:1:',73,3)]:
        k,d,flags,s,b,_,_=project['keysC'](src,thornW,False)
        need(flags==67,'mode')
        f=WT/(k+'.out')
        l,t=samplesL(f)
        goal=l[len(t)]
        need(len(t)==n and goal.startswith(f'Goal {n} ')and t[-1][0]==n,str(goal))
        u.append(dict(id=g0,request=src,release=n,cost=sum(r[1]for r in t),program=bytesL(s),log=sh(f)))
    return u
def auditW():
    a=gather()
    keep(WI/'bounds.json',a)
    archive={n:sh(WT/n)for n in ['arcA-1798286083927135900.log','arcA-1798286112454030600.log','probeA-1798286151006744700.log']}
    need('60239 out of bounds'in (WT/'probeA-1798286151006744700.log').read_text(encoding='utf8'),'trace')
    return dict(digest=sh(WI/'bounds.json'),guard=a['bounds'],before=archive)
if __name__=='__main__':print(auditW()['guard'],disjoinW()[1]['release'],spoilW())
~~~~~~

<a id="src-wpress-cc"></a>
## wpress.cc

[回到本节](README.md)

~~~~~~cpp

// The displacement tested here is the next one after the recorded
// post-player position. The two actor chambers are disjoint even after
// expanding for the widest wiggle, so a second press cannot be missed.
template<class G> void toss(int k,int id,int x,int y,int h,Sky w,const G& give){
    int p=topM(k,id-1),v=topM(k,id),d=p-v;
    bool push=x>left(k)-4&&x<right(k)+4&&y<=p&&y>v;
    if(!push){
        give(x,y,w);
        if(!(x==left(k)-4||x==right(k)+4)||y<=p||y>=p+16+(h?11:6))return;
    }
    int z=push?v:y-d;
    int j=y;
    while(j>z&&!earth(x,j-1,h))--j;
    warmed(w,k,id);
    if(j==z)give(x,j,w);
    else{
        w.zeroY();
        if(!push)give(x,j,w);
        else{
            w.either();
            for(int u=j+5;u>=z-5;--u)
                for(int i=x-3;i<=x+3;i++)give(i,u,w);
        }
    }
}
void bank(int x,int y,int q,Sky b,int lastAge){
    b.i2=dec(b.i2);if(!b.i2)b.source=0;
    motor=phaseLimit;
    lightB(lastAge?lastAge+1:0);
    int old[2]={clamp(day-9,0,30),agePhase(lastAge)};
    int pin=b.ext[2];
    int credit=topM(pin,old[pin])-topM(pin,indexM(pin));
    int k=x>211,id=indexM(k);
    if(id==old[k]||x<left(k)-4||x>right(k)+4||topM(k,id)==topM(k,old[k])||
          y<=topM(k,id)||y>=topM(k,old[k])+27){
        groundedG(x,y,q,b,0,credit);return;
    }
    req(id==old[k]+1,"phase adjacency");
    for(int h=0;h<2;h++)if(b.allows(h)){
        Sky w=b;w.choose(h);
        toss(k,id,x,y,h,w,[&](int px,int py,Sky a){groundedG(px,py,q,a,0,credit);});
    }
}
~~~~~~

<a id="src-wrect-cc"></a>
## wrect.cc

[回到本节](README.md)

~~~~~~cpp
// Rectangle oracle: both cars at once. Do not use precomputed edges to
// decide the first obstruction, the car overlap, or legality after a wiggle.
struct BoxW{int l,t,r,b;};
inline BoxW carW(int k,int i){
    return {k?240:152,route[k][i].y,k?288:184,route[k][i].y+16};
}
inline BoxW bodyW(int x,int y,int h){return {x-4,y-(h?11:6),x+4,y};}
inline bool meetsW(BoxW a,BoxW b){
    return a.l<b.r&&a.r>b.l&&a.t<b.b&&a.b>b.t;
}
bool masonry[2][H+8][W+4];
long long tally[13];
inline bool openW(int x,int y,int h){
    return !masonry[h][y][x]&&!meetsW(bodyW(x,y,h),carW(0,motor))
                            &&!meetsW(bodyW(x,y,h),carW(1,bPhase));
}
void lifts(int k,int i){
    auto a=carW(k,i-1),b=carW(k,i);
    int d=a.t-b.t;
    for(int y=a.t-8;y<=a.b+16;++y)for(int h:{0,1})for(int x=a.l-8;x<=a.r+8;++x){
        if(masonry[h][y][x]||meetsW(a,bodyW(x,y,h)))continue;
        ++tally[5];
        vector<array<int,4>> rec;
        Sky w{};w.choose(h);w.ay=1123;w.by=2477;w.zeroX();
        auto emit=[&](int u,int v,Sky s){
            if(!openW(u,v,0))return;
            req(s.ax>=1800&&s.bx>=1800,"X credit");
            int reset=s.ay==1800&&s.by==1800;
            req(reset||(s.ay>=1123&&s.by>=2477),"Y credit");
            rec.push_back({u,v,reset,s.source>=route[k][i].up&&s.i2>=10});
        };
        if(!d||x<a.l-4||x>a.r+4||y<=b.t||y>=a.t+27)emit(x,y,w);
        else toss(k,i,x,y,h,w,emit);
        auto expect=[&](int u,int v,int reset,int gain){
            ++tally[9];
            req(find(rec.begin(),rec.end(),array<int,4>{u,v,reset,gain})!=rec.end(),"missed motion");
        };
        bool push=d&&meetsW(bodyW(x,y,h),b);
        bool carried=meetsW(bodyW(x,y+1,h),a)||meetsW(bodyW(x-1,y,h),a)||meetsW(bodyW(x+1,y,h),a);
        if(!push)expect(x,y,0,0);
        if(!d||(!push&&!carried))continue;
        ++tally[push?6:7];
        int dest=push?b.t:y-d,j=y;
        while(j>dest&&!masonry[h][j-1][x])--j;
        if(!push||j==dest)expect(x,j,j!=dest,1);
        else {
            ++tally[8];
            for(int f:{j,dest})for(int u=x-3;u<=x+3;u++)for(int v=f-5;v<=f+5;v++)
                if(openW(u,v,0))expect(u,v,1,1);
        }
    }
}
void rowW(int y,int h){
    int u=4;
    while(u<=W-4){
        req(at(u,y).in[h]==!openW(u,y,h),"cell");
        if(!openW(u,y,h)){++u;continue;}
        int l=u;
        do ++u;while(u<=W-4&&openW(u,y,h));
        for(int x=l;x<u;x++){
            ++tally[0];
            // EDGE-CODE
            req(!p.in[h]&&p.edge[h][0]==l&&p.edge[h][1]==u-1,"joint edge");
            req(p.floor==!openW(x,y+1,h),"support");
            if(x<13||x>=400)continue;
            if(p.floor){
                ++tally[1];tally[2]+=!openW(x,y,1);
                for(int dir:{1,-1})for(int j=1;j<=4;j++){
                    if(!openW(x+j*dir,y+1,h))continue;
                    // The eligible first step must have a represented image.
                    req(p.drop[dir==1]>=j,"drop");
                    if(!openW(x+dir,y,h)){
                        cerr<<"drop shadow "<<motor<<' '<<bPhase<<' '<<x<<' '<<y<<' '<<h<<' '<<dir<<' '<<j<<'\n';
                        exit(23);
                    }
                    ++tally[3];break;
                }
            }
            for(int dir:{-1,1}){
                int who=x>211;
                auto c=carW(who,indexM(who));
                if(meetsW(bodyW(x+dir,y,h),c)&&y>c.t+8){
                    int Y=y-(h?11:6);
                    req((c.t<=Y&&Y<c.b)||(c.t<=Y+4&&Y+4<c.b),"slip offset");
                    ++tally[4];
                }
                int q=dir==1;
                for(int j=1;j<=5;j++){
                    if(openW(x+j*dir,y,h))continue;
                    bool shield=meetsW(bodyW(x+5*dir,y,h),q?BoxW{293,80,296,128}:BoxW{264,72,267,128});
                    if(j<=3)req(p.can3[q]&&p.can5[q],"three");
                    else if(!shield)req(p.can5[q],"five");
                    else tally[10]++;
                }
            }
            if(x>=261&&x<=270&&y>=75&&y<=133){req(meetsW({x-4,y-(h?11:6),x+4,y-2},{264,72,267,128}),"right");++tally[11];}
            if(x>=290&&x<=299&&y>=83&&y<=133){req(meetsW({x-4,y-(h?11:6),x+4,y-2},{293,80,296,128}),"left");++tally[12];}
        }
    }
}
int main(int argc,char**argv){
    req(argc==2,"scene");
    for(build=0;build<62;build++){
        motor=bPhase=build%31;ifstream f(argv[1]);make_board(f);
    }
    build=-1;
    for(int y=12;y<=244;y++)for(int x=4;x<=W-4;x++)for(int h:{0,1}){
        auto box=bodyW(x,y,h);
        for(int i=box.l;i<box.r;i++)for(int j=box.t;j<box.b;j++)
            if(solid[(j+24)/8][(i+24)/8])masonry[h][y][x]=true;
    }
    for(motor=0;motor<31;++motor)for(bPhase=0;bPhase<31;bPhase++){
        for(int j=24;j<=236;j++)for(int h:{0,1})rowW(j,h);
        if(!motor&&bPhase)lifts(1,bPhase);
        if(!bPhase&&motor)lifts(0,motor);
    }
    for(auto x:tally)cout<<x<<' ';
    cout<<endl;
}
~~~~~~

<a id="src-wreset-py"></a>
## wreset.py

[回到本节](README.md)

~~~~~~python
from wspike import *
def resetW(t=46):
    t=int(t)
    s=s8.raise8(n=t,m=67,ma=18,mb=23).source
    s=a8.between(s,'void launch(){','#ifndef PROFILE',r'''void launch(){
    blank=false;Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();a.clk=12;
    req(!rock(24,128,1),"cold west");
    src->put(address(24,128,N,a,0),a,0);
}
''')
    return t,67,s,r8.city8()
if __name__=='__main__':
    for t in sys.argv[1:]:multiW(t,resetW)
~~~~~~

<a id="src-wsail-py"></a>
## wsail.py

[回到本节](README.md)

~~~~~~python
"""An unpruned first-receiver test and a fixed-geometry price test."""
import wfront
from wfront import *
from types import FunctionType
def hurdleW(s):
    return chan.inject(s,'    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}',r'''    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    if(x>=261&&x<=270&&y>=75&&y<=133){
        if(a.r<=0)return;
        a.l=cl(a.l,0);
    }
    if(x>=290&&x<=299&&y>=83&&y<=133){
        if(a.l<=0)return;
        a.r=cl(a.r,0);
    }''')
def fairW(s,level):
    level=int(level)
    if level&1:s=safeW(tiltL(slopeV(s)))
    if level&2:s=hurdleW(s)
    if level&4:s=mx.overlay(s,[
       ('    if(day<=6)key','''    key|=K(a.grace)<<57;
    key|=K(a.refund==12)<<60;
    if(day<=6)key'''),
       ('if(b.refund)b.reverse(130*XS);','if(b.refund&&(day==1||b.refund!=12))b.reverse(130*XS);'),
       ('if(!cell.in[1]&&!a.ground)for(int k:', 'if(!cell.in[1]&&!grace)for(int k:'),
       ('            int sign=k?-1:1;\n            if(belted(q)){','''            if(grace&&(q==F||q==R))break;
            int sign=k?-1:1;
            if(belted(q)){''')])
    if level&8:
        s=chan.inject(s,'''    if(b.hop){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }''','    if(b.hop)b.reverse(100*XS);')
        s=chan.inject(s,'if(b.refund&&(day==1||b.refund!=12))b.reverse(130*XS);', 'if(b.refund)b.reverse(130*XS);')
        s=mx.overlay(s.replace('z.refund=12;','z.refund=12;z.hop=max<int>(z.hop,k);'),[
         ('s.hop=1;', 's.hop=2;'),
         ('p.refund=fromGrip?12:0;', 'p.refund=fromGrip?12:0;if(fromGrip&&!p.hop)p.hop=1;'),
         ('if(b.hop)b.reverse(100*XS);','if(b.hop==2)b.reverse(100*XS);'),
         ('if(b.refund)b.reverse(130*XS);','''if(b.refund&&(day==1||b.refund!=12)){
           b.r=max<int>(b.r,130*XS);
           b.l=max<int>(b.l,b.hop?130*XS:-130*XS);
        }''')])
        s='// directedL\n'+s
        s=mx.overlay(s,[('if(b.hop==2)b.reverse(100*XS);','''if(b.hop==2){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=1;
    }'''),('v.zeroX();v.zeroY();','v.zeroX();v.zeroY();v.hop=v.hop?2:1;')])
    if level&16:
        s=chan.inject(s,'    if(day<=6)key','''    if(x>=195){
        key|=K(a.d<=0)<<37;
        key|=K(a.high>4)<<38;
        key|=K(int(a.high)>9)<<39;
        key|=K(bool(a.jump))<<40;
        key|=K(a.clk>=11)<<41;
    }else if(max(a.r,a.wr[0])>1120){
        key|=K(min(31,max(0,int(a.r)-1100)/125))<<37;
        key|=K(bool(a.wr[0]))<<42;
    }
    if(day<=6)key''')
    return s
def rootPathW(label):
    return AT/'first8.clean' if label=='root' else WT/(label+'.clean')
def iceW(n,level=7,mode=67,k='root',ma=0,mb=0):
    n=int(n);level=int(level);mode=int(mode)
    s=s8.raise8(n,mode,fee=27,ma=int(ma),mb=int(mb)).source
    f=rootPathW(k)
    if k!='root':
        s=chan.inject(s,'i<30398;',f'i<{f.stat().st_size//56};')
    if int(ma)+int(mb)==0:
        s=chan.inject(s,'int cap=max(0,0)-1;', 'int cap=0;')
    return n,mode,fairW(s,level),r8.city8(origin=f)
def namespaceW(fn,root):
    return FunctionType(fn.__code__,root,fn.__name__,fn.__defaults__,fn.__closure__)
def projectW():
    h=dict(runC.__globals__,CT=WT)
    for f in (fileC,gridC,ledgeC,keysC,runC,multiC):
        h[f.__name__]=namespaceW(f,h)
    return h
project=projectW();multiW=project['multiC'];runW=project['runC']
if __name__=='__main__':
    for arg in sys.argv[1:]:multiW(arg,iceW)

def onsetW(n,level=15,m=67,k='scar',p=0):
    n=int(n)
    v,m,s,g=iceW(n,level,m,k,n+2,n+2)
    s=chan.inject(s,'if((A&&day<'+str(n+2)+')||(B&&day<'+str(n+2)+')||y<=37)', 'if(y<=37)')
    if int(p):
        s=chan.inject(s,'    if(day<=6)key', '''    if(max(int(a.r),int(a.wr[0]))>=1280){
        key|=K(1)<<54;
        key|=K(min(63,max(0,int(a.r)-1260)/60))<<47;
        key|=K(a.i1+2*a.leg)<<55;
    }
    if(day<=6)key''')
    return v,m,s,g
def startW(spec):
    multiW(spec,onsetW)
    _,t=samplesL(project['ledgeC'](spec.lstrip('!+').split(':')[0]))
    print([(t0[0],t0[7],t0[8])for t0 in t if t0[7]or t0[8]][:13],flush=True)
~~~~~~

<a id="src-wsample-cc"></a>
## wsample.cc

[回到本节](README.md)

~~~~~~cpp
// Falsification only: follow the actual room observations with exact eastern
// age, launch velocity, recharge and true horizontal / vertical residuals.
struct Trial{
    int d,x,y,k,stock,clock,kick,east,heat,form;
    double vx,vy,ax,ay;
    bool read(ifstream& f){return bool(f>>d>>x>>y>>k>>stock>>clock>>kick>>east>>heat>>form>>vx>>vy>>ax>>ay);}
    bool match(int u,int v,int q,Sky a)const{
        if(x!=u||y!=v||k!=(q>1?2:q)||!a.allows(form))return false;
        if(a.charged<stock||(k==2?a.clk!=clock:a.clk<clock))return false;
        return a.r+.002>=vx&&a.l+.002>=-vx&&a.u+.01>=vy&&a.d+.01>=-vy&&
            a.ax+.002>=1800+ax&&a.bx+.002>=1800-ax&&a.ay+.002>=1800+ay&&a.by+.002>=1800-ay&&
            (!kick||((a.kick&15)==kick&&a.ext[2]))&&boostU(a)>=heat;
    }
};
int main(int argc,char**argv){
    req(argc==4,"test");
    ifstream f(argv[2]);Trial want{};
    firstDay=27;stopAt=60;mode=day=0;
    for(build=0;build<=61;build++){
        motor=bPhase=build%31;ifstream ff(argv[1]);make_board(ff);
    }
    build=-1;lightB(0);motor=0;allowance();Tank a,b;src=&a;dst=&b;
    req(want.read(f)&&!want.d,"first");
    EntryG p;ifstream ent(argv[3],ios::binary);
    while(ent.read((char*)&p,sizeof(p)))if(p.t==firstDay){
        Sky w=p.packet();w.i2=0;w.hop=!!w.hop;
        if(want.match(p.x,p.y,p.q,w))src->put(address(p.x,p.y,p.q,w,0),w,0);
    }
    req(!src->z.empty(),"origin");
    unsigned cost=src->z.size(); int rides=0,follows=0;
    for(day=1;day<stopAt;day++){
        req(want.read(f)&&want.d==day,"index");
        phaseLimit=phaseFloor=clamp(day-8,0,30);
        drive();src->wipe();
        int heatRows=0;
        for(auto&v:dst->z){
            auto k=v.id;
            if(when(k)!=want.east)continue;
            lightB(when(k));
            int x=X(k),y=Y(k),q=phase(k),side=x>211;
            if(x==want.x&&q<10)heatRows++;
            int i=side?agePhase(bAge?bAge+1:0):clamp(day-7,0,30);
            auto ok=[&](int l,int r,Sky w){
                if(want.match(l,r,q,w)){
                    src->put(k,v.a,0);rides+=l!=x||r!=y;
                }
            };
            if(i!=indexM(side)&&topM(side,i)!=topM(side,i-1)&&x>=left(side)-4&&x<=right(side)+4){
                for(int h=0;h<2;h++)if(v.a.allows(h)){
                    auto w=v.a;w.choose(h);toss(side,i,x,y,h,w,ok);
                }
            }else ok(x,y,v.a);
        }
        if(src->z.empty()){
            cerr<<"no survivor d="<<day<<" x="<<want.x<<" y="<<want.y<<" kind="<<want.k
                <<" actual="<<want.vx<<','<<want.vy<<" clk="<<want.clock<<" kick="<<want.kick
                <<" lift="<<want.heat<<" tall="<<want.form<<" xhits="<<heatRows<<'/'<<dst->z.size()<<'\n';
            for(auto &v:dst->z)if(X(v.id)==want.x&&when(v.id)==want.east){
                print(v.id,v.a);cout<<" forms "<<int(v.a.i1)<<int(v.a.leg)<<" ptr "<<int(v.a.kick)
                <<':'<<int(v.a.ext[2])<<" lift "<<boostU(v.a)<<endl;
            }
            return 7;
        }
        cost+=src->z.size();follows+=bool(want.kick);
    }
    req(!want.read(f),"tail");
    phaseLimit=phaseFloor=clamp(day-8,0,30);drive();
    req(victory>=0,"goal");
    cout<<"accepted "<<cost<<' '<<rides<<' '<<follows<<' '<<writes<<endl;
}
~~~~~~

<a id="src-wsample-py"></a>
## wsample.py

[回到本节](README.md)

~~~~~~python
from wclock import *
def sampleW():
    prev=g.join(g.ROW[:12],enter_after_last=True)
    ms=g.ROW[12]
    z=g.runs([dict(inputs=prev+ms,stop_on_room=False,player=True,time=True,track=['ZipMover'])])[0]
    n=len(g.sim.expand(prev));out=[];trace=[]
    seen={}
    for i,d in enumerate(z['times'][n:],1):
        seen.setdefault(d//170000-1710,i)
    need(min(seen)==1 and max(seen)==87,'room duration')
    motor=[{f:[x,y]for f,x,y in z['tracked'][key]}for key in ['Celeste.ZipMover@8b#0','Celeste.ZipMover@8b#5']]
    all=g.runs([dict(inputs=prev+g.sim.compress(g.sim.expand(ms)[:seen[t]]),
            player=True,time=True,rows='last',stop_on_room=False) for t in range(27,87)])
    trip=motorsW()
    for t,w in enumerate(all,27):
        p=w['player'];f,x,y,v,h,k,r,_=w['frames'][-1]
        need(w['stop']=='done' and w['room']=='8b'and w['times'][-1]==(1710+t)*170000 and w['frames'][-1]==z['frames'][n+seen[t]-1],'position')
        yp=[]
        for a,first in enumerate([27,40]):
            i=min(30,max(0,t-first-7))
            tx,ty,_,_=trip[a][i]
            need(motor[a][f]==[tx+3000,ty-1936],['car',t,i,a,motor[a][f],ty])
            yp.append(ty)
        X,Y=p['Position']
        left=max(0,round(60*p['dashCooldownTimer']));clk=12-left
        c=p['climbHopSolidPosition'];timeout=round(60*p['forceMoveXTimer'])
        kick=max(0,timeout) if c[0]==3240 and p['forceMoveX']==0 else 0
        if t==65:need(kick==12,'follow')
        if t==72:need(h==-290 and kick,'power')
        vx=p['beforeDashSpeed'][0] if k=='Dash'and clk==0 else v
        e=max(0,t-39);rx,ry=p['movementCounter']
        hl=math.floor(60*min(130,-p['lastLiftSpeed'][1]))if p['liftSpeedTimer']>0 else 0
        tall=int(not p['wasDucking'])
        row=[t-27,X-3000,Y+1936,['Normal','Climb','Dash'].index(k),r,clk,kick,e,hl,tall,
            vx*6,-h*60,3600*rx,-3600*ry]
        out.append(' '.join(map(str,row)));trace.append([t,f,*row[1:],*yp])
    return dict(sim=sh(g.EXE),start=sh(g.START),word=bytesL(json.dumps(prev+ms)),trace=trace),'\n'.join(out)+'\n'
def pilotW(maker=stageW,review=False,level=1):
    a,mov=sampleW()
    s=maker(review,level).split('int main(')[0]+inc('wsample.cc')
    with tempfile.TemporaryDirectory(dir=WT)as d:
        t=Path(d);f=t/'geo';u=t/'test';f.write_bytes(sceneW().encode());u.write_bytes(mov.encode())
        try:
            prog=chan.hall.compile(t,s)
            res=wsl(prog,f,u,WT/'earlyQ.rider',timeout=96)
        except(subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            p=WT/('pilot-'+str(time.time_ns())+'.log')
            p.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(p.name,str(ex.stderr)[:490],str(ex.stdout)[:259]);raise
    a.update(program=bytesL(s),result=res.strip())
    print(a['result']);return a
if __name__=='__main__':pilotW()
~~~~~~

<a id="src-wsettle-cc"></a>
## wsettle.cc

[回到本节](README.md)

~~~~~~cpp
int gauge[10],firstDay;
int future[125][65];
void census(int k,int v){gauge[k]=max(gauge[k],v);}
int drift(int k,int from,int n){
    return topM(k,from)-topM(k,min(from+min(13,n),30));
}
// Upper account from a future last influence, including an overwrite of
// a current pointer by a different one. Does not impose prior reachability.
void allowance(){
    for(int t=0;t<=stopAt;t++)for(int age=0;age<=stopAt+1;age++){
        int hi=0;
        for(int j=t+1;j<=stopAt;j++){
            int a=clamp(j-8,0,30),b=agePhase((age?age:0)+j-t);
            int g=1936-min(topM(0,a),topM(1,b));
            int r=stopAt-j+1;
            int f=drift(0,max(a-1,0),r);
            if(age)f=max(f,drift(1,max(b-1,0),r));
            else f=max(f,topM(1,0)-topM(1,agePhase(j-t+min(12,r-1))));
            hi=max(hi,g+1+5+f+5*r);
        }
        future[t][age]=hi;
    }
}
bool offer(int y,int q,Sky a){
    if(future[day][bAge]>=1899)return true;
    int r=stopAt-day,i=a.ext[2],j=indexM(i);
    int n=min<int>(r,a.kick&15);
    int bonus=n?drift(i,j,n):0;
    if(i&&!bAge&&n)bonus=3*n;
    int v=max({a.i2?a.source:0,(a.jump||a.high||a.half)?a.lease:0,0});
    // Omit no heat: the current speed, a reserved warm jump and a
    // subsequent rise from the latest nonzero lift are all eligible.
    int upper=max(160*YS+v*YS+1,int(a.u));
    int tick=max(4001,min(5000,(upper*2000+3599)/3600-3998));
    (void)q;
    return (1937-y+bonus)*1000+tick*r>=1899000;
}
void early(int x,int y,int q,Sky a){
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
    ++trans[3];
}
void purchase(int x,int y,int q,Sky a){
    if(!offer(y,q,a)){trans[4]++;return;}
    dst->put(address(x,y,q,a,0),a,parent);trans[2]++;
}
void settle(int x,int y,int q,Sky a){
    if(y>227||x<20)return;
    req(x<=332&&y>=24,"sealed");
    auto &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    if(y<=37){early(x,y,q,a);return;}
    census(0,x);census(1,227-y);
    if(!bAge&&x>=236&&x<=292&&y>=184&&y<=210){
        census(2,x);
        lightB(1);purchase(x,y,q,a);lightB(0);
    }
    if(bAge)census(3,bAge);
    if(x>=268)census(4,227-y);
    if(x>=268&&a.charged)census(5,227-y);
    if(x>=148)census(6,227-y);
    if(x>=236)census(7,227-y);
    if(x>=236)census(8,max(int(a.r),int(a.wr[0])));
    census(9,a.u);
    purchase(x,y,q,a);
}
~~~~~~

<a id="src-wspike-py"></a>
## wspike.py

[回到本节](README.md)

~~~~~~python
from wsail import *
def shieldW(s):
    return chan.inject(s,'a.can5[k]=true;', '''bool clipped=(k==0&&x-5>=261&&x-5<=270&&y>=73&&y<=133)
                         ||(k==1&&x+5>=290&&x+5<=299&&y>=81&&y<=133);
                    if(u<=3||!clipped)a.can5[k]=true;''')
def thornW(*a):
    n,m,s,ter=iceW(*a)
    return n,m,shieldW(s),ter
if __name__=='__main__':
    for arg in sys.argv[1:]:multiW(arg,thornW)
~~~~~~

<a id="src-wtoll-py"></a>
## wtoll.py

[回到本节](README.md)

~~~~~~python
from wbase import *
def addW(t=72):
    # Two last tolls are amortized against a single, uniquely matched
    # earlier active price of one. This use ends at the first 9.
    items=[('@ 7 8 8b 9','bandFinal',t),
           ('6c 7 8 8b 9','washFinal',59),
           ('@ 7z 8z 8zb 8 8b 9','iceRed',43),
           ('@ 7 8 7a 8 8b 9','otherSouth',35),
           ('@ 7 8 9z 8 8b 9','otherNorth',35),
           ('8z 8zb 7','farLower',6),
           ('8z 8zb 9z','farHigher',6),
           ('8z 8zb 8','farMain',6),
           ('6c 7 8 8zb 8 8b 9','iceRock',43),
           ('@ 7 8 8zb 8 8b 9','iceDoor',43),
           ('@ 7 8 7 8 8b 9','iceSeven',43)]
    return [(tuple(a.split()),k,v)for a,k,v in items]
def rollW(t=72):
    b,p=graphW()
    need(json.loads(json.dumps(b.duel(p)['proof']))==cert('quarry6')['dfa']['proof'],'monitor')
    rules=addW(t);dfa=b.duel(p+rules)
    bill=dfa['proof']
    a=[]
    for s,k,n in rules:
        v=b.price(s,p+rules,{})
        if k in ('otherNorth','otherSouth'):
            h=[b.price(s[:i+1],p+rules,{}) for i in range(len(s)-3,len(s))]
            need([x[1]for x in h]==[1,17 if k=='otherSouth'else 1,35],'reserve')
            a.append([k,h])
        need(v[1]==n,'activation')
    def test(s):
        g=b.build(p+s);q=b.menu(g)
        return q[0][0:2]
    comp=dict(directOnly=test(rules[:1]),restOnly=test(rules[1:]),
        isolated={k:test([r for r in rules if r[1]!=k]) for s,k,c in rules})
    return dict(dfa=dfa,branches=a,ablation=comp)
if __name__=='__main__':
    z=rollW()
    b=z['dfa']['proof']
    print(b['result'],b['stats'],b['term'])
    print(z['branches'],z['ablation'])
~~~~~~
