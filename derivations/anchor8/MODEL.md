# anchor8 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Anchor.lean](Anchor.lean)

- [abacus8.py](#src-abacus8-py)
- [All.lean](#src-all-lean)
- [anchor_ctrl.py](#src-anchor-ctrl-py)
- [anchor_gate.py](#src-anchor-gate-py)
- [anchor_ports.py](#src-anchor-ports-py)
- [anchor_seal.py](#src-anchor-seal-py)
- [anchors_track.py](#src-anchors-track-py)
- [Basis.lean](#src-basis-lean)
- [Fixed.lean](#src-fixed-lean)
- [in8.audit.cpp](#src-in8-audit-cpp)
- [out8.audit.cpp](#src-out8-audit-cpp)
- [pivot8.py](#src-pivot8-py)
- [rail_bill.py](#src-rail-bill-py)
- [receiver8.py](#src-receiver8-py)
- [shore8.py](#src-shore8-py)
- [skiff8.py](#src-skiff8-py)
- [skiff_probe.py](#src-skiff-probe-py)
- [stamp8.py](#src-stamp8-py)
- [tide_check.inc](#src-tide-check-inc)
- [tide_pool.py](#src-tide-pool-py)
- [tide_queue.inc](#src-tide-queue-inc)
- [tide_read.inc](#src-tide-read-inc)
- [tide_run.inc](#src-tide-run-inc)
- [verify_anchor.py](#src-verify-anchor-py)
- [wakes.py](#src-wakes-py)
- [ward8.py](#src-ward8-py)
- [west8.py](#src-west8-py)

<a id="src-abacus8-py"></a>
## abacus8.py

[回到本节](README.md)

~~~~~~python
from stamp8 import *
def lean8(write,r,d):
    s=(GL/'Reduct.lean').read_text(encoding='utf8')
    a=s[:s.index('-- A local schedule')].replace('namespace Gallery','namespace Anchor')
    a+=(AN/'Fixed.lean').read_text(encoding='utf8')
    rows=[]
    for j,uv,b,v,n,h,g,y in r['direct']:
        _,x,p,_=map(max,zip(*uv))
        rows.append([x,5*int(x>1797),p,g,y])
    for j,x,g,y in r['void']:rows.append([x,10,0,g,y])
    a+='def bounds : List Row := [\n'+',\n'.join('('+','.join(map(str,v))+')'for v in rows)+']\n'
    a+='theorem transfers : bounds.all ok = true := by decide\n'
    f=AN/'Basis.lean'
    if write:f.write_bytes(a.encode())
    need(f.read_bytes()==a.encode(),'claims')
    return before.leangen(AN,'Anchor','Basis.lean',d,write)
if __name__=='__main__':print(len(lean8('write'in sys.argv,rails8(),invoice(afloat())['dfa']['proof'])))
~~~~~~

<a id="src-all-lean"></a>
## All.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Anchor
abbrev Edge := Nat × Nat × Nat
inductive Walk (es : List Edge) : Nat → Nat → Prop where
  | start : Walk es 0 0
  | snoc {i j c t u : Nat} (pre : Walk es i t) (edge : (i,j,c) ∈ es) (pay : t+c ≤ u) :
      Walk es j u
def Good (h : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (h e.2.1 ≤ h e.1+e.2.2)
theorem bound (h : Nat → Nat) (es : List Edge) (z : h 0 = 0) (ok : Good h es = true)
    {i t : Nat} (w : Walk es i t) : h i ≤ t := by
  unfold Good at ok
  induction w with
  | start => exact Nat.le_of_eq z
  | @snoc i j c t u _ edge pay prev =>
    have q : h j ≤ h i + c := of_decide_eq_true (List.all_eq_true.mp ok (i,j,c) edge)
    omega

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

-- A held low mover must have advertised a side rider (or a top rider).
theorem latency (r a p : Nat) (hit : 18 ≤ r) (arm : r+8 ≤ a) (climb : r+6 ≤ p) :
    26 ≤ a ∧ 24 ≤ p := by omega

theorem beforeRail (r a p : Nat) (hit : 23 ≤ r) (arm : r+8 ≤ a) (climb : r+6 ≤ p) :
    31 ≤ a ∧ 29 ≤ p := by omega

theorem gripGap (g j t : Nat) (cut : g ≤ 1803000) (clocked : t ≤ j+25) :
    g+95870 < 1899000 ∧ t < j+26 := by omega

-- Every positive payout of a retained reference is a difference
-- between two samples of the same nondecreasing stroke.
theorem pathBudget (x y z u : Nat) (a : x ≤ y) (b : y ≤ z)
    (fund : z ≤ x+u) : y-x + (z-y) ≤ u := by omega

theorem nextContribution (n m high residual : Nat) (hi : high ≤ n) (hi' : residual ≤ m) :
    high+residual ≤ n+m := by omega

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000

abbrev Row := Nat × Nat × Nat × Nat × Nat
def ok (r : Row) : Bool :=
  let h := r.1
  let p := r.2.1
  let extra := r.2.2.1
  let grow := r.2.2.2.1
  let expected := r.2.2.2.2
  decide ((h+1+p+extra)*1000+grow = expected ∧ expected < 1899000)

theorem eachPrice {rs : List Row} (success : rs.all ok = true) {r : Row}
    (inside : r ∈ rs) {h d move : Nat} (height : h ≤ r.1+1+r.2.1)
    (memory : d ≤ r.2.2.1) (grant : move ≤ r.2.2.2.1) :
    (h+d)*1000+move < 1899000 := by
  have w := List.all_eq_true.mp success r inside
  unfold ok at w
  simp only [decide_eq_true_eq] at w
  omega
def bounds : List Row := [
(1760,0,8,129540,1898540),
(1760,0,9,126370,1896370),
(1760,0,11,122369,1894369),
(1760,0,12,118368,1891368),
(1761,0,14,114367,1890367),
(1761,0,15,120030,1897030),
(1762,0,17,116029,1896029),
(1762,0,18,112028,1893028),
(1763,0,20,108027,1892027),
(1764,0,21,104026,1890026),
(1765,0,22,100025,1888025),
(1766,0,23,96024,1886024),
(1768,0,25,93587,1887587),
(1769,0,25,94644,1889644),
(1771,0,27,94542,1893542),
(1772,0,27,94040,1894040),
(1774,0,29,93138,1897138),
(1776,0,29,90000,1896000),
(1778,0,30,85000,1894000),
(1780,0,31,80000,1892000),
(1782,0,32,75000,1890000),
(1784,0,33,70000,1888000),
(1786,0,34,65000,1886000),
(1788,0,34,60000,1883000),
(1791,0,34,55000,1881000),
(1793,0,34,50000,1878000),
(1796,0,34,45000,1876000),
(1798,5,34,40000,1878000),
(1801,5,34,35000,1876000),
(1803,5,34,30000,1873000),
(1806,5,34,25000,1871000),
(1808,5,34,20000,1868000),
(1808,5,34,15000,1863000),
(1808,5,34,10000,1858000),
(1808,5,34,5000,1853000),
(1761,10,0,114367,1886367),
(1761,10,0,110366,1882366),
(1762,10,0,106365,1879365),
(1762,10,0,102364,1875364),
(1763,10,0,99040,1873040),
(1764,10,0,95870,1870870),
(1765,10,0,92700,1868700),
(1766,10,0,89530,1866530),
(1768,10,0,86360,1865360),
(1769,10,0,83190,1863190),
(1771,10,0,79189,1861189),
(1772,10,0,75188,1858188),
(1774,10,0,71187,1856187),
(1776,10,0,67186,1854186),
(1778,10,0,63185,1852185),
(1780,10,0,59184,1850184),
(1782,10,0,55860,1848860),
(1784,10,0,52690,1847690),
(1786,10,0,49520,1846520),
(1788,10,0,46350,1845350),
(1791,10,0,43180,1845180),
(1793,10,0,40010,1844010),
(1796,10,0,36009,1843009),
(1798,10,0,32008,1841008),
(1801,10,0,28007,1840007),
(1803,10,0,24006,1838006),
(1806,10,0,20005,1837005),
(1808,10,0,16004,1835004),
(1808,10,0,12003,1831003),
(1808,10,0,8002,1827002),
(1808,10,0,4001,1823001)]
theorem transfers : bounds.all ok = true := by decide

def edges : List Edge :=
[(0,1,221),
(0,2,262),
(0,3,301),
(0,4,291),
(1,1,0),
(1,5,37),
(2,1,0),
(2,6,41),
(2,7,41),
(2,8,740),
(2,9,41),
(2,10,41),
(3,1,0),
(3,11,41),
(3,12,122),
(4,1,0),
(4,13,41),
(4,14,41),
(4,15,70),
(4,16,41),
(5,1,0),
(5,17,37),
(6,1,0),
(6,18,37),
(6,19,37),
(6,13,37),
(7,1,0),
(7,13,41),
(7,20,55),
(7,21,48),
(8,1,0),
(8,13,41),
(8,22,41),
(8,23,60),
(8,16,41),
(9,1,0),
(9,17,37),
(9,24,37),
(9,25,37),
(9,26,37),
(9,27,37),
(9,13,37),
(9,28,37),
(9,29,37),
(9,16,37),
(10,1,0),
(10,6,37),
(10,13,37),
(10,22,737),
(10,30,737),
(10,9,37),
(10,31,37),
(11,1,0),
(11,13,41),
(11,32,41),
(11,21,41),
(12,1,0),
(12,33,41),
(12,34,61),
(12,35,109),
(12,36,64),
(12,37,64),
(13,1,0),
(13,6,41),
(13,38,41),
(13,8,41),
(13,9,41),
(13,16,41),
(14,1,0),
(14,13,41),
(14,39,43),
(14,21,41),
(15,1,0),
(15,13,41),
(15,22,41),
(15,40,41),
(15,41,96),
(16,1,0),
(16,6,37),
(16,13,37),
(16,22,37),
(16,30,37),
(16,9,37),
(16,31,37),
(17,1,0),
(17,5,37),
(17,25,37),
(18,1,0),
(18,26,37),
(19,1,0),
(19,26,37),
(19,18,37),
(19,6,37),
(19,28,37),
(19,29,37),
(20,1,0),
(20,22,41),
(20,42,109),
(21,1,0),
(21,13,41),
(21,22,41),
(21,43,63),
(21,16,41),
(22,1,0),
(22,13,41),
(22,44,41),
(22,21,41),
(23,1,0),
(23,13,41),
(23,22,41),
(23,40,41),
(23,45,84),
(24,1,0),
(24,25,37),
(24,26,37),
(25,1,0),
(25,17,37),
(25,24,37),
(26,1,0),
(26,24,37),
(26,25,37),
(26,18,37),
(26,27,37),
(26,19,37),
(27,1,0),
(27,17,37),
(27,24,37),
(27,25,37),
(27,26,37),
(28,1,0),
(28,24,37),
(28,25,37),
(28,26,37),
(28,27,37),
(28,19,37),
(28,29,37),
(28,9,37),
(29,1,0),
(29,17,37),
(29,24,37),
(29,25,37),
(29,27,37),
(29,19,37),
(29,6,37),
(29,13,37),
(29,28,37),
(29,9,37),
(30,1,0),
(30,13,41),
(30,22,41),
(30,46,51),
(30,16,41),
(31,1,0),
(31,24,37),
(31,25,37),
(31,26,37),
(31,18,37),
(31,27,37),
(31,19,37),
(31,6,37),
(31,28,37),
(31,29,37),
(31,9,37),
(31,16,37),
(32,1,0),
(32,22,41),
(32,47,76),
(33,1,0),
(33,22,41),
(33,48,41),
(34,1,0),
(34,49,41),
(34,50,41),
(35,1,0),
(35,34,41),
(35,51,41),
(35,36,41),
(35,52,99),
(35,37,41),
(36,1,0),
(36,22,41),
(36,49,41),
(36,51,41),
(36,53,41),
(36,37,41),
(37,1,0),
(37,49,41),
(37,34,41),
(37,51,41),
(37,36,41),
(38,1,0),
(38,13,41),
(38,44,55),
(38,21,48),
(39,1,0),
(39,22,41),
(39,54,76),
(40,1,0),
(40,13,41),
(40,22,41),
(40,55,41),
(40,16,41),
(41,1,0),
(41,22,41),
(41,49,41),
(41,56,55),
(41,53,41),
(41,37,41),
(42,1,0),
(42,49,41),
(42,34,41),
(42,57,96),
(42,36,41),
(42,37,41),
(43,1,0),
(43,13,41),
(43,22,41),
(43,40,41),
(43,45,84),
(44,1,0),
(44,22,41),
(44,58,76),
(45,1,0),
(45,22,41),
(45,49,41),
(45,59,55),
(45,53,41),
(45,37,41),
(46,1,0),
(46,13,41),
(46,22,41),
(46,40,41),
(46,45,61),
(47,1,0),
(47,49,41),
(47,34,41),
(47,60,82),
(47,36,41),
(47,37,41),
(48,1,0),
(48,49,41),
(48,34,41),
(48,61,68),
(48,36,41),
(48,37,41),
(49,1,0),
(49,22,41),
(49,51,41),
(50,1,0),
(50,49,41),
(50,34,41),
(50,61,43),
(50,36,41),
(50,37,41),
(51,1,0),
(51,49,41),
(51,34,41),
(51,61,41),
(51,36,41),
(51,37,41),
(53,1,0),
(53,13,41),
(53,22,41),
(53,40,41),
(53,36,41),
(54,1,0),
(54,49,41),
(54,34,41),
(54,62,82),
(54,36,41),
(54,37,41),
(55,1,0),
(55,13,41),
(55,22,41),
(55,40,41),
(55,45,41),
(56,1,0),
(56,49,41),
(56,34,41),
(56,63,50),
(56,36,41),
(56,37,41),
(57,1,0),
(57,34,41),
(57,51,41),
(57,36,41),
(57,64,83),
(57,37,41),
(58,1,0),
(58,49,41),
(58,34,41),
(58,65,82),
(58,36,41),
(58,37,41),
(59,1,0),
(59,49,41),
(59,34,41),
(59,63,49),
(59,36,41),
(59,37,41),
(60,1,0),
(60,34,41),
(60,51,41),
(60,36,41),
(60,64,99),
(60,37,41),
(61,1,0),
(61,34,41),
(61,51,41),
(61,36,41),
(61,64,63),
(61,37,41),
(62,1,0),
(62,34,41),
(62,51,41),
(62,36,41),
(62,64,99),
(62,37,41),
(63,1,0),
(63,34,41),
(63,51,41),
(63,36,41),
(63,64,69),
(63,37,41),
(65,1,0),
(65,34,41),
(65,51,41),
(65,36,41),
(65,64,83),
(65,37,41)]
def money : Nat → Nat
  | 0 => 0
  | 1 => 221
  | 2 => 262
  | 3 => 301
  | 4 => 291
  | 5 => 258
  | 6 => 303
  | 7 => 303
  | 8 => 373
  | 9 => 303
  | 10 => 303
  | 11 => 342
  | 12 => 423
  | 13 => 332
  | 14 => 332
  | 15 => 361
  | 16 => 332
  | 17 => 295
  | 18 => 340
  | 19 => 340
  | 20 => 358
  | 21 => 351
  | 22 => 369
  | 23 => 433
  | 24 => 340
  | 25 => 332
  | 26 => 340
  | 27 => 340
  | 28 => 340
  | 29 => 340
  | 30 => 369
  | 31 => 340
  | 32 => 383
  | 33 => 464
  | 34 => 484
  | 35 => 532
  | 36 => 487
  | 37 => 487
  | 38 => 373
  | 39 => 375
  | 40 => 402
  | 41 => 457
  | 42 => 467
  | 43 => 414
  | 44 => 410
  | 45 => 481
  | 46 => 420
  | 47 => 459
  | 48 => 505
  | 49 => 492
  | 50 => 525
  | 51 => 528
  | 52 => 631
  | 53 => 498
  | 54 => 451
  | 55 => 443
  | 56 => 512
  | 57 => 563
  | 58 => 486
  | 59 => 536
  | 60 => 541
  | 61 => 568
  | 62 => 533
  | 63 => 562
  | 64 => 631
  | 65 => 568
  | _ => 0

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
theorem valid : Good money edges = true := by decide

theorem at52 (t : Nat) (w : Walk edges 52 t) : 631 ≤ t := by
  exact bound money edges rfl valid w

theorem at64 (t : Nat) (w : Walk edges 64 t) : 631 ≤ t := by
  exact bound money edges rfl valid w
~~~~~~

<a id="src-anchor-ctrl-py"></a>
## anchor_ctrl.py

[回到本节](README.md)

~~~~~~python
"""Recurrent apertures. Synthesize once with a work list, prove closure without using the list."""
from pathlib import Path
import sys
sys.setrecursionlimit(max(sys.getrecursionlimit(),4000))
AN=Path(__file__).resolve().parent
sys.path.insert(0,str(AN.parent/'ridge6c'))
from stage import *
import stage as sw
def cornergrid(tag=None):return tile(2840,1888)
def cornerbody(start=1778,top=1783,mode=67):
    a=su.contour()
    a=between(a,'inline int boardAt(','inline bool lip(','''inline int boardAt(int x,int){
    return x>=61&&x<=75?96:310;
}
''')
    a=between(a,'    if(y>=240||x<20)','    Meta &m=at(x,y);',f'''    if(y>{1888-start}||x<52)return;
    // A real camera starts on reaching 9z; if in doubt allow the top cells.
    if(y<33)return;
''')
    a=between(a,'    if(x>=99)census','    trans[2]++;')
    a=su.overlay(a,[
       ('for(int x=44;x<=92;x++)for(int y=125;y<=129;y++){',f'''for(int x=52;x<=164;x++)for(int y={1888-top};y<={1888-start};y++){{
        if(rock(x,y))continue;'''),
       ('if(x<14)return;','if(x<47)return;'),
       ('if(b<12)continue;','if(b<46)continue;'),
       ('b.vy(170*YS);','b.u=170*YS;b.d=0;'),
       ('for(int n:{105*YS,160*YS,3150,120*YS})','for(int n:{105*YS,160*YS,3150,185*YS})'),
       ('a.high=14;a.kick=9;','a.high=14;a.kick=11;')])
    a=a.replace('405','173').replace('min({404','min({172')
    return Scheme('corner',0,mode,a)
def bridge(s):
    a=s.source
    a=between(a,'void early(int x,int y,int q,Sky a){','void census(','''static long long exits;
int leftTop=0,low=999,speed[10]{},loan[10]{},unspent[10]{},peak[10]{};
void early(int x,int y,int q,Sky a){
    exits++;
    leftTop=max(leftTop,x);
    low=min(low,1888-y);
    speed[q]=max(speed[q],int(a.r));
    loan[q]=max(loan[q],int(a.wr[0]));
    if(a.mark||q==S||q==F)unspent[q]=max(unspent[q],int(a.r));
    peak[q]=max(peak[q],1888-y);
}
''')
    return a
def main_cpp(sc,engine):
    s=bridge(sc)
    # Supply the exact high absorption predicate; strip day-graph I/O.
    s=between(s,'struct Lists{','constexpr int levelId=',engine[0])
    s=s.replace('void terminal(){hit(~0u);}','')
    s=s.replace('    if(false){\n        terminal();','    if(false){\n        req(false,"dead terminal");')
    s=s.replace('    if(!permitted(x,y,q,a))return;','')
    s=between(s,'void drive(){','constexpr char entryType')
    s=s[:s.index('#ifndef PROFILE')]+engine[1]
    return s
def compileQ(s,grid,args,limit=340,prefix='activity',output=AN,flags=()):
    with tempfile.TemporaryDirectory(dir=output)as t:
        d=Path(t)
        f=d/'map';f.write_bytes(grid.encode())
        a=time.monotonic()
        try:r=wsl(chan.hall.compile(d,s,flags),f,*args,timeout=limit)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            bad=output/(prefix+'-'+str(time.time_ns())+'.log')
            bad.write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print(bad.name,str(err.stderr)[:650],str(err.stdout)[-300:]);raise
        print(prefix,round(time.monotonic()-a,2),r[-462:],flush=True)
        return r
~~~~~~

<a id="src-anchor-gate-py"></a>
## anchor_gate.py

[回到本节](README.md)

~~~~~~python
from wakes import *
def wedge(n=1755,w=5,m=67):
    c=slope(n,w,m)
    return Scheme(c.tag,0,m,chan.inject(c.source,'else if((mode&64)&&d&&','else if((mode&64)&&abs(d)>6&&'))
def slope(n=1755,w=5,m=67):
    c=cornerbody(n,n+w-1,m)
    s=su.clip(c.source).replace('day>4&&','')
    return Scheme(c.tag,c.ticks,c.mode,s)
if __name__=='__main__':watch('wake1',slope(),32)
~~~~~~

<a id="src-anchor-ports-py"></a>
## anchor_ports.py

[回到本节](README.md)

~~~~~~python
"""Arrival cap in 8b. Don't mistake the first horizontal pixel for the transition."""
from ward8 import *
def open8(z):
    s=z.source
    old='if(x>=173){early(x,y,q,a);return;}'
    need(s.count(old)==2,'different body')
    s=s.replace(old,'req(x<=192,"horizontal range");')
    s=su.overlay(s,[
      ('if(x>=173){early(x,f,q,a);return;}','req(x<=172,"pre");'),
      ('if(x+hi>=173&&p.edge[h0][1]>=173)early(173,y,q,a);','req(min(x+hi,p.edge[h0][1])<=192,"main");'),
      ('min({172,x+hi,p.edge[h0][1]})','min({192,x+hi,p.edge[h0][1]})'),
      ('if(b>=173){early(173,y,q,a);continue;}','req(b<=192,"crash");'),
      ('    if(false){','    if(x>=173){early(x,y,q,a);return;}\n    if(false){')])
    return Scheme('sill',0,z.mode,s)
def top8(n=8,trim=1,mode=67):return open8(slope8(n,trim,mode))
if __name__=='__main__':craft(sys.argv[1],top8(),700,save='save'in sys.argv[2:])
~~~~~~

<a id="src-anchor-seal-py"></a>
## anchor_seal.py

[回到本节](README.md)

~~~~~~python
from anchor_ports import *
import gzip,shutil
def reread(sc):
    s=main_cpp(sc,pair('tide_check','tide_read'))
    s=chan.inject(s,'static long long exits;', '''static long long exits;
vector<array<char,56>> receipts;
''')
    s=chan.inject(s,'    exits++;','''    exits++;
    K k=address(x,y,q,a,0);
    array<char,56> u{};
    auto first=bit_cast<array<char,8>>(k);
    auto tail=bit_cast<array<char,48>>(a);
    copy(first.begin(),first.end(),u.begin());copy(tail.begin(),tail.end(),u.begin()+8);
    receipts.push_back(u);
''')
    return s
def review(sc,grid=cornergrid,key='first8',write=False,san=False,folder=AN):
    f=folder/(key+'.table');m=folder/(key+'.clean')
    with tempfile.TemporaryDirectory(dir=folder)as tmp:
        cache=Path(tmp);r=cache/'result.bin'
        if not f.is_file():
            inp=cache/'data.bin'
            with gzip.open(folder/(key+'.gz'))as h,open(inp,'wb')as g0:shutil.copyfileobj(h,g0)
        else:inp=f
        code=reread(sc)
        opt=('-O2','-fsanitize=undefined','-fno-sanitize-recover=all')if san else ()
        receipt=compileQ(code,grid(sc.tag),[str(sc.mode),inp,r],400,key+'-check',folder,opt)
        if write:
            if not m.is_file():r.rename(m)
            if not (folder/(key+'.read')).is_file():(folder/(key+'.read')).write_bytes(receipt.encode())
        need(not r.is_file()or sh(r)==sh(m),'receipts')
        need((folder/(key+'.read')).read_text(encoding='ascii')==receipt,'line')
        return dict(check=sh(folder/(key+'.read')),raw=sh(inp),end=sh(m))
def pack(key='first8',folder=AN):
    f=folder/(key+'.table');z=folder/(key+'.gz')
    need(not z.exists(),'archive')
    with open(f,'rb')as src,gzip.GzipFile(z,'wb',compresslevel=4,mtime=0)as t:shutil.copyfileobj(src,t)
    with gzip.open(z)as src:
        k=hashlib.file_digest(src,'sha256').hexdigest()
    need(k==sh(f),'archive intact')
    return sh(z)
if __name__=='__main__':print(review(top8(),write='make'in sys.argv,san='san'in sys.argv))
~~~~~~

<a id="src-anchors-track-py"></a>
## anchors_track.py

[回到本节](README.md)

~~~~~~python
"""Explanation, never evidence of exclusion. Follow large r/w potential through each join."""
from anchor_gate import *
def diagnose(sc,threshold=8000,where=0):
    h,j=pair()
    h=h.replace('Sky a; };','Sky a; unsigned log[5]{}; };')
    h=chan.inject(h,'struct Tank{','''struct Atom{unsigned prev;uint16_t col,row;int v;uint32_t misc;};
vector<Atom> story2(1); Item* previous=nullptr;int leg=-1;long long day2=0;
void tick(Item& z,K k,const Sky&a){
    if(!previous)return;
    auto &p=*previous;
    int x=X(k),y=Y(k);
    auto add=[&](int i,int v,int src){
        if(v<=2000){z.log[i]=0;return;}
        unsigned id=story2.size();
        req(id<125000000,"story");
        uint32_t flags=(((day2*3+leg)*16+phase(k))*5+i)*4+int(bool(a.mark))*2+int(a.charged);
        story2.push_back({src>=5?0:p.log[src],uint16_t(x),uint16_t(y),v,flags});z.log[i]=id;
    };
    if(a.r>z.a.r){
        bool grabbed=p.a.wr[0]>p.a.r&&leg==0;
        add(0,a.r,grabbed);
    }
    for(int i=0;i<4;i++)if(a.wr[i]>z.a.wr[i]){
        int s=i+1+(leg==0);
        if(leg==1&&a.wr[i]>p.a.wr[i])s=0;
        add(i+1,a.wr[i],s);
    }
}
void tell(unsigned k){
    int n=0;
    while(k){
        auto t=story2[k];
        uint32_t u=t.misc/4;
        int i=u%5;u/=5;
        cout<<"trail "<<u/48<<" "<<(u/16)%3<<" "<<u%16<<" "<<i<<" "<<(t.misc%4)<<" "<<t.col<<" "<<t.row<<" "<<t.v<<endl;
        k=t.prev;req(++n<5000,"circuit");
    }
    exit(0);
}
struct Tank{''')
    h=chan.inject(h,'                b.a.join(a);b.visits++;','                tick(b,key,a);b.a.join(a);b.visits++;')
    h=chan.inject(h,'        z.push_back({key,0,true,a});','        z.push_back({key,0,true,Sky{}});tick(z.back(),key,a);z.back().a=a;')
    j=chan.inject(j,'        auto &b=t.z[i];b.pending=false;', '''        auto &b=t.z[i];b.pending=false;
        leg=k;previous=&b;''')
    j=chan.inject(j,'        size_t n=t.schedule.size();','        day2=d;size_t n=t.schedule.size();')
    s=main_cpp(sc,(h,j))
    s=chan.inject(s,'    exits++;',f'''    if(a.r>{threshold}&&y<={where or 120}&&previous)tell(previous->log[0]);
    exits++;''')
    return s
def example(k,n=100,threshold=8000,sc=None):
    f=AN/(k+'.log')
    need(not f.exists(),'fresh')
    if sc is None:sc=wedge()
    s=diagnose(sc,threshold)
    r=compileQ(s,cornergrid(),[str(sc.mode),str(n),'-'],220,k)
    f.write_text(r,encoding='ascii')
if __name__=='__main__':example('trail1')
~~~~~~

<a id="src-basis-lean"></a>
## Basis.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Anchor
abbrev Edge := Nat × Nat × Nat
inductive Walk (es : List Edge) : Nat → Nat → Prop where
  | start : Walk es 0 0
  | snoc {i j c t u : Nat} (pre : Walk es i t) (edge : (i,j,c) ∈ es) (pay : t+c ≤ u) :
      Walk es j u
def Good (h : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (h e.2.1 ≤ h e.1+e.2.2)
theorem bound (h : Nat → Nat) (es : List Edge) (z : h 0 = 0) (ok : Good h es = true)
    {i t : Nat} (w : Walk es i t) : h i ≤ t := by
  unfold Good at ok
  induction w with
  | start => exact Nat.le_of_eq z
  | @snoc i j c t u _ edge pay prev =>
    have q : h j ≤ h i + c := of_decide_eq_true (List.all_eq_true.mp ok (i,j,c) edge)
    omega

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

-- A held low mover must have advertised a side rider (or a top rider).
theorem latency (r a p : Nat) (hit : 18 ≤ r) (arm : r+8 ≤ a) (climb : r+6 ≤ p) :
    26 ≤ a ∧ 24 ≤ p := by omega

theorem beforeRail (r a p : Nat) (hit : 23 ≤ r) (arm : r+8 ≤ a) (climb : r+6 ≤ p) :
    31 ≤ a ∧ 29 ≤ p := by omega

theorem gripGap (g j t : Nat) (cut : g ≤ 1803000) (clocked : t ≤ j+25) :
    g+95870 < 1899000 ∧ t < j+26 := by omega

-- Every positive payout of a retained reference is a difference
-- between two samples of the same nondecreasing stroke.
theorem pathBudget (x y z u : Nat) (a : x ≤ y) (b : y ≤ z)
    (fund : z ≤ x+u) : y-x + (z-y) ≤ u := by omega

theorem nextContribution (n m high residual : Nat) (hi : high ≤ n) (hi' : residual ≤ m) :
    high+residual ≤ n+m := by omega

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000

abbrev Row := Nat × Nat × Nat × Nat × Nat
def ok (r : Row) : Bool :=
  let h := r.1
  let p := r.2.1
  let extra := r.2.2.1
  let grow := r.2.2.2.1
  let expected := r.2.2.2.2
  decide ((h+1+p+extra)*1000+grow = expected ∧ expected < 1899000)

theorem eachPrice {rs : List Row} (success : rs.all ok = true) {r : Row}
    (inside : r ∈ rs) {h d move : Nat} (height : h ≤ r.1+1+r.2.1)
    (memory : d ≤ r.2.2.1) (grant : move ≤ r.2.2.2.1) :
    (h+d)*1000+move < 1899000 := by
  have w := List.all_eq_true.mp success r inside
  unfold ok at w
  simp only [decide_eq_true_eq] at w
  omega
def bounds : List Row := [
(1760,0,8,129540,1898540),
(1760,0,9,126370,1896370),
(1760,0,11,122369,1894369),
(1760,0,12,118368,1891368),
(1761,0,14,114367,1890367),
(1761,0,15,120030,1897030),
(1762,0,17,116029,1896029),
(1762,0,18,112028,1893028),
(1763,0,20,108027,1892027),
(1764,0,21,104026,1890026),
(1765,0,22,100025,1888025),
(1766,0,23,96024,1886024),
(1768,0,25,93587,1887587),
(1769,0,25,94644,1889644),
(1771,0,27,94542,1893542),
(1772,0,27,94040,1894040),
(1774,0,29,93138,1897138),
(1776,0,29,90000,1896000),
(1778,0,30,85000,1894000),
(1780,0,31,80000,1892000),
(1782,0,32,75000,1890000),
(1784,0,33,70000,1888000),
(1786,0,34,65000,1886000),
(1788,0,34,60000,1883000),
(1791,0,34,55000,1881000),
(1793,0,34,50000,1878000),
(1796,0,34,45000,1876000),
(1798,5,34,40000,1878000),
(1801,5,34,35000,1876000),
(1803,5,34,30000,1873000),
(1806,5,34,25000,1871000),
(1808,5,34,20000,1868000),
(1808,5,34,15000,1863000),
(1808,5,34,10000,1858000),
(1808,5,34,5000,1853000),
(1761,10,0,114367,1886367),
(1761,10,0,110366,1882366),
(1762,10,0,106365,1879365),
(1762,10,0,102364,1875364),
(1763,10,0,99040,1873040),
(1764,10,0,95870,1870870),
(1765,10,0,92700,1868700),
(1766,10,0,89530,1866530),
(1768,10,0,86360,1865360),
(1769,10,0,83190,1863190),
(1771,10,0,79189,1861189),
(1772,10,0,75188,1858188),
(1774,10,0,71187,1856187),
(1776,10,0,67186,1854186),
(1778,10,0,63185,1852185),
(1780,10,0,59184,1850184),
(1782,10,0,55860,1848860),
(1784,10,0,52690,1847690),
(1786,10,0,49520,1846520),
(1788,10,0,46350,1845350),
(1791,10,0,43180,1845180),
(1793,10,0,40010,1844010),
(1796,10,0,36009,1843009),
(1798,10,0,32008,1841008),
(1801,10,0,28007,1840007),
(1803,10,0,24006,1838006),
(1806,10,0,20005,1837005),
(1808,10,0,16004,1835004),
(1808,10,0,12003,1831003),
(1808,10,0,8002,1827002),
(1808,10,0,4001,1823001)]
theorem transfers : bounds.all ok = true := by decide
~~~~~~

<a id="src-fixed-lean"></a>
## Fixed.lean

[回到本节](README.md)

~~~~~~lean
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

-- A held low mover must have advertised a side rider (or a top rider).
theorem latency (r a p : Nat) (hit : 18 ≤ r) (arm : r+8 ≤ a) (climb : r+6 ≤ p) :
    26 ≤ a ∧ 24 ≤ p := by omega

theorem beforeRail (r a p : Nat) (hit : 23 ≤ r) (arm : r+8 ≤ a) (climb : r+6 ≤ p) :
    31 ≤ a ∧ 29 ≤ p := by omega

theorem gripGap (g j t : Nat) (cut : g ≤ 1803000) (clocked : t ≤ j+25) :
    g+95870 < 1899000 ∧ t < j+26 := by omega

-- Every positive payout of a retained reference is a difference
-- between two samples of the same nondecreasing stroke.
theorem pathBudget (x y z u : Nat) (a : x ≤ y) (b : y ≤ z)
    (fund : z ≤ x+u) : y-x + (z-y) ≤ u := by omega

theorem nextContribution (n m high residual : Nat) (hi : high ≤ n) (hi' : residual ≤ m) :
    high+residual ≤ n+m := by omega

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000

abbrev Row := Nat × Nat × Nat × Nat × Nat
def ok (r : Row) : Bool :=
  let h := r.1
  let p := r.2.1
  let extra := r.2.2.1
  let grow := r.2.2.2.1
  let expected := r.2.2.2.2
  decide ((h+1+p+extra)*1000+grow = expected ∧ expected < 1899000)

theorem eachPrice {rs : List Row} (success : rs.all ok = true) {r : Row}
    (inside : r ∈ rs) {h d move : Nat} (height : h ≤ r.1+1+r.2.1)
    (memory : d ≤ r.2.2.1) (grant : move ≤ r.2.2.2.1) :
    (h+d)*1000+move < 1899000 := by
  have w := List.all_eq_true.mp success r inside
  unfold ok at w
  simp only [decide_eq_true_eq] at w
  omega
~~~~~~

<a id="src-in8-audit-cpp"></a>
## in8.audit.cpp

[回到本节](README.md)

~~~~~~cpp
// Iris, intrinsic array width is *not* the engine's discretisation.
// Controller operates on OUTER bounds. Columns are actual body positions.
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <smmintrin.h>
#include <memory>
#include <vector>
using namespace std;
void req(bool v,const char*m){if(!v){cerr<<m<<'\n';exit(4);}}
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=432, H=244, EV=5;
enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};
constexpr bool dash(int q){return q>=F;}
constexpr bool upward(int q){return q==U||q==B;}
constexpr bool belted(int q){return q==U||q==T;}
constexpr bool scuff(int q){return q==T||q==L;}
struct alignas(16) Sky{
    int16_t r,l,u,d,ax,bx,ay,by;
    int16_t wr[4],wl[4];
    uint8_t clk,grace,mark,attack,jump,half,high,refund,hop,ground,charged,leg,kick,extra,i1,i2;
    void vx(int n){r=n;l=-n;}
    void vy(int n){u=n;d=-n;}
    void zap(){for(int i=0;i<4;i++)wr[i]=wl[i]=0;}
    void nojump(){jump=half=high=0;kick&=128;}
    void ageJump(){if(jump)jump--;if(half)half--;if(high)high--;if(kick&127)kick--;}
    void tall(){leg=1;i1=0;}
    void shortOnly(){leg=0;i1=1;}
    void either(){leg=i1=1;}
    bool allows(int h)const{return h?leg:i1;}
    void choose(int h){if(h)tall();else shortOnly();}
    void fresh(int n){r=l=n;}
    void reverse(int n){r=max(int(r),n);l=max(int(l),n);}
    void freeX(){ax=bx=Q;}
    void freeY(){ay=by=Q;}
    void zeroX(){ax=bx=Q/2;}
    void zeroY(){ay=by=Q/2;}
    void save(int sign){
        int v=sign>0?r:l;
        auto a=sign>0?wr:wl;
        for(int i=0;i<4;i++)a[i]=max(v,int(a[i]));
    }
    void drop(int s){auto a=s>0?wr:wl;for(int i=0;i<4;i++)a[i]=0;}
    void join(const Sky&p){
        struct Triple{__m128i a,b,c;};
        auto v=bit_cast<Triple>(*this),w=bit_cast<Triple>(p);
        *this=bit_cast<Sky>(Triple{_mm_max_epi16(v.a,w.a),_mm_max_epi16(v.b,w.b),_mm_max_epu8(v.c,w.c)});
    }
    bool covers(const Sky &b)const{
        auto v=*this;v.join(b);
        return bit_cast<array<uint64_t,6>>(v)==bit_cast<array<uint64_t,6>>(*this);
    }
};
static_assert(sizeof(Sky)==48&&offsetof(Sky,clk)==32&&offsetof(Sky,wr)==16);
using K=uint64_t;
int mode,stopAt,day;
long long trans[5];
int cap(int n){return clamp(n,-HI+1,HI);}
struct XSlope{int16_t air,floor,quiet,plus,minus,ultra;};
XSlope xslope[2*HI+1];
static_assert(numeric_limits<float>::is_iec559&&numeric_limits<float>::digits==24);
void xcurve(){
    constexpr float dt=0.0166667f;
    static_assert(dt*268435456.0f==4473933.0f);
    auto c=[](float x){return int16_t(cap(int(ceil(double(x)*XS))));};
    for(int i=-HI;i<HI;i++){
        float v=float(i)/XS;
        if(double(v)*XS>i)v=nextafterf(v,-INFINITY);
        req(double(v)*XS<=i&&double(nextafterf(v,INFINITY))*XS>i,"grid");
        auto go=[&](float m){
            float up=(1000.f*m)*dt,brake=(400.f*m)*dt;
            return c(v>90?max(90.f,v-brake):min(90.f,v+up));
        };
        float u=(1000.f*.65f)*dt;
        xslope[i+HI]={go(.65f),go(1.f),c(v>0?max(0.f,v-u):min(0.f,v+u)),c(v+40.f),c(v-40.f),c(v*1.2f)};
    }
    xslope[2*HI]={HI,HI,HI,HI,HI,HI};
}
int add(int a,int b){return b>0?xslope[HI+a].plus:xslope[HI+a].minus;}
int mul(int n){return xslope[HI+n].ultra;}
int delta(int n){return n>=HI?W*Q+Q*2:10*n+1;}
int horiz(int v,int n){return cap(min(v,360*(n+1)+1));}
int digit(int n){return !!n;}
int cl(int n,int m){return min(n,m);}
const int NPH=0;
int inlet=0;
K address(int x,int y,int q,Sky a,int ph){
    K key=x+(K(y)<<9)+(K(q)<<17)+(K(a.charged)<<21);
    if(dash(q))key+=K(a.clk)<<22;
    else{
        key+=(K(a.u>0?min(15,(a.u+899)/900):0)<<22);
        key+=K(bool(a.grace))<<26;
        key+=K(bool(a.high))<<27;
    }
    key|=K(bool(a.mark))<<28;
    if(ph==1)key|=K(bool(a.ground))<<29;
    if((mode&1)||ph==1)key|=K(a.r<0?2:a.l<0?1:0)<<30;
    if(mode&2)key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<32;
    if(mode&4)key|=K(a.d<=0?0:min(7,(a.d-1)/1800+1))<<34;
    if(mode&8)key|=K(bool(a.jump||a.half))<<37;
    if(mode&16)key|=K(min(11,int(a.clk)))<<38;
    if(mode&32)key|=K(min(31,max(0,int(a.r)+149)/150))<<42;
    if(mode&128)key|=K(a.d>=0&&a.u>0)<<47;
    if(mode&256)key|=K(bool(a.attack))<<48;
    if(mode&512)key|=K(min(6,(a.clk+1)/2))<<49;
    if(mode&1024)key|=K(bool(a.refund))<<52;
    if(mode&2048)key|=K((a.r>=0&&a.wr[0]>0)+(a.l>=0&&a.wl[0]>0)*2)<<53;
    if(mode&4096)key|=K(a.i1+2*a.leg)<<55;
    if(day<=6)key|=K(inlet)<<63;
    key|=K(a.kick>=128)<<62;
    return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
struct Lists{
    vector<unsigned char> v;
    void push_back(unsigned k){
        req(k<0xffffffu||k==~0u,"index too wide");
        v.push_back(k);v.push_back(k>>8);v.push_back(k>>16);
    }
    unsigned get(unsigned j)const{
        unsigned k=unsigned(v[j])+(unsigned(v[j+1])<<8)+(unsigned(v[j+2])<<16);
        return k==0xffffffu?~0u:k;
    }
};
struct Arcs{
    vector<unsigned char> start;vector<unsigned> wide;
    Lists link;unsigned last=0;bool started=false;
    void open(){
        if(!started){started=true;return;}
        req(link.v.size()<uint64_t(~0u),"overflow");
        unsigned count=(link.v.size()-last)/3;last=link.v.size();
        if(count>=255){wide.push_back(count);count=255;}
        start.push_back(count);
    }
    void seal(){start.shrink_to_fit();link.v.shrink_to_fit();}
    vector<char> back(const vector<char>& live){
        vector<char> cold(start.size());
        size_t wi=0,j=0;
        for(unsigned i=0;i<start.size();i++){
            unsigned n=start[i];if(n==255)n=wide.at(wi++);
            for(unsigned u=0;u<n;u++){
                auto k=link.get(j+u*3);
                if(k==~0u||live.at(k)){cold[i]=1;break;}
            }
            j+=3*n;
        }
        req(wi==wide.size()&&j==link.v.size(),"arity");
        return cold;
    }
};
struct Layer{
    Arcs edge[3];vector<unsigned> plane;
};
constexpr int floorSize=1<<24; // x 9, y 8, observed movement tag 7
unsigned stamp(int x,int y,int q,Sky a){
    req(q<=L&&x>=4&&x<=404&&y>=6&&y<=239,"stamp fields");
    if(q==F)req(a.clk==0,"initial charge");
    if(q>F)req(a.clk>=1&&a.clk<=10,"clock");
    int k=q<=F?q:3+(q-U)*10+a.clk-1;
    if(q<=C&&a.mark)k+=73;
    return x+(y<<9)+(k<<17);
}
vector<unsigned> liveMask;
bool recordArcs=false;vector<Layer> dag;
Layer *here;int stage=0;
void hit(unsigned to){
    if(recordArcs)here->edge[stage].link.push_back(to);
}
bool permitted(int x,int y,int q,Sky a){
    return liveMask.empty()||liveMask[stamp(x,y,q,a)]==unsigned(day);
}
ofstream storeLens;ifstream readLens;
void selectDay(){
    if(liveMask.empty())return;
    unsigned n;readLens.read((char*)&n,4);
    req(n<8000000&&readLens.good(),"field");
    vector<unsigned> k(n);readLens.read((char*)k.data(),4*n);
    req(readLens.good(),"mask");
    for(unsigned u:k)liveMask.at(u)=day;
}
template<class T>void openDay(T& s){
    selectDay();if(!recordArcs)return;
    here=&dag[day];auto&v=here->plane;v.reserve(s.z.size());
    for(auto&z:s.z)v.push_back(stamp(X(z.id),Y(z.id),phase(z.id),z.a));
}
void cutDay(int t){if(recordArcs){stage=t;here->edge[stage].open();}}
void finishArcs(size_t end){
    if(!recordArcs)return;
    vector<char> yes(end);
    vector<vector<unsigned>> kept(stopAt+1);
    for(int t=stopAt;t>0;t--){
        auto &z=dag[t];
        int sizes[3];
        for(int j=2;j>=0;j--){
            yes=z.edge[j].back(yes);
            sizes[j]=count(yes.begin(),yes.end(),1);
        }
        req(yes.size()==z.plane.size(),"input");
        auto&v=kept[t-1];
        for(size_t i=0;i<yes.size();i++)if(yes[i])v.push_back(z.plane[i]);
        sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
        cout<<"V "<<t-1<<" "<<yes.size()<<" "<<v.size()<<" "<<sizes[0]<<" "<<sizes[1]<<" "<<sizes[2]<<'\n';
        z=Layer{};
    }
    req(!yes.empty(),"origin");
    cout<<"root "<<count(yes.begin(),yes.end(),1)<<" "<<yes.size()<<endl;
    for(int t=1;t<=stopAt;t++){
        auto&v=kept[t];unsigned n=v.size();
        storeLens.write((char*)&n,4);storeLens.write((char*)v.data(),n*4);
    }
    req(storeLens.good(),"write");
}
struct Spot{K id;uint32_t prev;int score;Sky a;};
static_assert(sizeof(Spot)==64);
struct Tank{
    vector<Spot> z;
    vector<uint32_t> order;
    vector<uint32_t> head;
    int mask=0;
    Tank(){init(1<<13);}
    static uint64_t mix(K x){
        x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;x^=x>>31;return x;
    }
    void init(int n){
        req(n<=1<<26,"storage bound");
        head.assign(n,0);mask=n-1;order.clear();
        for(size_t j=0;j<z.size();j++){
            int i=mix(z[j].id)&mask;
            while(head[i])i=(i+1)&mask;
            head[i]=j+1;order.push_back(i);
        }
    }
    void wipe(){
        if(order.size()*24>head.size())fill(head.begin(),head.end(),0);
        else for(unsigned i:order)head[i]=0;
        order.clear();z.clear();
    }
    void put(K key,const Sky &a,unsigned prev){
        req(a.r>=-HI&&a.l>=-HI&&a.r<=HI&&a.l<=HI&&a.u>=-14400&&a.u<=14400&&a.d<=14400&&a.d>=-14400,"enclosure width");
        req(a.ax>=0&&a.bx>=0&&a.ay>=0&&a.by>=0&&a.ax<=Q&&a.bx<=Q&&a.ay<=Q&&a.by<=Q,"credit");
        req(a.i1+a.leg>0,"posture");
        if(z.size()*3>head.size()*2)init(head.size()*2);
        int i=mix(key)&mask;
        for(;head[i];i=(i+1)&mask){
            auto &b=z[head[i]-1];
            if(b.id==key){
                req(b.a.mark==a.mark&&(!dash(phase(key))||b.a.clk==a.clk),"projection");
                if(a.r+a.wr[0]/2+a.ay/10+a.u/10>b.score){
                    b.prev=prev;b.score=a.r+a.wr[0]/2+a.ay/10+a.u/10;
                }
                b.a.join(a);hit(head[i]-1);return;
            }
        }
        if(here)hit(z.size());
        z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});
        head[i]=z.size();order.push_back(i);
    }
};

constexpr int levelId=6,exitWest=0,zone=0;
inline bool lip(int,int){return false;}
inline bool bouncing(int,int){return false;}
struct Meta{
    bool in[2],floor,poison,can1[2],can3[2],can5[2];
    int snap,edge[2][2],side[2][2],nudge[2][2],drop[2];
    bool leap[2];
};
Meta rooms[2][H+4][W];
bool blank;
inline void use(Sky a){blank=a.kick>=128;}
bool solid[39][62];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
inline Meta &at(int x,int y){return rooms[blank][y][x];}
bool rock(int x,int y,int h=0){
    int h0=h?11:6;

    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
        for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}
string loadPath;
void make_board(ifstream &f){ f>>loadPath;
    xcurve();
    int n;f>>n;spikes.resize(n);
    for(auto &p:spikes)f>>p.x>>p.y>>p.w>>p.h;
    for(auto &r:solid){string s;f>>s;req(s.size()==62,"row");for(int i=0;i<62;i++)r[i]=s[i]=='1';}
    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        blank=b;
        Meta &a=at(x,y);
        a.floor=rock(x,y+1)||lip(x,y);
        for(auto b:spikes)if(x+4>b.x&&x-4<b.x+b.w&&y==b.y+3)a.poison=true;
        for(int h=0;h<2;h++){
            a.in[h]=rock(x,y,h);
            for(int k:{0,1}){
                int d=k?1:-1;
                for(int u=1;u<=5;u++){
                    if(!a.in[h]&&rock(x+d*u,y,h)){
                        if(u==1)a.can1[k]=true;
                        if(u<=3)a.can3[k]=true;
                        a.can5[k]=true;
                    }
                    if(!a.in[h]&&rock(x,y-1,h)&&!a.nudge[h][k]&&!rock(x+d*u,y-1,h))a.nudge[h][k]=d*u;
                }
                int j=x;
                while(!rock(j+d,y,h)&&j+d>=4&&j+d<=W-4)j+=d;
                a.edge[h][k]=j;
                // Horizontal corner: only first adjacent legal height in an axis direction.
                if(!a.in[h]&&j==x)for(int i=1;i<=4&&!a.side[h][k];i++){
                    for(int v:{1,-1}){
                        if(!rock(x+d,y+v*i,h)&&rock(x+d,y+v*(i-1),h)){
                            a.side[h][k]=v*i;
                            break;
                        }
                    }
                }
                if(!a.in[h]&&a.floor){
                    for(int i=1;i<=4;i++)if(!rock(x+i*d,y+1))a.drop[k]=i;
                }
            }
        }
        for(int i=1;i<=3;i++)if(!a.snap&&(rock(x,y+i)||lip(x,y+i-1)))a.snap=1;
    }
}
void print(K id,Sky a){
    cout<<X(id)<<' '<<Y(id)<<' '<<phase(id)<<' '<<int(a.charged)<<' '
        <<int(a.clk)<<' '<<a.r<<' '<<a.l<<' '<<a.u<<' '<<a.d<<' '
        <<a.wr[0]<<' '<<a.wl[0]<<' '<<int(a.grace)<<' '<<int(a.attack)<<' '
        <<a.ax<<' '<<a.ay<<' '<<int(a.mark)<<' '<<int(a.jump)<<' '<<int(a.half);
}

Tank *src,*dst,firstTab,lastTab;
unsigned parent;int victory=-1;K finalKey;Sky finalA;
bool history=false;
vector<vector<uint64_t>> story;
int gauge[10];
void terminal(){hit(~0u);}
void early(int x,int y,int q,Sky a){
    req(false,"no east");

    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}

void census(int key,int x){gauge[key]=max(gauge[key],x);}
void settle(int x,int y,int q,Sky a){
    if(x>=405){early(x,y,q,a);return;}
    if(y>227||x<20)return;
    req(y>=24 && x<=332,"sealed");
    Meta &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    K key=address(x,y,q,a,0);

    int h=1936-y;
    bool A=(x>=148&&x<=188&&h<=1760&&h>=1734);
    bool B=(x>=236&&x<=292&&h<=1752&&h>=1726);
    if((A&&day<15)||(B&&day<21)||y<=37){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
    }
    if(y<=37)return;
    census(0,x);
    census(1,227-y);
    if(A)census(2,x);
    if(B)census(3,x);
    if(x>=268)census(4,227-y);
    if(x>=268&&a.charged)census(5,227-y);
    if(x>=148)census(6,227-y);
    if(x>=236)census(7,227-y);
    if(x>=236)census(8,max(int(a.r),int(a.wr[0])));
    if(x>=148)census(9,max(int(a.r),int(a.wr[0])));
    if(!permitted(x,y,q,a))return;
    int cap=max(15,21)-1;
    const int n=stopAt-day;
    if(day>=cap){
        if(1000*(y-38)>4001*n)return;
        if(x<268){
            int high=n-27+1;
            if(high<=0)return;
            if(high<=18){
                int u=max(1950,int(a.r));
                for(auto v:a.wr)u=max(u,int(v));
                int k=high<=12?148:179;
                if(u<HI&&(268-x-6*high)*72000LL>1LL*k*high*(2*u+246*(high+1)))return;
            }
        }
    }
    trans[2]++;
    dst->put(key,a,parent);
}
// Maximal integer step from each one-sided interval, credits already enclose 1/2.
void emit(int x,int y,int q,Sky a){
    if(bouncing(x,y)&&a.d>=0){
        // Optional when testing by the larger collision body.  On a real
        // spring, Speed.X is 0, but unspent dash markers and retention
        // can survive.  Do not propagate a dash label after SuperBounce.
        Sky b=a;b.vx(0);b.vy(185*YS);b.nojump();b.kick=11;
        b.grace=b.attack=b.extra=b.i2=b.refund=0;b.charged=1;b.freeY();b.either();
        for(int t=137;t<=139;t++)settle(x,t,N,b);
    }
    settle(x,y,q,a);
}

int down(int v){return v>=0?v/Q:-((-v+Q-1)/Q);}
void land(int x,int f,int q,Sky p,int n,int h){
    auto &a=at(x,f);
    Sky s=p;
    s.choose(h);
    s.zeroY();
    if(n>0){
        // The next pixel was blocked. Only the first opening per sign is eligible.
        for(int k:{0,1})if(int d=a.nudge[h][k]){
            if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;
            if((k?s.r:s.l)<-1)continue;
            emit(x+d,f-1,q,s);
        }
        s.attack=s.extra=s.i2=0;
        if(q==U)q=T;
        if(q==B)q=L;
    }else{
        if(dash(q)&&q!=F){
            for(int k:{0,1})if(a.drop[k]){
                if((k?s.r:s.l)<-1)continue;
                Sky m=s;m.freeX();
                for(int j=1;j<=a.drop[k];j++){
                    int z=x+(k?j:-j);
                    if(at(z,f).in[h])break;
                    if(!at(z,f+1).in[h]&&!lip(z,f))emit(z,f+1,q,m);
                    else emit(z,f,q,m);
                }
            }
        }
        if(s.mark){
            s.r=mul(s.r);s.l=mul(s.l);s.mark=0;s.shortOnly();
            if(q==S)q=R;
        }
        s.attack=s.extra=s.i2=0;
    }
    s.vy(0);
    emit(x,f,q,s);
}
void vertical(int x,int f,int q,Sky a){
    use(a);
    int up=a.ay+a.u+1,dn=a.by+a.d+1;
    int lo=-down(dn),hi=down(up);
    int z0=f,z1=f;
    int small=!a.i1;
    while(f-z0<hi&&!at(x,z0-1).in[small])z0--;
    while(f-z1>lo&&!at(x,z1+1).in[small]&&!lip(x,z1))z1++;
    for(int n=max(lo,f-z1);n<=min(hi,f-z0);n++){
        Sky w=a;
        w.ay=cl(up-Q*n,Q);w.by=cl(dn+Q*n,Q);
        w.u=cl(w.u,Q*(n+1)+1);w.d=cl(w.d,Q*(1-n)+1);
        if(n<0)w.u=cl(w.u,0);
        if(n>0)w.d=cl(w.d,0);
        emit(x,f-n,q,w);
    }
    for(int h=small;h<=int(a.leg);h++){
        if(hi>0){
            int i=f;
            while(f-i<hi&&!at(x,i-1).in[h])i--;
            if(f-i<hi)land(x,i,q,a,1,h);
        }
        if(lo<0){
            int i=f;
            while(f-i>lo&&!at(x,i+1).in[h]&&!lip(x,i))i++;
            if(f-i>lo)land(x,i,q,a,-1,h);
        }
    }
}
void swept(int x,int y,int q,Sky a){
    trans[1]++;
    if(x>=405){early(x,y,q,a);return;}
    if(x<14)return;
    lastTab.put(address(x,y,q,a,2),a,parent);
}
void side(int x,int y,int q,int s,Sky a){
    a.zeroX();auto&t=at(x,y);
    // A real obstruction can make the returned deposit; exact free steps cannot.
    if(a.leg&&!t.in[1]&&rock(x+s,y,1)&&!rock(x+s,y)&&dash(q)&&a.ground){
        Sky w=a;w.shortOnly();swept(x,y,q,w);
    }
    if(dash(q)&&q!=F&&a.u>=0&&a.d>=0){
        for(int h=0;h<=1;h++)if(a.allows(h)&&!t.in[h]&&rock(x+s,y,h)){
            for(int v:{1,-1})for(int j=1;j<=4;j++){
                int b=y+j*v;
                if(rock(x+s,b,h)||!rock(x+s,b-v,h))continue;
                int i=y;
                while(i!=b&&!at(x,i+v).in[h]&&!(v>0&&lip(x,i)))i+=v;
                Sky w=a;w.zap();w.vy(0);w.choose(h);
                if(i!=b)w.zeroY();
                int xp=at(x+s,i).in[h]?x:x+s;
                swept(xp,i,q,w);
            }
        }
    }
    a.save(s);a.vx(0);a.attack=a.extra=a.i2=0;
    swept(x,y,q,a);
}
void horizontal(int x,int y,int q,Sky a){
    use(a);
    auto& p=at(x,y);
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    int h0=!a.i1;
    if(x+hi>=405&&p.edge[h0][1]>=405)early(405,y,q,a);
    for(int j=max(x+lo,p.edge[h0][0]);j<=min({404,x+hi,p.edge[h0][1]});j++){
        int d=j-x;
        Sky b=a;
        if(j<p.edge[1][0]||j>p.edge[1][1])b.leg=0;
        b.ax=cl(pos-d*Q,Q);b.bx=cl(neg+d*Q,Q);
        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        if(d<0)b.r=cl(b.r,0);
        if(d>0)b.l=cl(b.l,0);
        // Free move, exact sign nonzero even if the interval end
        // rounds to zero. Do not offer opposite big loans for use.
        if((mode&8192)&&d&&!a.refund){
            b.drop(d<0?1:-1);
        }else if((mode&64)&&d&&day>4&&(levelId!=2||j<104||j>136)){
            auto ww=d<0?b.wr:b.wl;
            for(int k=0;k<4;k++)ww[k]=cl(ww[k],abs(d)>6?0:170*XS);
        }
        swept(j,y,q,b);
    }
    for(int k:{0,1}){
        for(int h=h0;h<=int(a.leg);h++){
            int b=p.edge[h][k];
            if(h&&a.i1&&b==p.edge[0][k])continue;
            if(k?b>=x+hi:b<=x+lo)continue;
            if(b<12)continue;
            if(b>=405){early(405,y,q,a);continue;}
            Sky v=a;
            if(day>4&&abs(b-x)>6)v.drop(k?-1:1);
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
void pose(int x,int f,int q,Sky a){
    if(min(f,zone)>EV+1+4*(stopAt-day+1)||at(x,f).in[0])return;
    if(at(x,f).in[1])a.leg=0;
    else if(a.d>0&&!a.ground)a.leg=1;
    if(!a.i1&&!a.leg)return;
    firstTab.put(address(x,f,q,a,1),a,parent);
}
void settleSnap(int x,int f,int q,Sky a){
    if(x>=405){early(x,f,q,a);return;}
    trans[0]++;
    pose(x,f,q,a);
    if((q==F||a.extra||q==R)&&!a.ground&&at(x,f).snap){
        for(int h=0;h<=int(!at(x,f).in[1]);h++)if(a.allows(h)){
            int y=f;
            while(y<f+3&&!at(x,y+1).in[h]&&!lip(x,y))y++;
            Sky b=a;b.choose(h);
            if(y!=f+3)b.zeroY();
            pose(x,y,q,b);
        }
    }
}

void prepare(int x,int f,int q,Sky a){settleSnap(x,f,q,a);}
// Unknown directional input is an interval; chronology and surface predicates
// are applied before joining alternatives.
int friction(int v,bool floor){
    return floor?xslope[HI+v].floor:xslope[HI+v].air;
}
void after(int x,int y,Sky p,int i,bool fromGrip=false){
    p.attack=p.extra=p.i2=p.grace=0;p.refund=fromGrip?12:0;p.nojump();
    if(i==0){p.jump=11;p.vy(105*YS);}
    if(i==1){p.half=11;p.vy(3150);p.tall();}
    if(i==2){p.high=14;p.vy(160*YS);p.tall();}
    prepare(x,y,N,p);
}
void airborne(int x,int y,Sky p){
    // This room has no wind, water, or vertical LiftBoost.
    Sky b=p;b.nojump();
    if(!b.ground){
        // Approach, including weak gravity on a held apex and optional wall slide.
        b.u=max(min(-20*YS+1,int(p.u)+901),int(p.u)-899);
        if(p.u>=-2401&&p.d>=-2401)b.u=max(int(b.u),min(2401,int(p.u))-449);
        b.d=min(240*YS,int(p.d)+901);
    }
    if(p.jump||p.high||p.half||(p.kick&127)){
        for(int n:{105*YS,160*YS,3150,185*YS}){
            int count=n==105*YS?p.jump:n==160*YS?p.high:n==3150?p.half:(p.kick&127);
            if(!count)continue;
            Sky c=b;c.u=max(int(b.u),n);c.d=min(int(b.d),-n);
            (n==105*YS?c.jump:n==160*YS?c.high:n==3150?c.half:c.kick)=count-1;
            c.kick|=p.kick&128;
            prepare(x,y,N,c);
        }
    }
    prepare(x,y,N,b);
}
void groundedClimb(int x,int y,Sky v){
    Sky s=v;s.vx(0);s.zap();s.ageJump();
    s.u=45*YS+2;s.d=80*YS+1;
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    prepare(x,y,N,s);
    // A hop does not erase a stronger previous vertical lease.
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;
    prepare(x,y,N,s);
}
void normal(int x,int y,Sky a,int q,bool grace){
    auto &cell=at(x,y);
    if(a.charged&&a.clk==12){
        Sky w=a;w.attack=w.i2=0;w.extra=18;w.clk=w.charged=w.refund=w.hop=w.mark=0;
        w.ageJump();w.either();
        w.vy(0);w.zap();prepare(x,y,F,w);
    }
    // Release and climb. If Climb has lost its wall then a no-grab jump
    // can still fire; a full rider cannot accelerate in this chamber.
    if(q==C){
        groundedClimb(x,y,a);
        a.fresh(130*XS);a.zap();a.leg=1;
        after(x,y,a,0,true);
        return;
    }
    if(a.d>=0&&a.leg){
        for(int i=0;i<=2;i++){
            if(rock(x,y-i,1))break;
            for(int k:{0,1}){
                int d=k?1:-1;
                if(!rock(x+d*2,y-i,1))continue;
                int pos=x;while(pos!=x+2*d&&!rock(pos+d,y-i,1))pos+=d;
                if(rock(pos,y-i,1))continue;
                Sky w=a;w.vx(0);w.u=0;w.d=min(48*YS+1,(a.d+4)/5+int(a.d>0));
                w.tall();w.ageJump();w.zap();w.refund=w.hop=0;
                prepare(pos,y-i,C,w);
            }
        }
    }
    Sky b=a;
    b.l=friction(a.l,a.ground);b.r=friction(a.r,a.ground);
    if(a.ground){
        b.i1=1;
        if(!cell.in[1])b.leg=1;
        else if(a.r>=0&&a.l>=0)b.freeX();
    }else if(a.d>=0&&(cell.can1[0]||cell.can1[1])&&!cell.in[1])b.leg=1;
    airborne(x,y,b);
    if(grace){
        Sky z=b;
        z.l=add(b.l,240);z.r=add(b.r,240);
        after(x,y,z,0);
    }
    if(!cell.in[1]&&!a.ground)for(int k:{0,1}){
        int sign=k?-1:1;
        bool acc=a.attack&&cell.can5[k];
        bool shortWall=b.i1&&(rock(x-3*sign,y)||(acc&&rock(x-5*sign,y)));
        if(!b.leg&&!shortWall)continue;
        if(acc){
            Sky z=a;z.vx(sign*170*XS);z.zap();
            after(x,y,z,2);
        }
        if(!cell.can3[k]&&!acc)continue;
        Sky z=b;
        z.vx(sign*130*XS);z.tall();after(x,y,z,0);
        // A neutral CJ creates a possible refund, but consumes no +40.
        z=b;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=z.i2=0;z.nojump();
        z.r=xslope[HI+a.r].quiet;z.l=xslope[HI+a.l].quiet;
        z.vy(105*YS);z.jump=11;
        prepare(x,y,N,z);
        z=b;z.i1=shortWall;
        if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
        else {z.l=add(z.l,240);z.r=add(z.r,-240);}
        after(x,y,z,0);
    }
    if(a.ground&&cell.in[1]&&a.r>=0&&a.l>=0){
        for(int d:{-1,1}){
            bool clear=false;
            for(int i=1;i<=4;i++)clear|=!rock(x+i*d,y,1);
            if(clear&&!rock(x+d,y)){
                Sky w=a;w.freeX();w.fresh(170*XS);w.either();
                airborne(x+d,y,w);after(x+d,y,w,0);
            }
        }
    }
}
void inDash(int x,int y,Sky a,int q,bool grace){
    auto &t=at(x,y);
    // DashUpdate precedes this tick's coroutine; a request can be
    // cancelled even prior to receiving its first full velocity.
    Sky active=a;
    if(q==F)active.vx(0);
    if(!t.in[1]){
        if((q==F||q==R)&&grace){
            Sky z=active;z.tall();
            for(int s:{1,-1}){
                if(active.leg){z.vx(s*260*XS);after(x,y,z,0);}
                if(active.i1){z.vx(s*325*XS);after(x,y,z,1);}
            }
        }
        for(int k:{0,1}){
            int sign=k?-1:1;
            if(belted(q)){
                if(t.can5[k]&&(active.leg||rock(x-sign*5,y))){
                    Sky z=a;z.zap();z.vx(sign*170*XS);
                    after(x,y,z,2);
                }
                continue;
            }
            bool shortWall=active.i1&&rock(x-sign*3,y);
            if(!t.can3[k]||(!active.leg&&!shortWall))continue;
            Sky z=active;z.tall();z.vx(sign*130*XS);
            after(x,y,z,0);
            z=active;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=z.i2=0;z.nojump();
            z.vy(105*YS);z.jump=11;
            prepare(x,y,N,z);
            z=active;z.i1=shortWall;
            if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
            else {z.l=add(z.l,240);z.r=add(z.r,-240);}
            after(x,y,z,0);
        }
    }
    a.ageJump();
    if(q==F){
        // Direction is freely selectable. No holdable or dream actions.
        Sky z=a;z.vx(0);z.vy(240*YS);z.attack=17;z.extra=0;
        prepare(x,y,U,z);
        z.vy(-240*YS);z.attack=0;z.i2=17;prepare(x,y,D,z);
        for(int sign:{1,-1}){
            int mx=sign>0?a.r:a.l;
            auto speed=[&](Sky& h,int upper,int lower){
                if(sign>0){h.r=upper;h.l=-lower;}
                else {h.l=upper;h.r=-lower;}
            };
            Sky v=a;v.extra=v.attack=0;v.i2=17;
            speed(v,max(1019,mx),1018);
            v.u=10183;v.d=-10182;prepare(x,y,B,v);
            v.u=-10182;v.d=10183;v.mark=1;
            if(!v.ground)prepare(x,y,S,v);
            v.vy(0);v.mark=v.i2=0;v.extra=17;
            if(v.ground){
                speed(v,mul(max(1019,mx)),1221);
                Sky g=v;g.shortOnly();prepare(x,y,R,g);
            }
            speed(v,max(1440,mx),1440);
            prepare(x,y,R,v);
        }
        return;
    }
    if(a.clk<11){
        prepare(x,y,q,a);
        return;
    }
    if(belted(q)){a.vx(0);a.vy(120*YS);}
    if(q==B||q==L){
        a.r=679;a.l=-678;a.u=5092;a.d=-5091;
        prepare(x,y,N,a);swap(a.r,a.l);
    }
    if(q==R){
        a.vx(160*XS);a.vy(0);prepare(x,y,N,a);a.vx(-160*XS);
    }
    prepare(x,y,N,a);
}
uint8_t dec(int n){return n?uint8_t(n-1):0;}
void bank(int x,int y,int q,Sky b){
    use(b);
    auto &t=at(x,y);
    if(b.refund)b.reverse(130*XS);
    b.refund=dec(b.refund);
    for(int s:{-1,1}){
        int16_t& val=s==1?b.r:b.l;
        int16_t *w=s==1?b.wr:b.wl;
        if(val<0){b.drop(s);continue;}
        if(w[0]&&!rock(x+s,y,!b.i1)){
            val=max(val,w[0]);
            int16_t& opp=s==1?b.l:b.r;
            opp=max<int>(0,opp);
        }
        if(t.can1[s==1]&&(b.leg||rock(x+s,y))){
            for(int k=0;k<3;k++)w[k]=w[k+1];
            w[3]=0;
        }else b.drop(s);
    }
    if(b.hop){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);b.i2=dec(b.i2);
    for(int gr=0;gr<=1;gr++){
        Sky a=b;
        if(gr){
            if(!t.floor||a.d<0||t.poison)continue;
            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;
            if(!t.poison&&b.clk>=6)a.charged=1;
        }else{
            if(t.floor&&a.u<=0)continue;
            a.ground=0;a.grace=dec(b.grace);
        }
        bool grace=gr||b.grace;
        if(dash(q)){
            // DashUpdate aligns BEFORE checking super/wall taps or changing angle.
            inDash(x,y,a,q,grace);
        }else normal(x,y,a,q,grace);
    }
}

void drive(){
    fill(begin(gauge),end(gauge),0);
    firstTab.wipe();lastTab.wipe();dst->wipe();
    openDay(*src);
    for(unsigned i=0;i<src->z.size();i++){
        cutDay(0);
        auto &z=src->z[i];K k=z.id;
        parent=i;inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);
    }
    cutDay(0);
    for(auto &z:firstTab.z){
        cutDay(1);
        K k=z.id;parent=z.prev;inlet=k>>63;
        horizontal(X(k),Y(k),phase(k),z.a);
    }
    cutDay(1);
    for(auto &z:lastTab.z){
        cutDay(2);
        K k=z.id;parent=z.prev;inlet=k>>63;
        vertical(X(k),Y(k),phase(k),z.a);
    }
    cutDay(2);
    if(recordArcs)for(auto &z:here->edge)z.seal();
}
void record(){
    vector<uint64_t> h;h.reserve(src->z.size());
    for(auto &z:src->z)h.push_back(((K)z.prev<<32)|(z.id&0xffffffff));
    story.push_back(move(h));
}
void goal(){
    cout<<"Goal "<<day<<" ";print(finalKey,finalA);cout<<endl;
    if(!history)return;
    unsigned j=victory;
    for(int k=day-1;k>=0;k--){
        uint64_t i=story[k].at(j);
        cout<<"s "<<k<<' '<<X(i)<<' '<<Y(i)<<' '<<phase(i)<<' '<<(i>>21&1)<<' '<<(i>>22&15)<<' '<<(i>>26&63)<<'\n';
        j=i>>32;
    }
}


constexpr char entryType='P';
int roll(int x,int z){return int(floor(double(x)/z+0.5))*z;}
void launch(){
    ifstream inp(loadPath,ios::binary);
    req(inp.good(),"input");
    for(int i=0;i<30398;i++){
        Sky v{};K k;
        inp.read((char*)&k,8);
        inp.read((char*)&v,48);
        req(inp.good(),"complete input");
        int x=max(20,X(k)-160),y=Y(k)+48,q=phase(k);
        req(x<=24&&y<=128&&y>=102&&!rock(x,y),"door");
        v.zeroX();v.zeroY();v.charged=1;v.grace=v.ground=0;
        v.r=roll(v.r,XS);v.l=roll(v.l,XS);
        v.u=roll(v.u,YS);v.d=roll(v.d,YS);
        src->put(address(x,y,q,v,0),v,0);
    }
    req(inp.peek()==EOF,"extra bytes");
}
#ifndef PROFILE
int main(int argc,char **argv){
    req(argc>=4,"arg");ifstream f(argv[1]);make_board(f);
    stopAt=atoi(argv[2]);mode=atoi(argv[3]);history=argc>4&&atoi(argv[4]);
    req(stopAt>1&&stopAt<=200,"time");
    Tank u,v;src=&u;dst=&v;launch();
    if(argc>5&&string(argv[5])!="-"){
        storeLens.open(argv[5],ios::binary);
        recordArcs=true;dag.resize(stopAt+1);
        req(!history&&storeLens.good(),"create lens");
    }
    if(argc>6&&string(argv[6])!="-"){
        readLens.open(argv[6],ios::binary);req(readLens.good(),"input lens");
        liveMask.resize(floorSize);
    }
    for(day=1;day<=stopAt;day++){
        if(history)record();
        drive();
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size()<<' ';
        for(auto j:gauge)cout<<j<<' ';
        for(auto j:trans)cout<<j<<' ';
        cout<<endl;
        if(victory>=0){goal();if(!recordArcs)return 0;victory=-1;}
        if(dst->z.empty()&&!recordArcs)break;
        swap(src,dst);
    }
    if(recordArcs)finishArcs(src->z.size());
    else cout<<"excluded "<<stopAt<<endl;
}
#endif
~~~~~~

<a id="src-out8-audit-cpp"></a>
## out8.audit.cpp

[回到本节](README.md)

~~~~~~cpp
// Iris, intrinsic array width is *not* the engine's discretisation.
// Controller operates on OUTER bounds. Columns are actual body positions.
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <smmintrin.h>
#include <memory>
#include <vector>
using namespace std;
void req(bool v,const char*m){if(!v){cerr<<m<<'\n';exit(4);}}
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=432, H=244, EV=5;
enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};
constexpr bool dash(int q){return q>=F;}
constexpr bool upward(int q){return q==U||q==B;}
constexpr bool belted(int q){return q==U||q==T;}
constexpr bool scuff(int q){return q==T||q==L;}
struct alignas(16) Sky{
    int16_t r,l,u,d,ax,bx,ay,by;
    int16_t wr[4],wl[4];
    uint8_t clk,grace,mark,attack,jump,half,high,refund,hop,ground,charged,leg,kick,extra,i1,i2;
    void vx(int n){r=n;l=-n;}
    void vy(int n){u=n;d=-n;}
    void zap(){for(int i=0;i<4;i++)wr[i]=wl[i]=0;}
    void nojump(){jump=half=high=0;kick&=128;}
    void ageJump(){if(jump)jump--;if(half)half--;if(high)high--;if(kick&127)kick--;}
    void tall(){leg=1;i1=0;}
    void shortOnly(){leg=0;i1=1;}
    void either(){leg=i1=1;}
    bool allows(int h)const{return h?leg:i1;}
    void choose(int h){if(h)tall();else shortOnly();}
    void fresh(int n){r=l=n;}
    void reverse(int n){r=max(int(r),n);l=max(int(l),n);}
    void freeX(){ax=bx=Q;}
    void freeY(){ay=by=Q;}
    void zeroX(){ax=bx=Q/2;}
    void zeroY(){ay=by=Q/2;}
    void save(int sign){
        int v=sign>0?r:l;
        auto a=sign>0?wr:wl;
        for(int i=0;i<4;i++)a[i]=max(v,int(a[i]));
    }
    void drop(int s){auto a=s>0?wr:wl;for(int i=0;i<4;i++)a[i]=0;}
    void join(const Sky&p){
        struct Triple{__m128i a,b,c;};
        auto v=bit_cast<Triple>(*this),w=bit_cast<Triple>(p);
        *this=bit_cast<Sky>(Triple{_mm_max_epi16(v.a,w.a),_mm_max_epi16(v.b,w.b),_mm_max_epu8(v.c,w.c)});
    }
    bool covers(const Sky &b)const{
        auto v=*this;v.join(b);
        return bit_cast<array<uint64_t,6>>(v)==bit_cast<array<uint64_t,6>>(*this);
    }
};
static_assert(sizeof(Sky)==48&&offsetof(Sky,clk)==32&&offsetof(Sky,wr)==16);
using K=uint64_t;
int mode,stopAt,day;
long long trans[5];
int cap(int n){return clamp(n,-HI+1,HI);}
struct XSlope{int16_t air,floor,quiet,plus,minus,ultra;};
XSlope xslope[2*HI+1];
static_assert(numeric_limits<float>::is_iec559&&numeric_limits<float>::digits==24);
void xcurve(){
    constexpr float dt=0.0166667f;
    static_assert(dt*268435456.0f==4473933.0f);
    auto c=[](float x){return int16_t(cap(int(ceil(double(x)*XS))));};
    for(int i=-HI;i<HI;i++){
        float v=float(i)/XS;
        if(double(v)*XS>i)v=nextafterf(v,-INFINITY);
        req(double(v)*XS<=i&&double(nextafterf(v,INFINITY))*XS>i,"grid");
        auto go=[&](float m){
            float up=(1000.f*m)*dt,brake=(400.f*m)*dt;
            return c(v>90?max(90.f,v-brake):min(90.f,v+up));
        };
        float u=(1000.f*.65f)*dt;
        xslope[i+HI]={go(.65f),go(1.f),c(v>0?max(0.f,v-u):min(0.f,v+u)),c(v+40.f),c(v-40.f),c(v*1.2f)};
    }
    xslope[2*HI]={HI,HI,HI,HI,HI,HI};
}
int add(int a,int b){return b>0?xslope[HI+a].plus:xslope[HI+a].minus;}
int mul(int n){return xslope[HI+n].ultra;}
int delta(int n){return n>=HI?W*Q+Q*2:10*n+1;}
int horiz(int v,int n){return cap(min(v,360*(n+1)+1));}
int digit(int n){return !!n;}
int cl(int n,int m){return min(n,m);}
const int NPH=0;
int inlet=0;
K address(int x,int y,int q,Sky a,int ph){
    K key=x+(K(y)<<9)+(K(q)<<17)+(K(a.charged)<<21);
    if(dash(q))key+=K(a.clk)<<22;
    else{
        key+=(K(a.u>0?min(15,(a.u+899)/900):0)<<22);
        key+=K(bool(a.grace))<<26;
        key+=K(bool(a.high))<<27;
    }
    key|=K(bool(a.mark))<<28;
    if(ph==1)key|=K(bool(a.ground))<<29;
    if((mode&1)||ph==1)key|=K(a.r<0?2:a.l<0?1:0)<<30;
    if(mode&2)key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<32;
    if(mode&4)key|=K(a.d<=0?0:min(7,(a.d-1)/1800+1))<<34;
    if(mode&8)key|=K(bool(a.jump||a.half))<<37;
    if(mode&16)key|=K(min(11,int(a.clk)))<<38;
    if(mode&32)key|=K(min(31,max(0,int(a.r)+149)/150))<<42;
    if(mode&128)key|=K(a.d>=0&&a.u>0)<<47;
    if(mode&256)key|=K(bool(a.attack))<<48;
    if(mode&512)key|=K(min(6,(a.clk+1)/2))<<49;
    if(mode&1024)key|=K(bool(a.refund))<<52;
    if(mode&2048)key|=K((a.r>=0&&a.wr[0]>0)+(a.l>=0&&a.wl[0]>0)*2)<<53;
    if(mode&4096)key|=K(a.i1+2*a.leg)<<55;
    if(x<=80&&y<88){
        if(a.u>0&&a.d>=0)key|=K(1)<<58;
        if(a.grace)key|=K(1)<<59;
        if(a.r>=1600)key|=K(1)<<60;
        if(a.i1)key|=K(1)<<61;
        if(a.leg)key|=K(1)<<57;
    }
    if(dash(q)&&a.high)key|=K(1)<<56;
    if(day<=6)key|=K(inlet)<<63;
    key|=K(a.kick>=128)<<62;
    return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
struct Lists{
    vector<unsigned char> v;
    void push_back(unsigned k){
        req(k<0xffffffu||k==~0u,"index too wide");
        v.push_back(k);v.push_back(k>>8);v.push_back(k>>16);
    }
    unsigned get(unsigned j)const{
        unsigned k=unsigned(v[j])+(unsigned(v[j+1])<<8)+(unsigned(v[j+2])<<16);
        return k==0xffffffu?~0u:k;
    }
};
struct Arcs{
    vector<unsigned char> start;vector<unsigned> wide;
    Lists link;unsigned last=0;bool started=false;
    void open(){
        if(!started){started=true;return;}
        req(link.v.size()<uint64_t(~0u),"overflow");
        unsigned count=(link.v.size()-last)/3;last=link.v.size();
        if(count>=255){wide.push_back(count);count=255;}
        start.push_back(count);
    }
    void seal(){start.shrink_to_fit();link.v.shrink_to_fit();}
    vector<char> back(const vector<char>& live){
        vector<char> cold(start.size());
        size_t wi=0,j=0;
        for(unsigned i=0;i<start.size();i++){
            unsigned n=start[i];if(n==255)n=wide.at(wi++);
            for(unsigned u=0;u<n;u++){
                auto k=link.get(j+u*3);
                if(k==~0u||live.at(k)){cold[i]=1;break;}
            }
            j+=3*n;
        }
        req(wi==wide.size()&&j==link.v.size(),"arity");
        return cold;
    }
};
struct Layer{
    Arcs edge[3];vector<unsigned> plane;
};
constexpr int floorSize=1<<24; // x 9, y 8, observed movement tag 7
unsigned stamp(int x,int y,int q,Sky a){
    req(q<=L&&x>=4&&x<=404&&y>=6&&y<=239,"stamp fields");
    if(q==F)req(a.clk==0,"initial charge");
    if(q>F)req(a.clk>=1&&a.clk<=10,"clock");
    int k=q<=F?q:3+(q-U)*10+a.clk-1;
    if(q<=C&&a.mark)k+=73;
    return x+(y<<9)+(k<<17);
}
vector<unsigned> liveMask;
bool recordArcs=false;vector<Layer> dag;
Layer *here;int stage=0;
void hit(unsigned to){
    if(recordArcs)here->edge[stage].link.push_back(to);
}
bool permitted(int x,int y,int q,Sky a){
    return liveMask.empty()||liveMask[stamp(x,y,q,a)]==unsigned(day);
}
ofstream storeLens;ifstream readLens;
void selectDay(){
    if(liveMask.empty())return;
    unsigned n;readLens.read((char*)&n,4);
    req(n<8000000&&readLens.good(),"field");
    vector<unsigned> k(n);readLens.read((char*)k.data(),4*n);
    req(readLens.good(),"mask");
    for(unsigned u:k)liveMask.at(u)=day;
}
template<class T>void openDay(T& s){
    selectDay();if(!recordArcs)return;
    here=&dag[day];auto&v=here->plane;v.reserve(s.z.size());
    for(auto&z:s.z)v.push_back(stamp(X(z.id),Y(z.id),phase(z.id),z.a));
}
void cutDay(int t){if(recordArcs){stage=t;here->edge[stage].open();}}
void finishArcs(size_t end){
    if(!recordArcs)return;
    vector<char> yes(end);
    vector<vector<unsigned>> kept(stopAt+1);
    for(int t=stopAt;t>0;t--){
        auto &z=dag[t];
        int sizes[3];
        for(int j=2;j>=0;j--){
            yes=z.edge[j].back(yes);
            sizes[j]=count(yes.begin(),yes.end(),1);
        }
        req(yes.size()==z.plane.size(),"input");
        auto&v=kept[t-1];
        for(size_t i=0;i<yes.size();i++)if(yes[i])v.push_back(z.plane[i]);
        sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
        cout<<"V "<<t-1<<" "<<yes.size()<<" "<<v.size()<<" "<<sizes[0]<<" "<<sizes[1]<<" "<<sizes[2]<<'\n';
        z=Layer{};
    }
    req(!yes.empty(),"origin");
    cout<<"root "<<count(yes.begin(),yes.end(),1)<<" "<<yes.size()<<endl;
    for(int t=1;t<=stopAt;t++){
        auto&v=kept[t];unsigned n=v.size();
        storeLens.write((char*)&n,4);storeLens.write((char*)v.data(),n*4);
    }
    req(storeLens.good(),"write");
}
struct Spot{K id;uint32_t prev;int score;Sky a;};
static_assert(sizeof(Spot)==64);
struct Tank{
    vector<Spot> z;
    vector<uint32_t> order;
    vector<uint32_t> head;
    int mask=0;
    Tank(){init(1<<13);}
    static uint64_t mix(K x){
        x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;x^=x>>31;return x;
    }
    void init(int n){
        req(n<=1<<26,"storage bound");
        head.assign(n,0);mask=n-1;order.clear();
        for(size_t j=0;j<z.size();j++){
            int i=mix(z[j].id)&mask;
            while(head[i])i=(i+1)&mask;
            head[i]=j+1;order.push_back(i);
        }
    }
    void wipe(){
        if(order.size()*24>head.size())fill(head.begin(),head.end(),0);
        else for(unsigned i:order)head[i]=0;
        order.clear();z.clear();
    }
    void put(K key,const Sky &a,unsigned prev){
        req(a.r>=-HI&&a.l>=-HI&&a.r<=HI&&a.l<=HI&&a.u>=-14400&&a.u<=14400&&a.d<=14400&&a.d>=-14400,"enclosure width");
        req(a.ax>=0&&a.bx>=0&&a.ay>=0&&a.by>=0&&a.ax<=Q&&a.bx<=Q&&a.ay<=Q&&a.by<=Q,"credit");
        req(a.i1+a.leg>0,"posture");
        if(z.size()*3>head.size()*2)init(head.size()*2);
        int i=mix(key)&mask;
        for(;head[i];i=(i+1)&mask){
            auto &b=z[head[i]-1];
            if(b.id==key){
                req(b.a.mark==a.mark&&(!dash(phase(key))||b.a.clk==a.clk),"projection");
                if(a.r+a.wr[0]/2+a.ay/10+a.u/10>b.score){
                    b.prev=prev;b.score=a.r+a.wr[0]/2+a.ay/10+a.u/10;
                }
                b.a.join(a);hit(head[i]-1);return;
            }
        }
        if(here)hit(z.size());
        z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});
        head[i]=z.size();order.push_back(i);
    }
};

constexpr int levelId=6,exitWest=0,zone=0;
inline int boardAt(int x,int){
    return x>=61&&x<=75?96:310;
}
inline bool lip(int x,int y){return boardAt(x,y)==y;}
inline bool overlay(int x,int y,int tall){int py=boardAt(x,y);return y>py&&y<py+5+(tall?11:6);}
inline bool bouncing(int,int){return false;}
struct Meta{
    bool in[2],floor,poison,can1[2],can3[2],can5[2];
    int snap,edge[2][2],side[2][2],nudge[2][2],drop[2];
    bool leap[2];
};
Meta rooms[2][H+4][W];
bool blank;
inline void use(Sky a){blank=a.kick>=128;}
bool solid[39][62];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
inline Meta &at(int x,int y){return rooms[blank][y][x];}
bool rock(int x,int y,int h=0){
    int h0=h?11:6;

    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
        for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}
void make_board(ifstream &f){
    xcurve();
    int n;f>>n;spikes.resize(n);
    for(auto &p:spikes)f>>p.x>>p.y>>p.w>>p.h;
    for(auto &r:solid){string s;f>>s;req(s.size()==62,"row");for(int i=0;i<62;i++)r[i]=s[i]=='1';}
    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        blank=b;
        Meta &a=at(x,y);
        a.floor=rock(x,y+1)||lip(x,y);
        for(auto b:spikes)if(x+4>b.x&&x-4<b.x+b.w&&y==b.y+3)a.poison=true;
        for(int h=0;h<2;h++){
            a.in[h]=rock(x,y,h);
            for(int k:{0,1}){
                int d=k?1:-1;
                for(int u=1;u<=5;u++){
                    if(!a.in[h]&&rock(x+d*u,y,h)){
                        if(u==1)a.can1[k]=true;
                        if(u<=3)a.can3[k]=true;
                        a.can5[k]=true;
                    }
                    if(!a.in[h]&&rock(x,y-1,h)&&!a.nudge[h][k]&&!rock(x+d*u,y-1,h))a.nudge[h][k]=d*u;
                }
                int j=x;
                while(!rock(j+d,y,h)&&j+d>=4&&j+d<=W-4)j+=d;
                a.edge[h][k]=j;
                // Horizontal corner: only first adjacent legal height in an axis direction.
                if(!a.in[h]&&j==x)for(int i=1;i<=4&&!a.side[h][k];i++){
                    for(int v:{1,-1}){
                        if(!rock(x+d,y+v*i,h)&&rock(x+d,y+v*(i-1),h)){
                            a.side[h][k]=v*i;
                            break;
                        }
                    }
                }
                if(!a.in[h]&&a.floor){
                    for(int i=1;i<=4;i++)if(!rock(x+i*d,y+1))a.drop[k]=i;
                }
            }
        }
        for(int i=1;i<=3;i++)if(!a.snap&&(rock(x,y+i)||lip(x,y+i-1)))a.snap=1;
    }
}
void print(K id,Sky a){
    cout<<X(id)<<' '<<Y(id)<<' '<<phase(id)<<' '<<int(a.charged)<<' '
        <<int(a.clk)<<' '<<a.r<<' '<<a.l<<' '<<a.u<<' '<<a.d<<' '
        <<a.wr[0]<<' '<<a.wl[0]<<' '<<int(a.grace)<<' '<<int(a.attack)<<' '
        <<a.ax<<' '<<a.ay<<' '<<int(a.mark)<<' '<<int(a.jump)<<' '<<int(a.half);
}

Tank *src,*dst,firstTab,lastTab;
unsigned parent;int victory=-1;K finalKey;Sky finalA;
bool history=false;
vector<vector<uint64_t>> story;
int gauge[10];
void terminal(){hit(~0u);}
void early(int x,int y,int q,Sky a){
    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}

void census(int key,int x){gauge[key]=max(gauge[key],x);}
void settle(int x,int y,int q,Sky a){
    req(x<=192,"horizontal range");
    if(y>133||x<52)return;
    // A real camera starts on reaching 9z; if in doubt allow the top cells.
    if(y<33)return;
    Meta &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    K key=address(x,y,q,a,0);
    if(x>=173){early(x,y,q,a);return;}
    if(false){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }
    if(!permitted(x,y,q,a))return;
    trans[2]++;
    dst->put(key,a,parent);
}
// Maximal integer step from each one-sided interval, credits already enclose 1/2.
void emit(int x,int y,int q,Sky a){
    if(bouncing(x,y)&&a.d>=0){
        // Optional when testing by the larger collision body.  On a real
        // spring, Speed.X is 0, but unspent dash markers and retention
        // can survive.  Do not propagate a dash label after SuperBounce.
        Sky b=a;b.vx(0);b.vy(185*YS);b.nojump();b.kick=11;
        b.grace=b.attack=b.extra=b.i2=b.refund=0;b.charged=1;b.freeY();b.either();
        for(int t=137;t<=139;t++)settle(x,t,N,b);
    }
    settle(x,y,q,a);
}

int down(int v){return v>=0?v/Q:-((-v+Q-1)/Q);}
void land(int x,int f,int q,Sky p,int n,int h){
    auto &a=at(x,f);
    Sky s=p;
    s.choose(h);
    s.zeroY();
    if(n>0){
        // The next pixel was blocked. Only the first opening per sign is eligible.
        for(int k:{0,1})if(int d=a.nudge[h][k]){
            if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;
            if((k?s.r:s.l)<-1)continue;
            emit(x+d,f-1,q,s);
        }
        s.attack=s.extra=s.i2=0;
        if(q==U)q=T;
        if(q==B)q=L;
    }else{
        if(dash(q)&&q!=F){
            for(int k:{0,1})if(a.drop[k]){
                if((k?s.r:s.l)<-1)continue;
                Sky m=s;m.freeX();
                for(int j=1;j<=a.drop[k];j++){
                    int z=x+(k?j:-j);
                    if(at(z,f).in[h])break;
                    if(!at(z,f+1).in[h]&&!lip(z,f))emit(z,f+1,q,m);
                    else emit(z,f,q,m);
                }
            }
        }
        if(s.mark){
            s.r=mul(s.r);s.l=mul(s.l);s.mark=0;s.shortOnly();
            if(q==S)q=R;
        }
        s.attack=s.extra=s.i2=0;
    }
    s.vy(0);
    emit(x,f,q,s);
}
void vertical(int x,int f,int q,Sky a){
    use(a);
    int up=a.ay+a.u+1,dn=a.by+a.d+1;
    int lo=-down(dn),hi=down(up);
    int z0=f,z1=f;
    int small=!a.i1;
    while(f-z0<hi&&!at(x,z0-1).in[small])z0--;
    while(f-z1>lo&&!at(x,z1+1).in[small]&&!lip(x,z1))z1++;
    for(int n=max(lo,f-z1);n<=min(hi,f-z0);n++){
        Sky w=a;
        w.ay=cl(up-Q*n,Q);w.by=cl(dn+Q*n,Q);
        w.u=cl(w.u,Q*(n+1)+1);w.d=cl(w.d,Q*(1-n)+1);
        if(n<0)w.u=cl(w.u,0);
        if(n>0)w.d=cl(w.d,0);
        emit(x,f-n,q,w);
    }
    for(int h=small;h<=int(a.leg);h++){
        if(hi>0){
            int i=f;
            while(f-i<hi&&!at(x,i-1).in[h])i--;
            if(f-i<hi)land(x,i,q,a,1,h);
        }
        if(lo<0){
            int i=f;
            while(f-i>lo&&!at(x,i+1).in[h]&&!lip(x,i))i++;
            if(f-i>lo)land(x,i,q,a,-1,h);
        }
    }
}
void swept(int x,int y,int q,Sky a){
    trans[1]++;
    req(x<=192,"horizontal range");
    if(x<47)return;
    lastTab.put(address(x,y,q,a,2),a,parent);
}
void side(int x,int y,int q,int s,Sky a){
    a.zeroX();auto&t=at(x,y);
    // A real obstruction can make the returned deposit; exact free steps cannot.
    if(a.leg&&!t.in[1]&&rock(x+s,y,1)&&!rock(x+s,y)&&dash(q)&&a.ground){
        Sky w=a;w.shortOnly();swept(x,y,q,w);
    }
    if(dash(q)&&q!=F&&a.u>=0&&a.d>=0){
        for(int h=0;h<=1;h++)if(a.allows(h)&&!t.in[h]&&rock(x+s,y,h)){
            for(int v:{1,-1})for(int j=1;j<=4;j++){
                int b=y+j*v;
                if(rock(x+s,b,h)||!rock(x+s,b-v,h))continue;
                int i=y;
                while(i!=b&&!at(x,i+v).in[h]&&!(v>0&&lip(x,i)))i+=v;
                Sky w=a;w.zap();w.vy(0);w.choose(h);
                if(i!=b)w.zeroY();
                int xp=at(x+s,i).in[h]?x:x+s;
                swept(xp,i,q,w);
            }
        }
    }
    a.save(s);a.vx(0);a.attack=a.extra=a.i2=0;
    swept(x,y,q,a);
}
void horizontal(int x,int y,int q,Sky a){
    use(a);
    auto& p=at(x,y);
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    int h0=!a.i1;
    req(min(x+hi,p.edge[h0][1])<=192,"main");
    for(int j=max(x+lo,p.edge[h0][0]);j<=min({192,x+hi,p.edge[h0][1]});j++){
        int d=j-x;
        Sky b=a;
        if(j<p.edge[1][0]||j>p.edge[1][1])b.leg=0;
        b.ax=cl(pos-d*Q,Q);b.bx=cl(neg+d*Q,Q);
        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        if(d<0)b.r=cl(b.r,0);
        if(d>0)b.l=cl(b.l,0);
        // Free move, exact sign nonzero even if the interval end
        // rounds to zero. Do not offer opposite big loans for use.
        if((mode&8192)&&d&&!a.refund){
            b.drop(d<0?1:-1);
        }else if((mode&64)&&d&&(levelId!=2||j<104||j>136)){
            auto ww=d<0?b.wr:b.wl;
            for(int k=0;k<4;k++)ww[k]=cl(ww[k],abs(d)>6?0:170*XS);
        }
        swept(j,y,q,b);
    }
    for(int k:{0,1}){
        for(int h=h0;h<=int(a.leg);h++){
            int b=p.edge[h][k];
            if(h&&a.i1&&b==p.edge[0][k])continue;
            if(k?b>=x+hi:b<=x+lo)continue;
            if(b<46)continue;
            req(b<=192,"crash");
            Sky v=a;
            if(abs(b-x)>6)v.drop(k?-1:1);
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
void pose(int x,int f,int q,Sky a){
    if(min(f,zone)>EV+1+4*(stopAt-day+1)||at(x,f).in[0])return;
    if(at(x,f).in[1])a.leg=0;
    else if(a.d>0&&!a.ground)a.leg=1;
    if(!a.i1&&!a.leg)return;
    firstTab.put(address(x,f,q,a,1),a,parent);
}
void settleSnap(int x,int f,int q,Sky a){
    req(x<=172,"pre");
    trans[0]++;
    pose(x,f,q,a);
    if((q==F||a.extra||q==R)&&!a.ground&&at(x,f).snap){
        for(int h=0;h<=int(!at(x,f).in[1]);h++)if(a.allows(h)){
            int y=f;
            while(y<f+3&&!at(x,y+1).in[h]&&!lip(x,y))y++;
            Sky b=a;b.choose(h);
            if(y!=f+3)b.zeroY();
            pose(x,y,q,b);
        }
    }
}

void prepare(int x,int f,int q,Sky a){
    if(a.ground||a.u<0||!overlay(x,f,1)){
        settleSnap(x,f,q,a);return;
    }
    // If climbing up is not certain, explicitly allow a frame without drift.
    if(q==C)settleSnap(x,f,q,a);
    for(int h=0;h<=1;h++)if(a.allows(h)){
        Sky m=a;m.choose(h);
        if(!overlay(x,f,h)){
            settleSnap(x,f,q,m);continue;
        }
        if(a.d>0){
            Sky r=m;r.u=min(int(a.u),0);settleSnap(x,f,q,r);
        }
        m.d=min(0,int(a.d));
        for(int rise:{0,1}){
            int up=m.ay+2401-Q*rise,dn=m.by-2399+Q*rise;
            if(up<0||dn<0)continue;
            Sky s=m;s.ay=cl(up,Q);s.by=cl(dn,Q);
            if(rise&&rock(x,f-1,h)){
                s.zeroY();settleSnap(x,f,q,s);
            }else settleSnap(x,f-rise,q,s);
        }
    }
}

// Unknown directional input is an interval; chronology and surface predicates
// are applied before joining alternatives.
int friction(int v,bool floor){
    return floor?xslope[HI+v].floor:xslope[HI+v].air;
}
void after(int x,int y,Sky p,int i,bool fromGrip=false){
    p.attack=p.extra=p.i2=p.grace=0;p.refund=fromGrip?12:0;p.nojump();
    if(i==0){p.jump=11;p.vy(105*YS);}
    if(i==1){p.half=11;p.vy(3150);p.tall();}
    if(i==2){p.high=14;p.vy(160*YS);p.tall();}
    prepare(x,y,N,p);
}
void airborne(int x,int y,Sky p){
    // This room has no wind, water, or vertical LiftBoost.
    Sky b=p;b.nojump();
    if(!b.ground){
        // Approach, including weak gravity on a held apex and optional wall slide.
        b.u=max(min(-20*YS+1,int(p.u)+901),int(p.u)-899);
        if(p.u>=-2401&&p.d>=-2401)b.u=max(int(b.u),min(2401,int(p.u))-449);
        b.d=min(240*YS,int(p.d)+901);
    }
    if(p.jump||p.high||p.half||(p.kick&127)){
        for(int n:{105*YS,160*YS,3150,185*YS}){
            int count=n==105*YS?p.jump:n==160*YS?p.high:n==3150?p.half:(p.kick&127);
            if(!count)continue;
            Sky c=b;c.u=max(int(b.u),n);c.d=min(int(b.d),-n);
            (n==105*YS?c.jump:n==160*YS?c.high:n==3150?c.half:c.kick)=count-1;
            c.kick|=p.kick&128;
            prepare(x,y,N,c);
        }
    }
    prepare(x,y,N,b);
}
void groundedClimb(int x,int y,Sky v){
    Sky s=v;s.vx(0);s.zap();s.ageJump();
    s.u=45*YS+2;s.d=80*YS+1;
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    prepare(x,y,N,s);
    // A hop does not erase a stronger previous vertical lease.
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;
    prepare(x,y,N,s);
}
void normal(int x,int y,Sky a,int q,bool grace){
    auto &cell=at(x,y);
    if(a.charged&&a.clk==12){
        Sky w=a;w.attack=w.i2=0;w.extra=18;w.clk=w.charged=w.refund=w.hop=w.mark=0;
        w.ageJump();w.either();
        w.vy(0);w.zap();prepare(x,y,F,w);
    }
    // Release and climb. If Climb has lost its wall then a no-grab jump
    // can still fire; a full rider cannot accelerate in this chamber.
    if(q==C){
        groundedClimb(x,y,a);
        a.fresh(130*XS);a.zap();a.leg=1;
        after(x,y,a,0,true);
        return;
    }
    if(a.d>=0&&a.leg){
        for(int i=0;i<=2;i++){
            if(rock(x,y-i,1))break;
            for(int k:{0,1}){
                int d=k?1:-1;
                if(!rock(x+d*2,y-i,1))continue;
                int pos=x;while(pos!=x+2*d&&!rock(pos+d,y-i,1))pos+=d;
                if(rock(pos,y-i,1))continue;
                Sky w=a;w.vx(0);w.u=0;w.d=min(48*YS+1,(a.d+4)/5+int(a.d>0));
                w.tall();w.ageJump();w.zap();w.refund=w.hop=0;
                prepare(pos,y-i,C,w);
            }
        }
    }
    Sky b=a;
    b.l=friction(a.l,a.ground);b.r=friction(a.r,a.ground);
    if(a.ground){
        b.i1=1;
        if(!cell.in[1])b.leg=1;
        else if(a.r>=0&&a.l>=0)b.freeX();
    }else if(a.d>=0&&(cell.can1[0]||cell.can1[1])&&!cell.in[1])b.leg=1;
    airborne(x,y,b);
    if(grace){
        Sky z=b;
        z.l=add(b.l,240);z.r=add(b.r,240);
        after(x,y,z,0);
    }
    if(!cell.in[1]&&!a.ground)for(int k:{0,1}){
        int sign=k?-1:1;
        bool acc=a.attack&&cell.can5[k];
        bool shortWall=b.i1&&(rock(x-3*sign,y)||(acc&&rock(x-5*sign,y)));
        if(!b.leg&&!shortWall)continue;
        if(acc){
            Sky z=a;z.vx(sign*170*XS);z.zap();
            after(x,y,z,2);
        }
        if(!cell.can3[k]&&!acc)continue;
        Sky z=b;
        z.vx(sign*130*XS);z.tall();after(x,y,z,0);
        // A neutral CJ creates a possible refund, but consumes no +40.
        z=b;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=z.i2=0;z.nojump();
        z.r=xslope[HI+a.r].quiet;z.l=xslope[HI+a.l].quiet;
        z.vy(105*YS);z.jump=11;
        prepare(x,y,N,z);
        z=b;z.i1=shortWall;
        if(!a.leg&&!rock(x-sign,y))z.leg=0;
        if(!z.leg&&!z.i1)continue;
        if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
        else {z.l=add(z.l,240);z.r=add(z.r,-240);}
        after(x,y,z,0);
    }
    if(a.ground&&cell.in[1]&&a.r>=0&&a.l>=0){
        for(int d:{-1,1}){
            bool clear=false;
            for(int i=1;i<=4;i++)clear|=!rock(x+i*d,y,1);
            if(clear&&!rock(x+d,y)){
                Sky w=a;w.freeX();w.fresh(170*XS);w.either();
                airborne(x+d,y,w);after(x+d,y,w,0);
            }
        }
    }
}
void inDash(int x,int y,Sky a,int q,bool grace){
    auto &t=at(x,y);
    // DashUpdate precedes this tick's coroutine; a request can be
    // cancelled even prior to receiving its first full velocity.
    Sky active=a;
    if(q==F)active.vx(0);
    if(!t.in[1]){
        if((q==F||q==R)&&grace){
            Sky z=active;z.tall();
            for(int s:{1,-1}){
                if(active.leg){z.vx(s*260*XS);after(x,y,z,0);}
                if(active.i1){z.vx(s*325*XS);after(x,y,z,1);}
            }
        }
        for(int k:{0,1}){
            int sign=k?-1:1;
            if(belted(q)){
                if(t.can5[k]&&(active.leg||rock(x-sign*5,y))){
                    Sky z=a;z.zap();z.vx(sign*170*XS);
                    after(x,y,z,2);
                }
                continue;
            }
            bool shortWall=active.i1&&rock(x-sign*3,y);
            if(!t.can3[k]||(!active.leg&&!shortWall))continue;
            Sky z=active;z.tall();z.vx(sign*130*XS);
            after(x,y,z,0);
            z=active;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=z.i2=0;z.nojump();
            z.vy(105*YS);z.jump=11;
            prepare(x,y,N,z);
            z=active;z.i1=shortWall;
            if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
            else {z.l=add(z.l,240);z.r=add(z.r,-240);}
            after(x,y,z,0);
        }
    }
    a.ageJump();
    if(q==F){
        // Direction is freely selectable. No holdable or dream actions.
        Sky z=a;z.vx(0);z.vy(240*YS);z.attack=17;z.extra=0;
        prepare(x,y,U,z);
        z.vy(-240*YS);z.attack=0;z.i2=17;prepare(x,y,D,z);
        for(int sign:{1,-1}){
            int mx=sign>0?a.r:a.l;
            auto speed=[&](Sky& h,int upper,int lower){
                if(sign>0){h.r=upper;h.l=-lower;}
                else {h.l=upper;h.r=-lower;}
            };
            Sky v=a;v.extra=v.attack=0;v.i2=17;
            speed(v,max(1019,mx),1018);
            v.u=10183;v.d=-10182;prepare(x,y,B,v);
            v.u=-10182;v.d=10183;v.mark=1;
            if(!v.ground)prepare(x,y,S,v);
            v.vy(0);v.mark=v.i2=0;v.extra=17;
            if(v.ground){
                speed(v,mul(max(1019,mx)),1221);
                Sky g=v;g.shortOnly();prepare(x,y,R,g);
            }
            speed(v,max(1440,mx),1440);
            prepare(x,y,R,v);
        }
        return;
    }
    if(a.clk<11){
        prepare(x,y,q,a);
        return;
    }
    if(belted(q)){a.vx(0);a.vy(120*YS);}
    if(q==B||q==L){
        a.r=679;a.l=-678;a.u=5092;a.d=-5091;
        prepare(x,y,N,a);swap(a.r,a.l);
    }
    if(q==R){
        a.vx(160*XS);a.vy(0);prepare(x,y,N,a);a.vx(-160*XS);
    }
    prepare(x,y,N,a);
}
uint8_t dec(int n){return n?uint8_t(n-1):0;}
void bankUnit(int x,int y,int q,Sky b){
    use(b);
    auto &t=at(x,y);
    if(b.refund)b.reverse(130*XS);
    b.refund=dec(b.refund);
    for(int s:{-1,1}){
        int16_t& val=s==1?b.r:b.l;
        int16_t *w=s==1?b.wr:b.wl;
        if(val<0){b.drop(s);continue;}
        if(w[0]&&!rock(x+s,y,!b.i1)){
            val=max(val,w[0]);
            int16_t& opp=s==1?b.l:b.r;
            opp=max<int>(0,opp);
        }
        if(t.can1[s==1]&&(b.leg||rock(x+s,y))){
            for(int k=0;k<3;k++)w[k]=w[k+1];
            w[3]=0;
        }else b.drop(s);
    }
    if(b.hop){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);b.i2=dec(b.i2);
    for(int gr=0;gr<=1;gr++){
        Sky a=b;
        if(gr){
            if(!t.floor||a.d<0||t.poison)continue;
            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;
            if(!t.poison&&b.clk>=6)a.charged=1;
        }else{
            if(t.floor&&a.u<=0)continue;
            a.ground=0;a.grace=dec(b.grace);
        }
        bool grace=gr||b.grace;
        if(dash(q)){
            // DashUpdate aligns BEFORE checking super/wall taps or changing angle.
            int py=boardAt(x,y);
            if((q==F||q==R)&&y>py&&y<=py+6){
                inDash(x,py,a,q,grace);
            }else inDash(x,y,a,q,grace);
        }else normal(x,y,a,q,grace);
    }
}


void still(int x,int y,int q,Sky a){
    if(a.i1){auto b=a;b.shortOnly();bankUnit(x,y,q,b);}
    if(a.leg){auto b=a;b.tall();bankUnit(x,y,q,b);}
}
void bank(int x,int y,int q,Sky a){
    still(x,y,q,a);
    if(y>=112){
        for(int u=y+1;u<=min(133,y+8);u++){
            if(rock(x,u))break;
            auto b=a;
            if(rock(x,u,1))b.leg=0;
            if(b.i1||b.leg)still(x,u,q,b);
        }
    }
}
void drive(){
    fill(begin(gauge),end(gauge),0);
    firstTab.wipe();lastTab.wipe();dst->wipe();
    openDay(*src);
    for(unsigned i=0;i<src->z.size();i++){
        cutDay(0);
        auto &z=src->z[i];K k=z.id;
        parent=i;inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);
    }
    cutDay(0);
    for(auto &z:firstTab.z){
        cutDay(1);
        K k=z.id;parent=z.prev;inlet=k>>63;
        horizontal(X(k),Y(k),phase(k),z.a);
    }
    cutDay(1);
    for(auto &z:lastTab.z){
        cutDay(2);
        K k=z.id;parent=z.prev;inlet=k>>63;
        vertical(X(k),Y(k),phase(k),z.a);
    }
    cutDay(2);
    if(recordArcs)for(auto &z:here->edge)z.seal();
}
void record(){
    vector<uint64_t> h;h.reserve(src->z.size());
    for(auto &z:src->z)h.push_back(((K)z.prev<<32)|(z.id&0xffffffff));
    story.push_back(move(h));
}
void goal(){
    cout<<"Goal "<<day<<" ";print(finalKey,finalA);cout<<endl;
    if(!history)return;
    unsigned j=victory;
    for(int k=day-1;k>=0;k--){
        uint64_t i=story[k].at(j);
        cout<<"s "<<k<<' '<<X(i)<<' '<<Y(i)<<' '<<phase(i)<<' '<<(i>>21&1)<<' '<<(i>>22&15)<<' '<<(i>>26&63)<<'\n';
        j=i>>32;
    }
}

constexpr char entryType='K';
void launch(){
    for(int x=52;x<=164;x++)for(int y=129;y<=133;y++){
        if(rock(x,y))continue;
        for(int fast=0;fast<2;fast++){
        Sky a{};a.either();a.charged=1;a.freeX();a.freeY();
        a.fresh(HI);a.grace=5;
        for(int i=0;i<4;i++)a.wr[i]=a.wl[i]=HI;
        a.refund=12;a.attack=a.extra=a.i2=18;a.hop=1;
        a.clk=12;a.jump=a.half=11;a.high=14;a.kick=11;
        a.d=240*YS;
        a.u=fast?120*YS:160*YS;
        a.kick=0;
        if(fast){a.high=a.attack=0;}
        else{
            a.fresh(240*XS);
            for(int j=0;j<4;j++)a.wl[j]=a.wr[j]=240*XS;
        }
        a.mark=0;
        src->put(address(x,y,N,a,0),a,0);
        a.mark=1;
        src->put(address(x,y,N,a,0),a,0);
        src->put(address(x,y,C,a,0),a,0);
        a.mark=0;
        src->put(address(x,y,C,a,0),a,0);
        a.clk=0;a.vy(0);
        src->put(address(x,y,F,a,0),a,0);
        for(int age=1;age<=10;age++){
            auto b=a;b.clk=age;
            src->put(address(x,y,R,b,0),b,0);
            src->put(address(x,y,L,b,0),b,0);
            b.u=170*YS;b.d=0;
            src->put(address(x,y,B,b,0),b,0);
            b.u=0;b.d=170*YS;b.mark=1;
            src->put(address(x,y,S,b,0),b,0);
            b.mark=0;b.vx(0);b.zap();
            b.d=240*YS;
            src->put(address(x,y,D,b,0),b,0);
            b.vy(240*YS);src->put(address(x,y,U,b,0),b,0);
            b.vy(0);src->put(address(x,y,T,b,0),b,0);
        }
        }
    }
}
#ifndef PROFILE
int main(int argc,char **argv){
    req(argc>=4,"arg");ifstream f(argv[1]);make_board(f);
    stopAt=atoi(argv[2]);mode=atoi(argv[3]);history=argc>4&&atoi(argv[4]);
    req(stopAt>1&&stopAt<=200,"time");
    Tank u,v;src=&u;dst=&v;launch();
    if(argc>5&&string(argv[5])!="-"){
        storeLens.open(argv[5],ios::binary);
        recordArcs=true;dag.resize(stopAt+1);
        req(!history&&storeLens.good(),"create lens");
    }
    if(argc>6&&string(argv[6])!="-"){
        readLens.open(argv[6],ios::binary);req(readLens.good(),"input lens");
        liveMask.resize(floorSize);
    }
    for(day=1;day<=stopAt;day++){
        if(history)record();
        drive();
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size()<<' ';
        for(auto j:gauge)cout<<j<<' ';
        for(auto j:trans)cout<<j<<' ';
        cout<<endl;
        if(victory>=0){goal();if(!recordArcs)return 0;victory=-1;}
        if(dst->z.empty()&&!recordArcs)break;
        swap(src,dst);
    }
    if(recordArcs)finishArcs(src->z.size());
    else cout<<"excluded "<<stopAt<<endl;
}
#endif
~~~~~~

<a id="src-pivot8-py"></a>
## pivot8.py

[回到本节](README.md)

~~~~~~python
from anchors_track import *
def stern(v,body=False):
    s=v.source
    # Split the posture before release. A wall to the left cannot stand the
    # player up on the right-moving CJ through wallSlide.
    s=chan.inject(s,'void bank(int x,int y,int q,Sky b){','void bankUnit(int x,int y,int q,Sky b){')
    s=chan.inject(s,'void drive(){','''
void bank(int x,int y,int q,Sky a){
    if(a.i1){auto b=a;b.shortOnly();bankUnit(x,y,q,b);}
    if(a.leg){auto b=a;b.tall();bankUnit(x,y,q,b);}
}
void drive(){''')
    # remove impossible stance change for CJ if it requires previous
    # standing or wallSlide into a surface that the duck body cannot touch.
    s=chan.inject(s,'''        z=b;z.i1=shortWall;
        if(k){z.r=add''','''        z=b;z.i1=shortWall;
        if(!a.leg&&!rock(x-sign,y))z.leg=0;
        if(!z.leg&&!z.i1)continue;
        if(k){z.r=add''')
    # disambiguate an active gain, otherwise tag merging is permissive.
    s=chan.inject(s,'    if(day<=6)key', '''    if(x<=80&&y<88){
        if(a.u>0&&a.d>=0)key|=K(1)<<58;
        if(a.grace)key|=K(1)<<59;
        if(a.r>=1600)key|=K(1)<<60;
        if(a.i1)key|=K(1)<<61;
        if(a.leg)key|=K(1)<<57;
    }
    if(day<=6)key''')
    return Scheme(v.tag,0,v.mode,s)
if __name__=='__main__':
    craft('east04',stern(slope()),650)
~~~~~~

<a id="src-rail-bill-py"></a>
## rail_bill.py

[回到本节](README.md)

~~~~~~python
"""8b. Dates from the certified upper-band door, not a candidate control word.
Prices in H = g - 2*min(0,rY); milliseconds are converted only at chapter end."""
from skiff8 import *
import math
from fractions import Fraction as Rat
def samples8():
    path=P/'gateway/zipaudit.ps1'
    pts=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(path)],capture_output=True,
                    text=True,check=True,timeout=45).stdout)
    z=[Rat(str(v['e'])) for v in pts if v['s']==2]
    old=cert('keel8')['motor']
    need(len(z)==31 and z[0]==0 and z[-1]==1 and sh(path)==old['source'],'stroke')
    rows=[]
    for l,arm in [(48,18),(56,23)]:
        h=[math.floor(t*l+Rat(33,64)) for t in z]
        low=[math.floor(t*l+Rat(31,64)) for t in z]
        v=[0]+[math.ceil(60*(l*(q-p)+Rat(1,32)))for p,q in zip(z,z[1:])]
        need(h==old['phase'][str(l)] and low==sorted(low) and v==sorted(v),'motion')
        if l==56:need(v[1:]==old['rates'],'rate')
        rows.append(dict(stroke=l,arm=arm,low=low,high=h,rate=v,zero=arm+7))
    return rows
def holes():
    # The first empty vertical column to the right of the shaft need
    # not have a rock anywhere overhead. Test a closed slab instead.
    _,r,a,F=atlas()
    def clear(x,g):
        return all((i//8,j//8)not in F for i in range(x-4,x+4)for j in range(-g-11,-g))
    spans=[[3148,3188],[3236,3292]]
    for l,q in spans:
        for x in range(l-1,q+2):
            need(all(clear(x,h)for h in range(1726,1798)),('slab',x))
    return spans
def growth(j,T,body,delay=0):
    l,hi,lo,s,b=map(body.get,('stroke','high','low','rate','zero'))
    b-=delay
    phase=max(0,min(j-b,30))
    finish=max(0,min(T-b,j+12-b,30))
    top=1808-l+hi[phase]
    drift=max(hi[min(k+13,finish)]-lo[k] for k in range(phase+1))
    return [phase,top,drift,max(s[:phase+1])]
def transport(r,T=58,due=24,delay=0):
    c=cert('arcade6')['movement']['clock']
    table=[]
    for j in range(due,T+1):
        u=[growth(j,T,body,delay)for body in r]
        _,high,extra,boost=map(max,zip(*u))
        base=high+1+extra+5*(high>1797)
        v=min(291,161+boost)
        n=T+1-j
        hot=max(4001,min(5000,(2000*v+59)//60-4000+2))
        gain=c[n] if v<=185 else n*hot
        table.append([j,u,base,v,n,hot,gain,1000*base+gain])
    return table
def rails8():
    c=cert('arcade6')['movement']['clock']
    v=[0]*12
    for x in c:
        need(max(v)==x,'calendar')
        v=daily(v)
    r=samples8()
    w=transport(r)
    top=lambda t:max(row[-1] for row in t)
    need(top(w)<1899000 and top(transport(r,59))>=1899000,'price')
    need(25+1==r[0]['zero']+1 and r[1]['zero']==30 and 58<26+30+29,'latency and coast')
    # No later direct interactions. First possible changed static collider
    # phase 3 on A; allow a 10-pixel probe above either moving top.
    z=[]
    for j in range(28,59):
        u=max(growth(j,58,v)[1]for v in r)
        z.append([j,u,c[59-j],1000*(u+1+10)+c[59-j]])
    need(top(z)<1899000 and c[26]+1803000<1899000,'dry gap')
    return dict(cars=r,clearance=holes(),direct=w,void=z,mechanical=top(w),inert=top(z),
        testNext=top(transport(r,59)),early=top(transport(r,due=23)),shift=top(transport(r,delay=1)))
if __name__=='__main__':
    a=rails8()
    print(max(a['direct'],key=lambda row:row[-1]),max(a['void'],key=lambda row:row[-1]))
    print([a[k] for k in ('testNext','early','shift')])
~~~~~~

<a id="src-receiver8-py"></a>
## receiver8.py

[回到本节](README.md)

~~~~~~python
"""From a closed high band to the two motors. Clock is the actual receiving room's action age."""
from anchor_seal import *
def city8(tag=None,origin=None):
    _,r,_,tiles=atlas()
    layer=set(tiles)
    for z in r['8b']['entities']:
        if z['type']=='zipMover':
            x=z['x']//8
            for a in range(x,x+z['width']//8):
                for b in range(z['y']//8,z['y']//8+2):layer.add((a,b))
    p=origin if origin else AN/'first8.clean'
    a=[west(p),'0']
    a+=[''.join('1'if (i,j)in layer else '0'for i in range(372,434))for j in range(-245,-206)]
    return '\n'.join(a)+'\n'
def fixed8():
    a=flat(su.contour())
    a=between(a,'    if(y>=240||x<20)','    Meta &m=at(x,y);','''    if(y>227||x<20)return;
    req(y>=24 && x<=332,"sealed");
''')
    a=between(a,'    if(x>=99)census','    trans[2]++;','''    int h=1936-y;
    bool A=(x>=148&&x<=188&&h<=1760&&h>=1734);
    bool B=(x>=236&&x<=292&&h<=1752&&h>=1726);
    census(0,x);
    census(1,227-y);
    if(A)census(2,x);
    if(B)census(3,x);
    if(x>=268)census(4,227-y);
    if(x>=268&&a.charged)census(5,227-y);
    if(x>=148)census(6,227-y);
    if(x>=236)census(7,227-y);
    if(x>=236)census(8,max(int(a.r),int(a.wr[0])));
    if(x>=148)census(9,max(int(a.r),int(a.wr[0])));
''')
    a=chan.inject(a,'    if(false){','    if(y<=37){')
    a=chan.inject(a,'void early(int x,int y,int q,Sky a){','''void early(int x,int y,int q,Sky a){
    req(false,"no east");
''')
    a=chan.inject(a,'for(int n:{105*YS,160*YS,3150,120*YS})','for(int n:{105*YS,160*YS,3150,185*YS})')
    return a
BOARD=r'''
constexpr char entryType='P';
int roll(int x,int z){return int(floor(double(x)/z+0.5))*z;}
void launch(){
    ifstream inp(loadPath,ios::binary);
    req(inp.good(),"input");
    for(int i=0;i<COUNT;i++){
        Sky v{};K k;
        inp.read((char*)&k,8);
        inp.read((char*)&v,48);
        req(inp.good(),"complete input");
        int x=max(20,X(k)-160),y=Y(k)+48,q=phase(k);
        req(x<=24&&y<=128&&y>=102&&!rock(x,y),"door");
        v.zeroX();v.zeroY();v.charged=1;v.grace=v.ground=0;
        v.r=roll(v.r,XS);v.l=roll(v.l,XS);
        v.u=roll(v.u,YS);v.d=roll(v.d,YS);
        src->put(address(x,y,q,v,0),v,0);
    }
    req(inp.peek()==EOF,"extra bytes");
}
'''
def adddoor(a,n=30398):
    a=chan.inject(a,'void make_board(ifstream &f){','''string loadPath;
void make_board(ifstream &f){ f>>loadPath;''')
    return between(a,'constexpr char entryType','#ifndef PROFILE',BOARD.replace('COUNT',str(n)))
def entry8(n=30,mode=67,key=None,add=adddoor):
    s=add(fixed8())
    s=su.clip(s)
    if key:s=su.pcode(s,key)
    return Scheme('open8',n,mode,s)
if __name__=='__main__':probe(sys.argv[1],entry8(*map(int,sys.argv[2:])),city8,dest=AN,hist=False)
~~~~~~

<a id="src-shore8-py"></a>
## shore8.py

[回到本节](README.md)

~~~~~~python
"""Unmoved prefix plus a final eastern alignment. Triples pay the same date only once."""
from receiver8 import *
def raise8(n=58,m=67,key=None,fee=27,ma=15,mb=21,mut=None):
    # Static case either too early sensors OR reaches the goal without ever
    # needing different physics from the background. No pressure on sensors.
    z=entry8(n,m,key)
    s=z.source
    s=between(s,'    if(y<=37){','    if(!permitted(x,y,q,a))return;','')
    s=chan.inject(s,'    int h=1936-y;',f'''    int h=1936-y;''')
    s=chan.inject(s,'    census(0,x);',f'''    if((A&&day<{ma})||(B&&day<{mb})||y<=37){{
        terminal();
        if(victory<0){{victory=parent;finalKey=key;finalA=a;}}
    }}
    if(y<=37)return;
    census(0,x);''')
    # Ensure terminal is never hidden solely by a hashtable cover test.
    s=chan.inject(s,'    if(!permitted(x,y,q,a))return;','')
    # Use only pressure on horizons after both early activation cutoffs.
    s=chan.inject(s,'    trans[2]++;',f'''    if(!permitted(x,y,q,a))return;
    int cap=max({ma},{mb})-1;
    const int n=stopAt-day;
    if(day>=cap){{
        if(1000*(y-38)>4001*n)return;
        if(x<268){{
            int high=n-{fee}+1;
            if(high<=0)return;
            if(high<=18){{
                int u=max(1950,int(a.r));
                for(auto v:a.wr)u=max(u,int(v));
                int k=high<=12?148:179;
                if(u<HI&&(268-x-6*high)*72000LL>1LL*k*high*(2*u+246*(high+1)))return;
            }}
        }}
    }}
    trans[2]++;''')
    if mut:s=mut(s)
    return Scheme(z.tag,n,m,s)
sw.su.rules['swell8']=r'''
    if(x>=72)flags|=1+2;
    if(channel>=1290){
        flags|=32;
        if(x>=66&&x<=128)flags|=128;
        if(x>=147&&x<240)flags|=4;
    }
'''
def shoreA(k):
    if k=='a':return raise8(),None
    if k=='b':return raise8(key='swell8'),'a'
    raise ValueError(k)
sea=AN/'sea'
def shoreRun(k,mode='both',san=False):
    s,p=shoreA(k)
    return go(k,s,city8,p,sea,mode,san,timeout=480)
if __name__=='__main__':shoreRun(*sys.argv[1:])
~~~~~~

<a id="src-skiff8-py"></a>
## skiff8.py

[回到本节](README.md)

~~~~~~python
"""Separate assertions on first activation. Never apply a necessary height mask to the mover starts."""
from shore8 import *
def horse8(z,cut):
    return chan.inject(z,'    if(y<=37){',cut)
def sensor8(m=67,key=None,arm=19,hook=20,east=23,limit=23,heat=1751,force=0):
    need(max(arm,hook,east)<=limit,'short')
    z=entry8(limit-1,m,key)
    a=z.source
    a=between(a,'    if(y<=37){','    if(!permitted(x,y,q,a))return;','')
    # Mark contact observations before any pruning.
    a=chan.inject(a,'    if(!permitted(x,y,q,a))return;','')
    a=chan.inject(a,'    census(0,x);',f'''    if((A&&(x==148||x==188||h==1760)&&day<{arm})||
       (q==C&&(x==148||x==188)&&h>={heat}&&h<=1760&&day<{hook})||
       (B&&day<{east})||y<=37){{
        terminal();
        if(victory<0){{victory=parent;finalKey=key;finalA=a;}}
    }}
    if(y<=37)return;
    if(!permitted(x,y,q,a))return;
    census(0,x);''')
    return Scheme('open8',z.ticks,m,a)
su.rules['pre8']=su.rules['swell8']+r'''
    if(channel>=1800)flags|=128+16;
    if(day<=8)flags|=8+16+4096;
'''
su.rules['pre8c']=su.rules['pre8']+r'''
    if(channel>=1500)flags|=8+4096+4;
    if(day<=14)flags|=1024+8+16;
'''
def stop8(k):
    if k=='s':return sensor8(),None
    if k=='t':return sensor8(key='swell8'),'s'
    if k=='u':return sensor8(key='pre8'),'t'
    if k=='v':return sensor8(key='pre8c'),'u'
    if k=='w':return sensor8(key='pre8c',arm=18,hook=19),'v'
    if k=='n':
        def fresh(a):
            return between(a,'void launch(){','#ifndef PROFILE',r'''void launch(){
    blank=false;Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();
    a.clk=12;
    req(!rock(24,128,1),"cold");
    src->put(address(24,128,N,a,0),a,0);
}
''')
        return raise8(n=32,ma=18,mb=23,mut=fresh),None
    raise ValueError(k)
def monitor8(k,mode='both',san=False):
    s,p=stop8(k)
    return go(k,s,city8,p,sea,mode,san,timeout=480)
if __name__=='__main__':
    for k in sys.argv[1:]:
        r=monitor8(k)
        if not r['data']['first']:break
~~~~~~

<a id="src-skiff-probe-py"></a>
## skiff_probe.py

[回到本节](README.md)

~~~~~~python
"""Only filmed controls go into /sim. Samples below feed an over-approximation, never the game."""
from rail_bill import *
import contact8 as co
import struct
def scan8():
    g=co.g
    words=g.sim.expand(g.join(g.ROW))
    m=co.video
    base=read(g.START)['frame']
    t,u=[read(m.game(k))['frame']-base for k in ('8','8b')]
    w,q=[g.sim.expand(g.ROW[k])for k in (11,12)]
    need(t+len(w)+40==u and words[t:t+len(w)]==w and words[u:u+len(q)]==q,'raw split')
    bill=[dict(inputs=g.sim.compress(words[:v]),time=True,player=True,rows='last',
           stop_on_room=False)for v in (u-40,u)]
    bill.append(dict(inputs=g.sim.compress(words),time=True,stop_on_room=False,track=['ZipMover']))
    before,after,film=g.runs(bill)
    need([v['time']//170000 for v in [before,after,film]]==[1670,1710,2887]and
        film['events'][-1][1:]==['cutscene','end_city'],'whole input')
    door=[m.S.real(p['player'])for p in (before,after)]
    need(door[0][:7]==[3017,-1820,0,1683,-1682,6300,-6300] and door[0][29]==0 and
         door[1][:7]==[3020,-1820,0,1680,-1680,6300,-6300]and door[1][29]==1,'paid transfer')
    raw=(AN/'first8.clean').read_bytes();cover=[0,0]
    for i in range(0,len(raw),56):
        k,*v=struct.unpack_from('<Q16h16B',raw,i)
        x=2840+(k&511);y=((k>>9)&255)-1888
        if (x,y,(k>>17)&15)!=tuple(door[0][:3]):continue
        if v[18]!=door[0][21] or any(a<b for a,b in zip(v,door[0][3:],strict=True)):continue
        cover[0]+=1
        v[4:8]=[1800]*4;v[17]=v[25]=0;v[26]=1
        for j,r in enumerate((6,6,60,60)):v[j]=(v[j]+r//2)//r*r
        need(door[1][:2]==[max(3020,x),y]and all(a>=b for a,b in zip(v,door[1][3:],strict=True)),'after side')
        cover[1]+=1
    need(min(cover)>0,'real door')
    edit=['','R','L','G','R,G','L,G','D','L,D','R,D','R,G,U','R,J,G','R,K','J,L','J,K','J,K,G',
           'U,X','U,Z','R,Z','R,D,X','L,D,X','R,U,X','L,U,Z','R,J,X','U,G','G,J','G,K']
    attempts={};motion=None
    for k,p,j,fee in [('8',w,t,1572),('8b',q,u,1710)]:
        ctrl=dict(inputs=g.sim.compress(p),time=True,track=['ZipMover','FallingBlock'])
        f=next(m.bat(k,[ctrl]))
        need(f['frames']==film['frames'][j:j+len(p)]and f['stop']=='room','prefix match')
        if k=='8b':
            motion=sorted([v[0][1],next(t//170000 for t,x in zip(f['times'],v)if x[2]!=v[0][2])]
                 for name,v in f['tracked'].items()if 'ZipMover@8b#'in name)
            need(motion==[[3152,37],[3240,50]],'actual movement')
        else:need(all(r[2]==-1800 for r in co.plate(f)),'quiet')
        dates=[0]+[h//170000 for h in f['times']];jobs=[];codes=[]
        for r,d in enumerate(dates[1:]):
            if d==dates[r]or k=='8b' and d>=35:continue
            alter=(k=='8b'or film['frames'][j+r][1]>=2890)
            for i,b in enumerate(dict.fromkeys([p[r]]+(edit if alter else []))):
                jobs.append(dict(inputs=g.sim.compress(p[:r]+[b]),time=True,player=True,rows='last'))
                codes.append((d,i))
        prev={} if k=='8'else{0:door[1]}
        targets={};counts=Counter()
        for r,(d,i)in zip(m.bat(k,jobs),codes,strict=True):
            if r['stop']=='death':
                need(i,'control death');counts['death']+=1;continue
            need(d*170000==r['time']and r['stop']in ('room','done'),'local price')
            a=r['player']
            if k=='8'and a['Position'][0]<2888:continue
            b=m.S.real(a)
            if not i:prev[d]=b
            if d-1 not in prev:continue
            c=prev[d-1]
            if k=='8'and (min(c[0],b[0])<2892 or max(c[1],b[1])>-1755 or b[0]>=3013):
                if b[0]>=3013:counts['exit']+=1
                continue
            counts['tested']+=1
            if c[2]==2:counts['request']+=1
            ox,oy=(2840,1888)if k=='8'else(3000,1936)
            target=tuple([d,0]+[c[0]-ox,c[1]+oy]+c[2:]+[b[0]-ox,b[1]+oy]+b[2:])
            targets.setdefault(target,i)
        attempts[k]=dict(rows=list(map(list,targets)),stats=dict(counts),fee=fee)
    return dict(files=[sh(x)for x in [g.EXE,g.START,g.MOVIE,m.game('8'),m.game('8b')]],
                door=door,cover=cover,motors=motion,test=attempts)
def testgrid(k,rows,damage=False):
    if k=='8':s=top8();mapdata=cornergrid()
    else:s=entry8();mapdata=city8()
    a=co.video.probe_code(s.source)
    if damage:a=chan.inject(a,'    if(a.charged&&a.clk==12){','    if(false&&a.charged&&a.clk==12){')
    with tempfile.TemporaryDirectory(dir=AN)as tmp:
        d=Path(tmp);f=d/'map';a0=d/'pairs'
        f.write_bytes(mapdata.encode())
        a0.write_bytes(''.join(' '.join(map(str,[i,*r]))+'\n'for i,r in enumerate(rows)).encode())
        try:y=wsl(chan.hall.compile(d,a),f,a0,str(s.mode),'full')
        except subprocess.CalledProcessError as x:
            log=AN/f'probe-compile-{time.time_ns()}.log'
            log.write_text(str(x.stderr)+'\n'+str(x.stdout),encoding='utf8')
            print(log.name,str(x.stderr)[:362]);raise
        row=y.strip().splitlines()[-1].split()
        if not(row[:2]==['tested',str(len(rows))] and int(row[3])>=0 and (int(row[3])>0)==damage):
            log=AN/f'probe-step-{time.time_ns()}.log'
            log.write_text(y,encoding='utf8');print(log.name,y[:373]);raise ValueError(row)
        return list(map(int,row[1::2]))
def probe8(d):
    return {k:[testgrid(k,o['rows'],i)for i in (False,True)]for k,o in d['test'].items()}
if __name__=='__main__':
    f=AN/'taps.json'
    if not f.is_file():keep(f,scan8(),True)
    d=read(f)
    print(d['cover'],d['motors'],[v['stats']for v in d['test'].values()])
    print(probe8(d))
~~~~~~

<a id="src-stamp8-py"></a>
## stamp8.py

[回到本节](README.md)

~~~~~~python
"""Auditing the inductive surface, arbitrary times and the monotone invoice."""
from west8 import *
import skiff_probe as sample8
import hashlib
def walls8():
    from functools import lru_cache
    _,rooms,attrs,F=atlas()
    out={}
    for k,left,right,low,hi in [('8',2892,3012,1755,1855),('8b',3020,3332,1709,1898)]:
        G=set(F)
        if k=='8b':
            for x,g,w in [(3152,1760,32),(3240,1752,48)]:
                G.update((i//8,-g//8+d)for i in range(x,x+w,8)for d in (0,1))
        @lru_cache(None)
        def free(x,h,t=6):
            return all((i,j)not in G for i in range((x-4)//8,(x+3)//8+1)for j in range((-h-t)//8,(-h-1)//8+1))
        pos=[(x,g)for g in range(low,hi+1)for x in range(left,right+1)if free(x,g)and
              (not free(x,g-1)or(k=='8'and g==1792 and 2901<=x<=2915))]
        need(all(free(*p,11)for p in pos),'stand at supports')
        a=rooms[k];v=attrs[k]
        need(not a['triggers']and not v.get('space',False)and v['windPattern']=='None'and not v['underwater'],'dry')
        out[k]=[a['x'],a['y'],a['width'],a['height'],a['spawns'],sorted(set(g for x,g in pos)),len(pos)]
        if k=='8':
            need(min(g for x,g in pos)>1776,'no early stand')
            need(all(not free(x,g)for x in range(3005,3036)for g in range(1661,1808)),'east')
            need(all(not free(x,g)for x in range(2877,2892)for g in range(1755,1862)),'lip')
            need(all(not free(x,g)or(1808<=g<=1834 and free(x-1,g))for x in range(3012,3033)
                    for g in range(1755,1863)),'side')
            need(all(free(x,g,h) or not free(3013,g,h)for h in (6,11)for g in range(1808,1835)
                       for x in range(3012,3026)),'body')
            need(all(not free(x,g) or not free(x,g+1)for x in (2884,)for g in range(1755,1864)),'unreachable')
        else:
            need(all(not free(3019,g)or 1808<=g<=1834 for g in range(1703,1905)),'west aperture')
            need(all(not free(2884,g)for g in range(1795,1846)),'west shoulder')
            need(all(not free(3332,g)for g in range(1709,1899)),'east shoulder')
    spawns=[[2720,-1704],[3008,-1808],[2960,-1680],[2908,-1792]]
    need(out['8']==[2696,-1856,320,180,spawns,[1792,1808],32],'8 cuts')
    for x in range(2716,2733):
        for h in range(1667,1683):
            cost=lambda p:(p[0]-x)**2+(p[1]+h)**2
            need(cost(spawns[0])<min(map(cost,spawns[1:])),'single selected spawn')
    need(out['8b']==[3016,-1904,320,180,[[3024,-1808]],[1752,1760,1792,1808,1872],166],'8b cuts')
    need([rooms['9z'][k]for k in ('x','width','y','height')]==[2696,320,-2048,192],'gap')
    j=sorted([z['x'],-z['y'],z['width']]for z in rooms['8']['entities']if z['type']=='jumpThru')
    need(j==[[2712,1704,24],[2896,1704,24],[2904,1792,8],[2936,1720,24],[2952,1680,16]],'plates')
    out['plates']=j
    return out
def basins():
    def bend(early,steps,snap):
        a=[early]
        for inc in steps:
            y=a[-1];m=y
            for p in [1680000,1704000,1720000,1792000]:
                if y>=p-19000:m=max(m,min(p+1000,y+1000))
                if snap and y>=p-6000:m=max(m,min(p+1000,y+7000))
            a.append(m+inc)
        return a
    hot=bend(1688000,[4001]*12,True)
    old=bend(1688000,[3170]*11+[3000,3000,2668,2168,2001,2001],False)
    left=bend(1759000,[4001]*4,True)
    need(max(hot+old)<1755000 and max(left)<=1776000 and 185-5*14<120,'supplies')
    return dict(hot=hot,old=old,left=left)
def invoice(spec):
    base=cert('sluice6')['bill']
    d=before.duel(spec)
    z=d['proof']['result'][0]
    K=base['first6']+base['toK']
    h=K+z;x,y=[h+v for v in base['after9']]
    need(y<=cert('fuse')['guard'],'window')
    sheet={**base,'mid':base['toK']+z,'first9':h,'lower':x,'west':y,'fork':[h+u for u in base['segment']],
          'ms':17*x,'westMs':17*y,'gap':base['upper']-x}
    probes=before.reject_turn(d['proof'],spec)
    cuts={k:before.menu(before.build(spec,{k:v}))[0]for k,v in (
        ('firstWest',26),('tower',44),('returnB',43),('final',43),('sealed',1))}
    return dict(dfa=d,bill=sheet,cuts=cuts,damage=probes)
def tracking8(stages='abstuvwn',pull=None,san=False):
    rows={};stamps={};ordered=[];roll=[0]*3
    for i,k in enumerate(stages):
        z,p=(shoreA if k in 'ab'else stop8)(k)
        if pull and pull[0]<=i<pull[1]:
            (shoreRun if k in 'ab'else monitor8)(k,'read',san)
        rows[k]=t=chan.row(sea,k,z,sea/(p+'.bin')if p else None)
        r=t['entry']['data']
        for suffix in ['.out','.bin','.gz','.entry.json','.checked.json']:
            stamps[k+suffix]=sh(sea/(k+suffix))
        ordered.append([k,z.ticks,r['first'],*r['roots'][:2],r['slots']])
        roll=[a+b for a,b in zip(roll,t['checked']['checks'])]
    need([v[2]for v in ordered]==[54,0,15,17,17,18,0,0]and
          all(v[3]==0 and v[-1]==0 for v in ordered if v[0]in 'bwn'),'terminal')
    return dict(tests=rows,stamps=stamps,summary=ordered,roll=roll)
def cover8(run=False,san=False):
    s=top8()
    with gzip.open(AN/'first8.gz')as f:r=hashlib.file_digest(f,'sha256').hexdigest()
    need(r=='cd248da5dc888f3fcbd16ddce9b666e4774f628cbedc85f47444f1fd6d3a20c6','fixed point')
    a=dict(check=sh(AN/'first8.read'),raw=r,end=sh(AN/'first8.clean'))
    if run:need(review(s,san=san)==a,'fresh replay')
    need((AN/'first8.clean').stat().st_size==30398*56,'edge')
    digest=lambda v:hashlib.sha256(v.encode()).hexdigest()
    a.update(review=digest(reread(s)),map8=digest(cornergrid()),map8b=digest(city8().partition('\n')[2]),
             table=sh(AN/'first8.gz'),counts=(AN/'first8.read').read_text(encoding='ascii').splitlines())
    return a
if __name__=='__main__':
    print(walls8(),basins())
    a=invoice(afloat())
    print(a['bill'],a['cuts'])
    print(tracking8()['summary'])
~~~~~~

<a id="src-tide-check-inc"></a>
## tide_check.inc

[回到本节](README.md)

~~~~~~cpp

// Read-only admission relation. A second implementation doesn't enqueue or join.
struct Slot { K key; Sky a; };
struct Tank{
    vector<Slot> slots;
    vector<unsigned> off;
    unsigned bits=0;
    uint64_t tested=0;
    void load(ifstream& f){
        uint32_t n=0;f.read((char*)&n,4);req(n&&n<12000000&&f.good(),"row count");
        slots.resize(n);
        bits=1;while((1u<<bits)<n*2)bits++;
        off.assign(1u<<bits,0);
        for(unsigned i=0;i<n;i++){
            auto& z=slots[i];
            f.read((char*)&z.key,8);f.read((char*)&z.a,48);req(f.good(),"row");
            req(4<=X(z.key)&&X(z.key)<=W-4&&6<=Y(z.key)&&Y(z.key)<=H&&phase(z.key)<=L,"packed");
            req(z.a.i1||z.a.leg,"no body");
            req(z.a.clk<=12,"clock");
            int k=address(z.key);
            req(off[k]==0,"duplicate");
            off[k]=i+1;
        }
    }
    int address(K j){
        const K a=0x9E3779B97F4A7C15ULL;
        int i=(j*a)>>(64-bits);
        while(off[i]&&slots[off[i]-1].key!=j)i=(i+1)&int(off.size()-1);
        return i;
    }
    static void covers(Sky p,Sky q){
        const auto a=bit_cast<array<int16_t,24>>(p),b=bit_cast<array<int16_t,24>>(q);
        for(int i=0;i<16;i++)req(a[i]>=b[i],"signed inclusion");
        const auto u=bit_cast<array<unsigned char,48>>(p),v=bit_cast<array<unsigned char,48>>(q);
        for(int i=32;i<48;i++)req(u[i]>=v[i],"byte inclusion");
    }
    void put(K k,const Sky& p,unsigned){
        tested++;
        int i=address(k);
        req(off[i],"not in certificate");
        auto& a=slots[off[i]-1].a;
        req(a.mark==p.mark&&(!dash(phase(k))||a.clk==p.clk),"discrete tag");
        covers(a,p);
    }
};
~~~~~~

<a id="src-tide-pool-py"></a>
## tide_pool.py

[回到本节](README.md)

~~~~~~python
from anchor_ctrl import *
def pair(x='tide_queue',y='tide_run'):
    return tuple((AN/(a+'.inc')).read_text(encoding='utf8')for a in (x,y))
def craft(n,s,c=300,gr=cornergrid,save=False,sec=290,folder=AN):
    f=folder/(n+'.out');g=folder/(n+'.table')
    need(not f.exists()and not g.exists(),'existing')
    r=compileQ(main_cpp(s,pair()),gr(s.tag),[str(s.mode),str(c),g if save else '-'],sec,n,folder)
    f.write_text(r,encoding='ascii')
    return r
if __name__=='__main__':craft(sys.argv[1],cornerbody(mode=int(sys.argv[2])),int(sys.argv[3]))
~~~~~~

<a id="src-tide-queue-inc"></a>
## tide_queue.inc

[回到本节](README.md)

~~~~~~cpp

// A synthesis tool only. No stability conclusion is based on update order.
struct Item { K k; uint32_t visits; bool pending; Sky a; };
struct Tank{
    vector<Item> z;
    vector<unsigned> head;
    vector<unsigned> schedule;
    unsigned mask=0;
    int tag=0;
    long long writes=0;
    Tank(){init(1<<14);}
    static uint64_t mix(K x){
        x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;x^=x>>31;return x;
    }
    void init(unsigned n){
        req(n<=1<<26,"growth");
        head.assign(n,0);mask=n-1;
        for(unsigned i=0;i<z.size();i++){
            unsigned p=mix(z[i].k)&mask;
            while(head[p])p=(p+1)&mask;
            head[p]=i+1;
        }
    }
    void put(K key,const Sky &a,unsigned){
        writes++;
        if(z.size()*3>head.size()*2)init(head.size()*2);
        unsigned p=mix(key)&mask;
        for(;head[p];p=(p+1)&mask){
            unsigned i=head[p]-1;
            auto& b=z[i];
            if(b.k==key){
                if(b.a.covers(a))return;
                b.a.join(a);b.visits++;
                if(!b.pending){schedule.push_back(i);b.pending=true;}
                return;
            }
        }
        head[p]=z.size()+1;schedule.push_back(z.size());
        z.push_back({key,0,true,a});
    }
    void save(ofstream &stream){
        unsigned n=z.size();stream.write((char*)&n,4);
        for(auto &b:z){stream.write((char*)&b.k,8);stream.write((char*)&b.a,48);}
        req(stream.good(),"dump");
    }
};
~~~~~~

<a id="src-tide-read-inc"></a>
## tide_read.inc

[回到本节](README.md)

~~~~~~cpp

int main(int argc,char** argv){
    req(argc==5,"args");mode=atoi(argv[2]);stopAt=2500;day=0;
    ifstream map(argv[1]);req(map.good(),"map");make_board(map);
    Tank t;src=dst=&t;
    ifstream tab(argv[3],ios::binary);req(tab.good(),"file");
    t.load(tab);firstTab.load(tab);lastTab.load(tab);
    req(tab.peek()==EOF,"trailing");
    launch();
    cout<<"sources "<<t.tested<<endl;
    for(auto z:t.slots)bank(X(z.key),Y(z.key),phase(z.key),z.a);
    for(auto z:firstTab.slots)horizontal(X(z.key),Y(z.key),phase(z.key),z.a);
    for(auto z:lastTab.slots)vertical(X(z.key),Y(z.key),phase(z.key),z.a);
    cout<<"slots "<<t.slots.size()<<" "<<firstTab.slots.size()<<" "<<lastTab.slots.size()<<endl;
    cout<<"arcs "<<firstTab.tested<<" "<<lastTab.tested<<" "<<t.tested<<" "<<exits<<endl;
    for(int i=0;i<10;i++)cout<<"phase "<<i<<" "<<speed[i]<<" "<<loan[i]<<" "<<unspent[i]<<" "<<peak[i]<<endl;
    ofstream out(argv[4],ios::binary);
    req(out.good(),"publish");
    for(auto &z:receipts)out.write((char*)&z,56);
    out.flush();req(out.good(),"flush");
}
~~~~~~

<a id="src-tide-run-inc"></a>
## tide_run.inc

[回到本节](README.md)

~~~~~~cpp

void play(Tank &t,int k){
    for(unsigned i:t.schedule){
        auto &b=t.z[i];b.pending=false;
        int x=X(b.k),y=Y(b.k),q=phase(b.k);Sky a=b.a;
        if(k==0)bank(x,y,q,a);
        if(k==1)horizontal(x,y,q,a);
        if(k==2)vertical(x,y,q,a);
    }
    t.schedule.clear();
}
void display(){
    cout<<"hits "<<exits<<' '<<low<<' '<<leftTop<<"\n";
    for(int i=0;i<10;i++)cout<<"- "<<i<<" "<<speed[i]<<" "<<loan[i]<<" "<<unspent[i]<<" "<<peak[i]<<"\n";
}
int main(int argc,char** argv){
    req(argc==5,"usage");mode=atoi(argv[2]);stopAt=2500;day=0;
    ifstream f(argv[1]);req(f.good(),"map");make_board(f);
    Tank t;src=dst=&t;launch();
    for(int d=1;d<=atoi(argv[3]);d++){
        size_t n=t.schedule.size();
        play(t,0);play(firstTab,1);play(lastTab,2);
        if(d%10==0||!t.schedule.size()||d==atoi(argv[3])){
            cout<<d<<' '<<n<<' '<<t.schedule.size()<<' '<<t.z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '
                <<t.writes<<' '<<firstTab.writes<<' '<<lastTab.writes<<' '<<*max_element(speed,speed+10)<<' '<<*max_element(loan,loan+10)<<endl;
        }
        if(!t.schedule.size()){
            if(string(argv[4])!="-"){
                ofstream out(argv[4],ios::binary);t.save(out);firstTab.save(out);lastTab.save(out);
            }
            cout<<"closed"<<endl;
            display();return 0;
        }
    }
    cout<<"unfinished\n";display();return 0;
}
~~~~~~

<a id="src-verify-anchor-py"></a>
## verify_anchor.py

[回到本节](README.md)

~~~~~~python
"""No connection to the game. Neither an input library nor a beam is an exclusion premise."""
from abacus8 import *
import argparse
def parent8():
    p=cert('sluice6')
    need(sh(SW/'certificate.json')=='365a2cd036b8fdd8cee0c533aa86b15dc91e17311fb2362d916c252175ec33f3','Sluice')
    for k,v in p['files'].items():need(sh(SW/k)==v,'parent '+k)
    need(past.upstream()==p['parents'],'lineage')
    c,t=past.data6(past.form6())
    # Wire format contains JSON lists; quote checks need no access to those raw lists.
    need(c==p['closure']and t==p['rows'] and past.wallet(c,'all116',0,116)['bill']==p['bill'],'receipt')
    return {k:sh(P/k/'certificate.json')for k in ('sluice6','chute7','gallery8','keel8','arcade6','fuse','baton','aqueduct','spindle','isthmus')}
def check_anchor(write=False,arcs=None,sanitize=False,seal=False,films=False):
    f=AN/'certificate.json';need(not write or not f.exists(),'new ledger')
    par=parent8();d=walls8();u=basins();r=rails8();z=bends8()
    if arcs:need(0<=arcs[0]<arcs[1]<=8,'indices')
    h=cover8(seal,sanitize)
    t=tracking8(pull=arcs,san=sanitize)
    spec=afloat();q=invoice(spec)
    need(q['dfa']['proof']['result']==[631,631,631],'other route')
    need([q['bill'][k]for k in ('lower','west','ms','westMs','gap')]==[2281,2317,38777,39389,606],'whole')
    test=AN/'taps.json'
    if films:keep(test,sample8.scan8())
    raw=read(test)
    vals=sample8.probe8(raw)if films or write else read(f)['probes']
    need(vals=={'8':[[178,0,0],[178,2,0]],'8b':[[107,0,0],[107,20,0]]}and raw['cover']==[4,4],'controls')
    a=lean8(write,r,q['dfa']['proof'])
    names='anchor_ctrl anchor_gate anchor_ports anchor_seal anchors_track pivot8 rail_bill receiver8 shore8 skiff8 skiff_probe stamp8 tide_pool ward8 west8 abacus8 verify_anchor'.split()
    files={p:sh(AN/p)for p in [k+'.py'for k in names]+['tide_'+v+'.inc'for v in ('read','check','run','queue')]+
            ['taps.json','Fixed.lean','Basis.lean','All.lean','Anchor.lean','../ridge6c/green.py','../ridge6c/stage.py','../ridge6c/ochre.py']}
    keep(f,dict(parents=par,files=files,terrain=d,spring=u,band=h,closures=t,transit=r,alternative=z,probes=vals,
                lean=a,**q,scope='First 8 high half to 8b. Last direct car contact and side routes priced separately.',
                liveGameAdvanced=False),write)
    print('Anchor',q['bill']['lower'],q['bill']['west'],q['bill']['gap'],len(a),t['roll'],sh(f))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for x in ('write','seal','films','sanitize'):p.add_argument('--'+x,action='store_true')
    p.add_argument('--arcs',type=int,nargs=2)
    check_anchor(**vars(p.parse_args()))
~~~~~~

<a id="src-wakes-py"></a>
## wakes.py

[回到本节](README.md)

~~~~~~python
"""Log the provenance of the first unbounded velocity envelopes for redesign."""
from tide_pool import *
def edges(sc):
    s=main_cpp(sc,pair())
    s=chan.inject(s,'static long long exits;', '''static long long exits;
int era=0;
''')
    s=chan.inject(s,'    exits++;','''    if(a.r>=HI&&!(*max_element(speed,speed+10)>=HI)){
        cout<<"HUGE E "<<era<<" ";print(address(x,y,q,a,0),a);cout<<endl;
    }
    exits++;''')
    s=chan.inject(s,'        size_t n=t.schedule.size();','''        era=d;
        size_t n=t.schedule.size();''')
    s=chan.inject(s,'        if(d%10==0||!t.schedule.size()||d==atoi(argv[3])){','''        int xmax=0;int columns[126]{};int maxy[126]{};int xl=0;
        for(unsigned u:t.schedule){
            auto&b=t.z[u];int x=X(b.k)-52,y=1888-Y(b.k);
            req(0<=x&&x<126,"scope");
            if(b.a.r==HI&&phase(b.k)!=F){xmax=max(xmax,y);columns[x]=max(columns[x],y);}
            if(b.a.wr[0]==HI){xl=max(xl,y);maxy[x]=max(maxy[x],y);}
        }
        cout<<"BIN "<<era<<" "<<xmax<<" "<<xl;
        for(int j=0;j<126;j+=14){
           cout<<" "<<*max_element(columns+j,columns+j+14)<<"+"<<*max_element(maxy+j,maxy+j+14);
        }
        cout<<endl;
        if(d%10==0||!t.schedule.size()||d==atoi(argv[3])){''')
    return s
def watch(k,sc,n=22):
    f=AN/(k+'.log');need(not f.exists(),'one attempt')
    y=compileQ(edges(sc),cornergrid(),[str(sc.mode),str(n),'-'],200,k)
    f.write_text(y,encoding='ascii')
if __name__=='__main__':watch(*[sys.argv[1],cornerbody(1755,1759,67)])
~~~~~~

<a id="src-ward8-py"></a>
## ward8.py

[回到本节](README.md)

~~~~~~python
"""One fixed upper band. Supply old pointer motion before bank and stand/duck separately."""
from pivot8 import *
def trim8(s):
    # A wallbounce lease (or its cross-dash reuse) is not a source of arbitrarily
    # high horizontal speed. Both choices are emitted at every possible entry.
    s=chan.inject(s,'        Sky a{};a.either();', '''        for(int fast=0;fast<2;fast++){
        Sky a{};a.either();''')
    s=chan.inject(s,'        a.u=a.d=240*YS;', '''        a.d=240*YS;
        a.u=fast?120*YS:160*YS;
        a.kick=0;
        if(fast){a.high=a.attack=0;}
        else{
            a.fresh(240*XS);
            for(int j=0;j<4;j++)a.wl[j]=a.wr[j]=240*XS;
        }''')
    s=chan.inject(s,'b.vy(0);src->put(address(x,y,T,b,0),b,0);','''b.vy(0);src->put(address(x,y,T,b,0),b,0);
        }''')
    # Keep potential old wallbounce records in the small branch only.
    s=chan.inject(s,'    if(day<=6)key', '''    if(dash(q)&&a.high)key|=K(1)<<56;
    if(day<=6)key''')
    return s
def slope8(shift=0,trim=1,mode=67):
    z=stern(slope(m=mode))
    s=z.source
    if trim:s=trim8(s)
    if shift:
        # A horizontal lift never applies. If last ClimbHop followed
        # a falling stone, allow a downward offset before this read.
        s=chan.inject(s,'void bank(int x,int y,int q,Sky a){','void still(int x,int y,int q,Sky a){')
        s=chan.inject(s,'void drive(){', '''void bank(int x,int y,int q,Sky a){
    still(x,y,q,a);
    if(y>=112){
        for(int u=y+1;u<=min(133,y+SHIFT);u++){
            if(rock(x,u))break;
            auto b=a;
            if(rock(x,u,1))b.leg=0;
            if(b.i1||b.leg)still(x,u,q,b);
        }
    }
}
void drive(){'''.replace('SHIFT',str(shift)))
    return Scheme('watch',0,z.mode,s)
if __name__=='__main__':craft(sys.argv[1],slope8(*map(int,sys.argv[2:])),760)
~~~~~~

<a id="src-west8-py"></a>
## west8.py

[回到本节](README.md)

~~~~~~python
"""Prefix-only charges in the monitor. No gain for an edge outside its designated prefix."""
from rail_bill import *
import ochre
def brick8():
    # The 6c arrival may keep a strong jump from a late vertical lift on the left.
    # Count 27 full-strength actions from then, not from the next transition.
    tests=[]
    for t in range(28):
        h=min(1440000,1380000+t*5000)
        trail=[h]
        for i in range(1,30):
            if h>=1501000:
                h=max(h,min(1521000,h+(7000 if h>=1514000 else 1000)))
            h+=5000 if i+t<=27 else 4001
            trail.append(h)
        need(h<1579000,'7z last')
        tests.append(trail)
    need(max(c[-1]for c in tests)==1577014 and 291-14*4<=240,'warm')
    need(26+4==30 and 1417+4*6<1579,'7z fresh')
    return tests
def tower8():
    # Use only the 44 initial steps without the car, not the tighter moving argument.
    blocks=ochre.red8()['matrix']
    need(len(blocks)==45 and max(blocks[37])<1726000<=max(blocks[38]),'onset 8z')
    r=cert('baton')['rails']['phases']['80'][1][:11]
    need(r==[0,0,0,1,2,3,4,5,7,9,11]and max(blocks[44])<1774000,'phases')
    q=0;seq=[]
    for j in range(45,56):
        pre=1774+2*r[j-45]+5*(j-45)+q
        gift=int(pre>=1837)
        q+=gift
        top=pre+gift+5
        need(pre<1850 and top<1856,'upper slat')
        seq.append([j,r[j-45],pre,top,q])
    need(seq[-2:]==[[54,9,1837,1843,1],[55,11,1847,1853,2]] and
         max(max(v)for v in blocks)<1789000 and 45+15>55,'45..55')
    need(1610+22*5<1726 and 22+8==30 and 1610+29*5<1856 and 26+30==56,'8z fresh')
    return dict(matrix=blocks,second=seq)
def bends8():
    _,r,_,F=atlas()
    m=ochre.redmap()
    need(ochre.band(F,2368,2375,1550,1899)==list(range(1856,1867)),'slot')
    for x in range(2000,2336,8):
        need((x//8,-174)in F and(x//8,-173)in F,'6b roof')
    for x in (250,251):
        need(all((x,y)in F for y in range(-191,-169)),'s0 roof')
    need(ochre.band(F,2316,2331,1277,1439)[-20:]==[1370]+list(range(1416,1435)),'lip')
    need([r['6b'][p]for p in ('x','width','y','height')]==[2008,320,-1384,288],'west clamp')
    need([r['s0'][p]for p in ('x','width','y','height')]==[1688,320,-1528,232],'low door')
    need(1370+5<1379 and 1416-12>1384 and 2114<2320,'heights')
    return dict(walls=m,west=brick8(),shaft=tower8())
def afloat(J=181,last=59,western=30,red=56):
    spec=bump(prices7(),dict(upper=J+80,western=J+70,reverse=J+41,freeInitial=J+40,
        final=last,firstWest=western))
    spec.extend([(('@','7z','8z','8zb'),'tower',red)])
    for z in ['7','7z']:
        spec.append((('@',z,'6c','7','8','8b','9'),'returnB',last))
    for s in ('@ 6b 7z','@ 6b s0 7z','@ 6b s0 6c'):
        spec.append((tuple(s.split()),'sealed',700))
    return spec
if __name__=='__main__':
    d=bends8()
    print(max(v[-1]for v in d['west']),d['shaft']['second'][-1])
    print(before.duel(afloat())['root'][:8])
~~~~~~
