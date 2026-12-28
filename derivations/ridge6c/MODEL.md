# ridge6c · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[North.lean](North.lean)

- [All.lean](#src-all-lean)
- [basins.py](#src-basins-py)
- [Basis.lean](#src-basis-lean)
- [district.py](#src-district-py)
- [flood.py](#src-flood-py)
- [ford.py](#src-ford-py)
- [ford_b.py](#src-ford-b-py)
- [ford_cap.py](#src-ford-cap-py)
- [ford_closure.py](#src-ford-closure-py)
- [ford_d.py](#src-ford-d-py)
- [green.py](#src-green-py)
- [keel_A.py](#src-keel-a-py)
- [melts.py](#src-melts-py)
- [narrows.py](#src-narrows-py)
- [ochre.py](#src-ochre-py)
- [ports.py](#src-ports-py)
- [ridge_price.py](#src-ridge-price-py)
- [RidgeStep.lean](#src-ridgestep-lean)
- [stage.py](#src-stage-py)
- [talus.py](#src-talus-py)
- [verify_ridge6c.py](#src-verify-ridge6c-py)

<a id="src-all-lean"></a>
## All.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace North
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

-- Drift indexed by real reads at and before the upper curtain.
def cross : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v => cross n v + 6*5994 + 148*(v+1+41*(n+1))

def credit : Nat → Nat
  | 6 => 884
  | 7 => 680
  | 8 => 525
  | 9 => 400
  | _ => 1123

theorem payEarly : (List.range 10).all (fun i =>
    decide (cross i (credit i) < (2212-2023)*5994)) = true := by decide

theorem riderMiss (i j : Nat) (early : i < 10) (grant : j*5994 ≤ cross i (credit i)) :
    2023+j < 2212 := by
  have x := List.all_eq_true.mp payEarly i (List.mem_range.mpr early)
  simp only [decide_eq_true_eq] at x
  omega

theorem firstMiss (j : Nat) (grant : j*5994 ≤ cross 1 1123) :
    2023+j < 2092 := by
  have x : cross 1 1123 < (2092-2023)*5994 := by decide
  omega

theorem enter (a t : Nat) (free : t ≥ 101) (later : a ≥ t+2) :
    a+16+67 ≥ 186 ∧ a+8 > 110 := by omega

theorem endDate (s w : Nat) (crossed : s ≥ 112) (small : w+64 < 186) :
    w ≤ s+9 ∧ w ≤ 121 := by omega

theorem cap (i : Nat) (early : i < 10) :
    179*(credit i+1+41*(11+i)) < 320000 := by
  have a : (List.range 10).all (fun k =>
      decide (179*(credit k+1+41*(11+k)) < 320000)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp a i (List.mem_range.mpr early))

theorem sections (j : Nat) (k : Nat)
    (paid : j ≥ 112 ∧ k ≥ j+74 ∨ j ≥ 119 ∧ k ≥ j+67 ∨ j ≥ 122 ∧ k ≥ j+64) :
    186 ≤ k := by omega

def edges : List Edge :=
[(0,1,226),
(0,2,267),
(0,3,306),
(0,4,296),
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
  | 1 => 226
  | 2 => 267
  | 3 => 306
  | 4 => 296
  | 5 => 263
  | 6 => 308
  | 7 => 308
  | 8 => 378
  | 9 => 308
  | 10 => 308
  | 11 => 347
  | 12 => 428
  | 13 => 337
  | 14 => 337
  | 15 => 366
  | 16 => 337
  | 17 => 300
  | 18 => 345
  | 19 => 345
  | 20 => 363
  | 21 => 356
  | 22 => 374
  | 23 => 438
  | 24 => 345
  | 25 => 337
  | 26 => 345
  | 27 => 345
  | 28 => 345
  | 29 => 345
  | 30 => 374
  | 31 => 345
  | 32 => 388
  | 33 => 469
  | 34 => 489
  | 35 => 537
  | 36 => 492
  | 37 => 492
  | 38 => 378
  | 39 => 380
  | 40 => 407
  | 41 => 462
  | 42 => 472
  | 43 => 419
  | 44 => 415
  | 45 => 486
  | 46 => 425
  | 47 => 464
  | 48 => 510
  | 49 => 497
  | 50 => 530
  | 51 => 533
  | 52 => 636
  | 53 => 503
  | 54 => 456
  | 55 => 448
  | 56 => 517
  | 57 => 568
  | 58 => 491
  | 59 => 541
  | 60 => 546
  | 61 => 573
  | 62 => 538
  | 63 => 567
  | 64 => 636
  | 65 => 573
  | _ => 0

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
theorem valid : Good money edges = true := by decide

theorem at52 (t : Nat) (w : Walk edges 52 t) : 636 ≤ t := by
  exact bound money edges rfl valid w

theorem at64 (t : Nat) (w : Walk edges 64 t) : 636 ≤ t := by
  exact bound money edges rfl valid w
~~~~~~

<a id="src-basins-py"></a>
## basins.py

[回到本节](README.md)

~~~~~~python
"""K (6a) -> S (6b). No sampled velocity restriction; use post-Burr branches only."""
from stage import *
tu=su.upstream
def stream(n=123,rule=None):
    return tu.amend(tu.duo(n,64,rule))
def runRiver(tag,s,prev=None,mode='both',san=False):
    go(tag,s,tu.across,prev,green,mode,san,timeout=490)
if __name__=='__main__':
    k=sys.argv[1]
    if k=='b':runRiver(k,stream(),None,*sys.argv[2:])
~~~~~~

<a id="src-basis-lean"></a>
## Basis.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace North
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

-- Drift indexed by real reads at and before the upper curtain.
def cross : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v => cross n v + 6*5994 + 148*(v+1+41*(n+1))

def credit : Nat → Nat
  | 6 => 884
  | 7 => 680
  | 8 => 525
  | 9 => 400
  | _ => 1123

theorem payEarly : (List.range 10).all (fun i =>
    decide (cross i (credit i) < (2212-2023)*5994)) = true := by decide

theorem riderMiss (i j : Nat) (early : i < 10) (grant : j*5994 ≤ cross i (credit i)) :
    2023+j < 2212 := by
  have x := List.all_eq_true.mp payEarly i (List.mem_range.mpr early)
  simp only [decide_eq_true_eq] at x
  omega

theorem firstMiss (j : Nat) (grant : j*5994 ≤ cross 1 1123) :
    2023+j < 2092 := by
  have x : cross 1 1123 < (2092-2023)*5994 := by decide
  omega

theorem enter (a t : Nat) (free : t ≥ 101) (later : a ≥ t+2) :
    a+16+67 ≥ 186 ∧ a+8 > 110 := by omega

theorem endDate (s w : Nat) (crossed : s ≥ 112) (small : w+64 < 186) :
    w ≤ s+9 ∧ w ≤ 121 := by omega

theorem cap (i : Nat) (early : i < 10) :
    179*(credit i+1+41*(11+i)) < 320000 := by
  have a : (List.range 10).all (fun k =>
      decide (179*(credit k+1+41*(11+k)) < 320000)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp a i (List.mem_range.mpr early))

theorem sections (j : Nat) (k : Nat)
    (paid : j ≥ 112 ∧ k ≥ j+74 ∨ j ≥ 119 ∧ k ≥ j+67 ∨ j ≥ 122 ∧ k ≥ j+64) :
    186 ≤ k := by omega
~~~~~~

<a id="src-district-py"></a>
## district.py

[回到本节](README.md)

~~~~~~python
"""Test one forced change of ledge or height. Calendar origin is a body tick."""
from narrows import *
def ridge(n,mode=67,high=True,up=240,lease=11,vx=5000,law=0):
    c=(cliff(n,mode,1375,up,lease,vx) if high else island(n,mode,up,lease,vx))
    s=c.source
    if law:
        calc=('''    if((mode&16)&&!dash(q))key|=K(a.clk)<<44;
'''if law==999 else '')
        extra='''
    if(a.high)key|=K(a.high)<<57;
    if(a.kick)key|=K(1)<<61;
'''
        if law>=2:
            extra+='''    if(a.u>9000)key|=K(min(31,(a.u-9000)/300)+1)<<50;
    if(a.r>1020)key|=K(min(31,(a.r-1020)/210)+1)<<40;
'''
        s=chan.inject(s,'    if(day<=6)key',calc+extra+'    if(day<=6)key')
    return Scheme(c.tag,n,mode,s)
if __name__=='__main__':
    tag=sys.argv[1]
    high=tag.startswith('H')
    n,mode,up,lease,vx,law=map(int,sys.argv[2:])
    probe(tag,ridge(n,mode,high,up,lease,vx,law))
~~~~~~

<a id="src-flood-py"></a>
## flood.py

[回到本节](README.md)

~~~~~~python
"""All-origin, time-rescaled runs. Campaigns are nested; masking never buys a new day."""
from melts import *
tu.rules['tuck']=r'''
    if(x>=92){
        if(y<=138||x>=195)flags|=2;
        if(channel>=1120&&y<=139){
            flags|=32;
            if(x>=210&&y>=86)flags|=16;
        }
        if(x>=188&&y<=132)flags|=8+128;
    }
'''
tu.rules['dirt']=r'''
    if(x>=88)flags|=2;
    if(x>=98&&y>=130){
        flags|=1;
        if(channel>=930){
           if(y<=195)flags|=8;
           if(x>=136)flags|=32;
           if(x>=180&&y<150)flags|=16;
        }
    }
    if(y<=130&&x>=159&&channel>=920)flags|=1+32;
    if(x<=137&&y>=166)flags|=4;
'''
seriesA={'d':('c',115,'tuck'),'d0':('c',110,'tuck'),'e':('d',113,'dirt')}
seriesA['f']=('e',111,'vault')
tu.rules['midgate']=r'''
    if(x>=90||y>=167){
        flags|=1+2+8+128;
        if(y<=161 && x>=121){
            if(channel>=980)flags|=16;
            if(channel>=701)flags|=32;
            flags|=4;
            if(a.high)key|=K(a.high)<<58;
        }
        if(x>=156&&y<=130)flags|=256;
        if(x<=137&&y>=168)flags|=4;
    }
'''
seriesA['g']=('f',110,'midgate')
def page(k,write):
    prev,n,rule=seriesA[k]
    v=read(green/(prev+'.entry.json'))['scenario'][1]
    need(n<=v,'nested')
    if n<v:q=shortenA(prev,n,write)
    else:q=green/(prev+'.bin')
    return k,branch(n,rule),q,tu.across
if __name__=='__main__':
    mode=sys.argv[2]if len(sys.argv)>2 else 'both'
    runQ(page(sys.argv[1],mode in ('both','make')),mode)
~~~~~~

<a id="src-ford-py"></a>
## ford.py

[回到本节](README.md)

~~~~~~python
"""Explicit cheap-leg questions. Never infer t from a failed height condition."""
from basins import *
def branch(n=120,key='chamfer',delta=0):
    goal=n+2
    earliest=goal-7+delta
    sc=stream(n,key)
    s=chan.inject(sc.source,'    terminal();\n    if(victory<0)',f'''    if(day>={earliest}&&y>37+5*({goal}-day))return;
    terminal();
    if(victory<0)''')
    return Scheme(sc.tag,n,sc.mode,s)
def shortenA(base,t,allow):
    f=green/f'{base}-{t}.bin'
    b=chan.crop(green/(base+'.bin'),t)
    if allow and not f.exists():f.write_bytes(b)
    need(f.read_bytes()==b,'prefix')
    return f
def inlet(mode='both'):
    runRiver('c',branch(),shortenA('b',120,mode in ('make','both')),mode)
if __name__=='__main__':inlet(*sys.argv[1:])
~~~~~~

<a id="src-ford-b-py"></a>
## ford_b.py

[回到本节](README.md)

~~~~~~python
from keel_A import *
def capB(n=112,law='sky'):
    v=rail(n,law)
    # Limited release in the old dash, plus clipping of current ordinary rise.
    old='''        grant=min(grant,gain+post(tplus));'''
    s=chan.inject(v.source,old,old+'''
        if(!a.attack&&!a.high&&a.u<=120*YS)
            grant=min(grant,gain+max(2001*tplus,(tplus-1)*4001));''')
    s=chan.inject(s,'    if(q==B&&a.d<0&&int(a.clk)==10){','''    if(q==B&&a.d<0&&int(a.clk)<10){
        int fast=min(10-int(a.clk),tplus);
        int gap=tplus-fast;
        int other=gap?max(3000*gap,2000+(gap-1)*4001):0;
        if(gap>=2)other=max(other,2000+post(gap-1));
        grant=min(grant,3000+4001*fast+other);
    }
    if(q==B&&a.d<0&&int(a.clk)==10){''')
    return Scheme(v.tag,n-2,v.mode,s)
def pathB(k,write=False):
    if k=='rb':return path8(k,'ra',capB(),write)
    if k=='rc':return path8(k,'rb',capB(111),write)
    if k=='rd':return path8(k,'rc',capB(110),write)
    raise ValueError(k)
if __name__=='__main__':
    mode=sys.argv[2]if len(sys.argv)>2 else 'both'
    runQ(pathB(sys.argv[1],mode in ('both','make')),mode)
~~~~~~

<a id="src-ford-cap-py"></a>
## ford_cap.py

[回到本节](README.md)

~~~~~~python
from talus import *
def height(s):
    old='''    if(day>=101&&1000*(1240-y+9)+4001*ell<1211000){'''
    new='''    // Even with as many refills as desired, a second window has a setup read.
    int grant=4001;
    int tplus=ell-1;
    int first=min(tplus, q>=F?10-int(a.clk):0);
    int slow=tplus-first;
    grant+=4001*first+max(3170*slow,(slow-1)*4001);
    if(day>=101&&1000*(1240-y+9)+grant<1211000){'''
    return Scheme(s.tag,s.ticks,s.mode,chan.inject(s.source,old,new))
def payH(k,write=False):
    if k=='i':return path8(k,'h',height(ticket(law='sky')),write)
    if k=='ii':return path8(k,'i',height(ticket(law='braid')),write)
    raise ValueError(k)
if __name__=='__main__':
    mode=sys.argv[2]if len(sys.argv)>2 else 'both'
    runQ(payH(sys.argv[1],mode in ('both','make')),mode)
~~~~~~

<a id="src-ford-closure-py"></a>
## ford_closure.py

[回到本节](README.md)

~~~~~~python
from ford_b import *
def capC(n=112,rule='sky'):
    v=capB(n,rule)
    s=chan.inject(v.source,'int other=gap?max(3000*gap,2000+(gap-1)*4001):0;', 'int other=gap?max(3000*gap,2000+post(gap-1)):0;')
    return Scheme(v.tag,n-2,v.mode,s)
def pathC(k,write):
    if k in ['ca','cb','cc','cd']:
        prev,n,key={'ca':('rd',110,'sky'),'cb':('rc',111,'sky'),'cc':('rb',112,'sky'),'cd':('cb',111,'braid')}[k]
        return path8(k,prev,capC(n,key),write)
    raise ValueError(k)
if __name__=='__main__':
    for k in sys.argv[1:]:runQ(pathC(k,True))
~~~~~~

<a id="src-ford-d-py"></a>
## ford_d.py

[回到本节](README.md)

~~~~~~python
from ford_closure import *
tu.rules['light6']=tu.rules['braid']+r'''
    if(x>=254){
        key|=K(a.ay/1200)<<55;
        key|=K(a.ax/1200)<<60;
        if(channel>=1640)key|=K(min(127,(channel-1640)/22)+1)<<42;
    }else if(x>=160&&channel>=1150){
        key|=K(a.ay/1300)<<55;
        key|=K(a.ax/1900)<<61;
    }
'''
def pathD(k,write):
    if k=='ce':return path8('ce','cc',capC(112,'braid'),write)
    if k=='cf':return path8('cf','ce',capC(112,'light6'),write)
    raise ValueError(k)
if __name__=='__main__':runQ(pathD(sys.argv[1],True))
~~~~~~

<a id="src-green-py"></a>
## green.py

[回到本节](README.md)

~~~~~~python
from pathlib import Path
import sys
RG=Path(__file__).resolve().parent
sys.path.insert(0,str(RG.parent/'sluice6'))
from verify_sluice import *
import verify_sluice as past
import verify_summit as su
green=RG/'ink'
~~~~~~

<a id="src-keel-a-py"></a>
## keel_A.py

[回到本节](README.md)

~~~~~~python
from ford_cap import *
def rail(n=112,rule='sky',kind=0):
    v=height(ticket(n,rule))
    # K clock. First forced release of the old diagonal costs at most
    # two units in the height potential. Future ordinary steps in this cold
    # stretch are not spring-hot.
    x=chan.inject(v.source,'    if(day>=101&&1000*(1240-y+9)+grant<1211000){', '''
    auto post=[](int t){return max(3000*t,(t-1)*4001);};
    if(q==N){
        int r=max(0,int(a.u));
        int k=r/3600,e=r%3600;
        int gain=1000*k+min(1000,(2000*e+3599)/3600+2);
        grant=min(grant,gain+post(tplus));
    }
    if(q==B&&a.d<0&&int(a.clk)==10){
        grant=min(grant,3000+(tplus?2000+post(tplus-1):0));
    }
    if(day>=101&&1000*(1240-y+9)+grant<1211000){''')
    return Scheme(v.tag,v.ticks,v.mode,x)
def go6A(k,write):
    if k=='ra':return path8(k,'i',rail(),write)
    if k=='rb':return path8(k,'ra',rail(rule='braid'),write)
    raise ValueError(k)
if __name__=='__main__':
    mode=sys.argv[2]if len(sys.argv)>2 else 'both'
    runQ(go6A(sys.argv[1],mode in ('both','make')),mode)
~~~~~~

<a id="src-melts-py"></a>
## melts.py

[回到本节](README.md)

~~~~~~python
"""Queries on a stack of time cuts. Every price is a survival condition, not an actual prefix."""
from ports import *
tu.rules['dike']=r'''
    flags|=2;
    if(x>=90||y>=163){
        flags|=1+8+128;
        if(channel>=730)flags|=32;
        if(channel>999||x>=238)flags|=4;
        if(channel>=1630)key|=K(1)<<58;
        if(channel>1120&&x>=151)flags|=16;
    }
'''
tu.rules['weave']=r'''
    flags|=2;
    if(x>=90||y>=166){
        if(channel>=860){
            flags|=32+1;
            if(x>=159)flags|=128;
            if(y<=127&&x>=204&&channel>1350)flags|=4;
        }
        if(y>=161)flags|=4;
    }
'''
tu.rules['toll']=r'''
    flags|=2;
    if(channel>=700&&x>=90){
        flags|=32+1;
        if(channel>1300&&x>=159)flags|=128;
    }
'''
tu.rules['braid']=r'''
    flags|=1+2+8+128;
    if(channel>=680){
        flags|=4+32+16+256;
        if(channel>=1640)key|=K(min(63,(channel-1640)/48)+1)<<49;
    }
    if(a.high)key|=K(a.high)<<58;
'''
def openQ(k,l,s,base=None,mode=False):
    b=base or mainBridge()
    return b.emit(k,l,s.ticks,s,b.plate(l),b.rows(b.base)[l:s.ticks-1],None,mode)
def backQ(k,l,r,s,tail,base=None,mode=False):
    b=base or mainBridge()
    last,prev=tail
    p=b.plate(r)if not prev else b.store/(prev+'.next')
    return b.emit(k,l,r,s,b.plate(l),b.rows(b.base)[l:r-1],b.pin(p,last,mode),mode)
def overQ(k,l,r,s,block,tail,base=None,mode=False):
    # block is the earlier preimage to the late meeting.
    b=base or mainBridge()
    p=b.plate(l)
    z=None if not l else b.pin(p,block,mode)[0]
    if r:
        later,origin=tail
        v=b.plate(r) if not origin else b.store/(origin+'.next')
        key=b.pin(v,later,mode)[1]
        first=b.rows(block)if block else b.rows(b.base)
        y=b.rows(later)
        need(len(first)>=r-l and len(y)>=s.ticks-r,'bill')
        days=first[:r-l-1]+[key]+y[:s.ticks-r-1]
    else:
        days=b.rows(block)[:s.ticks-l-1]
    return b.emit(k,l,s.ticks,s,z,days,None,mode)
def restart(k,l,s,origin,later,base=None,mode=False):
    # Same cut, no obligation to assert identity of the previous suffix's key.
    b=base or mainBridge()
    p=b.plate(l)if not origin else b.store/(origin+'.next')
    f=b.pin(p,later,mode)[0]
    days=b.rows(later)[:s.ticks-l-1]
    return b.emit(k,l,s.ticks,s,f,days,None,mode)
def runQ(q,mode='both',san=False,store=green,timeout=475):
    k,s,mask,grid=q
    return go(k,s,grid,mask,store,mode,san,timeout)
def river(k,write=False):
    a=branch()
    def sc(n,rule):return branch(n,rule)
    if k=='tip':return openQ(k,95,sc(120,'dike'),mode=write)
    if k=='tipL':return openQ(k,95,sc(120,'toll'),mode=write)
    if k=='tip2':return restart(k,95,sc(120,'dike'),None,'tipL',mode=write)
    raise ValueError(k)
if __name__=='__main__':
    mode=sys.argv[2]if len(sys.argv)>2 else 'both'
    runQ(river(sys.argv[1],mode in ('both','make')),mode)
~~~~~~

<a id="src-narrows-py"></a>
## narrows.py

[回到本节](README.md)

~~~~~~python
from stage import *
def island(n=40,mode=64,up=240,lease=11,vx=5000):
    # last upward crossing to g>=1323, east of first tooth.
    z=cliff(n,mode,1375,up,lease,vx)
    s=su.overlay(z.source,[
     ('if(y>109||x<180)return;','if(y>157||x<116)return;'),
     ('if(x<175)return;','if(x<111)return;'),('if(b<174)continue;','if(b<110)continue;'),
     ('for(int x=180;x<=228;x++)for(int y=105;y<=109;y++){','for(int x=116;x<=252;x++)for(int y=153;y<=157;y++){')])
    return Scheme('island',n,mode,s)
if __name__=='__main__':probe(sys.argv[1],island(*map(int,sys.argv[2:])))
~~~~~~

<a id="src-ochre-py"></a>
## ochre.py

[回到本节](README.md)

~~~~~~python
"""7z and 8z first arrivals. Timed ceiling, rebound and slow initial motor."""
from green import *
def redmap():
    _,r,A,F=atlas()
    values={}
    for k in ('6c','7z','8z'):
        z=r[k]
        need(not z['triggers']and not A[k].get('space',False)and not A[k]['underwater']and
            A[k]['windPattern']=='None','fixed')
        values[k]=[p for p in z['entities']if p['type'] not in ('wire','strawberry')]
    roof=cert('landmarks')['conditionedRoof']['7z']
    need(roof['ok']and roof['upFloorXRanges']==[[2164,2188]],'mouth')
    eggs=values['7z']
    need(set(u['type']for u in eggs)=={'refill','jumpThru','dashBlock','spikesUp'},'7z')
    need([(u['x'],-u['y'],u['width'])for u in eggs if u['type']=='jumpThru']==[(2272,1416,16),(2232,1520,16)],'boards')
    brick,=[u for u in eggs if u['type']=='dashBlock']
    need((brick['x'],brick['y'],brick['width'],brick['height'])==(2160,-1592,32,24)and brick['attrs']['canDash'],'brick')
    need(all((x,-h)in F for x in list(range(267,270))+list(range(274,277)) for h in range(197,200)),'edge')
    need([r['7z']['x'],r['7z']['y'],r['7z']['width'],r['7z']['height']]==[2008,-1584,320,200]
        and r['7z']['spawns']==[[2320,-1416]],'west')
    need([r['8z'][n]for n in ('x','y','width','height')]==[2056,-1888,320,304],'tower')
    need(r['8z']['spawns']==[[2168,-1608],[2368,-1856]],'rebuild')
    for x in range(2164,2189):
        for h in range(1579,1591):
            need((x-2168)**2+(h-1608)**2<(x-2368)**2+(h-1856)**2,'respawn')
    block=sorted([u['type'],u['x'],u['y'],u.get('width'),u.get('height'),u.get('nodes',[])]
                for u in values['8z']if not u['type'].startswith('spikes'))
    need(block==cert('spindle')['sections']['facts']['8z'],'old map')
    need('base(position, width, 8f, safe: false)'in (KB/'CrumblePlatform.cs').read_text(encoding='utf-8-sig'),'crumble height')
    need(block==[['crumbleBlock',2200,-1680,24,None,[]],['crumbleBlock',2304,-1712,24,None,[]],
      ['fallingBlock',2280,-1816,24,16,[]],['jumpThru',2160,-1608,32,None,[]],
      ['jumpThru',2312,-1856,24,None,[]],['zipMover',2216,-1768,16,32,[[2216,-1832]]]],'tower map')
    for x in range(2220,2237):
        for h in range(1768,1787):need(clear_at(F,x,h,11),'no solid wiggle')
    for x in range(2213,2220):
        for h in range(1739,1787):need(not clear_at(F,x,h),'west obstruction')
    need(band(F,2368,2375,1680,1880)==list(range(1856,1867)),'east')
    need(band(F,2316,2331,1371,1516)==list(range(1416,1435))and
        band(F,2477,2491,1275,1455)==list(range(1312,1371)),'return')
    return values
def red7():
    # H in milli-px. Allow every initial age.
    r=[[1440000]*12]
    def add(x):
        if x<1501000:return x
        return max(x,min(1521000,x+(1000 if x<1514000 else 6000)))
    while max(r[-1])<1557000:r.append(daily(list(map(add,r[-1]))))
    need(len(r)==31 and max(r[29])<1557000<=max(r[30]),'earliest contact')
    # First 5 reads from g=1562 on the rebound cannot reach 1579.
    after=[max(3170*d,(d-1)*4001) for d in range(6)]
    need(1562000+max(after)<1579000,'post')
    # An early rebuild after breaking it still pays the original break;
    # an earlier rebuild is a new start, no closer.
    need(26+12>36 and 1417000+12*5000<1579000,'rebuild')
    return dict(matrix=r,following=after,price=len(r)-1+6)
def red8():
    # 11 reads cannot start dash. No horizontal dash alignment through the low plate then.
    r=[[1590000]*12]
    for n in range(1,45):
        a=[max(x,min(1609000,x+(1000 if n<=11 or x<1602000 else 6000))) for x in r[-1]]
        r.append([max(a)+3170]*12 if n<=11 else daily(a))
    need(max(max(v)for v in r[:38])==1725740<1726000<=max(r[38])and
         1725+11==1768-32,'rider')
    need(max(r[44])==1752239,'body')
    early=cert('baton')['rails']['phases']['80'][1][:14]
    need(early==[0,0,0,1,2,3,4,5,7,9,11,13,15,18],'stroke')
    need(all(a<=b for a,b in zip(early,early[1:]))and 1768+max(early)==1786,'zip')
    # Arrival or update after activation, generously allow phase 1 at 45.
    top=max(r[-1]);gift=0;lines=[]
    for j,x in enumerate(early[1:],1):
        pre=top+(j-1)*5000+2*x*1000+gift
        need(pre<1850000,'flat correction')
        if pre>=1837000:gift+=1000
        high=top+j*5000+2*x*1000+gift
        need(high<1856000,'aperture')
        lines.append([44+j,x,pre,gift,high])
    need(lines[-1][-1]==1855239 and max(h[-1]for h in lines[:5])<1789000 and
         50+11>57,'no descent cause')
    need(1610+23*5<1726 and 1610+31*5<1856 and 26+32==58,'rebuild lag')
    return dict(matrix=r,gains=lines,price=58)
def redbody():
    return dict(geometry=redmap(),brick=red7(),tower=red8())
if __name__=='__main__':
    x=redbody();print(x['brick']['price'],x['tower']['price'])
~~~~~~

<a id="src-ports-py"></a>
## ports.py

[回到本节](README.md)

~~~~~~python
"""Fixed-time cut library, snapshot-free. v2 permits changing the query with a monotone contract."""
from ford import *
from dataclasses import dataclass
def put(f,q,build=False):
    if build and not f.exists():f.write_bytes(q)
    need(f.read_bytes()==q,f.name+' differs')
    return f
def masks(path):
    z=path.read_bytes();r=memoryview(z)
    b=[];i=0
    while i<len(r):
        n=4+4*struct.unpack_from('<I',r,i)[0]
        need(i+n<=len(z)and n<=4*2**24+4,'length')
        b.append(r[i:i+n]);i+=n
    need(b[-1]==bytes(4),'end')
    return b
def stamp_set(d):
    t=d[:,:8].copy().view('<u8').reshape(-1)
    code=t&131071
    phase=((t>>17)&15).astype(np.int32)
    j=phase.copy()
    j[phase>2]=(3+10*(phase-3)+d[:,40].astype(np.int32)-1)[phase>2]
    j+=73*((phase<=1)&(d[:,42]>0))
    need(j.min(initial=0)>=0 and j.max(initial=0)<128,'public code')
    k=np.unique(code.astype(np.uint32)+(j.astype(np.uint32)<<17))
    return struct.pack('<I',k.size)+k.astype('<u4').tobytes()
def slots(path):
    need(path.stat().st_size%56==0,'array')
    m=path.stat().st_size//56
    return np.memmap(path,mode='r',dtype=np.uint8,shape=(m,56))
def make_gift(s,start,file):
    # Same K+Sky payload as the upstream certified open cut.
    n=file.stat().st_size//56
    m=gift(s,start,n)
    return chan.inject(m,'X(k)<=332&&Y(k)>=6&&Y(k)<=227','X(k)<=404&&Y(k)>=6&&Y(k)<=239')
@dataclass(frozen=True)
class Bridge:
    base:str
    dates:tuple
    tab:Scheme
    incoming:Path
    grid:object=tu.across
    store:Path=green
    def plate(self,d):
        need(d in self.dates,'date')
        return self.store/(self.base+'@'+str(d))
    def tag(self,n):return self.store/(n+'.bin')
    def rows(self,k):return masks(self.tag(k))
    def label(self,name=''):return self.store/(name or self.base)
    def header(self,source):
        f=self.store/(self.base+'.entry.json')
        return dict(entry=sh(f),source=hashlib.sha256(source.encode()).hexdigest())
    def export(self,write=False):
        j=self.base;s=self.tab
        entry=read(self.store/(j+'.entry.json'))
        src=bulkhead.cards(s,self.dates)
        meta=self.header(src)
        need(list(sorted(set(self.dates)))==list(self.dates) and 0<min(self.dates)<=max(self.dates)<entry['data']['first'],'strict early dates')
        need(all(entry[k]==v for k,v in chan.header(s).items())and entry['incoming']==(sh(self.incoming)if self.incoming else None),'source')
        with tempfile.TemporaryDirectory(dir=self.store.parent) as tmp:
            d=Path(tmp)
            table=d/'map';table.write_bytes(self.grid(s.tag).encode())
            rank=d/'marks';rank.write_bytes(gzip.decompress((self.store/(j+'.gz')).read_bytes()))
            need(sh(rank)==entry['plain'],'open')
            projection=d/'cert'
            t0=time.time()
            try:
                x=wsl(chan.hall.compile(d,src),table,str(s.ticks),str(s.mode),projection,self.incoming or '-',rank,d/'cut',timeout=502)
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
                fail=self.store.parent/(j+'-cut'+str(time.time_ns())+'.log')
                fail.write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout))
                print(fail.name,str(err.stderr)[:403]);raise
            price,stat=chan.hall.lens(x,s.ticks,True)
            need(price==entry['data']and sh(projection)==entry['projection'],'review')
            order=[tuple(map(int,r.split()[1:]))for r in x.splitlines()if r.startswith('Bridge ')]
            need([i for i,t,c in order]==list(self.dates),'order')
            for i,t,c in order:
                f=d/f'cut{i}';need(f.stat().st_size==c*56,'size')
                g=self.plate(i)
                if write and not g.exists():f.rename(g)
                else:need(sh(g)==sh(f),'published')
            print(j,'export',round(time.time()-t0,1),[c for i,t,c in order],stat,flush=True)
            meta.update(checks=stat)
        return self.evidence(meta,write)
    def evidence(self,report=None,write=False):
        j=self.base
        q=read(self.store/(j+'.entry.json'))
        rows=[list(map(int,v.split()[1:]))for v in (self.store/(j+'.out')).read_text().splitlines() if v.startswith('V ')][::-1]
        f=self.store/(j+'-bridge.json')
        if report is None:
            report=self.header(bulkhead.cards(self.tab,self.dates))
            report.update(checks=read(self.store/(j+'.checked.json'))['checks'])
        data={}
        seq=self.rows(j)
        need(len(seq)==len(rows)==self.tab.ticks,'counts')
        for i in self.dates:
            p=self.plate(i)
            need(q['data']['first']>i and rows[i][0]==i and p.stat().st_size==56*rows[i][3] and stamp_set(slots(p))==seq[i-1],'plane coverage')
            data[str(i)]=[rows[i][1],rows[i][2],rows[i][3],sh(p)]
        report['slices']=data;keep(f,report,write)
        return report
    def pin(self,prior,base,write=False):
        # Take the exact live bit of each starting box, not each token.
        d=slots(prior);n=len(d)
        z=gzip.decompress((self.store/(base+'.gz')).read_bytes())[-(4+(n+7)//8):]
        need(struct.unpack_from('<I',z)[0]==n,'size')
        m=np.unpackbits(np.frombuffer(z,dtype=np.uint8,offset=4),bitorder='little')[:n].astype(bool)
        v=read(self.store/(base+'.entry.json'))['data']['roots']
        need(v[:2]==[int(m.sum()),n]and v[0],'count')
        body=d[m];y=stamp_set(body)
        need(v[2]*4+4==len(y),'public count')
        path=self.store/(base+'.next')
        return put(path,body.tobytes(),write),y
    def emit(self,k,start,stop,s,previous,days,meet=None,write=False):
        need(0<=start<stop<=s.ticks<=self.tab.ticks,'clock')
        need(len(days)==stop-start-1,'marks')
        body=s.source
        if start:body=make_gift(body,start,previous)
        files=[west(previous)] if start else []
        key=Scheme('cut'+str(start),stop-start,s.mode,body)
        if meet is not None:
            need(stop in self.dates,'right')
            body=between(body,'void early(','void census(', 'void early(int,int,int,Sky){}\n')
            body=chan.inject(body,'    int n=stopAt-day;',f'    int n=stopAt-day+{s.ticks-stop};')
            body=chan.inject(body,'    if(!permitted(x,y,q,a))return;', '''    if(!permitted(x,y,q,a))return;
    if(day==stopAt){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }''')
            files.append(west(meet[0]))
            # install an overlap reader in front of this room's (larger) grid
            initial=chan.inject(body,'bool solid[39][62];int room;','bool solid[35][50];int room;')
            hanging=touch(Scheme(key.tag,key.ticks,key.mode,initial),len(slots(meet[0])))
            endcode=chan.inject(hanging.source,'bool solid[35][50];int room;','bool solid[39][62];int room;')
            key=Scheme(hanging.tag,key.ticks,key.mode,endcode)
        else:
            need(stop==s.ticks,'late window')
            # day-dependent continuation rules must be explicitly expressed
            # in the global clock. Do not change collision grace/debt tests.
            need(f'37+5*({s.ticks+2}-day)' in body or '&&y>37+' not in body,'date mapping')
            body=body.replace('if(day>=','if(day+'+str(start)+'>=').replace('37+5*('+str(s.ticks+2)+'-day)','37+5*('+str(s.ticks+2-start)+'-day)')
            key=Scheme(key.tag,key.ticks,key.mode,body)
        mask=put(self.store/(k+'-input.bin'),b''.join([*days,meet[1]if meet else bytes(4)]),write)
        return k,key,mask,lambda tag:'\n'.join(files+[self.grid(s.tag)])
def mainBridge():
    return Bridge('c',(20,30,40,50,60,70,80,88,95),branch(),green/'b-120.bin')
if __name__=='__main__':
    b=mainBridge()
    if sys.argv[1]=='make':b.export(True)
    elif sys.argv[1]=='audit':b.export(False)
    else:print(b.evidence()['checks'])
~~~~~~

<a id="src-ridge-price-py"></a>
## ridge_price.py

[回到本节](README.md)

~~~~~~python
"""A joint transfer price: ascent and the possible rider must be paid on the same timeline."""
from ford_d import *
sys.path.insert(0,str(RG.parent/'anchor8'))
import verify_anchor as anchor
from fractions import Fraction as Fr
def stages186():
    g=green
    b=('b',stream(),None,tu.across)
    c=('c',branch(),shortenA('b',120,False),tu.across)
    seq=[b,c]+[page(k,False)for k in 'defg']+[nineA('h'),payH('i'),go6A('ra',False),
          pathB('rb'),pathC('cc',False),pathD('ce',False),pathD('cf',False)]
    need([p[0]for p in seq]=='b c d e f g h i ra rb cc ce cf'.split(),'order')
    return seq
def table186(arcs=None,san=False):
    m=stages186()
    if arcs:need(0<=arcs[0]<arcs[1]<=len(m),'indices')
    entries={};pins={};t=[];r=[0,0,0]
    for i,e in enumerate(m):
        k,s,a,grid=e
        if arcs and arcs[0]<=i<arcs[1]:runQ(e,'read',san,timeout=550)
        entries[k]=v=chan.row(green,k,s,a)
        for suffix in ['.entry.json','.checked.json','.bin','.gz','.out']:pins[k+suffix]=sh(green/(k+suffix))
        if a:pins[a.name]=sh(a)
        q=v['entry']['data']
        need(q['roots'][1]==18375,'K')
        t.append([k,s.ticks,q['first'],q['roots'][0],q['slots']])
        r=[u+w for u,w in zip(r,v['checked']['checks'])]
    need([a[2]for a in t]==[93,96,99,99,101,101,104,104,104,104,104,105,0] and
         t[-1]==['cf',110,0,0,0],'rates')
    return dict(tests=entries,stamps=pins,rows=t,roll=r)
CAPS=[1123]*6+[884,680,525,400]
def width186():
    a=cert('arcade6')['movement']
    need(tu.broad()==cert('tunnel6a')['margins'],'horizon')
    need(tu.inspect_charge()==cert('tunnel6a')['cuts'],'charges')
    need(su.receipts()['joint']==181,'price base')
    need(su.clock_test()['velocity'][-1]<=3200,'horizontal growth')
    # Pre-activation widths and deposit cap at S or at w.
    trace=[]
    need(1001*4473933*1000<1000*268435456*17 and Fr(4473933,268435456)<Fr(100,5994),'rounding')
    for n,v in enumerate(CAPS):
        x=[6*5994+148*(v+1+41*i) for i in range(1,n+1)]
        need(sum(x)<189*5994,'shaft')
        # Crossing by actual t<=104: d<=t so no more than the indicated credit.
        # Later arrivals only need the 1123 bound and <=16 propagation steps.
        day=110-n
        for j in range(max(0,121-day)+1):
            need(j<=20 and 179*(v+1+41*j)<320000,'release')
        trace.append([n,day,v,x,sum(x),179*(v+1+41*(121-day))])
    need(1124+41<1200 and sum(trace[1][3])<69*5994,'no first hor rider')
    need(Fr(1201,1000)**2<Fr(148,100) and Fr(1201,1000)**3<Fr(179,100),'marks')
    need(min(a['clock'][14:])>=52690 and a['clock'][15]+1153000<1211000 and
           a['clock'][14]+1158000<1211000,'past car')
    amounts=[m+5 for m in cert('tunnel6a')['cuts']['vertical']]
    need(amounts==[x['total']-x['fee']+max(111,109+x['day'])for x in a['lift']],'retime')
    choices=dict(future=137+59,respawn=101+26+70,both=min(amounts),
          horizontal=101+2+16+67,lateCross=119+67,lateClamp=122+64,main=112+74)
    need(min(choices.values())==186,'J')
    alternatives=[101+40+111,101+40+111+15,101+40+111+8]
    need(all(x>=y for x,y in zip(alternatives,(227,266,256))),'long')
    return dict(speed=trace,vertical=amounts,direct=choices,detour=alternatives)
def new186():
    a=anchor.invoice(anchor.afloat(186))
    need(a['dfa']['proof']['result']==[636,636,636]and a['bill']['lower']==2286,'monitor')
    return a
if __name__=='__main__':
    print(width186()['direct'])
    print(new186()['bill'])
    print(table186()['rows'])
~~~~~~

<a id="src-ridgestep-lean"></a>
## RidgeStep.lean

[回到本节](README.md)

~~~~~~lean
-- Drift indexed by real reads at and before the upper curtain.
def cross : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v => cross n v + 6*5994 + 148*(v+1+41*(n+1))

def credit : Nat → Nat
  | 6 => 884
  | 7 => 680
  | 8 => 525
  | 9 => 400
  | _ => 1123

theorem payEarly : (List.range 10).all (fun i =>
    decide (cross i (credit i) < (2212-2023)*5994)) = true := by decide

theorem riderMiss (i j : Nat) (early : i < 10) (grant : j*5994 ≤ cross i (credit i)) :
    2023+j < 2212 := by
  have x := List.all_eq_true.mp payEarly i (List.mem_range.mpr early)
  simp only [decide_eq_true_eq] at x
  omega

theorem firstMiss (j : Nat) (grant : j*5994 ≤ cross 1 1123) :
    2023+j < 2092 := by
  have x : cross 1 1123 < (2092-2023)*5994 := by decide
  omega

theorem enter (a t : Nat) (free : t ≥ 101) (later : a ≥ t+2) :
    a+16+67 ≥ 186 ∧ a+8 > 110 := by omega

theorem endDate (s w : Nat) (crossed : s ≥ 112) (small : w+64 < 186) :
    w ≤ s+9 ∧ w ≤ 121 := by omega

theorem cap (i : Nat) (early : i < 10) :
    179*(credit i+1+41*(11+i)) < 320000 := by
  have a : (List.range 10).all (fun k =>
      decide (179*(credit k+1+41*(11+k)) < 320000)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp a i (List.mem_range.mpr early))

theorem sections (j : Nat) (k : Nat)
    (paid : j ≥ 112 ∧ k ≥ j+74 ∨ j ≥ 119 ∧ k ≥ j+67 ∨ j ≥ 122 ∧ k ≥ j+64) :
    186 ≤ k := by omega
~~~~~~

<a id="src-stage-py"></a>
## stage.py

[回到本节](README.md)

~~~~~~python
"""Absolute upper passage in 6c. Controllers use the public closure ABI."""
from green import *
def tile(gx,gy,actors=()):
    _,_,_,F=atlas()
    need(gx%8==gy%8==0,'map alignment')
    a=[str(len(actors))]+[' '.join(map(str,z))for z in actors]
    return '\n'.join(a+[''.join('1'if (gx//8+i-3,j-gy//8-3)in F else '0'for i in range(62))for j in range(39)])+'\n'
def face(tag=None):
    return tile(2312,1480)
def between(s,b,z,y=''):
    a=s.index(b);c=s.index(z,a+len(b))
    return s[:a]+y+s[c:]
def flat(s):
    s=between(s,'inline int boardAt(','inline bool bouncing(', 'inline bool lip(int,int){return false;}\n')
    s=between(s,'void prepare(int x,int f,int q,Sky a){','// Unknown directional input', 'void prepare(int x,int f,int q,Sky a){settleSnap(x,f,q,a);}\n')
    return between(s,'            int py=boardAt(x,y);','        }else normal(x,y,a,q,grace);','            inDash(x,y,a,q,grace);\n')
def east_body():
    s=flat(su.contour())
    s=between(s,'    if(y>=240||x<20)','    Meta &m=at(x,y);','''    if(y>109||x<180)return;
    req(x<=301&&y>=18,"open edge");
''')
    s=between(s,'    if(x>=99)census','    trans[2]++;','''    if(y-29>5*(stopAt-day))return;
    census(0,x);
    census(1,140-y);
    if(x>228)census(2,140-y);
    if(x>252)census(3,140-y);
    if(x>=284)census(4,140-y);
    if(x>=253&&a.charged)census(5,140-y);
    if(x>=253)census(6,int(a.r));
''')
    s=s.replace('a.u>=-14400&&a.u<=14400&&a.d<=14400&&a.d>=-14400','a.u>=-17460&&a.u<=17460&&a.d<=17460&&a.d>=-17460')
    return su.overlay(s,[
        ('    if(false){','    if(y<=29){'),
        ('for(int n:{105*YS,160*YS,3150,120*YS})','for(int n:{105*YS,160*YS,3150,185*YS})'),
        ('    if(x<14)return;','    if(x<175)return;'),
        ('if(b<12)continue;','if(b<174)continue;')])
def cliff(n=26,mode=0,top=1375,up=291,grant=11,vx=5000):
    s=east_body()
    s=su.overlay(s,[
     ('for(int x=44;x<=92;x++)for(int y=125;y<=129;y++){',f'''for(int x=180;x<=228;x++)for(int y={1480-top};y<=109;y++){{
        if(rock(x,y))continue;'''),
     ('a.u=a.d=240*YS;',f'a.u={up}*YS;a.d=240*YS;'),
     ('a.high=14;a.kick=9;',f'a.high=14;a.kick={grant};'),
     ('b.vy(170*YS);','b.u=170*YS;b.d=0;'),
     ('a.fresh(HI);',f'a.fresh({vx}*XS);'),('a.wr[i]=a.wl[i]=HI;',f'a.wr[i]=a.wl[i]={vx}*XS;')])
    return Scheme('ridge',n,mode,s)
def probe(tag,s,grid=face,prev=None,dest=RG,hist=True,seconds=255):
    f=dest/(tag+'.out')
    need(not f.exists(),'existing log')
    with tempfile.TemporaryDirectory(dir=dest)as temp:
        d=Path(temp);m=d/'map';m.write_bytes(grid(s.tag).encode())
        start=time.time()
        try:res=wsl(chan.hall.compile(d,s.source),m,str(s.ticks),str(s.mode),str(int(hist)),'-',prev or '-',timeout=seconds)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            bad=dest/(tag+str(time.time_ns())+'.log')
            bad.write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print(bad.name,str(err.stderr)[:450],str(err.stdout)[-250:]);raise
        f.write_bytes(res.encode())
        rows=[list(map(int,t.split()))for t in res.splitlines()if t[0].isdigit()]
        print(tag,round(time.time()-start,2),next((z for z in res.splitlines()if z.startswith('Goal')),'none'),rows[-1][:13],sum(z[1]for z in rows),flush=True)
        return res
def go(tag,s,grid=face,prev=None,dest=green,mode='both',san=False,timeout=275):
    m=mode in ('both','make')
    with tempfile.TemporaryDirectory(dir=dest.parent)as tmp:
        p=dest/(prev+'.bin')if type(prev)==str else prev
        return chan.hall.ledger(dest,tag,s,p,make=m,review=mode!='make',no_sanitize=not san,
                 at=None if m else Path(tmp),certify=mode=='check',grid=grid,timeout=timeout)
if __name__=='__main__':
    probe(sys.argv[1],cliff(*map(int,sys.argv[2:])))
~~~~~~

<a id="src-talus-py"></a>
## talus.py

[回到本节](README.md)

~~~~~~python
from flood import *
tu.rules['sky']=r'''
    if(x>=85||y>=167)flags|=2+1;
    if(x>=97&&y<=153){
        flags|=4+8+128+256;
        if(a.high)key|=K(a.high)<<58;
        if(channel>=700){
            flags|=16+32;
            if(channel>=1430)key|=K(1+min(31,(channel-1430)/90))<<49;
        }
    }
    if(y>=167&&x<118)flags|=4;
'''
def ticket(k=112,law='sky',which=0):
    z=stream(k-2,law)
    # x==405 may denote a clipped horizontal sweep. Only use a bound
    # sat at the same event, never combine extrema from different histories.
    s=z.source
    v='''
    const int ell=__K__-day;
    if(day>=101&&1000*(1240-y+9)+4001*ell<1211000){
        static constexpr int caps[]={1123,1123,1123,1123,1123,1123,884,680,525,400};
        int t=ell-2;
        int ux=max((int)a.r,(int)a.wr[0]);
        int both=max(ux,max((int)a.l,(int)a.wl[0]));
        if(t>=0&&t<=9&&(t<=5||ux<=caps[t]*XS)&&
           (t<=5||both<=caps[t]*XS))return;
    }
'''
    y=chan.inject(s,'    terminal();\n    if(victory<0)',v.replace('__K__',str(k))+'    terminal();\n    if(victory<0)')
    return Scheme(z.tag,z.ticks,z.mode,y)
def path8(n,base,s,write=False):
    t=read(green/(base+'.entry.json'))['scenario'][1]
    return n,s,(green/(base+'.bin')if s.ticks==t else shortenA(base,s.ticks,write)),tu.across
def nineA(k,write=False):
    if k=='h':return path8(k,'g',ticket(),write)
    raise ValueError(k)
if __name__=='__main__':
    mode=sys.argv[2]if len(sys.argv)>2 else 'both'
    runQ(nineA(sys.argv[1],mode in ('both','make')),mode)
~~~~~~

<a id="src-verify-ridge6c-py"></a>
## verify_ridge6c.py

[回到本节](README.md)

~~~~~~python
from ridge_price import *
import argparse
def sources186():
    a=cert('anchor8')
    key='8d6cf46cc914dee230fd1586f9492221770507397fdd764b6bbe25c7a84ae4a1'
    need(sh(anchor.AN/'certificate.json')==key,'previous')
    for k,v in a['files'].items():need(sh(anchor.AN/k)==v,k)
    need(a['bill']==anchor.invoice(anchor.afloat())['bill'],'inherited price')
    b=cert('summit6b')
    need(sh(su.COLD/'certificate.json')=='12e85f58ebe25d92146f860d1a090814469334a90f80c74fa7ebe25579ee36f0','Summit')
    need(su.bond()==b['parents'],'upstream')
    for k,x in b['files'].items():need(sh(su.COLD/k)==x,'source: '+k)
    need(su.clock_test()['dates']==b['clock']['dates'],'cold start')
    return {'anchor8':key,'summit6b':sh(su.COLD/'certificate.json'),'tunnel6a':sh(P/'tunnel6a/certificate.json')}
def proof186(write,q):
    s=(GL/'Reduct.lean').read_text(encoding='utf8')
    a=s[:s.index('-- A local schedule')].replace('namespace Gallery','namespace North')
    a+=(RG/'RidgeStep.lean').read_text(encoding='utf8')
    f=RG/'Basis.lean'
    if write:f.write_bytes(a.encode())
    need(f.read_bytes()==a.encode(),'proof')
    return before.leangen(RG,'North','Basis.lean',q,write)
def review186(write=False,arcs=None,sanitize=False):
    f=RG/'certificate.json'
    need(not write or not f.exists(),'sealed')
    parents=sources186();m=table186(arcs,sanitize)
    w=width186();q=new186()
    v=proof186(write,q['dfa']['proof'])
    code='verify_ridge6c ridge_price ford_d ford_closure ford_b keel_A ford_cap talus flood melts ports ford basins stage green'.split()
    files={k:sh(RG/k)for k in [x+'.py'for x in code]+['RidgeStep.lean','Basis.lean','North.lean','All.lean']}
    keep(f,dict(parents=parents,files=files,closure=m,widths=w,**q,lean=v,liveGameAdvanced=False),write)
    print('North',q['bill']['lower'],q['bill']['west'],q['bill']['gap'],len(v),m['roll'],sh(f))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true');p.add_argument('--sanitize',action='store_true')
    p.add_argument('--arcs',nargs=2,type=int)
    review186(**vars(p.parse_args()))
~~~~~~
