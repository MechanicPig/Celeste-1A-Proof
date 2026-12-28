# needle12a · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Needle.lean](Needle.lean)

- [Ledger.lean](#src-ledger-lean)
- [narc.py](#src-narc-py)
- [nbase.py](#src-nbase-py)
- [nbill.py](#src-nbill-py)
- [nclear.py](#src-nclear-py)
- [nclock.py](#src-nclock-py)
- [ncold.py](#src-ncold-py)
- [ncompare.py](#src-ncompare-py)
- [ncurrent.py](#src-ncurrent-py)
- [nexample.py](#src-nexample-py)
- [nglass.py](#src-nglass-py)
- [nhot.py](#src-nhot-py)
- [nledger.py](#src-nledger-py)
- [nloft.py](#src-nloft-py)
- [nmark.py](#src-nmark-py)
- [npass.py](#src-npass-py)
- [npath.py](#src-npath-py)
- [npurse.py](#src-npurse-py)
- [nrail.py](#src-nrail-py)
- [nrecord.py](#src-nrecord-py)
- [nrelay.py](#src-nrelay-py)
- [nseat.py](#src-nseat-py)
- [nsill.py](#src-nsill-py)
- [nstrip.py](#src-nstrip-py)
- [Premises.lean](#src-premises-lean)
- [verify_needle.py](#src-verify-needle-py)

<a id="src-ledger-lean"></a>
## Ledger.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
namespace Needle

-- Day-indexed inclusion. No interchangeability of positions or suffix optimum.
inductive Path {σ : Type} (move : Nat → σ → σ → Prop)
    (start : Nat) (x : σ) : Nat → σ → Prop
| refl : Path move start x start x
| next {t u v} : Path move start x t u → move t u v → Path move start x (t+1) v

theorem transfer {σ δ : Type} {move : Nat → σ → σ → Prop} {live : Nat → δ → Prop}
    {rep : Nat → σ → δ → Prop} {s t : Nat} {x y : σ}
    (init : ∃ a, live s a ∧ rep s x a)
    (advance : ∀ n u v a, live n a → rep n u a → move n u v →
      ∃ b, live (n+1) b ∧ rep (n+1) v b)
    (h : Path move s x t y) : ∃ a, live t a ∧ rep t y a := by
  induction h with
  | refl => exact init
  | @next k u v _ step ih =>
    obtain ⟨a, ha, hu⟩ := ih
    exact advance k u v a ha hu step

theorem transfer_exclusion {σ δ : Type} {move : Nat → σ → σ → Prop}
    {live : Nat → δ → Prop} {rep : Nat → σ → δ → Prop} {s t : Nat} {x y : σ}
    (init : ∃ a, live s a ∧ rep s x a)
    (advance : ∀ n u v a, live n a → rep n u a → move n u v →
      ∃ b, live (n+1) b ∧ rep (n+1) v b)
    (none : ∀ a, live t a → ¬rep t y a) (h : Path move s x t y) : False := by
  obtain ⟨a,ha,hb⟩ := transfer init advance h
  exact none _ ha hb

-- A cold birth may have more time left. Count alone cannot preserve the
-- right to vertical lift; below the predicate also survives the join.
def Hot (last maxHold day left : Nat) : Prop :=
  0 < left ∧ day + left ≤ last + maxHold
theorem hot_merge {l t d a b : Nat} (agree : Hot l t d a ↔ Hot l t d b) :
    Hot l t d (max a b) ↔ Hot l t d a := by unfold Hot at *; omega
theorem hot_age {l t d a : Nat} (old : 1 < a) :
    Hot l t (d+1) (a-1) ↔ Hot l t d a := by unfold Hot; omega
theorem hot_pay {l t d a : Nat} (old : Hot l t d a) :
    d+1+a ≤ l+(t+1) := by unfold Hot at old; omega
theorem cap_half {v : Nat} (clip : v ≤ 130) : 105+v ≤ 2*118 := by omega
theorem charge_width :
  2100 + (1700*7 + 43*28) > 24*600 := by decide
theorem active_width : 6*210 + 250 > 24*60 ∧ 6*250 > 24*60 := by decide
theorem half_width : (5*325 - 11*10) > 24*60 ∧ 52500 > 3*15001 := by decide

-- A stored jump cannot remain young through a paid descent.
theorem lateAge {g₀ g k age : Nat} (a : 2944000 ≤ g₀) (b : g ≤ 2910000)
    (fall : g₀ ≤ 1000 + g + 4001*k) (enter : k+1 ≤ age) :
    9 ≤ k ∧ 15-age ≤ 5 := by omega
theorem coast {p : Nat} (k : p ≤ 10) : 2801001 + 3000*p < 2869000 := by omega
theorem coast_slow {p : Nat}
    (reach : 2869000 ≤ 2801001 + 30000 + 2001*(p-10)) : 29 ≤ p := by omega
theorem weak {t : Nat} (reach : 2869000 ≤ 2801001 + 3000*t + 10010) :
    20 ≤ t := by omega
theorem needs_press {t : Nat}
    (reach : 2869000 ≤ 2801002 + 3000*(t-1) + 10010) : 21 ≤ t := by omega
theorem not_UP {t : Nat}
    (reach : 2869000 ≤ 2801002 + 3000*(t-1)) : 24 ≤ t := by omega

def launch (p j : Nat) :=
  2801002 + 3000*min 10 p + 2001*(p-10) + 4001*j
def rayDate : List (Nat) := [29, 28, 27, 26, 25, 24, 23, 22, 21, 21]
def cold : List (Nat × Nat) := [(29, 61), (20, 70), (21, 69), (24, 66), (29, 62), (28, 62), (27, 64), (26, 64), (25, 65), (24, 66), (23, 67), (22, 68), (21, 70), (21, 70)]
def low : List (Nat × Nat × Nat) := [(46, 46, 46), (48, 45, 46), (49, 46, 46), (51, 48, 47), (52, 49, 48), (51, 47, 48), (50, 46, 48), (50, 45, 48), (51, 45, 48), (53, 48, 49), (54, 48, 50), (55, 49, 51), (56, 50, 52), (58, 53, 53), (59, 54, 54), (60, 55, 55), (61, 56, 56), (63, 58, 57), (64, 59, 58), (65, 60, 59), (67, 62, 60), (68, 63, 61), (69, 64, 62), (71, 66, 63), (72, 67, 64), (73, 68, 65), (75, 71, 66)]
def alt : List (Nat) := [299, 298, 326, 319, 297, 297, 312, 297, 352, 352, 352, 352, 322, 322, 322, 301, 301, 301, 301, 301, 371, 371, 371, 301, 301, 341, 301, 301, 301, 301, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333]
def east : List (Nat) := [926, 939, 1044, 1088, 1050, 1229, 1032]
def west : List (Nat) := [971, 1007, 1112, 1024, 986, 1165, 968]
theorem minray : ((List.range 10).all fun j =>
    ((List.range 30).all fun p => decide
      (launch p (j+1) < 2869000 ∨ rayDate.getD j 0 ≤ p+1+(j+1)))) = true := by
  decide +kernel
theorem cold_price : (cold.all fun r => decide (90 ≤ r.1+r.2)) = true := by decide +kernel
theorem cold_branch {k b r p q : Nat}
    (ordered : k ≤ b) (fee : (p,q) ∈ cold) (tape : b+p+q ≤ r) :
    k+90 ≤ r := by
  have : 90 ≤ p+q := of_decide_eq_true (List.all_eq_true.mp cold_price _ fee)
  omega

theorem renewal {k f a t : Nat}
    (high : k+44 ≤ f) (drop : f+9+1 ≤ a) (suffix : a+36 ≤ t) : k+90 ≤ t := by omega
theorem slots : (low.all fun r => decide (46 ≤ r.1 ∧ 45 ≤ r.2.1 ∧ 46 ≤ r.2.2)) = true := by
  decide +kernel
theorem low_return {a r x y z : Nat} (day : (x,y,z) ∈ low)
    (use : a+x+36 ≤ r ∨ a+y+37 ≤ r ∨ a+z+36 ≤ r) : a+82 ≤ r := by
  have : 46 ≤ x ∧ 45 ≤ y ∧ 46 ≤ z := of_decide_eq_true (List.all_eq_true.mp slots _ day)
  omega
theorem more_low {a r : Nat}
    (extra : a+50+36 ≤ r ∨ a+24+4+12+17+30 ≤ r ∨ a+24+4+16+24+21 ≤ r ∨
             a+43+4+7+1+30 ≤ r) : a+82 ≤ r := by omega
theorem calendar {d a r : Nat}
    (dated : d+10 ≤ r-a)
    (cell : 71 < d+(r-(a+10+d))) : a+82 ≤ r := by omega

def Window (k a r : Nat) : Prop :=
   104 < r ∨ k+90 ≤ r ∨ a+82 ≤ r
theorem direct {l k a r : Nat} (h : Window k a r)
    (one : 112 ≤ l) (two : 127 ≤ l+k) (three : 135 ≤ l+a) :
    297 ≤ l+r+80 := by unfold Window at h; omega
theorem fresh {k a r : Nat} (h : Window k a r) (one : 2 ≤ k) (two : 2 ≤ a) :
    84 ≤ r := by unfold Window at h; omega
theorem rebuild {l r : Nat} (one : 112 ≤ l) (two : 84 ≤ r) :
    297 ≤ l+80+26+r := by omega
theorem fee_alt : (alt.all fun r => decide (297 ≤ r)) = true := by decide +kernel
theorem detour {t : Nat} (different : 9*37 ≤ t ∨ ∃ r ∈ alt, r ≤ t) : 297 ≤ t := by
  rcases different with h | ⟨r,hr,ht⟩
  · omega
  · have : 297 ≤ r := of_decide_eq_true (List.all_eq_true.mp fee_alt _ hr)
    omega
theorem front : (east.all fun r => decide (926 ≤ r)) = true := by decide +kernel
theorem back : (west.all fun r => decide (968 ≤ r)) = true := by decide +kernel
theorem chapter {u v t : Nat} (prior : 1671 ≤ u) (paid : u+v ≤ t)
    (terminal : (∃ i ∈ east, i ≤ v) ∨ (∃ i ∈ west, i ≤ v)) :
    2597 ≤ t := by
  rcases terminal with ⟨i,hi,hv⟩|⟨i,hi,hv⟩
  · have : 926 ≤ i := of_decide_eq_true (List.all_eq_true.mp front _ hi)
    omega
  · have : 968 ≤ i := of_decide_eq_true (List.all_eq_true.mp back _ hi)
    omega
theorem west_fee {u v t : Nat} (prior : 1671 ≤ u) (paid : u+v ≤ t)
    (terminal : ∃ i ∈ west, i ≤ v) : 2639 ≤ t := by
  obtain ⟨i,hi,hv⟩ := terminal
  have : 968 ≤ i := of_decide_eq_true (List.all_eq_true.mp back _ hi)
  omega
theorem units : 2597*17=44149 ∧ 2639*17=44863 ∧ 2887-2597=290 := by decide
~~~~~~

<a id="src-narc-py"></a>
## narc.py

[回到本节](README.md)

~~~~~~python
"""High then low: an old arc need not have vanished; pay for its age."""
import nbase
from nloft import *
def afterN(z):
    aux,age=z.split('~')
    n,m,s,g,v=aeroN(aux)
    need('a.attack=0;a.extra'in s,'not new')
    s=chan.inject(s,'a.clk=12;a.jump=11;a.high=0;a.half=11;',f'a.clk=12;a.jump=11;a.high={int(age)};a.half=11;')
    return n,m,s,g,v
if __name__=='__main__':
    for v in sys.argv[1:]:testN(v,afterN)
~~~~~~

<a id="src-nbase-py"></a>
## nbase.py

[回到本节](README.md)

~~~~~~python
"""After the western first cut in 12a, price the inherited launch itself."""
from pathlib import Path
import sys
ND=Path(__file__).resolve().parent
sys.path.insert(0,str(ND.parent/'arbor6'))
from arbase import *
sys.path.insert(0,str(ND.parent/'cleft12'))
import cleft as cle
from cleft import od,ot,osr,ob,ou
import arheight, arvars
from types import FunctionType
TC=ND/'trial';NO=ND/'checks'
def anchorN():
    p=ND.parent/'arbor6/certificate.json'
    need(sh(p)=='b139e551db4ca1e36c0483cc2058beca54efc675175528309280cab07236107b','parent')
    return read(p)
def testN(text,make,t=535):
    name,plan,*prior=text.split(':')
    n,m,s,g,*more=make(plan)
    r=od.trialsH(name,n,m,s,folder=TC,lens=name.endswith('b'),hist=name.endswith('h'),prior=TC/(prior[0]+'.bin') if prior else None,footprint=g,extra=more[0]if more else None,timeout=t)
    z=[int(v.split()[1])for v in r.splitlines()if v.startswith('Goal')]
    print(name,len(z),z[:2],r.splitlines()[-1][:64],flush=True)
    return r
def getN(k,cnt=None,m=None):
    f,code,*_=osr.CO[k]if k in osr.CO else osr.WAVES[k]
    vals=code.split('.')
    j=0 if f==ou.pureO else 2
    if cnt is not None:vals[j]=str(cnt)
    if m is not None:vals[j+1]=str(m)
    return f('.'.join(vals))
def snippetN(k):
    s=getN(k)[2]
    a=s.index('void launch()')
    return s[a:s.index('#ifndef PROFILE',a)]
if __name__=='__main__':print(anchorN()['bill'],list(osr.CO),list(osr.WAVES))
~~~~~~

<a id="src-nbill-py"></a>
## nbill.py

[回到本节](README.md)

~~~~~~python
"""Every competing 12->end history. The old detector is a relaxation,
so even several impossible words must receive a sound minimum price."""
import nbase
from nclock import *
def rateN(bits,base):
    # Lower prices are attached to entire histories. On a control branch
    # 0 means use only the already sealed Cleft quote.
    z=base['doors']
    on=lambda i:bool(bits>>i&1)
    rows=[]
    for word,v,k in z:
        j=len(word)-1
        if v is None:
            need(k=='not adjacent'and word[1]in ('10a','9b'),'unwarranted deletion')
            rows.append([word,None,-1]);continue
        need(word[-3:]==['12','12a','end']and 4<=j<=8,'terminal')
        i=7;n=v
        if j==4 and k=='renewed':
            need(word[1]=='11:E','hole')
            i=2;n=160+15+40+84
        elif j==4 and k=='first east':
            need(word[1]=='12a','first east')
            # Revisit: five <=10 gains do not reach alpha, then >=21.
            i=3;n=160+112+26
        elif j==4 and k=='shutter':
            need(word[1]=='12z','static')
            i=4;n=160+82+84
        elif j in [6,7]and word.count('12a')==1:
            need(v>=(240 if j==6 else 7*37)+37,'fresh predecessor')
            if j==6 and word[1]=='11:E':
                i=5;n=240+15+42
            if j==7:
                i=6;n=7*37+42
        elif j==7:
            need(word[1]in ('12a','12z'),'revisit')
            i=6;n=7*37+(112 if word[1]=='12a' else 82)
        need(n>=v and n>=297,'detour '+str([word,n]))
        rows.append([word,n if on(i)else v,i])
    vals=[v for _,v,_ in rows if v]
    usual=80+112+(105 if on(0)else 96)
    rebuild=80+112+26+(84 if on(1)else 75)
    root=min(usual,rebuild,min(vals),9*37)
    return dict(doors=rows,minimum=min(vals),straight=usual,rebuild=rebuild,cost=root)
def wholeN():
    ref=anchorN()
    base=cert('cleft12')['loops']
    from cleft_bill import routeC
    need(base==routeC() and base['cost']==288,'inherited')
    keys=[rateN(m,base)['cost'] for m in range(128)]
    z=rateN(127,base);fee=z['cost'];bonus=fee-288
    lose=[keys[127^(1<<j)] for j in range(7)]
    need(keys[0]==288 and fee==297 and len(z['doors'])==110 and sum(bool(x[1])for x in z['doors'])==90,'prices')
    need(all(keys[j]<=keys[j|1<<k] for j in range(128)for k in range(7)),'monotone')
    old=ref['bill'];f=old['first9']
    arms=[[v+bonus*int(k in (0,3))for k,v in enumerate(x)]for x in ref['arms']]
    mins=[min(r)for r in arms]
    rows=[[a,b,m+bonus*(a=='12'),n,g-bonus*(a=='12')] for a,b,m,n,g in ref['official']]
    lo,west=[f+p for p in mins]
    need([f,mins,lo,west]==[1671,[926,968],2597,2639] and
         [sum(q[j]for q in rows) for j in (2,3,4)]==[lo,2887,290],'chapter')
    cost=dict(old,lower=lo,west=west,after9=mins,ms=17*lo,westMs=17*west,gap=2887-lo)
    actual=ROOT/'fork1/race_resume/result.json';q=read(actual)
    need(sh(actual)==ref['recorded']and all(q[key]for key in ('completed','valid','recorded_from_start'))
         and [q[key]for key in ('map','side','slot','native_ticks_100ns','paid_game_ticks')]==
         ['Celeste/1-ForsakenCity','A',14,490790000,2887],'upper')
    return dict(arms=arms,prior=old,bill=cost,official=rows,loops=z,
        controls=dict(all=keys,lose=lose),recorded=ref['recorded'],gameAdvanced=False)
~~~~~~

<a id="src-nclear-py"></a>
## nclear.py

[回到本节](README.md)

~~~~~~python
"""Test obligations on the incarnation of the still-live attack.
The crossing is at gamma, not the post-room entry."""
import nbase
from ncold import *
def clearN(z):
    k,n,p,m,ctrl,*ops=z.split('.')
    n,m,s,g,r=mainN('.'.join([k,n,p,m]+ops))
    pos=s.index('void launch()')
    a=s[pos:];ctrl=int(ctrl)
    if ctrl&1:a=chan.inject(a,'a.hop=1;a.refund=12;', 'a.hop=0;a.refund=0;')
    if ctrl&2:a=chan.inject(a,'a.grace=5;', 'a.grace=0;')
    if ctrl&4:a=chan.inject(a,'a.jump=11;a.high=14;a.half=11;', 'a.jump=a.high=a.half=0;')
    if ctrl&8:
        a=chan.inject(a,'a.attack=18;a.extra=a.i2=18;', 'a.attack=18;a.extra=a.i2=0;')
    s=s[:pos]+a
    if ctrl&16:
        s=chan.inject(s,'    if(day<=6)key',r'''    if(a.high)key|=K(a.high)<<48;
    if(day<=6)key''')
    if ctrl&32:s=chan.inject(s,'    if(day<=6)key',r'''    if(a.u>0)key|=K((a.u>6300)+(a.u>7200)*2+(a.u>8700)*4)<<52;
    if(day<=6)key''')
    return n,m,s,g,r
if __name__=='__main__':
    for v in sys.argv[1:]:testN(v,clearN)
~~~~~~

<a id="src-nclock-py"></a>
## nclock.py

[回到本节](README.md)

~~~~~~python
"""Relative clocks in 12a. These are time/stock constraints, not modified inputs."""
import nbase
from nbase import *
from nrecord import bookN,hotN,coldN
from fractions import Fraction as F
from or_wake import clearanceO,speedsO
from itertools import product
import struct
def coldClockN():
    old=ot.gateO()
    need(old==cert('oriel12')['static'] and old['first']==[34,39,44],'cold clock parent')
    def coast(p):
        return min(10,p)*3000+max(0,p-10)*2001
    def bill(p,j):
        need(0<=p and 0<=j<=10,'timing')
        return 2801001+coast(p)+int(j>0)+4001*j
    def row(k,j,day):
        spec=coldN[k].split('.')
        fee=int(spec[2])+1
        need(day+fee>=90,'cheap '+k)
        if j>0:need(spec[0]=='ray' and int(spec[1])<=j,'pure')
        return [k,j,day,fee]
    simple=[
        ('purse',lambda t:bill(t,0)),
        ('stale',lambda t:2801001+3000*t+1001*min(t,10)),
        ('alarm',lambda t:2801002+3000*(t-1)+1001*min(t-1,10)),
        ('leaning',lambda t:2801002+3000*(t-1))]
    rows=[]
    for k,cost in simple:
        day=next(i for i in range(1,43) if cost(i)>=2869000)
        rows.append(row(k,0,day))
    # All 10 times since direction chosen, not 10 raw input indices.
    for j in range(1,11):
        label=max(i for i in (1,3,5,6,7,8,9)if i<=j)
        p=next(i for i in range(42)if bill(i,j)>=2869000)
        rows.append(row('shaft'+str(label),j,p+j+1))
    need([r[2] for r in rows]==[29,20,21,24,29,28,27,26,25,24,23,22,21,21],'gate')
    # The descending credit is an upper envelope on minus g plus up to 1.
    tower=[-2944000+1000+4001*i for i in range(10)]
    need(tower[8]<-2910000<=tower[9] and 44+9+1+36>89,'return arc')
    need(15-9-1==5 and 10+1>5 and 18<20,'leases')
    # A post-movement witness can be up to four/five above its own day,
    # but before the movement x or g have to admit an actual interaction.
    scans=[]
    for p in range(31):
        g=2840+ot.DX[p]
        if g+3<2869:
            need(g+4<2869,'no post drift from active side')
            continue
        d=p-2
        need(d>=16 and (p+7)+1==10+d,'first P')
        scans.append([p,d,g,g+5])
    need(scans[0][:2]==[18,16] and scans[-1][1]==28 and 10+71==81,'witness')
    return dict(price=rows,prior=old['first'],returnCredit=tower,scan=scans)
def freshN():
    # Last chamber under ordinary non-flight histories. The last fresh 12a
    # costs at least 42 even if the incoming heat is unconstrained.
    # The *last* upward displacement by V pays by position, not by adding
    # another copy of the main movement. The first passenger is >=1.
    stages=[]
    for j in range(1,21):
        raw=2809000+j*5000
        if j>=10:
            p=j-7
            raw=max(raw,(2841+ot.DX[p])*1000)
        stages.append(raw)
    best=[max(stages[i-1]+5000*(j-i) for i in range(1,j+1))for j in range(1,21)]
    need(max(best)<2911000 and 21+21==42,'fresh loose')
    need(2809+5*10<2911 and 5+21==26,'repeat')
    # Cold ordinary renewals and their final local rebuilds have >=2 to k.
    # On a fresh horizontal transition no Y remainder is inherited.
    need(2792000+4001<2797000 and 83-2<=81 and 83<=104,'fresh envelope')
    return dict(free=best,normal=84,unrestricted=42,repeat=26)
def lowClockN():
    dates=ot.timingsO()
    need(dates==cert('oriel12')['slots'],'clocks')
    s=dates['clock']
    def steps(v,h):
        m=ot.heightO(v)
        return next(z for z in range(70)if z*m+min(z,10)*max(4001-m,0)>=h)
    high=2944
    body=[]
    for p,t,d,y,v,drop,l,east in s:
        # i=1 at the first P after S_T. No renewals. The latest hot
        # wall launch is i=10, with at most 14 further holds. In this
        # branch pure U movement cannot occur at i>10.
        need(t==p+7 and t+1==d+10 and drop>=1 and l+drop>=26,'phase')
        base=max(185,105+v)
        nonq=drop+steps(base,119000)
        def qspeed(i):
            best=max(base,160+v-14*max(0,i-24))
            return max(ot.heightO(best),4001 if i<=10 else 0)
        total=0
        for ii in range(drop+1,85):
            total+=qspeed(ii)
            if total>=119000:break
        # after a low reset or a second visit to the hot east high board
        # we use separate dates, not this speed partition
        hp=12+steps(max(185,160+v),84000)
        need(nonq>=26 and t+nonq>=46,'A1 low weak')
        need(ii>=26 and t+ii>=45 and total>=119000,'A1 low hot')
        need(hp>=26 and t+hp>=46,'A2 H')
        # Non-hot remaining ordinary speed at i>=26: last revival at
        # i<=10, plus 11 further actions, then five losses at 14.
        need(235-5*14<=185 and 290-16*14<=185,'low heating')
        # Additional recharges after S_T are alternatives.
        down=(y-42-2744+9)//10
        need(down>=6 and int(2911-2745)==166 and down+34>=40 and t+down+34>=50,'late low')
        old=min(drop+l,12+east)
        need(t+old>=43 and old>=26,'old general')
        # High before the last low. Count the complete excursion either
        # from the high to the last low or from the low through the high.
        first=next(i for i in range(70)if (y+1+5*i)>=2911)
        need(first>=1 and t+first>=24,'first high gate')
        # 2944 -> 2826 needs at least 12 at 10/day; then 17 more,
        # then the already sealed universal melt fee (alpha-T >= 33). If lower than 2792, need >=24 more.
        need(first+4+12+17>=26 and t+first+4+12+17+30>81,'high before H')
        need(t+first+4+16+24+21>81,'high before low')
        # If a high slat is reached after the last low, the earlier
        # crossing counted at t+old is not the last alpha.
        need(t+old+4+7+1+30>81,'late board')
        body.append([p,t,drop,nonq,t+nonq,ii,t+ii,hp,t+hp,down])
    need([min(a[i]for a in body)for i in [4,6,8]]==[46,45,46],'minima')
    highSeq=[2915000]
    for i in range(4):highSeq.append(ot.upstairs.bonus(highSeq[-1])+5000)
    need(max(highSeq[:4])<2944000 and 2944-8-5*5>2910,'high returns')
    return dict(sales=body,slat=highSeq,highReset=9,late=30)
def axesN():
    # Oriel rollout uses min(day+2,30). Check each eligibility mask.
    pocket={}
    for name,z in hotN.items():
        tag,l,h,n,law,mode,k,q,*rest=z.split('.')
        l,h=map(int,(l,h))
        need(n=='71'and mode=='67'and law=='7'and k=='19'and q=='1','entry flags')
        rate=min(130,ot.VX[h+2])
        for d in range(l,h+1):
            adr=tag+'_'+str(d)
            need(adr not in pocket and rate>=min(130,ot.VX[d+2]),'phase')
            need(d+71-d+10==81 and d+10+14<=h+10+14,'rate')
            pocket[adr]=[name,l,h,rate,d+10,ot.DX[d+2]-ot.DX[d+1]]
    need(set(pocket)=={q+'_'+str(d) for q in 'cnau' for d in range(1,29)},'supply')
    need({k for k,v in pocket.items()if not v[-1]}=={q+'_2'for q in 'cnau'},'empty motion')
    return pocket
def clocksN():
    return dict(fresh=freshN(),cold=coldClockN(),low=lowClockN(),active=axesN())
if __name__=='__main__':
    c=clocksN();print(c['low']['sales'][:3],len(c['active']))
~~~~~~

<a id="src-ncold-py"></a>
## ncold.py

[回到本节](README.md)

~~~~~~python
import nbase
from nbase import *
def ruleN(s,law):
    if law&1:
        s=arvars.bonkPin(s)
        if 'int v=m.can1[0]||m.can1[1]?20:160;'in s:s=chan.inject(s,'int v=m.can1[0]||m.can1[1]?20:160;','int v=m.in[1]||m.can1[0]||m.can1[1]?20:160;')
    if law&2:s=arvars.zeroF(s,7)
    if law&4:s=arvars.varianceAR(s,7)
    if law&8:s=chan.inject(s,'    if(day<=6)key',r'''    if(a.u>0)key|=K((a.u>6301)+(a.u>7201)*2)<<34;
    if(day<=6)key''')
    return s
def mainN(plan):
    k,v,law,m,*ops=plan.split('.')
    t=int(v);law=int(law)
    n,m,s,g,z=getN(k,t,int(m))
    s=ruleN(s,law)
    if k=='bank'and 'weak'in ops:
        s=chan.inject(s,'a.u=10200;a.d=0;','a.u=7200;a.d=0;')
    if 'signed'in ops:
        s=chan.inject(s,'a.u=10200;a.d=0;','a.u=10200;a.d=-15;')
    for a in ops:
        if a.startswith('u'):
            y=int(a[1:])
            s=s.replace('a.r=30000;a.l=30000;',f'a.r={y*6};a.l={y*6};')
            s=s.replace('a.wr[j]=30000,a.wl[j]=30000;',f'a.wr[j]={y*6},a.wl[j]={y*6};')
    return n,m,s,g,z
if __name__=='__main__':
    for v in sys.argv[1:]:testN(v,mainN)
~~~~~~

<a id="src-ncompare-py"></a>
## ncompare.py

[回到本节](README.md)

~~~~~~python
"""Ablate a single parameter in already generated scalar statements.
Non-zero is not sufficient: require a positive end event, never a failed parse.
Early fee tables stay exactly as before, even in the altered program.
"""
import nbase
from nrecord import *
import re,subprocess,time
testsN={
   'renew': ('ridgeAge',[('a.jump=11;a.high=5;', 'a.jump=11;a.high=15;')]),
   'short': ('a12',[('if(day<14)firstTab','if(day<6)firstTab'),('day<12||day>14','day<1||day>6'),
                   ('constexpr int heat=130*YS;', 'constexpr int heat=79*YS;')]),
   'push': ('a12',[('if(day<14)firstTab','if(day<6)firstTab'),('day<12||day>14','day<1||day>6')]),
   'divide': ('n16',[(a+'1500',a+'1560')for a in ('q==N&&b.l>','Sky c=b;c.r=-','b.l=')]),
   'purseFee': ('c01',[('a.r=30000;a.l=1260;', 'a.r=30000;a.l=1500;')])
}
for k in ('c05','c08','c11','c14','c16','c19','c22'):
    testsN['broad'+k]=(k,testsN['purseFee'][1])
def compareN(test,act):
    k,diffs=testsN[test]
    n,m,s,g,*_=specN(k)
    need((NO/(k+'.cpp')).read_bytes()==s.encode(),'source')
    src=sh(NO/(k+'.cpp'))
    for a,b in diffs:s=chan.inject(s,a,b)
    f=NO/(test+'.cmp.json')
    if act=='read':reason=read(f)['reason']
    else:
        with tempfile.TemporaryDirectory(dir=TC) as folder:
            d=Path(folder);grid=d/'grid'
            grid.write_bytes(g.encode())
            checker=chan.hall.compile(d,s)
            try:
                ran=wsl(checker,grid,str(n),str(m),'0','-','-',timeout=540)
            except subprocess.CalledProcessError as e:
                if e.returncode!=5 or not re.fullmatch('failed clearance [0-9]+ 0 1',e.stderr.strip()):
                    (TC/('cmp-'+str(time.time_ns())+'.log')).write_text(str(e)+'\n'+str(e.stderr)+'\n'+str(e.stdout))
                    raise
                reason=e.stderr.strip()
            else:
                reason=ran.strip().splitlines()[-1]
                need(re.fullmatch('Cleared [0-9]+ red 0 tainted 0 support 0 terminal 0',reason),'regular end')
    z=dict(control=test,owner=k,changes=diffs,horizon=n,base=src,edited=qm.digestH(s.encode()),reason=reason)
    qm.keep(f,z,act=='mark'and not f.exists())
    return z
if __name__=='__main__':
    for k in sys.argv[2:]:print(k,compareN(k,sys.argv[1])['reason'],flush=True)
~~~~~~

<a id="src-ncurrent-py"></a>
## ncurrent.py

[回到本节](README.md)

~~~~~~python
"""The shore reached by the last rising movement has only the lift
rates already produced. Suffix remains without a second positive issue."""
import nbase
from nrelay import *
def currentN(z):
    plan,bit=z.split(':') if ':' in z else (z,0)
    n,m,s,g,v=versionN(plan)
    d0,d1=map(int,plan.split('.')[1:3])
    pace=max(vv for p,t,d,y,vv,dr,l,e0 in ot.timingsO()['clock'] if d0<=d<=d1)
    need(0<pace<=130,'lift')
    need(f'constexpr int heat={pace}*YS;'in s,'exact prior heat from original Oriel')
    return n,m,s,g,v
if __name__=='__main__':
    for v in sys.argv[1:]:testN(v,currentN)
~~~~~~

<a id="src-nexample-py"></a>
## nexample.py

[回到本节](README.md)

~~~~~~python
"""Positive calibration from the local chapter start. Not a solver state."""
import nbase
from nbase import *
import qbase as q
def auditExampleN():
    g=q.g
    s=read(q.QT/'z.json')
    w=g.join(g.ROW)
    a=g.runs([dict(inputs=w,track=['ZipMover'],stop_on_room=False,time=True)])[0]
    need(all(a[j]==s[j] for j in ['frames','times']) and a['events'][-1][1:]==['cutscene','end_city'],'replay')
    c=170000
    by={k[0]:v//c for k,v in zip(a['frames'],a['times'],strict=True)}
    f={}
    for k in a['frames']:f.setdefault(by[k[0]],k)
    need(len(f)==max(f)==2887,'paid')
    l,y,z,w,r=[by[i] for i,t,v in a['events']if t in ('room','entered')][-5:]
    need([l,y,z,w,r]==[2484,2619,2659,2794,2834],'anchor')
    rail=a['tracked']['Celeste.ZipMover@12a#6']
    need(all(h==-2840 for i,x,h in rail if z<by[i]<=w),'unmoved')
    def foot(t):return round(-f[t][2])
    def credit(t):return foot(t)+2*max(0,-f[t][2]-foot(t))
    k=next(t for t in range(z+1,w)if credit(t)>=2797)
    gamma=max(t for t in range(z+1,w+1)if foot(t-1)<2869<=foot(t))
    alpha=max(t for t in range(z+1,w+1)if foot(t-1)<2911<=foot(t))
    need(f[gamma][6]==1 and f[gamma][5]=='Normal','branch')
    price=[y-l,k-z,gamma-k,w-gamma]
    need(sum(price)+80==350 and price[0]+price[1]>=127 and price[2]>=29 and price[3]>=61,'duration')
    return dict(entrances=[l,y,z,w,r],poses=[[i,f[i]]for i in [z,k,gamma,alpha,w]],
                paid=price,split=[price[0]+price[1]-127,price[2]-29,price[3]-61],end=max(f))
if __name__=='__main__':print(auditExampleN())
~~~~~~

<a id="src-nglass-py"></a>
## nglass.py

[回到本节](README.md)

~~~~~~python
"""Physical charge at the last unassisted crossing gamma.
The entrance argument using the old RU is checked separately."""
import nbase
from nclear import *
def glassN(z):
    fam,age,horizon,mode,flags=z.split('.')
    a=int(age);f=int(flags)
    t=int(horizon)
    op={'ray':13,'bank':0,'spent':2,'permit':1,'drift':0}[fam]
    if f&1:op|=16
    if f&2:op|=32
    plan=f'{fam}.{t}.7.{mode}.{op}'+('.weak'if fam=='bank'else'')
    n,m,s,g,v=clearN(plan)
    if fam=='ray':
        s=chan.inject(s,'for(int q:{U,T})for(int j=1;j<=10;j++){',
                f'for(int q:{{U,T}})for(int j={a};j<=10;j++)'+'{')
    if f&4:
        s=chan.inject(s,'    if(day<=6)key',r'''    key|=K(bool(a.attack))<<47;
    key|=K(min(int(a.clk),11))<<38;
    if(day<=6)key''')
    if f&8:
        s=chan.inject(s,'    if(day<=6)key',r'''    if(y>=55&&y<=150)key|=K(a.jump)<<42;
    if(day<=6)key''')
    if f&16:
        s=chan.inject(s,'    if(day<=6)key',r'''    if(y>=39&&y<=95)key|=K((a.r>700)+(a.l>700)*2)<<60;
    if(day<=6)key''')
    return n,m,s,g,v
if __name__=='__main__':
    for z in sys.argv[1:]:testN(z,glassN)
~~~~~~

<a id="src-nhot-py"></a>
## nhot.py

[回到本节](README.md)

~~~~~~python
"""Initial direction and the terminal demand on westbound momentum."""
import nbase
from ncold import *
def hSource(plan):
    t,l,h,days,law,mode,*opts=plan.split('.')
    n,m,s,g,z=osr.narrowO(f'{t}.{l}.{h}.{days}.{mode}')
    s=ruleN(s,int(law))
    for opt in opts:
        if opt[0]=='p':
            s=chan.inject(s,'r<=21 || g+1+5*(r-21)<2911',f'r<={int(opt[1:])} || g+1+5*(r-{int(opt[1:])})<2911')
        elif opt[0]=='w':
            old0='a.r=30000;a.l='
            a=s.index(old0,s.index('void incoming()'));b=s.index(';',a+len(old0))
            s=s[:a]+old0+str(int(opt[1:])*6)+s[b:]
        elif opt[0]=='f':s=chan.inject(s,'a.refund=12;a.grace=5;',f'a.refund=12;a.grace={int(opt[1:])};')
        elif opt[0]=='e':
            s=chan.inject(s,'a.r=30000;a.l=',f'a.r={int(opt[1:])*6};a.l=')
            s=chan.inject(s,'a.wr[j]=30000;',f'a.wr[j]={int(opt[1:])*6};')
        else:raise ValueError(opt)
    return n,m,s,g,z
if __name__=='__main__':
    for spec in sys.argv[1:]:testN(spec,hSource)
~~~~~~

<a id="src-nledger-py"></a>
## nledger.py

[回到本节](README.md)

~~~~~~python
"""Render ground arithmetic statements against the receipts just checked."""
import nbase
from nbill import *
def leanN(c,b,write=False):
    v=c['cold']['price']
    k=b['loops']
    w={'rayDate':('Nat',[t for _,j,t,m in v if j]),
       'cold':('Nat × Nat',[(p,q)for _,_,p,q in v]),
       'low':('Nat × Nat × Nat',[(t[4],t[6],t[8])for t in c['low']['sales']]),
       'alt':('Nat',[fee for _,fee,k in k['doors']if fee]),
       'east':('Nat',b['arms'][0]),'west':('Nat',b['arms'][1])}
    need([len(x[1]) for x in w.values()]==[10,14,27,90,7,7],'families')
    tables='\n'.join(f'def {k} : List ({typ}) := {data}'for k,(typ,data)in w.items())
    s=chan.inject((ND/'Premises.lean').read_text(encoding='utf8'),'-- TABLES',tables)
    p=ND/'Ledger.lean'
    if write:p.write_bytes(s.encode())
    need(p.read_bytes()==s.encode(),'ledger')
    return chan.panes.proofs(write,ND,'Ledger.lean','Needle')
if __name__=='__main__':
    print(len(leanN(clocksN(),wholeN(),sys.argv[1:]==['--compose'])))
~~~~~~

<a id="src-nloft-py"></a>
## nloft.py

[回到本节](README.md)

~~~~~~python
"""What is still possible above alpha? All operators refer to THIS room."""
import nbase
from nclear import *
from or_cross import bandO
from or_cold import chargeO
def aeroN(z):
    k,u,m,flags,h,high,*args=z.split('.')
    u,m,flags,h,high=map(int,(u,m,flags,h,high))
    # Use the existing decaying envelope also for a hot initial CURRENT
    # speed; the unheated generator refuses those inputs (see arch0.log).
    start='130.-15' if h>240 else '0.0'
    n,m,s,g,b=bandO(f'{k}.{u}.{m}.{start}.3860.5000.{h}.{high}.0.-1')
    s=ruleN(s,flags)
    for a in args:
        if a=='t':
            s=chan.inject(s,'a.hop=1;a.refund=12;','a.hop=0;a.refund=0;')
        elif a[0]=='u':
            w=int(a[1:]);s=s.replace('a.r=30000;a.l=30000;',f'a.r={w*6};a.l={w*6};')
            s=s.replace('a.wr[j]=30000,a.wl[j]=30000;',f'a.wr[j]={w*6},a.wl[j]={w*6};')
        elif a=='q':
            s=chan.inject(s,'    if(day<=6)key',r'''    if(a.high||a.attack)key|=K((a.high>0)+2*(a.attack>0))<<50;
    if(day<=6)key''')
        elif a=='f':
            s=chan.inject(s,'    if(day<=6)key',r'''    if(a.high)key|=K(a.high)<<48;
    if(day<=6)key''')
        elif a=='r':
            s=chan.inject(s,'    if(day<=6)key',r'''    if(a.jump)key|=K(a.jump)<<38;
    if(day<=6)key''')
        else:raise ValueError(a)
    return n,m,s,g,b
if __name__=='__main__':
    for v in sys.argv[1:]:testN(v,aeroN)
~~~~~~

<a id="src-nmark-py"></a>
## nmark.py

[回到本节](README.md)

~~~~~~python
"""Refinement after projecting a checked suffix. More bits do not
guarantee stronger proofs; they never change the movement assignments."""
import nbase
from nrail import *
def marksN(s,law):
    t=''
    if law&1:t+='''    key|=K(a.jump)<<49;
    key|=K(a.high)<<38;
    key|=K((a.kick&127)>0)<<48;
'''
    if law&2:t+='''    key|=K((a.leg!=0)+2*(a.i1!=0))<<60;
    key|=K(a.u>6300)<<59;
    key|=K(bool(a.half))<<37;
'''
    if law&4:t+='''    if(y>=60)key|=K(min(31,max(0,int(a.l))/89))<<42;
'''
    if law&8:t+='''    if(!ph)key|=K(min(31,max(0,int(a.l))/65))<<42;
'''
    if law&16:t+='''    if(y>=49)key|=K(int(a.grace))<<34;
'''
    if law&32:t+='''    key|=K((a.l>900)+2*(a.l>1500))<<60;
'''
    if law&64:t+='''    if(day>5)key|=K(a.u>10010)<<63;
'''
    if law&128:t+='''    key|=K(a.attack>0)<<47;
'''
    return chan.inject(s,'    if(day<=6)key',t+'    if(day<=6)key')
def carN(a):
    plan,k=a.split('~')
    n,m,s,g,v=purchaseN(plan)
    need((int(plan.split('.')[6])&1)!=0,'thermal origin')
    return n,m,marksN(s,int(k)),g,v
if __name__=='__main__':
    for v in sys.argv[1:]:testN(v,carN)
~~~~~~

<a id="src-npass-py"></a>
## npass.py

[回到本节](README.md)

~~~~~~python
"""Unassisted 12a after a post-gamma dependence on V geometry.
The seed moves with the potential phase, but never receives a lift."""
import nbase
from nmark import *
def passiveN(z):
    l,h,budget,m,law,w,grant,flags=z.split('.')
    low,hi,n,m,law,w,grant,v=map(int,(l,h,budget,m,law,w,grant,flags))
    _,_,s,g,o=osr.narrowO(f'n.{low}.{hi}.{n}.{m}')
    s=ruleN(s,law)
    s=chan.inject(s,'constexpr int heat=130*YS;', 'constexpr int heat=0*YS;')
    s=chan.inject(s,'    if(y>248)return;','    if(y>171)return;')
    bank='''void incoming(){
    blank=false;
    Sky seed{};seed.either();
    if(day<HI_DAY)firstTab.put(address(10,100,N,seed,1),seed,parent);
    if(day<LO_DAY||day>HI_DAY)return;
    for(int x=295;x<=324;x++)for(int y=max(129,crest-GRANT);y<=171;y++){
        if(rock(x,y))continue;
        Sky a{};a.either();a.charged=0;a.freeX();a.freeY();
        if(rock(x,y,1))a.leg=0;
        a.clk=12;a.jump=11;a.high=14;a.half=11;
        a.r=30000;a.l=WEST;a.u=170*YS;a.d=240*YS;
        for(int j=0;j<4;j++){a.wr[j]=30000;a.wl[j]=WALL;}
        a.attack=a.extra=a.i2=18;a.hop=1;a.refund=12;a.grace=GRACE;
        auto put=[&](int q,Sky b){bank(x,y,q,b);};
        for(int q:{N,C}){
            Sky d=a;d.charged=1;
            FRESH
            put(q,d);d.mark=1;put(q,d);
            put(q,a);a.mark=1;put(q,a);a.mark=0;
        }
        a.zap();
        Sky f=a;f.clk=0;f.vy(0);put(F,f);
        for(int j=1;j<=10;j++){
            Sky u=a;u.clk=j;u.vx(0);u.vy(240*YS);put(U,u);
            u.vy(0);put(T,u);u.vy(-240*YS);put(D,u);
            u=a;u.clk=j;
            for(int k=0;k<4;k++)u.wr[k]=30000,u.wl[k]=WALL;
            u.u=170*YS;u.d=-169*YS;put(B,u);
            u.vy(0);put(L,u);put(R,u);
            u.u=-169*YS;u.d=170*YS;u.mark=1;put(S,u);
        }
    }
}
'''
    bank=bank.replace('HI_DAY',h).replace('LO_DAY',l).replace('GRANT',str(grant)).replace('WEST',str(6*w))
    bank=bank.replace('WALL','0'if v&1 else str(6*w)).replace('GRACE','0' if v&2 else '5')
    bank=bank.replace('FRESH','d.u=120*YS;d.high=d.attack=0;'if v&4 else '')
    if v&8:bank=bank.replace('put(q,d);d.mark=1;put(q,d);','')
    if v&16:bank=cle.od.between(bank,'            put(q,a);a.mark','        }\n    }\n}\n')
    s=cle.od.between(s,'void incoming(){','void service(',bank)
    if v&32:s=marksN(s,2)
    return n,m,s,g,o
if __name__=='__main__':
    for v in sys.argv[1:]:testN(v,passiveN)
~~~~~~

<a id="src-npath-py"></a>
## npath.py

[回到本节](README.md)

~~~~~~python
"""Observe the cycle where one of the upper endpoints is born.
Do not interpret a superseded, projected ancestor as a movie."""
import nbase
from nmark import *
def historyN(z):
    n,m,s,g,_=carN(z)
    s=cle.od.between(s,'void record(){','constexpr char entryType=',r'''struct Track{uint32_t prev,pose;int16_t vel[6];uint8_t clk,jump,half,high,other,gr,at,mark;};
vector<vector<Track>> trace;
void record(){
    vector<Track> v;v.reserve(src->z.size());
    for(auto &z:src->z){
        auto a=z.a;
        v.push_back({z.prev,uint32_t(z.id),{a.r,a.d,a.l,a.u,a.wr[0],a.wl[0]},a.clk,a.jump,a.half,a.high,a.kick,a.grace,a.attack,a.mark});
    }
    trace.push_back(move(v));
}
void goal(){
    cout<<"Goal "<<day<<" ";print(finalKey,finalA);cout<<endl;
    unsigned i=victory;
    for(int k=day-1;k>=0;k--){
        auto z=trace.at(k).at(i);auto a=z.pose;auto l=z.vel;
        if(X(a)==10)break;
        cout<<"V "<<k<<" "<<3800+X(a)<<" "<<3040-Y(a)<<" "<<phase(a)<<" "<<(a>>21&1)
            <<" "<<int(z.clk)<<" "<<int(z.jump)<<" "<<int(z.half)<<" "<<int(z.high)<<" "<<int(z.other)
            <<" "<<-l[2]/6<<" "<<l[0]/6<<" "<<-l[1]/60<<" "<<l[3]/60
            <<" "<<int(z.at)<<" "<<int(z.gr)<<" "<<int(z.mark)<<endl;
        i=z.prev;
    }
}
''')
    return n,m,s,g,None
if __name__=='__main__':
    for v in sys.argv[1:]:testN(v,historyN)
~~~~~~

<a id="src-npurse-py"></a>
## npurse.py

[回到本节](README.md)

~~~~~~python
"""Fees for the last V movement. The first digit in extra flags
controls the expiry partition, followed by the actor observation."""
import nbase
from nhot import *
def tightN(s,edge,flags):
    v=int(flags)
    key=''
    if v&1:
        # Can only be V-strong if born at/before 'edge'. Classify before
        # every join. An old hot initial jump is already in this group.
        key+=r'''    if(day<=LAST+14){
        key|=K(a.jump&&day+a.jump<=LAST+11)<<54;
        key|=K(a.half&&day+a.half<=LAST+11)<<55;
        key|=K(a.high&&day+a.high<=LAST+14)<<56;
    }
'''
        st='lease(n==160*YS?15:12)'
        s=chan.inject(s,st,'(day+count<='+str(edge)+'+(n==160*YS?15:12)?'+st+':0)')
    if v&2:
        key+='    key|=K(bool(a.kick&127))<<48;\n'
    if v&4:key+='    if(day<=LAST+16)key|=K(a.jump)<<49;\n'
    if v&8:key+='    if(x<=248)key|=K(min(15,(max(a.l,int16_t(0))+119)/120))<<42;\n'
    if v&16:key+='    if(x<=272)key|=K(a.l>1300)<<60;\n'
    if v&32:key+='    if(x<=260)key|=K(a.high)<<38;\n'
    if v&64:key+='    if(x<=280)key|=K(a.u>6300)<<59;\n'
    if v&128:key+='    key|=K(a.attack>0)<<47;\n'
    return chan.inject(s,'    if(day<=6)key',key.replace('LAST',str(edge))+'    if(day<=6)key')
def purchaseN(z):
    words=z.split('.');kind=words.pop(6);q=int(words.pop(6));k=words[0]
    n,m,s,g,v=hSource('.'.join(words))
    s=tightN(s,int(words[2])+10,kind)
    edit=s[s.index('void incoming'):s.index('void service')]
    if q&1:
        edit=chan.inject(edit,'if(rock(x,y))continue;','if(rock(x,y)||(x==300&&y==crest))continue;')
        edit=chan.inject(edit,'bank(x,y,q,b);','if(x==300){if(q!=C&&q!=N)return;b.l=cl(int(b.l),60*XS);}bank(x,y,q,b);')
    if q&2:edit=chan.inject(edit,'bank(x,y,q,b);','if(x>300)b.l=cl(int(b.l),250*XS);bank(x,y,q,b);')
    if q&4:edit=chan.inject(edit,'bank(x,y,q,b);','if(x>300)b.l=cl(int(b.l),170*XS);bank(x,y,q,b);')
    if q&8:edit=chan.inject(edit,'bank(x,y,q,b);','if(x>300)return;bank(x,y,q,b);')
    if q&16:edit=chan.inject(edit,'bank(x,y,q,b);','if(x>300)b.grace=0;bank(x,y,q,b);')
    if q&32:edit=chan.inject(edit,'bank(x,y,q,b);','if(x>300&&q==N&&b.l>1260)b.l=1260;bank(x,y,q,b);')
    s=s[:s.index('void incoming')]+edit+s[s.index('void service'):]
    return n,m,s,g,v
if __name__=='__main__':
    for v in sys.argv[1:]:testN(v,purchaseN)
~~~~~~

<a id="src-nrail-py"></a>
## nrail.py

[回到本节](README.md)

~~~~~~python
"""Split fast westward receipts by the event needed to have produced them.
Anything with unknown eastward deposits stays wide."""
import nbase
from npurse import *
def sharpenN(z):
    words=z.split('.');cut,buy=int(words.pop(8)),int(words.pop(8))
    n,m,s,g,v=purchaseN('.'.join(words))
    k=words[0];q=int(words[7])
    p=s.index('void incoming');r=s.index('void service',p);a=s[p:r]
    gate='bank(x,y,q,b);';test=''
    if buy&1:
        test+=r'''if(x>300&&q==N&&b.l>CUT){
                Sky c=b;c.r=-CUT;c.grace=0;c.d=cl(c.d,-1);
                bank(x,y,q,c);
                b.l=CUT;
            }
            if(x>300&&q==C)b.l=0;
            '''.replace('CUT',str(6*cut))
    if buy&2:test+=r'''if(x>300&&dash(q))b.l=cl(b.l,250*XS);
            '''
    if buy&4:test=test.replace('c.r=-'+str(cut*6)+';',f'c.hop=c.refund=0;c.r=-{cut*6};')
    if buy&8:test+=r'''if(x>300)b.hop=0;
            '''
    if buy&16:test+=r'''if(x>300)b.refund=0;
            '''
    if buy&32:test+=r'''if(x>300&&q==F)b.l=cl(b.l,170*XS);
            if(x>300&&(q==B||q==L||q==S))b.l=cl(b.l,242*XS);
            '''
    a=chan.inject(a,gate,test+gate)
    s=s[:p]+a+s[r:]
    return n,m,s,g,v
if __name__=='__main__':
    for v in sys.argv[1:]:testN(v,sharpenN)
~~~~~~

<a id="src-nrecord-py"></a>
## nrecord.py

[回到本节](README.md)

~~~~~~python
"""Time and acquisition conditions are independently matched in nclock.
Cold/hot routines do not load candidate frontiers or use any partial lens.
mark: never replace; check: regenerate and solve again; read: match sealed data.
"""
import nbase
from nbase import *
from arcert import qm
from nglass import glassN
from ncurrent import currentN
from nloft import aeroN
from narc import afterN
from npass import passiveN
def portN(f,**v):
    return FunctionType(f.__code__,dict(f.__globals__,QA=NO,VP=TC,**v),f.__name__,f.__defaults__,f.__closure__)
judgeN=portN(qm.auditR,readMaskQ=portN(qm.readMaskQ))
archesN={
    'ridgeFresh': 'c.35.67.7.185.2915.f',
    'ridgeEmpty': 'e.36.67.7.185.2915.f',
    'ridgeQ': 'f.37.67.7.290.2915.f',
}
coldN={
    'purse':'bank.0.60.67.3','stale':'spent.0.69.67.2',
    'alarm':'permit.0.68.67.3','leaning':'drift.0.65.67.3',
    'shaft1':'ray.1.61.67.7','shaft3':'ray.3.63.67.7',
    'shaft5':'ray.5.64.67.7','shaft6':'ray.6.65.67.7',
    'shaft7':'ray.7.66.67.7','shaft8':'ray.8.67.67.7',
    'shaft9':'ray.9.69.67.7',
}
carryN={'ridgeAge':'c.35.67.7.185.2915.f~5'}
detourN={'shadow':'16.28.71.67.7.390.5.6'}
def walletN(tag,ends):
    out={}
    for l,h in zip([1]+[k+1 for k in ends],ends):
        law='210.0.w210~1~0' if tag=='c' else '250.3~51~0' if tag=='n' else '170.0~1~0'
        out[f'{tag}{l:02}']=f'{tag}.{l}.{h}.71.7.67.19.1.{law}'
    return out
hotN=(walletN('c',[4,7,10,13,15,18,21,28]) | walletN('a',[6,9,11,14,18,28]) |
      walletN('u',[6,9,11,14,18,28])|walletN('n',[9,12,15,18,21,28]))
groupsN=[(carryN,afterN)]+[(a,b)for a,b in zip([archesN,coldN,detourN,hotN],[aeroN,glassN,passiveN,currentN])]
bookN=carryN|archesN|coldN|detourN|hotN
def specN(name):
    for group,method in groupsN:
        if name in group:
            n,m,s,g,v=method(group[name])
            need(not v and m==67,'direct scalar')
            return n,m,qm.redH(s),g,None,None
    raise ValueError(name)
def examineN(act,names):
    return {name:judgeN(name,act,specN,seconds=580) for name in names}
if __name__=='__main__':
    need(len(sys.argv)>=3,'mark/check/read and identifiers')
    examineN(sys.argv[1],sys.argv[2:])
~~~~~~

<a id="src-nrelay-py"></a>
## nrelay.py

[回到本节](README.md)

~~~~~~python
"""Last V contact: split mutually exclusive jump and foothold leases.
Fresh valuations at the next read, not just displayed velocities."""
import nbase
from nseat import *
def versionN(z):
    core,f,style=z.split('~');style=int(style)
    n,m,s,g,e=seatN(core+'~'+f)
    if style&1:
        p=s.index('void incoming');r=s.index('void service',p)
        src=s[p:r]
        src=chan.inject(src,'bank(x,y,q,b);',r'''if(x>300&&(q==N||q==C)){
                    Sky t=b;t.grace=0;bank(x,y,q,t);
                    b.jump=b.half=0;
                }
                if(dash(q))b.jump=b.half=0;
                bank(x,y,q,b);''')
        s=s[:p]+src+s[r:]
    if style&2:
        p=s.index('void incoming');r=s.index('void service',p);src=s[p:r]
        src=chan.inject(src,'bank(x,y,q,b);',r'''if(x>300&&q==N&&b.l>1050){
                    Sky t=b;t.l=1050;bank(x,y,q,t);
                    b.r=-1050;b.u=cl(b.u,120*YS);
                }
                bank(x,y,q,b);''')
        s=s[:p]+src+s[r:]
    if style&4:s=chan.inject(s,'    if(day<=6)key','    key|=K(a.grace)<<34;\n    if(day<=6)key')
    if style&8:s=chan.inject(s,'    if(day<=6)key','    key|=K(a.u>11402)<<63;\n    if(day<=6)key')
    if style&16:s=chan.inject(s,'    if(day<=6)key','    key|=K(a.u>13800)<<42;\n    if(day<=6)key')
    if style&32:s=chan.inject(s,'    if(day<=6)key','    key|=K(a.jump)<<49;\n    if(day<=6)key')
    if style&64:s=chan.inject(s,'    if(day<=6)key','    key|=K(a.mark&&a.clk<12)<<43;\n    if(day<=6)key')
    return n,m,s,g,e
if __name__=='__main__':
    for x in sys.argv[1:]:testN(x,versionN)
~~~~~~

<a id="src-nseat-py"></a>
## nseat.py

[回到本节](README.md)

~~~~~~python
import nbase
from nmark import *
def seatN(z):
    core,opts=z.split('~');f=int(opts);k=core[0]
    n,m,s,g,b=sharpenN(core)
    if f&1:
        # Upper true Y at the moment the single half-leap is made.
        s=chan.inject(s,'p.half=11;p.vy(3150);p.u+=oldLift();','p.half=11;p.vy(3150);p.u+=oldLift()/2;')
        a='c.u=max(int(b.u),n+'
        j=s.index(a)
        i=s.index(';',j)
        v=s[j+len(a):i-1]
        s=s[:j]+'c.u=max(int(b.u),n+('+v+')/(n==3150?2:1))'+s[i:]
    if f&2:
        s=chan.inject(s,'bank(x,y,q,c);',r'''if(c.l>260*XS){
                    Sky t=c;t.r=-260*XS;t.u=cl(t.u,118*YS);
                    t.jump=t.grace=t.high=t.kick=t.hop=t.refund=t.mark=0;
                    bank(x,y,q,t);c.l=260*XS;
                }
                bank(x,y,q,c);''')
    l,r=s.index('void incoming'),s.index('void service')
    base,tail=s[:l],s[r:];s=s[l:r]
    if f&4:s=chan.inject(s,'bank(x,y,q,b);','if(x>300&&dash(q)){b.nojump();}bank(x,y,q,b);')
    if f&8:s=chan.inject(s,'bank(x,y,q,b);',r'''if(x>300&&q==N){
                Sky t=b;t.grace=0;bank(x,y,q,t);
                b.nojump();
            }
            bank(x,y,q,b);''')
    baseTail=s;s=base
    if f&16:s=chan.inject(s,'    if(day<=6)key','    key|=K(a.u>10830)<<59;\n    if(day<=6)key')
    if f&32:s=chan.inject(s,'    if(day<=6)key','    key|=K(a.half>0)<<37;\n    if(day<=6)key')
    base=s;s=baseTail
    if f&64:s=chan.inject(s,'bank(x,y,q,b);','if(x>300&&q==N)b.nojump();bank(x,y,q,b);')
    if f&128:s=chan.inject(s,'bank(x,y,q,b);','if(x>300&&q==N)return;bank(x,y,q,b);')
    return n,m,base+s+tail,g,b
if __name__=='__main__':
    for v in sys.argv[1:]:testN(v,seatN)
~~~~~~

<a id="src-nsill-py"></a>
## nsill.py

[回到本节](README.md)

~~~~~~python
"""Geometric and duration premises. All coordinates below are integer feet,
not camera pixels. Width tests use one accumulated rounding error, not
rounded displacements added one at a time."""
import nbase
from nclock import *
import math,re
def crownN():
    ref=atlas()[1];xx=[]
    n=0
    for k in ['12','12a']:
        for z in ref[k]['entities']:
            if z['type'] in ['zipMover','fallingBlock']:
                xx.append([k,z['type'],z['x'],z['width']])
                if k=='12':need(z['x']+z['width']<3700,'remote head')
    m=ot.upstairs.geo_apex()['moving']
    need(m==[[3840,16,24,2816,[[3896,-2816]]],[4104,24,32,2840,[[4104,-2904]]]],'cars')
    # Before X=3860, ground at 2736 upwards: no opening of width 8
    # between the eastern end of the solid roof and the stationary H.
    for h in (6,11):
        for x in range(3796,3860):
            for g in range(2736,2802):
                r=atW(x,g,h)
                if x<=3812:need(r==(g+h<=2800),'chamber crown')
                if 3813<=x<=3843:need(r==(g+h<=2792),'arch')
                if x>=3844:need(r,'east clearance')
                # g above the bottom of H but below the top
                if x>=3828 and g>=2796:
                    need(not r or 3836<x<3860 and g+h>2792 and g<2816,'CH')
                n+=1
        for x in range(3813,3840):
            for g in range(2736,2793-h):
                need(atW(x,g,h),'inside')
                for sign in [-1,1]:
                    for step in [1,2,3,5]:
                        need(atW(x+step*sign,g,h) and g+h<=2792,'no rebuy Q')
                        n+=1
        # A ceiling correction farther east than X=3796 needs free space
        # in the direction of motion at the obstructed height.
        for x in range(3796,3821):
            for g in range(2765,2803):
                need(atW(x,g,h) or all(not atW(x+i,g,h) for i in range(1,6)),'slope')
    # Dash A<=17; active pure retires at 11; at most six further actions.
    # The final <=6 reads are allowed one camera clip and ANY late corner.
    need(2796-6*5>2736 and 3820+6*2+7<3840,'coast')
    need(6*11<90 and 6*90*ot.DT<10 and 1+10>6,'H late')
    need(3795+6*(3+5)+7<3860 and 3820+6*3+7+5<3860,'Q too early')
    need(170*ot.DT<3 and 160-3*14<=120 and 6+11-14>=3,'height coast')
    need(53>13*4.001 and 178-5*14<=120 and 185-10*14<=120,'old jump')
    return dict(contacts=n,movers=xx,cap=[3840,3860],motion=[17,11,6,10])
def turnN():
    # At an earliest passenger of 1, outbound p=30 is at slot >=38.
    # The return cannot start before 69. Even allowing p=1 in slot 67
    # there has been no whole pixel to the west through slot 75.
    need(ot.spansO()==[6,10,15,30,18,4],'engine')
    need(1+7+30+30>=67,'occupied slots')
    f=lambda x:struct.unpack('f',struct.pack('f',x))[0]
    dt=f(.0166667);need(F(dt)==ot.DT,'step')
    t=0;trace=[]
    for j in range(1,12):
        t=f(t+f(dt*.5))
        angle=f(f(math.pi*.5)*t)
        factor=f(1-f(math.cos(angle)))
        vector=f(3896-f(56*factor))
        trace.append([j,int(round((3896-vector)*4096)),3896-round(vector)])
        if j<=9:
            need(angle<.119 and F(56*119**2,2*1000**2)+F(1,100)<F(1,2),'position safe margin')
            need(3896-round(vector)==0,'west slot')
    need(2826+1+(104-21-75)*10<2911 and 81-21<67,'late interference')
    return dict(trace=trace,earliest=67,clean=75,limit=83)
def forceN():
    geom=clearanceO()
    need(json.loads(json.dumps(geom))==cert('oriel12')['pulse']and speedsO()==cert('oriel12')['tail'],'original width')
    # Oriel fees re-used for the last shunt. Strengthened local cases
    # below; use a generous 1/2^14 column per movement for float loss.
    def width(v):return sum(v)*ot.DT-1-F(len(v),2**14)
    prints={}
    def witness(k,u,w=23):
        dist=width(u)
        need(dist>w,k)
        prints[k]=[list(map(str,u)),str(dist),w]
    # Each entry is an upper-travel *contradiction*: these hypothetical
    # ending speeds would cost more space than is available.
    need(60*ot.DT>1 and 60*ot.DT-F(1,2**20)>1,'one pixel')
    witness('eight',[210]+[170+F(43*j,10)for j in range(1,8)])
    witness('f0',[210]*6+[250])
    witness('lateSuper',[250]*6)
    witness('laterHyper',[260]*6)
    witness('high',[325-11*i for i in range(5)])
    witness('shadow',[390]*5,29)
    # Last renewed dash is horizontal at Super; high-to-top passage
    # must contain a true descent. Measured here from 2944 DOWN.
    need(2944-1-(5+4)*4.001>2903 and 2944-1-7*4.001>2903,'descent')
    need(2904-1+13==2916 and 2917-8>2903,'bonk')
    need(105-6*15.001>0 and 52.5-3*15.001>7,'age')
    need((105+130)*.5<=118 and 7+1<12 and 260-3*4.3<250,'break')
    need(2816+1+5*4.001<2840 and 2792+11*4.001<2840,'lower jump')
    # No WSR from the western lip and no horizontal passenger lift at
    # an unassisted crossing or a later unassisted witness in this band.
    need(2826+1+10*4.001<2869,'cold H warmth')
    need(2926-2*8>2909 and 3813+5<3840,'cold deposit')
    need(2944-8-4*5>2909 and 4124-4095==29,'no grace after high')
    prints['side']=[60,str(60*ot.DT-F(1,1000000)),1]
    return dict(width=prints,top=geom['top'],handoff=geom['contacts'])
def linesN():
    return [
      checklines('Player','private Vector2 LiftBoost','else if (liftSpeed.Y < -130f)',
        'if (wallSpeedRetentionTimer > 0f)','Speed.X = wallSpeedRetained;',
        'if (!onGround && DashAttacking && DashDir.Y == 0f',
        'public void OnTransition()', 'ZeroRemainderX();','ZeroRemainderY();'),
      checklines('Player','public void Jump(', 'jumpGraceTimer = 0f;', 'Speed.X += 40f * (float)moveX;',
        'private void SuperJump()', 'Speed.X = 260f * (float)Facing;', 'Speed += LiftBoost;',
        'Speed.Y *= 0.5f;', 'varJumpSpeed = Speed.Y;', 'private void SuperWallJump('),
      checklines('Player','private void OnCollideH(', 'if (Speed.Y == 0f && Speed.X != 0f)',
        'private void NormalEnd()', 'hopWaitX = 0;', 'private int NormalUpdate()',
        '400f * num2 * Engine.DeltaTime','ClimbTrigger(wallSlideDir);','private void ClimbBegin()',
        'private void DashBegin()', 'beforeDashSpeed = Speed;', 'DashDir = Vector2.Zero;',
        'if (Math.Abs(DashDir.Y) < 0.1f)', 'SuperJump();'),
      checklines('Player','private readonly Hitbox normalHurtbox','private readonly Hitbox duckHurtbox',
                 'public override bool IsRiding(Solid solid)','climbTriggerDir != 0'),
      checklines('ZipMover','private IEnumerator Sequence()','2f * Engine.DeltaTime','yield return 0.5f;',
                  'yield return null;', '0.5f * Engine.DeltaTime', 'Vector2.Lerp(target, start, Ease.SineIn(at))'),
      checklines('../Monocle/Ease','public static readonly Easer SineIn =','(float)Math.Cos((float)Math.PI / 2f * t)'),
      checklines('Actor','public bool MoveV(','MidpointRounding.ToEven','public bool MoveVExact(')]
def sillN():
    return dict(clock=turnN(),crown=crownN(),force=forceN(),code=linesN())
if __name__=='__main__':
    v=sillN()
    print(v['crown'],v['clock']['trace'][-4:])
~~~~~~

<a id="src-nstrip-py"></a>
## nstrip.py

[回到本节](README.md)

~~~~~~python
"""Tiny independent relaxation of the last eight payments. A state with
west W at the end is checked backwards against the minimum travel of
those payments. Speeds in tenths; entries give STRICT floors."""
import nbase
from nsill import *
def stripN():
    # Look at eight end receipts; apply the rate law to the latest seven
    # only. A special initial sale could be earlier; count even an F at 0.
    # P: ordinary +40; W: inherited (not west-resetting) dash/launch rate;
    # X: standard west 240 reset in a horizontal dash. F: no displacement.
    # O: ordinary drift. S/H purchases treated separately below.
    def inspect(target,stock,ordinary=7):
        n=8
        # A charged suffix contains no new F0 or active charge-recovering
        # direction, only ordinary drift. For the broad suffix deliberately
        # forget all the minimum brake and most restrictions on W.
        strokes='OP' if stock else 'OPWF'
        counts=collections.Counter();cheapest=10**6;winner=None;lim=[]
        for symbols in product(strokes,repeat=n):
            if symbols.count('F')>1:continue
            if symbols[1:].count('P')>1:continue
            v=target*10;cost=0;last=[]
            for i in range(n-1,-1,-1):
                op=symbols[i]
                # d is the observed post-speed, or the effective F0 escrow.
                last.append(v)
                if op!='F':cost+=v
                if i==0:break
                if op=='P':v-=400
                if stock and i>=8-ordinary:v+=43
            need(min(last)>=1700,'cannot renew from a small reset')
            # An intervening X with W at most 240 would have to be
            # followed by P within <=6 subsequent movements in this
            # window (or it cannot produce the target). A cancellation
            # to a +40-ready ordinary action at this rate is not available
            # in the strip. Earlier resets still pay all eight receipts.
            if not stock:
                for j,x in enumerate(last[:-1]):
                    if x<2400:need(0<j<=6 and 'P'in symbols[n-j:],'reset')
            counts['words']+=1
            counts['ties']+=int(cost==cheapest)
            if cost<cheapest:
                counts['ties']=1;winner=''.join(symbols);cheapest=cost;lim=last
        need(cheapest>600*24,'real width')
        return dict(checked=counts['words'],ties=counts['ties'],minimum=cheapest,example=winner,rates=lim)
    fine=inspect(210,True);broad=inspect(250,False)
    # Even if an earlier direction has carried through high recharge.
    partial=inspect(210,True,4);need(partial['minimum']==14946,'four brakes')
    need(fine['minimum']==15204 and broad['minimum']==15100,'min costs')
    # A half-height launch can be held or released but does not change
    # its horizontal law. No further requests are available in this case.
    hints=[]
    for age in range(6):
        low=max(0,52500-15001*age)
        distance=sum(325-11*j for j in range(age+1))
        hints.append([age,low,distance])
        need(low>16 or distance>24*60,'half fall')
    return dict(stock=fine,four=partial,active=broad,half=hints)
if __name__=='__main__':print(stripN())
~~~~~~

<a id="src-premises-lean"></a>
## Premises.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
namespace Needle

-- Day-indexed inclusion. No interchangeability of positions or suffix optimum.
inductive Path {σ : Type} (move : Nat → σ → σ → Prop)
    (start : Nat) (x : σ) : Nat → σ → Prop
| refl : Path move start x start x
| next {t u v} : Path move start x t u → move t u v → Path move start x (t+1) v

theorem transfer {σ δ : Type} {move : Nat → σ → σ → Prop} {live : Nat → δ → Prop}
    {rep : Nat → σ → δ → Prop} {s t : Nat} {x y : σ}
    (init : ∃ a, live s a ∧ rep s x a)
    (advance : ∀ n u v a, live n a → rep n u a → move n u v →
      ∃ b, live (n+1) b ∧ rep (n+1) v b)
    (h : Path move s x t y) : ∃ a, live t a ∧ rep t y a := by
  induction h with
  | refl => exact init
  | @next k u v _ step ih =>
    obtain ⟨a, ha, hu⟩ := ih
    exact advance k u v a ha hu step

theorem transfer_exclusion {σ δ : Type} {move : Nat → σ → σ → Prop}
    {live : Nat → δ → Prop} {rep : Nat → σ → δ → Prop} {s t : Nat} {x y : σ}
    (init : ∃ a, live s a ∧ rep s x a)
    (advance : ∀ n u v a, live n a → rep n u a → move n u v →
      ∃ b, live (n+1) b ∧ rep (n+1) v b)
    (none : ∀ a, live t a → ¬rep t y a) (h : Path move s x t y) : False := by
  obtain ⟨a,ha,hb⟩ := transfer init advance h
  exact none _ ha hb

-- A cold birth may have more time left. Count alone cannot preserve the
-- right to vertical lift; below the predicate also survives the join.
def Hot (last maxHold day left : Nat) : Prop :=
  0 < left ∧ day + left ≤ last + maxHold
theorem hot_merge {l t d a b : Nat} (agree : Hot l t d a ↔ Hot l t d b) :
    Hot l t d (max a b) ↔ Hot l t d a := by unfold Hot at *; omega
theorem hot_age {l t d a : Nat} (old : 1 < a) :
    Hot l t (d+1) (a-1) ↔ Hot l t d a := by unfold Hot; omega
theorem hot_pay {l t d a : Nat} (old : Hot l t d a) :
    d+1+a ≤ l+(t+1) := by unfold Hot at old; omega
theorem cap_half {v : Nat} (clip : v ≤ 130) : 105+v ≤ 2*118 := by omega
theorem charge_width :
  2100 + (1700*7 + 43*28) > 24*600 := by decide
theorem active_width : 6*210 + 250 > 24*60 ∧ 6*250 > 24*60 := by decide
theorem half_width : (5*325 - 11*10) > 24*60 ∧ 52500 > 3*15001 := by decide

-- A stored jump cannot remain young through a paid descent.
theorem lateAge {g₀ g k age : Nat} (a : 2944000 ≤ g₀) (b : g ≤ 2910000)
    (fall : g₀ ≤ 1000 + g + 4001*k) (enter : k+1 ≤ age) :
    9 ≤ k ∧ 15-age ≤ 5 := by omega
theorem coast {p : Nat} (k : p ≤ 10) : 2801001 + 3000*p < 2869000 := by omega
theorem coast_slow {p : Nat}
    (reach : 2869000 ≤ 2801001 + 30000 + 2001*(p-10)) : 29 ≤ p := by omega
theorem weak {t : Nat} (reach : 2869000 ≤ 2801001 + 3000*t + 10010) :
    20 ≤ t := by omega
theorem needs_press {t : Nat}
    (reach : 2869000 ≤ 2801002 + 3000*(t-1) + 10010) : 21 ≤ t := by omega
theorem not_UP {t : Nat}
    (reach : 2869000 ≤ 2801002 + 3000*(t-1)) : 24 ≤ t := by omega

def launch (p j : Nat) :=
  2801002 + 3000*min 10 p + 2001*(p-10) + 4001*j
-- TABLES
theorem minray : ((List.range 10).all fun j =>
    ((List.range 30).all fun p => decide
      (launch p (j+1) < 2869000 ∨ rayDate.getD j 0 ≤ p+1+(j+1)))) = true := by
  decide +kernel
theorem cold_price : (cold.all fun r => decide (90 ≤ r.1+r.2)) = true := by decide +kernel
theorem cold_branch {k b r p q : Nat}
    (ordered : k ≤ b) (fee : (p,q) ∈ cold) (tape : b+p+q ≤ r) :
    k+90 ≤ r := by
  have : 90 ≤ p+q := of_decide_eq_true (List.all_eq_true.mp cold_price _ fee)
  omega

theorem renewal {k f a t : Nat}
    (high : k+44 ≤ f) (drop : f+9+1 ≤ a) (suffix : a+36 ≤ t) : k+90 ≤ t := by omega
theorem slots : (low.all fun r => decide (46 ≤ r.1 ∧ 45 ≤ r.2.1 ∧ 46 ≤ r.2.2)) = true := by
  decide +kernel
theorem low_return {a r x y z : Nat} (day : (x,y,z) ∈ low)
    (use : a+x+36 ≤ r ∨ a+y+37 ≤ r ∨ a+z+36 ≤ r) : a+82 ≤ r := by
  have : 46 ≤ x ∧ 45 ≤ y ∧ 46 ≤ z := of_decide_eq_true (List.all_eq_true.mp slots _ day)
  omega
theorem more_low {a r : Nat}
    (extra : a+50+36 ≤ r ∨ a+24+4+12+17+30 ≤ r ∨ a+24+4+16+24+21 ≤ r ∨
             a+43+4+7+1+30 ≤ r) : a+82 ≤ r := by omega
theorem calendar {d a r : Nat}
    (dated : d+10 ≤ r-a)
    (cell : 71 < d+(r-(a+10+d))) : a+82 ≤ r := by omega

def Window (k a r : Nat) : Prop :=
   104 < r ∨ k+90 ≤ r ∨ a+82 ≤ r
theorem direct {l k a r : Nat} (h : Window k a r)
    (one : 112 ≤ l) (two : 127 ≤ l+k) (three : 135 ≤ l+a) :
    297 ≤ l+r+80 := by unfold Window at h; omega
theorem fresh {k a r : Nat} (h : Window k a r) (one : 2 ≤ k) (two : 2 ≤ a) :
    84 ≤ r := by unfold Window at h; omega
theorem rebuild {l r : Nat} (one : 112 ≤ l) (two : 84 ≤ r) :
    297 ≤ l+80+26+r := by omega
theorem fee_alt : (alt.all fun r => decide (297 ≤ r)) = true := by decide +kernel
theorem detour {t : Nat} (different : 9*37 ≤ t ∨ ∃ r ∈ alt, r ≤ t) : 297 ≤ t := by
  rcases different with h | ⟨r,hr,ht⟩
  · omega
  · have : 297 ≤ r := of_decide_eq_true (List.all_eq_true.mp fee_alt _ hr)
    omega
theorem front : (east.all fun r => decide (926 ≤ r)) = true := by decide +kernel
theorem back : (west.all fun r => decide (968 ≤ r)) = true := by decide +kernel
theorem chapter {u v t : Nat} (prior : 1671 ≤ u) (paid : u+v ≤ t)
    (terminal : (∃ i ∈ east, i ≤ v) ∨ (∃ i ∈ west, i ≤ v)) :
    2597 ≤ t := by
  rcases terminal with ⟨i,hi,hv⟩|⟨i,hi,hv⟩
  · have : 926 ≤ i := of_decide_eq_true (List.all_eq_true.mp front _ hi)
    omega
  · have : 968 ≤ i := of_decide_eq_true (List.all_eq_true.mp back _ hi)
    omega
theorem west_fee {u v t : Nat} (prior : 1671 ≤ u) (paid : u+v ≤ t)
    (terminal : ∃ i ∈ west, i ≤ v) : 2639 ≤ t := by
  obtain ⟨i,hi,hv⟩ := terminal
  have : 968 ≤ i := of_decide_eq_true (List.all_eq_true.mp back _ hi)
  omega
theorem units : 2597*17=44149 ∧ 2639*17=44863 ∧ 2887-2597=290 := by decide
~~~~~~

<a id="src-verify-needle-py"></a>
## verify_needle.py

[回到本节](README.md)

~~~~~~python
"""C++ upper dynamics, regular and hostile replays, conditional Lean ledger.
No TAS script, no connection to the active game, no external input fetching.
"""
import nbase
from nsill import *
from nstrip import stripN
from nledger import *
from ncompare import *
from nexample import auditExampleN
def priorN():
    ans={}
    for a in ['arbor6','cleft12','oriel12','truss12','gantry12a','arc12a','delta12','spout','flintlock','terrace12']:
        p=ND.parent/a
        ans[a]=sh(p/'certificate.json')
        if a in ('arbor6','cleft12','oriel12','truss12','gantry12a'):
            for f,h in cert(a)['files'].items():need(sh(p/f)==h,'reused '+a+'/'+f)
    return ans
def coverageN(clocks,act):
    stamp={}
    need(set(bookN)=={f.name.split('.')[0]for f in NO.glob('*.entry.json')},'statements')
    arms=examineN(act,bookN)
    arcs=0
    for k,x in arms.items():
        count=x['summary']['Cleared']
        need(count>0 and all(not v for key,v in x['summary'].items()if key!='Cleared'),'alarm '+k)
        need(x['prior']==None and not x['masks'],'full pulse')
        prog=(NO/(k+'.cpp')).read_text(encoding='utf8')
        p=qm.stripH(k,(NO/(k+'.out')).read_text(encoding='utf8'))
        n=x['n']
        need([row[0]for row in p]==list(range(1,n+1)) and p[0][1]>0 and
             all(a[4]==b[1]for a,b in zip(p,p[1:]))and
             max(max(row[1:5]) for row in p)==x['peak'],'layers '+k)
        if k in hotN or k=='shadow':
            i=16 if k=='shadow' else int(k[1:])
            need(n==71 and p[i-1][15]>0 and not any(a[15]for a in p[:i-1]),'paid seed '+k)
            if k in hotN:
                a,b,c,h,_,_=clocks['active'][k[0]+'_'+str(i)]
                need(a==k and b==i and f'constexpr int heat={h}*YS;' in prog and
                    f'if(day<={c+10}+14)'in prog and f'day<{i}||day>{c}'in prog,'schedule')
                need('a.jump&&day+a.jump<=' in prog and 'a.high&&day+a.high<=' in prog and
                     'p.u+=oldLift()/2;'in prog,'lifetime')
                if k[0]=='n':
                    need('b.l>1500' in prog and '118*YS' in prog and 'b.l,250*XS' in prog,'fast west')
                if k[0]=='c':need('a.l=1260;' in prog,'measured speed')
        stamp[k]=dict(item=sh(NO/(k+'.entry.json')),order=bookN[k],**x)
        arcs+=count
    need(len({q['world'] for q in stamp.values()})==1 and len(stamp)==42,'full set')
    need([stamp[k]['n']for k in ['ridgeFresh','ridgeAge','ridgeEmpty','ridgeQ']]==[35,35,36,37],'arch')
    for tag,_,_,v in clocks['cold']['price']:need(stamp[tag]['n']+1==v,'transfer fee')
    return dict(cases=stamp,arcs=arcs,peak=max(q['peak']for q in stamp.values()))
def controlN(act):
    e={k:compareN(k,act) for k in testsN}
    need(set(testsN)=={f.name.split('.')[0]for f in NO.glob('*.cmp.json')},'probes')
    for k,x in [('renew',35),('push',66),('divide',71),('broadc08',70),('broadc11',69),('broadc14',70)]:
        need(e[k]['reason']==f'failed clearance {x} 0 1','misread alarm')
    need(all(e[k]['reason'].startswith('Cleared ')for k in ['short','purseFee','broadc05','broadc16','broadc19','broadc22']),'uninfluential changes')
    need(e['short']['changes'][:-1]==e['push']['changes']and e['short']['base']==e['push']['base'],'isolate')
    return e
def sealN():
    p=[v for v in ND.iterdir() if v.is_file()and v.suffix in ('.py','.lean','.log','.md')]
    p+=list(NO.glob('*'))
    p+=[TC/k for k in ['arch0.log','arch0-again.log','run-a2h-1798342039848919600.log',
         'ande.log','ande1.log','reject-first-fresh.log','sill0.log','sill1.log','ncmp.log','cmp-1798344664800184300.log',
         'ncmp1.log','axis4.log','ex0.log','ledger0.log','strip1.log']]
    return {v.relative_to(ND).as_posix():sh(v)for v in sorted(p)}
def verifyN(mode):
    dest=ND/'certificate.json'
    act='check'if mode=='check'else 'read'
    need(mode!='write'or not dest.exists(),'sealed')
    a=priorN();files=sealN()
    c=clocksN();s=sillN();s['invoices']=stripN();b=wholeN()
    need(b['controls']['lose']==[288,293,290,289,295,292,296],'ablation')
    lean=leanN(c,b);need(len(lean)==33,'logic')
    d=auditExampleN();need(d['split']==[26,12,15],'split')
    print('chapter',b['bill']['lower'],b['bill']['west'],b['bill']['gap'],len(lean),flush=True)
    v=coverageN(c,act)
    need(v['arcs']==11352932019,'tally')
    t=controlN(act)
    need(sealN()==files and a==priorN(),'changing evidence')
    res=dict(parents=a,**b,clocks=c,physics=s,lean=lean,reference=d,runs=v,negative=t,files=files)
    print('runs',len(v['cases']),v['arcs'],v['peak'],len(t),flush=True)
    if mode!='preview':
        qm.keep(dest,res,mode=='write')
        print(sh(dest),flush=True)
if __name__=='__main__':
    need(sys.argv[1:] in ([],['--check'],['--write'],['--preview']),'mode')
    verifyN(sys.argv[1][2:] if sys.argv[1:]else 'read')
~~~~~~
