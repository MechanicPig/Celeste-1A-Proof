# vernier11 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Vernier.lean](Vernier.lean)

- [Priced.lean](#src-priced-lean)
- [Pricing.lean](#src-pricing-lean)
- [vattack.py](#src-vattack-py)
- [vaxis.py](#src-vaxis-py)
- [vbank.py](#src-vbank-py)
- [vbell.py](#src-vbell-py)
- [vcause.py](#src-vcause-py)
- [vcold.py](#src-vcold-py)
- [vdepart.py](#src-vdepart-py)
- [verify_vernier.py](#src-verify-vernier-py)
- [vernier.py](#src-vernier-py)
- [vgeom.py](#src-vgeom-py)
- [vlate.py](#src-vlate-py)
- [vmotor.py](#src-vmotor-py)
- [vnear.py](#src-vnear-py)
- [vntime.py](#src-vntime-py)
- [vpair.py](#src-vpair-py)
- [vpass.py](#src-vpass-py)
- [vpower.py](#src-vpower-py)
- [vpurse.py](#src-vpurse-py)
- [vrefund.py](#src-vrefund-py)
- [vresolve.py](#src-vresolve-py)
- [vscope.py](#src-vscope-py)
- [vsealprice.py](#src-vsealprice-py)
- [vslat.py](#src-vslat-py)
- [vspigot.py](#src-vspigot-py)
- [vtariff.py](#src-vtariff-py)

<a id="src-priced-lean"></a>
## Priced.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000
namespace Vernier

-- i indexes the physical trajectory. j is a paid position in the verifier.
-- The covering representative may be older, not necessarily its true parent.
theorem earliest (P : Nat → Prop) {j : Nat} (h : P j) :
    ∃ t, t ≤ j ∧ P t ∧ (∀ u, u < t → ¬P u) := by
  induction j using Nat.strongRecOn with
  | ind n ih =>
    by_cases ex : ∃ k, k < n ∧ P k
    · obtain ⟨k, l, p⟩ := ex
      obtain ⟨t, d, q, z⟩ := ih k l p
      exact ⟨t, by omega,q,z⟩
    · exact ⟨n, Nat.le_refl _, h, fun u l q => ex ⟨u,l,q⟩⟩

-- Simulation condition local to one putative successful history.
-- Coverage is a statement about a superset, not a parent edge in the game.
theorem awake (R spent : Nat → Nat → Prop) (n : Nat) (root : R 0 0)
    (discount : ∀ i j, i ≤ n → R i j → spent i j → ∃ k, k < j ∧ R i k)
    (process : ∀ i j, i < n → j ≤ i → R i j → ¬ spent i j → R (i+1) (j+1)) :
    ∃ t, t ≤ n ∧ R n t ∧ ¬ spent n t := by
  have lift : ∀ i, i ≤ n → ∃ j, j ≤ i ∧ R i j ∧ ¬ spent i j := by
    intro i
    induction i with
    | zero =>
      intro q
      refine ⟨0, by omega, root, ?_⟩
      intro f
      obtain ⟨t, l, _⟩ := discount 0 0 q root f
      omega
    | succ i ih =>
      intro q
      obtain ⟨j,h,r,m⟩ := ih (by omega)
      obtain ⟨t,d,p,z⟩ := earliest (R (i+1)) (process i j (by omega) h r m)
      refine ⟨t,by omega,p,?_⟩
      intro f
      obtain ⟨k,l,b⟩ := discount _ _ q p f
      exact z k l b
  exact lift n (Nat.le_refl _)

-- One-direction witness inclusion suffices. The reverse inequality is not assumed.
theorem earlierMask {k j t d : Nat} (a : k ≤ j) (b : j ≤ t) (c : t ≤ d) :
    k ≤ t ∧ j ≤ d := by omega
theorem oneWay {a b j k : Nat} (price : a ≤ b)
    (simulates : a+k ≤ b+j) (fits : b+j ≤ 2886) :
    a ≤ b ∧ a+k ≤ 2886 := by omega

-- The opening is tested by the centre strictly outside the top.
theorem centre {g h : Nat} (size : h ≤ 11) (test : 5360 < 2*g+h) :
    2675 ≤ g := by omega
theorem trigger {g h : Nat} (size : h ≤ 11) (touch : 2528 < g+h) :
    2518 ≤ g := by omega
theorem plateau {d z : Nat} (a : 39 ≤ d) (b : z ≤ 67) (e : d ≤ z) :
    30 ≤ d-8 ∧ 30 ≤ z-8 ∧ 70 ≤ d+53 := by omega
theorem closing {i t n : Nat} (a : 67 ≤ i) (b : n ≤ 87) (c : t+i ≤ n) :
    t ≤ 20 := by omega

theorem plateRead {t a b : Nat} (s : 50 ≤ b) (p : a+12 ≤ t) :
    60 ≤ b+(t-a-1) := by omega
theorem plateSide {t a b : Nat} (s : 3 ≤ b) (p : a+60 ≤ t) :
    60 ≤ b+(t-a-1) := by omega
theorem noSecond {i t : Nat} (s : 70 ≤ i) (p : i+120 ≤ t) : 138 < t := by omega
theorem graceEnd {a t : Nat} (press : a ≤ 38) (actual : t ≤ a+10) : t ≤ 48 := by omega
theorem slowEnd {a t : Nat} (last : a ≤ 48) (held : t ≤ a+14) : t ≤ 62 := by omega

-- Numeric thresholds for every possible length remaining after the first
-- date where the car can return. 6 velocity units per horizontal px/s.
abbrev Item := Nat × Nat × Nat
def horizontal (r : Item) : Bool :=
  let n := r.1
  let d := r.2.1
  let m := r.2.2
  decide (68 ≤ n ∧ n ≤ 87 ∧ d=n-77 ∧ m ≥ 1950 ∧
         (d > 0 → 148*d*(2*m+246*(d+1)) < (302-44-8*d)*72000))
def terms : List Item := [(68, 0, 29999),
(69, 0, 29999),
(70, 0, 29999),
(71, 0, 29999),
(72, 0, 29999),
(73, 0, 29999),
(74, 0, 29999),
(75, 0, 29999),
(76, 0, 29999),
(77, 0, 29999),
(78, 1, 29999),
(79, 2, 29063),
(80, 3, 18480),
(81, 4, 13128),
(82, 5, 9867),
(83, 6, 7652),
(84, 7, 6035),
(85, 8, 4791),
(86, 9, 3797),
(87, 10, 2976)]
theorem tariff : terms.all horizontal = true := by decide +kernel
theorem under {n t u : Nat} (k : (n,t,u) ∈ terms) (pos : 0 < t) :
    148*t*(2*u+246*(t+1)) < (302-44-8*t)*72000 := by
  have p := List.all_eq_true.mp tariff _ k
  simp only [horizontal, decide_eq_true_eq] at p
  exact p.2.2.2.2 pos

theorem bounce {a b : Int} (x : a ≤ 3600) (j : b+3600 ≤ a+2) :
    b ≤ 2 := by omega
theorem debit {s k : Int} (up : s ≤ 275*k) (enough : 0 < s) :
    1 ≤ k ∧ s-275 ≤ 275*(k-1) := by omega
theorem refund {s k : Int} (up : s ≤ 275*k) :
    s+275 ≤ 275*(k+1) := by omega
theorem reloadTail {r w : Nat} (k : 84 ≤ r) (e : 30 ≤ w) :
    139 ≤ 26+r+w := by omega
theorem lateTail {r w : Nat} (k : 110 ≤ r) (e : 30 ≤ w) :
    139 ≤ r+w := by omega
theorem paidMotion {r w : Nat} (k : 53 ≤ r)
    (a : r ≤ 57 → 86 ≤ w)
    (b : 58 ≤ r → r ≤ 60 → 81 ≤ w)
    (c : 61 ≤ r → r ≤ 67 → 78 ≤ w)
    (d : 68 ≤ r → r ≤ 109 → 71 ≤ w)
    (e : 110 ≤ r → 30 ≤ w) :
    139 ≤ r+w := by omega
theorem reset {r w : Nat} (k : 53 ≤ r)
    (a : r < 84 → 60 ≤ w)
    (b : 84 ≤ r → 30 ≤ w) :
    139 ≤ 26+r+w := by omega
theorem retreat {a b : Nat} (c : 31 ≤ b) (d : a < 28 → 86 ≤ b) :
    139 ≤ a+80+b := by omega
theorem detours : 139 ≤ 111+31 ∧ 139 ≤ 26+113 ∧
    139+40=179 := by decide
def arm0 : List Nat := [936, 939, 1044, 1098, 1050, 1229, 1032]
def arm1 : List Nat := [981, 1007, 1112, 1034, 986, 1165, 968]
theorem everyEast : arm0.all (fun a => decide (936 ≤ a)) = true := by decide +kernel
theorem everyWest : arm1.all (fun a => decide (968 ≤ a)) = true := by decide +kernel
theorem price {i j a : Nat} (first : 1679 ≤ i)
    (ticket : a ∈ arm0 ∨ a ∈ arm1) (covers : a ≤ j) : 2615 ≤ i+j := by
  rcases ticket with h|h
  · have h1 : 936 ≤ a := of_decide_eq_true (List.all_eq_true.mp everyEast a h)
    omega
  · have h1 : 968 ≤ a := of_decide_eq_true (List.all_eq_true.mp everyWest a h)
    omega
theorem side {i j a : Nat} (first : 1679 ≤ i)
    (ticket : a ∈ arm1) (covers : a ≤ j) : 2647 ≤ i+j := by
  have h1 : 968 ≤ a := of_decide_eq_true (List.all_eq_true.mp everyWest a ticket)
  omega
theorem units : 413+179+297+47=936 ∧ 2887-2615=272 ∧
    17*2615=44455 ∧ 17*2647=44999 := by decide +kernel
~~~~~~

<a id="src-pricing-lean"></a>
## Pricing.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000
namespace Vernier

-- i indexes the physical trajectory. j is a paid position in the verifier.
-- The covering representative may be older, not necessarily its true parent.
theorem earliest (P : Nat → Prop) {j : Nat} (h : P j) :
    ∃ t, t ≤ j ∧ P t ∧ (∀ u, u < t → ¬P u) := by
  induction j using Nat.strongRecOn with
  | ind n ih =>
    by_cases ex : ∃ k, k < n ∧ P k
    · obtain ⟨k, l, p⟩ := ex
      obtain ⟨t, d, q, z⟩ := ih k l p
      exact ⟨t, by omega,q,z⟩
    · exact ⟨n, Nat.le_refl _, h, fun u l q => ex ⟨u,l,q⟩⟩

-- Simulation condition local to one putative successful history.
-- Coverage is a statement about a superset, not a parent edge in the game.
theorem awake (R spent : Nat → Nat → Prop) (n : Nat) (root : R 0 0)
    (discount : ∀ i j, i ≤ n → R i j → spent i j → ∃ k, k < j ∧ R i k)
    (process : ∀ i j, i < n → j ≤ i → R i j → ¬ spent i j → R (i+1) (j+1)) :
    ∃ t, t ≤ n ∧ R n t ∧ ¬ spent n t := by
  have lift : ∀ i, i ≤ n → ∃ j, j ≤ i ∧ R i j ∧ ¬ spent i j := by
    intro i
    induction i with
    | zero =>
      intro q
      refine ⟨0, by omega, root, ?_⟩
      intro f
      obtain ⟨t, l, _⟩ := discount 0 0 q root f
      omega
    | succ i ih =>
      intro q
      obtain ⟨j,h,r,m⟩ := ih (by omega)
      obtain ⟨t,d,p,z⟩ := earliest (R (i+1)) (process i j (by omega) h r m)
      refine ⟨t,by omega,p,?_⟩
      intro f
      obtain ⟨k,l,b⟩ := discount _ _ q p f
      exact z k l b
  exact lift n (Nat.le_refl _)

-- One-direction witness inclusion suffices. The reverse inequality is not assumed.
theorem earlierMask {k j t d : Nat} (a : k ≤ j) (b : j ≤ t) (c : t ≤ d) :
    k ≤ t ∧ j ≤ d := by omega
theorem oneWay {a b j k : Nat} (price : a ≤ b)
    (simulates : a+k ≤ b+j) (fits : b+j ≤ 2886) :
    a ≤ b ∧ a+k ≤ 2886 := by omega

-- The opening is tested by the centre strictly outside the top.
theorem centre {g h : Nat} (size : h ≤ 11) (test : 5360 < 2*g+h) :
    2675 ≤ g := by omega
theorem trigger {g h : Nat} (size : h ≤ 11) (touch : 2528 < g+h) :
    2518 ≤ g := by omega
theorem plateau {d z : Nat} (a : 39 ≤ d) (b : z ≤ 67) (e : d ≤ z) :
    30 ≤ d-8 ∧ 30 ≤ z-8 ∧ 70 ≤ d+53 := by omega
theorem closing {i t n : Nat} (a : 67 ≤ i) (b : n ≤ 87) (c : t+i ≤ n) :
    t ≤ 20 := by omega

theorem plateRead {t a b : Nat} (s : 50 ≤ b) (p : a+12 ≤ t) :
    60 ≤ b+(t-a-1) := by omega
theorem plateSide {t a b : Nat} (s : 3 ≤ b) (p : a+60 ≤ t) :
    60 ≤ b+(t-a-1) := by omega
theorem noSecond {i t : Nat} (s : 70 ≤ i) (p : i+120 ≤ t) : 138 < t := by omega
theorem graceEnd {a t : Nat} (press : a ≤ 38) (actual : t ≤ a+10) : t ≤ 48 := by omega
theorem slowEnd {a t : Nat} (last : a ≤ 48) (held : t ≤ a+14) : t ≤ 62 := by omega

-- Numeric thresholds for every possible length remaining after the first
-- date where the car can return. 6 velocity units per horizontal px/s.
abbrev Item := Nat × Nat × Nat
def horizontal (r : Item) : Bool :=
  let n := r.1
  let d := r.2.1
  let m := r.2.2
  decide (68 ≤ n ∧ n ≤ 87 ∧ d=n-77 ∧ m ≥ 1950 ∧
         (d > 0 → 148*d*(2*m+246*(d+1)) < (302-44-8*d)*72000))
-- RECORDS
theorem tariff : terms.all horizontal = true := by decide +kernel
theorem under {n t u : Nat} (k : (n,t,u) ∈ terms) (pos : 0 < t) :
    148*t*(2*u+246*(t+1)) < (302-44-8*t)*72000 := by
  have p := List.all_eq_true.mp tariff _ k
  simp only [horizontal, decide_eq_true_eq] at p
  exact p.2.2.2.2 pos
~~~~~~

<a id="src-vattack-py"></a>
## vattack.py

[回到本节](README.md)

~~~~~~python
"""Locked, one-factor controls. A crash or a different diagnostic is never an exclusion."""
from vpass import *
import re,tempfile,subprocess,struct
def controlV(w,act):
    src='peg' if w=='cut' else 'attic'
    dest=VC/(w+'.probe.json')
    n,m,s,g,tag,prior=specV(src)
    x=gzip.decompress((VC/(prior+'.gz')).read_bytes());y=None
    rec=dict(base=src,previous=prior,provenance=sh(VC/(src+'.entry.json')))
    if w=='cut':
        y0=gzip.decompress((VC/'peg.gz').read_bytes())
        pages=list(qm.pagesH(y0))
        k,i,j=pages[-2]
        need(k==3 and j+4==len(y0) and not pages[-1][0] and len(pages)==138,'page')
        y=y0[:i]+struct.pack('<I',k-1)+y0[i+8:]
        need(len(list(qm.pagesH(y)))==n,'valid page')
        rec['damage']=[qm.digestH(y0),qm.digestH(y),struct.unpack_from('<I',y0,i+4)[0]]
    elif w=='debit':
        a='if(!a.ground){if(!z.units)continue;z.units--;}'
        need(s.count(a)==4,'two modes')
        s=s.replace(a,'if(!a.ground&&z.units)z.units--;')
    elif w=='orient':
        s=chan.inject(s,'if(b.refund<16)m.fresh(130*XS);','if(true)m.fresh(130*XS);')
    elif w=='hold':
        s=chan.inject(s,'if(i==2){p.hop=0;p.high=14;', 'if(i==2){p.high=14;')
    else:raise ValueError(w)
    rec.update(code=qm.digestH(s.encode()),n=n,seed=qm.digestH(x),grid=qm.digestH(g.encode()))
    if act=='read':rec['outcome']=read(dest)['outcome']
    else:
        with tempfile.TemporaryDirectory(dir=VT)as d:
            p=Path(d);(p/'grid').write_bytes(g.encode());(p/'prior').write_bytes(x)
            if y:(p/'cut').write_bytes(y)
            k=chan.hall.compile(p,s)
            try:
                z=wsl(k,p/'grid',str(n),str(m),'0',p/'cut' if y else '-',p/'prior',timeout=289)
            except subprocess.CalledProcessError as e:
                if e.returncode!=5 or not re.fullmatch('failed clearance [0-9]+ [01] [0-9]+',e.stderr.strip()):
                    (VT/('evidence-'+str(time.time_ns())+'.log')).write_text(str(e)+'\n'+e.stderr+'\n'+e.stdout,encoding='utf8')
                    raise
                rec['outcome']=[5,e.stderr.strip()]
            else:
                head=z.splitlines()[-1]
                need(not y and head.startswith('Cleared ') and head.endswith('terminal 0'),'missed '+str(w))
                rec['outcome']=[0,head,qm.digestH(z.encode())]
    if y:need(rec['outcome'][0]==5 and rec['outcome'][1].startswith('failed clearance 138 1 '),'missed projection')
    qm.keep(dest,rec,act=='mark'and not dest.exists())
    return rec
if __name__=='__main__':
    for k in sys.argv[2:]:print(k,controlV(k,sys.argv[1])['outcome'][:2],flush=True)
~~~~~~

<a id="src-vaxis-py"></a>
## vaxis.py

[回到本节](README.md)

~~~~~~python
"""Retain age of a super wall bounce and its early free-flight drift.
For fixed eastern approaches the two orientations are not interchangeable."""
import vernier
from vslat import *
from vcause import *
def handV(s,opt):
    c=chan.inject
    ink=''
    if opt&1:ink+='    if(y>=119)key|=K(a.high)<<38;\n'
    if opt&2:ink+='    if(a.high&&y<=202)key|=K((a.r>0)+2*(a.l>0))<<34;\n'
    if opt&4:ink+='    if(y>=125&&y<=203&&a.high){int w=int(a.r);key|=K(w>0?1+min(14,w/73):16+min(15,max(0,int(a.l))/70))<<42;}\n'
    if opt&8:ink+='    if(y>=130)key|=K(bool(a.refund))<<53;\n'
    if opt&16:ink+='    if(y>=136)key|=K(bool(a.hop))<<54;\n'
    if opt&32:ink+='    if(y<135&&a.high)key|=K(a.high)<<38;\n'
    if opt&64:ink+='    if(y>=100&&y<195)key|=K(a.l<0?0:a.l<540?1:a.l<950?2:3)<<32;\n'
    if opt&128:ink+='    if(y>=124&&y<=200)key|=K((a.d<0)+(a.d<(-105*YS)))<<55;\n'
    if opt&256:ink+='    if(y<=100)key|=K(a.half)<<38;\n'
    if opt&512:ink+='    if(y<=125)key|=K((a.d>=0)+2*(a.u>=0))<<59;\n'
    if opt&1024:ink+='    if(y<=125)key|=K(a.jump)<<42;\n'
    if opt&2048:ink+='    if(y<=116&&q<=C)key|=K(min(15,int(a.clk)))<<34;\n'
    return c(s,'    if(day<=6)key',ink+'    if(day<=6)key')
def swingV(z):
    w,b=z.split('+')
    n,m,s,g,l=tableV(w)
    return n,m,handV(s,int(b)),g,l
if __name__=='__main__':
    for k in sys.argv[1:]:trialV(k,swingV)
~~~~~~

<a id="src-vbank-py"></a>
## vbank.py

[回到本节](README.md)

~~~~~~python
"""Possible exposure to a returning car at the *later*, not discounted,
date. No initial consumer needs to last longer than 86 steps."""
import vernier
from vntime import *
def rewindV(s,limit,early):
    if limit<68:return s
    need(limit<=87,'return')
    d=limit-77
    # even shortening from 87 to 78 and less is legal
    n=limit-67
    threshold=(302-44-8*d)*72000//(148*d) if d>0 else 1000000
    v=(threshold-246*(d+1))//2
    need(v>=1950,'reach')
    v=min(29999,v)
    return chan.inject(s,'    trans[2]++;',f'''    if(x>=302&&day>={early}&&max(a.l,a.wl[0])>{v}){{
        terminal();
        if(victory<0){{victory=parent;finalKey=key;finalA=a;}}
    }}
    trans[2]++;''')
def keepV(z):
    fam,opts=z.split('~')
    opt=int(opts)
    n,m,s,g,l=wingV(fam)
    s=rewindV(s,n,39 if opt&1 else 67)
    if opt&1:s=ageV(s,39)
    return n,m,s,g,l
if __name__=='__main__':
    for k in sys.argv[1:]:
        if k.split(':')[0].endswith('b'):need('~0' in k,'no cache')
        trialV(k,keepV)
~~~~~~

<a id="src-vbell-py"></a>
## vbell.py

[回到本节](README.md)

~~~~~~python
"""Which side contacts can ring the motor? Keep every label at a possible
physical post; do not stop static exploration on the first relaxed pressure."""
import vernier,harp_arm as ha
from vmotor import *
def bellV(z):
    o,n,m,b,sens=z.split('.')
    n,m,b,r=map(int,(n,m,b,sens))
    c=chan.inject
    s=ha.spoolH(o)
    s=c(s,'    if(y<18){','    if(y<=22){')
    s=gradeV(basisV(s),b)
    if r&1:
        s=c(s,'    if(day<=6)key|=K(inlet)<<63;','    if(day<=6||day>=24)key|=K(inlet)<<63;')
        s=c(s,'parent=i;inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);',r'''parent=i;inlet=k>>63;
        if(day>=24){
            use(z.a);auto &r=at(X(k),Y(k));
            inlet=phase(k)==N&&z.a.d>=0&&(r.can1[0]||r.can1[1]);
        }
        bank(X(k),Y(k),phase(k),z.a);''')
        # Including all side geometries before day 24 and all top contacts.
        s=c(s,'        sensors.write((char*)(&day),4);',r'''        if(day>=24&&x==324&&phase(z.id)!=C&&!(z.id>>63))continue;
        sensors.write((char*)(&day),4);''')
    if r&2:
        s=c(s,'    if(day<=5&&inlet==1){',r'''    if(y<=147&&x>309&&x<=324&&q<=C)census(8,400-y);
    if(day<=5&&inlet==1){''')
    return n,m,s,h.boardH(),None
def pilotBell(t):
    name,z=t.split(':')
    n,m,s,g,_=bellV(z)
    od.trialsH(name,n,m,s,arms=True,folder=VT,footprint=g)
    d=intakeV(name)
    print(name,min(d),max(d),sum(map(len,d.values())),min((k for k,v in d.items()if any(w[29] for w in v)),default=999),flush=True)
if __name__=='__main__':
    for t in sys.argv[1:]:pilotBell(t)
~~~~~~

<a id="src-vcause-py"></a>
## vcause.py

[回到本节](README.md)

~~~~~~python
"""Separate remaining loan from potential stored ascent.
A plain expiry of heat leaves the *jump* alive, but not forever."""
import vernier
from vslat import *
def clockV(s,mask):
    c=chan.inject
    s=c(s,'uint8_t heat,fuel,extraJump,stub[13];','uint8_t heat,fuel,extraJump,span,probe,stub[11];')
    s=c(s,'    if(!b.fuel)b.heat=0;',r'''    b.span=dec(b.span);
    if(!b.fuel)b.heat=0;''')
    s=c(s,'        b.fuel=12;',r'''        b.fuel=10;b.span=34;''')
    if mask&1:s=c(s,'press&&x>=320&&y<=former+48&&y>=crest-6','press&&x>=322&&y<=former+43&&y>=crest-2')
    bits=r'''    if(a.span<=10){
        a.extraJump=0;
        if(q!=U)a.u=min<int>(a.u,YS*max(185,290-14*(10-int(a.span))));
        if(a.u+a.d<0)return;
    }
'''
    if mask&2:bits+=r'''    if(!a.heat&&!a.high&&!a.jump&&!a.half)a.extraJump=0;
'''
    s=c(s,'    K key=address(x,y,q,a,0);',bits+'    K key=address(x,y,q,a,0);')
    q=''
    if mask&4:q+='    if(y<=113)key|=K(bool(a.extraJump))<<52;\n'
    if mask&8:q+='    if(y<=113)key|=K(bool(a.heat))<<53;\n'
    if mask&16:q+='    if(y<=105)key|=K(min(7,int(a.span)/5))<<38;\n'
    if mask&32:q+='    if(y<=112&&q<=C)key|=K(a.d<0)<<47;\n'
    if mask&64:q+='    if(y<=110&&q<=C)key|=K(min(2,int(a.clk)/6))<<59;\n'
    if mask&128:q+='    if(y<=105)key|=K((a.wl[0]>0)&&a.l>=0)<<32;\n'
    return c(s,'    if(day<=6)key',q+'    if(day<=6)key')
def causeV(w):
    z,flag=w.split('!')
    n,m,s,g,l=keepV(z)
    return n,m,clockV(s,int(flag)),g,l
if __name__=='__main__':
    for k in sys.argv[1:]:trialV(k,causeV)
~~~~~~

<a id="src-vcold-py"></a>
## vcold.py

[回到本节](README.md)

~~~~~~python
"""11 East, ice arm. Set the target on the first integer that can cross."""
import vernier
from vernier import *
def basisV(s):
    s=arvars.w10(qm.bounceK(slopeV(s,4)),7)
    s=arvars.bonkPin(s)
    s=arvars.slidePin(s)
    c=chan.inject
    s=c(s,'    if(y<=22){','    if(y<=21){')
    return s
def gradeV(s,b):
    c=chan.inject
    if b&1:
        s=arvars.gracePin(s)
        s=s.replace('key&=~(K(7)<<59);','key&=~(K(7)<<49);').replace('key|=K(a.grace)<<59;','key|=K(a.grace)<<49;')
    if b&2:s=arvars.varianceAR(s,3)
    if b&4:s=arvars.varianceAR(s,4)
    extra=''
    if b&8:extra+='    if(y<=109&&q<=C)key|=K(a.d<0)<<47;\n'
    if b&16:extra+='    if(x<298&&y<=109)key|=K(min(7,max(0,int(a.l)-950)/190))<<34;\n'
    if b&32:extra+='    if(y<=143)key|=K(bool(a.jump||a.high||a.kick&127))<<37;\n'
    if b&64:extra+='    if(y<=132)key|=K(a.high)<<38;\n'
    if b&128:extra+='    if(y<=151)key|=K(a.attack>0)<<48;\n'
    return c(s,'    if(day<=6)key',extra+'    if(day<=6)key')
def iceV(z):
    base,n,mode,b=z.split('.')
    n,m,b=map(int,(n,mode,b))
    s=basisV(h.genesisH(base,False))
    s=gradeV(s,b)
    return n,m,s,h.boardH(),None
if __name__=='__main__':
    for k in sys.argv[1:]:trialV(k,iceV)
~~~~~~

<a id="src-vdepart-py"></a>
## vdepart.py

[回到本节](README.md)

~~~~~~python
"""A full vertical cast cannot inherit a live pending ClimbHop.
Classify the receipt rather than splitting all earlier co-occurrences."""
import vernier
from vspigot import *
def vanishV(s,opt):
    c=chan.inject
    if opt&1:s=c(s,'if(i==2){p.high=14;', 'if(i==2){p.hop=0;p.high=14;')
    if opt&2:s=c(s,'    if(b.hop){','    if(b.hop&&!b.high){')
    ink=''
    if opt&4:ink+='    if(y<=143)key|=K(a.attack>0)<<48;\n'
    if opt&8:ink+='    if(y<=145&&a.high)key|=K(a.hop>0)<<53;\n'
    if opt&16:ink+='    if(x>=231&&y<=163&&y>=108)key|=K(a.hop>0)<<59;\n'
    if opt&32:ink+='    if(x>=231&&y<=163&&y>=108)key|=K(min(int(a.ax)/901,3))<<54;\n'
    if opt&64:ink+='    if(x>=231&&y<=163&&y>=108)key|=K(min(3,max(0,int(a.l))/314))<<34;\n'
    if opt&128:ink+='    if(y<=170&&x>=201)key|=K(int(a.high))<<38;\n'
    if opt&256:ink+='    if(y<=100&&x>=122)key|=K(a.hop>0)<<59;\n'
    return c(s,'    if(day<=6)key',ink+'    if(day<=6)key')
def awayV(v):
    w,b=v.split('/')
    n,m,s,g,l=spigotV(w)
    return n,m,vanishV(s,int(b)),g,l
if __name__=='__main__':
    for t in sys.argv[1:]:trialV(t,awayV)
~~~~~~

<a id="src-verify-vernier-py"></a>
## verify_vernier.py

[回到本节](README.md)

~~~~~~python
"""Vernier.  Revised price for a complete ordinary 11:E visit, after Derrick.
No game interaction. --check additionally rebuilds every scalar test."""
from vgeom import *
from vattack import controlV
from vpair import speakersV
from vsealprice import ledgerV,ticketV
need(VT==VE/'trial'and VC==VE/'checks'and all(Path(inspect.getsourcefile(f)).resolve().parent==VE for f in (ticketV,ledgerV,componentsV,scheduleV,specV,controlV,speakersV)),'local writers')
def priorV():
    oldV();out={}
    for k in ('derrick7','harp11','fulcrum11','cleft11','spout','needle12a','archway10','lamina'):
        root=VE.parent/k
        out[k]=sh(root/'certificate.json')
        for name,v in cert(k).get('files',{}).items():need(sh(root/name)==v,'parent '+k+'/'+name)
    return out
def checksV(act,windows):
    need(set(bookV)=={p.stem.removesuffix('.entry')for p in VC.glob('*.entry.json')},'cases')
    tests=sweepV(act,bookV)
    charge=sum(t['summary']['Cleared']for t in tests.values())
    live={q for q,o in tests.items()if o['summary']['terminal']}
    need(charge==20949413419 and len(tests)==25 and len({x['world']for x in tests.values()})==1,'census')
    need(live==set(guideV)==set(prevV.values()),'live arrows')
    cold='root reach flank slot lift tablet minute arc joist slope apex bound peg attic'.split()
    need(prevV==dict(zip(cold[1:],cold[:-1],strict=True),cam='port',last='cam',rare='cam'),'order')
    rec={};stamp=set()
    for k,x in tests.items():
        p=qm.stripH(k,(VC/(k+'.out')).read_text())
        need(len(p)==x['n'] and p[0][1]>0 and all(a[4]==b[1]for a,b in zip(p,p[1:]))
             and max(max(r[1:5])for r in p)==x['peak'],'replay '+k)
        need(x['prior']==prevV.get(k) and x['m']in (64,65,67),'arity')
        if k in cold:need(x['n']==138,'cold horizon')
        if k in live:
            z=gzip.decompress((VC/(k+'.gz')).read_bytes());pages=list(qm.pagesH(z))
            need(len(pages)==x['n'] and x['summary']['tainted']>0 and not pages[-1][0],'pages')
        else:need(all(not v for j,v in x['summary'].items()if j!='Cleared'),'alarm')
        if k in prevV:
            u=prevV[k];need(x['n']<=tests[u]['n']and x['masks'][u]==tests[u]['masks'][u],'chain')
        code=(VC/(k+'.cpp')).read_text()
        stamp.add(code.split('unsigned stamp(',1)[1].split('}',1)[0])
        if 'settled(K'in code:
            need(not x['masks'] and k not in prevV and p[-1][-1]>0 and
                  all(r[-1]<=s[-1] for r,s in zip(p,p[1:])),'temporal')
            rec[k]=[sum(r[1]for r in p),p[-1][-1],x['summary']['Cleared']]
        elif k=='unfolded':
            rec[k]=[sum(r[1]for r in p),0,x['summary']['Cleared']]
        if k not in live and k!='ordered':need(p[-1][4]==0,'quiescence '+k)
        x['order']=bookV[k]
    need(len(stamp)==1 and [tests[k]['n']for k in ('rebate','unfolded','newborn','ordered')]==[112,112,29,67],'clocks')
    need(rec['rebate']==[22528867,2242572,243188018] and rec['unfolded']==[29968914,0,344465704]
         and [rec[k][1]for k in ['early','late']]==[24064747,7931680],'age')
    for k,f,l,r,end,rows in (('again','XB',53,83,112,127062),('late','XA',68,109,138,311437),
            ('early','ordered',53,57,138,1853),('rare','ordered',58,60,138,3083),
            ('last','ordered',61,67,138,16635),('port','ordered',58,67,138,19718),('cam','ordered',58,67,138,19718)):
        z=tests[k];w=z['extra']
        need([w['owner'],*w['window'],w['seeds'],z['n']]==[f,l,r,rows,end-l],'ticket '+k)
        need(rows==sum(i+j for a,b,i,j in windows[f]['windows']if l<=a<=b<=r),'row count')
        if f=='ordered':need(w['bill']==tests[f]['extra']['wire'],'route '+k)
    return dict(arcs=charge,cases=tests,peak=max(x['peak']for x in tests.values()),consumed=rec)
def docketV():
    p=[v for v in VE.iterdir()if v.is_file()and v.suffix in ('.py','.lean','.md','.log')]
    p+=list(VC.glob('*'))
    p+=[VT/k for k in ('motor0.log','vtime.log','paidA25.log','hbreak.log','swan.log','preview1.log')]
    return {v.relative_to(VE).as_posix():sh(v)for v in sorted(p)}
def verifyV(mode):
    dest=VE/'certificate.json';act='check' if mode=='check'else 'read'
    need(mode!='write'or not dest.exists(),'sealed')
    files=docketV();prior=priorV()
    physics=componentsV();physics.update(spring=contactsV(),guard=reachV())
    bills=scheduleV()
    lean=ledgerV(138);need(len(lean)==29,'lean')
    t=ticketV()
    print('lower/west/gap',t['bill']['lower'],t['bill']['west'],t['bill']['gap'],len(lean),flush=True)
    data=checksV(act,bills)
    neg={k:controlV(k,act)for k in ('cut','debit','orient','hold')}
    need(neg['cut']['outcome']==[5,'failed clearance 138 1 1']and
         [neg[k]['outcome'][0]for k in ('debit','orient','hold')]==[0,0,0],'adversaries')
    sample=speakersV()
    need(docketV()==files and priorV()==prior,'evidence changed')
    res=dict(parents=prior,**t,physics=physics,first=bills,lean=lean,runs=data,controls=neg,counterexample=sample,files=files)
    print('runs',len(data['cases']),data['arcs'],data['peak'],len(neg),flush=True)
    if mode!='preview':
        qm.keep(dest,res,mode=='write')
        print(sh(dest),flush=True)
if __name__=='__main__':
    need(sys.argv[1:]in ([],['--check'],['--write'],['--preview']),'mode')
    verifyV(sys.argv[1][2:]if sys.argv[1:]else 'read')
~~~~~~

<a id="src-vernier-py"></a>
## vernier.py

[回到本节](README.md)

~~~~~~python
"""Vernier. 11:E after Derrick. Compare a legal spring with the
simultaneous contact that the abstract solver used to admit."""
import sys,time,inspect
from pathlib import Path
VE=Path(__file__).resolve().parent
sys.path.insert(0,str(VE.parent/'derrick7'))
from dbase import *
import harp_sync as h
VE=Path(__file__).resolve().parent
VT=VE/'trial';VC=VE/'checks'
def oldV():
    p=DD/'certificate.json'
    need(sh(p)=='82edb77ebff3e412cfe9c0bb6dab533dcb69570a784e87b76046a9ace287e049','D')
    return read(p)
def trialV(k,make):
    f=FunctionType(testN.__code__,dict(testN.__globals__,TC=VT),testN.__name__,testN.__defaults__)
    return f(k,make)
~~~~~~

<a id="src-vgeom-py"></a>
## vgeom.py

[回到本节](README.md)

~~~~~~python
import vernier
from vpass import *
import harp_map as hm
def componentsV():
    parent=cert('harp11')
    norm=lambda x:json.loads(json.dumps(x))
    for k,f in [('grid',hm.shapeCheckH),('engine',hm.engineH),('chronology',hm.rateH)]:
        need(norm(f())==parent[k],'Harp: '+k)
    for k,v in parent['scripts'].items():need(sh(h.HARP/k)==v,'sealed '+k)
    for fam in ['XA','XB']:
        c=read(OLDH/(fam+'.entry.json'))
        need(c==parent['claims'][fam] and sh(OLDH/(fam+'.out'))==c['output']
             and sh(OLDH/(fam+'.cpp'))==c['source'],'Harp routes')
        a=pressureV(fam)
        need([len(a),qm.digestH(a),sh(OLDH/(fam+'.gz'))]==c['using'][fam],'old receipts')
    units={}
    f=lambda x:struct.unpack('<f',struct.pack('<f',x))[0]
    dt=f(.0166667)
    for t,n in [(.16,10),(.2,12),(.25,15),(.4,24),(.5,30),(2,120)]:
        q=f(t);l=[]
        while q>0:
            l.append(q);q=f(q-dt)
        need(len(l)==n,'dt '+str(t))
        units[str(t)]=[l[0],l[-1],q,n]
    files=['CrumblePlatform','Solid','Platform','Actor','Spikes','ZipMover','Player','Level']
    code={k:(KB/(k+'.cs')).read_text(encoding='utf-8-sig')for k in files}
    for k,tokens in {
     'CrumblePlatform':['GetPlayerOnTop()', 'GetPlayerClimbing()', '(onTop ? 1 : 3)', 'yield return 0.2f;',
                        'float timer = 0.4f;', 'Collidable = false;', 'yield return 2f;'],
     'Solid':['CollideFirst<Player>(Position - Vector2.UnitY)','CollideCheck(entity, Position + Vector2.UnitX)'],
     'Player':['wallBoostDir = 0 - Facing;', 'Speed.X = 130f * (float)moveX;', 'wallBoostTimer = 0.2f;',
               'Speed.Y = -160f;', 'Speed += LiftBoost;', 'climbTriggerDir = 0;', 'MoveV(fromY - Bottom);'],
     'Actor':['0.16f;', 'liftSpeedTimer -= Engine.DeltaTime;'],
     'Level':['player.CenterY < (float)bounds.Top']}.items():
        for text in tokens:need(text in code[k],k+': '+text)
    _,R,_,F=atlas()
    need(R['11']['y']==-2680 and 2*2674+11<5360<=2*2675+11 and 2696-2675==21,'real crossing')
    slat,=[e for e in R['11']['entities'] if e['type']=='crumbleBlock']
    need([slat['x']-3408,slat['y']+2696,slat['width']]==[248,80,40],'slab')
    count=[0,0]
    def overlap(x,y,h,dx,dy):
        return x+4>248+dx and x-4<288+dx and y>80+dy and y-h<88+dy
    for x in range(240,298):
        for y in range(66,110):
            for height in (6,11):
                if overlap(x,y,height,0,0):continue
                if overlap(x,y,height,0,-1):
                    need(y==80 and 244<x<292,'top tap');count[0]+=1
                if overlap(x,y,height,1,0)or overlap(x,y,height,-1,0):
                    need(x in (244,292)and 80<=y<=100,'side tap');count[1]+=1
    need(60-50+1<=12 and 60-3+1<=12*3+24 and 70+120>138,'causal credit')
    return dict(timers=units,hits=count,hashes={f:sh(KB/(f+'.cs'))for f in files},
        motor=parent['chronology']['phase'])
def reachV():
    # The last possible first update with a changed crest.
    s=[]
    for budget in range(68,88):
        steps=max(0,budget-67-10)
        vmax=(min(29999,(((302-44-8*steps)*72000//(148*steps))-246*(steps+1))//2)if steps>0 else 29999)
        need(vmax>=1950 and (steps<=0 or all((302-44-8*d)*72000>
           148*d*(2*vmax+246*(d+1))for d in range(1,steps+1))),'late contact')
        s.append([budget,steps,vmax])
    need(319-5>302 and 324-319==5 and 322+3+4>328 and 321+3+4==328 and 319-6>302,'radii')
    need(38+30==68 and 70-51<39 and 67+11<=80 and 138-110<=29 and 112-84<=29,'tail')
    return s
if __name__=='__main__':print(componentsV()['hits'],reachV()[-6:])
def contactsV():
    _,rooms,_,_=atlas()
    sp,=[x for x in rooms['11']['entities'] if x['type']=='spring']
    need([sp['x'],sp['y']]==[3672,-2456],'spring base')
    ts=range(253,276)
    yes=[]
    for x in range(237,291):
        for y in range(225,256):
            if x+4>256 and x-4<272 and y-2>234 and y-6<240 and atW(x+3408,2696-y,6):
                yes.append([x,y])
    need(yes==[[x,y]for x in ts for y in range(237,241)],'both postures')
    for x in ts:
        for y in range(233,251):
            for h0 in (6,11):need(atW(3408+x,2696-y,h0)==(y<=240),'unobstructed')
    motor,=[v for v in rooms['11']['entities']if v['type']=='zipMover'and v['x']==3736]
    need([motor['y'],motor['height'],motor['width'],motor['nodes']]==[-2560,32,16,[[3736,-2624]]],'shaft')
    need(all(atW(x,w,11)for x in range(3732,3749)for w in range(2512,2625))and
        min(2560-32-11,2560-32-6)>2512,'no crush on return')
    checks={'Player':['Hitbox(8f, 9f, -4f, -11f)','Hitbox(8f, 4f, -4f, -6f)','Stamina -= 27.5f;',
              'Stamina += 27.5f;','Speed.Y >= 0f && wallSlideTimer > 0f','ClimbTrigger(wallSlideDir);'],
            'Spring':['Hitbox(16f, 6f, -8f, -6f)', 'player.Speed.Y >= 0f', 'player.SuperBounce(Top);'],
            'Actor':['MoveV(float', 'Math.Round(movementCounter.Y)']}
    for k,v in checks.items():
        body=(KB/(k+'.cs')).read_text(encoding='utf-8-sig')
        for item in v:need(item in body,k+'/'+item)
    return dict(noCrush=17*113,cols=[min(ts),max(ts)],hits=len(yes),bracket=[233,234,235],depths=[6,11],
                code={k:sh(KB/(k+'.cs'))for k in checks})
def scheduleV():
    cuts={'ordered':[(53,57),(58,58),(59,60),(61,67)],'XA':[(68,109)],'XB':[(53,83)]}
    top={}
    for f,key in cuts.items():
        bank=gzip.decompress((VC/'ordered.arm.gz').read_bytes())if f=='ordered'else pressureV(f)
        tally=collections.Counter()
        for day,i,*v in h.formH.iter_unpack(bank):
            x=i&511;y=(i>>9&255)+((i>>61&1)<<8)
            need(v[17]==0 and v[26]in (0,1)and x<=340 and ((x==324 and 137<=y<=178) or
                  (325<=x and y==136)),'capture')
            tally[day,v[26]]+=1
        first=min(t for t,_ in tally)
        charged=min(t for t,u in tally if u)
        bins=[[l,r,*[sum(tally[t,u]for t in range(l,r+1))for u in (0,1)]]for l,r in key]
        top[f]=dict(total=sum(tally.values()),first=first,charged=charged,windows=bins)
    b=top['ordered'];need([b['total'],b['first'],b['charged']]==[21571,53,58],'days')
    need(sum(sum(x[2:])for x in b['windows'])==b['total'] and top['XB']['first']==53,'pressure all')
    return top
~~~~~~

<a id="src-vlate-py"></a>
## vlate.py

[回到本节](README.md)

~~~~~~python
"""Pointwise open union on a late first pressure day. Includes both
postures, both crumble states, and even incoherent dash holdings."""
import vernier
from vmotor import *
def lastV(z):
    dur,mode,b,west=map(int,z.split('.'))
    s=h.synchronizeH(110,130)
    s=gradeV(basisV(s),b)
    head=r'''void launch(string path){
    (void)path;inlet=0;
    for(int x=324;x<=340;x++)for(int y=136;y<=178;y++)for(int i:{0,1}){
        if(x!=324&&y!=136)continue;
        blank=i;
        if(rock(x,y))continue;
        for(int q=N;q<=L;q++)for(int mark:{0,1})for(int d:{0,1})
        for(int clk=(q==N||q==C?12:q==F?0:1);clk<=(q==F?0:q<=C?12:11);clk++){
            Sky a{};a.either();a.freeX();a.freeY();a.l=LIMITER;a.r=HI;
            for(int j=0;j<4;j++){a.wl[j]=LIMITER;a.wr[j]=HI;}
            a.leg=!rock(x,y,1);a.charged=d;a.u=a.d=240*YS;
            a.kick=i*128+11;a.jump=12;a.half=11;a.high=14;a.attack=a.extra=a.i2=18;
            a.refund=12;a.hop=1;a.clk=clk;a.mark=mark;
            for(int j=0;j<=5;j++){a.grace=j;src->put(address(x,y,q,a,0),a,0);}
        }
    }
}
'''
    s=od.between(s,'void launch(string path){','#ifndef PROFILE',head.replace('LIMITER',str(west)))
    return dur,mode,s,h.boardH(),None
if __name__=='__main__':
    for k in sys.argv[1:]:trialV(k,lastV)
~~~~~~

<a id="src-vmotor-py"></a>
## vmotor.py

[回到本节](README.md)

~~~~~~python
"""Charged motor. Keep the day-zero history alive but don't reset another person's privileges."""
import vernier
from vcold import *
import gzip,struct,collections
OLDH=h.HARP/'proof'
def pressureV(fam):
    f=OLDH/(fam+'.gz')
    t=gzip.decompress(f.read_bytes())
    x=read(OLDH/(fam+'.entry.json'))
    need(x['using'][fam][0]==len(t),'press')
    return t
def intakeV(fam):
    raw=pressureV(fam)if fam in ('XA','XB')else (VT/(fam+'.arm')).read_bytes()
    d=collections.defaultdict(list)
    for z in h.formH.iter_unpack(raw):
        t,k,*v=z;d[t].append([k&511,(k>>9)&255,(k>>17)&15,*v])
    return d
def wingV(q):
    fam,lo,hi,stop,mode,flags=q.split('.')
    l,u,total,m,b=map(int,(lo,hi,stop,mode,flags))
    need(1<=u-l+1 and total>l,'invoice')
    n=total-l
    s=h.synchronizeH(l,u)
    s=gradeV(basisV(s),b)
    def supply(d):
        raw=pressureV(fam)if fam in ('XA','XB')else(VT/(fam+'.arm')).read_bytes()
        (d/'grid.arm').write_bytes(raw)
    return n,m,s,h.boardH(),supply
if __name__=='__main__':
    for k in sys.argv[1:]:trialV(k,wingV)
~~~~~~

<a id="src-vnear-py"></a>
## vnear.py

[回到本节](README.md)

~~~~~~python
"""The as-yet uncharged case is covered by the static rejection up to the
first true distinction. Give a badge even before reaching the actual mechanism."""
import vernier
from vaxis import *
def distinctionV(s,flags):
    c=chan.inject
    if flags&1:
        s=c(s,'        req(x>=324&&y>=136&&y<=178,"pressure");','''        req(x>=324&&y>=136&&y<=178,"pressure");
        if(x==324&&q==F)continue;''')
    if flags&2:
        s=c(s,'    K key=address(x,y,q,a,0);',r'''    if(day>=8&&x>=315)a.probe=1;
    K key=address(x,y,q,a,0);''')
        s=c(s,'    if(y<=21){',r'''    if(y<=21){
        if(!a.probe)return;''')
        s=c(s,'    if(day<=6)key',r'''    key|=K(bool(a.probe))<<60;
    if(day<=6)key''')
    extra=''
    if flags&4:extra+='    if(y<=100)key|=K(a.d>=0)<<47;\n'
    if flags&8:extra+='    if(y<=120&&x<=208)key|=K(min(3,max(0,int(a.l)-1080)/270))<<42;\n'
    if flags&16:extra+='    if(y<=139)key|=K(bool(a.high||a.jump||a.half))<<37;\n'
    if flags&32:extra+='    if(y<=100&&x>=124)key|=K(min(4,(int(a.clk)+2)/3))<<54;\n'
    if flags&64:extra+='    if(x<=246)key|=K(a.l<0)<<53;\n'
    return c(s,'    if(day<=6)key',extra+'    if(day<=6)key')
def nearV(z):
    b,u=z.split('+')
    n,m,s,g,l=causeV(b)
    return n,m,distinctionV(s,int(u)),g,l
if __name__=='__main__':
    for k in sys.argv[1:]:trialV(k,nearV)
~~~~~~

<a id="src-vntime-py"></a>
## vntime.py

[回到本节](README.md)

~~~~~~python
"""Earlier representative after the last change of operator.
Skip only if an already expanded source of the very same discrete key owns all
the one-sided rights. With an input lens, extend it TO EARLIER dates until the
epoch boundary, only for witnesses that can be replayed at an earlier date."""
import vernier
from vmotor import *
def ageV(s,start,method=1):
    # no support generation by a suppressed expansion
    c=chan.inject
    need(1<=start<185,'epoch')
    s=c(s,'    return liveMask.empty()||liveMask[stamp(x,y,q,a)]==unsigned(day);',
        '    return liveMask.empty()||liveMask[stamp(x,y,q,a)]>=unsigned(day);')
    s=c(s,'    unsigned n;readLens.read((char*)&n,4);',f'''    if(day>{start})return;
    for(int use=day;use<=(day=={start}?stopAt:day);++use){{
    unsigned n;readLens.read((char*)&n,4);''')
    s=c(s,'    for(unsigned u:k)liveMask.at(u)=day;',r'''    for(unsigned u:k)liveMask.at(u)=use;
    }''')
    # cache replacement never joins states observed at two dates
    block=r'''struct Tape{
    struct Entry {K id;int date;Sky cap;};
    vector<Entry> v;
    vector<unsigned> index;
    long long asks=0,left=0;
    int find(K k){
        unsigned mask=index.size()-1;
        unsigned i=Tank::mix(k)&mask;
        while(index[i]&&v[index[i]-1].id!=k)i=(i+1)&mask;
        return i;
    }
    bool settled(K k,const Sky&a){
        asks++;
        if(v.size()*3>=index.size()*2){
            index.assign(index.empty()?8192:index.size()*2,0);
            for(unsigned j=0;j<v.size();++j)index[find(v[j].id)]=j+1;
        }
        unsigned i=find(k);
        if(index[i]){
            Entry& e=v[index[i]-1];
            req(e.date<day&&e.id==k,"nonmonotone source");
            if(e.cap.covers(a)){left++;return true;}
            e.cap=a;e.date=day;
        }else{
            index[i]=v.size()+1;v.push_back(Entry{k,day,a});
        }
        return false;
    }
};
Tape seen;
'''
    s=c(s,'void drive(){',block+'void drive(){')
    s=c(s,'        auto &z=src->z[i];K k=z.id;',f'''        auto &z=src->z[i];K k=z.id;
        if(day>={start}&&seen.settled(k,z.a))continue;''')
    s=c(s,'        cout<<day<<',r'''        if(day==stopAt)cerr<<"CACHE "<<seen.asks<<" "<<seen.left<<" "<<seen.v.size()<<endl;
        trans[4]=seen.left;
        cout<<day<<''')
    return s
def armV(s):
    # priceH filters are also necessary if return is granted. Cover first
    # exposure to a different rectangle at late dates.
    return chan.inject(s,'    trans[2]++;',r'''    if(day>=67&&x>=302){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
    }
    trans[2]++;''')
def aptV(z):
    v,t=z.split('~')
    if v.startswith(('all','attack','wall','reset')):
        n,m,s,g,l=iceV(v)
        first=70
    else:
        n,m,s,g,l=wingV(v)
        if n>=68:s=armV(s)
        first=max(39,70-int(v.split('.')[2]))
    if int(t):s=ageV(s,first)
    return n,m,s,g,l
if __name__=='__main__':
    for k in sys.argv[1:]:
        need(not k.split(':')[0].endswith('b'),'no reverse')
        trialV(k,aptV)
~~~~~~

<a id="src-vpair-py"></a>
## vpair.py

[回到本节](README.md)

~~~~~~python
"""An observational counterexample at full subpixel equality. Not a price."""
import vernier
from vernier import *
from harp_live import rawH
def speakersV():
    seed=read(h.HARP/'movies'/'aligned.json')
    b=g.sim.expand(seed['path'])
    prefix=g.sim.expand(g.join(g.ROW))[:seed['start']]
    need(len(prefix)==read(h.m.game('11'))['frame']-read(g.START)['frame'],'splice')
    ear,late=[b[:t+3]for t in (111,113)]
    need(late==ear+['R,G']*2,'not a second start')
    motif=['5,R,G','5,U,X','1,L,J']
    post=g.sim.expand(motif)
    probes=[p+s for s in ([],post)for p in (ear,late)]
    jobs=[dict(inputs=g.sim.compress(prefix+w),player=True,time=True,stop_on_room=False)for w in probes]
    full=g.runs(jobs);short=[dict(inputs=g.sim.compress(w),player=True,time=True,track=['ZipMover'])for w in probes]
    snaps=list(h.m.bat('11',short));res=[]
    for i,(r,z)in enumerate(zip(full,snaps,strict=True)):
        t=[111,113,119,121][i]
        need(r['time']==(2298+t)*170000 and z['time']==t*170000 and r['room']=='11'and
            r['stop']==z['stop']=='done'and r['frames'][len(prefix):]==z['frames'],'genuine')
        pos=r['frames'][-1][1:]
        p=z['player']
        keys=['Position','Dashes','Stamina','Speed','Facing','climbNoMoveTimer','currentLiftSpeed','lastLiftSpeed','liftSpeedTimer']
        keys=[x for x in keys if x in p]
        block=next(w for w in z['tracked'].values()if w[0][1]==3736)
        res.append(dict(t=t,body=pos,card={k:p[k]for k in keys},car=block[-1][1:]))
    a,b1,u,v=res
    need(a['body']==b1['body'] and a['car']==b1['car'] and a['card']['Stamina']==b1['card']['Stamina']==27.5 and
         a['card']['climbNoMoveTimer']!=b1['card']['climbNoMoveTimer'],'controls')
    need(u['body'][3]==-160 and -187<v['body'][3]<-186 and v['body'][2]==u['body'][2]==-170,'cone')
    wire=[rawH(z['player'])for z in snaps[:2]]
    need(wire[0]==wire[1]and len(wire[0])==38,'observable')
    return dict(interfaces=wire,path=seed['path'],cut=[len(ear),len(late)],motif=motif,samples=res)
if __name__=='__main__':print([s['body']for s in speakersV()['samples']])
~~~~~~

<a id="src-vpass-py"></a>
## vpass.py

[回到本节](README.md)

~~~~~~python
"""Separable forward audit: a pressure is either a frozen parent data block
or an independently registered exact output, never a trial seed."""
import vernier
from vbell import *
from vbank import *
from vlate import lastV
from vslat import tableV
from vaxis import swingV
from vpower import orderV, angleV
from vpurse import restrictV,purseV
from vdepart import spigotV,awayV
import gzip,collections
def moveV(f,**k):
    return FunctionType(f.__code__,dict(f.__globals__,QA=VC,VP=VT,**k),f.__name__,f.__defaults__,f.__closure__)
judgeV=moveV(qm.auditR,readMaskQ=moveV(qm.readMaskQ))
queuesV={'ordered':'all.67.67.134.1'}
coldV={'root':'all.138.64.4','reach':'all.138.64.20','flank':'all.138.65.12','slot':'all.138.64.55',
        'lift':'all.138.65.231'}
guideV={'root':'boreb','reach':'slopeb','flank':'timeb','slot':'rangeb','lift':'wakeb'}
prevV={'reach':'root','flank':'reach','slot':'flank','lift':'slot'}
sumsV={'rebate':'reset.112.64.4~1'}
freeV={'newborn':'29.64.4.30000'}
boatsV={'early':'ordered.53.57.138.64.20~1','again':'XB.53.83.112.64.4~0'}
boatsV['late']='XA.68.109.138.64.4~1'
platesV={'tablet':'all.138.65.23!5'}
guideV['tablet']='chipb'
prevV['tablet']='lift'
platesV['minute']='all.138.65.151!13'
guideV['minute']='time2b'
prevV['minute']='tablet'
archV={'arc':'all.138.65.23!5+63','joist':'all.138.65.7!13+2367'}
guideV.update({'arc':'frameb','joist':'frame2b'})
prevV.update({'arc':'minute','joist':'arc'})
arrowsV={'slope':'all.138.65.23!5+63^3'}
guideV.update({'slope':'rayb','port':'flatb'})
prevV.update({'slope':'joist'})
boatsV['port']='ordered.58.67.138.64.4~0'
powerV={'cam':'ordered.58.67.138.64.20~0!5%9'}
guideV['cam']='flyb';prevV['cam']='port'
sumsV['unfolded']='reset.112.64.4~0'
narrowV={'apex':'all.138.65.7!5+63^2@334'}
guideV['apex']='peakb';prevV['apex']='slope'
bankV={}
glideV={'bound':'all.138.65.23!5+63^2@334~0$5'}
guideV['bound']='springb';prevV['bound']='apex'
powerV['last']='ordered.61.67.138.64.20~0!5%9'
prevV['last']='cam'
resistV={'peg':'all.138.65.23!5+63^2@334~0$5/253','attic':'all.138.65.7!13+2367^3@334~2$53/253'}
guideV['peg']='peg0b';prevV.update({'peg':'bound','attic':'peg'})
powerV['rare']='ordered.58.60.138.65.23~0!5%73'
prevV['rare']='cam'
deskV=[(resistV,awayV),(glideV,spigotV),(bankV,purseV),(narrowV,restrictV),(powerV,orderV),(arrowsV,angleV),(archV,swingV),(platesV,tableV),(queuesV,bellV),(coldV,iceV),(freeV,lastV),(boatsV,keepV),(sumsV,aptV)]
bookV={k:v for a,_ in deskV for k,v in a.items()}
def issuerV(name,folder):
    dest=VC/(name+'.arm.gz')
    def setup(d,act):
        if act!='read':return {'loc':str(d)}
        return {}
    def check(owner,d,s,act):
        record=act=='mark'
        if record:
            have=h.sortedArm((d/'grid.arm').read_bytes())
            want=h.sortedArm((VT/(folder+'.arm')).read_bytes())
            need(have==want,'same expanded pressure')
            q=gzip.compress(have,compresslevel=4,mtime=0)
            qm.depositH(dest,q,not dest.exists())
        w=gzip.decompress(dest.read_bytes())
        if act!='read':need(h.sortedArm((d/'grid.arm').read_bytes())==w,'sale rows')
        count=collections.Counter(t for t,*extra in h.formH.iter_unpack(w))
        allrows=qm.stripH(owner,s)
        need(all(y[18]==count.get(y[0],0)for y in allrows)and sum(count.values())==len(w)//60,'pressure bank')
        return dict(wire=[len(w),qm.digestH(w),sh(dest)],schedule=[[t,count[t]]for t in sorted(count)])
    return lambda d,a:{},check
def takerV(owner,v):
    q,lo,hi,*_=v.split('.');l,a=int(lo),int(hi)
    def post(d,act):
        if q in ('XA','XB'):
            w=pressureV(q);file=OLDH/(q+'.gz')
            bill=read(OLDH/(q+'.entry.json'))['using'][q]
        else:
            file=VC/(q+'.arm.gz')
            w=gzip.decompress(file.read_bytes())
            bill=read(VC/(q+'.entry.json'))['extra']['wire']
        need(bill==[len(w),qm.digestH(w),sh(file)],'true motor offer')
        (d/'grid.arm').write_bytes(w)
        return dict(owner=q,bill=bill,window=[l,a],seeds=sum(l<=t<=a for t,*fields in h.formH.iter_unpack(w)))
    def check(k,d,s,act):
        n=int(s.splitlines()[0].split()[1])
        need(n>0 and n==sum(l<=t<=a for t,*fields in h.formH.iter_unpack((d/'grid.arm').read_bytes())),'post')
        return {}
    return post,check
def specV(k):
    for qs,f in deskV:
        if k not in qs:continue
        v=qs[k];n,m,s,g,ex=f(v)
        if qs is queuesV:extra=issuerV(k,{'ordered':'bellB'}[k])
        elif qs is boatsV or qs is powerV:extra=takerV(k,v)
        else:extra=()
        if k in guideV:need('settled(K'not in s,'not claiming mask across discount')
        return (n,m,qm.redH(s),g,guideV.get(k),prevV.get(k),*extra)
    raise ValueError(k)
def sweepV(act,names):
    return {k:judgeV(k,act,specV,seconds=565)for k in names}
if __name__=='__main__':
    need(len(sys.argv)>=3,'mode & tags')
    sweepV(sys.argv[1],sys.argv[2:])
~~~~~~

<a id="src-vpower-py"></a>
## vpower.py

[回到本节](README.md)

~~~~~~python
"""Specialisation at the credit window after the east car vote.
A spiked top which did not move cannot be collected as a stationary floor."""
import vernier
from vrefund import *
from vnear import *
def orderV(w):
    b,x=w.split('%')
    n,m,s,g,l=causeV(b)
    v=int(x)
    c=chan.inject
    if v&1:s=c(s,'t.poison&&!(x>=325&&y==crest)','t.poison&&!(x>=325&&y==crest&&former!=crest)')
    if v&4:s=distinctionV(s,2)
    if v&8:
        i=s.index('    auto &t=at(x,y);',s.index('void bank(int x'))
        j=s.index('    if(b.refund)b.reverse(',i)
        loc=s[i:j]
        s=s[:i]+loc[loc.index('    b.span'):]+loc[:loc.index('    b.span')]+s[j:]
        need(not (m&2)and not int(b.split('!')[1])&128,'sign')
        s=returnV(s,0)
    if v&16:s=lensV(s,128)
    if v&32:s=handV(s,33)
    if v&64:s=lensV(s,4)
    if v&128:s=lensV(s,1024)
    if v&256:s=lensV(s,256)
    if v&512:s=handV(s,512)
    if v&1024:s=lensV(s,8)
    need(not (v&2 or v>=2048),'unimplemented')
    return n,m,s,g,l
if __name__=='__main__':
    for q in sys.argv[1:]:trialV(q,orderV)
~~~~~~

<a id="src-vpurse-py"></a>
## vpurse.py

[回到本节](README.md)

~~~~~~python
"""Count only a guaranteed debit. Credit is an upper bound in units of
27.5 and covers refusals, over-refunds, and exhaustion behind a grip."""
import vernier
from vresolve import *
def unitsV(s,b):
    c=chan.inject
    s=c(s,'eta,pad[13];','eta,units,pad[12];')
    s=c(s,'    if(b.refund){\n        Sky m=b;m.refund=0;',r'''    if(b.refund){
        Sky m=b;m.refund=0;
        m.units++;
        req(m.units<=150,"refill");''')
    s=c(s,'        a.vx(0);a.vy(105*YS);a.jump=12;',r'''        a.vx(0);a.vy(105*YS);a.jump=12;a.units=4;''')
    s=c(s,'            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;',r'''            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;a.units=4;''')
    s=c(s,'Sky b=a;b.vx(0);b.vy(185*YS);b.nojump();','Sky b=a;b.units=4;b.vx(0);b.vy(185*YS);b.nojump();')
    s=c(s,'        after(x,y,a,0,true);',r'''        after(x,y,a,0);
        if(!a.ground&&a.units)a.units--;
        after(x,y,a,0,true);''')
    for v in ('b','active'):
        a=f'z={v};z.i1=shortWall;'
        need(s.count(a)==2,'grips')
        s=s.replace(a,a+'if(!a.ground){if(!z.units)continue;z.units--;}')
    if b&1:s=c(s,'    if(a.d>=0&&a.leg){','    if(a.d>=0&&a.leg&&(a.units||a.refund)){')
    if b&2:s=c(s,'    if(day<=6)key','    if(y<=171)key|=K(min(3,int(a.units)))<<59;\n    if(day<=6)key')
    if b&4:s=c(s,'    if(day<=6)key','    if(y<=171)key|=K(a.units>0)<<53;\n    if(day<=6)key')
    return s
def purseV(w):
    x,b=w.split('~')
    n,m,s,g,l=restrictV(x)
    return n,m,unitsV(s,int(b)),g,l
if __name__=='__main__':
    for w in sys.argv[1:]:trialV(w,purseV)
~~~~~~

<a id="src-vrefund-py"></a>
## vrefund.py

[回到本节](README.md)

~~~~~~python
"""One refund, after a neutral climbjump toward a particular wall. Keep its direction."""
import vernier
from vaxis import *
def returnV(s,opts=0):
    c=chan.inject
    s=c(s,'    if(day<=6)key','    key|=K(a.refund>>4)<<32;\n    if(day<=6)key')
    s=c(s,'req(b.a.mark==a.mark','req((b.a.refund>>4)==(a.refund>>4)&&a.refund%16<=12,"orientation");\n                req(b.a.mark==a.mark')
    need(s.count('z.refund=12;')==2,'neutral')
    s=s.replace('z.refund=12;','z.refund=12+(k?16:32);')
    block=r'''    if(b.refund){
        Sky m=b;m.refund=0;
        if(b.refund<16)m.fresh(130*XS);
        else m.vx((b.refund<32?-130:130)*XS);
        honour(x,y,q,m);
        b.refund=(b.refund&15)==1?0:b.refund-1;
    }
    honour(x,y,q,b);
}
void honour(int x,int y,int q,Sky b){
    auto &t=at(x,y);
'''
    s=c(s,'void bank(int x,int y,int q,Sky b){','void honour(int,int,int,Sky);\nvoid bank(int x,int y,int q,Sky b){')
    s=c(s,'    if(b.refund)b.reverse(130*XS);\n    b.refund=dec(b.refund);\n',block)
    s=c(s,'    auto &t=at(x,y);\n    if(b.refund){','    if(b.refund){')
    ink=''
    if opts&1:ink+='    if(y<133) key|=K(a.refund!=0)<<53;\n'
    if opts&2:ink+='    if(y<=116) key|=K(min(31,max(0,int(max(a.l,a.wl[0]))-1180)/70))<<42;\n'
    if opts&4:ink+='    if(y>=105&&y<=220)key|=K(a.jump)<<54;\n'
    if opts&8:ink+='    if(y<=115)key|=K(a.ay>=1800)<<47;\n'
    return c(s,'    if(day<=6)key',ink+'    if(day<=6)key')
def angleV(z):
    w,o=z.split('^')
    n,m,s,g,l=swingV(w)
    need(not(m&2)and not(int(w.split('!')[1].split('+')[0])&64)and not(int(w.split('+')[1])&64),'refund key')
    return n,m,returnV(s,int(o)),g,l
if __name__=='__main__':
    for k in sys.argv[1:]:trialV(k,angleV)
~~~~~~

<a id="src-vresolve-py"></a>
## vresolve.py

[回到本节](README.md)

~~~~~~python
"""At the recharge, an arrival at the correct integer foot is not
enough. Keep the cost of ceasing to rise and the remaining wall credit."""
import vernier
from vrefund import *
def bandsV(s,n):
    a=''
    if n&1:a+='    if(y<=122&&x>=58)key|=K(min(15,int(a.jump)))<<42;\n'
    if n&2:a+='    if(y<=122)key|=K(a.ay<1800)<<47;\n'
    if n&4:a+='    if(y<=122)key|=K(a.by<1800)<<53;\n'
    if n&8:a+='    if(y<=119)key|=K((a.wl[0]>0)+(a.wl[1]>0)+(a.wl[2]>0)+(a.wl[3]>0))<<54;\n'
    if n&16:a+='    if(y<=118&&x>=154)key|=K(min(7,max(0,(int(a.u)+223)/450)))<<34;\n'
    if n&32:a+='    if(y<=118&&x>=154)key|=K(a.d<0?min(7,max(1,(221-int(a.d))/450)):0)<<54;\n'
    if n&64:a+='    if(y<=118&&x>=154&&x<=250)key|=K((a.d<-2400)+(a.d<0)+(a.u<=0)*4)<<34;\n'
    if n&128:a+='    if(y<=118&&q<=C)key|=K(min(3,int(a.clk)/4))<<59;\n'
    if n&256:a+='    if(y<=118&&x<=172)key|=K(min(15,max(0,int(a.l)-1150)/72))<<34;\n'
    if n&512:a+='    if(y<=118)key|=K(min(7,int(a.ay)/451))<<54;\n'
    if n&1024:a+='    if(y<=148&&x>=156)key|=K(min(3,max(int(a.l),0)/391))<<59;\n'
    if n&2048:a+='    if(y<=158&&x>=111)key|=K(min(3,max(int(a.wl[0]),0)/384))<<59;\n'
    if n&4096:a+='    if(y<=114)key|=K(min(3,int(a.ax)/901))<<59;\n'
    if n&8192:a+='    if(y<=118&&x<=175&&q<=C)key|=K(a.clk)<<38;\n'
    return chan.inject(s,'    if(day<=6)key',a+'    if(day<=6)key')
def restrictV(t):
    s,p=t.split('@')
    n,m,w,g,l=angleV(s)
    return n,m,bandsV(w,int(p)),g,l
if __name__=='__main__':
    for k in sys.argv[1:]:trialV(k,restrictV)
~~~~~~

<a id="src-vscope-py"></a>
## vscope.py

[回到本节](README.md)

~~~~~~python
"""Trace probes are non-authoritative, component-wise joins do not
give an input replay. Store a shadow only on the short western slab."""
import vernier
from vaxis import *
def showV(s):
    c=chan.inject
    s=c(s,'void record(){',r'''using Trace = array<int16_t,10>;
vector<vector<Trace>> clip;
void record(){
    clip.emplace_back();
    if(day>23){
        clip.back().reserve(src->z.size());
        for(auto &z:src->z){
            auto a=z.a;
            clip.back().push_back(Trace{a.r,a.l,a.u,a.d,a.wl[0],a.ax,a.ay,int16_t(a.jump+16*a.high),int16_t(a.half+16*a.refund),int16_t(a.kick+256*(a.leg+2*a.i1))});
        }
    }''')
    s=c(s,'        j=i>>32;',r'''        if(!clip[k].empty()){
            auto a=clip[k][j];
            cout<<"p "<<k;
            for(int x:a)cout<<' '<<x;
            cout<<endl;
        }
        j=i>>32;''')
    return s
def probeV(q):
    a,b,c,d,f=swingV(q)
    return a,b,showV(c),d,f
if __name__=='__main__':
    for t in sys.argv[1:]:trialV(t,probeV)
~~~~~~

<a id="src-vsealprice-py"></a>
## vsealprice.py

[回到本节](README.md)

~~~~~~python
from vtariff import *
from vgeom import reachV
def ledgerV(stop,write=False):
    b=ticketV(stop);h=b['bill'];q=h['lower'];w=h['west']
    extra=stop-128;door=stop+41
    s=(VE/'Pricing.lean').read_text(encoding='utf8')
    s=chan.inject(s,'-- RECORDS','def terms : List Item := ['+',\n'.join(str(tuple(x))for x in reachV())+']')
    bound=stop+1
    s+=f"""
theorem bounce {{a b : Int}} (x : a ≤ 3600) (j : b+3600 ≤ a+2) :
    b ≤ 2 := by omega
theorem debit {{s k : Int}} (up : s ≤ 275*k) (enough : 0 < s) :
    1 ≤ k ∧ s-275 ≤ 275*(k-1) := by omega
theorem refund {{s k : Int}} (up : s ≤ 275*k) :
    s+275 ≤ 275*(k+1) := by omega
theorem reloadTail {{r w : Nat}} (k : 84 ≤ r) (e : 30 ≤ w) :
    {bound} ≤ 26+r+w := by omega
theorem lateTail {{r w : Nat}} (k : 110 ≤ r) (e : 30 ≤ w) :
    {bound} ≤ r+w := by omega
theorem paidMotion {{r w : Nat}} (k : 53 ≤ r)
    (a : r ≤ 57 → 86 ≤ w)
    (b : 58 ≤ r → r ≤ 60 → 81 ≤ w)
    (c : 61 ≤ r → r ≤ 67 → 78 ≤ w)
    (d : 68 ≤ r → r ≤ 109 → 71 ≤ w)
    (e : 110 ≤ r → 30 ≤ w) :
    {bound} ≤ r+w := by omega
theorem reset {{r w : Nat}} (k : 53 ≤ r)
    (a : r < 84 → 60 ≤ w)
    (b : 84 ≤ r → 30 ≤ w) :
    {bound} ≤ 26+r+w := by omega
theorem retreat {{a b : Nat}} (c : 31 ≤ b) (d : a < 28 → 86 ≤ b) :
    {bound} ≤ a+80+b := by omega
theorem detours : {bound} ≤ 111+31 ∧ {bound} ≤ 26+113 ∧
    {bound}+40={door} := by decide
def arm0 : List Nat := {b['arms'][0]}
def arm1 : List Nat := {b['arms'][1]}
theorem everyEast : arm0.all (fun a => decide ({q-1679} ≤ a)) = true := by decide +kernel
theorem everyWest : arm1.all (fun a => decide (968 ≤ a)) = true := by decide +kernel
theorem price {{i j a : Nat}} (first : 1679 ≤ i)
    (ticket : a ∈ arm0 ∨ a ∈ arm1) (covers : a ≤ j) : {q} ≤ i+j := by
  rcases ticket with h|h
  · have h1 : {q-1679} ≤ a := of_decide_eq_true (List.all_eq_true.mp everyEast a h)
    omega
  · have h1 : 968 ≤ a := of_decide_eq_true (List.all_eq_true.mp everyWest a h)
    omega
theorem side {{i j a : Nat}} (first : 1679 ≤ i)
    (ticket : a ∈ arm1) (covers : a ≤ j) : {w} ≤ i+j := by
  have h1 : 968 ≤ a := of_decide_eq_true (List.all_eq_true.mp everyWest a ticket)
  omega
theorem units : 413+{door}+297+47={q-1679} ∧ 2887-{q}={h['gap']} ∧
    17*{q}={h['ms']} ∧ 17*{w}={h['westMs']} := by decide +kernel
"""
    p=VE/'Priced.lean'
    if write:p.write_bytes(s.encode())
    need(p.read_bytes()==s.encode(),'source')
    return chan.panes.proofs(write,VE,'Priced.lean','Vernier')
if __name__=='__main__':print(len(ledgerV(int(sys.argv[1]),'write'in sys.argv)))
~~~~~~

<a id="src-vslat-py"></a>
## vslat.py

[回到本节](README.md)

~~~~~~python
"""Plate disappearance requires a personal triggering prefix, not
just the earliest calendar date of a different visitor."""
import vernier
from vbank import *
def chipV(s,opts=0):
    c=chan.inject
    if 'uint8_t heat,fuel'not in s:
        s=c(s,'    void vx(int n)','    uint8_t heat,fuel,eta,pad[13];\n    void vx(int n)')
        s=c(s,'struct Triple{__m128i a,b,c;};','struct Triple{__m128i a,b,c,d;};')
        s=c(s,'_mm_max_epu8(v.c,w.c)}','_mm_max_epu8(v.c,w.c),_mm_max_epu8(v.d,w.d)}')
        s=c(s,'sizeof(Sky)==48','sizeof(Sky)==64')
        s=c(s,'sizeof(Spot)==64','sizeof(Spot)==80')
        s=s.replace('array<uint64_t,6>','array<uint64_t,8>')
    else:
        s=c(s,'uint8_t heat,fuel,extraJump,stub[13];','uint8_t heat,fuel,extraJump,eta,stub[12];')
    s=c(s,'    if(!permitted(x,y,q,a))return;',r'''    if(a.eta&&a.eta<60)a.eta++;
    if(y==80&&x>244&&x<292)a.eta=max(int(a.eta),50);
    if((x==244||x==292)&&y>=80&&y<=100)a.eta=max(int(a.eta),3);
    if(!permitted(x,y,q,a))return;''')
    s=c(s,'>=70 && !(z.a.kick&128)', '>=70 && !(z.a.kick&128)&&z.a.eta>=60')
    if opts&1:s=c(s,'    if(!permitted(x,y,q,a))return;', '''    key=address(x,y,q,a,0);
    if(!permitted(x,y,q,a))return;''')
    if opts&1:s=c(s,'    if(day<=6)key|=K(inlet)<<63;','    key|=K(a.eta>=50)<<52;\n    if(day<=6)key|=K(inlet)<<63;')
    return s
def lensV(s,tune):
    ink=''
    if tune&2:ink+='    if(y>=100&&y<=244)key|=K(min(15,int(a.kick&127)))<<38;\n'
    if tune&4:ink+='    if(y<=116&&q<=C)key|=K(min(5,int(a.clk)/2))<<54;\n'
    if tune&8:ink+='    if(y<=144&&q<=C)key|=K(min(15,int(a.jump)))<<42;\n'
    if tune&16:ink+='    if(y>144&&q<=C)key|=K(min(15,int(a.jump)))<<42;\n'
    if tune&32:ink+='    if(y<=130)key|=K(min(7,max(0,int(a.l))/132))<<34;\n'
    if tune&64:ink+='    if(y<=128)key|=K((a.wl[0]>0)+2*(a.wr[0]>0))<<32;\n'
    if tune&128:ink+='    if(y<=95&&x<198)key|=K(min(31,max(0,int(a.l)-1220)/71))<<42;\n'
    if tune&256:ink+='    if(y<=116)key|=K(a.i1+2*a.leg)<<59;\n'
    if tune&512:ink+='    if(y<=108&&q<=C)key|=K(a.refund>0)<<53;\n'
    if tune&1024:ink+='    if(y<=106&&x>=178)key|=K(min(15,max(0,int(a.l)-1400)/97))<<42;\n'
    if tune&2048:ink+='    if(y<=105)key|=K(a.half)<<38;\n'
    return chan.inject(s,'    if(day<=6)key',ink+'    if(day<=6)key')
def tableV(z):
    w,b=z.split('!');b=int(b)
    n,m,s,g,ex=iceV(w)
    if b&1:s=chipV(s,b)
    if b&4096:s=chipV(s,0)
    return n,m,lensV(s,b),g,ex
if __name__=='__main__':
    for k in sys.argv[1:]:trialV(k,tableV)
~~~~~~

<a id="src-vspigot-py"></a>
## vspigot.py

[回到本节](README.md)

~~~~~~python
"""Where the spring sets speed, the original MoveV carries its input residual.
Integer foot offsets ±1 require a clipped credit in the opposite direction."""
import vernier
from vpurse import *
def releaseV(s,b=0):
    c=chan.inject
    old='        for(int t=233;t<=235;t++)settle(x,t,N,b);'
    s=c(s,old,r'''        for(int t=233;t<=235;t++){
            Sky m=b;
            m.ay=cl(Q,a.ay+Q*(t-234)+2);
            m.by=cl(Q,a.by-Q*(t-234)+2);
            if(m.ay>=0&&m.by>=0)settle(x,t,N,m);
        }
        if(y<=240){
            if(a.u<=0||q==F)return;
            a.d=cl(a.d,0);
        }''')
    ink=''
    if b&1:ink+=r'''    if(y>=167)key|=K(a.kick&127)<<38;
'''
    if b&2:ink+=r'''    if(y>=170)key|=K(min(int(a.ay)/901,3)+4*min(int(a.by)/901,3))<<54;
'''
    if b&4:ink+=r'''    if(y>=175&&q<=C)key|=K(min(3,int(a.clk)/4))<<59;
'''
    if b&8:ink+=r'''    if(y>145&&y<=230)key|=K(min(7,max(0,int(a.l))/110))<<34;
'''
    if b&16:ink+=r'''    if(y>=124&&y<=210)key|=K(a.d>=0)<<46;
'''
    if b&32:ink+=r'''    if(y>=120&&y<235)key|=K(int(a.ay>=1800))<<47;
'''
    if b&64:ink+=r'''    if(y<=120&&x>=151)key|=K((a.d>=0)+(a.u>0)*2)<<59;
'''
    if b&128:ink+=r'''    if(y<=140)key|=K(min(7,max(0,int(a.l)-900)/100))<<54;
'''
    return c(s,'    if(day<=6)key',ink+'    if(day<=6)key')
def spigotV(z):
    u,b=z.split('$')
    n,m,s,g,l=purseV(u)
    return n,m,releaseV(s,int(b)),g,l
if __name__=='__main__':
    for k in sys.argv[1:]:trialV(k,spigotV)
~~~~~~

<a id="src-vtariff-py"></a>
## vtariff.py

[回到本节](README.md)

~~~~~~python
from vernier import *
def ticketV(stop=138):
    old=oldV()
    b=old['bill'];arms=old['arms'];margin=stop+1-129
    need(b['lower']==2605 and b['first9']==1679 and b['after9']==[926,968]
         and arms==[[926,939,1044,1088,1050,1229,1032],[971,1007,1112,1024,986,1165,968]],'ledger')
    need(128<=stop<=138 and cert('harp11')['loops']==[129,166,142] and cert('harp11')['door']==169,'11')
    # Charge a fresh visit after two transitions, or an already long first visit.
    rewind=[80+28+31,80+86,3*37+31]
    need(min(rewind)==139 and 28<51,'room loop')
    # As in Harp, the first and fourth classes buy an ordinary east visit.
    # No charge is increased on any of the wider late-visit or flight cases.
    fresh=[[x+(i in (0,3))*margin for i,x in enumerate(a)]for a in arms]
    mn=[min(x)for x in fresh]
    lo,x=[b['first9']+w for w in mn]
    need([mn,lo,x]==[[926+margin,968],2605+margin,2647],'bill')
    sheet=dict(b,after9=mn,lower=lo,ms=17*lo,west=x,westMs=17*x,gap=2887-lo)
    need(old['official'][7]==['11','12',169,186,17],'handoff')
    rows=[[i,j,v+(i=='11')*margin,s,q-(i=='11')*margin]for i,j,v,s,q in old['official']]
    need([sum(r[i]for r in rows) for i in (2,3,4)]==[lo,2887,2887-lo],'sum')
    file=ROOT/'fork1/race_resume/result.json';wire=read(file)
    need(old['recorded']==sh(file) and all(wire[k]for k in ('completed','valid','recorded_from_start'))and
         [wire[k]for k in ('map','side','slot','native_ticks_100ns','paid_game_ticks')]==
         ['Celeste/1-ForsakenCity','A',14,490790000,2887],'unchanged record')
    return dict(arms=fresh,prior=b,bill=sheet,official=rows,rewind=rewind,recorded=sh(file),gameAdvanced=False)
if __name__=='__main__':print(ticketV()['bill'])
~~~~~~
