# alcove9 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Alcove.lean](Alcove.lean) · [CheckOne.lean](CheckOne.lean)

- [Arch.lean](#src-arch-lean)
- [arch9.py](#src-arch9-py)
- [control.py](#src-control-py)
- [ledger.py](#src-ledger-py)
- [portal.py](#src-portal-py)
- [verify_alcove.py](#src-verify-alcove-py)

<a id="src-arch-lean"></a>
## Arch.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 240000000
set_option maxRecDepth 8192
namespace Alcove
abbrev Page (α : Type) := List (List α)
abbrev Layer := Page Nat
abbrev Link := Nat × Nat × Nat
abbrev Graph := Page (List Link)
def get {α : Type} (r : Page α) (k : Nat) (d : α) :=
  ((r.getD (k/16) []).getD (k%16) d)
def cell (r : Layer) (k : Nat) := get r k 0
def roads (g : Graph) (k : Nat) := get g k []

def gift (h m v : Nat) := if m ≤ h then v else 0
def push (h : Nat) := max h (gift h 2118000 2121000)
def pay (h : Nat) : List Nat → Nat
 | [] => 2041000
 | s::ss => max (gift h s (min h (s+1000))) (pay h ss)
def bank (z h : Nat) := if z=0 then push h else h
def seats (z : Nat) : List Nat :=
  if z=0 then [2040000,2088000,2112000,2120000,2126000]
  else if z=1 then [2088000,2128000] else [2104000,2160000]
def fund (z b h : Nat) :=
  if b = 0 then h else pay (if b = 2 then min h 2126000 else h) (seats z)
def slat (h : Nat) (y : Bool) : List Nat → Nat
 | [] => h
 | s::ss =>
   let d := gift h (s-16000) (min (s+1000) (h+1000))
   let a := if y then gift h (s-6000) (min (s+1000) (h+7000)) else 0
   max (max d a) (slat h y ss)
def planks (z : Nat) : List Nat :=
  if z=0 then [2040000,2088000]
  else if z=1 then [2088000,2128000] else [2104000,2160000]
def signal (p : Nat) := p == 2 || p == 4 || p == 5
def pre (z p h : Nat) := slat (bank z h) (signal p) (planks z)
def shelf (h : Nat) : List Nat → Nat
 | [] => h
 | s::ss => max (gift h (s-4000) (min (s+1000) (h+4001))) (shelf h ss)
def rise (p h : Nat) :=
  if p = 5 then shelf h [2040000,2048000,2072000,2088000,2104000,2112000,2120000,
    2128000,2136000,2144000,2176000]
  else h + (if p = 1 then 0 else if p = 2 ∨ p = 3 then 4001 else 3000)
def pillar (z w h : Nat) :=
  if (z==1)==(w==1) || h>=2128000 then h else min h 2088000
def wall (t p h : Nat) :=
  if (t==2 && p==2) || (t != 0 && p==3) then min h 2059000 else h
def bound (t i : Nat) (e : Link) (h : Nat) :=
  let z := i%3
  let w := e.1%3
  let p := e.2.2
  wall t p (bank w (pillar z w (rise p (pre z p (fund z e.2.1 (bank z h))))))

theorem both {a b c d : Nat} (u : a ≤ b) (v : c ≤ d) : max a c ≤ max b d := by omega
theorem gifts {a b c d : Nat} (m : Nat) (u : a ≤ b) (v : c ≤ d) :
    gift a m c ≤ gift b m d := by
  unfold gift; split <;> split <;> omega
theorem pushes {x y : Nat} (a : x ≤ y) : push x ≤ push y :=
  both a (gifts _ a (Nat.le_refl _))
theorem fees {x y : Nat} (a : x ≤ y) (l : List Nat) : pay x l ≤ pay y l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons h hs ih => rw [pay,pay]; exact both (gifts _ a (by omega)) ih
theorem funds {x y : Nat} (a : x ≤ y) (z b : Nat) : fund z b x ≤ fund z b y := by
  unfold fund; split
  · exact a
  · apply fees; split <;> omega
theorem slats {x y : Nat} (a : x ≤ y) (b : Bool) (l : List Nat) :
    slat x b l ≤ slat y b l := by
  induction l with
  | nil => exact a
  | cons h hs ih =>
    rw [slat,slat]
    apply both _ ih
    apply both (gifts _ a (by omega))
    split
    · exact gifts _ a (by omega)
    · exact Nat.le_refl _
theorem banks {x y : Nat} (a : x ≤ y) (z : Nat) : bank z x ≤ bank z y := by
  unfold bank; split
  · exact pushes a
  · exact a
theorem shelves {x y : Nat} (a : x ≤ y) (l : List Nat) : shelf x l ≤ shelf y l := by
  induction l with
  | nil => exact a
  | cons h hs ih => rw [shelf,shelf]; exact both (gifts _ a (by omega)) ih
theorem rises {x y : Nat} (a : x ≤ y) (p : Nat) : rise p x ≤ rise p y := by
  unfold rise; split
  · exact shelves a _
  · exact Nat.add_le_add_right a _
theorem pillars {x y : Nat} (a : x ≤ y) (z w : Nat) : pillar z w x ≤ pillar z w y := by
  unfold pillar; by_cases b : (z==1)==(w==1)
  · simp [b, a]
  · simp [b]; split <;> split <;> omega
theorem walls {x y : Nat} (a : x ≤ y) (t p : Nat) : wall t p x ≤ wall t p y := by
  unfold wall; split <;> omega
theorem mono {x y : Nat} (a : x ≤ y) (t i : Nat) (e : Link) : bound t i e x ≤ bound t i e y := by
  unfold bound pre
  exact walls (banks (pillars (rises (slats (banks (funds (banks a _) _ _) _) _ _) _) _ _) _) _ _

inductive Can (g : Graph) : Nat → Nat → Nat → Nat → Prop where
 | done {t k h} : 2187000 ≤ h → Can g t 0 k h
 | act {n i h t u} {j : Link} : j ∈ roads g i → u ≤ bound t i j h →
     Can g (t-1) n j.1 u → Can g t (n+1) i h
def test (g : Graph) (t : Nat) (r s : Layer) : Bool :=
  (List.range 252).all fun i =>
    decide (cell r i ≤ 2187000) && (roads g i).all fun j =>
      decide (j.1 < 252 ∧ bound t i j (cell r i - 1) < cell s j.1)
def Need (g : Graph) (t n : Nat) (r : Layer) : Prop :=
  ∀ {k h m}, k < 252 → m ≤ n → Can g t m k h → cell r k ≤ h
def lastTest (r : Layer) : Bool :=
  (List.range 252).all fun i => decide (cell r i ≤ 2187000)
theorem base {g : Graph} {r : Layer} (b : lastTest r = true) : Need g 0 0 r := by
  intro k h m valid d p
  cases p with
  | done a => exact Nat.le_trans (of_decide_eq_true
       (List.all_eq_true.mp b k (List.mem_range.mpr valid))) a
  | act => omega
theorem payDay {g : Graph} {r s : Layer} {n t : Nat} (b : test g t r s = true)
    (ok : Need g (t-1) n s) : Need g t (n+1) r := by
  intro k h m valid d p
  have v := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp b k (List.mem_range.mpr valid))
  cases p with
  | done a => exact Nat.le_trans (of_decide_eq_true v.1) a
  | @act m _ _ _ u j mem q path =>
    have e := of_decide_eq_true (List.all_eq_true.mp v.2 j mem)
    have next := ok e.1 (by omega) path
    apply Nat.le_of_not_lt
    intro bad
    have hp : h ≤ cell r k - 1 := by omega
    exact Nat.not_le_of_lt e.2 (Nat.le_trans next (Nat.le_trans q (mono hp t k j)))

def excludes (r credit : Layer) : Bool :=
  (List.range 252).all fun i => decide (cell credit i < cell r i)
theorem price {g : Graph} {r c : Layer} {n m i h : Nat} (ok : Need g 2 n r)
    (b : excludes r c = true) (p : Can g 2 m i h) (id : i < 252) (a : h ≤ cell c i) :
    n < m := by
  have x := of_decide_eq_true (List.all_eq_true.mp b i (List.mem_range.mpr id))
  have := Nat.lt_of_le_of_lt a x
  exact Nat.lt_of_not_ge (fun d => Nat.not_le_of_lt this (ok id d p))

theorem reboot : min (51+26+9) (min (52+26+8) (min (26+35+29-2) (52+35+8))) = 86 := by decide
theorem east : min (86+80+178) (172+174) = 344 := by decide
theorem result : 1344 + min (344+319+47) (min (344+400) (166+582)) = 2054 := by decide
end Alcove
~~~~~~

<a id="src-arch9-py"></a>
## arch9.py

[回到本节](README.md)

~~~~~~python
"""Early side passage and 9b: zone-indexed backward barriers.
A western label is allowed to cover eastward coasting through the empty
interval. Select its extent non-causally for the whole pure vertical run."""
from pathlib import Path
import sys, functools
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'switch9'))
from toll9 import *
from pocket import GO,corner,push,start,arrows

A9=Path(__file__).resolve().parent
WIDTH=252
def slot(k,c,z):return (2*k+c)*3+z
def row(i):return i//6,i//3%2,i%3
BDS=((2040,2088),(2088,2128),(2104,2160))
PAYG=((2040,2088,2112,2120,2126),(2088,2128),(2104,2160))
@functools.lru_cache(None)
def step(z,target,b,p,h):
    if z==0:h=push(h)
    if b:
        if b==2:h=min(h,2126000)
        h=max([2041000]+[min(h,s*1000+1000)for s in PAYG[z]if h>=s*1000])
    if z==0:h=push(h)
    v=h
    for s in BDS[z]:
        if h>=s*1000-16000:v=max(v,min(s*1000+1000,h+1000))
        if p in(2,4,5)and h>=s*1000-6000:v=max(v,min(s*1000+1000,h+7000))
    y=corner(v) if p==5 else v+(3000,0,4001,4001,3000)[p]
    if (z==1)!=(target==1) and y<2128000:y=min(y,2088000)
    if target==0:y=push(y)
    return y
def capstone(t,p):
    return (t in(1,2)and p==3)or (t==1 and p==2)
def value(t,i,h,j,b,p):
    v=step(i%3,j%3,b,p,h)
    return min(v,2059000) if capstone(t,p)else v
def graph(road=True,head=True):
    g=[]
    for i in range(WIDTH):
        k,c,z=row(i)
        e=[]
        for a,d,b,p in arrows(k,c):
            bb=b+int(head and b and k in range(1,11))
            for w in range(3):
                if road and p in (2,3)and (z==0)!=(w==0):continue
                e.append((slot(a,d,w),bb,p))
        g.append(e)
    return g
def offers(q):
    out=[0]*WIDTH
    for (k,c,_),h in start(q).items():
        for z in range(3):out[slot(k,c,z)]=h
    return out
def forward(g,q,clip=2,n=37):
    s=offers(q)
    v=[max(s)]
    for d in range(1,n+1):
        a=[0]*WIDTH
        t=d if d<=clip else 0
        for i,h in enumerate(s):
            if not h:continue
            for j,b,p in g[i]:a[j]=max(a[j],value(t,i,h,j,b,p))
        s=a;v.append(max(a))
        if v[-1]>=GO:return d,v
    return n+1,v
@functools.lru_cache(None)
def rev(t,z,w,b,p,y):
    if capstone(t,p)and y>2059000:return GO
    lo=0;hi=GO
    while lo<hi:
        m=(lo+hi)//2
        if step(z,w,b,p,m)>=y:hi=m
        else:lo=m+1
    return lo
def before_row(g,a,t):
    return [min(rev(t,i%3,j%3,b,p,a[j])for j,b,p in e)for i,e in enumerate(g)]
def checkrow(g,r,a,t):
    need(len(r)==len(a)==len(g)==WIDTH and all(0<=v<=GO for v in r),'dimension')
    n=0
    for i,e in enumerate(g):
        ok=False
        for j,b,p in e:
            need(0<=j<WIDTH and b in range(3) and p in range(6),'link')
            need(not r[i]or value(t,i,r[i]-1,j,b,p)<a[j],'predecessor')
            ok|=value(t,i,r[i],j,b,p)>=a[j]
            n+=1
        need(ok or r[i]==GO,'not tight')
    return n
def select():
    a=intake('any');verify_layer('any',a)
    return {q[0]:q[15:37]for q in a['rows'] if q[7]}
def profile(g):
    r=[[GO]*WIDTH]
    pre=[];n=0
    for d in range(32):
        a=before_row(g,r[-1],0)
        n+=checkrow(g,a,r[-1],0)
        r.append(a)
    x=select()
    for t,q in x.items():
        floor=r[83-t]
        b=before_row(g,floor,2);c=before_row(g,b,1)
        n+=checkrow(g,b,floor,2)+checkrow(g,c,b,1)
        m=offers(q)
        need(all(h<v for h,v in zip(m,c,strict=True)),'not excluded')
        stamp=forward(g,q)
        need(t+stamp[0]>=86,'forward')
        pre.append(dict(t=t,one=c,two=b,credits=m,remaining=83-t,fee=stamp[0],high=stamp[1]))
    return dict(steady=r,prefix=pre,checked=n,degree=sum(map(len,g)))
if __name__=='__main__':
    g=graph();p=profile(g)
    print(p['degree'],p['checked'],min(map(min,p['steady'])))
    for h in p['prefix']:print(h['t'],h['fee'],min(h['one']),min(h['two']),h['high'][-2:])
~~~~~~

<a id="src-control-py"></a>
## control.py

[回到本节](README.md)

~~~~~~python
"""Replay the original checkpoint and retain whole paths through the
overlapping labels (not independent existence of two adjacent edges)."""
from portal import *
from sampleB import dk,film,cell
def controls(g):
    t,y,hs=dk.sl.root();f=film.D/'9b.state';body=t[14]
    snap=read(f);frame=snap['frame'];off=frame-read(film.START)['frame']
    need(frame==3032 and [frame,'entered','9b']in y['events']and y['times'][off-1]==1968*170000,'origin')
    p=next(a for a in snap['entities']if a['type']=='Celeste.Player')
    idle,=[b['f']['state']for b in p['c']if b['type']=='Monocle.StateMachine']
    origin=cell({**p['f'],'StateMachine.State':idle})
    need(origin==((11,1,0),2044000) and p['f']['Position'][0]==3564 and
         read(film.D/'9b.plan')['inputs']==body,'real start')
    raw=film.sim.expand(body);moves=[body]
    for j in (1,3,5,9,12,16,21,24,27,29,31,33,35,38,40,45,49,51,55,56,61,65,69):
        for k in dk.sl.pulses:moves.append(film.sim.compress(raw[:j]+film.sim.expand(k)))
    # Also request U at each paid position before the second board.
    for j in range(44):
        for u in (['12,U,X'],['12,U,Z'],['9,U,X','2,J,R'],['2,R','12,U,X']):
            moves.append(film.sim.compress(raw[:j]+film.sim.expand(u)))
    index={};films=[]
    for m in moves:
        w=film.sim.expand(m)
        films.append([index.setdefault(tuple(film.sim.compress(w[:i+1])),len(index)) for i in range(len(w))])
    req=[dict(inputs=list(t),time=True,player=True,rows='last')for t in index]
    out=film.runs([dict(state=dk.LF.wslpath(f))]+[dict(batch=req[i:i+80])for i in range(0,len(req),80)])[1:]
    rows=[v for a in out for v in a['results']]
    need(len(rows)==len(req)and all(v['ok']and not v.get('warnings')for v in rows),'prefixes')
    cases=set();total=0;door=[];visited=set();pays=[];pure=set();applied=0;zones=set()
    for ii,tape in enumerate(films):
        h=origin[1];last=0;options=[slot(11,1,0)]
        for j,i in enumerate(tape):
            u=rows[i];d=u['time']//170000
            if ii==0:need(u['frames'][-1]==y['frames'][off+j]and u['time']+1968*170000==y['times'][off+j],'uninterrupted')
            if u['stop']!='done':
                if not ii:door=[u['stop'],d,u['events'][-1][2]]
                break
            if d==last:continue
            need(d==last+1 and d*170000==u['time'],'paid turn')
            p=u['player'];(k,c,z),l=cell(p);x=p['Position'][0]
            dest=set();zones.update(admiss(x))
            for old in options:
                visited.add(old)
                for new,b,motion in g[old]:
                    r,stock,w=row(new)
                    if w not in admiss(x)or stock!=c:continue
                    # After an up dash hits the ceiling, a following
                    # stationary dash step can use the cancelled code.
                    if r!=k and not(1<=k<=10 and r==21+k and p['Speed'][1]==0):continue
                    if value(d,old,h,new,b,motion)<l:continue
                    if motion in(2,3):pure.add((d,h,x,l))
                    dest.add(new)
            need(dest,('path',ii,j,d,options,h,k,c,x,l))
            b2=sorted(dest)
            if not ii and row(options[0])[1]!=c:pays.append([d,x,c,h,l])
            cases.add((tuple(options),h,x,tuple(b2),l))
            if len(b2)>1:applied+=1
            options=b2;h=l;last=d;total+=1
    return dict(files=hs+[sh(f)],door=door,requests=len(rows),films=len(moves),pairs=total,cases=len(cases),
                states=len(visited),regions=sorted(zones),pure=len(pure),multi=applied,pay=pays,
                digest=sha(str(sorted(cases))))
if __name__=='__main__':print(controls(graph()))
~~~~~~

<a id="src-ledger-py"></a>
## ledger.py

[回到本节](README.md)

~~~~~~python
"""Decide the finite inequalities in the Lean kernel; derive the
four conditional prices.  Pages limit the reduction cost of getD."""
from arch9 import *
import subprocess,re
exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
def page(v):
    need(len(v)==252,'page')
    return '[\n'+',\n'.join(repr(v[i:i+16])for i in range(0,len(v),16))+']'
def payload(size=32):
    g=graph();u=profile(g)
    a=(A9/'Arch.lean').read_text(encoding='utf8').split('end Alcove')[0]
    s=[a,'def G : Graph := '+page(g)]
    for i,v in enumerate(u['steady'][:size+1]):
        s.append(f'def r{i} : Layer := '+page(v))
        formula=f'test G 0 r{i} r{i-1}' if i else 'lastTest r0'
        proof=f'payDay d{i}Check demand{i-1}' if i else 'base d0Check'
        s+=[f'theorem d{i}Check : {formula} = true := by decide',
            f'theorem demand{i} : Need G 0 {i} r{i} := {proof}']
    if size==32:
        for q in u['prefix']:
            t=q['t'];m=83-t
            s+=[f'def {name}{t} : Layer := '+page(q[name])for name in ('one','two','credits')]
            s+=[f'theorem second{t}Check : test G 1 two{t} r{m} = true := by decide',
                f'theorem first{t}Check : test G 2 one{t} two{t} = true := by decide',
                f'theorem door{t}Check : excludes one{t} credits{t} = true := by decide',
                f'theorem price{t} '+'{n k h : Nat} (p : Can G 2 n k h) (i : k < 252)',
                f'    (a : h ≤ cell credits{t} k) : {85-t} < n :=',
                f'  price (payDay first{t}Check (payDay second{t}Check demand{m})) door{t}Check p i a']
        s+=['theorem pair {n k h t : Nat} (p : Can G 2 n k h) (i : k < 252) (d : 51 ≤ t)',
              '    (tail : 55 ≤ t → 31 ≤ n)']
        s+=[f'    (a{t} : t = {t} → h ≤ cell credits{t} k)' for t in range(51,55)]
        s+=['    : 86 ≤ t + n := by']
        for t in range(51,55):
            s+=[f'  by_cases z{t} : t = {t}',f'  · have := price{t} p i (a{t} z{t}); omega']
        s+=['  have := tail (by omega); omega']
    names=re.findall(r'^theorem (\w+)','\n'.join(s),re.M)
    s+=['#print axioms '+n for n in names]+['end Alcove','']
    return '\n'.join(s),names
def verify(write=False,trial=False):
    txt,names=payload(1 if trial else 32)
    f=A9/('CheckOne.lean'if trial else 'Alcove.lean')
    if write:f.write_bytes(txt.encode())
    need(f.read_bytes()==txt.encode(),'source')
    r=subprocess.run([exe,'-DwarningAsError=true','-j3',f],capture_output=True,encoding='utf8',timeout=536)
    log=r.stdout.strip().splitlines()
    if r.returncode or r.stderr:print(r.stdout[:1200],r.stderr[:200],flush=True)
    need(r.returncode==0 and not r.stderr and len(log)==len(names),'Lean')
    n=0
    for k,line in zip(names,log,strict=True):
        need(line.startswith("'Alcove."+k+"'")and 'sorryAx'not in line and 'ofReduceBool'not in line,'declaration')
        if k.endswith('Check'):
            need('does not depend on any axioms'in line,'kernel')
            n+=1
    return dict(src=sh(f),bin=sh(exe),names=len(names),checks=n,log=log)
if __name__=='__main__':
    trial='--trial'in sys.argv;save='--write'in sys.argv
    a=verify(save,trial)
    if not trial:
        f=A9/'checked.json'
        raw=(json.dumps(a,ensure_ascii=False,indent=1)+'\n').encode()
        if save:f.write_bytes(raw)
        need(f.read_bytes()==raw,'receipt')
        print('checked',sh(f))
    print('declarations',a['names'],'closed checks',a['checks'])
~~~~~~

<a id="src-portal-py"></a>
## portal.py

[回到本节](README.md)

~~~~~~python
"""Pillars, launch lane, re-entry and upstream obligations."""
from arch9 import *
import verify_switch as prev
def pins():
    f=B9/'certificate.json';u=read(f)
    need(sh(f)=='3e9e400feacd69fe509cdbf7ef1b4cbe43a84d5e24e057d9d43cf34800b21d14','switch')
    need(parents()==u['parents']and all(sh(B9/k)==s for k,s in u['files'].items()),'parents')
    need(layout()==u['terrain'] and sources()==u['sources']and motion9()==u['calendar'],'source')
    need(prev.logic()==u['logic'],'phase proof')
    for k,v in price('any').items():need(u[k]==v,'ledger '+k)
    need(u['bill']['lower']==2052 and u['bill']['after9']==[708,791]and not u['liveGameAdvanced'],'prior')
    return dict(**u['parents'],switch9=sh(f))
def anchors():
    kb=old.parent.hem.terms3.aq.spill.portals.rails.KB
    checks=[
      ('Player',['new Hitbox(8f, 11f, -4f, -11f)','new Hitbox(8f, 6f, -4f, -6f)']),
      ('Player',['private void NormalEnd()', 'wallBoostTimer = 0f;', 'wallSpeedRetentionTimer = 0f;', 'hopWaitX = 0;',
                 'private void ClimbBegin()', 'wallBoostTimer = 0f;', 'private void ClimbEnd()','wallSpeedRetentionTimer = 0f;',
                 'private int ClimbUpdate()', 'return StartDash();','ClimbHop();','return 0;', 'ClimbHop();','return 0;']),
      ('Player',['public void OnTransition()','forceMoveXTimer = 0f;', 'public bool TransitionTo',
                 'ZeroRemainderX();', 'ZeroRemainderY();','private void OnCollideV', 'if (Speed.Y < 0f)', 'int num3 = 4;',
                 'num3 = 5;', 'Position += new Vector2(-j, -1f);','Position += new Vector2(k, -1f);','Speed.Y = 0f;']),
      ('Player',['private void DashBegin()', 'beforeDashSpeed = Speed;', 'Speed = Vector2.Zero;',
                 'private IEnumerator DashCoroutine()', 'Vector2 speed = value * 240f;', 'Math.Sign(beforeDashSpeed.X) == Math.Sign(speed.X)',
                 'Speed = speed;']),
      ('Player',['if (forceMoveXTimer > 0f)','climbHopSolid = null;','climbHopSolid.Position != climbHopSolidPosition',
                 'climbHopSolidPosition = climbHopSolid.Position;', 'MoveHExact((int)vector.X);','MoveH(Speed.X * Engine.DeltaTime, onCollideH);']),
      ('Actor',['public bool MoveH(float moveH','movementCounter.X += moveH;','Math.Round(movementCounter.X, MidpointRounding.ToEven)']),
      ('Level',['private IEnumerator TransitionRoutine(', 'Vector2 dirPad = direction * 4f;', 'Vector2 playerTo = player.Position;',
                 'for (; !IsInBounds(playerTo, dirPad); playerTo += direction)', 'player.TransitionTo(playerTo, direction)',
                 'player.CollideFirst<RespawnTargetTrigger>()?.Target ?? player.Position;', 'Session.LevelData.Spawns.ClosestTo(to);']),
      ('CrumblePlatform',['base(position, width, 8f, safe: false)']),
      ('ZipMover',['yield return 0.1f;', 'MoveTo(vector);', 'yield return 0.5f;', 'MoveTo(position);'])]
    out=[]
    for name,words in checks:
        f=kb/(name+'.cs')
        out.append([name,sh(f),old.parent.hem.terms3.pl.order(f.read_text(encoding='utf-8-sig'),words)])
    return out
def admiss(x):
    return [0]if x<=3675 else [0,2]if x<=3804 else [2]if x<=3836 else [1]
def room(F,slats):
    ok=lambda x,g:not box(x-4,-g-6,8,6)&F
    n=0
    for x in range(3554,3588):
        for g in range(2059,2088):
            need(not ok(x,g),'throat')
            n+=1
    key=cert('switch9')['calendar']
    need(max(key['wide'])==14 and 3556+14+5==3575 and 3575+2*5<3588 and 2058+2*5<2088,'early U')
    # Label each real support whenever it could be used, not merely when
    # it was seen in a trajectory.  A high western blind pocket is projected.
    total=0;floors=set()
    for x in range(3564,3877):
        for g in range(2041,2187):
            if not ok(x,g) or not box(x-4,-g,8,1)&F:continue
            h=min(g,2126) if x<=3612 else g
            for z in admiss(x):
                need(h in PAYG[z],('real support',x,g,z))
                floors.add((h,z));total+=1
    contacts=set()
    for l,s,w in slats:
        for x in range(l-3,l+w+4):
            if not any(ok(x,h)for h in range(s-16,s+1)):continue
            for z in admiss(x):
                need(s in BDS[z] and s in PAYG[z],('board',l,x,s,z))
                contacts.add((s,z))
    need(len(contacts)==6 and floors=={(2088,0),(2112,0),(2126,0),(2128,1)},'all supports')
    # At either actual high support, a pure U cannot end at rest by
    # hitting the first blocked pixel of any solid ceiling.
    need(2128%8==2160%8==0 and all(s%8==0 for s in (2120-32,2136-8)),'movable undersides')
    rest=[]
    for s in (2128,2160):
        for h in (6,11):
            need((s+h)%8>0,'ceiling residue')
            blocked=[x for x in range(3564,3877)
                     if not box(x-4,-s-h,8,h)&F and box(x-4,-s-h-1,8,h)&F]
            need(not blocked,'static stop')
            rest.append([s,h,(s+h)%8])
    # Any direct displacement still starts/ends alongside the car; a
    # remote follow can run through the remainder of the one-way stroke.
    far=3640+24+4
    right=max(far,3675)+64+10*5
    need(far==3668 and right<3805 and 3805-10*5>3675 and 35<30+30,'incompatible U')
    return dict(hole=n,admissible=[3575,3585],supports=[list(t)for t in sorted(floors)],samples=total,
                plates=[list(t)for t in sorted(contacts)],residues=rest,near=far,far=right)
def restart():
    r=intake('any')['rows'][50]
    need(r[0]==51 and r[7]==51 and r[9]==r[44]==r[47]==3570 and r[37]==r[46]==r[50]==0,'early width')
    z=layout()
    seats=z['respawns']
    def chosen(x,y):
        return min(seats,key=lambda p:(p[0]-x)**2+(p[1]-y)**2)
    ch=[chosen(*v['nodes'][0]) for v in z['changes']]
    need(ch==[[3872,-2128],[3608,-2040]],'trigger height')
    n=0
    for x in range(3557,3588):
        for h in range(2012,2064):
            need(chosen(max(3564,x),-h)==[3608,-2040],'at 51')
            n+=1
    # The real time of a reset is not assumed known.  Prove a fee from
    # the best respawn after either trigger, with no inherited vertical lift.
    h=pocket.forward([2130]*22,8)
    need(h[0]==9 and h[1][-1]==2165008,'early reset ceiling')
    need(2162000+7*3000<2187000 and 2162000+6*4001<2187000,'general respawn ceiling')
    return dict(positions=n,first=[3608,-2040],changes=ch,trace=h[1],body=[9,8])
def total(data):
    a=cert('switch9')
    b=a['bill'].copy()
    q=[t['t']+t['fee']for t in data['prefix']]
    tail=pocket.forward([2063]*22)[0]
    need(b['first9']==1344 and b['through11']==[342,346]and q==[86]*4 and tail==31,'cover')
    reset=[51+26+9,52+26+8]+a['resets'][1:]
    e=min(min(q),55+tail,min(reset))+80
    other=min(a['nontrunk'])
    fee=[e+min(179,178,182,187),other+min(174,182,187)]
    need(reset==[86,86,88,95]and e==166 and other==172 and fee==[344,346],'bill')
    r=before.loops()
    E=[min(fee)+b['ordinary']+47,min(fee)+r['late'],e+r['before']]
    left=[min(E),b['after9'][1]]
    low=1344+min(left)
    b.update(segment=[e,163],fork=[1344+e,1507],through11=fee,east=E,after9=left,
             lower=low,ms=low*17,gap=2887-low)
    need(E==[710,744,748]and b['west']==2135 and b['upper']==2887 and
         not b['optimal']and low==2054 and b['gap']==833,'ledger final')
    return dict(bill=b,security=old.security(b),resets=reset,tail=tail)
if __name__=='__main__':
    print(len(anchors()),room(atlas()[3],layout()['slats']),restart())
    print(total(profile(graph()))['bill']['lower'])
~~~~~~

<a id="src-verify-alcove-py"></a>
## verify_alcove.py

[回到本节](README.md)

~~~~~~python
"""Read-only by default. Materialize checks, compare the complete certificate.
ledger.py by path: the upstream gantry also has a module called ledger."""
import copy,importlib.util
from control import *
def arch_module():
    f=A9/'ledger.py'
    spec=importlib.util.spec_from_file_location('proofArch9',f)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    need(Path(mod.__file__).resolve()==f and hasattr(mod,'payload'),'local proof entry point')
    return mod
def logic(live=False):
    m=arch_module();v,names=m.payload()
    f=A9/'Alcove.lean';h=read(A9/'checked.json')
    need(sh(A9/'checked.json')=='a3001a7d9fbfb41e70b00cc37a666214f0b0429f1e341b08d6cea777398d256d','first receipt')
    need(f.read_bytes()==v.encode() and sh(f)==h['src'] and sh(m.exe)==h['bin'],'proof identity')
    need(h['names']==len(names)==len(h['log'])==101 and
         h['checks']==sum(k.endswith('Check')for k in names)==45,'receipt format')
    for k,line in zip(names,h['log'],strict=True):
        need(line.startswith("'Alcove."+k+"'") and 'sorryAx' not in line and 'ofReduceBool'not in line,'theorem')
        if k.endswith('Check'):need('does not depend on any axioms'in line,'kernel')
    if live:need(m.verify()==h,'kernel replay')
    return dict(program=h['src'],checks=h['checks'],names=names,bin=h['bin'])
def guard(g,p):
    d=select()
    need([q['t']for q in p['prefix']]==[51,52,53,54]and p['checked']==71320 and p['degree']==1783,'graph size')
    need(min(map(min,p['steady']))==2056990 and min(min(q[k])for k in ('one','two')for q in p['prefix'])>0,'not vacuous')
    slopes=[]
    for q in p['prefix']:
        t=q['t']
        need(offers(d[t])==q['credits'] and q['remaining']==83-t and q['fee']==86-t,'intake')
        h=min((a-v,i)for i,(a,v) in enumerate(zip(q['one'],q['credits'],strict=True)))
        slopes.append(list(h))
        need(h[0]>0,'deadline margin')
    # The special cases must be strict counterexamples to the price
    # in the *looser graph*. Not alternate real-game attempts.
    def bench(q,c):return [t+forward(q,x,c)[0]for t,x in d.items()]
    deleted=dict(west=bench(graph(road=False),2),ceiling=bench(graph(head=False),2),
         firstOnly=bench(g,1),noSill=bench(g,0))
    need(deleted==dict(west=[86,85,85,86],ceiling=[86,85,85,86],firstOnly=[86,85,86,86],
         noSill=[86,84,84,85]),'sensitivity')
    return dict(slopes=slopes,relaxed=deleted)
def challengers(g,p):
    out={}
    def no(k,expected,fn):
        try:fn()
        except ValueError as e:
            need(expected in str(e),(k,'wrong exception',str(e)))
            out[k]=str(e);return
        raise ValueError('not detected '+k)
    F=atlas()[3];v=layout()['slats']
    need((446,-259) in F,'lid tile')
    no('missing lid','throat',lambda:room(F-{(446,-259)},v))
    no('missing reward','all supports',lambda:room(F,v[:-1]))
    no('shift board','board',lambda:room(F,[[3804,2160,24]]+v))
    a=p['steady']
    b=a[32].copy();b[0]+=1
    no('raise barrier','predecessor',lambda:checkrow(g,b,a[31],0))
    b=a[31].copy();b[0]-=1
    no('weak inversion','not tight',lambda:checkrow(g,b,a[30],0))
    h=copy.deepcopy(g);h[1][0]=(252,1,2)
    no('out of range','link',lambda:checkrow(h,a[32],a[31],0))
    for t in (51,52,53,54):
        d=p['prefix'][t-51]
        b=d['one'].copy()
        i=min(range(WIDTH),key=lambda k:b[k]-d['credits'][k])
        b[i]+=1
        no('door '+str(t),'predecessor',lambda:checkrow(g,b,d['two'],1))
    no('relabel','dimension',lambda:checkrow(g,a[7][:-1],a[6],0))
    return out
def verify(live=False):
    par=pins();b=anchors();geo=room(atlas()[3],layout()['slats'])
    res=restart()
    g=graph();p=profile(g);test=guard(g,p);neg=challengers(g,p)
    w=total(p)
    f=ROOT/'fork1/race_resume/result.json';u=read(f)
    need(sh(f)==w['security']['official'] and u['valid'] and u['recorded_from_start'] and u['completed'] and
         u['side']=='A'and u['slot']==14 and u['native_ticks_100ns']==2887*170000,'native')
    print('ledger',w['bill']['east'],p['checked'],len(neg),flush=True)
    sample=controls(g)
    need([sample[i]for i in ('requests','films','pairs','cases','states','pure','multi')]==
         [7294,522,21075,2474,96,357,6087]and sample['regions']==[0,1,2]and sample['door']==['room',64,'10a']and
         [v[0]for v in sample['pay']]==[17,36,37],'physical probes')
    h=logic(live)
    names=['arch9.py','Arch.lean','ledger.py','Alcove.lean','checked.json','portal.py','control.py','verify_alcove.py']
    return dict(parents=par,sources=b,terrain=geo,respawn=res,graph=g,profile=p,**w,tests=test,rejected=neg,
        controls=sample,logic=h,files={k:sh(A9/k)for k in names},liveGameAdvanced=False)
if __name__=='__main__':
    z=verify('--lean'in sys.argv)
    f=A9/'certificate.json';raw=(json.dumps(z,ensure_ascii=False,indent=1)+'\n').encode()
    if '--write'in sys.argv:f.write_bytes(raw)
    need(f.read_bytes()==raw,'sealed Alcove')
    print('verified',z['bill']['ms'],z['bill']['westMs'],z['logic']['checks'],sh(f))
~~~~~~
