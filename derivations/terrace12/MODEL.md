# terrace12 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Terrace.lean](Terrace.lean)

- [Survey.lean](#src-survey-lean)
- [terrace.py](#src-terrace-py)
- [terrace_account.py](#src-terrace-account-py)
- [terrace_band.py](#src-terrace-band-py)
- [terrace_beacon.py](#src-terrace-beacon-py)
- [terrace_book.py](#src-terrace-book-py)
- [terrace_cliff.py](#src-terrace-cliff-py)
- [terrace_clock.py](#src-terrace-clock-py)
- [terrace_dam.py](#src-terrace-dam-py)
- [terrace_dates.py](#src-terrace-dates-py)
- [terrace_diff.py](#src-terrace-diff-py)
- [terrace_dike.py](#src-terrace-dike-py)
- [terrace_ebb.py](#src-terrace-ebb-py)
- [terrace_edge.py](#src-terrace-edge-py)
- [terrace_faces.py](#src-terrace-faces-py)
- [terrace_film.py](#src-terrace-film-py)
- [terrace_fold.py](#src-terrace-fold-py)
- [terrace_head.py](#src-terrace-head-py)
- [terrace_high.py](#src-terrace-high-py)
- [terrace_joint.py](#src-terrace-joint-py)
- [terrace_lamps.py](#src-terrace-lamps-py)
- [terrace_layer.py](#src-terrace-layer-py)
- [terrace_low.py](#src-terrace-low-py)
- [terrace_pair.py](#src-terrace-pair-py)
- [terrace_pilot.py](#src-terrace-pilot-py)
- [terrace_progress.py](#src-terrace-progress-py)
- [terrace_rain.py](#src-terrace-rain-py)
- [terrace_reach.py](#src-terrace-reach-py)
- [terrace_rescue.py](#src-terrace-rescue-py)
- [terrace_return.py](#src-terrace-return-py)
- [terrace_rim.py](#src-terrace-rim-py)
- [terrace_ring.py](#src-terrace-ring-py)
- [terrace_roof.py](#src-terrace-roof-py)
- [terrace_rows.py](#src-terrace-rows-py)
- [terrace_safety.py](#src-terrace-safety-py)
- [terrace_screen.py](#src-terrace-screen-py)
- [terrace_scuttle.py](#src-terrace-scuttle-py)
- [terrace_sensor.py](#src-terrace-sensor-py)
- [terrace_series.py](#src-terrace-series-py)
- [terrace_shutter.py](#src-terrace-shutter-py)
- [terrace_signal.py](#src-terrace-signal-py)
- [terrace_split.py](#src-terrace-split-py)
- [terrace_squash.py](#src-terrace-squash-py)
- [terrace_stones.py](#src-terrace-stones-py)
- [terrace_terms.py](#src-terrace-terms-py)
- [terrace_thaw.py](#src-terrace-thaw-py)
- [terrace_toll.py](#src-terrace-toll-py)
- [terrace_torch.py](#src-terrace-torch-py)
- [terrace_unit.py](#src-terrace-unit-py)
- [terrace_wave.py](#src-terrace-wave-py)
- [terrace_weather.py](#src-terrace-weather-py)
- [terrace_west.py](#src-terrace-west-py)
- [terrace_words.py](#src-terrace-words-py)
- [verify_terrace.py](#src-verify-terrace-py)

<a id="src-survey-lean"></a>
## Survey.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Terrace

/- Semantic interface of an untrusted liveness proposal. No equivalence
   between two concrete timer histories is required. -/
inductive R {V : Type} (E : V → V → Prop) : V → V → Prop
| here (x : V) : R E x x
| next {x y z : V} : E x y → R E y z → R E x z

theorem flow {V : Type} {E : V → V → Prop} {red : V → Prop}
    (forward : ∀ ⦃x y⦄, E x y → red x → red y) {x y : V}
    (p : R E x y) : red x → red y := by
  induction p with
  | here => exact id
  | next h _ ih => exact fun a => ih (forward h a)
theorem prune {V : Type} {E : V → V → Prop} {red live : V → Prop}
    {x y : V} (p : R E x y)
    (forward : ∀ ⦃i j⦄, E i j → red i → red j)
    (absent : ¬live x → red x) (pass : ¬red y) : live x := by
  exact Classical.byContradiction (fun bad => pass (flow forward p (absent bad)))

-- A concrete history may have several images. One simulation suffices.
theorem representative {V W : Type} {E : V → V → Prop} {F : W → W → Prop}
    {C : V → W → Prop} {a b : V} {x : W}
    (step : ∀ {i j u}, E i j → C i u → ∃ v, F u v ∧ C j v)
    (p : R E a b) (q : C a x) : ∃ y, R F x y ∧ C b y := by
  induction p generalizing x with
  | here => exact ⟨x, .here _, q⟩
  | next h _ ih =>
    obtain ⟨y,f,c⟩ := step h q
    obtain ⟨z,d,e⟩ := ih c
    exact ⟨z,.next f d,e⟩
theorem inherit {V : Type} {E : V → V → Prop} {P : V → Prop}
    {x y : V} (h : R E x y) (hp : P x)
    (keep : ∀ {i j}, P i → E i j → P j) : P y :=
  flow (E:=E) (red:=P) (fun {_ _} he hi => keep hi he) h hp

-- Repeated waits are simulated explicitly at a fixed clock layer.
inductive Holds {V : Type} (E : V → V → Prop) : Nat → V → V → Prop
| stop (x) : Holds E 0 x x
| push {n x y z} : Holds E n x y → E y z → Holds E (n+1) x z
theorem waitClosure {V : Type} {E : V → V → Prop}
    {n : Nat} {x y : V} {S : Nat → V → Prop} {union : V → Prop}
    (start : S 0 x) (wait : Holds E n x y)
    (step : ∀ {i a b}, S i a → E a b → S (i+1) b)
    (close : ∀ {j z}, j ≤ 24 → S j z → union z)
    (len : n ≤ 24) : union y := by
  apply close len
  clear close len
  induction wait with
  | stop => exact start
  | push _ h ih => exact step (ih start) h

def folded (t w : Nat) := t - min (t-12) w
theorem noLoss (t w : Nat) : folded t w ≤ t ∧ t ≤ folded t w + w := by
  unfold folded; omega
theorem pre (t w : Nat) (h : t ≤ 12) : folded t w = t := by
  unfold folded; omega
theorem wait (t w : Nat) (h : 12 ≤ t) (g : t ≤ 12+w) :
    folded t w = 12 := by unfold folded; omega
theorem rolling (t w : Nat) (h : t ≥ 13+w) :
    folded t w = t-w ∧ folded (t-1) w + 1 = folded t w := by
  unfold folded; omega
theorem clock (t w p : Nat) (b : 12+w ≤ t) (a : p ≤ t-w) :
    max 13 (p+1) ≤ t-w+1 := by omega
theorem earlyPairs (p d f : Nat) (e : 28 ≤ p) (z : p+d ≤ f) :
    (p ≤ 29 ∧ d+28 ≤ f) ∨ (30 ≤ p ∧ p ≤ 32 ∧ d+30 ≤ f) ∨
    (33 ≤ p ∧ d+33 ≤ f) := by omega
theorem schedule (t n i : Nat) (early : i ≤ t)
    (rem : t+n ≤ 112) : i+n ≤ 112 := by omega

-- d : last low crossing of 12. l includes the charged rebuilding fee.
def threat (l k : Nat) : Prop := l ≤ 99 ∨ l + k ≤ 114
theorem dRequired {d l k : Nat} (h : d ≤ l) (after : d+15 ≤ l+k)
    (p : threat l k) : d ≤ 99 := by unfold threat at p; omega
theorem stepRequired {l k : Nat} (k2 : 2 ≤ k) (p : threat l k) : l ≤ 112 :=
  by unfold threat at p; omega
theorem crossedEarly (l k a j : Nat) (t : threat l k) (clock : a+j ≤ l)
    (late : 99 < a+j) : a+j+k ≤ 114 := by unfold threat at t; omega
theorem activationHigh (x w p t : Nat) (whereAt : x=148 ∨ x=220)
    (date : (26 ≤ w ∧ 41 ≤ p) ∨
         (64 ≤ p ∧ (x=220 → 67 ≤ p))) (clock : w+p ≤ t) :
    (x=148 ∧ 64 ≤ t) ∨ 67 ≤ t := by omega
theorem pressureLow (r t : Nat) (a : 28 ≤ r) (b : r+45 < t) :
    73 ≤ t := by omega
theorem board (r t z : Nat) (e : 61 ≤ r) (d : r+33+1 ≤ t) (a : 2800 ≤ z)
    (e2 : t ≤ 99) : 2730 + 8*(100-t)+3*(100-t)+3*(99-t) < z := by omega
theorem heightD (m h : Nat) (a : m ≤ 15) (b : h ≤ 2731000+4001*m) :
    h < 2797000 := by omega
theorem lowDoor : 2744000+52690 < 2797000 ∧ 2792000+4001 < 2797000 := by decide
theorem cannotClamp (x m : Nat) (a : x ≥ 3412) (b : m ≤ 314) : 3088 ≤ x-m-8 := by omega
theorem shortRoof (x j : Nat) (a : x ≤ 3820+2) (b : j ≤ 16) :
    x+j+5 ≤ 3843 := by omega
theorem lateRoof (l k h : Nat) (a : l+k ≤ 114) (b : 111 ≤ l) (c : h ≤ 2786) :
    h*1000+3170*k < 2797000 := by omega

def cold (k : Nat) : Nat :=
  max (3170*k) (1 + 4001*min 10 (k-1) + 3170*(k-1-min 10 (k-1)))
theorem onePulse (k m : Nat) (u : m ≤ 10) (request : m+1 ≤ k) :
    1 + 4001*m + 3170*(k-1-m) ≤ cold k := by unfold cold; omega
theorem oldPulse (k : Nat) : 3170*k ≤ cold k := by unfold cold; omega
theorem twoPulse (k m : Nat) (u : k ≤ 14) (request : m+2 ≤ k) :
    2 + 4001*m + 3170*(k-2-m) ≤ cold k := by unfold cold; omega
theorem coldCeiling (k : Nat) (a : k ≤ 14) : cold k ≤ 52690 := by unfold cold; omega
theorem costAtHandoff (l k r : Nat) (rejected : ¬threat l k)
    (climb : r ≤ 76 → k+62 ≤ r) : 177 ≤ l+r := by unfold threat at rejected; omega
theorem restartLast (l r : Nat) (left : 100 ≤ l) (last : 64 ≤ r) :
    177 ≤ l + 26 + r := by omega
theorem standard (l k r : Nat) (h : ¬threat l k)
    (g : r ≤ 76 → k+62 ≤ r) : 257 ≤ l+r+80 := by
  have t := costAtHandoff l k r h g; omega
theorem renewal (l r : Nat) (x : 40 ≤ l) (y : 64 ≤ r) :
    264 ≤ 160+l+r := by omega
theorem otherFour (x y : Nat) (alt : 100 ≤ x ∨ (82 ≤ x ∧ 37 ≤ y)) :
    260 ≤ 160+x+y := by omega
theorem more (n : Nat) (h : 6 ≤ n) :
    259 ≤ 37*n+37 := by omega

def tails (n m script : Nat) : List Nat :=
  [n+473,n+549,n+654,m+473,m+475,m+654,script]
theorem upperEast : ((tails 376 575 1032).all fun n => decide (849 ≤ n)) = true := by decide
theorem upperWest : ((tails 458 511 968).all fun n => decide (931 ≤ n)) = true := by decide
theorem sum (a b c : Nat) (p : a ≥ 169) (q : b ≥ 257) (r : c ≥ 47) :
    473 ≤ a+b+c := by omega
theorem first (x y : Nat) (h : x ≥ 1549) (i : y ≥ 849) : 2398 ≤ x+y := by omega
theorem west (x y : Nat) (h : x ≥ 1549) (i : y ≥ 931) : 2480 ≤ x+y := by omega
theorem clocks : 2398*17 = 40766 ∧ 2480*17 = 42160 ∧ 2887-2398 = 489 := by decide

-- The clearance of 68 for the right block need not rule out
-- *prospective* N observations at 68 itself.
theorem matureNorth (r : Nat)
    (on : 68 < r ∨ ∃ i, i+1 = r ∧ 68 ≤ i) : 69 ≤ r := by
  rcases on with h|⟨i,h,k⟩ <;> omega
theorem twoClocks (r w : Nat) (route : w=0 ∨ 26 ≤ w)
    (anchor : w=0 → 69 ≤ r) (refresh : 26 ≤ w → 44 ≤ r) :
    69 ≤ w+r := by omega
theorem highWindows (s t x y : Nat) (limit : t+s ≤ 112) (other : y+x ≤ 112)
    (side : 64 ≤ t) (right : 69 ≤ y) : s ≤ 48 ∧ x ≤ 43 := by omega
theorem roofK (k h : Nat) (y : h ≤ 2786) (n : k ≤ 3) :
    1000*h + cold k < 2797000 := by unfold cold; omega
theorem boundDirect (c k l : Nat) (x : c ≤ l) (y : 100 ≤ c) (j : 114 < c+k) :
    ¬threat l k := by unfold threat; omega
theorem altPaid (t n : Nat)
    (h : (n = 4 ∧ (160+100 ≤ t ∨ 160+82+37 ≤ t ∨ 160+40+64 ≤ t)) ∨
         (n = 5 ∧ 200+82 ≤ t) ∨ (n = 6 ∧ 240+37 ≤ t) ∨
         (7 ≤ n ∧ 37*n+37 ≤ t) ∨ (9 ≤ n ∧ 37*n ≤ t)) :
    260 ≤ t := by omega
theorem laterMultiply (v inc : Nat) :
    1201 * v + 1000 * inc ≤ 1201 * (v + inc) := by omega
theorem precedingRelease (p q n j : Nat) (gap : p ≤ q)
    (calendar : q + 12*j ≤ n) : p ≤ n - 12*j := by omega
theorem windowEast (x b : Nat) (a : x ≤ 3820) (c : b ≤ 285) :
    x+b+8 < 4144 := by omega
theorem priorHead : 2837007 < 2838000 ∧ 3614 < 3620 := by decide
~~~~~~

<a id="src-terrace-py"></a>
## terrace.py

[回到本节](README.md)

~~~~~~python
"""The next paid knot: revisit alternatives and first exposure to the east shaft."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'harp11'))
from verify_harp import *
TER=Path(__file__).resolve().parent
def fundsT():
    need(sh(HARP/'certificate.json')=='0e724ee8814d58d4886cfd506edf4309c8b50401415055965396e383c3978411','harp')
    k=cert('harp11')
    need(k['door']==169 and k['bill']['lower']==2378 and k['common']==237,'ledger')
    return k
def columnsT(x,g,c=6):return atW(x,g,c)
def showT(n):
    print(n,border(n),city[n]['spawns'])
    for t in city[n]['entities']:
        print(t['type'],t['x'],-t['y'],t.get('width','-'),t.get('height','-'),t.get('nodes',''))
def traceT(n,base=None):
    u=officialH()[n]
    film=g.ROW[list(officialH()).index(n)] if not base else base
    sim=next(m.bat(n,[dict(inputs=film,time=True,player=True,track=['ZipMover','FallingBlock'])]))
    raw=g.sim.expand(film);z={}
    for i,(w,t,a)in enumerate(zip(raw,sim['times'],sim['frames'],strict=True)):
        if t//170000 not in z:z[t//170000]=[w,*a[1:],i+1]
    return sim,z
def surveyT(n,kind='events',base=None):
    a,z=traceT(n,base)
    prev=None;markers=['ZipMover','FallingBlock']
    print('charges',list(z)[-1],len(z),a['detail'])
    for k,(w,x,y,v,d,s,c,l,i) in z.items():
        if not prev or kind=='all'or k%10==0 or (s,c,l)!=prev[0] or abs(v-prev[1])>34 or abs(d-prev[2])>32 or k==list(z)[-1]:
            print(k,w,round(x,2),round(-y,2),round(v,2),round(-d,2),s,c,l)
        prev=((s,c,l),v,d)
    for tag,rows in a['tracked'].items():
        changes=[(a['times'][i]//170000,*r[1:])for i,r in enumerate(rows)if i==0 or r[1:]!=rows[i-1][1:]]
        print(tag,len(changes),changes[:2],changes[-1])
if __name__=='__main__':print(fundsT()['arms'])
~~~~~~

<a id="src-terrace-account-py"></a>
## terrace_account.py

[回到本节](README.md)

~~~~~~python
"""Universal billing separates the entry class, not the best picture
encountered on a single film."""
from terrace_split import *
def oldContactT():
    starts=[]
    for d in range(73):
        for x in (3492,3516):
            ray=x+4 if x==3492 else x-5
            for h in (6,11):
                for z in range(2760-d-h+1,2784-d):
                    if not(atW(x,z,h) and atW(x,z+1,h)):continue
                    if any((ray//8,j//8)in tiles or d-2784<=j<d-2760 for j in (-z-h,-z-h+4)):continue
                    starts.append((z,x,h,d))
    need(max(starts)[0]==2778,'Hop head')
    upper=[max(starts)[0]*1000+1000]
    # Full pre-effects and full velocity in the acquisition read itself.
    for j in range(13):upper.append(plus(upper[-1],[2808])+4001)
    need(upper[-1]==2837007 and upper[-1]<2838000,'pointer expires')
    # Right-side target: reproduce the earlier displacement radius using
    # all candidate rightward corners of solids (prior to any high fall).
    line=[3528]
    for _ in range(13):
        p=line[-1]+6;q=p
        for x in range(p-4,p+1):
            for h in (6,11):
                for g0 in range(2667,2912):
                    if not faceT(x-3400,g0,h):continue
                    for sign in [-1,1]:
                        if faceT(x-3400,g0+sign,h):continue
                        for a in range(1,6):
                            if faceT(x-3400+a,g0+sign,h):
                                q=max(q,x+a)
                                # OnGround cannot skip an earlier solid-free
                                # column here: no board reaches this X band.
                                break
        line.append(q)
    need(not any((w['x']-3<=3631 and w['x']+w['width']+3>=3524)for w in case('12','jumpThru')),'board-free')
    need(line==[3528,3534,3540,3548,3554,3560,3566,3572,3580,3588,3596,3602,3608,3614],'old horizontal hop')
    wide=[3528]
    for _ in range(12):
        p=wide[-1]+6
        extra=[x+a for x in range(p-4,p+1) for z in range(2667,2913)
            for h in (6,11) if faceT(x-3400,z,h) for d in (-1,1)
            if not faceT(x-3400,z+d,h) for a in range(1,6)if faceT(x-3400+a,z+d,h)]
        wide.append(max([p,*extra]))
    need(wide[-2]==3612<3620 and wide[-1]==3623,'both through r+1-p<=12')
    down=[3528]
    for _ in range(13):
        p=down[-1]+6
        extra=[x+a for x in range(p-4,p+1)for z in range(2667,2913)
            for h in (6,11) if faceT(x-3400,z,h)for d in (-1,1)
            if not faceT(x-3400,z+d,h) for a in range(1,6) if faceT(x-3400+a,z+d,h)
            and (d<0 or all(not faceT(x-3400+b,z+d,h) for b in range(1,a)))]
        down.append(max([p,*extra]))
    need(down[-2]<3620 and down[-1]==3623,'first up, extra down through 12')
    return dict(startCount=len(starts),highest=max(starts),upper=upper,line=line,wide=wide,down=down)
def loopsT():
    # A door word can be fictitious. Keep it unless it would require
    # a straight drop to a non-neighbour. No claim about minimum inputs.
    paths=enumerateT()
    checks=[]
    for a,v in paths.items():
        n=int(a)
        if n==2:continue
        for w in v:
            if w[1] in ('9b','10a'):
                checks.append([w,'not below',None]);continue
            if n>=6:reason,amount='length',(40 if n==6 else 37)*n+37
            elif w[1]=='12z':reason,amount='shutter',40*n+82+37
            elif n==4 and w[1]=='12a':
                reason,amount='first east',160+100
            else:
                need(w==['12','11:E','12','12a','end'],'fourth family')
                reason,amount='renewed',160+40+64
            checks.append([w,reason,amount])
    need(len(checks)==110 and min(c[2]for c in checks if c[2])==260 and 9*37>=260,'alternative prices')
    return dict(rows=checks,types=dict(collections.Counter(a[1]for a in checks)),minimum=260)
if __name__=='__main__':
    print(oldContactT());print(loopsT()['types'])
~~~~~~

<a id="src-terrace-band-py"></a>
## terrace_band.py

[回到本节](README.md)

~~~~~~python
"""Which reading reaches the horizontal seam? Keep the vertical
credit of the crossing action rather than allowing a free straight up."""
from terrace_lamps import *
def onsiteT(s,base):
    n=114-base
    old=f'    if(day>{n-15}&&(2921-y)*1000+4001+gate({n}-day)<2797000)return;'
    new=f'''    int rise=max(0,(int(a.ay)+a.u+1)/Q);
    if(dash(q)&&q!=F&&a.u>=0&&a.d>=0)rise=max(rise,4);
    if(day>{n-15}&&(2920-y+rise)*1000+gate({n}-day)<2797000)return;'''
    return chan.inject(s,old,new)
def cloudT(tag):
    k=int(tag[-2:])
    kind=tag[:-2]
    s=onsiteT(barT(k),k)
    if kind in ('opal','iris'):
        s=chan.inject(s,'    return key;','''    if(day>=27&&x>=230&&y>=144){
        key|=K(clamp((int(max(a.r,a.wr[0]))-1600)/360,0,9))<<56;
        key|=K(a.d>=0)<<60;
    }
    return key;''')
    if kind in ('wedge','iris'):
        s=chan.inject(s,'for(int x:{148,188,220})for(int y=33;y<=114;y++)','for(int x:{148})for(int y=33;y<=114;y++)')
    else:need(kind in ('opal','broad'),'class')
    return rainT(s),64
def canopyT(tag,save):
    k=int(tag[-2:])
    r=tag.startswith(('wedge','iris'))
    if r:return splitT(tag,0,cloudT,save,ends=(0,112-k))
    return splitT(tag,1,cloudT,save,ends=(0,26,112-k),stem='weather')
def airT(k):
    if k.startswith('farend'):
        n=int(k[6:])
        raw=lampRawT('lamp3')
        raw=chan.inject(raw,'(x==148&&z>=2838)','(x==148&&z>=2838&&day<=63)')
        return n,64,raw,None,'lamp2',False
    return lampT(k)
if __name__=='__main__':
    need(sys.argv[1]in('mark','test'),'mode')
    save=sys.argv[1]=='mark'
    for q in sys.argv[2:]:
        if q.startswith('farend'):despatchT(q,airT,save=save)
        else:canopyT(q,save)
~~~~~~

<a id="src-terrace-beacon-py"></a>
## terrace_beacon.py

[回到本节](README.md)

~~~~~~python
"""A low-velocity test at the upper sensors *before* starting the
upper transfer. Even for remote memories we do not spend position."""
from terrace_thaw import *
def beaconT(room,n):
    s=longwatch(n,k=room).source
    s=axisH(s)
    s=reset12(Scheme('a',n,64,s)).source
    s=between(s,'    if(((x==116||x==148)&&z>=2838)', '        terminal();','''    if((q==C||(q==N&&a.d>=0))&&((x==148&&z>=2838)||(x==220&&z>=2806))){
''')
    return s
def lightT(k):
    room,n,m=map(int,k.split('.'))
    s=beaconT(room,n)
    return pilotT('beacon.'+k,n,m,s,True,False,limit=480)
if __name__=='__main__':
    for q in sys.argv[1:]:lightT(q)
~~~~~~

<a id="src-terrace-book-py"></a>
## terrace_book.py

[回到本节](README.md)

~~~~~~python
"""Load *accepted* jobs only. Historical pilots, including ghost exits,
never substitute for a required clearance."""
from terrace_account import *
from terrace_unit import fullChecksT,orderControlT
# First two chains include their liveness proposals. Guards at a
# contact before the event itself are in separate, unfiltered layers.
staticT='dry0 dry1 dry2 dry3 return1'.split()
lowerT='sentry3 sentry4 prior32 waterA0 waterA1 waterA2 waterA3 capP0 gateQ0 gateR0 squash'.split()
def dependsT(k):
    return guardT if k.startswith(('water','gate','cap')) else redH
def readT(k,recipe):
    src=LAY/(k+'.cpp')
    n,m,s,memo,previous,proposal=recipe(k)
    a=read(LAY/(k+'.entry.json'))
    data=dependsT(k)(s)
    need(a['name']==k and (a['n'],a['m'],a['prior'])==(n,m,previous),'lineage '+k)
    need(src.read_bytes()==data.encode()and a['code']==sh(src),'code '+k)
    out=LAY/(k+'.out')
    need(a['report']==sh(out),'report '+k)
    text=out.read_bytes().decode()
    rows=stripH(k,text)
    need(len(rows)==n and all(b[1]==c[4] for b,c in zip(rows[1:],rows)),'broken chain '+k)
    final=text.splitlines()[-1].split()
    values=dict(zip(final[::2],map(int,final[1::2]),strict=True))
    need(values==a['sum'] and values['Cleared']>=sum(rows[-1][15:18])and
           (bool(values['terminal'])==proposal==bool(values['support'])),'wrong role '+k)
    need(max(max(b[1:5])for b in rows)==a['peak'],'max '+k)
    info={};t=0
    if proposal:
        packed=LAY/(k+'.gz')
        raw=gzip.decompress(packed.read_bytes())
        pages=list(pagesH(raw))
        t=sum(r[0]for r in pages)
        need(len(pages)==n and pages[-1][0]==0 and values['support']==t,'mask '+k)
        info[k]=[sh(packed),digestH(raw),t]
    if previous:
        prior=read(LAY/(previous+'.entry.json'))
        need(prior['n']>=n and prior['sum']['terminal']>0,'short mask')
        info[previous]=prior['tables'][previous]
    need(info==a['tables'],'digest '+k)
    return a
def restoreT(k,part,ends,source,stem=None):
    z=k+str(part)
    code=LAY/(k+'.cpp')
    data,m=source(k)
    a=read(LAY/(z+'.entry.json'))
    need(a['name']==z and [a[j]for j in ['left','right','clock','m']]==[ends[part]+1,ends[part+1],ends[-1],m],'stage '+z)
    need(data.encode()==code.read_bytes()and sh(code)==a['code'],'program '+z)
    f=LAY/(z+'.out');need(a['report']==sh(f),'record '+z)
    rows=f.read_text().splitlines()
    final=rows[-1].split()
    pay=dict(zip(final[::2],map(int,final[1::2]),strict=True))
    w=[list(map(int,s.split())) for s in rows[:-1]]
    need(pay==a['sum']and pay['terminal']==pay['red']==pay['support']==0,'role '+z)
    need([b[0]for b in w]==list(range(a['left'],a['right']+1))
          and all(len(b)==20 for b in w)and all(b[1]==c[4]for b,c in zip(w[1:],w)),'range')
    need(a['lines']==[w[0][1],w[-1][4]]and a['peak']==max(max(l[1:5])for l in w),'line')
    if not part:
        need(a['incoming']==None,'input '+z)
    else:
        prev=read(LAY/((stem or k)+str(part-1)+'.entry.json'))
        need(a['incoming']==prev['outgoing']and
              [a['lines'][0],a['left']]==[prev['lines'][1],prev['right']+1],'checkpoint')
    if part+2<len(ends):
        f=TP/(z+'.sky')
        need(a['outgoing'] and (not f.exists()or
               (sh(f)==a['outgoing']and f.stat().st_size==64*w[-1][4]+8)),'handoff')
    else:need(a['outgoing']is None,'last')
    return a
def accountT():
    h=fundsT()
    prior=h['bill'];c=cert('gantry12a')
    paths=loopsT()
    l,lk=100,115
    direct=min(l+77,lk+62,l+26+64)
    ttl=min(direct+80,paths['minimum'])
    price=h['door']+ttl+47
    rows=[[u+price,u+549,u+654,v+price,v+475,v+654,w[6]]
            for u,v,w in zip(c['first'],c['second'],h['arms'],strict=True)]
    need(all([p-q for p,q in zip(a,b)]==[20,0,0,20,0,0,0]for a,b in zip(rows,h['arms'])),'arms')
    actual=read(ROOT/'fork1/race_resume/result.json')
    need(all(actual[k]for k in ['completed','valid','recorded_from_start']) and
        [actual[k]for k in ['map','side','slot','paid_game_ticks','native_ticks_100ns']]==
            ['Celeste/1-ForsakenCity','A',14,2887,2887*170000],'official')
    t=[min(v)for v in rows];g=[prior['first9']+b for b in t]
    need(g==[2398,2480]and max(g)<=2886,'comparison')
    b=dict(prior,after9=t,lower=g[0],west=g[1],ms=17*g[0],westMs=17*g[1],gap=2887-g[0])
    y=estimateH()
    new=[]
    for j,r in enumerate(y):
        i={('11','12'):27,('12','end'):20}.get(tuple(r[:2]),0)
        new.append([*r[:2],r[2]+i,r[3],r[4]-i])
    need(sum(z[4]for z in new)==b['gap'] and sum(z[2]for z in new)==g[0],'split grid')
    return dict(loops=paths,opening=h['door'],local=[l,lk,direct],common=ttl,core=price,
                prior=prior,official=new,arms=rows,bill=b)
if __name__=='__main__':
    q=accountT()
    print(q['bill'])
    for k in sys.argv[1:]:
        print(k,readT(k,costT)['sum']['Cleared'])
~~~~~~

<a id="src-terrace-cliff-py"></a>
## terrace_cliff.py

[回到本节](README.md)

~~~~~~python
from terrace_film import *
def ridgeT(name):
    if not name.startswith('weir'):return sluiceT(name)
    n=int(name[4:])
    s=colorT(rewrapT(spillT('plain',1)),'vapor')
    if n in (2,4,6):
        s=chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;', '''    if(x>=90&&x<=216){
        key|=K(a.i1+2*a.leg)<<53;
        if(!dash(q))key|=K(min(3,(int(a.clk)+2)/4))<<50;
    }
    if(day<=6)key|=K(inlet)<<63;''')
    mode=[69,197,65,68,69,71,69][n]
    s=tollT(s,28) if n not in (3,6)else mapJT(s,28)
    return 84,mode,gaugeT(s,'red'),None,'waterA3',False
def releaseT(k,save=False,flag=None,trial=False):
    if trial:
        n,m,s,_,p,_=ridgeT(k)
        need(p=='waterA3','pilot')
        return pilotT(k,n,m,s,False,False,TP/'dike.A3.bin',limit=497)
    return despatchT(k,ridgeT,save=save,flag=flag,red=guardT if k.startswith(('water','weir','narrow')) else redH)
if __name__=='__main__':
    need(sys.argv[1]in ['mark','test','pilot'],'mode')
    for k in sys.argv[2:]:releaseT(k,sys.argv[1]=='mark',trial=sys.argv[1]=='pilot')
~~~~~~

<a id="src-terrace-clock-py"></a>
## terrace_clock.py

[回到本节](README.md)

~~~~~~python
"""The extra waiting time can be folded into a *stationary* transfer.
After release of the block all groups use the same vertical sequence."""
from terrace_high import *
from terrace_scuttle import shapeQ
def fixedClockT(s):
    s=chan.inject(s,'inline int offset(){return debt[min(day,until)];}','inline int offset(){return debt[min(max(0,day-1),until)];}')
    s=between(s,'void bank(int x,int y,int q,Sky b){', 'void drive(){', '''void bank(int x,int y,int q,Sky b){
    int dist=offset();
    chart=dist+1;
    const int delta=dist-debt[min(max(0,day-2),until)];
    req(delta>=0&&delta<=3,"motion");
    const bool slab=x>=92&&x<=116&&y>=136+dist-delta&&y<=170+dist;
    int drift=(slab?delta:0)+(b.kick?delta:0);
    if(b.kick)b.kick--;
    if(!drift){if(fit(x,y,b))paid(x,y,q,b,false,false);return;}
    b.ay=max<int>(b.ay,Q/2);b.by=max<int>(b.by,Q/2);
    bool floor=false;
    for(int j=0;j<=drift;j++){
        int f=y+j;if(f>245||rooms[0][f][x].in[0])break;
        floor|=at(x,f).floor;
        if(j)b.freeY();
        Sky c=b;
        if(fit(x,f,c))paid(x,f,q,c,j&&floor,j);
    }
}
void horizontal(int x,int y,int q,Sky a){
    chart=offset()+1;physX(x,y,q,a);
}
void vertical(int x,int y,int q,Sky a){
    chart=offset()+1;physY(x,y,q,a);
}
''')
    return s
def closureT(s,wait=24):
    s=chan.inject(s,'void settle(int x,int y,int q,Sky a){','''bool held=false;
void settle(int x,int y,int q,Sky a){
    if(held&&(x!=116||y<137||y>170))return;''')
    s=chan.inject(s,'constexpr char entryType=', '''void pauseRoll(){
    req(day==12,"hold day");
    Tank a,b;
    auto *l=src,*all=dst;
    src=all;dst=&a;held=true;
    for(int j=1;j<=WAITNUM;++j){
        drive();
        for(auto &p:dst->z)all->put(p.id,p.a,0);
        if(dst->z.empty())break;
        src=dst;dst=dst==&a?&b:&a;
    }
    src=l;dst=all;held=false;
}
constexpr char entryType='''.replace('WAITNUM',str(wait)))
    return chan.inject(s,'        drive();\n        cout<<day', '        drive();if(day==12)pauseRoll();\n        cout<<day')
def spillT(colors='plain',grant=1,wait=24):
    s=fixedClockT(recT(colors))
    s=closureT(s,wait)
    if grant==0:s=chan.inject(s,'a.charged=1;a.clk=12;a.refund=12;', 'a.charged=0;a.clk=12;a.refund=12;')
    return s
def snapT(v):
    n,m,k,d=v.split('.')
    pilotT('flow.'+v,int(n),int(m),spillT(k,int(d)),False,False,limit=473)
if __name__=='__main__':
    for v in sys.argv[1:]:snapT(v)
~~~~~~

<a id="src-terrace-dam-py"></a>
## terrace_dam.py

[回到本节](README.md)

~~~~~~python
from terrace_squash import *
def levyT(key):
    if key.startswith('water'):
        name=key[5:]
        n,m,s=floodT(name,'red')
        i=int(name[1:])
        return n,m,s,'dike.'+name,key[:6]+str(i-1) if i else None, True
    return postsT(key)
def issuerT(k,save=False,flag=None):
    return despatchT(k,levyT,save=save,flag=flag,red=guardT if k.startswith('water') else redH)
if __name__=='__main__':
    need(sys.argv[1]in ['mark','test'],'mode')
    for k in sys.argv[2:]:issuerT(k,sys.argv[1]=='mark')
~~~~~~

<a id="src-terrace-dates-py"></a>
## terrace_dates.py

[回到本节](README.md)

~~~~~~python
"""Provisional timing probes only.  Film-search does not assert full length
on a death.  Short tests must stop on time or fail."""
from terrace_ebb import *
def activateT(y,deadline):
    s=alarmT(3)
    s=chan.inject(s,'x==116&&y>=137&&y<=170&&(q==C|| (q==N&&a.d>=0))',
        f'x==116&&y>=137&&y<=170&&q<=C&&(a.charged||(day<={deadline}&&y<{y}))')
    return s
def probeDateT(k):
    n,y,d=map(int,k.split('.'))
    return pilotT('date.'+k,n,64,activateT(y,d),True)
if __name__=='__main__':
    for v in sys.argv[1:]:probeDateT(v)
~~~~~~

<a id="src-terrace-diff-py"></a>
## terrace_diff.py

[回到本节](README.md)

~~~~~~python
from terrace_rain import *
def freezeT(q):
    s=redH(lanternT(q,True))
    need(s.encode()==(LAY/(q+'.cpp')).read_bytes(),'byte code')
    with tempfile.TemporaryDirectory(dir=TER)as u:
        d=Path(u);f=d/'grid';f.write_bytes(geom12().encode())
        b=chan.hall.compile(d,s)
        r=wsl(b,f,'66','64','0',TP/(q+'.bin'),'-',timeout=166)
    log=TER/f'{q}-{time.time_ns()}.diff'
    log.write_bytes(r.encode())
    o=stripH('new',r)
    a=stripH('base',(TP/(q+'.out')).read_text())
    print(log.name)
    print([(i+1,[(j,x,y)for j,(x,y)in enumerate(zip(s,t)) if x!=y])for i,(s,t)in enumerate(zip(o,a))if s!=t][:5])
if __name__=='__main__':freezeT('flash0')
~~~~~~

<a id="src-terrace-dike-py"></a>
## terrace_dike.py

[回到本节](README.md)

~~~~~~python
"""Single first plate from the most generous possible supplier. An
untrusted compression only covers times *after* the stationary closure."""
from terrace_fold import *
def gaugeT(s,role):
    s=chan.inject(s,'void selectDay(){','extern bool held;\nvoid selectDay(){\n    if(held)return;')
    s=chan.inject(s,'for(int t=stopAt;t>0;t--){', '''for(int t=stopAt;t>0;t--){
        if(t<=13){
            auto &v=kept[t-1];v=dag[t].plane;
            sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
            continue;
        }''')
    if role=='pilot':
        s=chan.inject(s,'        drive();if(day==12)pauseRoll();','''        drive();if(day==12){
            bool v=recordArcs;recordArcs=false;pauseRoll();recordArcs=v;
        }''')
    return s
def guardT(s):
    # redH uses the stream of unmerged contributions. The closure
    # explicitly propagates the flag at unions, not merely at writes.
    s=redH(s)
    return su.overlay(s,[
       ('void masks(){','void masks(){\n    if(held)return;'),
       ('if(!support.empty()&&day>=2&&support[stamp(', 'if(!held&&!support.empty()&&day>=2&&support[stamp('),
       ('for(auto &p:dst->z)all->put(p.id,p.a,0);', 'for(auto &p:dst->z)all->put(p.id,p.a,p.prev);')])
def floodT(k,role):
    split=k[0];z=k[1:]
    first=split in ('O','C')
    b=30 if split=='P'else 28
    s=mapJT(rewrapT(spillT('plain',int(not first))),b)
    if first:s=chan.inject(s,'    for(int y=137;y<=170;++y)','    for(int y=156;y<=170;++y)')
    m=64
    if z=='0':pass
    elif z=='1':s=colorT(s,'hill')
    elif z=='2':s=colorT(s,'vapor')
    elif z=='3':s=colorT(s,'vapor');m=69
    else:raise ValueError(k)
    return 112-b,m,gaugeT(s,role)
def trialFloodT(k):
    n,m,s=floodT(k,'pilot')
    j=int(k[1:])
    return pilotT('dike.'+k,n,m,s,False,True,TP/('dike.'+k[0]+str(j-1)+'.bin')if j else None,limit=518)
if __name__=='__main__':
    for k in sys.argv[1:]:trialFloodT(k)
~~~~~~

<a id="src-terrace-ebb-py"></a>
## terrace_ebb.py

[回到本节](README.md)

~~~~~~python
from terrace_weather import *
def sluiceT(k):
    if k.startswith('narrow'):
        age,style=k[6],int(k[7])
        b=28 if age=='E'else 30
        need(age in 'EL','age')
        s=earlyT('vapor') if b==28 else laterT()
        mode=64
        if style==1:mode=69
        if style==2:mode=65
        if style==3:mode=197
        if style==4:mode=323
        if style not in range(5):raise ValueError(style)
        return 112-b,mode,gaugeT(tollT(s,b),'red'),None,'waterA2',False
    return levyT(k)
def checkDamT(k,save=False,flag=None,trial=False):
    if trial:
        n,m,s,_,p,_=sluiceT(k)
        need(p=='waterA2','pilot')
        return pilotT(k,n,m,s,True,False,TP/'dike.A2.bin',limit=490)
    return despatchT(k,sluiceT,save=save,flag=flag,red=guardT if k.startswith(('water','narrow')) else redH)
if __name__=='__main__':
    need(sys.argv[1]in ['mark','test','pilot'],'mode')
    for k in sys.argv[2:]:checkDamT(k,sys.argv[1]=='mark',trial=sys.argv[1]=='pilot')
~~~~~~

<a id="src-terrace-edge-py"></a>
## terrace_edge.py

[回到本节](README.md)

~~~~~~python
"""Certification of the first rider alphabet, independent of Iris's
subsequent hulls. Don't replace an after-update contact by a guessed
one-frame-earlier side contact: explicitly check the three alternatives."""
from terrace_faces import *
from terrace_terms import alarmT
def activationsT():
    p=listT()
    a=transferT()
    proof=[]
    for i,(_,X,b,t)in enumerate(ST):
        y=b-13
        x=X-(16 if i==0 else 24)
        need(p[f'{i},6,-']==[[b-5,t-1]] and p[f'{i},11,-']==[[b-10,t-1]],'east')
        if i!=1:need(all(not p[f'{i},{h},+']for h in (6,11)),'embedded')
        need(a[X]==[((x,0,1),[[y,y+2]])]+[((X,0,d),[[y+3,t+4]])for d in (-1,0,1)],'frames')
        # At an intact side the first pixel towards the west blocks;
        # to the east there is no blocker. WSR cannot remain stored.
        need(all(not faceT(X-1,z) and faceT(X+1,z) and faceT(X+1,z,6)
                 for z in range(y+3,t+5)),'first shift')
        need(all(faceT(x+1,z) and faceT(x+1,z,6) for z in range(y,y+3)),'pre wall')
        # To arrive at x from the west with significant positive
        # speed the H sweep needs the previous pixel IN THE SAME BODY.
        # If the upward V sweep then bumps, that same body can hit
        # neither ceiling. A successful corner leaves vy negative.
        short=[]
        for h in (6,11):
            contact=[]
            for z in range(y-5,y+10):
                if not(faceT(x,z,h)and faceT(x-1,z,h)):continue
                need(z<y,'left edge')
                free=all(faceT(x,z+d,h)for d in range(1,6))
                need(free,'bump')
                contact.append(z)
            short.append(contact)
        # No stored east speed from the last H bump at x, or surviving
        # a whole extra update from a neighbouring east contact.
        old=[]
        for z in range(y-13,y+20):
            for c in range(x-15,x+16):
                for h in (6,11):
                    if faceT(c,z,h)and not faceT(c+1,z,h):
                        old.append((c,z,h))
                        need(i==1 and c<=116 and z>=2856,'old deposit')
        need((325+4*41)*1201*16667<10*10**9,'prior move')
        # 10 for an intentionally overpaid prior movement and at most
        # five for a correction. If there is a grounded unduck advance
        # from rest, the subsequent N movement is instead <=4.
        need(X-x-5>=11 and (400+41)*16667<8*10**6,'cross distance')
        proof.append(dict(body=x,h=y,old=old,eligible=short))
    return dict(faces=p,contact=a,origins=proof)
def priorT(k):
    s=alarmT(k)
    return chan.inject(s,'x==116&&y>=137&&y<=170&&(q==C|| (q==N&&a.d>=0))',
        'x==116&&y>=132&&y<=170&&(q==C|| (q==N&&a.d>=0))')
if __name__=='__main__':print(activationsT()['origins'])
~~~~~~

<a id="src-terrace-faces-py"></a>
## terrace_faces.py

[回到本节](README.md)

~~~~~~python
"""Local proof obligations at the first contact.  Coordinates local X and world g."""
from terrace_words import *
import functools
ST=((92,116,2760,2784),(116,148,2848,2888),(188,220,2816,2848))
@functools.cache
def faceT(x,g,h=11):
    return atW(x+3400,g,h)and all(not(a<x<b and l-h<g<u)for a,b,l,u in ST)
def listT():
    tree=collections.defaultdict(list)
    for j,(l,r,b,t)in enumerate(ST):
        for h in (6,11):
            for x in range(l+1,r):need(not atW(x+3400,t,h),'open top')
            for side,x in [('+',l),('-',r)]:
                tree[(j,h,side)]=rangesW([g for g in range(b-h+1,t)if atW(x+3400,g,h)])
    return {','.join(map(str,k)):v for k,v in tree.items()}
def transferT():
    # State at ClimbTrigger (standing); standing collider in both
    # main sweeps. Expose every possible step before the X sweep.
    # Reporting both signs includes v=0 nudge displacements.
    results={}
    for j,(_,X,b,t)in enumerate(ST):
        contacts=collections.defaultdict(set)
        for h in range(b-17,t+10):
            for x0 in range(12,421):
                if not faceT(x0,h)or faceT(x0-1,h):continue
                start={h}
                if 109<=x0<=123 and 2793<=h<2808:start.add(h+1)
                if not faceT(x0,h-3)or 109<=x0<=123 and 2808<=h<=2810:start.update((h-i for i in range(1,4)))
                for g0 in start:
                    if not faceT(x0,g0) or g0+3<b-10 or g0-5>=t:continue
                    for d in (-1,0,1):
                        # At most 5 columns of correction towards movement;
                        # even if stopped, give 5 columns in either direction.
                        for q in range(X-5,X+6):
                            if (q-x0)*d<0 or (not d and q!=x0):continue
                            if not all(faceT(z,g0)for z in range(min(q,x0),max(q,x0)+1)):continue
                            upper=g0
                            if q==X:upper=g0+3
                            else:
                                if (q-X)*d>0 and faceT(q+d,g0):continue
                                H=q
                                while upper<g0+3 and faceT(H,upper+1):upper+=1
                                if upper==g0+3:continue
                                upper+=1
                            if upper<b-10:continue
                            contacts[x0,h-g0,d].add(h)
        results[X]=[(k,rangesW(sorted(v)))for k,v in sorted(contacts.items())]
    return results
if __name__=='__main__':
    print(listT())
    for k,v in transferT().items():print(k,v[:15],len(v))
~~~~~~

<a id="src-terrace-film-py"></a>
## terrace_film.py

[回到本节](README.md)

~~~~~~python
"""Original perturbations: every realized hold length, a second
simultaneous moving stone, and a negative touch control."""
from terrace_screen import *
def cartonsT():
    by={f'l{i:02}':shortH(i)+['47,R,J']for i in range(11,51)}
    h=shortH()+['12,L,G,J','7,L,G,K','16','19,R,J','14,U,X']
    by.update({f'a{i:02}':h+[f'{i},L,G','54,R,J']for i in [12,14,22,38,54]})
    by.update({f'b{i:02}':g.ROW[17][:7]+['25,R,K','7,R,G,J',f'{i},R,G,K',f'{18-i},L,K','64,L,G']for i in range(1,6)})
    return {'ordinary':g.ROW[17],**by}
def replayT(write=False):
    need(sh(m.game('12'))=='292d4a4a55efbc8b89a467135d39bcd397c50ef1629452a0b5cb503b50a149eb','source')
    raw=cartonsT()
    info=[]
    found=collections.defaultdict(set)
    root={21:(3516,2784),6:(3548,2888),9:(3620,2848)}
    expectA=[126,126,126,126,126]
    expectB=[91,91,92,95,None]
    for key,(r,z) in zip(raw,pathT(list(raw.values())),strict=True):
        h=key[0];num=0 if h=='o'else int(key[1:])
        need(r['stop']==('room' if h=='o'else 'death'if key=='b05'else 'done'),'control '+key)
        frames=len(r['frames']);t=int(r['times'][-1]//170000)
        need(frames<=len(g.sim.expand(raw[key]))and t<=frames,'length')
        if key!='b05':need(frames==len(g.sim.expand(raw[key])),'carried all')
        require=21 if h=='l'else 6 if h=='a'else 9 if h=='b'else 0
        entry=[]
        for q,(X,G) in root.items():
            car=r['tracked'][f'Celeste.FallingBlock@12#{q}']
            shift=[(t//170000,y+G)for t,(_,x,y)in zip(r['times'],car,strict=True)]
            motion=next((d for d,y in shift if y),None)
            p=next((i for i,(x,y,_,d,k,*_)in z.items()if k=='Climb'and round(x)==X),None)
            if q==require:
                if q==21:
                    need(p==(None if num==11 else 49)and motion==(None if not p else p+15+min(max(num-24,0),24)),'low '+key)
                if q==6:need((p,motion)==(126,141+min(24,max(0,num-24))),'high6')
                if q==9:
                    need(p==expectB[num-1]and motion==(None if not p else p+39),'high9')
            if h=='a'and q==21:need((p,motion)==(49,64),'joint low')
            if motion:
                need(p and p+15<=motion<=p+39,'phase '+key)
                w=motion-p-15
                found[q].add(w)
                # The observer sees the new placement at the end of
                # P_t,S_t; the next main sweep sees it from P_(t+1).
                target=shift_table(60,0)
                for d,y in shift:
                    if d-p-w>37+(11 if q==21 else 0):continue
                    need(y==target[max(0,d-p-w)],str((key,d,y,p,w)))
                entry.append([q,p,w,motion,round(-z[p][1]),len(shift),shift[-1][-1]])
            else:need(not p,'stationary '+key)
        info.append([key,r['stop'],t,frames,entry])
    need(info[0][1:]==['room',135,147,[]] and found[21]==set(range(25))and
        sorted(found[6])==[0,14,24] and found[9]=={24},'witnesses')
    need(info[-2][-1][0][4]==2806 and info[-1][-1]==[],'sharp edge')
    doc=dict(source=sh(m.game('12')),inputs=raw,events=info,holds={i:sorted(t)for i,t in found.items()})
    keep(TER/'calibration.json',doc,write)
    return doc
if __name__=='__main__':print(replayT('--write'in sys.argv)['holds'])
~~~~~~

<a id="src-terrace-fold-py"></a>
## terrace_fold.py

[回到本节](README.md)

~~~~~~python
"""Coarse upper side. Remove a remote *lower* Hop at x=220 via
the inherited 3614 radius, not by just zeroing the force field."""
from terrace_ring import *
def upperA(s,k='light'):
    # All merges are componentwise hulls. Preserve dash classes
    # and clocks, the sign of the marker, and phases of the update.
    if k=='light':
        tmp='''    if(y<=154){
        key&=~((K(1)<<21)|(K(1)<<62));
        if(q<=C){
            key&=~(K(63)<<22);
            key|=(K(a.u<=0?0:a.u<=6300?1:2)<<22);
        }
    }
'''
    elif k=='bulk':
        tmp='''    if(y<=169){
        key&=~((K(1)<<21)|(K(1)<<62));
        if(q<=C)key&=~(K(63)<<22);
    }
'''
    elif k=='full':return s
    else:raise ValueError(k)
    j=s.index('    return key;',s.index('K address('))
    return s[:j]+tmp+s[j:]
def curbT(s):
    # Start of the east strip.  Any later last crossing must cost at
    # least d+15, independent of which high stone has fallen.
    s=chan.inject(s,'    int n=stopAt-day;','''    if(day<38&&(x<231||(x<269&&g>=2760))&&g>2730+14*(38-day))return;
    int n=stopAt-day;''')
    return s
def orderT(s):
    # A height cone for an active pointer from #21 and a disjoint
    # horizontal radius. #9 has an attached spike (check it separately).
    s=chan.inject(s,'        a.kick=13;a.charged=1;', '        a.kick=x==220?0:9;a.charged=1;')
    s=chan.inject(s,'    if((x==116||x==148||x==188||x==220)&&y<=114+far())s.kick=13;',
       '''    if((x==116||x==148)&&y<=42+far()&&day>=3)s.kick=13;''')
    s=chan.inject(s,'y<=t.top+width+t.height+10)direct=3;', 'y<=t.top+width+t.height+10)direct=max(direct,min(3,width));')
    return s
def upperJointT(k):
    s=curbT(orderT(mapJT(shutterT(13),61)))
    return upperA(s,k)
if __name__=='__main__':
    for k in sys.argv[1:]:
        pilotT('fold.'+k,51,64,upperJointT(k),False,False,limit=504)
~~~~~~

<a id="src-terrace-head-py"></a>
## terrace_head.py

[回到本节](README.md)

~~~~~~python
"""Time-aware floor: after paid 100, even a new low-platform credit
plus fourteen movements cannot admit a second-room reading by 114.
Test the same 114 date, not an easier price."""
from terrace_wave import *
def brakeT(s,b,z=114):
    s=mapJT(s,b,z)
    s=chan.inject(s,'max(2744,2921-y)*1000','(2921-y)*1000')
    return chan.inject(s,'max(2744,g+1)*1000', '(g+1)*1000')
def veilT(key):
    b,s=mapWaveT(key)
    v=brakeT(s,b)
    return 112-b,64,v
def pilotVeilT(k):
    n,m,s=veilT(k)
    return pilotT('veil.'+k,n,m,s,k=='resp',False,limit=500)
if __name__=='__main__':
    for k in sys.argv[1:]:pilotVeilT(k)
~~~~~~

<a id="src-terrace-high-py"></a>
## terrace_high.py

[回到本节](README.md)

~~~~~~python
from terrace_low import *
def uplandT(guard=0,marked=True):
    s=statT(3)
    roots='''constexpr char entryType='V';
void launch(){
    blank=false;
    for(int x:{148,188,220})for(int y=37;y<=114;y++)for(int q:{N,C})for(int tag:{0,1}){
        if(x==148?y>82:y<73)continue;
        if(rock(x,y))continue;
        Sky a{};a.either();a.mark=tag;a.freeX();a.freeY();
        a.fresh(170*XS);a.u=160*YS;a.d=240*YS;
        if(q==C){a.vx(0);a.u=45*YS+2;a.d=80*YS+2;}
        else for(int i=0;i<4;i++)(x==188?a.wr[i]:a.wl[i])=HI;
        a.charged=1;a.clk=12;a.refund=12;a.hop=1;
        a.grace=5;a.jump=11;a.high=14;a.half=11;
        a.attack=a.extra=a.i2=18;
        src->put(address(x,y,q,a,0),a,0);
    }
}
'''
    return between(s,'constexpr char entryType=','#ifndef PROFILE',roots)
def resumeRuleT(m,q=False):
    parts={'sweep':'''    if(day<=25)flags|=1+2+8+128+256;
    if(x>=98)flags|=1+2+4+128;
    if(channel>=1000)key|=K(min(20,channel/140))<<56;
    if(y>140&&day>=24&&channel>=1200)flags|=8;
'''}
    su.rules['sweepT']=parts[m]
    return su.pcode(statT(3 if not q else 4),'sweepT')
if __name__=='__main__':
    for n in sys.argv[1:]:pilotT('upper0.'+n,int(n),64,uplandT())
~~~~~~

<a id="src-terrace-joint-py"></a>
## terrace_joint.py

[回到本节](README.md)

~~~~~~python
"""Treat the first cold height of 12a as part of the 12 invoice.
No suffix labels of 12 are assumed to be reachable or equivalent."""
from terrace_shutter import *
def jointT(s,base=0,total=114,all_seams=False):
    # Any useful last crossing from west to east through the D cut
    # occurs at or before total - 15. After that stay strictly on the east.
    n=total-base
    a='' if not all_seams else 'day>'+str(n-15)+'&&'
    s=chan.inject(s,'    terminal();\n    if(victory<0)',
        f'''    if({a}max(2744,2921-y)*1000+4001*({n+1}-day)<2797000)return;
    terminal();
    if(victory<0)''')
    s=chan.inject(s,'    int n=stopAt-day;',f'''    if(day>={n-15}){{
        if(x<231||(x<269&&g>=2760))return;
        if(max(2744,g+1)*1000+4001*({n}-day)<2797000)return;
    }}
    int n=stopAt-day;''')
    if 'return debt[max(day-1,0)];' in s:
        s=su.overlay(s,[('    req(day>=0 && day<=38,"calendar");','    req(day>=0 && day<=51,"calendar");'),
               ('return debt[max(day-1,0)];','return debt[min(37,max(day-1,0))];')])
    return s
def dryT(z):
    d={}
    s,m=statT(),64
    if z==1:s=currentT(3,'east')
    if z==2:s,m=currentT(3,'cover'),69
    if z==3:s=resumeRuleT('sweep')
    return s,m
def mapJT(s,base,total=114):return jointT(s,base,total,True)
def checkJT(z):
    val=int(z);s,m=dryT(val);prior=TP/('mesa.'+str(val-1)+'.bin')if val else None
    return pilotT('mesa.'+z,112,m,mapJT(s,0),False,True,prior,limit=520)
if __name__=='__main__':
    for z in sys.argv[1:]:checkJT(z)
~~~~~~

<a id="src-terrace-lamps-py"></a>
## terrace_lamps.py

[回到本节](README.md)

~~~~~~python
"""Do not look at a previous chart to decide a WSR posture
split. Determine the map, displacement and fitting leg FIRST."""
from terrace_rain import *
def switchT(s):
    i=s.index('    use(b);',s.index('void bank('))
    j=s.index('    if(!offset())',i)
    body=s[i:j]
    need('b.leg&&b.i1'in body and body.count('bank(')==1,'leg')
    s=s[:i]+s[j:]
    p=s.index('    use(b);',s.index('void paid('))
    return s[:p]+chan.inject(body,'bank(x,y,q,r);','paid(x,y,q,r,support,optional);')+s[p:]
def lampRawT(k):
    if k=='recheck':return switchT(beaconT(4,40))
    need(k.startswith('lamp'),'lamp')
    n=int(k[4:])
    return switchT(lanternT('flash'+str(n),True))
def lampT(k):
    if k=='recheck':return 40,64,lampRawT(k),None,None,False
    if k=='stop63':return 63,64,lampRawT('lamp3'),None,'lamp2',False
    if k.startswith('lamp'):
        n=int(k[4:])
        return 66,64,lampRawT(k),k,'lamp'+str(n-1)if n else None,True
    return bridgeRoofT(k)
def pilotLampT(k):
    i=int(k[4:]);p=TP/('lamp'+str(i-1)+'.bin')if i else None
    return pilotT(k,66,64,lampRawT(k),False,True,p,limit=489)
if __name__=='__main__':
    for k in sys.argv[2:]:
        if sys.argv[1]=='pilot':pilotLampT(k)
        else:despatchT(k,lampT,save=sys.argv[1]=='mark')
~~~~~~

<a id="src-terrace-layer-py"></a>
## terrace_layer.py

[回到本节](README.md)

~~~~~~python
from terrace_stones import *
from terrace_scuttle import trappedT
LAY=TER/'audit'
def alarmT(k):
    # Keep all upper and lower poses until the pressure test itself.
    s=sensorT(k)
    return chan.inject(s,'    if(y>171+4*(stopAt-day)||y<137-8*(stopAt-day))return;','')
def staticBankT(q):
    if q=='east0':return 99,64,statT(),'cold99',None,True
    if q=='east1':return 99,64,currentT(3,'east'),'3.99.64.east','east0',True
    if q=='east2':return 99,69,currentT(3,'cover'),'air99','east1',True
    if q=='east3':return 99,64,resumeRuleT('sweep'),'sweep99','east2',False
    if q=='respawn':return 73,64,statT(4),'4.73.64.plain',None,False
    if q=='rescue':return 27,64,trappedT(),'clear27',None,False
    if q.startswith('test'):return 27,64,alarmT(int(q[-1])),None,None,False
    raise ValueError(q)
def despatchT(q,recipe=None,flag=None,save=False,verify=True,red=redH):
    import re
    anchor=time.monotonic()
    n,m,src,memo,prev,needmask=(recipe or staticBankT)(q)
    LAY.mkdir(exist_ok=True)
    locked=LAY/(q+'.entry.json')
    need(not(save and locked.exists()),'already issued')
    data=red(src)
    depositH(LAY/(q+'.cpp'),data.encode(),save)
    nets={}
    with tempfile.TemporaryDirectory(dir=TER) as u:
        d=Path(u);f=d/'grid';f.write_bytes(geom12().encode())
        def extract(k):
            if not k:return '-'
            z=LAY/(k+'.gz')
            if save and k==q and not z.exists():
                z.write_bytes(gzip.compress((TP/(memo+'.bin')).read_bytes(),mtime=0,compresslevel=4))
            b=gzip.decompress(z.read_bytes());dest=d/(k+'.mask')
            dest.write_bytes(b)
            nets[k]=[sh(z),sh(dest),sum(t for t,_,_ in pagesH(b))]
            return dest
        args=[f,str(n),str(m),'0',extract(q if needmask else None),extract(prev)]
        try:
            bin=chan.hall.compile(d,data)
            if flag:return flag(bin,args)
            out=wsl(bin,*args,timeout=508)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as exc:
            bad=TER/f'error-{q}-{time.time_ns()}.log'
            bad.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(bad.name,str(exc.stderr)[:408],str(exc.stdout)[-210:]);raise
    nums=stripH(q,out)
    if memo and save:
        rows=stripH(memo,(TP/(memo+'.out')).read_text())
        need(nums[:len(rows)]==rows and(len(rows)==len(nums)or rows[-1][4]==0),'different transfer '+q)
    last=out.splitlines()[-1].split()
    need(last[0]=='Cleared'and len(nums)==n and bool(int(last[-1]))==needmask,'cert')
    totals=dict(zip(last[::2],map(int,last[1::2]),strict=True))
    need(not needmask or totals['support']==nets[q][-1],'claims')
    dest=LAY/(q+'.out');depositH(dest,out.encode(),save)
    entry=dict(name=q,n=n,m=m,code=digestH(data.encode()),prior=prev,tables=nets,
           sum=totals,report=sh(dest),peak=max(max(z[1:5])for z in nums))
    keep(locked,entry,save)
    print(q,round(time.monotonic()-anchor,2),totals,flush=True)
    return entry
def marksT(step,args,recipe=None):
    need(step in ('mark','test'),'step')
    for k in args:despatchT(k,recipe,save=step=='mark')
if __name__=='__main__':marksT(sys.argv[1],sys.argv[2:])
~~~~~~

<a id="src-terrace-low-py"></a>
## terrace_low.py

[回到本节](README.md)

~~~~~~python
"""A static rider wall, before allowing any collapse. Price the falling change separately."""
from terrace_sensor import *
def mechanicalT():
    # Include all admissible low-stone phases in the read.
    s=landT(fixed12(3))
    s=chan.inject(s,'Meta rooms[2]',table12(80,0)+'Meta rooms[2]')
    s=tag12(build_table(s))
    s=periods12(s)
    s=chan.inject(s,'Sky r=b;r.tall();bank(x,y,q,r);b.shortOnly();','Sky r=b;r.tall();paid(x,y,q,r,support,optional);b.shortOnly();')
    s=accelerated(comparable(s))
    s=reset12(Scheme('post',80,64,s)).source
    s=compress_arcs(s)
    s=clearT(s,0)
    # Before a renewed pressure, current placement may effectively be
    # any.  Do not use a very fast reversed free wall credit near a crush.
    return s
def seriesT():
    return '''constexpr char entryType='Q';
void launch(){
    chart=1;blank=false;
    for(int y=137;y<=170;++y)for(int q:{N,C})for(int tag:{0,1}){
        int x=116;Sky a{};
        a.freeX();a.freeY();a.r=170*XS;a.l=HI;a.u=160*YS;a.d=240*YS;
        if(q==C){a.vx(0);a.u=45*YS+2;a.d=80*YS+2;}
        else for(int i=0;i<4;i++)a.wl[i]=HI;
        a.either();a.mark=tag;a.charged=1;a.clk=12;a.refund=12;a.hop=1;
        a.grace=5;a.jump=11;a.high=14;a.half=11;
        a.attack=a.extra=a.i2=18;
        src->put(address(x,y,q,a,0),a,0);
    }
}
'''
def recT(mod='plain'):
    s=mechanicalT()
    s=between(s,'constexpr char entryType=', '#ifndef PROFILE',seriesT())
    return keysT(s,mod)
def fireLow(v):
    n,m,k=v.split('.')
    pilotT('hotL.'+v,int(n),int(m),recT(k),True,False,limit=485)
if __name__=='__main__':
    for k in sys.argv[1:]:fireLow(k)
~~~~~~

<a id="src-terrace-pair-py"></a>
## terrace_pair.py

[回到本节](README.md)

~~~~~~python
"""Reconstruct P_t (not P_t plus the following slab motion) for
local oracle checks on genuine chapter-start descendants."""
from terrace_cliff import *
def pairsT(write=False):
    cal=read(TER/'calibration.json');K={k[0]:k[-1]for k in cal['events']}
    # Extend (do not replace) tests: stay for the displacement, or
    # temporarily leave contact so a formerly stationary grip later
    # receives a real displacement inside the purchase window.
    for a,h,n,m0,i in [('a-grip',cal['inputs']['a12'][:-2],21,6,[126,0]),
                    ('b-grip',cal['inputs']['b02'][:-1],13,9,[91,1])]:
        cal['inputs'][a]=h+[f'{n},L,G','3,R','30,L,G']
        K[a]=[[m0,*i,i[0]+i[1]+15,0,0,0]]
    for k,n in [('l-long',66),('l-hop',50)]:
        cal['inputs'][k]=shortH(n)+['36,L,G,U']
        K[k]=[[21,49,24,88,0,0,0]]
    jobs=[];tags=[]
    for k,w in K.items():
        if k=='ordinary'or not w:continue
        stone,on,n,change,_,frames,end=w[-1]
        physical=(len(g.sim.expand(cal['inputs'][k]))-({21:6,6:9,9:6}[stone]))
        stop=min(physical,on+(38 if stone!=21 else 65)+n*(stone==21))
        tape=g.sim.expand(cal['inputs'][k])
        # No request or freeze in these extracts. Take the full
        # prefixes from the same room source.
        extra={21:6,6:9,9:6}[stone]
        for t in range(on,stop+1):
            jobs.append(dict(inputs=g.sim.compress(tape[:t+extra]),player=True,time=True,rows='last',track=['FallingBlock']))
            tags.append((k,t))
    saved=[];counts=collections.Counter()
    prev=None
    for (k,t),r in zip(tags,m.bat('12',jobs),strict=True):
        stone,on,n,change,_,frames,end=K[k][-1]
        rel=t-on
        d=rel-min(max(0,rel-12),n)if stone==21 else rel
        need(r['stop']=='done' and r['time']==t*170000,'extract '+k)
        x0,y0,w,h={21:(3496,-2784,16,24),6:(3520,-2888,24,40),9:(3592,-2848,24,32)}[stone]
        p=r['player'];v=canonical(p)
        if p['forceMoveXTimer']>0 and p['forceMoveX']==0 and p['climbHopSolidPosition'][0]in (3520,3592):
            v[31]=m.S.clocks(p['forceMoveXTimer'])
        z=r['tracked'][f'Celeste.FallingBlock@12#{stone}'][-1][2]
        if rel==0:
            prev=None
            need(z==y0 and v[0]==x0+w+4 and v[2]==1,'rider')
        mov=0 if not rel else z-lasty
        need(0<=mov<=3,'curve')
        if p['currentLiftSpeed'][1]>0 and mov:
            # Check individual positive displacements before backing
            # out. No crush film is assumed to be a rider.
            need(v[2]==1 and v[0]==x0+w+4 and lasty<v[1]-mov<lasty+h+11 or
                  x0-4<v[0]<x0+w+4 and lasty==v[1]-mov,(k,t,stone,mov,v[:3],lasty))
            v[1]-=mov
            counts[str(stone)+'post']+=1
        if mov and rel<=38+(n+10 if stone==21 else 0):need(z==y0+shift_table(65,0)[max(0,rel-n)],'calendar')
        lasty=z
        v[0]-=3400;v[1]+=2920
        if prev is not None:
            counts[str(stone)+'rows']+=1
            saved.append([k,t,stone,d,0,*prev,*v])
        prev=v
    for stone in (21,6,9):need(counts[str(stone)+'post']>0,'moves')
    doc=dict(checks=dict(counts),extra={k:v for k,v in cal['inputs'].items()if '-'in k},samples=saved)
    keep(TER/'motion.json',doc,write)
    return doc
def sampledT(kind):
    if kind=='still':return statT()
    if kind=='low':return laterT()
    need(kind=='high','kid')
    s=ledgeT()
    # The price horizon is not a restriction on a one-step control.
    s=between(s,'    if(day>=38){','    int n=stopAt-day;','')
    return s
def examplesT(kind):
    if kind=='still':
        return [x for x,k in zip(read(P/'delta12/corrected.json')['samples'],
                         read(P/'delta12/extended.json')['which'],strict=True)if k[0]==0]
    return [v[3:]for v in read(TER/'motion.json')['samples']if (v[2]==21)==(kind=='low')]
def inspectPairT(kind,vary='actual'):
    src=sampledT(kind)
    if vary=='zero':
        if kind=='high':src=chan.inject(src,'int shift=direct+(b.kick?3:0);','int shift=direct*0;')
        else:src=chan.inject(src,'int drift=(slab?delta:0)+(b.kick?delta:0);','int drift=(slab?delta:0)*0;')
    v=examplesT(kind)
    s=m.probe_code(src)
    s=chan.inject(s,'if(w.y<=EV){','if(w.x>=421){')
    mode=[69,64][kind!='low']
    with tempfile.TemporaryDirectory(dir=TER)as q:
        d=Path(q);grid=d/'grid';grid.write_bytes(geom12().encode())
        a=d/'steps';a.write_bytes(''.join(' '.join(map(str,[i,*f]))+'\n'for i,f in enumerate(v)).encode())
        try:
            result=wsl(chan.hall.compile(d,s),grid,a,str(mode),'full',timeout=53)
        except(subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
            z=TER/f'motion-{kind}-{time.time_ns()}.log'
            z.write_text(str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(z.name,str(exc.stderr)[:340]);raise
        summary=result.splitlines()[-1].split()
        print(kind,vary,summary)
        if not (summary[0::2]==['tested','miss','terminal']and
                int(summary[1])==len(v) and (int(summary[3])==0)==(vary=='actual')):
            z=TER/f'miss-{kind}-{time.time_ns()}.log'
            z.write_text(result,encoding='utf8')
            print(z.name,*result.splitlines()[:3]);raise ValueError('motion')
    return [kind,vary,*map(int,summary[1::2]),digestH(s.encode())]
if __name__=='__main__':
    for v in sys.argv[1:]:
        if v=='--write':print(pairsT(True)['checks'])
        elif v=='--check':print(pairsT(False)['checks'])
        else:inspectPairT(*v.split(':'))
~~~~~~

<a id="src-terrace-pilot-py"></a>
## terrace_pilot.py

[回到本节](README.md)

~~~~~~python
from terrace import *
def landT(s):
    s=axisH(s)
    return s
def clearT(s,spawn):
    # Static probes. Extra observations reserved for the dated falling branch.
    s=chan.inject(s,'    if(false){','    if(false){')
    s=between(s,'    census(0,x);','    trans[2]++;','''    census(0,x);
    if(x>=165)census(1,x);
    if(x>=180&&g>=2744)census(2,x);
    if(x>=221&&g<=2730)census(3,x);
    if(x>=231&&g<=2730)census(4,x);
    if(x>=325&&g>=2712)census(5,x);
    if(x>=325&&a.charged)census(6,x);
    if(x>=165)census(7,max<int>(a.r,a.wr[0]));
    if(x>=231&&g<=2730)census(8,max<int>(a.r,a.wr[0]));
    if(x>=231&&g<=2730&&a.charged)census(9,x);
    int n=stopAt-day;
    if(x<=164&&max(g,2697)+3+4*n<2752)return;
    if(x<421&&n<=24){
        int u=max({325*XS,int(a.r),int(a.wr[0])}),k=n<=12?148:179;
        if(u<HI&&(421-x-8*n)*72000>k*n*(2*u+246*(n+1)))return;
    }
''')
    return s
def keysT(s,mode):
    h='''    if(y>128&&x>80&&x<=335){
'''
    if mode=='speed':h+='''        key|=K(clamp((int(max(a.r,a.wr[0]))-430)/195,0,13))<<56;
'''
    elif mode=='tilt':h+='''        key|=K((a.r<0?0:a.r<=840?1:a.r<=1300?2:3))<<57;
        key|=K(a.wr[0]>0)<<59;
        key|=K(a.d>=0)<<60;
'''
    elif mode=='cool':h+='''        if(q<=C)key|=K(min(6,(int(a.clk)+1)/2))<<56;
        key|=K(a.d>=0)<<59;
        key|=K(a.r>130*XS)<<60;
'''
    elif mode!='plain':raise ValueError(mode)
    return chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;',h+'''    }
    if(day<=6)key|=K(inlet)<<63;''')
def statT(spawn=3,kind='plain'):
    return keysT(clearT(landT(compress_arcs(fixed12(spawn))),spawn),kind)
TP=TER/'tmp'
def pilotT(name,n,mode,s,hist=True,lens=False,prior=None,extra=None,limit=444):
    return trialsH(name,n,mode,s,False,lens,prior,hist,limit,folder=TP,footprint=geom12(),extra=extra)
def startT(k):
    sp,n,m,kind=k.split('.')
    return pilotT(k,int(n),int(m),statT(int(sp),kind))
if __name__=='__main__':
    for p in sys.argv[1:]:startT(p)
~~~~~~

<a id="src-terrace-progress-py"></a>
## terrace_progress.py

[回到本节](README.md)

~~~~~~python
from terrace_pilot import *
def currentT(k=3,kind='east'):
    s=statT(k)
    r={
    'east':'''    if(x>96&&y>137){
        key|=K(clamp((int(max(a.r,a.wr[0]))-900)/290,0,8))<<56;
        key|=K(a.d>=0)<<60;
    }''',
    'lo':'''    if(x>62&&y>143){
        key|=K(clamp((int(max(a.r,a.wr[0]))-1035)/140,0,15))<<56;
    }''',
    'cover':'''    if(x>128&&y>152){
        key|=K(clamp((int(max(a.r,a.wr[0]))-505)/210,0,11))<<56;
        key|=K(a.wr[0]>0)<<60;
    }''',
    'latest':'''    if(x>134&&y>149){
        key|=K(clamp((int(max(a.r,a.wr[0]))-465)/170,0,13))<<56;
        key|=K(a.d>=0)<<60;
    }
    if(x>146&&x<286){
        key|=K(a.i1+2*a.leg)<<48;
        key|=K(a.wr[0]>0)<<50;
        if(q<=C)key|=K(min(6,(int(a.clk)+1)/2))<<51;
    }
'''
    }[kind]
    return chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;',r+'\n    if(day<=6)key|=K(inlet)<<63;')
def progT(rule):
    k,t,m,f=rule.split('.')
    return pilotT(rule,int(t),int(m),currentT(int(k),f),False,True,TP/'cold99.bin',limit=523)
if __name__=='__main__':
    for v in sys.argv[1:]:progT(v)
~~~~~~

<a id="src-terrace-rain-py"></a>
## terrace_rain.py

[回到本节](README.md)

~~~~~~python
"""A prefix on a wide horizon can supply a later and more precise
downstream calendar, even though the exit predicate is strengthened."""
from terrace_roof import *
def barT(r):
    need(61<=r<=72,'trigger charge')
    s=ledgeT()
    old=tollT(shutterT(13),61)
    new=tollT(shutterT(13),r)
    for a,b in zip(old.splitlines(),new.splitlines(),strict=True):
        if a!=b:s=chan.inject(s,a,b)
    s=chan.inject(s,'day<38&&(x<231||(x<269&&g>=2760))&&g>2730+14*(38-day)',
               f'day<{99-r}&&(x<231||(x<269&&g>=2760))&&g>2730+14*({99-r}-day)')
    s=ceilingT(s,r)
    s=chan.inject(s,'    terminal();\n    if(victory<0)', '''    cerr<<"breach "<<day<<" x,y="<<x<<" "<<y<<" dir="<<q<<" v="<<a.r<<" "<<a.u<<" "<<int(a.charged)<<"\\n";
    terminal();
    if(victory<0)''')
    return s
def priceT(tag):
    k=int(tag[4:]);s=barT(k)
    if tag.startswith('mist'):
        s=chan.inject(s,'    return key;','''    if(day>=27&&x>=230&&y>=144){
        key|=K(clamp((int(max(a.r,a.wr[0]))-1600)/360,0,9))<<56;
        key|=K(a.d>=0)<<60;
    }
    return key;''')
    else:need(tag.startswith('wind'),'stem')
    return rainT(s),64
def paidRainT(tag,save=False):
    return splitT(tag,1,priceT,save,ends=(0,26,112-int(tag[4:])),stem='weather')
if __name__=='__main__':
    need(sys.argv[1]in('test','mark'),'mode')
    for q in sys.argv[2:]:paidRainT(q,sys.argv[1]=='mark')
~~~~~~

<a id="src-terrace-reach-py"></a>
## terrace_reach.py

[回到本节](README.md)

~~~~~~python
"""Post-99 edge guard: for *any* real path, distinguish a new
direction from a possibly much later payment by that direction.
Move each previous payment as far right as the next request permits."""
from terrace_book import *
from fractions import Fraction
def radialT():
    def cap(n,limit):
        results=[]
        for j in range(limit+1):
            r=Fraction(325);p=0
            # Give an initial old marker even when none is present.
            # The last two upper slots may coincide; this is intentional.
            stamps=[n-12*i for i in reversed(range(j))]+[n]
            need(min(stamps)>=0,'timing')
            for u in stamps:
                r=(r+(u-p)*41)*Fraction(1201,1000);p=u
            extra=r*Fraction(16667,10**6)
            a=(extra.numerator+extra.denominator-1)//extra.denominator+8
            need(a<=285 and r<16600,'range')
            results.append([j,stamps,[r.numerator,r.denominator],a])
        return results
    upper=cap(112-5,(112-13)//12+1)
    regen=cap(112-26,(112-26-2)//12+1)
    need(3820+285+8<4144 and 3412-285-8>=3088,'chamber')
    need(border('12a')==(3828,4140,2680,3024),'right')
    need(not any(atlas()[2][x].get('dummy',False)for x in ('12a','12z')),'nonempty')
    need(all(atW(x,g,y) for y in [6,11]for g in range(2720,2793-y)for x in range(3813,3844)),'portal')
    return dict(source=upper,renewed=regen)
def inspectT():
    old,refs=extendedRefsT()
    return dict(parent=old,engine=refs,grid=digestH(geom12().encode()),
      timeline=machineT(),actors=fallT(),faces=activationsT(),gate=gatesT(),
      ceiling=ledgeRoofT(),hop=oldContactT(),separation=sealT(),wint=westT(),
      projection=radialT(),cross=datesT())
if __name__=='__main__':print(inspectT()['projection']['source'][-1])
~~~~~~

<a id="src-terrace-rescue-py"></a>
## terrace_rescue.py

[回到本节](README.md)

~~~~~~python
"""Test late movement by starting at the last pressure obstruction, not at an early loan."""
from terrace_low import *
def squishT():
    s=mechanicalT()
    s=between(s,'constexpr char entryType=','#ifndef PROFILE','''constexpr char entryType='W';
void launch(){
    chart=0;
    for(int y=227;y<=233;y++)for(int x=90;x<=118;x++)for(int q=N;q<=L;++q){
        if(rock(x,y))continue;
        Sky a{};a.either();a.freeX();a.freeY();a.fresh(HI);a.u=a.d=14400;
        for(int j=0;j<4;j++)a.wr[j]=a.wl[j]=HI;
        a.grace=5;a.kick=13;a.high=14;a.half=a.jump=11;a.hop=1;a.charged=1;
        a.attack=a.extra=a.i2=18;a.refund=12;
        for(int mark:{0,1})for(int i=q<=C?12:q==F?0:1;i<=(q<=C?12:q==F?0:10);i++){
            a.mark=mark;a.clk=i;
            src->put(address(x,y,q,a,0),a,0);
        }
    }
}
''')
    return chan.inject(s,'inline int offset(){return debt[min(day,until)];}','inline int offset(){return 72;}')
if __name__=='__main__':
    pilotT('squish27',27,64,squishT(),True)
~~~~~~

<a id="src-terrace-return-py"></a>
## terrace_return.py

[回到本节](README.md)

~~~~~~python
"""Four-door detours. Do not require any detailed inverted claim
about wall deposits across a very short re-entry in 11."""
from terrace_band import *
def repriseT(n=39):
    s=switchT(beaconT(3,n))
    s=chan.inject(s,table12(n+1,24),table12(n+1,0))
    s=between(s,'    const int z=2920-y;\n    if((q==C','        terminal();','    if(false){\n')
    s=between(s,'    constexpr int arm[]={','    census(0,x);','')
    s=between(s,"constexpr char entryType=","#ifndef PROFILE",'''constexpr char entryType='I';
void launch(){
    blank=false;
    for(int x=36;x<=52;x++)for(int tag:{0,1}){
        Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();
        a.vx(0);a.vy(105*YS);a.jump=12;a.high=14;a.mark=tag;
        for(int i=0;i<4;++i)a.wr[i]=a.wl[i]=HI;
        a.attack=a.extra=a.i2=18;a.hop=1;a.refund=12;
        a.grace=5;a.clk=12;a.kick=13;
        src->put(address(x,235,N,a,0),a,0);
    }
}
''')
    return clearT(s,0)
def specialT(k):
    if k=='renew':return 39,64,repriseT(39),None,None,False
    return airT(k)
if __name__=='__main__':
    for k in sys.argv[2:]:
        if sys.argv[1]=='pilot':pilotT('renew'+k,int(k),64,repriseT(int(k)),True)
        else:despatchT(k,specialT,save=sys.argv[1]=='mark')
~~~~~~

<a id="src-terrace-rim-py"></a>
## terrace_rim.py

[回到本节](README.md)

~~~~~~python
from terrace_toll import *
def towerT(k):
    s=statT(4);m=64
    if k=='1':s=currentT(4,'east')
    if k=='2':s=currentT(4,'cover');m=69
    if k=='3':s=resumeRuleT('sweep',True)
    if k=='4':s=colorT(s,'hill')
    return 86,m,mapJT(s,26)
def tryResetT(v):
    n,m,s=towerT(v)
    return pilotT('ret.'+v,n,m,s,False,False,limit=486)
if __name__=='__main__':
    for v in sys.argv[1:]:tryResetT(v)
~~~~~~

<a id="src-terrace-ring-py"></a>
## terrace_ring.py

[回到本节](README.md)

~~~~~~python
from terrace_rim import *
def exchangeT(k):
    if k.startswith('dry'):
        i=int(k[3])
        s,m=dryT(i)
        return 112,m,mapJT(s,0),'mesa.'+str(i),('dry'+str(i-1) if i else None),i<3
    if k.startswith('return'):
        i=k[6:]
        return (*towerT(i),'ret.'+i,None,False)
    return waveT(k)
if __name__=='__main__':marksT(sys.argv[1],sys.argv[2:],exchangeT)
~~~~~~

<a id="src-terrace-roof-py"></a>
## terrace_roof.py

[回到本节](README.md)

~~~~~~python
from terrace_signal import *
def ceilingT(s,offset):
    # The old price is deliberately generous at the last steps. The
    # physical overlap of both static ceilings persists to X=3843.
    return chan.inject(s,'void early(int x,int y,int q,Sky a){',f'''void early(int x,int y,int q,Sky a){{
    if(day>={111-offset}&&a.r<=900*XS)return;''')
def bridgeRoofT(k):
    if k.startswith('cap'):
        b={'P':28,'Q':30,'R':33}[k[3]]
        n,m,s,_,prior,live=leafT('gate'+k[3:])
        return n,m,ceilingT(s,b),None,prior,live
    return lanternT(k)
def heightCheckT(k,save=False,flag=None):
    return despatchT(k,bridgeRoofT,save=save,flag=flag,red=guardT if k.startswith(('water','weir','narrow','gate','cap')) else redH)
def ledgeRoofT():
    raw=geom12().splitlines()[-39:]
    lines=[]
    for h in (6,11):
        for x in range(3813,3844):
            v=[i for i in range(2680,2930)if atW(x,i,h)]
            need(v==list(range(2720,2793-h)),'low roof')
            for y in [2719,2720,2792-h,2793-h]:
                body=any(raw[(v+24)//8][(u+24)//8]=='1'for u in range(x-3404,x-3396)
                         for v in range(2920-y-h,2920-y))
                need(body==(y not in (2720,2792-h)),'grid edge')
            lines.append([h,x,min(v),max(v)])
    need(atW(3844,2787,6)and not atW(3843,2787,6),'tight release')
    n=900*4473933
    need(15*(1<<28)<n<16*(1<<28)and 3820+2+16+5<3844,'bounded extra')
    need(2786000+3*3170<2797000,'late')
    return lines
if __name__=='__main__':
    need(sys.argv[1]in('test','mark'),'mode')
    for k in sys.argv[2:]:heightCheckT(k,sys.argv[1]=='mark')
~~~~~~

<a id="src-terrace-rows-py"></a>
## terrace_rows.py

[回到本节](README.md)

~~~~~~python
from terrace_beacon import *
def filterT(s):
    return chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;', '''    if(x>=96&&x<325){
        key|=K(a.i1+2*a.leg)<<53;
        if(!dash(q))key|=K(min(4,(int(a.clk)+1)/3))<<49;
        key|=K(a.wl[0]>0)<<61;
    }
    if(day<=6)key|=K(inlet)<<63;''')
def leafT(k):
    if k=='prior32':
        s=alarmT(3)
        s=chan.inject(s,'x==116&&y>=137&&y<=170&&(q==C|| (q==N&&a.d>=0))',
                'x==116&&y>=137&&y<=170&&q<=C&&(a.charged||y<150||(day<=29&&y<160))')
        return 32,64,s,None,None,False
    if not k.startswith('gate'):return ridgeT(k)
    mode=int(k[5:])
    a=k[4];b={'P':28,'Q':30,'R':33}[a]
    s=rewrapT(spillT('plain',int(a=='R')))
    if a!='R':
        s=chan.inject(s,'    for(int y=137;y<=170;++y)',f'    for(int y={160 if a=="P"else 150};y<=170;++y)')
    s=colorT(s,'vapor')
    if mode==1:s=filterT(s)
    s=tollT(s,b)
    return 112-b,[69,65,197][mode],gaugeT(s,'red'),None,'waterA3',False
def tideT(k,save=False,flag=None,trial=False):
    if trial:
        n,m,s,_,p,_=leafT(k)
        need(p=='waterA3','pilot')
        return pilotT(k,n,m,s,False,False,TP/'dike.A3.bin',limit=497)
    return despatchT(k,leafT,save=save,flag=flag,red=guardT if k.startswith(('water','weir','narrow','gate')) else redH)
if __name__=='__main__':
    need(sys.argv[1]in ['mark','test','pilot'],'mode')
    for k in sys.argv[2:]:tideT(k,sys.argv[1]=='mark',trial=sys.argv[1]=='pilot')
~~~~~~

<a id="src-terrace-safety-py"></a>
## terrace_safety.py

[回到本节](README.md)

~~~~~~python
"""Geometry and chronology assertions. Nothing in this module uses a
travel time attained by an input as a lower bound."""
from terrace_return import *
def extendedRefsT():
    h=fundsT()
    old=dict(h['parents'],harp11=sh(HARP/'certificate.json'),
      bubblegate='1f9fef5471cbc5944b7fd999e73fb50980137a8e6d8ef040617afa999283ba05',
      arc12a='81d44d766a2e5a54811b13cca8fcedee71340f90893290ee9f39ad25e2721ace',
      sluice12='56ec4c2ab98f231627e3fc2f5882d2fb364d13591d2a691ed646cb742994807d',
      returngate='abf9a577009a322c72f6b97464063a5da1d78295fe981326166d004b89df5b8d',
      keystone12='4ac1565350ccd13a46164b719de779159f3bbcc0000ab2fb8e7ec9ac4e897456',
      wash6b='7a399379b51b229cb27f9af37181208871a4787d160e97bcc7e0c495e2063031',
      sieve='6b6cd28c44806f29c5bee8e09429e77ae38f3bb0f4cce51d350cb41a04469491')
    for x,z in old.items():need(sh(P/x/'certificate.json')==z,x)
    need(engineH()==h['engine'],'engine')
    loc={
        'FallingBlock':['return HasPlayerRider();','if (PlayerFallCheck())','Position - Vector2.UnitX','Position + Vector2.UnitX',
                 'yield return 0.2f;','float timer = 0.4f;','PlayerWaitCheck()','500f * Engine.DeltaTime','MoveVCollideSolids'],
        'Player':['climbTriggerDir = 0;','if (wallSlideDir != 0)','ClimbTrigger(wallSlideDir);',
                  'Ducking = true;', 'Position = data.TargetPosition;','TrySquishWiggle(data, 3, 5)',
                  'TopLeft - Vector2.UnitX','-4f + addY','wallSpeedRetentionTimer > 0f','0.06f;','forceMoveXTimer = 0.2f;'],
        'Platform':['MoveVExactCollideSolids','LiftSpeed.Y = moveV / Engine.DeltaTime;'],
        'Actor':['CollideFirstOutside<JumpThru>','TargetPosition = targetPosition','Position = data.TargetPosition + vector2;'],
        'Level':['player.Center + Vector2.UnitX * -8f','player.Left = bounds.Left;'],
        'MapData':['return !transitionTarget.Dummy;'],
        'Solid':['entity.MoveVExact(moveV, entity.SquishCallback, this);','else if (riders.Contains(entity))']}
    refs={}
    for r,a in loc.items():
        f=KB/(r+'.cs');s=f.read_text(encoding='utf-8-sig').splitlines()
        b=[[i+1 for i,k in enumerate(s)if v in k]for v in a]
        need(all(b),'passage '+r);refs[r]=[sh(f),dict(zip(a,b,strict=True))]
    need(refs['FallingBlock'][0]=='02969858f3af3d61c6dc875e4a14e7e749431814553dc8c4216ae37362ca5bdf','block')
    return old,refs
def machineT():
    def wait(d):
        a=fp(d);k=0
        while a>0:a=fp(a-4473933/(1<<28));k+=1
        return k
    need([wait(z)for z in (.2,.4,.06)]==[12,24,4],'decrement')
    rise=shift_table(88,0);v=0;u=0;pos=0
    for t in range(13,89):
        v=min(160,fp(v+fp(500*(4473933/268435456))))
        u=fp(u+fp(v*4473933/268435456))
        q=int(round(u))
        need(0<=q<=3,'shift');u=fp(u-q)
        pos+=q;need(pos==rise[t],'payout')
    need(rise[14:16]==[0,1]and rise[37]==42 and rise[44:49]==[61,64,66,69,72],'contact')
    need(rise.index(32)==33 and 61+33+1==95 and 2808-3-5-(5*8+5*3+4*3)>2730,'late board')
    need(28+45+1>=73 and 98-72<27 and 49-45<=6,'late bottom')
    need(all(rise[i+1]-rise[i]<=3 for i in range(70)),'slope')
    return dict(clock=rise[:50],waiting=[12,24],first=[15,16],press=[33,45])
def fallT():
    parts={r['id']:r for r in case('12','fallingBlock')}
    need(sorted(parts)==[6,9,21]and all(v['attrs']['climbFall'] for v in parts.values()),'boxes')
    # Enumerate every *new* overlap when a slab moves down 1..3.
    # An old overlap is not evidence of squish.
    counts=[];jam=[];stairs=[]
    for t,(l,r,b,u)in zip([21,6,9],ST,strict=True):
        obj=parts[t];x=obj['x'];w=obj['width'];y=-obj['y'];h=obj['height']
        need((x-3404,x-3396+w,y-h,y)==(l,r,b,u),'footprint')
        n=0
        for d in range(1,73 if t==21 else 43):
            for i in range(x-3,x+w+4):
                for body in (6,11):
                    target=b-d-body
                    for move in range(1,min(3,d)+1):
                        for start in range(target+1,target+move+1):
                            if not atW(i,start,body):continue
                            n+=1
                            if any(not atW(i,j,body)for j in range(target,start)):
                                need(t==21 and d>=62 and target<2688,'new squish')
                                jam.append([d,i,start,body,target])
                            for q in case('12','jumpThru'):
                                if i+4>q['x'] and i-4<q['x']+q['width'] and start>=-q['y']>target:
                                    need(t==6 and d>=30 and q['y']==-2808,'board obstruction')
                                    stairs.append([d,i,start,body,target])
        counts.append(n)
    old=physical12()
    need(old['squish']==len(jam)and len(stairs)==140 and min(stairs)[0]==30 and min(jam)[0]==62,'canary')
    # The shape of the controller is independent of the actual slip.
    # Its most liberal release corner has f-height+4 < y. In contact
    # this is only possible within six whole pixels of a top.
    lanes={}
    for t,(l,r,b,u)in zip([21,6,9],ST,strict=True):
        passes=[]
        for d in range(73 if t==21 else 43):
            for j in [l,r]:
                col=3400+j+(4 if j==l else -5)
                for body in (6,11):
                    for foot in range(b-d-body+1,u-d):
                        if not(atW(j+3400,foot,body)and atW(j+3400,foot+1,body)):continue
                        def tile(a):return (col//8,a//8)in tiles or d-u<=a<d-b
                        def slip(o):return not tile(-foot-body+4+o)and not tile(-foot-body+2*o)
                        if not slip(0):continue
                        need(u-d-foot<=6,'unblocked height')
                        passes.append([d,j,body,foot,int(slip(-1))])
        diff=[p for p in passes if not p[-1]]
        lanes[t]=[len(passes),len(diff),diff[:2]]
        if t==9:need(len(diff)==14 and min(diff)[0]==5,'do not erase #9 pointers')
    # An old remote move from #21 is not available on the #9 face:
    # the prior 13-read ledger to x<=3614, before the high stones
    # move. Check its published arithmetic and grant it again at X148.
    return dict(stones=parts,bands=counts,walls=old['walls'],top=old['top'],
         board=[len(stairs),min(stairs)],floor=[len(jam),min(jam)],lease=lanes)
def westT():
    f=atlas()[2]['12z']
    need(not f.get('dummy',False)and [f[s]for s in ['x','y','width','height']]==[3088,-3008,320,200],'west')
    for h in (6,11):
        for X in range(3400,3413):
            need([g for g in range(2667,2914) if atW(X,g,h)]==list(range(2864,2889-h)),'exterior')
    # Before the last D day, a conservative flat rate from the 5th read.
    # Each new diagonal factor costs a request and a direction.  Even
    # the latter read receives the speed after the multiplier.
    bills=[]
    for kind,n in [('A',94),('R',73)]:
        u=[]
        for j in range(1+(8 if kind=='A'else 7)):
            k=((325+41*(n-2*j))*1201**(1+j)*16667+10**(6+3*(j+1))-1)//10**(6+3*(j+1))
            u.append(k+8)
        need(max(u)<=314 and 3412-max(u)-8>=3088,'edge clamp')
        bills.append([kind,u])
    need(2848-42-2784>21 and 188-148>10,'separation')
    return dict(heights=[2864,2882],spans=bills,room=f)
def datesT():
    # One charge paid before a new fast movement; a second request
    # at least twelve after the first.
    k=[]
    for n in range(1,15):
        rolls=[]
        for p in [(),*((i,)for i in range(n)),*((i,j)for i in range(n)for j in range(i+12,n))]:
            rolls.append(sum(1 if t in p else 4001 if any(i<t<=i+10 for i in p)else 3170 for t in range(n)))
        h=max(n*3170,1+4001*min(n-1,10)+3170*max(0,n-11))
        need(h>=max(rolls)and h<=52690,'late fee')
        k.append([len(rolls),max(rolls),h])
    need(2744000+k[-1][-1]<2797000 and 2792000+4001<2797000,'floor debt')
    return k
if __name__=='__main__':
    for f in [extendedRefsT,fallT,westT,machineT,datesT]:
        print(f.__name__,str(f())[:155])
~~~~~~

<a id="src-terrace-screen-py"></a>
## terrace_screen.py

[回到本节](README.md)

~~~~~~python
"""Pressure test on original chapter inputs. Prefixes are physically
executed in the project simulator; the state is never injected."""
from terrace_dates import *
def pathT(seq):
    for f,v in zip(seq,m.bat('12',[dict(inputs=p,time=True,player=True,track=['FallingBlock']) for p in seq]),strict=True):
        aux={}
        for t,a in zip(v['times'],v['frames'],strict=True):
            if len(a)<7:continue
            aux.setdefault(t//170000,a[1:])
        yield v,aux
def locationsT(inputs):
    for r,z in pathT(inputs):
        print(r['stop'],[(k,round(x),-round(y),s[:2],c)for k,(x,y,_,d,s,c,*_)in z.items() if k>=48 and (k==48 or(k-48)%6==0 or s!=z[k-1][4])])
def shortH(i=12):
    return g.ROW[17][:5]+['14,U,X',f'{i},L,G']
if __name__=='__main__':
    locationsT([shortH()+['12,L,G,J',f'{n},L,G,K','24']for n in (7,12)])
    locationsT([g.ROW[17][:7]+['17,R,K','14,L,G','9,R,J','12,R,K','80,L,G']])
~~~~~~

<a id="src-terrace-scuttle-py"></a>
## terrace_scuttle.py

[回到本节](README.md)

~~~~~~python
from terrace_rescue import *
def shapeQ(s):
    return chan.inject(s,'        a.grace=5;a.kick=13;', '''        if(q<=C)a.u=160*YS;
        if(q==F||q==R||q==T||q==L)a.vy(0);
        if(q==U||q==T||q==D)a.vx(0);
        if(q==U)a.vy(240*YS);
        if(q==D)a.vy(-240*YS);
        if(q==S){a.d=10183;a.u=-10182;}
        if(q==B){a.d=-10182;a.u=10183;}
        a.grace=5;a.kick=13;''')
def trappedT():
    s=shapeQ(squishT())
    return su.overlay(s,[('        for(int t=0;t<=c;t++)','        for(int t=c==72?64:0;t<=c;t++)'),
        ('const int roll=min(6,offset());','const int roll=day<=6?6:0;')])
if __name__=='__main__':
    for v in sys.argv[1:]:
        pilotT('clear'+v,int(v),64,trappedT(),True)
~~~~~~

<a id="src-terrace-sensor-py"></a>
## terrace_sensor.py

[回到本节](README.md)

~~~~~~python
from terrace_progress import *
def sensorT(k,mode='a',src=None):
    s=landT(fixed12(k)) if src is None else src
    s=chan.inject(s,'    if(false){','''    if((x==116&&y>=137&&y<=170&&(q==C|| (q==N&&a.d>=0)))){''')
    s=between(s,'    const int g=2920-y;', '    trans[2]++;','''    if(y>171+4*(stopAt-day)||y<137-8*(stopAt-day))return;
    if(x==116&&y>136&&y<=170){
        census(0,2920-y);
        if(q==N)census(1,2920-y);
    }
''')
    if mode=='early':
        s=chan.inject(s,'    if((x==116&&y>=137&&y<=170&&(q==C|| (q==N&&a.d>=0)))){','    if(x==116&&y>=137&&y<=170&&q<=C){')
    if mode=='box':
        s=chan.inject(s,'    if((x==116&&y>=137&&y<=170&&(q==C|| (q==N&&a.d>=0)))){','    if(x==116&&y>=137&&y<=170){')
    return s
def shortT(v):
    k,n,m,mode=v.split('.')
    return pilotT('probe.'+v,int(n),int(m),sensorT(int(k),mode),True,False)
if __name__=='__main__':
    for v in sys.argv[1:]:shortT(v)
~~~~~~

<a id="src-terrace-series-py"></a>
## terrace_series.py

[回到本节](README.md)

~~~~~~python
from terrace_clock import *
def colorT(s,k):
    if k=='hill':tag='''    if(x>152&&y>145){
        key|=K(clamp((int(max(a.r,a.wr[0]))-960)/245,0,7))<<56;
        key|=K(a.d>=0)<<59;
    }'''
    elif k=='vapor':tag='''    if(x>156&&y>149){
        int u=max(a.r,a.wr[0]);
        key|=K(clamp((u-888)/145,0,12))<<56;
        if(x<=253&&u>970)key|=K(min(7,max(0,int(a.d)+1799)/1800))<<42;
        key|=K(a.wr[0]>0)<<60;
    }'''
    elif k=='plain':return s
    else: raise ValueError(k)
    return chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;',tag+'\n    if(day<=6)key|=K(inlet)<<63;')
def liveT(f):
    n,k,b=f.split('.')
    s=colorT(spillT('plain',int(b)),k)
    return pilotT('wake.'+f,int(n),64,s,False,False,limit=536)
if __name__=='__main__':
    for v in sys.argv[1:]:liveT(v)
~~~~~~

<a id="src-terrace-shutter-py"></a>
## terrace_shutter.py

[回到本节](README.md)

~~~~~~python
"""Upper first activation, with a real western threshold (and a guarded bound)."""
from terrace_terms import *
def shutterT(kick=13,src=None):
    s=highT(kick) if src is None else src
    s=chan.inject(s,'    req(x>=12&&x<=420&&y>=12,"body");','''    if(day<=21&&x<=116&&y<=64)return;
    if(x<12){
        if(day<=21||y>56||y<38){cerr<<"bad west "<<day<<" / "<<x<<" "<<y<<"\\n";exit(6);}
        return;
    }
    if(x>420||y<12){cerr<<"body "<<day<<" / "<<x<<" "<<y<<"\\n";exit(4);}''')
    s=chan.inject(s,'''                inDash(x,y,a,q,grace);
                inDash(x,py,a,q,grace);''','''                inDash(x,y,a,q,grace);
                inDash(x,py,a,q,grace);
                if(py==112&&x>=116&&far()>=29){
                    Sky v=a;v.zeroY();
                    for(int f=py;f<=y;f++)inDash(x,f,v,q,grace);
                }''')
    return s
if __name__=='__main__':
    for v in sys.argv[1:]:
        pilotT('shut.'+v,38,64,shutterT(int(v)),True,limit=510)
~~~~~~

<a id="src-terrace-signal-py"></a>
## terrace_signal.py

[回到本节](README.md)

~~~~~~python
from terrace_rows import *
def lanternT(key,dev=False):
    if key=='echo':return 40,64,beaconT(4,40),'beacon.4.40.64',None,False
    if not key.startswith('flash'):return leafT(key)
    u=int(key[5:])
    raw=beaconT(3,66)
    if u==1:raw=su.pcode(raw,'roll12')
    if u==2:raw=su.pcode(raw,'fan12')
    if u==3:
        su.rules['proofT']='''    if(x>74&&day>=21){
            flags|=1+2+4+8+16+128+256+4096;
            key|=K(min(127,(max(0,channel)+49)/50))<<48;
            if(a.wr[0]>0)key|=K(min(63,(a.wr[0]+89)/90))<<56;
        }else flags|=1+2+4+8+128;
'''
        raw=su.pcode(raw,'proofT')
    old=TP/(key+'.out')
    if dev:return raw
    need(old.exists(),'pre-run')
    return 66,64,raw,key,'flash'+str(u-1) if u else None, '\nGoal 'in old.read_text()
def sparkT(key):
    u=int(key[5:])
    raw=lanternT(key,True)
    need(u in range(4),'serial')
    prev=None if u==0 else TP/('flash'+str(u-1)+'.bin')
    return pilotT(key,66,64,raw,False,True,prev,limit=505)
if __name__=='__main__':
    for k in sys.argv[2:]:
        if sys.argv[1]=='pilot':sparkT(k)
        else:despatchT(k,lanternT,save=sys.argv[1]=='mark')
~~~~~~

<a id="src-terrace-split-py"></a>
## terrace_split.py

[回到本节](README.md)

~~~~~~python
from terrace_west import *
def askT(j,n=69):
    s=torchRawT(j)
    return chan.inject(s,'(q==C||(q==N&&a.d>=0))',
        f'(q==C||(q==N&&day<{n}&&a.d>=0))')
def costT(k):
    if k=='fresh43':return 43,64,switchT(beaconT(4,43)),None,None,False
    if k.startswith('torch'):
        j=int(k[-1])
        return 71,64,torchRawT(j),k,'torch'+str(j-1)if j else None,True
    if k.startswith('query'):
        n=int(k[-2:])
        return n,64,askT(2,n),None,'torch1',False
    return specialT(k)
if __name__=='__main__':
    need(sys.argv[1]in('mark','test'),'mode')
    for k in sys.argv[2:]:despatchT(k,costT,save=sys.argv[1]=='mark')
~~~~~~

<a id="src-terrace-squash-py"></a>
## terrace_squash.py

[回到本节](README.md)

~~~~~~python
"""The last following rider crushed under the low slab. Keep both upper
slabs optional; account even for a surviving high carry after low impact."""
from terrace_dike import *
from terrace_edge import *
def wardT():
    s=highT()
    y=trappedT()
    p=y.index('constexpr char entryType=')
    z=y.index('#ifndef PROFILE',p)
    y=y[p:z]
    y=chan.inject(y,'if(q==D)a.vy(-240*YS);','if(q==D){a.u=0;a.d=240*YS;}')
    s=between(s,'constexpr char entryType=','#ifndef PROFILE',y)
    s=chan.inject(s,'    return debt[max(day-1,0)];','    return 42;')
    s=chan.inject(s,'        for(int s=0;s<=d;s++){','        for(int s=i?0:64;s<=d;s++){')
    s=chan.inject(s,'        if(width&&x>=t.left&&', '        if((i||day<=6)&&width&&x>=t.left&&')
    return mapJT(chan.inject(s,'day<=38,"calendar"','day<=40,"calendar"'),72)
def postsT(k):
    if k=='squash':return 40,64,wardT(),None,None,False
    if k in ('sentry3','sentry4'):return 27,64,priorT(int(k[-1])),None,None,False
    return exchangeT(k)
if __name__=='__main__':marksT(sys.argv[1],sys.argv[2:],postsT)
~~~~~~

<a id="src-terrace-stones-py"></a>
## terrace_stones.py

[回到本节](README.md)

~~~~~~python
from terrace_series import *
def fleetT(s):
    s=s.replace('Meta rooms[75]','Meta rooms[161]')
    s=chan.inject(s,'inline int offset(){return debt[min(day,until)];}', '''inline int offset(){return 72;}
inline int far(){
    req(day>=0 && day<=38,"calendar");
    return debt[max(day-1,0)];
}''')
    s=chan.inject(s,'inline Meta &at(','''// For a local collision question, use one individual optional
// moving solid and fixed tiles, or the two upper solids as a pair in
// the initial static window. Dependent axes are checked separately.
struct Stone { int left,right,top,height; };
constexpr Stone geom[]={{92,116,136,24},{116,148,32,40},{188,220,72,32}};
int code(int i,int s){return i==0?1+s:i==1?74+s:117+s;}
inline bool block(int i,int d,int x,int y,int h){
    auto p=geom[i];
    return x>p.left&&x<p.right&&y>p.top+d&&y-h<p.top+d+p.height;
}
inline Meta &at(''')
    s=between(s,'    if((chart&&x>92', '    for(int b=(y-h0','''    if(chart){
       if(chart==160){
           if(block(1,0,x,y,h0)||block(2,0,x,y,h0))return true;
       }else{
           int i=chart<74?0:chart<117?1:2;
           if(block(i,chart-code(i,0),x,y,h0))return true;
       }
    }
''')
    s=between(s,'    for(chart=0;','        Meta &a=at(x,y);','''    for(chart=0;chart<=160;chart++)for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        if(chart&&chart!=160){
            int k=chart<74?0:chart<117?1:2;auto p=geom[k];
            p.top+=chart-code(k,0);
            if(x<p.left-10||x>p.right+10||y+10<p.top||y>p.top+p.height+20){
                Meta &t=at(x,y);t=rooms[0][y][x];
                for(int h=0;h<2;h++){
                    if(y<=p.top||y-(h?11:6)>=p.top+p.height)continue;
                    if(x<p.left)t.edge[h][1]=min(t.edge[h][1],p.left);
                    if(x>p.right)t.edge[h][0]=max(t.edge[h][0],p.right);
                }
                continue;
            }
        }
''')
    s=between(s,'struct Choices{','void print(K id,','''struct Choices{int n;unsigned char code[48];};
Choices selectT[3][5][73][251];
void precompute(){
    for(int i=0;i<3;i++)for(int ph=0;ph<5;ph++)for(int d=0;d<=(i?42:72);d++)for(int y=0;y<=250;y++){
        auto &p=selectT[i][ph][d][y];
        int lo[]={-7,-4,-5,0,-2};
        int hi[]={3,4,5,0,2};
        auto t=geom[i];
        if(y+hi[ph]<=t.top||y+lo[ph]-11>=t.top+d+t.height)continue;
        unsigned long long prev=0;
        for(int s=0;s<=d;s++){
            unsigned long long h=0;
            for(int height:{6,11})for(int j=lo[ph];j<=hi[ph];j++)
                h=h*2+(y+j>t.top+s && y+j-height<t.top+s+t.height);
            if(h&&h!=prev){
                req(p.n<48,"support list");
                p.code[p.n++]=code(i,s);
            }
            prev=h;
        }
    }
    chart=160;
}
''')
    return s
def cloudsT(s):
    s=between(s,'void bank(int x,int y,int q,Sky b){','void drive(){','''inline int firstMap(){return far()?0:160;}
template<class F>inline void choice(int x,int y,int radius,int ph,Sky a,F f){
    chart=firstMap();
    if(auto b=a;fit(x,y,b))f(b);
    for(int i=0;i<(far()?3:1);i++){
        auto t=geom[i];
        if(x<t.left-radius||x>t.right+radius)continue;
        auto&p=selectT[i][ph][i?far():72][y];
        for(int j=0;j<p.n;j++){
            chart=p.code[j];
            Sky b=a;if(fit(x,y,b))f(b);
        }
    }
}
void bank(int x,int y,int q,Sky b){
    int stop=far();
    int direct=0;
    bool floor=false;
    for(int i=0;i<3;i++){
        auto t=geom[i];int width=i?stop:72;
        if(width&&x>=t.left&&x<=t.right&&y>=t.top&&y<=t.top+width+t.height+10)direct=3;
        if(x>t.left&&x<t.right&&y<=t.top+width&&y+6>=t.top)floor=true;
    }
    int shift=direct+(b.kick?3:0);
    if(b.kick)b.kick--;
    if(shift){b.ay=max<int>(b.ay,Q/2);b.by=max<int>(b.by,Q/2);}
    for(int j=0;j<=shift;j++){
        int h=y+j;if(h>245||rooms[0][h][x].in[0])break;
        floor|=rooms[0][h][x].floor;
        if(j)b.freeY();
        choice(x,h,5,0,b,[&](Sky w){paid(x,h,q,w,j&&floor,j);});
    }
}
void horizontal(int x,int y,int q,Sky a){
    chart=firstMap();
    physX(x,y,q,a);
    if(q==F||belted(q))return;
    int pos=x+down(a.ax+delta(a.r)),neg=x-down(a.bx+delta(a.l));
    for(int i=0;i<(far()?3:1);i++){
        auto t=geom[i];
        if(!(x<=t.left&&pos>t.left)&&!(x>=t.right&&neg<t.right))continue;
        auto &p=selectT[i][dash(q)&&a.d>=0&&a.u>=0?1:3][i?far():72][y];
        for(int j=0;j<p.n;j++){
            int o=p.code[j]-code(i,0);
            if(y<=t.top+o || y>=t.top+o+t.height+11)continue;
            chart=p.code[j];Sky b=a;
            if(fit(x,y,b))physX(x,y,q,b);
        }
    }
}
void vertical(int x,int y,int q,Sky a){
    choice(x,y,5,max(a.ay+a.u+1,a.by+a.d+1)<3*Q?4:2,a,[&](Sky k){physY(x,y,q,k);});
}
''')
    return s
def highT(kick=13):
    s=mechanicalT()
    s=fleetT(s);s=cloudsT(s)
    # Preserve remote clasp even without a nearby lower stone.
    s=chan.inject(s,'    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;', '''    if((x==116||x==148||x==188||x==220)&&y<=114+far())s.kick=13;
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;''')
    a=uplandT();a=a[a.index('constexpr char entryType='):a.index('#ifndef PROFILE')]
    a=a.replace('y=37','y=33').replace('        a.charged=1;',f'        a.kick={kick};a.charged=1;')
    s=between(s,'constexpr char entryType=','#ifndef PROFILE',a)
    s=chan.inject(s,'                inDash(x,py,a,q,grace);','''                inDash(x,y,a,q,grace);
                inDash(x,py,a,q,grace);''')
    return s
if __name__=='__main__':
    for v in sys.argv[1:]:
        pilotT('storms.'+v,38,64,highT(int(v)),True,limit=468)
~~~~~~

<a id="src-terrace-terms-py"></a>
## terrace_terms.py

[回到本节](README.md)

~~~~~~python
from terrace_layer import *
def rewrapT(s):
    # Keep the stationary hold closure in the forward-only checker.
    i=s.index('void pauseRoll(){')
    j=s.index("constexpr char entryType='Q';")
    t=j+len("constexpr char entryType='Q';\n")
    return s[:i]+s[j:t]+s[i:j]+s[t:]
def portalT():
    s=alarmT(3)
    s=chan.inject(s,'if((x==116&&y>=137&&y<=170&&(q==C|| (q==N&&a.d>=0)))){',
        '''if(x==116&&y>=137&&y<=170&&q<=C&&
            ((day<=27&&(q==C||a.d>=0))||a.charged||y<156)){''')
    return s
def earlyT(k='hill'):
    s=colorT(spillT('plain',0),k)
    s=chan.inject(s,'    for(int y=137;y<=170;++y)','    for(int y=156;y<=170;++y)')
    return rewrapT(s)
def laterT():
    return rewrapT(colorT(spillT('plain',1),'vapor'))
def waveT(k):
    if k=='inlet':return 29,64,portalT(),None,None,False
    if k=='release':return 69,64,laterT(),None,None,False
    if k=='early':return 71,64,earlyT('hill'),None,None,False
    return staticBankT(k)
if __name__=='__main__':marksT(sys.argv[1],sys.argv[2:],waveT)
~~~~~~

<a id="src-terrace-thaw-py"></a>
## terrace_thaw.py

[回到本节](README.md)

~~~~~~python
"""After the high transport, only recover precision on the
downward travelling actors and in the outgoing east current."""
from terrace_pair import *
def changeT(tag):
    need(tag in ('thaw','upcast','eventide'),'key')
    s=ledgeT()
    p='''    if(x>=220&&y>=167){
        int u=max(a.r,a.wr[0]);
        key|=K(clamp((u-960)/200,0,14))<<56;
        key|=K(a.d>=0)<<60;
        if(x<254 && u>950){key|=K(a.wr[0]>0)<<61;}
    }
'''
    s=chan.inject(s,'    return key;',p+'    return key;')
    s=chan.inject(s,'    terminal();\n    if(victory<0)', '''    cerr<<"breach "<<day<<" x,y="<<x<<" "<<y<<" dir="<<q<<" v="<<a.r<<" "<<a.u<<" "<<int(a.charged)<<"\\n";
    terminal();
    if(victory<0)''')
    return rainT(s),64
if __name__=='__main__':
    need(sys.argv[1]in ['mark','test'],'step')
    for k in sys.argv[2:]:splitT(k,1,changeT,sys.argv[1]=='mark',stem='weather')
~~~~~~

<a id="src-terrace-toll-py"></a>
## terrace_toll.py

[回到本节](README.md)

~~~~~~python
"""Join on an actual crossing update. The receiving room does not
start from a hypothetical standing body at g=2792 every time."""
from terrace_head import *
def tollT(s,b,h=114):
    n=h-b
    s=brakeT(s,b,h)
    s=chan.inject(s,'void early(int x,int y,int q,Sky a){','''// k positive reads, from a horizontal seam. A new purely
// vertical burst requires a request first. A second request
// cannot raise the eleven free awards in k<=14.
// For general k, permit any number of bursts beyond fourteen.
int gate(int k){
    if(k>14)return 4001*k;
    int u=min(10,k-1);
    return max(3170*k,1+4001*u+3170*(k-1-u));
}
void early(int x,int y,int q,Sky a){''')
    s=chan.inject(s,f'(2921-y)*1000+4001*({n+1}-day)',f'(2921-y)*1000+4001+gate({n}-day)')
    # For reads >=t=99 consider the maximum across all possible later
    # cold crossings. Each additional block of 12 can't pay 12 fast ups.
    return s
def pullT(key):
    b,s=mapWaveT(key)
    return 112-b,64,tollT(s,b)
def pilotPullT(k):
    n,m,s=pullT(k)
    return pilotT('toll.'+k,n,m,s,k=='resp',False,limit=512)
if __name__=='__main__':
    for k in sys.argv[1:]:pilotPullT(k)
~~~~~~

<a id="src-terrace-torch-py"></a>
## terrace_torch.py

[回到本节](README.md)

~~~~~~python
"""When the first high payment is on the right, the left need
never be priced by this alarm. No implication in the other direction."""
from terrace_safety import *
def torchRawT(j):
    if j==0:s=beaconT(3,71)
    else:
        # Reuse only the flags; not a previous table.
        lanternT('flash3',True)
        s=su.pcode(beaconT(3,71),['','roll12','fan12','proofT'][j])
    s=switchT(s)
    s=chan.inject(s,table12(72,24),table12(72,29))
    need(shift_table(72,29)[-1]<=61,'not late')
    return chan.inject(s,'((x==148&&z>=2838)||(x==220&&z>=2806))','(x==220&&z>=2806)')
def torchProposeT(name):
    j=int(name[-1])
    return pilotT(name,71,64,torchRawT(j),False,True,TP/(name[:-1]+str(j-1)+'.bin')if j else None,limit=505)
if __name__=='__main__':
    for k in sys.argv[1:]:
        r=torchProposeT(k)
        if '\nGoal 'not in r:break
~~~~~~

<a id="src-terrace-unit-py"></a>
## terrace_unit.py

[回到本节](README.md)

~~~~~~python
"""Fail-closed controls. The lens lineage in audit/ is never mutated."""
from terrace_safety import *
def missT():
    def fault(exe,args):
        folder=exe.parent
        # A live source on the penultimate step, not an arbitrary entry
        # in the unfiltered population.
        raw=args[4].read_bytes()
        b=list(pagesH(raw))
        n,start,end=b[64];need(1<n<200 and len(b)==66,'fault page')
        old=struct.unpack_from('<I',raw,start+4)[0]
        bad=raw[:start]+struct.pack('<I',n-1)+raw[start+8:]
        local=folder/'missing';local.write_bytes(bad)
        args[4]=local
        try:
            wsl(exe,*args,timeout=151)
        except subprocess.CalledProcessError as exc:
            need(exc.returncode==5 and exc.stderr.startswith('failed clearance 66 1 '),str(exc))
            return dict(code=exc.returncode,err=exc.stderr.strip(),full=n,omit=[old&511,old>>9&255,old>>17],src=sh(LAY/'lamp2.gz'))
        raise ValueError('one bad source crossed the last check')
    return despatchT('lamp2',specialT,flag=fault)
def orderControlT(write=False):
    # The sparse DAG and the reverse-order scalar checker have different
    # visit orders. The first broken *new* trial witness did not have the
    # same transfer counts; block this regression at its precise cause.
    r=stripH('old',(TER/'flash0-1798191232875132200.diff').read_text())
    d=stripH('pilot',(TER/'regress/flash0.out').read_text())
    first=next(i for i,(u,v) in enumerate(zip(d,r,strict=True))if u!=v)
    need(first==38 and d[first][15:17]==[16556376,46331343]and r[first][15:17]==[16556381,46331349],'old-order')
    positive={}
    for j in range(3):
        z='lamp'+str(j)
        a=stripH(z,(LAY/(z+'.out')).read_text())
        t=stripH(z,(TER/'regress'/(z+'.out')).read_text())
        need(a==t and len(a)==66,'row order '+z)
        positive[z]=[sh(TER/'regress'/(z+'.out')),a[38][15:17]]
    return dict(fault=['flash0',39,d[first][15:17],r[first][15:17]],control=positive)
def nativeT(write=False):
    base12()
    replayT(False);pairsT(False)
    v=[inspectPairT(i) for i in ['low','high','still']]+[inspectPairT(i,'zero')for i in ['high','low']]
    need([(x[2],x[3])for x in v]==[(2737,0),(418,0),(512,0),(418,30),(2737,54)],'sample counts')
    return dict(tests=v,real={str(f.relative_to(ROOT).as_posix())if f.is_relative_to(ROOT)else f.name:sh(f)
            for f in (g.EXE,g.START,g.MOVIE,m.game('12'),TER/'calibration.json',TER/'motion.json')})
def fullChecksT(write=False):
    row=dict(negative=missT(),order=orderControlT(),pairs=nativeT())
    keep(TER/'tests.json',row,write)
    return row
if __name__=='__main__':
    print(fullChecksT('--write'in sys.argv)['negative'])
~~~~~~

<a id="src-terrace-wave-py"></a>
## terrace_wave.py

[回到本节](README.md)

~~~~~~python
from terrace_joint import *
def mapWaveT(k):
    if k=='full':return 0,statT()
    if k=='resp':return 26,statT(4)
    if k=='pre':return 28,earlyT()
    if k=='post':return 30,laterT()
    if k=='shock':return 72,trappedT()
    if k=='over':return 61,shutterT()
    raise ValueError(k)
def pilotWaveT(k):
    c,s=mapWaveT(k)
    return pilotT('paper.'+k,112-c,64,mapJT(s,c),False,False,limit=494)
if __name__=='__main__':
    for z in sys.argv[1:]:pilotWaveT(z)
~~~~~~

<a id="src-terrace-weather-py"></a>
## terrace_weather.py

[回到本节](README.md)

~~~~~~python
"""Two-stage verification of the high falling region. Both phases
recompute via the exact same kernel and commit to the same full states."""
from terrace_dam import *
def midT(s):
    s=chan.inject(s,'    for(day=1;day<=stopAt;day++){','''    req(argc==11,"argc");
    int open=atoi(argv[7]),close=atoi(argv[8]);
    req(open>=1&&open<=close&&close<=stopAt,"stage");
    static_assert(has_unique_object_representations_v<Spot>);
    if(open!=1){
        ifstream restore(argv[9],ios::binary);
        uint32_t start[2];restore.read((char*)start,8);req(restore.good()&&start[0]+1==unsigned(open)&&start[1]<32000000,"intake");
        src->wipe();src->z.resize(start[1]);
        restore.read((char*)src->z.data(),sizeof(Spot)*start[1]);req(restore.good()&&restore.peek()==EOF,"checkpoint");
    }
    for(day=open;day<=close;day++){''')
    s=chan.inject(s,'    if(!support.empty()){\\n        uint32_t tail='.replace('\\n','\n'),'''    if(close!=stopAt){
        ofstream f(argv[10],ios::binary);
        uint32_t dest[2]={unsigned(close),unsigned(src->z.size())};
        f.write((char*)dest,8);f.write((char*)src->z.data(),sizeof(Spot)*dest[1]);f.close();
        req(f.good(),"checkpoint write");
    }
    if(!support.empty()){
        uint32_t tail=''')
    return s
def ledgeT():
    # #9 is spiked; after a few offsets the test for SlipCheck(-1)
    # can fail even though SlipCheck(0) passes. Grant both high hops.
    s=curbT(orderT(tollT(shutterT(13),61)))
    s=chan.inject(s,'    if((x==116||x==148)&&y<=42+far()&&day>=3)s.kick=13;', '''    if(((x==116||x==148)&&y<=42+far())||
        ((x==188||x==220)&&y<=82+far()))s.kick=13;''')
    return upperA(s,'light')
def rainT(s,flip=False):
    s=redH(s)
    if flip:
        s=chan.inject(s,'    for(size_t i=src->z.size();i-- >0;)','    for(size_t i=0;i<src->z.size();i++)')
    return midT(s)
def splitT(tag,part,recipe,save=False,ends=(0,26,51),verify=True,stem=None):
    name=tag+str(part);s,m=recipe(tag)
    stage=LAY/(name+'.out');data=LAY/(name+'.entry.json')
    need(not(save and (data.exists()or stage.exists())),'already issued')
    blob=lambda j:TP/(tag+str(j)+'.sky')
    h=ends[part];k=ends[part+1]
    depositH(LAY/(tag+'.cpp'),s.encode(),save)
    p=TP/((stem or tag)+str(part-1)+'.sky')if h else '-'
    x=sh(p)if h else None
    if h:need(x==read(LAY/((stem or tag)+str(part-1)+'.entry.json'))['outgoing'],'checkpoint digest')
    t=time.monotonic()
    with tempfile.TemporaryDirectory(dir=TP)as u:
        d=Path(u);grid=d/'grid';grid.write_bytes(geom12().encode())
        fin=d/'out'
        try:
            exe=chan.hall.compile(d,s)
            out=wsl(exe,grid,str(ends[-1]),str(m),'0','-','-',str(h+1),str(k),p,fin,timeout=512)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as exc:
            bad=TER/f'broken-{name}-{time.time_ns()}.log'
            bad.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(bad.name,str(exc.stderr)[:402],str(exc.stdout)[-250:]);raise
        # A verified recomputation checks the stem before using it.
        nxt=sh(fin)if k!=ends[-1]else None
        if nxt:
            if save or not blob(part).exists():
                if not save:need(read(data)['outgoing']==nxt,'rebuild')
                fin.replace(blob(part))
            need(sh(blob(part))==nxt,'committed stem changed')
    ordered=out.splitlines()
    rows=[list(map(int,x.split()))for x in ordered[:-1]]
    need([l[0]for l in rows]==list(range(h+1,k+1)),'complete prefix')
    if nxt:need(blob(part).stat().st_size==8+64*rows[-1][4],'record size')
    last=ordered[-1].split()
    need(last[0]=='Cleared'and int(last[-1])==0,'no exit')
    totals=dict(zip(last[::2],map(int,last[1::2]),strict=True))
    depositH(stage,out.encode(),save)
    item=dict(name=name,left=h+1,right=k,clock=ends[-1],m=m,code=digestH(s.encode()),
          report=sh(stage),incoming=x,outgoing=nxt,lines=[rows[0][1],rows[-1][4]],
          peak=max(max(z[1:5])for z in rows),sum=totals)
    keep(data,item,save)
    print(name,round(time.monotonic()-t,2),item['lines'],totals,flush=True)
    return item
def bridgeT(tag):
    need(tag=='weather','prefix')
    return rainT(ledgeT()),64
if __name__=='__main__':
    need(sys.argv[1]in ['mark','test'],'mode')
    for j in sys.argv[2:]:
        splitT(j[:-1],int(j[-1]),bridgeT,sys.argv[1]=='mark')
~~~~~~

<a id="src-terrace-west-py"></a>
## terrace_west.py

[回到本节](README.md)

~~~~~~python
"""A rising #21 pointer cannot follow the first #6 contact.
The west side of #6 is itself behind the shutter."""
from terrace_torch import *
def crossingT(tag):
    k=int(tag[4:]);need(k==64,'start')
    s=onsiteT(barT(k),k)
    s=chan.inject(s,'for(int x:{148,188,220})for(int y=33;y<=114;y++)','for(int x:{148})for(int y=33;y<=114;y++)')
    s=chan.inject(s,'        a.kick=x==220?0:9;', '        a.kick=0;')
    if tag[:4]=='flax':
        s=chan.inject(s,'    return key;','''    if(day>=25&&x>=230&&y>=144){
        key|=K(clamp((int(max(a.r,a.wr[0]))-1250)/340,0,9))<<56;
        key|=K(a.d>=0)<<60;
    }
    return key;''')
    elif tag[:4]!='palm':raise ValueError(tag)
    return rainT(s),64
def westJobT(q,save):
    return splitT(q,0,crossingT,save,ends=(0,48))
if __name__=='__main__':
    need(sys.argv[1]in('mark','test'),'mode')
    for q in sys.argv[2:]:westJobT(q,sys.argv[1]=='mark')
~~~~~~

<a id="src-terrace-words-py"></a>
## terrace_words.py

[回到本节](README.md)

~~~~~~python
"""Cameras and material obligations for every competing upper word.
'12z' is the high western room.  '11z' denotes the cassette instead."""
from terrace import *
def enumerateT():
    adj=cert('bubblegate')['cut']['adj']
    def count(n):
        # Work backwards from end. A reset edge to '1' is priced separately.
        w=[('end',)]
        inv=collections.defaultdict(set)
        for s,ws in adj.items():
            for v in ws:
                if v not in ('11z','1')and s not in ('end','11z','1'):inv[v].add(s)
        for j in range(n):
            w=[(u,)+q for q in w for u in inv[q[0]]]
        return sorted([list(t) for t in w if t[0]=='12'])
    paths={str(d):r for d in range(1,9)if(r:=count(d))}
    need(path0(adj,'1','end')[0]==19,'restart')
    need({k:len(w) for k,w in paths.items()}=={'2':1,'4':3,'5':2,'6':12,'7':20,'8':73},'short graph')
    need(all(paths[k]==sorted(v) for k,v in cert('delta12')['payments']['lines'].items()),'upper skeleton')
    need([k for k,v in adj.items()if 'end'in v]==['12a'],'end ingress')
    rooms=set(s for t in paths['7']for s in t)
    need(rooms==set('10 10a 11:E 11:W 12 12a 12z 9 9b end'.split()),'seventh cameras')
    return paths
def sealT():
    f=cert('delta12')
    rows={a[0]:a for a in f['closure']['rows']}
    need([rows[q][1:3]for q in ['Zarch','watchR']]==[[60,0],[38,0]],'initial states')
    # Geometry in world coordinates. The upper west falling block creates
    # a separator through its first five pixels of drop.
    block=next(q for q in case('12','fallingBlock')if q['x']==3520)
    need((block['x'],-block['y'],block['width'],block['height'])==(3520,2888,24,40),'shutter')
    for h in (6,11):
        for g0 in range(2835,2856):
            need(not any(atW(x,g0,h)for x in range(3411,3524)),'south partition')
        for g0 in range(2883,2950):
            need(not any(atW(x,g0,h)for x in range(3411,3548)),'overhead partition')
        need(min(g0 for g0 in range(2681,2913)if atW(3411,g0,h))==2864,'west mouth')
    probes=0
    for d in range(6):
        for h in [6,11]:
            for x in range(3517,3548):
                for f0 in range(2856,2883):
                    need(x+4>3520 and x-4<3544 and f0<2888-d and f0+h>2848-d,'guard band')
                    probes+=1
    # Check the entire component with generous edges including five-column
    # corrections and local wiggle. No assumption of a single optimal line.
    sides={}
    for d in [0,5,6]:
        cells={(x,h)for x in range(3411,3560) for h in range(2810,2913)
           if atW(x,h)and not(3517<=x<=3547 and 2842-d<h<2888-d)}
        cut={v for v in cells if v[0]<=3516 and v[1]>=2856}
        margin=[]
        for x,h in cut:
            if x<=3509 and 2863<=h<=2876:continue
            for dx in range(-7,8):
                for dh in range(-7,8):
                    t=x+dx,h+dh
                    if t in cells and t not in cut:margin.append([x,h,*t]);break
                if margin:break
            if margin:break
        need(bool(margin)==(d==6),'threshold')
        sides[d]=[len(cut),margin[:1]]
    a=shift_table(90,61)
    b=shift_table(77,39)
    need(a.index(6)==82 and b.index(6)==60,'calendar')
    return dict(examined=probes,first=a[75:83],reset=b[53:61],seal=sides,paid=min(a.index(6),26+b.index(6)),stone=block)
def gatesT():
    # Re-inlet, camera and initial heights. Express possible exterior strips
    # in the current room, not a fine state equality.
    need(border('11')==(3356,3756,2416,2680)and border('12')==(3412,3820,2680,2912),'shaft')
    for h in (6,11):
        for g0 in range(2667,2696):
            expected=[[3436,3452]]+([[3484,3516],[3620,3652],[3676,3740]]if g0>=2688 else[])
            need(rangesW([x for x in range(3412,3821)if atW(x,g0,h)])==expected,str((h,g0)))
        for g0 in range(2669,2678):
            need([x for x in range(3356,3757)if atW(x,g0,h)]==list(range(3436,3453)),'old wall')
        need(not any(atW(x,g0,h)and not atW(x,g0-1,h)for g0 in range(2645,2678)for x in range(3356,3757)),'departure support')
        for x in range(3813,3836):
            need([g0 for g0 in range(2679,2932)if atW(x,g0,h)]==list(range(2720,2793-h)),'east aperture')
    a=city['12']['spawns']
    need(all(min(a,key=lambda p:(p[0]-x)**2+(p[1]+2685)**2)==[3440,-2696]for x in range(3436,3453)),'resume')
    need(all(z['type'] in ('refill','jumpThru','spikesUp','wire','strawberry')for z in city['12z']['entities']),'no lift')
    # 12 -> 10a and 12 -> 9b require a load query far below the first step.
    # No spawns/respawns can place the actor in or below this gap.
    need(border('10a')[3]==2416 and border('9b')[3]<2416,'not below')
    need(not any(atW(x,g0)for x in range(3408,3825)for g0 in range(2667,2681)if x not in range(3436,3453)),'safe lower port')
    need(all(atW(x,g0,h)for x in range(3436,3453)for g0 in range(2664,2680)for h in (6,11)),'below query')
    return dict(freeColumns=[3436,3452],up=[2685,2696],east=[3813,3835,2720,2786],below=[border('9b')[3],2416])
def loopT(paths):
    # All entries are conditional lower bounds in the ordinary (integer,
    # no cassette script) price. Include shadow edges whenever inexpensive.
    out=[]
    for n,w in paths.items():
        for h in w:
            m=int(n)
            if m==2:continue
            pay=40*m if m<=7 else 37*m
            if h[1]in ('10a','9b'):
                row='no-direct-drop';p=0
            elif m>=7:row='long';p=37
            elif h[1]=='12z':
                row='west';p=82+(37 if h.count('12a')>1 else 64)
            elif h[1]=='12a':
                if m==4:
                    row='echo';p=min(95+8+37,80+64)
                else:row='early-east';p=80+37
            else:
                need(h[1]=='11:E'and m in(4,6),'last from below')
                if h[2]=='12':
                    row='renewal'
                    if m==4:p=157
                    else:p=80+37 if h[3]=='12a'else 64
                else:
                    need(h[2:]==['10a','11:E','12','12a','end'],'low return')
                    row='further-south';p=64
            out.append([h,row,pay,p,None if row=='no-direct-drop'else pay+p])
    finals=[k[-1]for k in out if k[-1]is not None]
    need(min(finals)==300 and 9*37>min(finals),'budget')
    return dict(classes=dict(collections.Counter(x[1]for x in out)),rows=out,detour=min(finals))
if __name__=='__main__':
    for z in [enumerateT,sealT,gatesT]:
        print(z.__name__,list(z()))
    print(loopT(enumerateT())['classes'])
~~~~~~

<a id="src-verify-terrace-py"></a>
## verify_terrace.py

[回到本节](README.md)

~~~~~~python
"""Local replay and audit of the first 12 → end through D and k.
No online operation. A numeric ledger depends on the human coverage
arguments, not just the machine summaries."""
from terrace_reach import *
from terrace_unit import orderControlT,fullChecksT
sensorListT='lamp0 lamp1 lamp2 stop63 fresh43 torch0 torch1 query68'.split()
settleListT=staticT+lowerT+sensorListT+['renew']
jobsT=settleListT+['palm640','weather0','opal691']
def runT(k):
    need(k in jobsT,'unknown job')
    if k=='palm640':return westJobT('palm64',False)
    if k=='weather0':return splitT('weather',0,bridgeT)
    if k=='opal691':return canopyT('opal69',False)
    return despatchT(k,costT,red=dependsT(k))
def sealedT():
    a={}
    for k in settleListT:
        a[k]=readT(k,costT)
    a['palm640']=restoreT('palm64',0,(0,48),crossingT)
    a['weather0']=restoreT('weather',0,(0,26,51),bridgeT)
    a['opal691']=restoreT('opal69',1,(0,26,43),cloudT,'weather')
    need(list(a)==jobsT and len(a)==28,'full set')
    def chain(v,p,parents):
        need([a[k]['prior'] for k in v]==parents and [a[k]['n'] for k in v]==p,'connections')
    chain(staticT,[112]*4+[86],[None,'dry0','dry1','dry2',None])
    chain(lowerT,[27,27,32]+4*[84]+[84,82,79,40],
        [None]*4+['waterA0','waterA1','waterA2']+['waterA3']*3+[None])
    chain(sensorListT,[66,66,66,63,43,71,71,68],[None,'lamp0','lamp1','lamp2',None,None,'torch0','torch1'])
    need(a['renew']['n']==39,'other 12')
    forecasts={'return1':1,'sentry4':1,'fresh43':1,'renew':34,'squash':23652,'capP0':44,'gateQ0':84,'gateR0':136}
    for k in settleListT:
        expected=forecasts.get(k,136 if k.startswith('water')else 68)
        need(int((LAY/(k+'.out')).read_text().split()[1])==expected,'root coverage '+k)
    live=[k for k in jobsT if a[k]['sum']['terminal']]
    need(live==['dry0','dry1','dry2','waterA0','waterA1','waterA2','waterA3','lamp0','lamp1','lamp2','torch0','torch1'],'tranche')
    for k in live:
        need(a[k]['sum']['red'] and a[k]['sum']['tainted'],'no traversal')
    bills=[a[k]['n']+v for k,v in zip(['dry3','return1','capP0','gateQ0','gateR0','squash'],[0,26,28,30,33,72])]
    bills+=[a['palm640']['right']+64,a['opal691']['right']+69]
    need(set(bills)=={112}and a['weather0']['incoming']is None and a['palm640']['lines']==[200,0]and
          a['weather0']['lines'][0]==368 and a['opal691']['lines'][1]==0,'dated branches')
    count={q:sum(t['sum'][q]for t in a.values())for q in a['dry0']['sum']}
    return a,dict(live=live,trials=count,cutoffs=bills)
def verifyT(write=False,probe=False):
    chain,scope=sealedT()
    geo=inspectT()
    doc=read(TER/'tests.json')
    need(orderControlT()==doc['order']and doc['negative']['err']=='failed clearance 66 1 94','test file')
    if probe:fullChecksT()
    lean=chan.panes.proofs(write,TER,'Survey.lean','Terrace')
    need(len(lean)==49,'lean obligations')
    sheets={p.name:sh(p)for p in TER.iterdir()if p.suffix in {'.py','.lean'}or p.name in
                ('motion.json','calibration.json','tests.json')}
    summary=accountT()
    need(not summary['bill']['optimal'],'not a full proof')
    payload=dict(coverage=geo,claims=chain,control=doc,performance=scope,logic=lean,scripts=sheets,**summary,gameAdvanced=False)
    keep(TER/'certificate.json',payload,write)
    print(sh(TER/'certificate.json'),len(chain),scope['trials'],summary['bill']['lower'],summary['bill']['west'])
    return payload
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--job',choices=jobsT)
    parser.add_argument('--probe',action='store_true')
    parser.add_argument('--write',action='store_true')
    z=parser.parse_args()
    if z.job:
        need(not z.write,'read-only')
        runT(z.job)
    else:
        need(not z.write or not (TER/'certificate.json').exists(),'already sealed')
        verifyT(z.write,z.probe)
~~~~~~
