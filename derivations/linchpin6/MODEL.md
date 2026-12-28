# linchpin6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Linchpin.lean](Linchpin.lean)

- [Gate.lean](#src-gate-lean)
- [pinagenda.py](#src-pinagenda-py)
- [pinbase.py](#src-pinbase-py)
- [pinbill.py](#src-pinbill-py)
- [pinchord.py](#src-pinchord-py)
- [pinclasses.py](#src-pinclasses-py)
- [pinclock.py](#src-pinclock-py)
- [pincrest.py](#src-pincrest-py)
- [pindock.py](#src-pindock-py)
- [pinfilms.py](#src-pinfilms-py)
- [pinfinaltests.py](#src-pinfinaltests-py)
- [pingate.py](#src-pingate-py)
- [pinlimit.py](#src-pinlimit-py)
- [pinpatch.py](#src-pinpatch-py)
- [pinpath.py](#src-pinpath-py)
- [pinpay.py](#src-pinpay-py)
- [pinpoint.py](#src-pinpoint-py)
- [pinpolar.py](#src-pinpolar-py)
- [pinprice.py](#src-pinprice-py)
- [pinprice5.py](#src-pinprice5-py)
- [pinrejoin.py](#src-pinrejoin-py)
- [pinrescue.py](#src-pinrescue-py)
- [pinrights.py](#src-pinrights-py)
- [pinriser.py](#src-pinriser-py)
- [pinroom.py](#src-pinroom-py)
- [pinroot.py](#src-pinroot-py)
- [pinrotor.py](#src-pinrotor-py)
- [pinsocket.py](#src-pinsocket-py)
- [pintests.py](#src-pintests-py)
- [pintrace5.py](#src-pintrace5-py)
- [pintrail.py](#src-pintrail-py)
- [pinwest.py](#src-pinwest-py)
- [pinwitness.py](#src-pinwitness-py)
- [pinzip.py](#src-pinzip-py)
- [verify_linchpin.py](#src-verify-linchpin-py)

<a id="src-gate-lean"></a>
## Gate.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 54000000
set_option maxRecDepth 16000
namespace Linchpin

/- Finite coaccessible slices. A projection bought against one calendar
   remains necessary under stricter deadlines for the same history. -/
theorem necessary (bad keep : Nat → Prop) (g : Nat)
    (lost : ∀ i, i < g → ¬keep i → bad (i+1))
    (merge : ∀ i, i < g → bad i → bad (i+1))
    (clean : ¬bad g) : ∀ i, i < g → keep i := by
  intro j fj
  apply Classical.byContradiction
  intro miss
  have h : ∀ i, j < i → i ≤ g → bad i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro a b
      by_cases e : i=j
      · rw [e]; exact lost j fj miss
      · exact merge i (by omega) (ih (by omega) (by omega))
  exact clean (h g fj (Nat.le_refl _))

theorem shorten (g u k : Nat) (h : k < g) (s : g ≤ u) (p : Nat → Prop)
    (earlier : ∀ i, i < u → p i) : p k := earlier k (by omega)

theorem reject (g b : Nat) (inScope : b ≤ g) (passed : Nat → Prop)
    (seed : passed b) (link : ∀ j, b ≤ j → j < g → passed j → passed (j+1))
    (final : ¬passed g) : False := by
  have path : ∀ t, b ≤ t → t ≤ g → passed t := by
    intro t
    induction t with
    | zero =>
      intro h _
      have e : b=0 := by omega
      exact e ▸ seed
    | succ t ih =>
      intro a c
      by_cases e : b=t+1
      · exact e ▸ seed
      · exact link t (by omega) (by omega) (ih (by omega) (by omega))
  exact final (path g inScope (Nat.le_refl _))

theorem lastStep (above : Nat → Prop) (n : Nat)
    (low : ¬above 0) (high : above n) :
    ∃ s, 0 < s ∧ s ≤ n ∧ ¬above (s-1) ∧ (∀ k, s ≤ k → k ≤ n → above k) := by
  induction n with
  | zero => exact False.elim (low high)
  | succ n ih =>
    by_cases h : above n
    · obtain ⟨s,a,b,c,d⟩ := ih h
      refine ⟨s,a,by omega,c,?_⟩
      intro k p q
      by_cases e : k=n+1
      · rw [e]; exact high
      · exact d k p (by omega)
    · refine ⟨n+1,by omega,by omega,h,?_⟩
      intro k p q
      have e : k=n+1 := by omega
      rw [e]; exact high

/- Terminal pure-vertical demand. Even allowing every possible issue date,
   no bounded prefix of a priced word for the shaft can suffice. -/
def lip (x : Nat) : Nat :=
  if 970500 ≤ x then max 971000 x
  else if 965500 ≤ x then max 966000 x
  else x
def vel (v i a : Nat) : Nat :=
  max 120 (max (v-14*i) (if a=1 then 160-14*(i-3) else 0))
def step (v i a : Nat) : Nat := (1000*vel v i a+59)/60 + 1
def pay (v i a j : Nat) : Nat :=
  if i=j then 0
  else if j < i ∧ i ≤ j+10 then max (step v i a) 4001
  else step v i a
def cost (h v a j : Nat) : Nat → Nat
  | 0 => h
  | t+1 => lip (cost h v a j t + pay v t a j)
theorem mono (x y : Nat) (le : x ≤ y) : lip x ≤ lip y := by
  unfold lip
  repeat' split
  all_goals omega
theorem closed (x : Nat) : x ≤ lip x := by
  unfold lip
  split
  · omega
  · split <;> omega
theorem fits (p : Nat → Nat) (h v a j n : Nat)
    (init : p 0 ≤ h)
    (iter : ∀ t, t < n → p (t+1) ≤ lip (p t + pay v t a j)) :
    p n ≤ cost h v a j n := by
  induction n with
  | zero => exact init
  | succ t ih =>
    have e := ih (fun i lt => iter i (by omega))
    exact Nat.le_trans (iter t (by omega)) (mono _ _ (Nat.add_le_add_right e _))
theorem append (h v a j k n : Nat) (le : k ≤ n) :
    cost h v a j k ≤ cost h v a j n := by
  induction n with
  | zero =>
    have z : k=0 := by omega
    rw [z]; exact Nat.le_refl _
  | succ n ih =>
    by_cases u : k=n+1
    · rw [u]; exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)) (closed _)
abbrev Band := Nat × Nat × Nat × Nat
def safe (b : Band) : Bool :=
  let (s,h,v,a) := b
  (List.range (108-s)).all fun j => decide (cost h v a j (108-s) < 1018500)
def bands : List Band :=
  [(79,939010,165,1),(80,940501,151,1),(80,939010,207,1),
   (81,940501,193,1),(86,940501,235,1),(79,939009,185,0),
   (80,940501,185,1),(82,936979,248,1),(83,941334,234,1)]
theorem calibration : bands.all safe = true := by decide +kernel
theorem noLiveRay (p : Nat → Nat) (s h v a j n : Nat) (member : (s,h,v,a) ∈ bands)
    (init : p 0 ≤ h) (iter : ∀ t, t < n → p (t+1) ≤ lip (p t + pay v t a j))
    (cast : j < n) (gain : 1018500 ≤ p n) : 109 ≤ s+n := by
  by_cases z : s+n ≤ 108
  · have e : safe (s,h,v,a) = true := List.all_eq_true.mp calibration _ member
    change ((List.range (108-s)).all fun l => decide (cost h v a l (108-s) < 1018500)) = true at e
    have q := of_decide_eq_true (List.all_eq_true.mp e j (List.mem_range.mpr (by omega)))
    have r := Nat.le_trans (fits p h v a j n init iter) (append h v a j n (108-s) (by omega))
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans gain r)) q)
  · omega

/- The higher the speed of the counted terminal reads, the earlier
   the *same* actor has to reserve that dash. A scalar independent
   minimum may be obtained at a different inlet. -/
theorem lateTurn (n t : Nat) (early : n ≤ 108) (r : 34 ≤ t) :
    n + 13 ≤ 87+t ∧ n ≤ 74+t := by omega
theorem springDays (k : Nat) (high : 936500 ≤ 903000+4001*k)
    (request : k=9 → 936500 ≤ 903000 + max (4001*(k-1)) (3085*k)) :
    10 ≤ k := by omega
theorem beforeEnd (n : Nat) (rise : n ≤ 10*4001+7*4835+1000) :
    936500+n < 1018500 := by omega
theorem lowBounce (k : Nat) (few : k ≤ 9) :
    899000+4001*k < 936500 ∧ 899000+2668+8*4001 < 936500 ∧
    899000+10*2668 < 936500 ∧ 29000 > 1000+2668*k := by omega
theorem coldAges (l d u k : Nat) (elbow : 70 ≤ l+d+k) (short : l+d+k = 70 → l+d+u ≤ 75)
    (atFloor : l+d+k+9 ≤ 79) :
    l+d+u ≤ 75 := by
  apply short; omega
theorem envelopeFirst (k : Nat) (t : 0 < k) (start : k ≤ 9) :
    899000+4001*k < 936500 ∧ 899000+4001*k < 935500 := by omega
theorem shaftAge (d s : Nat) (notEarly : d+9 < s) (arm : 70 ≤ d) :
    79 ≤ s ∧ (s=79 → d=70) := by omega
theorem noFreeMove (t r : Nat) (pay : t+r+2 ≥ 120+31) : t+r ≥ 149 := by omega
theorem otherReturns (n : Nat) (h : 37*4+3 ≤ n+2 ∨ 37*5 ≤ n+2 ∨ 155 ≤ n) :
    149 ≤ n := by omega
theorem westbound (n : Nat) (time : n ≤ 13) :
    (1292+16+7*n)*12000+179*(2*327*n+41*n*(n+1)) < 1644*12000 := by
  have a : n+1 ≤ 14 := by omega
  have b := Nat.mul_le_mul time a
  have c : 41*n*(n+1) ≤ 41*(13*14) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ b
  omega
theorem farTurn (n a b : Nat) (age : a ≥ 38) (more : b ≥ 14)
    (charge : a + b + 3*40 ≤ n+2) : 170 ≤ n := by omega
theorem costOther (n : Nat)
    (r : 104+26+40 ≤ n ∨ 25+26+79+40 ≤ n ∨
         104+40+26 ≤ n ∨ 3*37+61 ≤ n+2 ∨ 4*37+38 ≤ n+2 ∨ 37*5 ≤ n+2) :
    170 ≤ n := by omega
theorem inlet (w : Bool) (p q : Nat)
    (five : (if w then 145 else 149) ≤ p)
    (body : (if w then 124 else 120)+40 ≤ q ∨ 170 ≤ q) :
    309 ≤ p+q ∧ 160 ≤ q := by
  cases w <;> simp_all <;> omega
theorem avoidSeparating :
    min (145+164) (149+160) = (min 145 149 + min 164 160)+4 := by decide
theorem examples : 825+164=989 ∧ 989+203=1192 ∧ 993+166=1159 ∧
    818+175=825+168 ∧ 2920=2887+33 := by decide

/- External lower bounds on the preceding and subsequent *same*
   history. The first 6 is not assumed to be the first cheap 6. -/
theorem link (f p q m n : Nat) (first : 627 ≤ f) (price : 309 ≤ p+q)
    (tail : 722 ≤ m) (paid : f+p+q+m ≤ n) : 1658 ≤ n := by omega
theorem chapter (f p q m j n : Nat) (first : 627 ≤ f) (cost : 309 ≤ p+q)
    (tail : 722 ≤ m) (east : 917 ≤ j) (bill : f+p+q+m+j ≤ n) :
    2575 ≤ n ∧ 43775 ≤ 17*n := by omega
theorem otherChapter (a b d : Nat)
    (early : 1658 ≤ a) (visit : 962 ≤ b) (known : a+b ≤ d) :
    2620 ≤ d ∧ 44540 ≤ 17*d := by omega
theorem residual : 2887-2575=312 ∧ 2575 < 2887 := by decide
~~~~~~

<a id="src-pinagenda-py"></a>
## pinagenda.py

[回到本节](README.md)

~~~~~~python
"""Price nine doorway schedules and the A/W pair against the same trace."""
import pinbase
from pinpay import *
from pinbill import fleetPin
from pingate import gatePin,envelopePin
import numpy as np
groups=['tinl','tinh','west','waveh','tind','waved','sead','ascent','wharves','stoneW','stoneA']
def calendarPin(mode):
    setup=payList();paid={}
    for k in groups:
        fn,opt,pre,write,splits=setup[k]
        t=certifyPin(k,fn,opt,pre,write,splits,mode)
        n=t['n']
        if pre:
            p=paid[pre]
            need((p['n']>=n and p['masks'][pre][0]==t['masks'][pre][0]),'license header')
            need(t['world']==p['world']and (pre=='tinh' or p['roots']>=t['roots']),'inherited')
        if write:
            buf=gzip.decompress((PC/(k+'.gz')).read_bytes())
            count=[]
            for qty,i,j in yl.pagesH(buf):
                u=np.frombuffer(buf,'<u4',qty,i+4)
                need((u[1:]>u[:-1]).all(),'sorted and unique')
                x=u&511;y=(u>>9)&255
                need(((x>=20)&(x<=412)&(y>=14)&(y<=227)&((u>>17)<=74)).all(),'symbol')
                count.append(qty)
            need(len(count)==n and count[-1]==0 and sum(count)==t['summary']['support']==t['masks'][k][2],'file')
        paid[k]=t
    need([t['world'] for t in paid.values()]==[yl.digestH(pinGrid().encode())]*11,'board')
    need([t['prior']for t in paid.values()]==[None,None,None,'tinh',None,'tind','waved','sead','sead','wharves','ascent'],'legs')
    need([t['n']for t in paid.values()]==[103,78,60,78,129,129,129,122,129,123,119]and
        [t['roots']for t in paid.values()]==[2,2,51,2,51,51,51,17,34,34,17],'root list')
    for k,t in paid.items():
        need(all(v['counts']['tainted']==0 and v['counts']['red']==0 for v in t['stages']if k in ('stoneW','stoneA','tinl','west','waveh')),'final relay')
        need(all(i['to']==j['source'] and i['last']==j['first'] for i,j in zip(t['stages'],t['stages'][1:])),'reopen')
        need(not t['stages'][0]['source'] and not t['stages'][-1]['to'],'segmented')
    return dict(red=paid,arcs=sum(p['summary']['Cleared']for p in paid.values()),segments=sum(len(p['stages'])for p in paid.values()))
def upstream(mode):
    args=[sys.executable,str(LP/'pinprice5.py'),'--emit']
    if mode=='test':args.append('--test')
    # Large reruns stream progress on stdio. The very last line is always the record.
    ans=subprocess.run(args,capture_output=True,timeout=3510)
    if ans.returncode or ans.stderr:
        log=PT/f'east-err-{time.time_ns()}.log';log.write_bytes(ans.stdout+b'\n'+ans.stderr)
        print(log.name,ans.stderr[-370:].decode(errors='replace'),flush=True)
        need(False,'upstream process')
    # Caution: stdout might mix the text and binary buffers if a machine uses pipe redirection.
    fields=ans.stdout.decode('utf8').splitlines()
    raw=[x for x in fields if x.startswith('{"parent":')]
    need(len(raw)==1,'single receipt')
    info=json.loads(raw[0])
    need(info['parent']==sh(LP.parent/'cistern5/certificate.json') and min(info['charges'])==149,'live fee')
    need(info['table']['margin']==70 and info['table']['unpaid']==8,'robustness')
    cells=info['table']['evidence']
    lean=(LP/'Gate.lean').read_text(encoding='utf8')
    s=lean.split('def bands : List Band :=')[1].split('theorem calibration')[0]
    seq=[list(map(int,q)) for q in re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)',s)]
    need(seq==[[v[k]for k in ('day','p','initial','wb')]for v in cells]and len(seq)==9,'numerical lock')
    return info
def scoring():
    p=pinParent();f=p['bill'];q=fleetPin()
    need([f[k]for k in ('first5','first6','toK','mid','first9','segment','after9','lower','west','gap')]==
            [627,772,157,879,1651,[203,163],[917,962],2568,2613,319],'anchor')
    need(p['official'][3:6]==[['5','6',145,161,16],['6','7',523,620,97],['7','9',356,399,43]],'segments')
    need(p['arms']==[[917,939,1044,1079,1050,1229,1032],[962,1007,1112,1015,986,1165,968]],'arms')
    roots=ROOT/'fork1/race_resume/result.json';r=read(roots)
    need(sh(roots)==p['recorded']and r['completed'] and r['valid'] and r['native_ticks_100ns']==490790000
        and r['recorded_from_start']and r['slot']==14 and r['map']=='Celeste/1-ForsakenCity'and r['side']=='A','official')
    other=[26+104+40,25+26+79+40,104+40+26,min(q['prices'])]
    joint=[[149,120+40],[145,124+40],[145,min(other)]]
    fiveK=min(map(sum,joint))
    separate=[min(v[j]for v in joint)for j in range(2)]
    premium=fiveK-sum(separate)
    firstK=f['first5']+fiveK
    K9=f['mid']-f['toK']
    first9=firstK+K9
    east,west=[first9+w for w in f['after9']]
    strict=separate[1]
    b=dict(f,firstK=firstK,fiveK=fiveK,toK=strict,mid=K9+strict,K9=K9,jointBonus=premium,first9=first9,
          fork=[first9+v for v in f['segment']],lower=east,west=west,ms=east*17,westMs=west*17,gap=2887-east)
    # Do not misreport the combined premium as a scalar 6 -> 7 price.
    base=p['official'];five7=fiveK+K9-base[5][2]
    refs=base[:3]+[['5','7',five7,781,781-five7]]+base[5:]
    need(sum(t[2]for t in refs)==east and sum(t[4]for t in refs)==b['gap']and
         [K9,firstK,fiveK,premium,strict,first9,east,west,b['gap'],b['optimal']]==[722,936,309,4,160,1658,2575,2620,312,False],'calendar')
    return dict(fleet=q,other=other,joint=joint,dropAssignment=sum(separate),bill=b,prior=f,official=refs,
                recorded=p['recorded'],arms=p['arms'],gameAdvanced=False)
if __name__=='__main__':
    print(scoring()['bill'])
    print(upstream('read')['table']['margin'])
    print(calendarPin('read')['arcs'])
~~~~~~

<a id="src-pinbase-py"></a>
## pinbase.py

[回到本节](README.md)

~~~~~~python
"""Last unbroken 6 -> 6a link. No assumed movie, velocity or technique."""
from pathlib import Path
import sys
LP=Path(__file__).resolve().parent
sys.path.insert(0,str(LP.parent/'archway10'))
import a10base as base
from a10base import *
from a10spill import bound10,join10,rowset10
PT=LP/'trial';PC=LP/'checks'
def pinParent():
    q=LP.parent/'archway10/certificate.json'
    need(sh(q)=='0fbe70959d1ba83231c9cd1e2f0ba36bae9e024cd033462f886ac18f622f49af','locked')
    return read(q)
def pinGrid():
    # Cover every active horizontal sweep and 5px probe with actual cell data.
    grid=chan.sixgrid().splitlines();n=int(grid[0]);head=grid[:n+1];rest=grid[n+1:]
    need(len(rest)==35 and len(rest[0])==50,'layout')
    a,b=[read(b9.m.game(k))['solids']for k in ('6','6a')]
    def data(w):
        left,top=w['origin']
        return {(left//8+i,top//8+j):v for j,r in enumerate(w['rows'])for i,v in enumerate(r)}
    one,two=data(a),data(b)
    for j in range(198,206):
        for y in range(-155,-127):
            need(one[j,y]==two[j,y]==rest[y+158][j-157],'portal roof')
    new=[]
    for j,r in enumerate(rest):
        line=r[:206-157]+''.join(two.get((i,j-158),'0')for i in range(206,219))
        need(len(line)==62,'columns')
        new.append(line)
    return '\n'.join(head+new)+'\n'
def pinPhysical():
    print(len(pinGrid()))
    print([len(q)for q in chan.sixgrid().splitlines()[:5]])
    print(pinParent()['bill']['lower'])
if __name__=='__main__':pinPhysical()
~~~~~~

<a id="src-pinbill-py"></a>
## pinbill.py

[回到本节](README.md)

~~~~~~python
"""Calendar of short detours and simultaneous valuation at the *same* K."""
import pinbase
from pinbase import *
from fractions import Fraction as R
def fleetPin():
    t=cert('channel6')
    source=cert('sluice6')
    words=t['proof']['ports']['paths']
    three,four=([q for q in words if len(q)==i+1]for i in (3,4))
    need([q for q in words if len(q)<4]==[['6a','6b']] and three==source['west']['three']and
         four==source['west']['four']and len(three)==len(four)==4,'menu')
    need(all(q[-3:]==['6','6a','6b']and q[0]in ['5','5a','6a','6z','6zb']for q in three+four),'same K')
    _,city,area,field=chan.atlas()
    for k in ['6z','6','6a']:need(area[k]['windPattern']=='None'and not area[k]['space']and not area[k]['underwater'],'free')
    ws=sorted({r['type']for r in city['6z']['entities']+city['6z']['triggers']})
    need(ws==['refill','spikesUp','wire'],'west')
    joints=[city[k]['x']for k in ('6z','6','6a')]
    need(joints==[976,1296,1616]and city['6zb']['width']+city['6zb']['x']==976,'crossings')
    z=cert('siphon')['layers']
    need([z[k]['touch']for k in ('A','W','low')]==[38,42,40],'west positions')
    need([(z[k]['gate'],z[k]['slab'])for k in ('A','W','both','low')]==[(82,74),(0,78),(55,48),(0,0)],'guard')
    # Shortest direct attempt from 5 via the left/down route AGAIN.
    # For reconstruction from the high point at least 1 fee is paid.
    early=min(74,78,26+57,1+26+48)
    need(early==74,'later departure')
    high=t['bill']['options']['high']
    need(high[:2]==[25,26] and t['bill']['options']['rebuilt in 6a']==[104,40,26],'rebuild')
    need(source['bill']['toK']==157 and source['rows'][5][2]==104,'handover')
    # Earning the far passage in the only cost window in dispute.
    # 800 units (cell alarm), 5px correction, +2 pre-H, +/-8 lookup.
    hit=1300-2-5-8-15
    need(R(800*4473933,268435456)+R(1,1000)<14 and hit>976,'first far')
    # A new player at 1304 with no old momentum and <=9 steps:
    # Two full multipliers, every speed reset and every directional increase.
    z0=[(148*(327+41*i)+99)//100 for i in range(1,10)]
    need(1304-9*7-R(sum(z0)*1001,60000)-8>976,'reborn')
    # From 6z -> 6 -> K: no horizontal lift. Charge one old pending
    # multiplier and two new. Seven free columns per read plus both clips.
    dt=R(4473933,268435456)
    table=[]
    for d in range(14):
        vel=[327+41*i for i in range(1,d+1)]
        need(R(1201,1000)**3*dt+R(1,10**6)<R(179,6000),'drift')
        upper=1292+16+7*d+R(179,6000)*sum(vel)
        table.append((d,upper.__ceil__()))
    need(table[-1][1]<1644 and 3*40-2+38+14==170,'reach')
    for i,r in enumerate(three):
        need(r[0]==['5','6a','6z','6zb'][i],'partition')
    # At least 61 body steps for the far passage alone if it occurred.
    cases=[118+min(early,104),118+104,118+38+14,109+61]
    for r in four:
        cases.append(146+(early if r[0]=='5a'else 38))
    cases.append(5*37-2)
    need(min(cases)==170,'routes')
    return dict(words=three+four,west=ws,reach=table,prices=cases,high=z0,pre=early)
def costPin(direct):
    p=pinParent();f=p['bill']
    accounts=dict(body=direct+40,low=26+104+40,high=25+26+79+40,
                  rebuild6a=104+40+26,return6=170)
    paid=min(accounts.values())
    old=f['toK']
    add=paid-old
    need(old==157 and f['first6']==772 and f['mid']==879 and f['first9']==1651 and f['after9']==[917,962],'previous')
    price=f['mid']+add;first=f['first6']+price
    east,west=[first+x for x in f['after9']]
    new=dict(f,mid=price,toK=paid,first9=first,fork=[first+x for x in f['segment']],lower=east,
        west=west,ms=17*east,westMs=17*west,gap=2887-east)
    refs=[[a,b,t+add*int(a=='6'),r,w-add*int(a=='6')]for a,b,t,r,w in p['official']]
    need(sum(z[-1]for z in refs)==new['gap']and sum(z[2]for z in refs)==east,'aligned')
    return dict(offers=accounts,prior=f,bill=new,official=refs,recorded=p['recorded'],arms=p['arms'],
        previous=sh(LP.parent/'archway10/certificate.json'),gameAdvanced=False)
if __name__=='__main__':
    print(fleetPin()['reach'][-2:])
    print('sensitivity, not a price',costPin(130)['offers'])
~~~~~~

<a id="src-pinchord-py"></a>
## pinchord.py

[回到本节](README.md)

~~~~~~python
"""Abstract the paid dates after the last low body. The latent resource
is the obligation to have enough *new* pure-up attack at the next room."""
from pintrace5 import tickets
import json
from collections import Counter
from functools import lru_cache
def rate(v):return (v*1000+59)//60+1
def lip(y):
    if 965500<=y<=966000:return 966000
    if 970500<=y<=971000:return 971000
    return y
def preFees(d,H,strong):
    # An old ordinary lease must have been minted by read 47;
    # no other activation after d can yet have borrowed a fresh vertical lift.
    peak,end=(290,61)if strong>0 else(235,max(56 if d<=51 and H>=897 and strong==-1 else 58,d))
    return peak,end
def decay(v,b,t):return max(120,v-14*max(0,t-b))
def preflight(v,b,t):return max(4001,rate(decay(v,b,t)))
def resid(v,b,t,s,sp):
    # An old unpowered wallbounce may extend through s+4; a stored
    # spring lock ends at most one read past s.
    if sp==2:return decay(185,s+1,t)
    if sp:return max(decay(160,s+4,t),decay(185,s+1,t))
    return max(decay(v,b,t),decay(160,s+4,t))
def collar(H,r,breaks=0):
    # Upper height, every possible position of F0. The pure ray in flight
    # is allowed to choose the larger of retained motion and vertical propulsion.
    best=-1;cert=[]
    for j in range(len(r)):
        x=H;v=[]
        for i,z in enumerate(r):
            step=z
            if i==j:step=0 if not breaks&1 else z
            if j<i<=j+10:step=max(z,4001)
            x=lip(x+step);v.append(x)
        cert.append(x)
        if x>best:best=x
    return best,cert
@lru_cache(None)
def alarm(d,H,w,l,n=107,breaks=0):
    # d: first possible full paid read at the east elbow, inclusive.
    # s: AFTER the last read with foot g<=936, i.e. g(s)>=937.
    end=n-l
    v,b=preFees(d,H,w)
    values=[]
    for sp in (0,1):
        height=903000 if sp else H*1000
        shift=d if sp else d-1
        for s in range(shift+1,end):
            hi=preflight(v,b,s)
            height=min(936500+hi,max(height+hi,936000 if height+hi>=935500 else 0))
            if height<936500 or sp and s<d+10:continue
            narrow=bool(sp and s==d+10)
            H0=min(939009,height)if narrow else height
            steps=[rate(resid(v,b,i,s,sp+int(narrow)))for i in range(s+1,end+1)]
            best,allv=collar(H0,steps,breaks)
            values.append((best,d,s,sp,H0,v,b,steps,allv))
    return values
spec={'eastPulse':(16,19,20,108),'eastFlow':(0,21,27,108),'eastSail':(0,28,33,108)}
def typeList(rows,l):
    return Counter((x[0],x[-1],-int(l==19 and x[6]<=5),l)if x[1]else(x[0]+5,899,1,l)for x in rows)
def maxima(tab,n=107,breaks=0):
    return sorted((x for z in tab for x in alarm(*z,n,breaks)),reverse=True)
def probe(name,n=107,breaks=0):
    t=typeList(tickets(name),spec[name][1])
    m=maxima(t,n,breaks)
    print(name,n,breaks,len(t),len(m),m[0][:7],m[0][-2][:7])
    for j in (0,1):
        print('cold/hot',j,[(x[0],x[1],x[2],x[3],x[4])for x in m if (x[5]==290)==j][:3])
if __name__=='__main__':
    for k in spec:probe(k)
    probe('eastPulse',108)
    probe('eastPulse',107,1)
~~~~~~

<a id="src-pinclasses-py"></a>
## pinclasses.py

[回到本节](README.md)

~~~~~~python
"""A licensed date observation from a larger deadline is necessary
at the same date in a smaller subcase. Stop asking a known-false question."""
import pinbase
from pinsocket import *
def classPin(opt):
    family,body=opt.split('!',1)
    n,m,s=socketPin(body)
    need(family in ('A','W','D'),'inlet')
    if family!='D':s=chan.inject(s,"constexpr char entryType='D';","constexpr char entryType='"+family+"';")
    return n,m,s
def cropPin(raw,n):
    t=list(yl.pagesH(raw));need(len(t)>=n and n>=2 and not t[-1][0],'late horizon')
    return raw[:t[n-1][1]]+bytes(4)
def subsetPin(k,arg,prev,replay=False,fn=classPin):
    n,m,s=fn(arg)
    cap=prev+'-to'+str(n)
    t=PT/(cap+'.bin')
    v=cropPin((PT/(prev+'.bin')).read_bytes(),n)
    yl.depositH(t,v,not t.exists())
    return zipPin(k,arg,cap,fn,[q for q in (18,31,42,51,60,69,78,86,94,101,108,114,120,125)if q<n-3],replay)
if __name__=='__main__':
    for x in sys.argv[1:]:subsetPin(*x.split(':'))
~~~~~~

<a id="src-pinclock-py"></a>
## pinclock.py

[回到本节](README.md)

~~~~~~python
"""Two small domains before adding spatial resolution.
(1) fast-fall attack: an upper day on the rise of maxFall.
(2) bonk contact: remaining short varJump windows cannot survive."""
import pinbase
from pinpath import *
def dropPin(s):
    c=chan.inject
    need(s.count('a.ground=1;')==1 and s.count('a.ground=0;')==1,'overwrite each bank')
    # At ph1 LOW bit is exact. At ph2 and ph0 it is dead.
    s=re.sub(r'\b([abv])\.ground\b',r'(\1.ground&1)',s)
    s=c(s,'(a.ground&1)=0;', 'a.ground&=254;')
    s=c(s,'(a.ground&1)=1;', 'a.ground|=1;')
    s=c(s,'void bank(int x,int y,int q,Sky b){',r'''void bank(int x,int y,int q,Sky b){
    int f=int(b.ground)>>1;
    if(q!=N)f=0;
    else if(b.d>=160*YS)f=min(16,f+1);
    else f=max(0,f-1);
    b.ground=f<<1;''')
    s=c(s,'        b.d=min(240*YS,int(p.d)+901);',r'''        // Even if p.d is ABOVE today's target, Approach need not clamp!
        // The least guaranteed brake then is 899, since the speed is high.
        int target=160*YS+300*(p.ground>>1)+1;
        b.d=min({240*YS,int(p.d)+901,max(int(p.d)-899,target)});''')
    s=s.replace('Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();a.vy(105*YS);a.jump=11;',
          'Sky a{};a.ground=32;a.either();a.charged=1;a.zeroX();a.zeroY();a.vy(105*YS);a.jump=11;')
    # Last local player creation: allow any old maxFall as well.
    s=s.replace('Sky a{};a.tall();a.charged=1;a.zeroX();a.zeroY();a.clk=12;a.kick=v;',
          'Sky a{};a.ground=32;a.tall();a.charged=1;a.zeroX();a.zeroY();a.clk=12;a.kick=v;')
    need(s.count('a.ground=32;')==1,'fresh')
    return s
def bonkPin(s):
    return chan.inject(s,'        if(q==U)q=T;',r'''        // Corrected ceilings returned by emit() already; only the
        // ordinary failed ceiling branch is subject to this cancellation.
        if(s.jump<9)s.jump=0;
        if(s.high<9)s.high=0;
        if(s.half<9)s.half=0;
        if((s.kick&127)<9)s.kick&=128;
        if(q==U)q=T;''')
def spikePin(s):
    return chan.inject(s,'x>=149&&x<=171&&y>=97&&y<=122)a.charged=1;',
           'x>=149&&x<=171&&y>=99&&y<=(a.leg?122:117))a.charged=1;')
def clockPin(opts):
    p,key=opts.split('/')
    n,m,s=baseOpt(key)
    for i,f in enumerate((dropPin,bonkPin,spikePin)):
        if int(p)&(1<<i):s=f(s)
    return n,m,s
if __name__=='__main__':farPin(sys.argv[1:],clockPin)
~~~~~~

<a id="src-pincrest-py"></a>
## pincrest.py

[回到本节](README.md)

~~~~~~python
"""Refine the *supply* of competitive eastward velocity. Never assume
a true path even goes across the upper spikes without visiting the lower chamber."""
import pinbase
from pinpolar import *
def ridgePin(p):
    n,g,b,ll=map(int,p.split('.'))
    fg=r'''
    flags|=256;
    if(x<100){
        if(y<=146)flags|=1+2;
        if(channel>=840){
            flags|=32+8;
            if(channel>=1150)flags|=16+4;
        }
    }else if(x<263){
        flags|=1+2;
        if(y<=122||channel>780)flags|=8+128;
        if(channel>=920){
            flags|=4+32+16;
            key|=K(min(127,(channel-920)/WIDE0+1))<<49;
            key|=K(a.r>=a.wr[0])<<57;
            key|=K(bool(a.jump))<<58;
        }
    }else{
        flags|=2;
        if(channel>=965)flags|=32+4;
        if(channel>=1240){
            flags|=16+8;
            key|=K(min(63,(channel-1240)/WIDE1+1))<<49;
        }
    }'''.replace('WIDE0',str(ll)).replace('WIDE1',str(2*ll))
    if b&1:fg+=r'''
    if(y<=130&&x>=146&&channel>1320){
        flags|=128+16;
        key|=K(int(a.ay)/901)<<59;
        key|=K(bool(a.grace))<<61;
    }'''
    if b&2:fg+=r'''
    if(x>=121&&channel>=900){
        if(x<=187)flags|=4096;
        key|=K(bool(a.attack))<<61;
        key|=K(a.clk==12)<<58;
        key|=K(bool(a.jump||a.half))<<56;
    }'''
    if b&4:fg+=r'''
    if(x<100&&y<170){
        flags|=128+16;
        key|=K(a.high)<<53;
        if(channel>=540)flags|=4+8+32;
        if(a.u>=0)key|=K(bool(a.jump))<<58;
    }'''
    if b&8:fg+=r'''
    if(x>=260&&channel>1210){
        flags|=128+16;
        key|=K(a.jump)<<57;
        key|=K(bool(a.half))<<61;
        key|=K(a.d>7200)<<56;
    }'''
    chan.rules['xridge']=fg
    return polarPin(str(g)+'/0/D.'+str(n)+'.320.xridge')
if __name__=='__main__':farZip(sys.argv[1:],ridgePin)
~~~~~~

<a id="src-pindock-py"></a>
## pindock.py

[回到本节](README.md)

~~~~~~python
"""Authenticate a cut of a necessary, not speculative, support trace.
Challenge a fresh transfer on the entire remaining obligation.
The licensed dates before the split have already been checked on every root."""
import pinbase
from pinpay import *
import numpy as np
def reservePin(owner,write=False):
    prior=read(PC/(owner+'.entry.json'))
    seg=next(v for v in prior['stages']if v['hi']==69)
    need(all(v['counts']['terminal']==0 for v in prior['stages']if v['hi']<=69),'no unasked goal')
    blob=PT/(owner+'.renew')
    need(sh(blob)==seg['to'],'paid relay')
    masks=gzip.decompress((PC/(owner+'.gz')).read_bytes())
    need(yl.digestH(masks)==prior['masks'][owner][1],'licensed')
    with blob.open('rb')as r:day,N=struct.unpack('<II',r.read(8))
    grid=np.fromfile(blob,np.uint8,offset=8).reshape(-1,64)
    need(day==69 and N==seg['last']==len(grid) and grid[:,9:12].max()==0 and grid[:,8].max()<=1,'header')
    v=grid[grid[:,8]==0]
    ids=np.ascontiguousarray(v[:,:8]).view('<u8').reshape(-1)
    k=(ids&0xffffffff).astype('<u4')
    x=k&511;y=(k>>9)&255;q=((k>>17)&15).astype('int32')
    clk=v[:,48].astype('int32')
    mark=v[:,50].astype('int32')
    phase=np.where(q<=1,q+73*mark,np.where(q==2,q,3+(q-3)*10+clk-1))
    need(phase.max()<=74 and np.all((q<3)|(clk<=10)) and np.all(phase>=0),'alphabet')
    stamp=(x+(y<<9)+(phase<<17)).astype('<u4')
    count,a,b=list(yl.pagesH(masks))[68]
    keys=np.frombuffer(masks,'<u4',count,a+4)
    idx=np.isin(stamp,keys)
    w=v[idx]
    need(len(w)>0 and x[idx].max()<340 and len(set(stamp[idx]))==count,'day 69')
    raw=struct.pack('<II',69,len(w))+w.tobytes()
    p=PC/(owner+'.packet')
    yl.depositH(p,raw,write)
    return dict(owner=owner,all=N,clear=len(v),funded=len(w),keys=count,paid=sh(blob),source=sh(p),
        range=[int(x[idx].min()),int(x[idx].max()),int(y[idx].min()),int(y[idx].max())])
def gravityPin(s):
    # First try guards only. All exact tags are retained elsewhere.
    return chan.inject(s,'            if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;',
    r'''            if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;
            if(s.u<=0|| (abs(d)==5&&(s.r<-1||s.l<-1)))continue;''')
def gradePin(src,levels,lo=70):
    # key[0..29] remains the original location, phase, stock, mark, high, grace boolean,
    # ascent class, ground; [59..63] holds grace, brick and phase. Refinement may freely alias.
    return chan.inject(src,'    return key;',r'''
    if(day>=STARTPIN){
        const int t=(x<163?0:x<232?1:x<322?2:3);
        constexpr int scales[]={SCALEPIN};
        int st=scales[t];
        if(st){
            int fast=max(int(a.r),int(a.wr[0]));
            K k=a.clk;
            k=k*4+bool(a.wr[0])+2*bool(a.wl[0]);
            k=k*3+int(a.r<0)+2*int(a.l<0);
            k=k*3+int(a.u<=0)+int(a.d>=0);
            k=k*3+int(a.leg)+2*int(a.i1);
            k=k*4+bool(a.jump)+2*bool(a.half);
            k=k*2+bool(a.attack);
            if(st&1)k=k*71+clamp((fast-691)/23+1,0,70);
            if(st&2)k=k*17+clamp((a.d+1200)/990,0,16);
            if(st&4)k=k*5+a.ay/721;
            if(st&8)k=k*6+a.ax/601;
            if(st&16)k=k*13+a.jump+a.half;
            if(st&32)k=k*7+((a.ground>>1)/3);
            if(st&64)k=k*19+clamp((int(a.u)+14400)/1500,0,18);
            if(st&128)k=k*7+min(6,(a.high+1)/2);
            if(st&256)k=k*29+clamp((int(a.l)+2630)/88,0,28);
            if(st&512)k=k*5+a.by/721;
            if(st&1024)k=k*5+a.bx/721;
            if(st&2048)k=k*3+bool(a.hop)+2*bool(a.refund);
            k^=k>>25;k*=0x6eed0e9da4d94a4fULL;k^=k>>28;
            key=(key&~(((K(1)<<29)-1)<<30))|((k&((K(1)<<29)-1))<<30);
        }
    }
    return key;'''.replace('STARTPIN',str(lo)).replace('SCALEPIN',','.join(map(str,levels))))
def dockSpec(owner,plan):
    f,a,_,_,_=payList()[owner]
    need(owner in ('annex','winch'),'origin')
    n,m,s=f(a)
    g,*ls=map(int,plan.split('.'))
    need(len(ls) in (4,5),'features')
    if g&1:s=gravityPin(s)
    s=gradePin(s,ls[:4],ls[4]if len(ls)>4 else 70)
    return n,m,s
def dockRead(k,owner,opt,horizon=None,act='probe',form=dockSpec):
    # horizon is a lower bound criterion, not an alteration of physics:
    # the body sees the original challenge length even when checks stop early.
    n,m,s=form(owner,opt)
    stop=n if horizon is None else horizon
    need(70<=stop<=n,'proof range')
    val=act=='mark';probe=act=='probe'
    root=PT if probe else PC
    out=root/(k+'.dock')
    prog=bound10(s,True)
    if probe:
        prog=between(prog,'    if(support.empty()||parent){','\n}\nvoid early(',r'''    if(exits==1){
        cout<<"Alert "<<day<<" "<<X(src->z[0].id)<<endl;
    }''')
    if not probe:
        need(not val or not out.exists(),'write once')
        yl.depositH(PC/(k+'.cpp'),prog.encode(),val)
    source=PC/(owner+'.packet')
    t=time.monotonic()
    with tempfile.TemporaryDirectory(dir=PT)as u:
        p=Path(u);a=p/'g';v=p/'v';a.write_bytes(pinGrid().encode())
        w=read(PC/(owner+'.entry.json'))
        v.write_bytes(gzip.decompress((PC/(owner+'.gz')).read_bytes()))
        need(w['masks'][owner][1]==sh(v)and w['world']==sh(a)and n==w['n'],'prior')
        if act=='read':tx=out.read_bytes().decode()
        else:
            try:tx=wsl(chan.hall.compile(p,prog),a,str(n),str(m),'0','-',v,'70',str(stop),source,p/'final',timeout=377)
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
                log=PT/f'{k}-{time.time_ns()}.adverse'
                log.write_text(str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
                print(str(exc.stderr)[:120],str(exc.stdout)[-110:],flush=True)
                raise
    rows=rowset10(tx,69,stop);last=tx.splitlines()[-1].split()
    need(last[::2]==['Cleared','red','tainted','support','terminal']and last[3:8:2]==['0']*3,'closure')
    need(probe or last[-1]=='0','leak')
    need(rows[0][1]*64+8==source.stat().st_size and all(x[4]==y[1]for x,y in zip(rows,rows[1:])),'state')
    if probe:
        if out.exists():need(tx.encode()==out.read_bytes(),'prior probe')
        else:out.write_bytes(tx.encode())
    else:yl.depositH(out,tx.encode(),val)
    stats=dict(claim=stop,name=k,owner=owner,body=sh(out),src=yl.digestH(prog.encode()),mode=opt,fromPacket=sh(source),
        width=rows[0][1],steps=int(last[1]),peak=max(max(r[1:5])for r in rows),terminal=int(last[-1]))
    if act!='read':print(k,round(time.monotonic()-t,1),stats['width'],stats['steps'],stats['peak'],[l for l in tx.splitlines()if l.startswith('Alert')],stats['terminal'],flush=True)
    return stats
if __name__=='__main__':
    if sys.argv[1]=='reserve':
        for k in sys.argv[2:]:print(reservePin(k,True))
    else:
        for arg in sys.argv[1:]:
            name,owner,s=arg.split(':')
            dockRead(name,owner,s)
~~~~~~

<a id="src-pinfilms-py"></a>
## pinfilms.py

[回到本节](README.md)

~~~~~~python
"""Authentic controls for the boundary-to-boundary recurrence. A check can
break a proposed rule, never establish its universal validity."""
import pinbase
from pinroom import *
jt=chan.test6
def pinCases(original=False):
    c=jt.sample(False,original)
    early=c['cases']['values']+c['early']['rows']
    a=jt.breadth(early)
    need(len(early)==805 and len(a)==4025,'Sluice controls')
    # Reconstruct the final paid step of 6 across a side transition,
    # not the observations taken on its first frame.
    g=jt.g
    body=g.sim.expand(g.ROW[6])
    ride=g.sim.expand(g.ROW[7])[:23]
    room=jt.video.game
    need(ride==g.sim.expand(['3','5,R','15,L']),'prefix')
    orig=g.sim.expand(g.join(g.ROW[:6],enter_after_last=True))
    need(len(orig)==read(room('6'))['frame']-read(g.START)['frame'],'head')
    allr,=g.runs([dict(inputs=g.join(g.ROW),time=True,stop_on_room=False)])
    need(allr['time']==2887*170000 and allr['events'][-1][1:]==['cutscene','end_city'],'same movie')
    q=list(jt.video.bat('6',[jt.jobs(body[:-1])]))[0]
    start=jt.getpose(q['player'])
    tests=[];labels=[]
    for mask in ('R,D,G','R','R,D','D','','L','L,D','R,G','D,J','R,D,J','L,G','R,K','R,J','G'):
        tail=body[:-1]+[mask]+['']*40
        tests.append(jt.jobs(tail,False));labels.append(mask)
    batch=list(jt.video.bat('6',tests))
    arrivals=g.runs([jt.jobs(orig+g.sim.expand(v['inputs']),False)for v in tests])
    crossing=[]
    for label,r,z in zip(labels,batch,arrivals,strict=True):
        if r['room']!='6a' or not r['events']or r['events'][-1][1]!='entered':continue
        b=jt.getpose(r['player'])
        need(b==jt.getpose(z['player'])and z['time']==(818+155)*170000 and r['time']==155*170000,'fresh crossing')
        crossing.append([115,0,*start,*b])
    need(crossing and crossing[0][37:44]==[340,64,0,1398,-1398,-8100,8100],'seam')
    # Vary the exact contact with the plate and every paid step before it.
    # Three raw frozen frames at the start of this archived 6a input.
    directions=['','R','L','R,J','G','L,D','R,X','R,D,Z','D','D,K','R,U,X','U,Z','R,U','U','L,X','K']
    tasks=[];ix=[]
    for k in range(2):
        w=ride if not k else g.sim.expand(['4','4,R','15,L'])
        for t in range(3,23):
            for e in dict.fromkeys([w[t]]+directions):
                ix.append((k,t,e==w[t]));tasks.append(jt.jobs(w[:t]+[e]))
    controls=jt.video.bat('6a',tasks)
    late=[];current={};cases=[]
    for (k,t,base),r in zip(ix,controls,strict=True):
        if t==3:pr=crossing[0][37:]
        else:pr=current[k,t-1]
        if r['stop']!='done' or r['time']!=(t-2)*170000:continue
        b=jt.getpose(r['player'])
        if base:
            current[k,t]=b
            if t>=20:cases.append([k,t-2,*b[:7]])
        if pr[1]<117:late.append([115+t-2,0,*pr,*b])
    need(current[0,22][:2]==[388,117] and current[1,21][:2]==[387,112],'shelf')
    return [a[:],crossing,late],dict(keys=labels,plots=cases,prior=sh(jt.C6/'contacts.json'))
def pinTest(groups,raw,name='standard',m=320,why=None):
    p=jt.video.probe_code(raw)
    p=chan.inject(p,'if(w.y<=EV){','if(w.x>=340&&w.y>=117){')
    p=chan.inject(p,'&&z.a.covers(w.a)','&&(z.a.kick>=128)==(w.a.kick>=128)&&z.a.covers(w.a)')
    if why:p=why(p)
    with tempfile.TemporaryDirectory(dir=PT)as u:
        d=Path(u);exe=chan.hall.compile(d,p);h=d/'g';h.write_bytes(pinGrid().encode())
        sums=[]
        for j,v in enumerate(groups):
            w=d/f'x{j}'
            w.write_bytes(''.join(' '.join(map(str,[i,*q]))+'\n'for i,q in enumerate(v)).encode())
            try:res=wsl(exe,h,w,str(m),'all')
            except subprocess.CalledProcessError as err:
                errf=PT/f'{name}-{time.time_ns()}.refusal'
                errf.write_text(str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
                print(errf.name,str(err.stderr)[:101],str(err.stdout)[-68:]);raise
            ids=[int(q.split()[1])for q in res.splitlines()if q.startswith('miss ')]
            last=res.splitlines()[-1].split()
            if not why and ids:
                errf=PT/f'{name}-{j}-{time.time_ns()}.json'
                yl.keep(errf,dict(ids=ids,failedRows=[v[i]for i in ids[:24]],summary=last,raw=res,code=p),True)
                print(errf.name,len(ids),res.splitlines()[0],flush=True)
                raise ValueError('motion containment')
            need(last[::2]==['tested','miss','terminal'] and int(last[1])==len(v) and int(last[3])==len(ids),'recap')
            sums.append([list(map(int,last[1::2])),ids])
    return dict(file=yl.digestH(p.encode()),result=sums)
if __name__=='__main__':
    tests,z=pinCases('--original'in sys.argv)
    print(list(map(len,tests)),z['plots'][-3:])
    print(pinTest(tests,baseCase('D',129,320)))
~~~~~~

<a id="src-pinfinaltests-py"></a>
## pinfinaltests.py

[回到本节](README.md)

~~~~~~python
"""Causal checks. The exact grace partition is not an upward-closed
coordinate and is never widened for the positive or adverse probes."""
import pinbase
from pinpay import *
from pintests import *
def checkClockPin(source=False):
    g,z=pinCases(source)
    for i,row in enumerate(g[0]):row[2+20]=g[0][i//5*5][2+20]
    for group in g:
        for row in group:row[2+28]=32
    f,late=fallPinTest()
    out={}
    for k in ('winch','clair'):
        method,opt,*_=payList()[k]
        s=method(opt)[-1]
        out[k]=pinTest(g+[f],s,'tight'+k)
    return out
if __name__=='__main__':print(checkClockPin('--original'in sys.argv))
~~~~~~

<a id="src-pingate-py"></a>
## pingate.py

[回到本节](README.md)

~~~~~~python
"""Discrete seam and landing tests for the joint body update."""
import pinbase
from pinbase import *
def gatePin():
    grid=pinGrid();lines=grid.splitlines()
    need(len(lines)==43 and all(len(k)==62 for k in lines[8:]),'board')
    old=cert('channel6')['proof']
    need(json.loads(json.dumps(chan.elbow()))==old['ground'],'cold map')
    levels=cert('sluice6')['physical']['actors']
    for k in ['6','6a']:need(sh(b9.m.game(k))==levels[k]['path'],'room')
    plates=levels['6a']['boards']
    need(plates==[[1640,-1128,24,5],[1664,-1080,32,5],[1816,-1136,40,5]],'platforms')
    field=lines[8:]
    # Global production coordinates, independent of helper masks.
    def rock(x,g,h):
        return any(field[j+158][i-157]=='1'for j in range((-g-h)//8,(-g-1)//8+1)
                   for i in range((x-4)//8,(x+3)//8+1))
    boundary=[]
    for k in ['6','6a']:
        snap=read(b9.m.game(k))['solids'];x,y=snap['origin']
        count=0
        for j,row in enumerate(snap['rows']):
            for i,c in enumerate(row):
                tx=x//8+i;ty=y//8+j
                if k=='6'and not (158<=tx<=205):continue
                if k=='6a'and not (198<=tx<=218):continue
                if not -155<=ty<=-127:continue
                need(c==field[ty+158][tx-157],'apron')
                count+=1
        boundary.append(count)
    under=[];slip=[]
    for h in (6,11):
        for x in range(1612,1634):
            need(all(not rock(x,g,h)for g in range(1128,1203)) and rock(x,1127,h),'side contact')
        for x in range(1620,1693):
            need(all(not rock(x,g,h)for g in range(1119,1124))==(1644<=x<=1692),'drop')
        # All intersections through the plate in the destination chart, including
        # hypothetical landing correction and narrow headroom.
        def lip(x,g):return g==1128 and 1637<=x<=1667
        def supported(x,g):return rock(x,g-1,h)or lip(x,g)
        for x in range(1603,1693):
            for g in range(1124,1221):
                if rock(x,g,h)or not supported(x,g):continue
                under.append((x,g,h))
                need(not rock(x,g,11),'stand up')
                for s in [-1,1]:
                    for a in range(1,5):
                        j=x+a*s
                        if supported(j,g):continue
                        need(all(not rock(x+s*u,g,h)for u in range(1,a+1)),'free slide')
                        slip.append((x,g,h,s,a));break
        for x in range(1637,1668):
            for g in range(1122,1129):
                if not rock(x,g,h):need(not rock(x,1128,h),'lift through')
        # All clamp and top-calculation probes (the real frustum is wider).
        need(not any(rock(x,g,h) for x in range(1613,1623)for g in range(1128,1222)),'no seam bevel')
    need(sorted(set(g for _,g,_ in under))==[1128],'flat')
    platform=[x for x,y,h in under if h==6 and x>=1620]
    need(platform==list(range(1620,1668)),'plate reach')
    need(set(x for x,g,h,d,a in slip if x>=1620)==set(range(1664,1668)),'lip')
    return dict(old=old['ground'],area=levels,grid=yl.digestH(grid.encode()),cells=boundary,
        seam=[1613,1633,1128,1202],supports=len(under),plate=[platform[0],platform[-1]],slips=slip)
def envelopePin():
    # A bound for arbitrary unrepresented fast-fall history. Intervals may
    # run to the last paid day. Compare each threshold both sides on the
    # largest admissible binary32 update, not the displayed velocity.
    f=lambda x:struct.unpack('f',struct.pack('f',x))[0]
    dt=f(float(cert('landmarks')['source']['unitDelta']))
    inc=f(dt*300);gravity=f(dt*900)
    need(5<=inc<5.00002 and 15<=gravity<15.001 and dt==4473933/268435456,'step')
    levels={le:160+le*5 for le in range(0,17)}
    margin=[]
    for i in range(129):
        nxt={}
        for f0,v in levels.items():
            for t,raw in [(min(f0+1,16),min(f(v+inc),240)),(max(f0-1,0),max(f(v-inc),160))]:
                nxt[t]=max(nxt.get(t,0),raw)
        levels=nxt;mx=max((v-160-5*k)*60 for k,v in levels.items())
        need(mx<1,'credit')
        margin.append(mx)
    left=[f(.20),f(.25),f(.15)]
    turns=[]
    for idx,h in enumerate(left):
        v=h;a=[]
        while v>0:
            a.append(v);v=f(v-dt)
        turns.append(a)
    return dict(level=levels,dt=dt,inc=inc,gravity=gravity,worst=max(margin),bonk=turns)
if __name__=='__main__':
    a=gatePin();print(a['cells'],a['supports'],a['slips'][:2]);print(envelopePin()['worst'])
~~~~~~

<a id="src-pinlimit-py"></a>
## pinlimit.py

[回到本节](README.md)

~~~~~~python
"""Small proof obstruction. Neither end_city nor the chapter time is inferred from motion."""
from pinrejoin import *
def replay():
    u,w=starting();tape=b1(u)[34]+['']*2+['R']*11+['R,K']*8+w[1108:]
    need(digest(tape)=='c97dd7bf6211a3f1451ebab0919578a10dd9f024973ece1cab5525b933a57bf7','witness')
    bases=inputs()
    raw={'d0':w,'native':film(next(z for z in bases if z[0]=='native')),'patch':tape}
    bills={};cuts={};films={}
    with Batch()as b:
        rs=b.run([dict(inputs=g.sim.compress(a),time=True,rows='all',stop_on_room=False) for a in raw.values()])
        for k,v in zip(raw,rs,strict=True):
            need(v['stop']=='cutscene'and v['events'][-1][1:]==['cutscene','end_city']and
                 len(v['times'])==len(raw[k])and v['time']==v['times'][-1]and v['time']%C==0,'full movie')
            rooms=[[f-fbase,r,v['times'][f-fbase-1]//C]for f,code,r in v['events']if code=='entered']
            need([x[1]for x in rooms]==ROOM[1:-1],'order')
            (begin,_,d6),(mid,_,da),(last,_,db)=rooms[5:8]
            end=v['time']//C
            # Complete integer trace at and between the two definitions of the cut.
            # Use exact integer checks, not an approx comparison with a half-boundary.
            seq=[begin,*range(mid,last-40+1)]
            states=rollPin(b,[raw[k][:i]for i in seq])
            need(states[0]['room']=='6'and states[0]['time']==C*d6,'6 clock')
            ps=states[0]['player'];arm=[ps[z] for z in ['Position','Speed','DashDir','dashAttackTimer','wallSpeedRetained','wallSpeedRetentionTimer']]
            clean=[]
            for i,r in zip(seq[1:],states[1:],strict=True):
                need(r['time']==v['times'][i-1]and r['stop']=='done' and
                     (i==last-40 or r['room']=='6a'and not r['transitioning']),'track')
                p=r['player']
                clean.append([i,r['time']//C,*p['Position'],*p['Speed'],p['Dashes']])
            door=[z for z in clean if 1699<=z[2]<=1703]
            need(door and max(-z[3]for z in door)<=1058,'D')
            tail=door[-1]
            crossings=[z for a,z in zip(clean,clean[1:])if z[0]<tail[0]and a[3]<=-1124 and z[3]>=-1123 and z[2]<1699]
            need(crossings and all(z[2]>1703 for z in clean if z[0]>tail[0]),'pass east')
            head=crossings[-1]
            need(1644<=head[2]<=1692 and 1644<=head[2] and head[3]<=-1119,'K')
            ck=head[1]
            bills[k]=[d6,da,ck,db,end,ck-d6,db-ck,end-ck]
            cuts[k]=dict(start=arm,entry=clean[0],K=head,D=tail,integer=digest(clean),raw=digest(raw[k]),rate=17)
            films[k]=rooms
    need(bills=={'native':[818,973,993,1159,2887,175,166,1894],'d0':[825,973,993,1159,2887,168,166,1894],
        'patch':[825,973,989,1192,2920,164,203,1931]},'cost pairs')
    need(arm[2]==[0,-1]and arm[3]>0 and cuts['native']['start'][3]<=0,'phase')
    return dict(bills=bills,cuts=cuts,source='method d0',replacement=g.sim.compress(tape[1045:-len(w[1108:])]),delete=[1045,1108],
         rooms=films,newNative=False)
if __name__=='__main__':
    x=replay()
    print(x['bills'],x['cuts']['patch']['K'],flush=True)
    m=PP/'limit.json';a=(compact(x)+'\n').encode()
    if '--publish' in sys.argv:
        need(not m.exists(),'immutable')
        m.write_bytes(a)
    if '--check'in sys.argv or '--publish'in sys.argv:need(m.read_bytes()==a,'receipt')
~~~~~~

<a id="src-pinpatch-py"></a>
## pinpatch.py

[回到本节](README.md)

~~~~~~python
"""The 164 local prefix: reachability of a continuation is a separate
obligation even after the budget to first K has been paid."""
from pinrescue import *
def b1(u):
    return [u+['L,D,X']*5+['D']*(j-5)+['R,J']*d+['R']*(30-d)
       for j in range(22,37)for d in (3,4,5,6,7,9,12,16)]
def floorPin(u,b):
    v=b1(u)
    q=rollPin(b,v)
    out=[]
    for i,r in enumerate(q):
        if r['stop']!='done' or r['room']!='6a':continue
        p=r['player'];x,y=p['Position']
        if p['Dashes']==1 and 1669<=x<=1732 and y==-1040:
            out.append((x,r['time']//C,i,v[i]))
    return out
def viewPin():
    u,w=starting()
    with Batch()as b:
        v=floorPin(u,b)
        print(len(v),[q[:3]for q in sorted(v)[::max(1,len(v)//7)]],flush=True)
        if v:
            # inspect topology for an upward rejoin
            z=next(iter(sorted(v)))
            r=b.run([dict(inputs=g.sim.compress(z[-1]),time=True,rows='all',stop_on_room=False)])[0]
            print(z[2],g.sim.compress(z[-1][len(u):]))
            print([(round(x,1),round(-y,1),int(h),int(k),q,t)for f,x,y,h,k,m,q,t in r['frames'][len(u)::5]])
if __name__=='__main__':viewPin()
~~~~~~

<a id="src-pinpath-py"></a>
## pinpath.py

[回到本节](README.md)

~~~~~~python
from pinroom import *
import shutil
def pilotPin(k,options,prior,fn,dates,repeat=False):
    n,m,src=fn(options)
    b=[0,*dates,n]
    need(all(a<c for a,c in zip(b,b[1:])),'spans')
    prog=bound10(src,False)
    post=PT/(k+'.out');lens=PT/(k+'.bin')
    need(repeat or not post.exists()and not lens.exists(),'separate output')
    now=time.monotonic();heads=[];tails=[];rows=[];pressure=[]
    with tempfile.TemporaryDirectory(dir=PT)as tmp:
        p=Path(tmp);a=p/'g';a.write_bytes(pinGrid().encode());pending=p/'ledger'
        exe=chan.hall.compile(p,prog)
        for l,r in zip(b,b[1:]):
            need(shutil.disk_usage(tmp).free>5200*2**20,'space before span')
            try:
                output=wsl(exe,a,str(n),str(m),'0',pending,(PT/(prior+'.bin'))if prior else '-',
                     str(l+1),str(r),p/f'x{l}',p/f'x{r}',timeout=480)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as ex:
                log=PT/f'proposal-{k}-{time.time_ns()}.log'
                log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
                print(log.name,str(ex.stderr)[:187],str(ex.stdout)[-151:],flush=True)
                raise
            join10(rows,rowset10(output,l,r))
            if r<n:need((p/f'x{r}').stat().st_size==8+64*rows[-1][4],'relay')
            if l:(p/f'x{l}').unlink() # private used relay only
            for line in output.splitlines():
                if line.startswith('Goal '):heads.append(line)
                if line.startswith(('V ','root ')):tails.append(line)
            tot=sum(q.stat().st_size for q in p.glob('g.shard*'))
            pressure.append([l+1,r,tot])
            print(k,l+1,r,rows[-1][4],tot//2**20,round(time.monotonic()-now,1),len(heads),flush=True)
        need(len(tails)==n+1 and tails[-1].startswith('root '),'all reverse slices')
        packed='\n'.join([' '.join(map(str,r))+' 'for r in rows]+heads+tails)+'\n'
        if repeat:
            need(pending.read_bytes()==lens.read_bytes() and rows==b9.stripH(k,post.read_text()) and
                 [q for q in post.read_text().splitlines()if q.startswith(('V ','root ','Goal '))]==heads+tails,'monolithic equality')
        else:
            pending.rename(lens)
            post.write_bytes(packed.encode())
    print('proposal',k,heads[:1],tails[-1],lens.stat().st_size,flush=True)
    return pressure

def certifyPin(k,fn,opt,prior,publish,dates,act='read',locked=None):
    n,m,s=fn(opt)
    b=[0,*dates,n]
    need(act in ('read','test','mark') and all(l<r for l,r in zip(b,b[1:])),'segments')
    val=(act=='mark');target=PC/(k+'.entry.json')
    need(not val or not target.exists(),'archived')
    start=time.monotonic()
    prog=bound10(s,True)
    code=PC/(k+'.cpp')
    yl.depositH(code,prog.encode(),val)
    trail=[];rows=[];masks={};terms=[]
    with tempfile.TemporaryDirectory(dir=PT)as temp:
        p=Path(temp);f=p/'g';grid=pinGrid();f.write_bytes(grid.encode())
        def sheet(r):
            if not r:return '-'
            file=PC/(r+'.gz');dst=p/(r+'.bin')
            if r==k and val and not file.exists():
                buf=(PT/(r+'.bin')).read_bytes()
                file.write_bytes(gzip.compress(buf,compresslevel=2,mtime=0))
            v=gzip.decompress(file.read_bytes())
            base_n=n
            if r==prior:
                old=read(PC/(r+'.entry.json'))
                base_n=old['n']
                if base_n>n:
                    from pinclasses import cropPin
                    need(len(list(yl.pagesH(v)))==base_n and old['masks'][r][:2]==[sh(file),yl.digestH(v)],'whole prior')
                    v=cropPin(v,n)
            dst.write_bytes(v)
            u=list(yl.pagesH(v))
            need(len(u)==n and not u[-1][0],'span')
            masks[r]=[sh(file),sh(dst),sum(y[0]for y in u)]
            if r==prior:
                need((base_n>n or old['masks'][r]==masks[r])and old['world']==sh(f)and base_n>=n and old['summary']['terminal']>0,'prior')
            return dst
        params=[f,str(n),str(m),'0',sheet(k if publish else None),sheet(prior)]
        exe=chan.hall.compile(p,prog) if act!='read'else None
        h=None
        for i,(l,r)in enumerate(zip(b,b[1:])):
            record=PC/(k+f'-{r}.out')
            incoming=h
            if act=='read':
                tx=record.read_bytes().decode()
                h=read(target)['stages'][i]['to']
            else:
                a=p/f'slot{l}';z=p/f'slot{r}'
                try:tx=wsl(exe,*params,str(l+1),str(r),a,z,timeout=452)
                except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
                    log=PT/f'rebuild-{k}-{time.time_ns()}.log'
                    log.write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
                    print(log.name,str(err.stderr)[:128],str(err.stdout)[-120:],flush=True)
                    raise
            more=rowset10(tx,l,r)
            if act!='read':
                if incoming:
                    need(sh(a)==incoming,'reopened')
                    a.unlink()
                h=None
                if r!=n:
                    with z.open('rb')as v:need(struct.unpack('<II',v.read(8))==(r,more[-1][4]),'frontier')
                    need(z.stat().st_size==8+64*more[-1][4],'stride')
                    h=sh(z)
                    if k in ('annex','winch') and r==69:
                        yl.depositH(PT/(k+'.renew'),z.read_bytes(),val)
            need(bool(h)==(r!=n)and (not h or len(h)==64),'edge')
            join10(rows,more)
            last=tx.splitlines()[-1].split()
            need(len(last)==10 and last[::2]==['Cleared','red','tainted','support','terminal'],'last')
            summary=dict(zip(last[::2],map(int,last[1::2]),strict=True))
            terms.append(summary)
            yl.depositH(record,tx.encode(),val)
            t=dict(lo=l+1,hi=r,source=incoming,to=h,first=more[0][1],last=more[-1][4],counts=summary,receipt=sh(record))
            if exe:print(k,l+1,r,round(time.monotonic()-start,1),t['last'],summary['Cleared'],summary['terminal'],flush=True)
            trail.append(t)
    summary={name:sum(w[name]for w in terms)for name in terms[0]}
    packed='\n'.join(' '.join(map(str,z))+' 'for z in rows)+'\n'+' '.join(a+' '+str(v)for a,v in summary.items())+'\n'
    d=b9.decodeP(k,n,s,m,prior,masks,prog,grid,packed,publish)
    need(bool(d['summary']['terminal'])==bool(publish)and d['peak'] and d['summary']==summary,'expected')
    d.update(options=opt,roots=rows[0][1],layers=sum(v[4]for v in rows),stages=trail)
    f=PC/(k+'.out')
    if val and publish:need(rows==b9.stripH(k,(PT/(k+'.out')).read_text()),'both traversals')
    if locked:
        ref=read(PC/(locked+'.entry.json'))
        need(rows==b9.stripH(locked,(PC/(locked+'.out')).read_text())and d['summary']==ref['summary'],'locked monolithic')
    yl.depositH(f,packed.encode(),val)
    yl.keep(target,d,val)
    return d
def farPin(args,fn=baseOpt):
    for it in args:
        k,options,*z=it.split(':')
        p=z[0]if z and z[0]not in ['','-']else None
        n=fn(options)[0]
        splits=[q for q in (21,35,47,59,69,78,86,95,105,114,121)if q<n-4]
        pilotPin(k,options,p,fn,splits)
if __name__=='__main__':farPin(sys.argv[1:])
~~~~~~

<a id="src-pinpay-py"></a>
## pinpay.py

[回到本节](README.md)

~~~~~~python
"""Ordered scalar spine for the whole receiving chart."""
import pinbase
from pinpath import *
from pinwest import gateWestPin
from pinpolar import polarPin
from pincrest import ridgePin
from pinclasses import classPin
CROP_DATES=(18,31,42,51,60,69,78,86,94,101,108,114,120,125)
def filtersPin(n):return tuple(q for q in CROP_DATES if q<n-3)
def payList():
    high=(21,35,47,59,69)
    low=high+(78,86,95)
    day=low+(105,114,121)
    return {
        'tinl':(baseOpt,'L.103.320.-',None,False,low),
        'tinh':(baseOpt,'H.78.320.-',None,True,high),
        'west':(gateWestPin,'60.320.-',None,False,(21,35,49)),
        'waveh':(baseOpt,'H.78.320.spar','tinh',False,high),
        'tind':(baseOpt,'D.129.320.-',None,True,(27,47,67,84,98,111)),
        'waved':(baseOpt,'D.129.320.jet','tind',True,day),
        'sead':(polarPin,'9/1/D.129.320.tuck','waved',True,day),
        'ascent':(classPin,'A!8~122.15.5.40','sead',True,filtersPin(122)),
        'wharves':(classPin,'W!8~129.15.5.40','sead',True,filtersPin(129)),
        'annex':(classPin,'A!11~122.15.3.32','ascent',True,filtersPin(122)),
        'winch':(classPin,'W!11~129.15.3.38','wharves',True,filtersPin(129)),
        'clair':(classPin,'A!15~122.15.3.32','annex',True,filtersPin(122)+(119,)),
        'stoneW':(classPin,'W!11~123.15.3.38','wharves',False,filtersPin(123)),
        'stoneA':(classPin,'A!15~119.15.3.32','ascent',False,filtersPin(119)),
    }
def pay(a,ks):
    d={}
    for k in ks:
        d[k]=certifyPin(k,*payList()[k],a)
        print(k,d[k]['summary'],flush=True)
    return d
if __name__=='__main__':pay(sys.argv[1],sys.argv[2:])
~~~~~~

<a id="src-pinpoint-py"></a>
## pinpoint.py

[回到本节](README.md)

~~~~~~python
"""Gates for the final active attack on the 5 -> 6 transition. First diagnosis."""
from pintrace5 import *
def boost(t,v,age,pre=121):
    return inc(max(pre,v-14*max(0,t-age+1)))
def price(t,base,V,age,pre,cap):
    # Best final impulse assuming no new lock, 1 from casting, 10 at full speed.
    no=base;on=[0]*19
    for j in range(t,t+53):
        move=boost(j-t,V,age,pre)
        after=boost(j-t,V,age,cap)
        p=max(no,936000 if no>=935500 else 0)
        on=[p]+[post(y+(4001 if a<10 else after)) for a,y in enumerate(on[:17])]
        no=post(p+move)
        if max(on[1:])>=1018500:return j
    return 999
@lru_cache(None)
def high(t,v,age,h,pre=120,cap=120):
    a=price(t,h*1000,v,age,pre,cap)
    it=0
    p=h*1000
    while p<935500:
        p+=max(4001,boost(it,v,age));it+=1
    b=price(t+it,936500,max(120,v-max(0,it-age+1)*14),max(age-it,1),pre,cap)
    return a,b
def digest(k,opt):
    d,e,mode,ch,v,h,j,p,clk,hot,hi,extra,H=k
    if not e:
        return [d+7+32]*2
    if opt==0:
        v=max(160,v if mode<2 else 0,160+p if h else 0,105+p if j else 0)
        n=max(h,j)+1
    else:
        v,n=(240,12) if not(h or v>240) else (290,max(62-d,1))
    return high(d,v,n,H)
def show(k,l):
    for opt in (1,0):
        rows=tickets(k)
        vs=[(l+min(digest(u,opt)),u,digest(u,opt)) for u in rows]
        print(k,opt,sorted(Counter(x[0]for x in vs).items())[:6],len(rows))
        print(*sorted(vs)[:4],sep='\n')
        print('minA by c',min([x[2][0]+l for x in vs if x[1][3]]),'minB',min([x[2][1]+l for x in vs if x[1][1]]))
if __name__=='__main__':
    for v in sys.argv[1:]:
        a,b=v.split(':')
        show(a,int(b))
~~~~~~

<a id="src-pinpolar-py"></a>
## pinpolar.py

[回到本节](README.md)

~~~~~~python
"""State-selective charts: separate moving/falling from climbing,
recoverable deposits, active directional dash and delayed landing marks."""
import pinbase
from pinclock import *
from pinzip import *
def slidePin(s):
    return chan.inject(s,'        b.u=max(min(-20*YS+1,int(p.u)+901),int(p.u)-899);',
        '''        auto &face=at(x,y);
        bool canSlide=face.in[1]||face.can1[0]||face.can1[1];
        b.u=max(min(-(canSlide?20:160)*YS+1,int(p.u)+901),int(p.u)-899);''')
def colorPin(s,flags):
    polar=''
    if flags&1:polar+=r'''
    if(x>=220||channel>=1380||a.wr[0]>=1080){
        flags|=1+2+4+8+16+32+128;
        key|=K(min(63,max(0,(channel-1030)/45)))<<49;
        key|=K(a.r>=a.wr[0])<<57;
    }'''
    if flags&2:polar+=r'''
    if((x>=265||y<=103)&&channel>=810){
        flags|=1+2+4+8+16+32+128;
        if(x>=285)flags|=256;
        key|=K(min(63,max(0,(channel-810)/26)))<<49;
        key|=K(bool(a.half))<<61;
        key|=K(int(a.ay)/1201)<<58;
    }'''
    if flags&4:polar+=r'''
    if(x>=150&&x<265&&y<=121){
        flags|=1+2+4+8+128;
        if(channel>920||x>=215)flags|=32+16;
        key|=K(bool(a.attack))<<59;
        key|=K(bool(a.jump))<<60;
        if(channel>=1220)key|=K(min(63,(channel-1220)/32))<<49;
    }'''
    if flags&8:polar+=r'''
    if(x<150&&y<=175){
        flags|=1+2;
        if(y<=135||channel>=680)flags|=32+128+8;
        if(x>=48&&x<=99&&y<=150){
            key|=K(bool(a.attack))<<59;
            if(channel>=890||y<=110)flags|=16+4;
        }
        if(channel>=1280)key|=K(min(63,(channel-1280)/34))<<49;
    }'''
    if flags&16:polar+=r'''
    if(x>=313){
        flags|=1+2+4+8+16+32+128+256+4096;
        key|=K(a.jump)<<57;
        key|=K(a.d>=0)<<61;
        if(channel>=790)key|=K(min(63,(channel-790)/36))<<49;
    }'''
    if flags&32:polar+=r'''
    if(x<100&&y>=117){
        flags|=1+2+4+8+128+256;
        key|=K(a.high)<<57;
        if(channel>=720)flags|=32;
    }'''
    if flags&64:polar+=r'''
    if(x>=98&&x<=314&&channel>=900){
        flags|=1+2+8+128+256+16;
        key|=K(min(63,(channel-900)/24))<<49;
        key|=K(a.high)<<57;
        if(a.d>=0)key|=K(1)<<61;
        if(y<=92)flags|=4+32;
    }'''
    if flags&128:polar+=r'''
    if(x>90&&y<138&&channel>=680&&a.d>=-3150){
        flags|=1+2+4+8+16+32+128;
        key|=K(min(30,max(0,(int(a.d)+3150)/600)))<<49;
        key|=K(int(a.ay)/901)<<57;
        key|=K((a.ground>>1)/3)<<59;
    }'''
    # pcode before mode branches. The exact fields of address remain disjoint.
    return chan.inject(s,'    if((flags&1)||ph==1)',polar+'\n    if((flags&1)||ph==1)')
def polarPin(option):
    tag,seq,plan=option.split('/')
    tag=int(tag);seq=int(seq)
    n,m,s=clockPin(str(tag&7)+'/'+plan)
    if tag&8:s=slidePin(s)
    return n,m,colorPin(s,seq)if seq else s
if __name__=='__main__':farZip(sys.argv[1:],polarPin)
~~~~~~

<a id="src-pinprice-py"></a>
## pinprice.py

[回到本节](README.md)

~~~~~~python
"""Falsify a proposed horizontal date while retaining exact history.
The tested restriction is a *claim about all first low entries*,
not about the fastest chapter or the joint price of the next room."""
from pinwitness import *
def contact():
    recs={z[0]:z for z in inputs()}
    tags=['d0','native']
    q=inventory()
    plans={k:film(recs[k]) for k in tags}
    def go(v):return dict(inputs=g.sim.compress(v),player=True,time=True,rows='last',stop_on_room=False)
    roots=[];sweep=[]
    with Batch()as b:
        for k in tags:
            r=recs[k];w=plans[k];u,t=r[2][6:8]
            a1=b.run([go(w[:u+i])for i in (0,1,2,3)])
            pp=[(a['player']['Position'],a['player']['Speed'],a['player']['dashAttackTimer'],a['player']['DashDir'],a['player']['wallSpeedRetentionTimer'])for a in a1]
            print(k,'door',pp[:3])
            roots.append([k,pp])
            combos=[]
            for j in range(0,23):
                head=w[:t-40-j]
                for dir in ['R','R,D','D','R,D,G','R,G','']:
                    tail=head+[dir]*(j+40)+['']*3+['R,D']*32
                    combos.append((j,dir,tail))
            for i in range(0,len(combos),24):
                picks=combos[i:i+24]
                arr=b.run([dict(inputs=g.sim.compress(tail),time=True,rows='all',stop_on_room=False)for _,_,tail in picks])
                for (j,di,tail),z in zip(picks,arr,strict=True):
                    if z['room']!='6a' or z['stop']!='done':continue
                    v=whereK(z)
                    if v[2]and v[5][0]>=1643.5 and v[9]==1:
                        sweep.append((v[2]-v[0],k,j,di,v[1],v[5],v[6],v[-1],tail))
        shortlist=[]
        for k in tags:
            possible=sorted([v for v in sweep if v[1]==k],key=lambda v:(v[0],-v[5][0],-v[5][3]))
            for v in possible:
                if any(w[1]==k and w[5]==v[5]for w in shortlist):continue
                if sum(w[1]==k for w in shortlist)>=4:break
                shortlist.append(v)
        precise=[]
        for cost,k,j,di,after,pos,i,amount,w in shortlist:
            sample=b.run([go(w[:i-1]),go(w[:i]),go(w+['R,D']*20)])
            pre,low,later=sample
            pp=low['player']
            need(low['time']//C==cost+recs[k][1][6]and low['room']=='6a' and pp['Position'][1]>=-1123 and
                 pre['player']['Position'][1]<-1123,'first foot')
            precise.append([cost,k,j,di,after,pp['Position'],pp['Speed'],pp['movementCounter'],later['player']['Position'],later['room']])
    print('best',len(sweep),precise[0],precise[-1])
    return dict(roots=roots,best=precise,total=len(sweep))
if __name__=='__main__':
    x=contact()
    path=PP/'earlyK.json'
    b=(compact(x)+'\n').encode('utf8')
    if not path.exists()and sys.argv[1:]==['--publish']:path.write_bytes(b)
    need(path.read_bytes()==b,'same proof')
~~~~~~

<a id="src-pinprice5-py"></a>
## pinprice5.py

[回到本节](README.md)

~~~~~~python
"""Clock price on 5's hot output. Same admissible transfer, distinct
due dates for availability of a pure up at the next handoff.
Run in the source graph of Cistern. No optional proposal participates."""
from pinrotor import *
from cverify import crossingsC,prevC,measure5
from fractions import Fraction as F
from pathlib import Path
from collections import Counter

# Name, paid through final step S into g>=937, P(S), first residual speed, old WB.
# P is in thousandths of one pixel.
bands=[
    ('equal',79,939010,165,1),
    ('equalLater',80,940501,151,1),
    ('side',80,939010,207,1),
    ('sideLater',81,940501,193,1),
    ('third',86,940501,235,1),
    ('bounce',79,939009,185,0),
    ('bounceLater',80,940501,185,1),
    ('west',82,936979,248,1),
    ('westLater',83,941334,234,1)]
def step(v):return (1000*v+59)//60+1
def speed(v,i,r):return max(120,v-14*i,160-14*max(0,i-3)if r else 0)
def postP(p):return max(p,966000 if p>=965500 else 0,971000 if p>=970500 else 0)
def rowP(row,n=108):
    name,S,h,v,r=row
    acts=[step(speed(v,i,r))for i in range(n-S)]
    trace=[];counter=[]
    for j in range(n-S):
        p=b=h
        for i,z in enumerate(acts):
            m=max(z,4001)if j<i<=j+10 else z
            p=postP(p+(0 if i==j else m))
            b=postP(b+m)
        trace.append(p);counter.append(b)
    need(max(trace)<1018500,'separating amount')
    return dict(name=name,day=S,p=h,initial=v,wb=r,fees=acts,final=trace,
        peak=max(trace),unpaid=max(counter),args=counter.count(max(counter)))
def envelopeP():
    # Each transfer after the relative day "D" starts in this subgroup.
    # Allow every later date, not just the dates in the observation.
    counts=Counter();minslack=2100000;scans=0
    for l in (19,21,28):
        for q in (0,1,2):
            # ordinary low, after a high west alarm, and after a spring
            first=[max(48,70-l),56,max(48,69-l)][q]
            if l==28 and q==0:first=49
            for d in range(first,109-l):
                high=q==1
                v=290 if high else 235
                if high:b=l+61
                elif d+l==70 and q==0:b=75
                else:b=l+max(58,d)
                D=d+l
                P=903000 if q==2 else 899000
                for S in range(D+int(q==2),109):
                    u=max(4001,step(v-14*max(0,S-b)))
                    P=min(936500+u,max(P+u,936000 if P+u>=935500 else 0))
                    if P<936500:continue
                    if q==2:
                        if S<D+10:continue
                        if S==D+10:P0=min(P,939009)
                        else:P0=P
                        key=5 if S==79 else 6
                        amp=185;allow=int(S>D+10)
                    else:
                        P0=P
                        if high:key=7 if S-l==63 else 8
                        elif d+l==70:key=0 if S==79 else 1
                        elif l==28:key=4
                        else:key=2 if S==80 else 3
                        amp=max(120,v-14*max(0,1+S-b));allow=1
                    name,t,h,cold,can=bands[key]
                    need(S>=t and P0<=h and allow<=can and
                         all(speed(amp,i,allow)<=speed(cold,i,can) for i in range(108-S)),
                         ('coverage',l,q,d,S,P0,amp,name))
                    counts[name]+=1;scans+=1
    need(len(counts)==9,'missing row')
    normal=list(map(rowP,bands))
    need(max(z['peak']for z in normal)==1018430 and all(z['fees']and z['peak']<1018500 for z in normal),'calendar')
    need(sum(z['unpaid']>=1018500 for z in normal)>=4,'separate request')
    # Time steps all paid; velocity and integer-residue upward errors are rounded out.
    dt=F(4473933,268435456)
    err=min(F(step(v),1000)-v*dt-F(1,10000)for v in range(120,291))
    need(err>0 and 936500+1000+10*4001+7*step(290)<1018500,'resolution and first request')
    return dict(scans=scans,groups=dict(counts),evidence=normal,margin=1018500-max(z['peak']for z in normal),
                unpaid=sum(z['unpaid']>=1018500 for z in normal),delta=str(err))
def shapeP():
    grid=measure5.atlas()[3]
    def wall(x,g,h):
        return any(((a//8),(-b-1)//8)in grid for a in range(x-4,x+4)for b in range(g,g+h))
    sites=[];lips=[];side=[]
    for h in (6,11):
        for g0 in range(899,1020):
            for x in range(1284,1333):
                if wall(x,g0,h):continue
                if wall(x,g0-1,h):sites.append((g0,x,h))
                if wall(x,g0+1,h):lips.append((g0,x,h))
                for sign in (-1,1):
                    if wall(x+sign,g0,h) and any(not wall(x+sign,g0+i,h)for i in range(1,5)):
                        side.append((g0,x,h,sign))
    need({g for g,*_ in sites}=={936} and all(not wall(x,g+1,h) for g,x,h in sites),'board')
    need(Counter((g,h)for g,x,h in lips)=={(970,6):23,(965,11):23,(978,6):9,(973,11):9} and
         min(x[0]for x in lips)>964,'ceiling')
    lifted={g+1 for g,x,h in lips if any(not wall(x+b,g+1,h) for b in range(-5,6))}
    need(lifted=={966,971},'post')
    need({g for g,*_ in side}=={932,933,934,935},'upward corner')
    need(all(wall(x,g,6)for g in range(899,1020)for x in [*range(1269,1284),1333]),'sealed')
    # Quantitative cases used for an outstanding jump.
    need(899000+9*4001<936500 and 899000+step(160)+8*4001<936500 and 899000+10*step(160)<936500,'no late WB from below')
    need(9*step(160)+1000<29000 and 903000+9*step(185)<936500 and 903000+8*4001<935500,'low and bonk')
    return dict(feet=sites,tops=lips,sides=side)
def chargeProof(act='read'):
    prior=cert('cistern5')
    need(prior['front']['days']==34 and prior['branches']==[145,155,148,148],'base')
    alive=prevC()
    for f,p in prior['files'].items():need(sh(CI/f)==p,'5 '+f)
    paths=crossingsC(104)
    need(json.loads(json.dumps(paths))==prior['geometry'],'paths')
    need(prior['cold'][0]['params'].split(':')[1].split('_')[0]=='108','static')
    checks={k:gather(k,act)for k in spec}
    need([a for a in spec.values()]==[(16,19,20,108),(0,21,27,108),(0,28,33,108)],'schedule')
    need([z['first']for z in checks.values()]==[50,49,49] and
        all(z['firstW']>=51 for z in checks.values()),'entry')
    need([q[-3:]for q in paths['edges']if len(q)==5]==[['3b','5','6']]*2,'last steps')
    need(108-(34-13)==87 and 108-34==104-30 and 108-19==89,'shifts')
    payments=[109+40,155,3*40+min(19+24,31,28+3)-2,4*37+3-2,5*37-2]
    need(min(payments)==149,'detours')
    return dict(parent=sh(CI/'certificate.json'),world=sh(CI/'work'/'actual5.rider'),direct=checks,
            table=envelopeP(),charges=payments,east=shapeP(),terrain=bytesL(terrainC()),fees=bytesL(feesC()))
if __name__=='__main__':
    import sys
    bill=chargeProof('test' if '--test'in sys.argv else'read')
    raw=(json.dumps(bill,ensure_ascii=False,separators=(',',':'))+'\n').encode()
    if '--emit'in sys.argv:sys.stdout.buffer.write(raw)
    else:print(bill['charges'],bill['table']['margin'],hashlib.sha256(raw).hexdigest())
~~~~~~

<a id="src-pinrejoin-py"></a>
## pinrejoin.py

[回到本节](README.md)

~~~~~~python
"""Force an ordinary charge at the bottom and rejoin the own full chapter."""
from pinpatch import *
def firstPin():
    u,w=starting()
    floors=b1(u)
    r=w[1045+63:]
    choices=[]
    for index in [43,34,50,60,73,83,100,111]:
        for i in range(10,15):
            for relax in range(4):
                move=floors[index]+['']*relax+['R']*i+['R,K']*8
                choices.append([index,i,relax,move])
    with Batch()as b:
        wind=rollPin(b,[v[-1]for v in choices])
        picks=[]
        for v,r1 in zip(choices,wind,strict=True):
            p=r1.get('player',{})
            if p.get('Position')==[1727,-1054]and p['Dashes']:picks.append(v)
        print('open',len(picks),flush=True)
        best=[]
        for k in range(0,len(picks),14):
            cases=picks[k:k+14]
            results=b.run([dict(inputs=g.sim.compress(v[-1]+r),rows='all',time=True,stop_on_room=False)for v in cases])
            for v,t in zip(cases,results,strict=True):
                if t['stop']=='cutscene' and t['events'][-1][1:]==['cutscene','end_city']:
                    body=whereK(t)
                    best.append((t['time']//C,v[:3],body,digest(v[-1]+r)))
        print('paid',len(best),min(best)if best else '')
        if not best:
            print('samples',[v[:3]for v in picks[:4]],flush=True)
        return dict(valid=len(best),winner=min(best)if best else None)
if __name__=='__main__':firstPin()
~~~~~~

<a id="src-pinrescue-py"></a>
## pinrescue.py

[回到本节](README.md)

~~~~~~python
"""The upper limitation of a scalar cut: even a successful film can be
cheaper on one side. Proof of falsification is always from the very start."""
from pinwitness import *
def rollPin(b,tapes):
    out=[]
    for j in range(0,len(tapes),32):
        z=b.run([dict(inputs=g.sim.compress(w),time=True,player=True,rows='last',stop_on_room=False)for w in tapes[j:j+32]])
        out.extend(z)
    return out
def starting():
    # These are records created here. Never take an input from the network.
    v=next(z for z in inputs()if z[0]=='d0')
    words=inventory()['d0'];raw=film(v)
    need(v[1][6:8]==[825,973]and v[2][7]==1045,'local')
    u=raw[:1045]+['']*3+['R,D']*16
    return u,raw
def pinSweep():
    u,w=starting()
    with Batch()as b:
        shot=rollPin(b,[u])[0]
        p=shot['player']
        need(p['Position']==[1671,-1123]and shot['time']==989*C,'falsifier')
        orders=[]
        for d in [0,1,2]:
            for e in ['L,D,X','L,X','L,D,Z']:
                for v in ('R,D','D','L,D'):
                    orders.append(['R,D']*d+[e]*5+[v]*40)
        for i,o in enumerate(orders[:9]):
            r=b.run([dict(inputs=g.sim.compress(u+o),rows='all',time=True,stop_on_room=False)])[0]
            print(i,o[-1],r['stop'],r['room'],[(int(x),int(-y),int(v),int(d),a,t)for f,x,y,v,d,q,a,t in r['frames'][len(u)+4::8]])
if __name__=='__main__':pinSweep()
~~~~~~

<a id="src-pinrights-py"></a>
## pinrights.py

[回到本节](README.md)

~~~~~~python
"""Challenge the signed, one-shot option in this chamber.
Only the refund sign is semantic. Retaining the option, omitting all payments,
or retaining a hop after a payment would be extra, never required, choices."""
import pinbase
from pindock import gravityPin,gradePin
from pinclasses import *
from a10lease import coupons10
def mintPin(s,l):
    if l&7:s=coupons10(s,l&5)
    c=chan.inject
    if l&2:
        need(l&1,'split')
        for a in ('b','active'):
            pre='z='+a+';z.i1=shortWall;z.refund=12;'
            s=c(s,pre,pre[:-1]+'+(k?32:16);')
    src=''
    if l&2:src+=r'''
    key&=~(K(3)<<57);
    key|=K(a.refund>>4)<<57;'''
    if l&8:src+=r'''
    key&=~(K(3)<<55);
    key|=K(bool(a.refund)+2*bool(a.hop))<<55;'''
    if l&16:src+=r'''
    key&=~(K(1)<<54);
    key|=K(bool(a.refund)&&((a.refund&15)==12))<<54;'''
    if l&32:s=gravityPin(s)
    s=c(s,'    return key;',src+'\n    return key;')
    if l&2:s=c(s,'if(b.id==key){','if(b.id==key){\n                req((a.refund>>4)==(b.a.refund>>4),"direction");')
    return s
def rightsPin(plan):
    k,a=plan.split('+')
    n,m,s=classPin(a)
    return n,m,mintPin(s,int(k))
if __name__=='__main__':
    for x in sys.argv[1:]:subsetPin(*x.split(':'),fn=rightsPin)
~~~~~~

<a id="src-pinriser-py"></a>
## pinriser.py

[回到本节](README.md)

~~~~~~python
"""Pay 5's east gate in the same calendar as room 6.
Use Cistern's physical lift and authenticate the intake; don't import the
two incompatible geometric source graphs in the same interpreter."""
import sys,json,hashlib
from pathlib import Path
LP=Path(__file__).resolve().parent
PT,PC=LP/'trial',LP/'checks'
sys.path.insert(0,str(LP.parent/'cistern5'))
from ctag import *
def pilotSource(review,rule):
    s=tagC(review,rule)
    pre=r'''
#include <map>
using Ticket=array<int,12>;
map<Ticket,int> docket;
void early(int x,int y,int q,Sky a){
    census(8,max(961-y,0));if(strong(q,a))census(9,max(961-y,0));
    if(x<276){
        docket[Ticket{day,0,0,0,0,0,0,0,0,0,0,0}]=955;
        return;
    }
    int h=min(899,max(761,961-y));
    int v=max(160,(int(a.u)+59)/60);
    v=(v+4)/5*5;
    req(day>=48&&!a.i2,"early or active");
    int p=trip[a.lease].up;
    int cnt=(p==0)?0:a.high;
    int top=(p==0)?0:a.jump;
    Ticket key{day,1,q,a.charged,v,cnt,top,p,a.clk,int(strong(q,a)),int(a.high>0),int(a.extra>0)};
    int &k=docket[key];
    k=max(k,h);
}
'''
    s=subG(s,'int calendarC(','void settle(int x,int y,int q,Sky a){',pre)
    return chan.inject(s,'    cout<<"OK "<<input',r'''    for(auto &kv:docket){
        cout<<"Y ";
        for(int v:kv.first)cout<<v<<' ';
        cout<<kv.second<<'\n';
    }
    cout<<"OK "<<input''')
def riser(name,review,r,l,h,n,method=pilotSource,act='pilot',timeout=511):
    norm=act in ('read','test','mark');wr=act=='mark'
    key=(PC if norm else PT)/name
    src=method(bool(review),int(r))
    grid=terrainC();fees=feesC()
    origin=fileC('actual5','rider')
    need(sh(origin)==cert('cistern5')['front']['digest'],'first phase')
    suffix='.right'if review else '.left'
    if norm:
        path=key.with_suffix(suffix+'.cc')
        if wr:need(not path.exists(),'copy');path.write_bytes(src.encode())
        need(path.read_bytes()==src.encode(),'code')
    k=key.with_suffix(suffix)
    start=time.monotonic()
    if act=='read':out=k.read_bytes().decode()
    else:
        with tempfile.TemporaryDirectory(dir=PT)as temp:
            t=Path(temp);ter=t/'terrain';ter.write_bytes(grid.encode())
            fee=t/'dates';fee.write_bytes(fees.encode())
            try:
                exe=chan.hall.compile(t,src)
                out=wsl('/usr/bin/prlimit','--as=12448975147','--',exe,ter,fee,origin,
                     str(l),str(h),str(n),'0','0','1',timeout=timeout)
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as ex:
                a=PT/f'{name}-{time.time_ns()}.adverse'
                a.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
                print(a.name,str(ex.stderr)[:340],str(ex.stdout)[-141:],flush=True)
                raise
        if wr or not norm and not k.exists():k.write_bytes(out.encode())
        need(k.read_bytes()==out.encode(),'observed')
        v=out.splitlines()
        print(name,review,round(time.monotonic()-start,1),len(v),v[-1][:109],flush=True)
    return out
if __name__=='__main__':
    for arg in sys.argv[1:]:
        k,*z=arg.split('.')
        riser(k,*map(int,z))
~~~~~~

<a id="src-pinroom-py"></a>
## pinroom.py

[回到本节](README.md)

~~~~~~python
"""Demand K, not an early crossing or a prediction about the button at K.
The two static phases share a board on the overlap but use different cameras.
Every unpriced boundary of this chart reports an alarm, never a prune."""
import pinbase
from pinbase import *
def seamed(s):
    c=chan.inject
    s=c(s,'W=352, H=236','W=432, H=236')
    s=c(s,'[35][50]','[35][62]')
    s=c(s,'s.size()==50','s.size()==62')
    s=c(s,'i<50;i++','i<62;i++')
    s=c(s,'   if(x>=21&&x<=51)return 200;',r'''   if(x>=357&&x<=387)return 112;
   if(x>=21&&x<=51)return 200;''')
    s=c(s,'x<=332&&y>=6&&y<=227','x<=413&&y>=6&&y<=227')
    s=c(s,'    if(day<=6)key|=K(inlet)<<63;',r'''    if(day<=6||ph)key|=K(inlet)<<63;''')
    s=c(s,'inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);','inlet=k>>63;inlet=X(k)>=340;bank(X(k),Y(k),phase(k),z.a);')
    # early function before contact when span can reach outside the known map.
    # Actual A solid map through X=1647. Through X=1629 all A probes, body
    # and vertical post-adjustments have known terrain and no B-only plate.
    s=c(s,'    if(x+hi>=333&&p.edge[h0][1]>=333)early(333,y,q,a);',r'''    int limit=inlet?413:349;
    if(x+hi>=limit&&p.edge[h0][1]>=limit)early(limit,y,q,a);
    if(inlet&&x+lo<323&&p.edge[h0][0]<323)early(322,y,q,a);''')
    s=c(s,'min({332,x+hi,p.edge[h0][1]})','min({limit-1,x+hi,p.edge[h0][1]})')
    s=c(s,'if(b>=333){early(333,y,q,a);continue;}',r'''if(b>=limit||(inlet&&b<323)){early(b,y,q,a);continue;}''')
    s=c(s,'    if(x>=333){early(x,y,q,a);return;}\n    if(x<14)return;',r'''    if((inlet?(x>=413||x<323):x>=349)){early(x,y,q,a);return;}
    if(x<14)return;''')
    s=c(s,'    if(x>=333){early(x,f,q,a);return;}',r'''    if((inlet?(x>=413||x<323):x>=349)){early(x,f,q,a);return;}''')
    s=c(s,'    if(x>=333){early(x,y,q,a);return;}\n    if(y>=228||x<20)return;',r'''    if(inlet){
        if(y>=117||x<317||x>=413){early(x,y,q,a);return;}
        if(y<20){if(stopAt-day>=18)early(x,y,q,a);return;}
        if(x<340){
            x=340;a.freeX();a.r=max(int(a.r),0);a.l=max(int(a.l),0);
        }
    }else if(x>=333){
        // Side exit is tested before the top clamp. If too high, let
        // the old room continue after hitting its right boundary.
        if(day<=6||x>=353||y>112){early(x,y,q,a);return;}
        if(y<43){
            Sky b=a;b.r=max(int(a.r),0);b.l=max(int(a.l),0);b.freeX();
            settle(332,y,q,b);
            if(y<38)return;
        }
        // Hand-off. A possible tab order can round both ways; allow both.
        x=max(340,x);a.zeroX();a.zeroY();a.charged=1;a.grace=0;
        a.r=cap(a.r+3);a.l=cap(a.l+3);
        a.d=cl(14400,a.d+30);a.u=cl(14400,a.u+30);
    }
    if(y>=228||x<20)return;''')
    s=c(s,'    if(n<=18){',r'''    if(x>=340){
        if(n<=18&&y+5*n<117)return;
    }else if(n<=18){''')
    s=between(s,'    if(y<=128)census(0,x);','    trans[2]++;',r'''    census(0,x);
    if(x>=93)census(1,x);
    if(x>=164)census(2,x);
    if(x>=246)census(3,x);
    if(x>=300)census(4,x);
    if(x>=340){
        census(5,y);census(6,x);census(7,a.d);census(8,a.r);
        if(x>=384)census(9,y);
    }
''')
    # Valid altitude deadlines never reward the late bottom of the A room.
    return s
def baseCase(kind,n,m,law='-'):
    s=chan.make(kind,n,m,rule=None if law=='-'else law).source
    return seamed(w10(s,7))
def baseOpt(p):
    k,n,m,law=p.split('.')
    return int(n),int(m),baseCase(k,int(n),int(m),law)
def scout(k,p,prior=None,f=baseOpt):
    n,m,src=f(p)
    ans=b9.trialsH(k,n,m,src,arms=False,lens=k.endswith('b'),hist=k.endswith('h'),prior=(PT/(prior+'.bin')if prior else None),
          folder=PT,footprint=pinGrid(),timeout=455)
    info(k)
    return ans
def info(k):
    raw=(PT/(k+'.out')).read_text()
    z=b9.stripH(k,raw)
    print(k,next((l[:100]for l in raw.splitlines()if l.startswith(('Goal','excluded','root '))),'-'),
          len(z),[next((r[0]for r in z if r[j+5]),0)for j in range(1,6)],
          'peak',max(max(v[1:5])for v in z),'active',sum(x[4]for x in z),flush=True)
def shop(args,f=baseOpt):
    for a in args:
        t=a.split(':')
        if len(t)==1:info(a)
        else:scout(*t,f=f)
if __name__=='__main__':shop(sys.argv[1:])
~~~~~~

<a id="src-pinroot-py"></a>
## pinroot.py

[回到本节](README.md)

~~~~~~python
"""Reconstruction gate: charge the earliest legal change to the high spawn.
A separate copy of the transfer, with NO eastward pressure or deadline."""
import pinbase
from pinpath import *
def marker(spec):
    d,m,law=spec.split('.')
    n=int(d);m=int(m)
    z=chan.make('D',n,m,rule=law if law!='-'else None).source
    s=w10(z,7)
    # A brick or the altitude clock is irrelevant until this first event.
    s=chan.inject(s,'    if(n<=18){','    if(false&&n<=18){')
    s=chan.inject(s,'    if(x>=149&&x<=171&&y>=97&&y<=122)a.charged=1;',r'''    if(x>=37&&x<=99&&y>=73&&y<=(a.leg?130:125)){early(x,y,q,a);return;}
    if(x>=149&&x<=171&&y>=97&&y<=122)a.charged=1;''')
    # Same east alarm even if it cannot be the high respawn event.
    s=chan.inject(s,'[35][50]','[35][62]')
    s=chan.inject(s,'s.size()==50','s.size()==62')
    s=chan.inject(s,'i<50;i++','i<62;i++')
    return n,m,s
if __name__=='__main__':shop(sys.argv[1:],marker)
~~~~~~

<a id="src-pinrotor-py"></a>
## pinrotor.py

[回到本节](README.md)

~~~~~~python
"""Authenticated upstream cohort runs. Labels refer to genuine charged
dates; verify each first phase against the pre-existing census."""
from pinriser import *
from collections import Counter
spec={'eastPulse':(16,19,20,108),'eastFlow':(0,21,27,108),'eastSail':(0,28,33,108)}
def gather(k,act='read',parts=(1,0)):
    r,l,h,n=spec[k];a=[]
    for rev in parts:
        a.append(riser(k,rev,r,l,h,n,act=act))
    if len(parts)==1:return
    need(a[0]==a[1],'tagging order')
    if act=='mark':need(a[0]==(PT/(k+'.right')).read_bytes().decode(),'observed before selection')
    rows=[s.split()for s in a[0].splitlines()]
    stamps=[[int(i)for i in q[1:]]for q in rows if q[0]=='Y']
    t=[list(map(int,q))for q in rows[:-1]if q[0]!='Y']
    src=cert('cistern5')['front']
    life=src['receipts']
    nr=sum(life[l:h+1]);chosen=[int(v)for v in rows[-1][1:]]
    need(rows[-1][0]=='OK'and chosen[:5]==[src['total'],nr,nr,nr,t[-1][16]],'all donors')
    need(all(len(y)==18 and y[0]==i+1 for i,y in enumerate(t))and len(t)==n-l-23 and
         t[-1][0]<=66 and all(x[4]==y[1]for x,y in zip(t,t[1:])),'span')
    need(0<len(stamps)==len(set(map(tuple,stamps))) and all(len(u)==13 for u in stamps),'gates')
    watch=[];low=[];near=[]
    for j in t:
        seen=[z for z in stamps if z[0]==j[0]]
        need(j[13]>0 if seen else j[13]==j[14]==0,'visible')
        if seen:watch.append(j[0])
        if j[0]<=47:need(not seen,'outside')
    for row in stamps:
        d,e,q,ch,v,a,j,p,age,hot,hi,ex,H=row
        need(1<=d<=len(t),'date')
        if not e:
            need(d>=51,'western lamp')
            continue
        need(e==1 and 761<=H<=899 and v<=235 and not a and l+d>=69,'ordinary')
        # First possible payment with at least P=899; give all of this day.
        t0=max(0,((899-H)*1000-1)//4001)
        f=l+d+t0
        need(f>=70,'tower')
        if f==70:
            need(d+l+j<=75,'last old heightened ordinary hold')
            near.append(row)
        low.append(row)
    need(near or l==28,'adverse dates not missing')
    return dict(params=spec[k],gate=len(stamps),job=k,day0=nr,final=chosen,firstW=min(z[0]for z in stamps if not z[1]),
        observed=watch,keys=len(low),first=min(z[0]for z in low),maxV=max(z[4]for z in low),hot=near,peak=max(max(z[1:5])for z in t),
        digest=sh(PC/(k+'.right')),paths=sum(z[1]for z in t),code=[sh(PC/(k+s+'.cc'))for s in ('.right','.left')])
if __name__=='__main__':
    for name in sys.argv[2:]:
        k,*p=name.split(':')
        r=gather(k,sys.argv[1],list(map(int,p))if p else [1,0])
        if r:print(k,r['first'],r['gate'],len(r['hot']),flush=True)
~~~~~~

<a id="src-pinsocket-py"></a>
## pinsocket.py

[回到本节](README.md)

~~~~~~python
"""Choose a more discriminating gate at the action, not the entire state space."""
import pinbase
from pincrest import *
def gracePin(s):
    c=chan.inject
    s=c(s,'    return key;',r'''    key&=~(K(7)<<59);
    key|=K(a.grace)<<59;
    return key;''')
    s=c(s,'                if(b.id==key){'if '                if(b.id==key){'in s else 'if(b.id==key){','if(b.id==key){\n                req(b.a.grace==a.grace&&a.grace<=5,"grace");')
    a='    if(!cell.in[1]&&!(a.ground&1))for(int k:{0,1}){'
    if a not in s:a='    if(!cell.in[1]&&!a.ground)for(int k:{0,1}){'
    s=c(s,a,'    if(!cell.in[1]&&!grace)for(int k:{0,1}){')
    return c(s,'            if(belted(q)){',r'''            if(grace&&(q==F||q==R))break;
            if(belted(q)){''')
def fullPin(s,flags):
    c=chan.inject;add=''
    if flags&1:add+=r'''
    if(x>=262){
        K k=a.clk;
        k=k*3+(a.u<=0)+(a.d>=0);
        k=k*4+bool(a.wr[0])+2*bool(a.wl[0]);
        k=k*3+(a.r<0)+2*(a.l<0);
        k=k*3+(a.leg+2*a.i1-1);
        k=k*21+clamp(1+(a.d-600)/720,0,20);
        k=k*31+clamp(1+(a.r-600)/62,0,30);
        k=k*4+((a.ground>>1)/5);
        k=k*4+a.ay/901;
        k=k*3+bool(a.jump)+2*bool(a.half);
        k=k*4+a.ax/901;
        key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|(K(uint32_t(k^(k>>21)))<<30);
    }'''
    if flags&2:add+=r'''
    if(x>=92&&x<262&&y<=129){
        K k=a.clk;
        k=k*4+bool(a.wr[0])+2*bool(a.wl[0]);
        k=k*3+(a.r<0)+2*(a.l<0);
        k=k*3+(a.d>=0)+(a.u<=0);
        k=k*12+clamp((int(a.d)+900)/1350,0,11);
        k=k*3+bool(a.half)+2*bool(a.jump);
        k=k*2+bool(a.attack);
        k=k*42+clamp((a.r-620)/42,0,41);
        k=k*4+a.ax/901;
        k=k*4+a.ay/901;
        k=k*2+bool(a.high);
        key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|(K(uint32_t(k^(k>>21)))<<30);
    }'''
    if flags&4:add+=r'''
    if(x<100&&y<=150){
        K k=a.clk;
        k=k*4+bool(a.wr[0])+2*bool(a.wl[0]);
        k=k*3+(a.r<0)+2*(a.l<0);
        k=k*3+(a.u<=0)+(a.d>=0);
        k=k*3+(a.leg+2*a.i1-1);
        k=k*3+bool(a.half)+2*bool(a.jump);
        k=k*2+bool(a.attack);
        k=k*17+clamp((a.r-620)/112,0,16);
        k=k*5+a.high/3;
        k=k*3+a.ax/1201;
        key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|(K(uint32_t(k^(k>>21)))<<30);
    }'''
    return c(s,'    return key;',add+'\n    return key;')
def socketPin(opt):
    bits,plan=opt.split('~');bits=int(bits)
    n,m,s=ridgePin(plan)
    if bits&7:s=fullPin(s,bits)
    if bits&8:s=gracePin(s)
    return n,m,s
if __name__=='__main__':farZip(sys.argv[1:],socketPin)
~~~~~~

<a id="src-pintests-py"></a>
## pintests.py

[回到本节](README.md)

~~~~~~python
"""Paired challenges: cost sensitivity is not a replacement for coverage."""
import pinbase
from pinfilms import *
from pinpolar import *
import math
def fallPinTest():
    g=jt.g
    # Authentic post-side snapshots. The 3 initial freeze frames don't pay.
    root=g.sim.expand(g.join(g.ROW[:7],enter_after_last=True))
    stream=[];orders=[]
    for v in [['R,D']*21,['R']*21,['D']*24,['R,D']*9+['R']*12,['R,D']*13+['R,J']*7,['R,D']*7+['R,X']*14]:
        inputs=['']*3+v
        for i in range(3,len(inputs)+1):
            stream.append(inputs[:i]);orders.append((tuple(v),i-3))
    def task(q):return dict(inputs=g.sim.compress(q),player=True,rows='last',time=True,stop_on_room=False)
    u=jt.video.bat('6a',list(map(task,stream)))
    w=g.runs([task(root+z)for z in stream])
    prev={};samples=[];maximum=0;hits=[]
    for (q,j),r,o in zip(orders,u,w,strict=True):
        p=r['player'];v=jt.getpose(p)
        need(jt.getpose(o['player'])==v and o['player']['maxFall']==p['maxFall']and r['time']+973*170000==o['time'],'origin')
        mx=p['maxFall'];d=r['time']//170000
        value=max(0,math.ceil((mx-160-1/60)/5))if v[2]==0 else 0
        need(value<=16 and v[28]==0,'field')
        v[28]=2*value
        if j:
            a,t=prev[q]
            if d==t+1 and a[1]<117 and a[0]>=340:
                samples.append([115+d,0,*a,*v]);maximum=max(maximum,value)
                if v[1]>=117:hits.append([len(samples)-1,d,*v[:7],mx])
        prev[q]=v,d
    need(maximum>=12 and len(hits)>=2,'fast descents')
    return samples,dict(num=len(samples),top=maximum,arrivals=hits)
def pinClockChecks(keep=False):
    groups,values=pinCases(keep)
    tests,cuts=fallPinTest()
    n,m,r=polarPin('15/1/D.129.320.jet')
    old=pinTest(groups,baseCase('D',129,320),'standard')
    # Cases from an older packet domain: give all possible initial ages.
    for v in groups:
        for p in v:p[2+28]=32
    z=pinTest(groups+[tests],r,'clock')
    neg=pinTest([tests],r,'halt',why=lambda s:chan.inject(s,'int target=160*YS+300*(p.ground>>1)+1;', 'int target=160*YS+1;'))
    need(len(neg['result'][0][1])>10,'160 control')
    return dict(cases=values,clock=cuts,old=old,new=z,miss=neg,films=tests)
if __name__=='__main__':
    a=pinClockChecks('--original'in sys.argv)
    print(a['clock'],a['new']['result'],len(a['miss']['result'][0][1]))

def pinBreaks():
    groups,s=pinCases(False)
    raw=baseCase('D',129,320)
    tests={}
    def noClamp(c):return chan.inject(c,'x=max(340,x);a.zeroX();a.zeroY();','x=max(339,x);a.zeroX();a.zeroY();')
    def noRound(c):return chan.inject(c,'a.r=cap(a.r+3);a.l=cap(a.l+3);','/* unrounded */')
    def noFetch(c):return chan.inject(c,'a.zeroY();a.charged=1;a.grace=0;','a.zeroY();a.grace=0;')
    def noPlate(c):return chan.inject(c,'if(x>=357&&x<=387)return 112;','if(x>=357&&x<=386)return 112;')
    for k,f in [('clip',noClamp),('round',noRound),('restore',noFetch),('plate',noPlate)]:
        t=pinTest([groups[1:][int(k=='plate')]],raw,k,why=f)
        tests[k]=t
        print('rejected when changing '+k,t['result'][0][0],flush=True)
    return tests
~~~~~~

<a id="src-pintrace5-py"></a>
## pintrace5.py

[回到本节](README.md)

~~~~~~python
"""Discrete height problems at the crossing. This file is experimental.
Never re-price a right by downward rounding. Track an optional fresh cast
after first board recharge and a truly live pure-up demand."""
from pinriser import *
from functools import lru_cache
from collections import Counter,defaultdict
def tickets(k,review=True):
    a=(PT/(k+('.right'if review else'.left'))).read_text().splitlines()
    need(a[-1].startswith('OK'),'blocked')
    return [list(map(int,q.split()[1:]))for q in a if q.startswith('Y ')]
def post(y):return max(y,971000 if y>=970500 else 966000 if y>=965500 else 0)
def pre(h):return max(h,936000 if h>=935500 else h)
def inc(v):return (v*1000+59)//60+1
def terms(k,opt=0):
    day,door,q,st,v,h,j,p,clk,hot,hi,extra,H=k
    if not door:
        return 899,290,62-day,11,1,10
    if opt&1:
        if q in (0,1):x=0
        else:x=max(1,11-clk)
        code=min(11,max(0,clk-1))if q>=2 else 11
        stock=int(st)
    else:x=10;code=11;stock=1
    if opt&2:
        v0=max(v if q<2 else 160,160+p if h else 160,105+p if j else 160)
        lock=max(h,j)+1
    elif hot:
        v0=290;lock=62-day
    else:
        v0=160;lock=0
    return H,min(290,v0),max(lock,1),code,stock,x
@lru_cache(None)
def bound(H,V,length,code,stock,left,precision=0):
    # key 0..11: age, s: 0..1 inventory, L: number of extended charge
    # pulses still possible, a: age of an active candidate for the terminal U.
    f={(code,stock,left,33):H*1000}
    A=W=99
    for i in range(56):
        rise=inc(max(160,V-max(0,i-length+1)*14))
        g={(11,1,10,33):min(899000,H*1000+5000*i)}
        def put(t,h):
            if g.get(t,-10**7)<h:g[t]=h
        for (clk,st,l,a),v in f.items():
            for bump in range(2 if not st and v>=935500 and clk>=5 else 1):
                stock=bump+st;z=pre(min(v,936500)if bump else v)
                h=post(z+max(rise,4001 if l else 0))
                nexta=a+1 if a<17 else 33
                put((min(clk+1,11),stock,max(0,l-1),nexta),h)
                if stock and clk==11:
                    put((0,0,10,0),z)
                if h>=1018500:
                    W=min(W,i+1)
                    if nexta!=33:A=min(A,i+1)
        f=g
        if A<99 and W<99:return W,A
    return W,A
def cheap(k,option=0):
    d=k[0]
    if not k[1]:return [d-1+5+t for t in bound(899,290,max(62-d-5,1),11,1,10)]
    H,V,lock,j,st,t=terms(k,option)
    other=37+max(1,((886-H)*1000+4999)//5000)
    return [d-1+min(c,other)for c in bound(H,V,lock,j,st,t)]
def traces(k,l=19,options=(0,2,3)):
    cases=tickets(k)
    print(k,len(cases),Counter(x[1]for x in cases))
    for opt in options:
        d=[(a+l,b+l,x) for x in cases for a,b in [cheap(x,opt)]]
        for j in (0,1):
            h=Counter(row[j]for row in d)
            y=min(d,key=lambda z:z[j])
            print(opt,'WA'[j],sorted(h.items())[:5],y[2])
if __name__=='__main__':
    for v in sys.argv[1:]:
        k,l=v.split(':');traces(k,int(l))
~~~~~~

<a id="src-pintrail-py"></a>
## pintrail.py

[回到本节](README.md)

~~~~~~python
"""One parent per merge, purely to diagnose why *abstract* alarms survive.
The data are not physically chainable and never used as a cut."""
import pinbase
from pincrest import *
def trailP(k,prior,arg,fn=ridgePin):
    n,m,s=fn(arg)
    s=between(s,'void record(){','constexpr char entryType=',r'''struct Ink {
    uint32_t prev,cell;
    int16_t v,d,l,u;
    uint8_t clk,jump,ff,grace;
};
vector<vector<Ink>> page;
void record(){
    vector<Ink> h;
    h.reserve(src->z.size());
    for(auto &z:src->z){
        Sky a=z.a;
        h.push_back({z.prev,uint32_t(z.id),a.r,a.d,a.l,a.u,a.clk,
                   uint8_t(a.jump? a.jump:a.high? 16+a.high:a.half?32+a.half:0),uint8_t(a.ground/2),a.grace});
    }
    page.push_back(move(h));
}
void goal(){
    cout<<"Goal "<<day<<" ";print(finalKey,finalA);cout<<endl;
    unsigned j=victory;
    for(int k=day-1;k>=0;k--){
        auto z=page[k].at(j);K i=z.cell;
        cout<<"T "<<k<<" "<<X(i)<<" "<<1240-Y(i)<<" "<<phase(i)<<" "<<(i>>21&1)
            <<" "<<int(z.clk)<<" "<<int(z.jump)<<" "<<-int(z.l)/6<<" "<<int(z.v)/6
            <<" "<<-int(z.d)/60<<" "<<int(z.u)/60<<" "<<int(z.ff)<<" "<<int(z.grace)<<endl;
        j=z.prev;
    }
}
''')
    with tempfile.TemporaryDirectory(dir=PT)as raw:
        p=Path(raw);g=p/'g';g.write_bytes(pinGrid().encode());exe=chan.hall.compile(p,s)
        txt=wsl(exe,g,str(n),str(m),'1','-',PT/(prior+'.bin'),timeout=411)
        dest=PT/(k+'.trace')
        dest.write_bytes(txt.encode())
        print(k,len(txt),[x[:95]for x in txt.splitlines()if x.startswith('Goal ')][:1])
if __name__=='__main__':trailP(*sys.argv[1:])
~~~~~~

<a id="src-pinwest-py"></a>
## pinwest.py

[回到本节](README.md)

~~~~~~python
"""Short excursions. What eastward momentum can still be useful
after paying the westward move? Independent of the cold-spawn group."""
import pinbase
from pinpath import *
def westPin(arg):
    n,m,law=arg.split('.')
    n=int(n);m=int(m)
    z=chan.make('D',n,m,rule=None if law=='-'else law).source
    s=w10(z,7);c=chan.inject
    # Existing east overflow alarms are preserved; test west before any
    # next-day eligibility or feasibility cut. No pressure at all.
    s=c(s,'    if(n<=18){','    if(false&&n<=18){')
    s=c(s,'[35][50]','[35][62]')
    s=c(s,'s.size()==50','s.size()==62')
    s=c(s,'i<50;i++','i<62;i++')
    s=c(s,'    if(y>=228||x<20)return;',r'''    if(x<20){
        int high=max(0,int(a.r));
        for(int j:a.wr)high=max(high,j);
        if(x>=9){
            census(5,1);census(6,high);
            if(high>360*XS&&day<=51)early(x,y,q,a);
        }
        return;
    }
    if(y>=228)return;''')
    s=c(s,'    if(x<14)return;',r'''    if(x<14){
        // Moment of a large westward free sweep. No standstill
        // on this side can counteract the consumed displacement.
        int high=max(0,int(a.r));for(int j:a.wr)high=max(high,j);
        census(7,high);census(8,1);
        if(high>360*XS&&day<=51)early(x,y,q,a);
        return;
    }''')
    s=c(s,'    if(x+hi>=333&&p.edge[h0][1]>=333)early(333,y,q,a);',r'''    if(x+hi>=333&&p.edge[h0][1]>=333)early(333,y,q,a);
    if(x+lo<20&&p.edge[h0][0]<20){
        census(9,a.l);if(a.l>=HI)early(10,y,q,a);
    }''')
    s=between(s,'    if(y<=128)census(0,x);','    trans[2]++;',r'''    if(y<=128)census(0,x);
    if(x<=42&&y<=120)census(1,43-x);
    if(x>=37&&x<=99&&y>=73&&y<=130)census(2,1);
    if(x>=250)census(3,x);
''')
    return n,m,s
if __name__=='__main__':shop(sys.argv[1:],westPin)
def gateWestPin(arg):
    n,m,s=westPin(arg)
    need(s.count('if(high>360*XS&&day<=51)')==2,'locks')
    s=s.replace('if(high>360*XS&&day<=51)','if(high||day<38)')
    s=chan.inject(s,'census(9,a.l);if(a.l>=HI)early(10,y,q,a);','census(9,a.l);if(a.l>800*XS||day<38)early(10,y,q,a);')
    return n,m,s
~~~~~~

<a id="src-pinwitness-py"></a>
## pinwitness.py

[回到本节](README.md)

~~~~~~python
"""Disprove proposed scalar prices before any strengthening.
Only real chapter-start films made in this workspace, never synthetic states."""
from pathlib import Path
import sys
PP=Path(__file__).resolve().parent
sys.path.insert(0,str(PP.parent/'method'))
from window import *
def whereK(r):
    span=[(f-fbase-1,r['times'][f-fbase-1]//C)for f,k,v in r['events']if k=='entered'and v in ('6','6a','6b')]
    need(len(span)>=2,'6a')
    cut,entry=span[0];mid,after=span[1]
    last=span[2][0]-40 if len(span)==3 else len(r['frames'])-1
    frm=r['frames']
    ts=r['times']
    gate=next((i for i in range(mid,last+1)if frm[i][1]>1703.5),0)
    if not gate:gate=last+1
    low=[j for j in range(mid+1,gate)if frm[j-1][2]<-1123.5<frm[j][2]and frm[j][1]<1698.5]
    body=frm[cut][1:]
    if not low:return [entry,after,0,body]
    k=low[-1];t=ts[k]//C
    # Keep the raw index; a later short replay checks the integer crossing.
    return [entry,after,t,body,frm[mid][1:],frm[k][1:],k+1,frm[k-1][1:],gate,len(low)]
def whole():
    recs=inputs();q=inventory();selected={}
    for row in recs:
        name=row[0];terms=row[1]
        k=(terms[7]-terms[6],tuple(row[3][5]),tuple(row[3][6]),tuple(q[name][7]))
        if name in ('native','d0'):k=name
        if k not in selected:selected[k]=row
    rows=list(selected.values())
    print('sample',len(rows),flush=True)
    val={}
    with Batch()as b:
        for i in range(0,len(rows),22):
            chunk=rows[i:i+22]
            for r,v in zip(chunk,b.run([request(q[z[0]])for z in chunk]),strict=True):
                need(data(r[0],q[r[0]],v)==r,'replay')
                val[r[0]]=whereK(v)
        raw={k:film(r)for k in ('d0','native')for r in rows if r[0]==k}
        def short(x):return dict(inputs=g.sim.compress(x),time=True,player=True,stop_on_room=False,rows='last')
        ordered=[(k,i)for k in raw for i in (-1,0)]
        scans=b.run([short(raw[k][:val[k][6]+i])for k,i in ordered])
        cuts=[]
        for (k,d),v in zip(ordered,scans,strict=True):
            p=v['player'];y=p['Position'][1]
            need((d==-1 and y<=-1124)or(d==0 and y>=-1123),'body high')
            need(v['room']=='6a'and not v['transitioning']and v['time']==(val[k][2]+d)*C,'chronology')
            cuts.append([k,d,p['Position'],p['Speed'],p['movementCounter']])
        # The open-ended LP claim concerns the FIRST low entry too.
        # A prefix that ends while falling is sufficient to refute THAT claim,
        # not necessarily a usable chapter continuation.
        choice=[]
        for k in ('native','d0'):
            row=next(z for z in rows if z[0]==k);cursor=row[2][7]
            holds=b.run([short(raw[k][:cursor]+['']*3+['R,D']*i)for i in range(1,21)])
            i=next(i for i,t in enumerate(holds,1)if t['player']['Position'][1]>=-1123)
            v=holds[i-1];p=v['player']
            need(v['room']=='6a'and v['time']==(row[1][7]+i)*C,'raw low input')
            choice.append([k,row[1][7]-row[1][6]+i,i,p['Position'],p['Speed']])
    stats=sorted((v[2]-v[0],k,v[2])for k,v in val.items()if v[2])
    need(val['native'][:3]==[818,973,993]and val['d0'][:3]==[825,973,993],'raw comparison')
    return dict(data=val,firsts=stats[:4],taps=choice,low=cuts,heads={k:digest(w)for k,w in raw.items()})
if __name__=='__main__':
    x=whole()
    print(x['firsts'],x['taps'],x['low'])
    if '--publish'in sys.argv:
        h=PP/'sealedK.json';need(not h.exists(),'one copy')
        h.write_bytes((compact(x)+'\n').encode())
    elif '--check'in sys.argv:need((PP/'sealedK.json').read_bytes()==(compact(x)+'\n').encode(),'physical reports')
~~~~~~

<a id="src-pinzip-py"></a>
## pinzip.py

[回到本节](README.md)

~~~~~~python
"""Optional scratch compression for untrusted reverse proposals only.
Each field names its original number of elements. Mark and test use ordinary
forward scalar C++ with no archive decompressor and no dependency on this module."""
import pinbase
from pinpath import *
ZIP=r'''
extern "C" int LZ4_compress_default(const char*,char*,int,int);
extern "C" int LZ4_decompress_safe(const char*,char*,int,int);
constexpr int packetSize=1<<21;
char zipBuf[packetSize];
void dumpBlk(ofstream &f,const char*p,size_t n){
    while(n){
        int k=min<size_t>(n,packetSize);
        int t=LZ4_compress_default(p,zipBuf,k,k);
        req(t>=0&&t<=k,"packet span");
        f.write((char*)&t,4);
        f.write(t?zipBuf:p,t?t:k);
        n-=k;p+=k;
    }
}
void getBlk(ifstream &f,char*p,size_t n){
    while(n){
        int k=min<size_t>(n,packetSize),t=0;
        f.read((char*)&t,4);
        req(f.good()&&t>=0&&t<=k,"input span");
        if(t){
            f.read(zipBuf,t);
            req(f.good()&&LZ4_decompress_safe(zipBuf,p,t,k)==k,"packet read");
        }else f.read(p,k);
        n-=k;p+=k;
    }
}
'''
def comp(src):
    c=chan.inject
    s=c(src,'string root10;',ZIP+'string root10;')
    s=c(s,'f.write((char*)v.data(),n*sizeof(typename V::value_type));','dumpBlk(f,(const char*)v.data(),n*sizeof(typename V::value_type));')
    return c(s,'f.read((char*)v.data(),n*sizeof(typename V::value_type));','getBlk(f,(char*)v.data(),n*sizeof(typename V::value_type));')
def ccZip(p,src):
    f=p/'goal.cc';x=p/'check'
    f.write_bytes(comp(src).encode())
    wsl('g++','-std=c++20','-O3','-msse4.1','-Wall','-Wextra','-Werror','-fmax-errors=3',f,'-l:liblz4.so.1','-o',x)
    return x
def zipPin(k,options,prior,fn,dates,repeat=False):
    n,m,src=fn(options)
    b=[0,*dates,n]
    need(all(a<c for a,c in zip(b,b[1:])),'spans')
    prog=bound10(src,False)
    post=PT/(k+'.out');lens=PT/(k+'.bin')
    need(repeat or not post.exists()and not lens.exists(),'separate output')
    now=time.monotonic();heads=[];tails=[];rows=[];pressure=[]
    with tempfile.TemporaryDirectory(dir=PT)as tmp:
        p=Path(tmp);a=p/'g';a.write_bytes(pinGrid().encode());pending=p/'ledger'
        exe=ccZip(p,prog)
        for l,r in zip(b,b[1:]):
            need(shutil.disk_usage(tmp).free>5200*2**20,'space before span')
            try:
                output=wsl(exe,a,str(n),str(m),'0',pending,(PT/(prior+'.bin'))if prior else '-',
                     str(l+1),str(r),p/f'x{l}',p/f'x{r}',timeout=438)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as ex:
                log=PT/f'proposal-{k}-{time.time_ns()}.log'
                log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
                print(log.name,str(ex.stderr)[:187],str(ex.stdout)[-151:],flush=True)
                raise
            join10(rows,rowset10(output,l,r))
            if r<n:need((p/f'x{r}').stat().st_size==8+64*rows[-1][4],'relay')
            if l:(p/f'x{l}').unlink() # private used relay only
            for line in output.splitlines():
                if line.startswith('Goal '):heads.append(line)
                if line.startswith(('V ','root ')):tails.append(line)
            tot=sum(q.stat().st_size for q in p.glob('g.shard*'))
            pressure.append([l+1,r,tot])
            print(k,l+1,r,rows[-1][4],tot//2**20,round(time.monotonic()-now,1),len(heads),flush=True)
        need(len(tails)==n+1 and tails[-1].startswith('root '),'all reverse slices')
        packed='\n'.join([' '.join(map(str,r))+' 'for r in rows]+heads+tails)+'\n'
        if repeat:
            need(pending.read_bytes()==lens.read_bytes() and rows==b9.stripH(k,post.read_text()) and
                 [q for q in post.read_text().splitlines()if q.startswith(('V ','root ','Goal '))]==heads+tails,'monolithic equality')
        else:
            pending.rename(lens)
            post.write_bytes(packed.encode())
    print('proposal',k,heads[:1],tails[-1],lens.stat().st_size,flush=True)
    return pressure


def farZip(args,fn=baseOpt):
    for it in args:
        k,options,*z=it.split(':')
        p=z[0]if z and z[0]not in ['','-']else None
        n=fn(options)[0]
        splits=[q for q in (21,35,47,59,69,78,86,95,105,114,121)if q<n-4]
        zipPin(k,options,p,fn,splits)
~~~~~~

<a id="src-verify-linchpin-py"></a>
## verify_linchpin.py

[回到本节](README.md)

~~~~~~python
"""Offline receipt driver. --check re-evaluates the paid products; no game input."""
import pinbase
from pinagenda import *
from pinfinaltests import checkClockPin, pinClockChecks, pinBreaks

def files():
    ff=[p for p in LP.iterdir()if p.is_file()and p.suffix in ('.md','.py','.lean','.log')]
    ff += [LP/'limit.json',LP/'sealedK.json']
    for label in ('price5-coverage1.txt','early1.log','early2.log','fleet1.log','fleet2.log','join1.log'):
        ff.append(PT/label)
    for k in groups:
        rec=read(PC/(k+'.entry.json'))
        ff.extend(PC/(k+tail)for tail in ('.entry.json','.cpp','.out'))
        ff.extend(PC/f'{k}-{s["hi"]}.out'for s in rec['stages'])
        if k in rec['masks']:ff.append(PC/(k+'.gz'))
    for name in ('eastPulse','eastFlow','eastSail'):
        for f in ('.left','.right','.left.cc','.right.cc'):ff.append(PC/(name+f))
    return {f.relative_to(LP).as_posix():sh(f)for f in sorted(ff)}

def controlPin():
    d={}
    for file in ('pinlimit','pinwitness'):
        process=subprocess.run([sys.executable,str(LP/(file+'.py')),'--check'],capture_output=True,timeout=270)
        if process.returncode or process.stderr:
            log=PT/f'replay-{file}-{time.time_ns()}.log'
            log.write_bytes(process.stdout+b'\n'+process.stderr)
            print(log.name,process.stderr[-300:].decode(errors='replace'),flush=True)
            need(False,'replay')
        d[file]=yl.digestH(process.stdout.replace(b'\r\n',b'\n'))
    comparison=read(LP/'limit.json');films=read(LP/'sealedK.json')
    need(len(films['data'])==37 and [comparison['bills'][x][-3] for x in ('native','d0','patch')]==[175,168,164],'refutation')
    a=pinClockChecks(True);b=pinBreaks();c=checkClockPin(False)
    z=[len(q['result'][0][1])for q in b.values()]+[len(a['miss']['result'][0][1])]
    need(z==[14,7,14,39,59],'adverse')
    need(all([w[0][0]for w in v['result']]==[4025,14,640,115]for v in c.values()),'intake check')
    print('negative controls',z,'runners',comparison['bills'],flush=True)
    return dict(comparison=comparison,film=d,days=a,negative=b,width=c)
def ancestors():
    files0=['archway10','channel6','siphon','sluice6','cistern5','rack5','windlass8','foundry6','prism2','tidelock','viaduct','flintlock']
    result={}
    for name in files0:
        p=LP.parent/name;a=read(p/'certificate.json')
        result[name]=sh(p/'certificate.json')
        if name in ('archway10','foundry6','cistern5','sluice6','channel6'):
            for f,tag in a['files'].items():need(sh(p/f)==tag,'inherited '+name+' '+f)
    return result
def run(mode):
    v=mode=='write';a='test' if mode=='check'else'read'
    name=LP/'certificate.json'
    need(not v or not name.exists(),'immutable')
    p=ancestors()
    early=upstream(a)
    print('upstream',early['charges'],early['table']['margin'],flush=True)
    engine=calendarPin(a)
    print('downstream',engine['arcs'],engine['segments'],flush=True)
    envelope=envelopePin()
    geo=gatePin()
    y=controlPin()
    proofs=chan.panes.proofs(False,LP,'Gate.lean','Linchpin')
    need(len(proofs)==29,'theorems')
    answer=dict(parents=p,**scoring(),lift=early,clock=envelope,geometry=geo,validation=y,lean=proofs,**engine,files=files())
    if mode!='preview':
        yl.keep(name,answer,v)
        print(sh(name))
    print(mode,answer['bill']['lower'],answer['bill']['ms'],answer['bill']['west'],answer['bill']['gap'],len(proofs))
if __name__=='__main__':
    cmd=sys.argv[1:]
    if cmd and cmd[0]=='--jobs':
        for k in cmd[1:]:
            if k in groups:print(certifyPin(k,*payList()[k],'test')['summary'])
            elif k=='lift':print(upstream('test')['charges'])
            else:need(False,'job')
    else:
        need(cmd in ([],['--preview'],['--check'],['--write']),'usage')
        run(cmd[0][2:]if cmd else'read')
~~~~~~
