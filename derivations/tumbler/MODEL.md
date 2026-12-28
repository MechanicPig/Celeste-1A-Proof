# tumbler · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Bore.lean](Bore.lean)

- [Basis.lean](#src-basis-lean)
- [bore.py](#src-bore-py)
- [proofreads.py](#src-proofreads-py)
- [ranges.py](#src-ranges-py)
- [verify_bore.py](#src-verify-bore-py)

<a id="src-basis-lean"></a>
## Basis.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 40000000
set_option maxRecDepth 10000
namespace Tumbler

def grow (x : Nat) : Nat := (100001*x+99999)/100000+400
def put (x : Nat) : Nat := (1201*x+999)/1000
def step (q : Bool) (x : Nat) := if q then put (grow x) else grow x
def growMany : Nat → Nat → Nat
 | 0, x => x
 | j+1, x => grow (growMany j x)
theorem gmono {x y : Nat} (h : x ≤ y) : grow x ≤ grow y := by unfold grow;omega
theorem pmono {x y : Nat} (h : x ≤ y) : put x ≤ put y := by unfold put;omega
theorem over (x : Nat) : x ≤ grow x := by unfold grow;omega
theorem extra (x : Nat) : x ≤ put x := by unfold put;omega
theorem delay (x : Nat) : grow (put x) ≤ put (grow x) := by unfold put grow;omega
theorem mono {x y i j : Nat} (h : x ≤ y) (w : i ≤ j) :
    growMany i x ≤ growMany j y := by
  induction j generalizing i with
  | zero =>
    have iq : i = 0 := by omega
    rw [iq]; exact h
  | succ j ih =>
    rw [growMany]
    cases i with
    | zero => exact Nat.le_trans (ih (i:=0) (by omega)) (over _)
    | succ i =>
      rw [growMany]
      exact gmono (ih (by omega))
theorem joinGrowth (k j x : Nat) :
    growMany (k+j) x = growMany j (growMany k x) := by
  induction j with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc, growMany, growMany, ih]
theorem inc (x y : Nat) (q : Bool) (h : x ≤ y) : step q x ≤ step q y := by
  cases q <;> unfold step grow put <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

-- The last 12 letters since an earlier prefix contain only the
-- final request. If no request concludes the suffix, use 'plain'.
inductive Run (seed : Nat) : Nat → Nat → Prop
 | start (s : Nat) (h : s ≤ seed) : Run seed 0 s
 | plain {i x y : Nat} : Run seed i x → y ≤ grow x → Run seed (i+1) y
 | cast {i k x y : Nat} : Run seed i x → k = min 12 (i+k) →
     1 ≤ k → y ≤ put (growMany k x) → Run seed (i+k) y

theorem append {s t x : Nat} (w : Run s t x) (i : Nat) :
    Run s (t+i) (growMany i x) := by
  induction i with
  | zero => exact w
  | succ i ih => exact Run.plain ih (Nat.le_refl _)
def owns (s d a : Nat) := ∀ {t x : Nat}, Run s t x → t ≤ d → x ≤ a
theorem fresh (s : Nat) : owns s 0 s := by
  intro t x w ok
  cases w with
  | start _ b => exact b
  | plain _ _ => omega
  | cast _ _ _ _ => omega
theorem twelve {s d a : Nat} (p : owns s d a)
    {t x : Nat} (q : Run s t x) (b : t ≤ d + 12) :
    x ≤ put (growMany (t-d) a) := by
  induction q with
  | start x h =>
    rw [Nat.zero_sub,growMany]
    exact Nat.le_trans (p (Run.start x h) (Nat.zero_le _)) (extra a)
  | @plain i x y w h ih =>
    by_cases u : i+1 ≤ d
    · rw [Nat.sub_eq_zero_of_le u,growMany]
      exact Nat.le_trans (p (Run.plain w h) u) (extra a)
    · have e : i+1-d = (i-d)+1 := by omega
      rw [e,growMany]
      exact Nat.le_trans h (Nat.le_trans (gmono (ih (by omega))) (delay _))
  | @cast i k x y w cost live h ih =>
    by_cases u : i+k ≤ d
    · rw [Nat.sub_eq_zero_of_le u,growMany]
      exact Nat.le_trans (p (Run.cast w cost live h) u) (extra a)
    · have n : i ≤ d := by omega
      have a0 := p (append w (d-i)) (by omega)
      have e : k = (d-i)+(i+k-d) := by omega
      refine Nat.le_trans h (pmono ?_)
      conv => lhs; rw [e,joinGrowth]
      exact mono a0 (Nat.le_refl _)
theorem advance {s d a : Nat} (p : owns s d a)
    (n : Nat) (h : n ≤ 12) : owns s (d+n) (put (growMany n a)) := by
  intro t x q e
  have k := twelve p q (by omega)
  exact Nat.le_trans k (pmono (mono (Nat.le_refl _) (by omega)))
def fee (s h : Nat) : Nat → Nat
 | 0 => put (growMany h s)
 | k+1 => put (growMany 12 (fee s h k))
theorem paidFee (s h k : Nat) (v : h ≤ 12) :
    owns s (h+12*k) (fee s h k) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,fee]
    have z : owns s (0+h) (put (growMany h s)) := advance (fresh s) h v
    rwa [Nat.zero_add] at z
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,fee]
    exact advance ih 12 (by omega)
-- fee certificates
theorem amountCheck :
    fee 900 4 83 = 128158447822 ∧ fee 7000 2 82 = 128084715820 :=
    ⟨seed900_83Check,seed7000_82Check⟩
theorem verified {s t x : Nat} (w : Run s t x)
    (k : (s = 900 ∧ t ≤ 1000) ∨ (s = 7000 ∧ t ≤ 986)) :
    4473933 * x + 256 * 268435456 < 2147483647 * 268435456 := by
  rcases k with ⟨k,h⟩ | ⟨k,h⟩
  · subst s
    have v := paidFee 900 4 83 (by decide) w h
    rw [amountCheck.1] at v
    omega
  · subst s
    have v := paidFee 7000 2 82 (by decide) w h
    rw [amountCheck.2] at v
    omega

def safe (s : Nat) : Bool := decide (4473933 * s + 256 * 268435456 < 2147483647 * 268435456)
def budget (t h c f e : Nat) := t + 20 + e - (h+c+f)
theorem cap (t h c f e n : Nat) (a : n+h+c+f ≤ t+20+e) :
    n ≤ budget t h c f e := by unfold budget;omega
theorem paid {g g₂ g₃ g₄ g₆ g₉ u : Nat}
    (b : g ≤ 2357)
    (d2 : 95 ≤ g₂) (d3 : 199 ≤ g₃) (d4 : 297 ≤ g₄)
    (d6 : 663 ≤ g₆) (d9 : 1371 ≤ g₉)
    (h2 : g₂ + 377 + 990 ≤ g) (h3 : g₃ + 299 + 990 ≤ g)
    (h4 : g₄ + 214 + 990 ≤ g) (h6 : g₆ + 990 ≤ g)
    (h9 : g₉ + 477 ≤ g) (last : u + g₉ + 222 ≤ g + 20) :
    g₂ + 26 - 37 ≤ 979 ∧ g₃ + 20 - g₂ - 37 ≤ 956 ∧
    g₄ + 26 - g₃ - 37 ≤ 943 ∧ g₆ + 20 - g₄ - 111 ≤ 979 ∧
    g₉ + 28 - g₆ - 259 ≤ 986 ∧ u ≤ 784 := by omega
theorem cut (a b c d : Nat)
    (h : a + b + c + d ≤ 2357 + 28) (ha : 663 ≤ a)
    (hc : 259 ≤ c) (hd : 477 ≤ d) : b ≤ 986 := by omega
theorem gapCheck : 2378 ≥ 2357 ∧ 2387 ≥ 2357 ∧ 2400 ≥ 2357 ∧
    2364 ≥ 2357 ∧ 2357 ≥ 2357 ∧ 2559 ≥ 2357 := by decide
theorem dangerCheck :
    safe 128158447822 ∧ safe 128084715820 ∧
    ¬safe 130095226166 ∧ ¬safe 129699397571 := by decide
~~~~~~

<a id="src-bore-py"></a>
## bore.py

[回到本节](README.md)

~~~~~~python
"""A charging contract for sign-sensitive horizontal reasoning.
All intervals are conditional on a complete run of the bounded cost.
No portal-reset abstraction is allowed to justify its own prefix.
"""
from pathlib import Path
from fractions import Fraction as Q
import sys,json,math
D=Path(__file__).resolve().parent;P=D.parent;ROOT=P.parent
sys.path.insert(0,str(P/'sieve'))
import sealclock as sc
from socketcut import atlas,cert,read,need,sh,dt,waits,order,KB,rect,box
import socketcut as slots
CAM='2e95f7d237d4336be221d9448889d21639cd8edcfe2b9bab5518ee0484a2c271'
def pins():
    p=P/'cam9'/'certificate.json';a=read(p)
    need(sh(p)==CAM and not a['liveGameAdvanced'],'Cam')
    chain=dict(**a['parents'],cam9=CAM)
    for n,h in chain.items():need(sh(P/n/'certificate.json')==h,n)
    for n in ('sieve','cam9','elbow6','hem','siphon','istHmus'.lower(),'stair5','tidelock'):
        for key,h in cert(n).get('files',{}).items():need(sh(P/n/key)==h,n+' '+key)
    need(slots.physics()==cert('sieve')['physics'],'game source')
    need(slots.source_bound()==cert('sieve')['depth']and sc.limits()==cert('sieve')['windows'],'old clock')
    need(sh(ROOT/'fork1/race_resume/result.json')==a['security']['official'],'run')
    return chain
def board():
    _,r,attr,F=atlas()
    ref=cert('landmarks')
    need(slots.geometry(F,r,attr)==cert('sieve')['slot'],'old seals')
    dates={'2':['1',252,284,-9],'3':['2',516,540,-193],'4':['3',764,788,-377]}
    for k,(source,l,x,y)in dates.items():
        need(ref['firstFrontiers'][k]==[dict(source=source,dest=k,mode='U',floorX=[[l,x]],readyFloorY=[y,y],integerProvedBeforeThisFirstGate=True)],'first '+k)
        need(ref['conditionedRoof'][source]['survivingFootAtLeast']==r[source]['y']+3 and
             ref['conditionedRoof'][source]['ok'],'top '+source)
    rows={}
    for n in ('1','2','3','4'):
        w=attr[n]
        need(w['windPattern']=='None'and not w['space']and not w['underwater'],'air')
        rows[n]=[[e['type'],e['x'],e['y'],e.get('width'),e.get('height'),e.get('nodes')] for e in r[n]['entities']
                 if e['type']not in ('spikesUp','spikesRight','spikesLeft','wire','goldenBerry','strawberry')]
    need(rows['1']==[]and rows['2']==[['jumpThru',248,-24,40,None,None],['spring',360,-40,None,None,None]]and
        rows['3']==[['jumpThru',512,-200,32,None,None]],'static')
    need(rows['4'][0]==['jumpThru',760,-392,32,None,None]and
        all(v[1]>815 and v[2]<=-440 for v in rows['4'][1:]),'4')
    # 1->2, 3->4: over both sides of the trigger, including the approach action.
    short=[]
    for k in ('2','4'):
        source,l,x,y=dates[k]
        top=r[source]['y']
        need(y==top-9 and r[k]['y']+r[k]['height']==top-4,'seam')
        n=rect(F,l,x,top-23,top+11,0)
        need(rows[k][0][2]==top-24,'board')
        short.append([l,x,top-23,top+11,n])
    # 2 -> 3: nine collision reads BEFORE the ordinary transition.
    need(r['2']['spawns']==[[264,-24]]and r['2']['y']==-184,'2 ingress')
    pre=rect(F,516,540,-181,-135,4)
    for a in (504,544):need(box(a,-192,8,64)<=F,'shoulder')
    need(134+5+8*(240*dt+Q(1,2**18))+1<179,'inseparable height')
    need(40+16+12*5<135,'spring')
    return dict(dates=dates,objects=rows,after=short,before=[516,540,-181,-135,pre])
def qualify():
    # Current velocity, refundable wall impulse or before-dash power;
    # use upper bounds, NOT a zero-state replacement.
    grav=900*dt+Q(1,2**16)
    step=105*dt+Q(1,2**18); drift=40*dt+Q(1,2**18)
    need(6*grav<105 and 6*(step+drift)+Q(1,2)<16,'negative')
    before=9+5*(step+drift)+drift+Q(1,2)
    need(before<23 and math.ceil(before)<=23,'first six')
    need(325*dt+Q(1,2**18)<6 and 170*dt+Q(1,2**18)<3 and
         240*dt-Q(1,2**18)>=4,'horizontal')
    need(2*6<24 and 6-4<4 and 3<4,'reach')
    need([waits(t) for t in (.06,.1,.2)]==[4,6,12],'cooldown')
    # Even for the old attack (no retained impulse), allow the full
    # six-read ordinary signed arithmetic expansion. W uses 289 / 337.
    old=slots.price.bounds(6,900)
    need(old[-1]<=7000 and 1201*280<337000 and 1201*240<289000,'two entries')
    z=slots.age(24,True);openCase=slots.age(24,True,True)
    need(z[8]==['H1']and not z[9]and openCase[9]and 73*25<2000,'age')
    need(slots.price.bounds(9,2000)[9]==6737<7000,'incoming unknown amount removed')
    return dict(shortX=[6,3,4],shortY=str(before),attack=old,finite=[289,337],expires=z[:10],reopens=openCase[9])
if __name__=='__main__':print(len(pins()),board(),qualify())
~~~~~~

<a id="src-proofreads-py"></a>
## proofreads.py

[回到本节](README.md)

~~~~~~python
"""Witness for the membership assumptions. Never advances the live game."""
from bore import *
from sievefilms import g
def test():
    start=read(g.START)['frame']
    orig=g.join(g.ROW);raw=g.sim.expand(orig)
    def ask(a):return dict(inputs=a,player=True,stop_on_room=False,time=True)
    c,=g.runs([ask(orig)])
    need(c['stop']=='cutscene' and c['events'][-1][1:]==['cutscene','end_city'] and
         c['time']==2887*170000 and g.SCORE['native_ticks_100ns']==490790000,'control')
    def ix(n):return next(t for t,k,m in c['events']if k=='entered' and m==n)-start
    def when(i):return c['times'][i-1]//170000
    dates=[0]+[when(ix(n))for n in ('2','3','4','6','9')]+[2887]
    cold={}
    for k in ('2','3','4'):
        m=ix(k)
        if k=='3':cells=[i for i in range(1,m-40+1)if when(i)>when(i-1)][-9:]
        else:cells=[m]+[i for i in range(m+1,m+15)if when(i)>when(i-1)][:6]
        if k=='3':need(len(cells)==9 and cells[-1]==m-40,'history')
        else:need(len(cells)==7 and when(cells[-1])==when(m)+6,'time')
        vals=[]
        for u,a in zip(cells,g.runs([dict(ask(g.sim.compress(raw[:n])),rows='last')for n in cells]),strict=True):
            p=a['player'];x,y=p['Position'];vx,vy=p['Speed']
            need(a['time']==c['times'][u-1] and a['frames'][-1]==c['frames'][u-1],'same trace')
            vals.append([u,when(u),x,y,vx,vy,p['wallSpeedRetentionTimer'],p['wallSpeedRetained'],
                         p['dashCooldownTimer'],p['dashAttackTimer']])
            if k!='3':
                l,f=([252,-9]if k=='2'else[764,-377])
                need(l<=x<=l+(32 if k=='2'else 24)and f-24<=y<=f and
                     p['dashCooldownTimer']>0,'entry')
                if u==m:need(vx==0 and vy==-105 and p['movementCounter']==[0,0],'transfer')
                if u==cells[-1]:
                    need(abs(vx)<=240 and (p['wallSpeedRetentionTimer']<=0 or abs(p['wallSpeedRetained'])<=280),'ceiling')
            else:need(516<=x<=540 and -188<=y<=-135,'exit')
        cold[k]=vals
    steps=[b-a-c+20+e for a,b,c,e in zip(dates,dates[1:],[37,37,37,111,259,222],[6,0,6,0,8,0])]
    need(max(steps)<=986,'known film')
    need(cold['3'][-1][6]>0 and cold['3'][-1][7]>210,'not all entries are empty')
    need(cold['4'][0][-1]>0 and cold['4'][0][6]==0 and cold['4'][-1][3]==-396 < -391,'not one height box')
    return dict(source=[sh(g.START),sh(g.EXE),sh(g.MOVIE)],dates=dates,steps=steps,examples=cold)
if __name__=='__main__':
    a=test();print(a['dates'],a['steps'])
    for k,v in a['examples'].items():print(k,v[0],v[-1])
~~~~~~

<a id="src-ranges-py"></a>
## ranges.py

[回到本节](README.md)

~~~~~~python
"""Check price independence before reusing stronger prefixes."""
from bore import *
sys.path.insert(0,str(P/'passgraph'))
import spine
from functools import cache
T=2357
def reservation():
    need(Path(spine.__file__).resolve()==P/'passgraph/spine.py','spine')
    broad=spine.run(atlas()[1],cert('landmarks'))
    need(broad==cert('passgraph')['prefix']and broad['parts']==[77,78,85,64,84,66],'direction-free')
    u=cert('isthmus')['bill']
    need(u['start']==[95,104,98,75,94,91]and u['to9']==513 and u['post11']==233,'horizontal')
    need(cert('portico')['fees']['from9']==142 and cert('returngate')['bill']['wide']==102,'reserve')
    a=cert('cam9')['bill']
    need(a['first6']==663 and a['mid']==708 and a['first9']==1371,'stages')
    g=cert('bubblegate')['cut']['adj']
    steps=[sc.steps(g,j,k)for j,k in [('1','2'),('2','3'),('3','4'),('4','6'),('6','9'),
        ('9','10a'),('10a','end'),('10a','11:E'),('11:E','11z'),('11z','end'),('9','11z'),('11z','11:E')]]
    need(steps==[1,1,1,3,7,2,4,1,1,7,4,4]and cert('ridge')['bill']['throughEnd']==225,'distances')
    # Prefix s0,s1,s2,s3 each justified AFTER its signed side, never by the next one.
    # For the same stage use only the unsigned calendar for its remainder.
    return dict(prefix=[0,95,199,297,663,1371],rest=[sum(broad['parts'][i:])for i in (1,2,3,6)],
        doors=steps,tail=[142+102+233,142+10*37,4*37+4*37+225],last=[6*37,11*37,4*37+4*37+225])
def accounts(v):
    need(v==reservation(),'independence')
    fees=[]
    for j,branch in enumerate(('ordinary','late','early')):
        rows=[]
        end=v['tail'][j]
        for i,(head,extra)in enumerate(zip(v['prefix'],[6,0,6,0,8,0],strict=True)):
            cam=v['doors'][i]*37 if i<5 else 0
            if i<=3:tail=v['rest'][i]+513+end
            elif i==4:tail=end
            else:tail=v['last'][j]
            rows.append([900 if i==0 else 7000,head,cam,tail,extra])
        fees.append([branch,rows])
    return fees
def independent(v):
    expected=[['ordinary',[1367,1289,1204,990,477,222]],
              ['late',[1402,1324,1239,1025,512,407]],
              ['early',[1411,1333,1248,1034,521,521]]]
    need([[t,[q[3]for q in rows]]for t,rows in v]==expected,'suffix allocation')
    for tag,rows in v:
        need([t[1]for t in rows]==[0,95,199,297,663,1371]and
             [t[2]for t in rows]==[37,37,37,111,259,0]and
             [t[4]for t in rows]==[6,0,6,0,8,0]and
             [t[0]for t in rows]==[900]+[7000]*5,'cut order')
    return True
@cache
def ladder(base):
    # Independently recompute the same bound by LAST launch rather than
    # the remaining cooldown. A last launch was at j, with no later one;
    # in order to have one AT j, forbid launches in j-11,...,j-1.
    def plain(x):return (100001*x+99999)//100000+400
    def bonus(x):return (1201*x+999)//1000
    l=[base]
    for i in range(1,1012):
        x=l[max(0,i-12)]
        for _ in range(min(12,i)):x=plain(x)
        l.append(max(plain(l[-1]),bonus(x)))
    need(l==slots.price.bounds(len(l)-1,base),'independent cooldown')
    need(all(a<b for a,b in zip(l,l[1:])),'order')
    return l
def balance(s,t):
    u=ladder(s)[t]
    return math.floor(2**31-1-256-dt*u)
def horizon(s):
    a=max(n for n in range(len(ladder(s)))if balance(s,n)>0)
    need(a=={900:1000,7000:986}[s]and balance(s,a+1)<0,'limit')
    return a
def evaluate(fees,t=T):
    out=[]
    for tag,terms in fees:
        cells=[]
        for s,h,c,r,a in terms:
            n=t+20+a-h-c-r
            need(n>=0 and n<=horizon(s),'clock range')
            value=ladder(s)[n];m=balance(s,n)
            need(m>0 and sc.peak(s,n)==[n,value,m],'outward')
            cells.append([n,value,m,horizon(s)-n+t])
        out.append([tag,cells])
    return out
def numbers():
    a=reservation();u=accounts(a);v=evaluate(u)
    independent(u)
    need(a['rest']==[377,299,214,0],'no overlap')
    m=[[c[0]for c in row]for _,row in v]
    need(m[0]==[979,956,943,979,986,784],'chronology')
    limits=[[c[-1]for c in row]for _,row in v]
    need(min(map(min,limits))==T and limits[0][4]==T,'inductive bottleneck')
    need(sum(k==T for r in limits for k in r)==1,'which cut')
    before=sc.peak(900,T+20-6*37-990)
    need(before[-1]<0 and balance(7000,987)<0,'separation')
    return dict(inputs=a,assumptions=u,trace=v,work=m,through=limits,guard=T,
        oldAttempt=before,expires=sc.peak(7000,987),absolute=[horizon(s)for s in(900,7000)],
        clocks={str(s):ladder(s)for s in(900,7000)})
if __name__=='__main__':
    a=numbers();print(a['work'],a['through'],a['oldAttempt'],a['expires'])
~~~~~~

<a id="src-verify-bore-py"></a>
## verify_bore.py

[回到本节](README.md)

~~~~~~python
from ranges import *
import argparse,subprocess,re,time
def mklean(a,write=False):
    body=(D/'Basis.lean').read_text(encoding='utf8')
    core=''
    for s,h,n in [(900,4,83),(7000,2,82)]:
        for k in range(n+1):
            v=ladder(s)[h+k*12]
            ix=str(k-1)+'+1' if k else '0'
            e=f'rw [fee,seed{s}_{k-1}Check]; ' if k else ''
            core+=f'theorem seed{s}_{k}Check : fee {s} {h} ({ix}) = {v} := by {e}decide\n'
    body=body.replace('-- fee certificates',core)
    for j,(name,rows)in enumerate(a['assumptions']):
        q=' ∧\n    '.join(f'budget {T} {h} {c} {f} {e} ≤ {horizon(s)}'for s,h,c,f,e in rows)
        body+=f'theorem {name}Check :\n    {q} := by decide\n'
    names=re.findall(r'^theorem (\w+)',body,re.M)
    body+=''.join('#print axioms '+j+'\n'for j in names)+'end Tumbler\n'
    f=D/'Bore.lean'
    if write:f.write_bytes(body.encode())
    need(f.read_bytes()==body.encode(),'proof')
    p=subprocess.run([ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-j3','-DwarningAsError=true',f],
        capture_output=True,encoding='utf8',timeout=205)
    report=p.stdout.strip().splitlines()
    if p.returncode or p.stderr or len(report)!=len(names):
        log=D/('proof-'+str(time.time_ns())+'.log')
        log.write_text(p.stdout+'\n'+p.stderr,encoding='utf8')
        print(log.name,p.stdout[:1450],p.stderr[:200]);raise ValueError('Lean')
    for n,row in zip(names,report,strict=True):
        need(row.startswith("'Tumbler."+n+"' ")and 'sorryAx'not in row and 'ofReduceBool'not in row,n)
        if n.endswith('Check'):need('does not depend on any axioms'in row,n)
    return dict(count=len(names),report=report)
def regress(u):
    import copy
    out=[]
    def must(k,reason,fn):
        try:fn()
        except ValueError as e:
            if str(e)!=reason:raise
        else:raise ValueError('mutation '+k)
        out.append(k)
    old=read(D/'wrong-range.json')
    need(old['work'][0][3]==829 and u['work'][0][3]==979,'first report')
    must('double signed 4 to 6','suffix allocation',lambda:independent(old['assumptions']))
    for i in range(6):
        m=copy.deepcopy(u['assumptions'])
        m[0][1][i][3]+=1
        must('suffix '+str(i),'suffix allocation',lambda:independent(m))
        m=copy.deepcopy(u['assumptions'])
        m[0][1][i][1]+=1
        must('precharge '+str(i),'cut order',lambda:independent(m))
    must('2358','clock range',lambda:evaluate(u['assumptions'],T+1))
    return out
def check(write=False,films=False):
    p=pins();g=board();m=qualify();u=numbers()
    proof=mklean(u,write)
    need(proof['count']==190,'lean scope')
    tests=regress(u)
    f=D/'films.json'
    if write or films:
        import proofreads
        examples=proofreads.test()
        if write:f.write_bytes((json.dumps(examples,indent=1)+'\n').encode())
        need(read(f)==examples,'replay')
    q=read(f)
    need(q['dates']==[0,120,269,407,818,1837,2887]and q['steps']==[109,132,127,320,788,848],'samples')
    names='bore.py ranges.py Basis.lean Bore.lean proofreads.py verify_bore.py films.json wrong-range.json'.split()
    dep=[P/'sieve/socketcut.py',P/'sieve/sealclock.py',P/'switchback/price.py',P/'passgraph/spine.py']
    result=dict(parents=p,geometry=g,obligations=m,logic=proof,regressions=tests,
        files={n:sh(D/n)for n in names},imports={k.relative_to(P).as_posix():sh(k)for k in dep},
        **u,scope='ordinary through first end; other branches to first 11:E or first 11z respectively',
        bound=cert('cam9')['bill'],liveGameAdvanced=False)
    b=(json.dumps(result,indent=1,ensure_ascii=False)+'\n').encode()
    c=D/'certificate.json'
    if write:c.write_bytes(b)
    need(c.read_bytes()==b,'receipt')
    print('guard',T,u['work'],len(tests),proof['count'],sh(c))
    return result
if __name__=='__main__':check('--write'in sys.argv,'--films'in sys.argv)
~~~~~~
