# fuse · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Fuse.lean](Fuse.lean)

- [Frame.lean](#src-frame-lean)
- [fuse_meter.py](#src-fuse-meter-py)
- [thermal.py](#src-thermal-py)
- [verify_fuse.py](#src-verify-fuse-py)

<a id="src-frame-lean"></a>
## Frame.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
namespace Fuse

-- c=52 (no horizontal lift), c=360 (unrestricted).
def f (c x : Nat) := (100001*x+99999)/100000+c
def m (x : Nat) := (1201*x+999)/1000
def many (c : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => f c (many c n x)
theorem fm {a b c : Nat} (h : a ≤ b) : f c a ≤ f c b := by unfold f; omega
theorem mm {a b : Nat} (h : a ≤ b) : m a ≤ m b := by unfold m; omega
theorem delay (x c : Nat) (h : c ≥ 52) :
    f c (m x) ≤ m (f c x) := by unfold f m; omega
theorem positive (x c : Nat) : x ≤ f c x := by unfold f; omega
theorem free (x : Nat) : x ≤ m x := by unfold m; omega
theorem widen {x y i j c : Nat} (h : x ≤ y) (s : i ≤ j) :
    many c i x ≤ many c j y := by
  induction j generalizing i with
  | zero =>
    have z : i = 0 := by omega
    rw [z]; exact h
  | succ k ih =>
    rw [many]
    cases i with
    | zero => exact Nat.le_trans (ih (i:=0) (by omega)) (positive _ _)
    | succ k => rw [many]; exact fm (ih (by omega))

-- At most one new award in this slice. No alignment between real casts
-- and the boundary of a slice is assumed.
inductive Slice (c s : Nat) : Nat → Bool → Nat → Prop
 | start {x : Nat} : x ≤ s → Slice c s 0 false x
 | raw {i x y : Nat} {b : Bool} :
   Slice c s i b x → y ≤ f c x → Slice c s (i+1) b y
 | take {i x y : Nat} :
   Slice c s i false x → y ≤ m (f c x) → Slice c s (i+1) true y

theorem toll {c i s x : Nat} {b : Bool} (sc : Slice c s i b x) (h : 52 ≤ c) :
   x ≤ if b then m (many c i s) else many c i s := by
  induction sc with
  | start z => simpa only [many, Bool.false_eq_true, ↓reduceIte] using z
  | @raw i x y b u z ih =>
    cases b <;> simp only [many, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    · exact Nat.le_trans z (fm ih)
    · exact Nat.le_trans z (Nat.le_trans (fm ih) (delay _ _ h))
  | take _ z ih =>
    simp only [many, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    exact Nat.le_trans z (mm (fm ih))

def pay (s c h : Nat) : Nat → Nat
 | 0 => m (many c h s)
 | k+1 => m (many c 12 (pay s c h k))
inductive Span (s c h : Nat) : Nat → Nat → Prop
 | first {x i : Nat} {b : Bool} :
   Slice c s i b x → i ≤ h → Span s c h 0 x
 | more {k i x y : Nat} {b : Bool} :
   Span s c h k x → Slice c x i b y → i ≤ 12 → Span s c h (k+1) y

theorem paid {c h i x y z : Nat} {b : Bool} (hh : 52 ≤ c) (w : x ≤ z)
    (u : Slice c x i b y) (a : i ≤ h) :
    y ≤ m (many c h z) := by
  refine Nat.le_trans (toll u hh) ?_
  cases b
  · exact Nat.le_trans (widen w a) (free _)
  · exact mm (widen w a)
theorem regular {s c h k x : Nat} (p : Span s c h k x) (hc : 52 ≤ c) :
    x ≤ pay s c h k := by
  induction p with
  | first u a => exact paid hc (Nat.le_refl _) u a
  | more _ u a ih => exact paid hc ih u a
theorem widePay {s t c h k : Nat} (l : s ≤ t) : pay s c h k ≤ pay t c h k := by
  induction k with
  | zero => exact mm (widen l (Nat.le_refl _))
  | succ i ih => exact mm (widen ih (Nat.le_refl _))

def signed (x : Nat) : Prop := 4473933*x+256*268435456 < 2147483647*268435456
theorem extend {x y : Nat} (qx : x ≤ y) (qy : signed y) : signed x := by
  unfold signed at *; omega
theorem twoPart {s h k j v y : Nat}
    (c : Span s 52 h k v) (u : Span v 360 12 j y)
    (ht : signed (pay (pay s 52 h k) 360 12 j)) : signed y :=
  extend (Nat.le_trans (regular u (by decide)) (widePay (regular c (by decide)))) ht

-- Input date accounting: the first two cameras in the short case
-- are *inside* the bill g6b, not a further reserve after that bill.
theorem stillCold (t u : Nat) (a : 148 ≤ t) (b : 101 ≤ u) :
    192 ≤ (t+u+40)-74 := by omega
theorem westCar {n c v d g : Nat} (full : g ≤ 2502) (hc : 259 ≤ c)
  (fee : 738 ≤ v) (hd : 477 ≤ d) (limit : n+v+c+d ≤ g+28) :
    n ≤ 1056 := by omega
theorem longWay {n v d g : Nat} (full : g ≤ 2502)
  (fee : 738 ≤ v) (hd : 477 ≤ d) (limit : n+v+9*37+d ≤ g+28) :
    n ≤ 982 := by omega
theorem atMostThree (a b : Nat) (q : a+b ≤ 8) (w : 5 ≤ b) : a ≤ 3 := by omega
theorem lowerCash (a b : Nat) (idle : 20 ≤ a) (h : b+a ≤ 2502+20) :
    b ≤ 2502 := by omega
theorem firstSix :
    many 52 6 900 = 1218 ∧ 1218 ≤ 1250 ∧ 337 ≤ 1250 := by decide
~~~~~~

<a id="src-fuse-meter-py"></a>
## fuse_meter.py

[回到本节](README.md)

~~~~~~python
"""Bounded arithmetic windows. Python integers and exact single-step ratios.
No guessed physical speed cap, slide count or visit cutoff."""
from pathlib import Path
import sys,json,math,re,subprocess,time,copy,argparse
FUSE=Path(__file__).resolve().parent
sys.path.insert(0,str(FUSE.parent/'tumbler'))
import ranges as predecessor
from bore import KB,P,ROOT,slots,sc,need,sh,read,cert,atlas,dt,waits,Q
TARGET=2502
sources={
 'tumbler':'5178eeba9a9960572d9f7c1a2cdf681825cc4e18f4cac667637aa922f4db419e',
 'iris1':'cbf724e08915c5b33ef2131284f85b6c5ff5d6af2f793f823cb9b3a1cd931879',
 'prism2':'9fbbe6d5f3a2ce31fed1ce353646c84a7c88050ec9b2b5f51336f0d7bfd9ae96',
 'helix3':'b18832be2ff89b99ccea6b22311182c48cc159bc5c93363b32b6988a7d45d73a',
 'escapement5':'bdb670c420141e8587ee3a292007ae66365cd2bc7dea00ee1c653ad637ff8c66',
 'channel6':'44aa203dedaab53bd07c861ed0342670413e9c151d4cf92204e7e3582a66a42f',
 'tunnel6a':'2e981727cc5e53a0fa659348d65759741333a739a58747d2f50db2babcbae3a6',
 'chute7':'6ab27cdd348141bee7ddca8572addfa5069529d7c189ab3ea5667828c1c96c05'}
def roots():
    for n,h in sources.items():
        a=cert(n);need(sh(P/n/'certificate.json')==h,'input '+n)
        for k,v in a['files'].items():need(sh(P/n/k)==v,n+'/'+k)
    for n,h in cert('iris1')['engine'].items():need(sh(KB/(n+'.cs'))==h,n)
    c=cert('tumbler')
    need(predecessor.pins()==c['parents'] and predecessor.board()==c['geometry']and
         predecessor.qualify()==c['obligations']and predecessor.reservation()==c['inputs'],'reset certificates')
    return dict(certificates=sources,inputs=c['inputs'],engine=cert('iris1')['engine'],
        predecessor={str(p):sh(P/'tumbler'/p)for p in ('bore.py','ranges.py')})
def ceilings():
    # Pre- or post-multiply, including a possible transition rounding.
    p=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    for k in ('Speed.X += 40f * (float)moveX;', 'Speed.X = 260f * (float)Facing;',
        'Math.Abs(liftSpeed.X) > 250f','Speed.X = (int)Math.Round(Speed.X);','Speed.X *= 1.25f;',
        'Speed += LiftBoost;', 'Speed.X *= 1.2f;', 'dashCooldownTimer = 0.2f;'):
        need(k in p,'Player '+k)
    need(waits(.2)==12 and dt==Q(4473933,268435456),'exact dt')
    need(Q(1,2**23)*10 < Q(1,100000) and Q(6,5)*(1+Q(1,2**23))**4 < Q(1201,1000),'fp')
    witness=[]
    for lift,c in ((0,52),(250,360)):
        a=(40+lift)*Q(1201,1000)+2
        reset=(260+lift)*Q(5,4)*Q(1201,1000)+2
        need(a<c and reset<900,'single step')
        witness.append([lift,c,str(a),str(reset)])
    z=900
    for _ in range(6):z=(100001*z+99999)//100000+52
    need(z==1218 and z<=1250 and max(cert('tumbler')['obligations']['finite'])<=1250,'short seed')
    return dict(ordinary=witness,seed=z,days=12)
def fronts():
    a=cert('chute7')['bill'];b=cert('escapement5')['bill']
    costs=[0,cert('iris1')['bill']['first'],cert('prism2')['bill']['first3'],
           cert('helix3')['bill']['first4'],b['first6'],a['first9']]
    need(costs==[0,120,258,386,738,1501]and a['first6']==738,'proven prefix')
    routes=cert('channel6')['proof']['ports']
    edge=routes['doors'];need(edge==[['6a','6b']],'first touch')
    t=cert('tunnel6a')
    short=[w for w in routes['paths']if len(w)<=3]
    need(short==[['6a','6b']] and t['bill']['toK']==148 and t['cuts']['arrival']==101,'K')
    v=cert('bubblegate')['cut']['adj']
    hops=[sc.steps(v,u,w) for u,w in [('6b','9'),('6','9'),('4','6'),('1','6b'),('1','6')]]
    need(hops==[5,7,3,8,6],'cameras')
    m=cert('landmarks')['firstFrontiers']
    need(all(len(m[w])==1 and m[w][0]['source']==u for u,w in [
        ('1','2'),('2','3'),('3','4'),('4','3b'),('3b','5'),('5','6')]),'spine')
    _,r,_,_=atlas()
    actor={}
    for n in ('1','2','3','4','6','6a'):
        actor[n]=[[q['x'],q['y'],q['nodes']]for q in r[n]['entities'] if q['type']=='zipMover']
        need(not actor[n] if n!='4' else actor[n]==[[848,-472,[[920,-480]]]],'lift')
    # 4 starts with 6 reads in a shaft. Even the *A* branch cannot meet the car.
    need(377+6*7+11+3<472-16 and waits(.2)>6,'cold 4')
    d=t['bill']['toK']+t['cuts']['arrival']+40
    need(d==289 and d-2*37>=192 and d+20<986,'before car')
    return dict(prefix=costs,doors=hops,short=short,motors=actor,transfer=d)
def build(k):
    p=k['prefix'];u=predecessor.reservation()
    accounts=[]
    for j,branch in enumerate(('ordinary','late','early')):
        r=u['tail'][j];b=[v+513+r for v in u['rest']]
        rows=[
            [900,p[0],37,b[0],6,'cold'],   # entry to 1 already priced by Iris
            [1250,p[1],37,b[1],20,'cold'],
            [7000,p[2],37,b[2],26,'cold'],
            [1250,p[3],120,b[3],0,'warm'], # 4-->3b-->5-->6 or at least four transfers
            [7000,p[4],259,r,28,'split'],  # 7..8 doors, K before the first horizontal mover
            [7000,p[4],333,r,28,'warm'],   # 9 or more transfers, no activation condition
            [7000,p[5],0,u['last'][j],20,'warm']]
        accounts.append([branch,rows])
    validate(accounts)
    return accounts
def validate(f):
    need(len(f)==3,'variants')
    for (name,rows),(x,r) in zip(f,[
      ('ordinary',[1367,1289,1204,990,477,477,222]),
      ('late',[1402,1324,1239,1025,512,512,407]),
      ('early',[1411,1333,1248,1034,521,521,521])],strict=True):
        need(name==x and [row[3]for row in rows]==r,'future')
        need([row[1]for row in rows]==[0,120,258,386,738,738,1501],'past')
        need([row[2]for row in rows]==[37,37,37,120,259,333,0],'during')
        need([row[4]for row in rows]==[6,20,26,0,28,28,20],'overlaps')
        need([row[0]for row in rows]==[900,1250,7000,1250,7000,7000,7000]and
            [row[5]for row in rows]==['cold']*3+['warm','split','warm','warm'],'profile')
    return True
def grow(x,c):return (100001*x+99999)//100000+c
def inc(x):return (1201*x+999)//1000
def signed(x):return 4473933*x+256*268435456<2147483647*268435456
def digits(s,cold,n):
    # Enumerate possible non-available ages, independently price by last launch.
    w={0:s};rows=[s]
    for i in range(1,n+1):
        c=52 if i<=cold else 360
        curr={}
        for cooldown,x in w.items():
            y=grow(x,c)
            u=max(0,cooldown-1);curr[u]=max(curr.get(u,0),y)
            if cooldown==0:curr[11]=inc(y)
        w=curr
        z=rows[max(0,i-12)]
        for j in range(max(1,i-11),i+1):
            z=grow(z,52 if j<=cold else 360)
        v=max(inc(z),grow(rows[-1],c))
        need(max(w.values())==v and v>rows[-1],'calendar')
        rows.append(v)
    return rows
def piece(s,c,n):
    need(n>0,'days')
    h=n%12 or 12
    trace=[];x=s
    for j in [h]+[12]*((n-h)//12):
        for _ in range(j):x=grow(x,c)
        x=inc(x)
        trace.append(x)
    return [s,c,h,trace]
def price(r,goal=TARGET):
    validate(r)
    result=[];limits=[]
    for _,rows in r:
        load=[];caps=[]
        for s,b,q,w,a,key in rows:
            n=goal+a-b-q-w
            cold=n if key=='cold' else 192 if key=='split' else 0
            t=digits(s,1200 if key=='cold' else cold,1200)
            safe=next(j-1 for j,x in enumerate(t)if not signed(x))
            need(n<=safe,'clock')
            load.append(n);caps.append(goal+safe-n)
        result.append(load);limits.append(caps)
    pieces=[];v=[];discount=[]
    for (s,_,_,_,_,key),n in zip(r[0][1],result[0],strict=True):
        items=[piece(s,52 if key=='cold' else 360,n)]
        cold=n if key=='cold' else 0
        if key=='split':
            cold=192
            a=piece(s,52,cold)
            items=[a,piece(a[-1][-1],360,n-cold)]
        y=items[-1][-1][-1]
        seq=digits(s,cold,n)
        need(y==seq[-1]and signed(y),'blocks')
        need(all(t<=n for t in [z[len(v)]for z in result]),'dominates')
        v.append(y);pieces.append(items)
        discount.append([int(2**31-1-256-y*dt),digits(s,0,n)[-1]])
    return dict(rows=result,limits=limits,blocks=pieces,peaks=v,margin=discount)
if __name__=='__main__':
    _=roots();a=ceilings();u=fronts();r=build(u);v=price(r)
    print(u,a,v['rows'],v['limits'],v['peaks'],v['margin'])
~~~~~~

<a id="src-thermal-py"></a>
## thermal.py

[回到本节](README.md)

~~~~~~python
"""Recall exact Player samples from the own original complete input."""
from fuse_meter import *
def shot():
    import proofreads as pr
    g=pr.g
    prior=pr.test()
    need(prior==read(P/'tumbler/films.json'),'replay')
    start=read(g.START)['frame']
    plan=g.join(g.ROW);seq=g.sim.expand(plan)
    def ask(a):return dict(inputs=a,player=True,stop_on_room=False,time=True)
    c,=g.runs([ask(plan)])
    def local(n):return next(i-start for i,k,s in c['events'] if k=='entered'and n==s)
    def date(n):return c['times'][n-1]//170000
    days={k:date(local(k))for k in ('2','3','4','6','6a','6b','9')}
    need(days['6b']-days['6']>=289 and days['6a']-days['6']>=40,'first6b')
    rows=[]
    for k,n in [('4',58),('6a',0),('6b',69)]:
        first=local(k)
        scan=[first]+[i for i in range(first+1,first+110)if date(i)>date(i-1)][:n]
        data=g.runs([dict(ask(g.sim.compress(seq[:j])),rows='last')for j in scan])
        for j,z in zip(scan,data,strict=True):
            need(z['time']==c['times'][j-1]and z['frames'][-1]==c['frames'][j-1],'observed')
            p=z['player'];u,v=p['Speed']
            rows.append([k,j,date(j),*p['Position'],u,v,p['lastLiftSpeed'][0],p['currentLiftSpeed'][0]])
    need(not any(l[-2]or l[-1]for l in rows if l[2]<=days['4']+6 or days['6']<=l[2]<=days['6b']),'no hot')
    events=[l for l in rows if l[-2]or l[-1]]
    n=next(i+1 for i,t in enumerate(c['times'])if t//170000==449)
    ext=['24,L','15','1,R,J'];a=g.sim.compress(seq[:n])
    aa,bb=g.runs([ask(a+ext[:i])for i in (2,3)])
    states=[]
    for y in (aa,bb):
        need(y['stop']=='done'and y['room']=='4','car live')
        p=y['player']
        states.append([y['time']//170000,*p['Position'],*p['Speed'],*p['lastLiftSpeed']])
    need(states[0][3]==0 and states[0][5]>180 and states[1][3]>200,'braking')
    return dict(days=days,samples=rows,hot=events[:1],after=[q for q in events if q[0]=='6b'][:1],
        case4=dict(n=n,ext=ext,states=states))
if __name__=='__main__':
    k=shot();print(k['days'],k['hot'],k['after'],k['case4'])
~~~~~~

<a id="src-verify-fuse-py"></a>
## verify_fuse.py

[回到本节](README.md)

~~~~~~python
from fuse_meter import *
def make(r,v):
    z=(FUSE/'Frame.lean').read_text(encoding='utf8')
    z+='\n'
    for k,items in enumerate(v['blocks']):
        for j,(s,c,h,values)in enumerate(items):
            a=f's{k}p{j}b'
            for i,x in enumerate(values):
                proof=(f'rw [pay,{a}{i-1}Check]; 'if i else '')
                u=str(i-1)+'+1' if i else '0'
                z+=f'theorem {a}{i}Check : pay {s} {c} {h} ({u}) = {x} := by {proof}decide\n'
        s0,c0,h0,p0=items[0]
        if len(items)==1:
            z+=f'''theorem sector{k} {{x : Nat}} (q : Span {s0} {c0} {h0} {len(p0)-1} x) :
    signed x := by
  have t := regular q (by decide)
  rw [s{k}p0b{len(p0)-1}Check] at t
  exact extend t (by unfold signed; decide)
'''
        else:
            need(k==4 and s0==7000 and c0==52 and h0==12 and len(p0)==16 and
                items[1][1:3]==[360,12] and len(items[1][-1])==72,'calendar seam')
            z+='''theorem sector4 {x y : Nat} (p : Span 7000 52 12 15 y) (q : Span y 360 12 71 x) :
    signed x := by
  refine twoPart p q ?_
  rw [s4p0b15Check,s4p1b71Check]; unfold signed; decide
'''
    for m,(tag,rows)in enumerate(r):
        for k,(_,b,c,f,e,_)in enumerate(rows):
            z+=f'''theorem {tag}{k} (t start cam tail n : Nat)
    (a : t ≤ {TARGET}) (l : {b} ≤ start) (d : {c} ≤ cam) (w : {f} ≤ tail)
    (h : n+start+cam+tail ≤ t+{e}) :
    n ≤ {v['rows'][m][k]} ∧ n ≤ {v['rows'][0][k]} := by omega
'''
    z+='\ntheorem widthsCheck :\n    '+' ∧\n    '.join(
        '+'.join(f'{h}+12*{len(b)-1}'for _,_,h,b in columns)+' = '+str(n)
        for columns,n in zip(v['blocks'],v['rows'][0],strict=True))+' := by decide\n'
    return z
def lean(r,v,write):
    z=make(r,v);names=re.findall(r'^theorem (\w+)',z,re.M)
    z+=''.join('#print axioms '+a+'\n'for a in names)+'end Fuse\n'
    t=FUSE/'Fuse.lean'
    if write:t.write_bytes(z.encode())
    need(t.read_bytes()==z.encode(),'source')
    p=subprocess.run([ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-j3','-DwarningAsError=true',t],
        capture_output=True,encoding='utf8',timeout=200)
    ls=p.stdout.strip().splitlines()
    if p.returncode or p.stderr or len(ls)!=len(names):
        d=FUSE/('lean-'+str(time.time_ns())+'.log')
        d.write_text(p.stdout+'\n'+p.stderr,encoding='utf8')
        print(d.name,p.stdout[:900],p.stderr[:190]);raise ValueError('Lean')
    for a,b in zip(names,ls,strict=True):
        need(b.startswith("'Fuse."+a+"' ")and 'sorryAx'not in b and 'ofReduceBool'not in b,a)
        if a.endswith('Check'):need('does not depend on any axioms'in b,a)
    return ls
def tests(r,v):
    hist=[]
    for i,b in enumerate(['profile','past','during','future','overlaps','profile']):
        for h in range(7):
            x=copy.deepcopy(r)
            x[0][1][h][i]=('cold'if x[0][1][h][i]!='cold'else 'warm') if i==5 else x[0][1][h][i]+1
            try:validate(x)
            except ValueError as ex:need(str(ex)==b,'reason')
            else:raise ValueError('mutation accepted')
            hist.append([h,i,str(b)])
    err={}
    for k in [3,4]:
        n=v['rows'][0][k]
        a=digits(r[0][1][k][0],192 if k==4 else 0,n+1)
        need(signed(a[n])and not signed(a[n+1]),'boundary')
        err[str(k)]=[a[n],a[n+1]]
    bad=digits(7000,0,1056)[-1];need(not signed(bad),'warm throughout')
    # Treating 4 as uncharged even after arriving at the first moving object:
    # a hypothetical larger budget would pass, but the forcing time is not covered.
    m=[digits(1250,t,1050)[-1]for t in [0,1050]]
    need(not signed(m[0])and signed(m[1]),'false permission')
    need(v['limits'][0]==[2517,2542,2537,2502,2502,2513,2696],'binding')
    return dict(injections=hist,expires=err,allWarm=bad,allCold=m)
def audit(write=False,films=False):
    dst=FUSE/'certificate.json'
    need(not write or not dst.exists(),'sealed')
    refs=roots();quad=ceilings();enter=fronts()
    r=build(enter);v=price(r)
    test=tests(r,v)
    f=FUSE/'thermal.json'
    if films or write:
        import thermal
        a=thermal.shot()
        if write:f.write_bytes((json.dumps(a,indent=1)+'\n').encode())
        need(a==read(f),'replay')
    shot=read(f)
    need(shot['case4']['states'][1][3]>200 and len(shot['samples'])==130,'hot witness')
    dates=read(P/'tumbler/films.json')
    need(dates['dates']==[0,120,269,407,818,1837,2887]and dates['steps']==[109,132,127,320,788,848],'physical inputs')
    observed=[b-a+e-i for a,b,e,i in zip(dates['dates'],dates['dates'][1:],[6,0,6,0,8,0],[37,37,37,120,259,222])]
    need([w-x for w,x in zip(dates['steps'],observed,strict=True)]==[20,20,20,29,20,20],'direct budget')
    deps=lean(r,v,write)
    files={n:sh(FUSE/n)for n in ['fuse_meter.py','Frame.lean','Fuse.lean','verify_fuse.py','recursion-first.txt','thermal.py','thermal.json']}
    result=dict(parents=refs,files=files,ceiling=quad,first=enter,guard=TARGET,
        accounts=r,data=v,tests=test,official=observed,lean=deps,
        bill=cert('chute7')['bill'],liveGameAdvanced=False)
    b=(json.dumps(result,indent=1,ensure_ascii=False)+'\n').encode()
    if write:dst.write_bytes(b)
    need(dst.read_bytes()==b,'different proof')
    print('Fuse guard',TARGET,'first',observed,'loads',v['rows'][0],'Lean',len(deps),'tests',len(test['injections']),sh(dst))
if __name__=='__main__':audit('--write'in sys.argv,'--films'in sys.argv)
~~~~~~
