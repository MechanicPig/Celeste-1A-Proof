# winch · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Winch.lean](Winch.lean)

- [After.lean](#src-after-lean)
- [corridor.py](#src-corridor-py)
- [fountain.py](#src-fountain-py)
- [inverse5.py](#src-inverse5-py)
- [kick5.py](#src-kick5-py)
- [pin.py](#src-pin-py)
- [prove5.py](#src-prove5-py)
- [sample5.py](#src-sample5-py)
- [shaft5.py](#src-shaft5-py)
- [sweep5.py](#src-sweep5-py)
- [trial.py](#src-trial-py)
- [verify_winch.py](#src-verify-winch-py)

<a id="src-after-lean"></a>
## After.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192
namespace Winch
-- k = 2*phase+stock. Operator 1 buys, 2 requests, 3 does both.
def edges (k : Nat) : List (Nat × Nat) :=
  if k=23 then [(23,0),(0,2)] else
  if k=22 then [(22,0),(23,1),(0,3)] else
  if 10 ≤ k ∧ k%2 = 0 then [(k+2,0),(k+3,1)] else [(k+2,0)]
def settle (x : Nat) := max 903000 (if x ≥ 935500 then max x 936000 else x)
def shoulders (x : Nat) :=
  if x ≥ 970500 then max x 971000 else
  if x ≥ 965500 then max x 966000 else x
def move (t k i x : Nat) :=
  let y := settle x
  if i ≥ 2 then y else
  let slow := y + (if t ≤ 14 then 3084 else 2667)
  shoulders (if k < 20 then
    max (max slow (min 936500 (y+4001))) (y + if k%2=1 ∨ i%2=1 then 2830 else 4001)
    else slow)
def pay (t k i x : Nat) :=
  if i%2=1 then (if x ≥ 935500 then move t k i (min x 936500) else 0)
  else move t k i x
theorem bodyMono {x y : Nat} (a : x ≤ y) (t k i : Nat) :
    move t k i x ≤ move t k i y := by
  have u : settle x ≤ settle y := by unfold settle; split <;> split <;> omega
  have v {m n : Nat} (p : m ≤ n) : shoulders m ≤ shoulders n := by
    unfold shoulders; repeat' first | split | omega
  unfold move; dsimp only
  split
  · exact u
  apply v
  split <;> omega
theorem monotone {x y : Nat} (a : x ≤ y) (t k i : Nat) :
    pay t k i x ≤ pay t k i y := by
  unfold pay
  split
  · split
    · rw [if_pos (by omega)]; exact bodyMono (by omega) t k i
    · exact Nat.zero_le _
  · exact bodyMono a t k i
abbrev Rows := List (List Nat)
def entry (r : Rows) (t k : Nat) := (r.getD t []).getD k 0
def check (r : Rows) := (List.range 37).all fun t => (List.range 24).all fun k =>
  let a := entry r t k
  decide (a < 1018500 ∧ (t=0 ∧ k=23 → 903000 ≤ a) ∧ (2 ≤ t → 899000 ≤ a)) &&
   (if t=36 ∨ a=0 then true else (edges k).all fun e =>
      decide (e.1 < 24 ∧ pay (t+1) k e.2 a ≤ entry r (t+1) e.1))
inductive Visit : Nat → Nat → Nat → Prop where
  | bounced {x} : x ≤ 903000 → Visit 0 23 x
  | reenter {d k x} : 2 ≤ d → k < 24 → x ≤ 899000 → Visit d k x
  | walk {d k j i x y} : Visit d k x → 0 < x → (j,i) ∈ edges k →
      y ≤ pay (d+1) k i x → Visit (d+1) j y
theorem envelope {r : Rows} {t k x : Nat} (ok : check r = true)
    (p : Visit t k x) (u : t ≤ 36) : k < 24 ∧ x ≤ entry r t k ∧ entry r t k < 1018500 := by
  have test (d j : Nat) (a : d ≤ 36) (b : j < 24) :=
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp
      (List.all_eq_true.mp ok d (List.mem_range.mpr (by omega))) j (List.mem_range.mpr b))
  induction p with
  | bounced b =>
    have z := of_decide_eq_true (test 0 23 (by decide) (by decide)).1
    exact ⟨by decide,Nat.le_trans b (z.2.1 ⟨rfl,rfl⟩),z.1⟩
  | @reenter d j x a b e =>
    have z := of_decide_eq_true (test d j u b).1
    exact ⟨b,Nat.le_trans e (z.2.2 a),z.1⟩
  | @walk d k j i x y _ pos h b ih =>
    have z := ih (by omega)
    have s := (test d k (by omega) z.1).2
    rw [if_neg (by omega)] at s
    have m := of_decide_eq_true (List.all_eq_true.mp s (j,i) h)
    exact ⟨m.1,Nat.le_trans b (Nat.le_trans (monotone z.2.1 _ _ _) m.2),
      (of_decide_eq_true (test _ _ u m.1).1).1⟩
end Winch
~~~~~~

<a id="src-corridor-py"></a>
## corridor.py

[回到本节](README.md)

~~~~~~python
"""Two required horizontal cuts in 5 and a superset of the pixels that
might be crossed without horizontal speed. Coordinates in world pixels."""
from shaft5 import *
import physical,rails,portals
from functools import lru_cache
def timing():
    source=physical.anchors();need(source==cert('gantry')['physical']['anchors'],'anchors')
    key=cert('capstan')['physics']['refs']
    for k in ('Spring','Player','Solid','Actor','Level','ZipMover','Platform'):
        need(sh(rails.KB/(k+'.cs'))==cert('portcullis')['source'][k],('physics',k))
    need(sh(rails.KB/'DashBlock.cs')==key['DashBlock'][0],'east brick')
    raw=physical.schedule()
    need(raw==cert('gantry')['physical']['timing'],'legacy samples')
    script=P/'gateway/zipaudit.ps1'
    data=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(script)],capture_output=True,text=True,timeout=25,check=True).stdout)
    dt=Q(cert('switchback')['physics']['dt']);eps=Q(1,64)
    a=[80*Q(p['e'])for p in data if p['s']==2]
    new=[]
    for i,v in enumerate(a):
        prev=a[max(0,i-1)]
        d=min(130,math.ceil((v-prev+2*eps)/dt))if i else 0
        need(lo[i]<=math.ceil(v-eps-Q(1,2)) and hi[i]>=math.floor(v+eps+Q(1,2)) and
             (not i or v-prev>2*eps)and speed[i]>=d,('motion',i))
        new.append([i,lo[i],hi[i],d,speed[i]])
    need(a[0]==0 and a[-1]==80 and len(new)==31 and
         all(hi[i-1]<=lo[i]for i in range(1,31)),'rail shape')
    need(dt+Q(1,2**29)<Q(16667,1000000),'step')
    for v in range(1,291):
        u=Q(portals.f32(v*dt))+Q(1,2**18)
        need(Q(slope(v),1000)>=math.floor(u)+min(Q(1),2*(u-math.floor(u))),'potential')
    waits={}
    for x in ('.16','.20','.25','.50'):
        n=0;t=portals.f32(Q(x))
        while t>0:n+=1;t=portals.f32(t-dt)
        waits[x]=n
    need(list(waits.values())==[10,12,15,30]and 20+30+30>77,'expiry')
    need(160+130-4*14<240 and 160+130-3*14>240,'tail')
    need(185*dt+Q(1,2**18)<Q(3084,1000) and 185-2*14<=160,'post spring')
    need(1124+4==1128 and 1164-4==1160 and 1163+3<1168,'reach')
    return dict(samples=new,timers=waits)
@lru_cache(None)
def map5():
    _,rooms,attrs,F=atlas()
    r=rooms['5'];a=attrs['5']
    need([r[u]for u in ('x','y','width','height','spawns')]==[1024,-1024,320,288,[[1056,-752],[1336,-752]]]
          and not r['triggers'] and a['windPattern']=='None'and not a['space'],'five')
    need([(o['x'],o['y'],o['attrs']['winged'])for o in r['entities'] if o['type']=='strawberry']==[(1056,-992,False)] and
        [(o['x'],o['y'])for o in r['entities']if o['type']=='wire']==[(1248,-808),(1328,-792),(1248,-752)],'decor')
    devices=[(o['type'],o['x'],o['y'],o.get('width'),o.get('height'),o.get('nodes',[]))
       for o in r['entities'] if o['type']not in ('wire','strawberry','lightbeam') and not o['type'].startswith('spikes')]
    need(devices==[('jumpThru',1048,-752,32,None,[]),('zipMover',1128,-760,32,16,[[1128,-840]]),
       ('spring',1320,-896,None,None,[]),('dashBlock',1328,-784,24,32,[]),('jumpThru',1312,-752,24,None,[])],'mechanics')
    return F
@lru_cache(None)
def rock(x,g,h):return bool(box(x-4,-g-h,8,h)&map5())
def corridor(tight):
    free={'step':set(),'up':set(),'down':set()}
    for x in range(1162,1284):
        # The 1st crossing above the beam must stay over it; also allow
        # transfers crossing the split at 1244 from the lower region.
        for g in range(824 if tight and x<1239 else 700,948 if tight else 1051):
            for h in (6,11):
                if rock(x,g,h):continue
                if rock(x+1,g,h)and any(not rock(x+1,g+d,h)for d in range(-4,5)):
                    if not tight or g>=824 or x>=1244:free['step'].add(x)
                for v,k,tag in [(1,5,'up'),(-1,4,'down')]:
                    if rock(x,g+v,h):
                        n=next((j for j in range(1,k+1)if not rock(x+j,g+v,h)),0)
                        left=max(1244 if tight and g<824 else 1167,x)
                        free[tag].update(range(left,x+n))
    # The one-column horizontal correction replaces the blocked pixel
    # of MoveH. It is not additional progress. Discount all three kinds
    # for the cheaper bound used after the early horizon.
    omit=(free['down']|free['up']|(set()if tight else free['step']))&set(range(1167,1284))
    return dict(corrections={k:sorted(t)for k,t in free.items()},omit=sorted(omit),charge=117-len(omit))
def cuts():
    F=map5()
    for x,y,w,h in [(1160,-824,88,8),(1224,-872,8,144),(1224,-728,8,24),
                    (1272,-1024,8,120),(1024,-1024,280,8),(1312,-896,16,8)]:
        need(box(x,y,w,h)<=F,('gate',x,y))
    op=cert('landmarks')['conditionedRoof']['5']
    need(op['upFloorXRanges']==[[1308,1324]]and op['ok'],'door')
    # Pre-movement walls and the low headroom of a possible squish.
    for x in range(1125,1164):
        need(not box(x-4,-806,8,46)&F,('jam',x))
    # See both the fixed roof lip and the high area with no horizontal wall.
    for x in range(1269,1284):
        need(all(rock(x,g,6)for g in range(899,1025)),'tooth')
    ceilings=set();shelf=set()
    for g in range(896,1020):
        for x in range(1284,1341):
            if not rock(x,g,6) and rock(x,g-1,6):shelf.add(g)
            for h in (6,11):
                if rock(x,g,h) and not rock(x,g-1,h) and any(not rock(x+j,g,h) for j in range(-5,6)):
                    ceilings.add(g)
    need(ceilings=={899,966,971} and shelf=={896,936},('spring room',ceilings,shelf))
    need(all(not rock(x,g,11)for x in range(1309,1332)for g in range(896,904)),'spring column')
    east=corridor(True);full=corridor(False)
    need(east['charge']==108 and full['charge']==76,('horizontal',east,full))
    return dict(roof=sorted(ceilings),supports=sorted(shelf),east=east,full=full)
if __name__=='__main__':
    print(cuts()['east']);print(timing()['timers'])
~~~~~~

<a id="src-fountain-py"></a>
## fountain.py

[回到本节](README.md)

~~~~~~python
"""Spring, cold and first-rebuild prices."""
from sweep5 import *
def quota(n,free):
    return max(4001*m+3170*(n-u-m)for u in range(n+1)
               for m in [min(n-u,free+10*u)])
keys=tuple((i,j) for i in range(12)for j in range(2))
def gain(h,v,action,t):
    k,c=v
    fill=action%2
    if fill and h<935500:return 0
    h=min(936500,h)if fill else h
    y=max(h,903000,936000 if h>=935500 else 0)
    if action>=2:return y
    z=y+(3084 if t<=14 else 2667)
    if k<10:z=max(z,min(936500,y+4001),y+(2830 if c or fill else 4001))
    return max(z,966000 if z>=965500 else 0,971000 if z>=970500 else 0)
def choices(v):
    a,c=v
    for b in range(2 if not c and a>=5 else 1):
        yield b,(min(a+1,11),c or b)
        if (c or b)and a==11:yield 2+b,(0,0)
def flight(n=36,reopen=3):
    L={(11,1):903000};f=[]
    for t in range(1,n+1):
        D={}
        if t>=reopen:L={k:max(L.get(k,0),899000)for k in keys}
        f.append([L.get(k,0)for k in keys])
        for v,h in L.items():
            for op,z in choices(v):
                D[z]=max(D.get(z,0),gain(h,v,op,t))
        L=D
    # The certificate also covers a new low passage at the terminal
    # boundary itself, including full stock at clock age zero.
    return f+[[max(899000 if n+1>=reopen else 0,L.get(k,0))for k in keys]]
def cold():
    # Before any vehicle term the 11th height cap is unchanged;
    # on the stationary head, even grant a maximal following tail.
    y=741000
    for _ in range(11):y=max(y,min(y+1000,754000))+3000
    need(y==778000,'old start')
    a=[]
    for n in (40,77):
        z=[[y+quota(n-11,0),0,0]]
        for j in range(12,n+1):
            d=hi[min(30,max(0,j+12-20))]
            z.append([(761+d)*1000+quota(n-j+1,10),j,d])
        a.append(norm(z))
    need(a[0][1][0]<886000 and a[1][1][0]<1019000,'old hot')
    return a
def spring(D,broad=76):
    early=[];later=[];peak=[]
    for j in range(21,78):
        for i in range(1,min(30,j-20)+1):
            for p in range(14):
                t=54-j+1
                if t>0:
                    peak.append([base(i)+1000*credit(j,i,p,t)+4001*t+bonus(i,t),j,i,p])
                for r in range(1,min(77-j+2,max(13,42-j))):
                    if p<13 and span(p,r)<(D if j+r-1<=54 else broad):continue
                    need(p==13 or r>13-p,'reserve')
                    val=base(i)+1000*credit(j,i,p,r)+4001*r+bonus(i,r)
                    if r<=12:
                        if val>=886000:early.append([j+r-1,r,j,i,p,val])
                    else:later.append([val,j,i,p,r])
    first=min(early)
    soonest=min(x[1]for x in early)
    need(first[0]>=51 and soonest>=8 and max(later)[0]<886000,'early spring')
    need(max(peak)[0]<946000,'geometry slab')
    z=flight()
    need(max(map(max,z))<1018500 and max(flight(37)[-1])>=1018500,'spring upper')
    return dict(max54=norm(peak),before13=[first,soonest,len(early)],before41=norm(later),late=z,
                earlyTail=903000+(77-first[0])*4001)
def fresh():
    # Rebuild only. Ignore approach. Let detection succeed on day 1.
    a=[]
    for j in range(1,52):
        for i in range(min(30,max(0,j-8))+1):
            rise=max(hi[min(30,j+12-8,s+13)]-lo[s]for s in range(max(0,i-2),i+1))
            a.append([(766+hi[i]+rise+17)*1000+(52-j)*(5000 if i else 4001),j,i,rise])
    a.append([766000+51*4001+17000,0,0,0])
    need(max(a)[0]<1019000,'spawn date')
    return norm(a)
if __name__=='__main__':
    print(cold(),fresh());z=spring(108);print({k:(max(v[-1])if k=='late'else v)for k,v in z.items()})
~~~~~~

<a id="src-inverse5-py"></a>
## inverse5.py

[回到本节](README.md)

~~~~~~python
"""Reverse deadline audit. Does NOT call the forward reach or width functions.
In the viable H bins, pay the MINIMUM number of hot moves which would be
needed. Reject if even that number precludes the required columns."""
from shaft5 import *
import hashlib
def back(dist=108,limit=77):
    top=1019000;f=4001
    power=[0]*31
    per=[]
    for k,V in enumerate(speed):
        a=[0]
        for s in range(1,limit+1):
            u=max(240,160+V-14*max(0,s-24))
            z=(u//60)*1000+min(1000,(u%60*100+2)//3+1)
            a.append(a[-1]+z-f)
        per.append(a)
    # horizontal schedule, via an independent denominator
    span=[]
    for i in range(limit+13):
        if i>25:span.append(320);continue
        u=max(0,i-12)
        x=Q(325+40*u)
        if i>12:x*=Q(1201,1000)
        if i>24:x*=Q(1201,1000)
        span.append(math.floor(x*Q(16667,1000000))+1)
    tests=[0]*4
    signatures=[];width=[];unpaid=[];sub=0;raw=0
    for j in range(21,limit+1):
        n=1+limit-j
        for i in range(1,1+min(j-20,30)):
            a=per[i]
            direct=761+hi[i]+(0 if hi[i]<35 else 5)
            need(direct*1000+f*n+a[n]<top,'independent bare')
            for p in range(13):
                raw+=1
                # final day, then choose a claimed starting phase
                start=direct
                for s in range(i,-1,-1):
                    if s<i-2 or (p==0 and s!=i):break
                    end=min(30,j+12-p-20,s+13-max(p-1,0),i+n,limit-20)
                    start=max(start,direct+hi[end]-lo[s])
                if 1000*start+f*n+a[n]<top:continue
                sub+=1
                for c in range(1,n+1):
                    if sum(span[p:p+c])<dist:continue
                    need(p+c>13,'follow on arrival')
                    if n+1-c<24:continue
                    for r in range(1+min(n,27)):
                        before=min(c-1,r)
                        u=a[r]-a[before]
                        if 899000+(1+n-c)*f+u<top:
                            continue
                        for mode in ([0] if r<10 else [1,2,3] if r<=17 else [2,3]):
                            tests[mode]+=1
                            # directly sum over individual updates. Keep only
                            # dependence on the number of first-nine hot days.
                            cells=0
                            for d in range(1,c+1):
                                if d>r:cells+=span[p+d-1]
                                elif mode==1:cells+=5
                                elif d>9:cells+=4 if mode==2 else 5
                                else:cells+=span[p+d-1]
                            lost=f if mode==3 else 0
                            cap=min(9,before) if mode!=1 else 0
                            pay=top-1000*start-f*n-u+lost
                            debt=next((d for d in range(cap+1) if a[before-cap+d]>=pay),cap+1)
                            if debt<=cap:
                                width.append([dist+debt-cells,j,i,p,c,r,mode,debt])
                                need(width[-1][0]>0,('reverse',width[-1]))
                            else:
                                unpaid.append([pay-a[before],j,i,p,c,r,mode])
                                need(unpaid[-1][0]>0,'payment')
                            signatures.append([j,i,p,c,r,mode,debt,cap,cells])
    return dict(rows=raw,kept=sub,counters=tests,shortX=[len(width),min(width)],
            shortY=[len(unpaid),min(unpaid)],digest=hashlib.sha256(json.dumps(signatures).encode()).hexdigest())
if __name__=='__main__':print(back())
~~~~~~

<a id="src-kick5-py"></a>
## kick5.py

[回到本节](README.md)

~~~~~~python
"""Postponed upper launch on the 5 elevator. Actor is reset only by
offline replay of the unmodified room-entry snapshot of our finished run."""
from sample5 import *
def candidates(data):
    _,_,state,main,raw=data
    trunk=films.sim.compress(raw[:next(i for i,t in enumerate(main['times']) if t==23*170000)])
    q=[];ids=[]
    for go in range(2,18):
        for t in (42,45,48,51,54):
            for lag in range(1,7):
                s=trunk+[f'{go},R',str(t-go-23),'4,U,X',f'{lag},U','1,L,J']
                q.append(dict(inputs=s,rows='last',player=True,time=True,stop_on_room=False))
                ids.append([go,t,lag])
    results=films.runs([dict(state=wslpath(state))]+[dict(batch=q[i:i+96])for i in range(0,len(q),96)])[1:]
    good=[]
    for meta,a in zip(ids,(k for r in results for k in r['results']),strict=True):
        need(a['ok']and not a.get('warnings'),'lift challenge')
        if a['stop']=='done' and a['player']['Speed'][1]<-240:
            good.append(meta+[a['time']//170000,a['player']['Position'],a['player']['Speed']])
    return dict(trunk=trunk,count=len(ids),hot=len(good),best=min(good,key=lambda v:v[-1][1],default=None),sample=good[:2],digest=sha256(json.dumps(good).encode()).hexdigest())
def follow(data):
    _,_,state,main,raw=data
    # Retain the same door, change four directions, then drop rather
    # than dash back right. Observe a ClimbHop purchased on its left.
    w=films.sim.compress(raw[:7]+['']*4+raw[11:26])+['15,D,X','10,R,U,G']
    experiments=[([str(n)+',R'] if n else [])for n in range(15)]
    experiments+=[['4,U,X',str(i)+',U','1,L,J']for i in range(1,9)]
    items=[dict(inputs=w+q,player=True,rows='last',time=True)for q in experiments]
    _,v=films.runs([dict(state=wslpath(state)),dict(batch=items)])
    hist=[]
    for a in v['results']:
        need(a['ok']and not a.get('warnings')and a['stop']=='done','pointer probe')
        p=a['player']
        hist.append([a['time']//170000,p['Position'],p['Speed'],p['climbHopSolidPosition'],p['moveX']])
    need(hist[0][:4]==[45,[1124,-782],[0,-120],[1128,-786]]and
         [x[-1]for x in hist[1:15]]==12*[0]+[1,1] and hist[12][3]==hist[13][3]==[1128,-832] and
         max(-x[1][1]for x in hist)==797 and all(x[2]==[-170,0]for x in hist[16:]),'carrier trace')
    return dict(base=w,history=hist)
if __name__=='__main__':
    data=rightful.local('5',rightful.chapter())
    print(candidates(data));print(follow(data)['history'][:2])
~~~~~~

<a id="src-pin-py"></a>
## pin.py

[回到本节](README.md)

~~~~~~python
"""Exploratory sensitivity only. Only the full sweep in sweep5 is certified."""
from trial import *
@cache
def dx(t):
 if not t:return 2
 return math.ceil((325+40*max(t-12,0))*1.201**((t-1)//12)*.016667)
@cache
def force(p,n):
 if p>12:return 9999
 return sum(dx(e)for e in range(p,p+n))
def rate(p,c,r):
 # 10..r covered; 1..9 extras available. Maximum costed ambient days before c
 if p==13:return 9999
 a=min(c,9,r) if r>=10 else min(c,r)
 y=min(r,c) if r>=10 else 0
 return force(p,c)-(force(p,y)-force(p,9)-4*(y-9) if y>9 else 0)
def rows(n,j,i,p,D,wig=5):
 t=n-j+1
 b=(761+hi[i]+(wig if 795<=760+hi[i]<=818 else 0))*1000
 post=extra2(i,j,p,t)
 for c in range(1,t+1):
    if n-j+1-c<21:break
    if force(p,c)<D:continue
    u=min(27,t)
    while u and rate(p,c,u)<D:u-=1
    for r in (min(u,c-1),u):
      bound=rate(p,c,r)
      if bound<D:continue
      d=max(0,min(c-1,r)-9)
      fast=min(9,min(c-1,r),max(0,(bound-D)//2))
      if not p:fast=min(8,fast)
      left=min(post,math.ceil((max(0,13-p-c)+2)*4.3)) if p<13 and c<=13-p else 0
      low=b+1000*post+4001*t+heat(i,r)-heat(i,min(c-1,r))+heat(i,d+fast)
      high=899000+left*1000+4001*(t-c+1)+heat(i,r)-heat(i,min(c-1,r))
      yield min(low,high),j,i,p,c,r,t,d,fast,b,post,low,high
def test(n,D,wig=5):
 b=[]
 for j in range(21,min(n-19,50)+1):
    for i in range(1,min(j-20,30)+1):
     for p in range(14):
      x=max(rows(n,j,i,p,D,wig),default=None)
      if x and x[0]>=1019000:b.append(x)
 return b
if __name__=='__main__':
 for n in range(76,80):
    a=test(n,96)
    print(n,len(a),max(a,default=0));print(a[:2])
~~~~~~

<a id="src-prove5-py"></a>
## prove5.py

[回到本节](README.md)

~~~~~~python
"""Kernel ledger of the entire post-spring vertical relaxation."""
from fountain import *
def source():
    base=(U/'After.lean').read_text(encoding='utf-8')
    data=',\n  '.join(json.dumps(r,separators=(',',':')) for r in flight())
    body=[base,'namespace Winch','def table5 : Rows := [\n  '+data+']']
    names=['bodyMono','monotone','envelope']
    def proof(k,s):
        body.append('theorem '+k+' '+s);names.append(k)
    proof('tested',': check table5 = true := by decide')
    proof('lastSpring','''{t k x : Nat} (p : Visit t k x) (h : 1018500 ≤ x) : 37 ≤ t := by
  by_cases b : t ≤ 36
  · have z := envelope tested p b
    exact False.elim (Nat.not_le_of_lt z.2.2 (Nat.le_trans h z.2.1))
  · omega''')
    proof('inTime','''{t k x q : Nat} (p : Visit t k x) (h : 1018500 ≤ x) (e : 41 ≤ q) : 78 ≤ q+t := by
  have := lastSpring p h; omega''')
    proof('orders','''(b x y d c : Nat) (h : 108 ≤ x+y) (m : x+b ≤ c) (g : y ≤ d) :
    b ≤ c+d-108 := by omega''')
    proof('concurrent','''(v x y a b : Nat) (m : v ≤ x+a) (g : v ≤ y+b)
    (h : min (x+a) (y+b) ≤ 1018694) : v < 1019000 := by omega''')
    proof('springQuota','''(L n q : Nat) (h : L ≤ 66) (a : n ≤ 10*q) (c : n+q ≤ L) :
    778000 + 4001*n + 3170*(L-q-n) < 1019000 := by omega''')
    proof('prefixBill','''(a b n : Nat) (h : 197 ≤ a) (c : 78+40 ≤ b ∨ 28-2+52+40 ≤ b ∨ 120 ≤ b)
    (p : 95+104+a+102+b ≤ n) : 616 ≤ n := by omega''')
    proof('wholeBill','''(east west : Nat)
    (e : 616+614+157+487 ≤ east) (w : 616+614+159+608 ≤ west) :
    1874 ≤ min east west ∧ 1997 ≤ west ∧ 31858 ≤ 17*min east west ∧ 33949 ≤ 17*west := by omega''')
    body+=['#print axioms '+k for k in names]+['end Winch','']
    return '\n'.join(body),names
def run(write=False):
    src,names=source()
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    with tempfile.TemporaryDirectory(dir=U)as d:
        tmp=Path(d)/'Winch.lean';tmp.write_bytes(src.encode())
        x=subprocess.run([exe,'-DwarningAsError=true',tmp],text=True,encoding='utf-8',capture_output=True,timeout=158)
    if x.returncode or x.stderr:print(x.stdout[:980],x.stderr[:355],flush=True)
    lines=x.stdout.splitlines()
    need(not x.returncode and not x.stderr and len(names)==len(lines)and
         all(s.startswith("'Winch."+t+"'")for t,s in zip(names,lines))and
         not any(s in x.stdout for s in ('sorryAx','ofReduceBool')),'kernel')
    path=U/'Winch.lean'
    if write:path.write_bytes(src.encode())
    need(path.read_bytes()==src.encode(),'proof differs')
    return lines
if __name__=='__main__':print(len(run('--write'in sys.argv)))
~~~~~~

<a id="src-sample5-py"></a>
## sample5.py

[回到本节](README.md)

~~~~~~python
"""Compare to the prior 2887 film and local challenges. No lower-bound
condition is inferred from a movie."""
from fountain import *
from run_reed import wslpath
import rightful
films=rightful.films
def endpoints(data):
    meta,initial,state,main,raw=data
    need(meta['fee']==121 and meta['start']==657 and list(meta['motors'].values())==[31],'trunk clock')
    paid={t//170000:i for i,t in enumerate(main['times'])}
    starts={}
    for i,t in enumerate(main['times']):starts.setdefault(t//170000,i)
    need(list(starts)==list(range(1,122)) and
         all(i==0 or main['times'][i-1]<170000*t for t,i in starts.items()),'first physical read')
    need(list(paid)==list(range(1,122)),'ledger')
    req=[];ids=[]
    for t,i in starts.items():
        branches=['','L','R','D','R,G','L,G','J,K','R,J,K','L,J,K','R,G,J,K','L,G,J,K','L,U,X','U,X','U,R,Z','L,D,X,J','R,D,Z','R,Z,J']
        for j,e in enumerate(dict.fromkeys([raw[i]]+branches)):
            req.append(dict(inputs=films.sim.compress(raw[:i]+[e]),rows='last',player=True,time=True,stop_on_room=False))
            ids.append((t,j,i))
    # Pure up from the lift, then issue WB challenges from either side.
    for t in range(42,59):
        for gap in range(1,12):
            for direction in ('R','L'):
                for z in ('X','Z'):
                    req.append(dict(inputs=films.sim.compress(raw[:starts[t]])+
                                    [f'4,U,{z}',f'{gap},U',f'1,{direction},J,K'],
                                  rows='last',player=True,time=True,stop_on_room=False))
                    ids.append((t,-1,gap))
    replies=films.runs([dict(state=wslpath(state))]+[dict(batch=req[i:i+96])for i in range(0,len(req),96)])[1:]
    tape=[initial];table=[];skips=0;ch=[];attempts=0
    for (t,j,i),a in zip(ids,(v for b in replies for v in b['results']),strict=True):
        need(a['ok'] and not a.get('warnings'),('sample',t,j))
        if j<0:
            attempts+=1
            if a['stop']=='done'and not a['transitioning']:
                q=a['player']
                if q['Speed'][1]<-240:
                    ch.append([t,i,a['time']//170000,q['Position'],q['Speed']])
            continue
        if not j:need(a['frames'][-1]==main['frames'][i]and a['time']==t*170000,'prefix state')
        if a['transitioning'] or a['stop']=='death':skips+=1;continue
        q=a['player']
        if not j:
            need(len(tape)==t,'visit clock')
            tape.append(q)
        table.append((t,j,q))
    return tape,table,ch,attempts,skips
def measure(data):
    tape,table,ch,n,skips=endpoints(data)
    need(len(tape)==121,'count')
    sp=[i for i,x in enumerate(tape) if x['Speed'][1]==-185 and x['varJumpTimer']==.2]
    need(len(sp)==1,'bounce')
    t0=sp[0];x0=tape[t0]
    x=next(i for i,p in enumerate(tape) if p['Position'][0]>=1284)
    needles=[];pts=0;code=0
    def key(o):
        return min(11,12-round(60*max(o['dashCooldownTimer'],0))),o['Dashes']
    def alt(o):return 1000*(-o['Position'][1]-o['movementCounter'][1])
    for t,j,q in table:
        if q['Speed'][1]<-240:
            needles.append([t,q['Position'],q['Speed']])
        if not t0<t<=t0+36:continue
        v=key(tape[t-1]);last=math.ceil(alt(tape[t-1]))
        w=key(q)
        transitions=[gain(last,v,op,t-t0) for op,z in choices(v) if z==w]
        need(transitions and alt(q)<=max(transitions),('sample edge',t,j,v,w,last,alt(q),transitions))
        need(alt(q)<=flight()[t-t0][keys.index(w)],('coverage',t,w,q['Position']))
        pts+=1;code+=int(q['StateMachine.State']==2)
    def pack(v):return [len(v),v[:2],sha256(json.dumps(v).encode()).hexdigest()]
    return dict(film=data[0],cross=[x,tape[x]['Position']],trigger=[t0,x0['Position'],alt(x0)],
             all=len(table),removed=skips,edges=pts,dash=code,singleHot=pack(needles),experiments=n,burst=pack(ch))
if __name__=='__main__':
    a=measure(rightful.local('5',rightful.chapter()))
    print({k:v for k,v in a.items()if k!='film'})
~~~~~~

<a id="src-shaft5-py"></a>
## shaft5.py

[回到本节](README.md)

~~~~~~python
from pathlib import Path
import sys,functools
U=Path(__file__).resolve().parent
sys.path.insert(0,str(U.parent/'capstan'))
from caproot import *
# Impulses and phases
from fractions import Fraction as Q
lo,hi=cert('baton')['rails']['phases']['80']
def easing():
    a=cert('gantry')['physical']['timing']['samples']
    return [0]+[min(130,math.ceil(x[-2]*80/136+1))for x in a[1:]]
speed=easing()
def slope(v):
    # H increment in thousandths per vertical move
    if v<=0:return 0
    n=v//60
    return n*1000+min(1000,math.ceil(100*(v-n*60)/3)+1)
def lift(i,d): # price for the read d (1 at last contact)
    return slope(max(160,160+speed[i]-max(0,d-24)*14))
def extra(i,j,d):
    early=max(0,i-2)
    t=min(30,i+d,max(0,j+min(d-1,12)-20))
    return max(hi[min(t,s+13)]-lo[s]for s in range(early,i+1))
def curve(j,i,n,tow):
    # as in loans, but exact natural lift and quotas
    h=(766+hi[i])*1000
    v=[0]+[max(4001,lift(i,d))for d in range(1,n-j+2)]
    q=[]
    for d in range(1,n-j+2):
        b=extra(i,j,d)*1000 if tow else 0
        y=h+sum(v[:d+1])+b
        q.append(y)
    return q
def prices(n,tow):
    vals=[0]*(n+1)
    for j in range(13,n+1):
        for i in range(min(30,max(0,j-20))+1):
            for t,h in enumerate(curve(j,i,n,tow),j):vals[t]=max(vals[t],h)
    return vals
if __name__=='__main__':
    print(speed)
    a=prices(91,True);b=prices(91,False)
    for t in range(30,91,2):
        print(t,a[t],b[t])
~~~~~~

<a id="src-sweep5-py"></a>
## sweep5.py

[回到本节](README.md)

~~~~~~python
"""Enumerate last direct contact, live hop time, and three envelopes
for strong impulses; integer units = .001 of a pixel."""
from shaft5 import *
from functools import lru_cache
from hashlib import sha256
cache=lru_cache(None)
def norm(rows):
    a=sorted(rows,reverse=True)
    return [len(a),a[0],sha256(json.dumps(a,separators=(',',':')).encode()).hexdigest()]
@cache
def bonus(i,u):
    # A hot read has more than 240 of vertical speed. Give the u
    # earliest (strongest) excesses when only a count is known.
    return sum(max(0,slope(160+speed[i]-max(0,r-24)*14)-4001)for r in range(1,u+1))
@cache
def credit(j,i,p,r):
    if p==13:return 0
    t=min(30,i+r,max(0,j+min(r-1,12-p)-20))
    return max(hi[min(t,s+min(13,14-p))]-lo[s]for s in range(max(0,i-(2 if p else 0)),i+1))
def base(i):return (761+hi[i]+(5 if hi[i]>=35 else 0))*1000
@cache
def dx(t):
    if not t:return 6
    if t>25:return 320
    x=(325+40*max(t-12,0))*Q(1201,1000)**((t-1)//12)
    return math.ceil(x*Q(16667,1000000)+Q(1,100000))
@cache
def span(p,n):return sum(dx(k)for k in range(p,p+n))
@cache
def arms(c,r,p,D):
    # Store the costed prefix count, Y debt, and marker type
    out=[];a=min(c-1,r)
    # old WB (before j); or a jumper born at r<=9, in which case
    # count only the lost columns and do not assume a long impulse.
    if r<10:
        h=min(a,max(0,span(p,c)-D))
        out.append((h,0,0))
    else:
        y=min(c,r)
        if r<=17 and y*5+span(p,c)-span(p,y)>=D:
            out.append((a,0,1))
        for v,loss,kind in ((4,0,2),(5,4001,3)):
            x=span(p,c)
            if y>9:x-=span(p,y)-span(p,9)-v*(y-9)
            if x<D:continue
            extra=min(a,9)
            h=min(extra,x-D)
            out.append((a-extra+h,loss,kind))
    return tuple(out)
def test(n=77,D=108):
    # i>=1, no spring after j, live or renewed pointer.
    keys=[];bare=[];late=[];col={};entries=0;live=0
    for j in range(21,n+1):
        t=n-j+1
        for i in range(1,min(j-20,30)+1):
            b=base(i)
            bare.append([b+4001*t+bonus(i,t),j,i])
            for p in range(13):
                B=b+1000*credit(j,i,p,t)
                price=B+4001*t+bonus(i,t)
                entries+=1
                if price<1019000:
                    late.append([price,j,i,p]);continue
                live+=1
                # c is a first east threshold within the suffix.
                for c in range(1,t+1):
                    if span(p,c)<D: continue
                    need(c>13-p,('live pointer',p,c))
                    # even give five per body when the deadline is near
                    if (t-c+1)*5+899<1019:continue
                    for r in range(min(27,t)+1):
                        right=bonus(i,r)-bonus(i,min(c-1,r))
                        gate=899000+(t-c+1)*4001+right
                        for a,loss,mode in arms(c,r,p,D):
                            total=B+t*4001+right+bonus(i,a)-loss
                            keys.append([min(gate,total),j,i,p,c,r,mode,a,total,gate])
                            col[mode]=max(col.get(mode,0),min(gate,total))
    return dict(records=entries,live=live,late=norm(late),unattached=norm(bare),hot=norm(keys),
                groups={str(k):x for k,x in sorted(col.items())})
if __name__=='__main__':
    for n in (76,77,78):
        for d in (107,108):
            w=test(n,d);print(n,d,w['hot'][:2],w['groups'],flush=True)
~~~~~~

<a id="src-trial-py"></a>
## trial.py

[回到本节](README.md)

~~~~~~python
"""Exploratory relaxation, not part of the evidence. Use sweep5.py instead.
Before repair width() dropped the most expensive possible steps. The failure
and an order check are retained in TESTS.md and verify_winch.py."""
from shaft5 import *
cache=functools.lru_cache(None)
# UPPER Y experimental
@cache
def day(i,r):
 v=160+speed[i]-max(0,r-24)*14
 return max(4001,slope(v))
@cache
def heat(i,r):
 return sum(day(i,v)-4001 for v in range(1,r+1))
@cache
def fees(n,a):
 return max(4001*min(a+10*k,n-k)+3170*max(0,n-k-a-10*k) for k in range(n+1))
def extra2(i,j,p,d):
 if p>12:return 0
 t=min(30,i+d,max(0,j+min(d-1,12-p)-20))
 return max(hi[min(t,s+13-(max(1,p)-1))]-lo[s] for s in range(max(0,i-2 if p else i),i+1))
def allowed(i,j,p,m):
 if not m:return 0
 return extra2(i,j,p,m)
@cache
def vx(t):
 if t<=0:return 2
 g=325
 for k in range(13,t+1):
  g+=40
  if k%12==1:g=math.ceil(g*1.201)
 return max(6,math.ceil(g*.016667))
@cache
def width(c,p,hot):
 # hot count is in days 1 to c INCLUSIVE
 a=sorted(vx(t) for t in range(p,p+c))
 return sum(a[hot:])+4*hot
def report(end=78,D=95,wig=5):
 a=[]
 for j in range(13,end+1):
  n=end-j+1
  for i in range(max(0,min(30,j-20))+1):
   for p in range(0,14):
    post=extra2(i,j,p,n)
    H0=(761+hi[i]+(wig if 795<=760+hi[i]<=818 else 0))*1000
    # Total possible height, all hot days counted, no spring
    upper=H0+post*1000+4001*n+heat(i,n)
    if upper+17000<1019000:continue
    # read of crossing
    for c in range(1,n+1):
     z=n-c
     if 899000+4001*(z+1)+heat(i,n)-heat(i,c-1)+17000<1019000:break
     if p<13 and width(c,p,0)<D:continue
     rem=post-max(0,lo[min(30,i)]-hi[i])
     hot=min(c-1,28)
     if p<13:
      while hot>0 and width(c,p,hot)<D:hot-=1
     peak=H0+post*1000+4001*n+heat(i,hot)+heat(i,n)-heat(i,c-1)
     after=max(0,13-p-c)
     left=min(post,math.ceil((after+2)*4.3)) if after>0 else 0
     mx=min(peak,899000+left*1000+4001*(z+1)+heat(i,n)-heat(i,c-1))
     # spring t >=c. all post only for t<13.
     spring=min(peak+17000,903000+left*1000+(fees(z,0) if c>10 else 4001*z+heat(i,n)-heat(i,c)))
     if max(mx,spring)>=1019000:
      a.append((max(mx,spring),j,i,p,c,j+c-1,H0,post,hot,mx,spring))
      break
 return a
if __name__=='__main__':
 for n in (75,76,77,78,79,80):
  a=report(n)
  print(n,len(a),max(a,default=None))
  if a:print('no spring',max(a,key=lambda v:v[-2]),'range',[(min(q[i]for q in a),max(q[i]for q in a)) for i in (1,3,5)])
~~~~~~

<a id="src-verify-winch-py"></a>
## verify_winch.py

[回到本节](README.md)

~~~~~~python
"""Regenerate and compare against the pinned fifth-room proof."""
from shaft5 import *
import argparse,copy
import corridor,fountain,sweep5,inverse5,prove5,sample5,kick5,turns,rightful
for q in corridor,fountain,sweep5,inverse5,prove5,sample5,kick5:
    need(Path(q.__file__).resolve().parent==U,('shadow',q.__file__))
for q in turns,rightful:
    need(Path(q.__file__).resolve().parent==P/'capstan','capstan modules')
def parents():
    links=dict(**cert('capstan')['parents'],capstan=sh(P/'capstan/certificate.json'))
    for k,h in links.items():need(sh(P/k/'certificate.json')==h,('proof',k))
    for k,v in [('capstan','files'),('gantry','files'),('runnel','files'),('abutment','files'),('baton','code')]:
        for f,h in cert(k)[v].items():need(sh(P/k/f)==h,('ancestor',k,f))
    a=cert('abutment')['opening']
    need([a[k][0]for k in ('5A','5W','padA','padW')]==[12,12,13,13],'handoff')
    need(cert('baton')['bill']['firstSix'][-1]==['5',51,89,117,120,89],'circuits')
    return links
def local(s,y,z,u):
    need(y['late'][1][0]<1019000 and y['unattached'][1][0]<1019000 and
         y['hot'][1][0]<1019000 and
         [y['records'],y['live'],y['hot'][0]]==[16575,160,16449],'elevator')
    need(z['kept']==y['live'] and z['rows']==y['records']and
         z['shortX'][1][0]>0 and z['shortY'][1][0]>0 and
         sum(z['counters'])==z['shortX'][0]+z['shortY'][0]==5144,'inverse')
    need([s['earlyTail'],max(map(max,s['late']))]==[1003025,1018183]
         and s['late'][-1][1]>=899000,'last read')
    need(u[1][0]==1016000 and cert('abutment')['five']['body']==72,'new start')
    return [77+1+40,28-2+52+40,120]
def bill(terms):
    r=cert('runnel')['bill'];q=cert('capstan')['bill']
    need(r['prices']==[95,104,105,91,102,112]and r['extra']==1 and
         sum(r['prices'])+r['extra']==q['first6']==610 and q['mid']==614,'early link')
    first=sum(r['prices'][:-1])+r['extra']+min(terms)
    p=first+q['mid'];f=[p+x for x in q['segment']]
    E,W=[t+s for t,s in zip(f,q['tail'],strict=True)]
    need([terms,first,p,f,E,W]==[[118,118,120],616,1230,[1387,1389],1874,1997],'fees')
    return dict(terms=terms,first6=first,after6a=q['after6a'],mid=q['mid'],first9=p,fork=f,tail=q['tail'],
            segment=q['segment'],after9=q['after9'],lower=E,west=W,ms=17*E,westMs=17*W,
            upper=2887,gap=2887-E,optimal=False)
def adversaries(s,y,z,u,b):
    bad={}
    def trap(k,t,f):
        try:f()
        except ValueError as e:
            need(t in str(e),('unexpected rejection',k,e))
            bad[k]=str(e)[:112];return
        raise ValueError('accepted '+k)
    trap('lost pixel','reverse',lambda:inverse5.back(107,77))
    trap('extra day','reverse',lambda:inverse5.back(108,78))
    c=copy.deepcopy(s);c['late'][-1][1]=0
    trap('final recharge','last read',lambda:local(c,y,z,u))
    c=copy.deepcopy(z);c['shortX'][1][0]=0
    trap('equal x','inverse',lambda:local(s,y,c,u))
    a=sweep5.test(77,107)
    trap('forward 107','elevator',lambda:local(s,a,z,u))
    v=sweep5.test(78,108)
    trap('forward 78','elevator',lambda:local(s,v,z,u))
    trap('discount','fees',lambda:bill([118,117,120]))
    k=copy.deepcopy(b);k['west']=2193
    trap('out of range','ordinary',lambda:turns.signatures(k))
    # Much too early westward recrossing. Earlier envelopes must NOT
    # silently be treated as holding with this modification.
    high=max(fountain.flight(reopen=2)[-1])
    need(high==1019775,'reentry challenge')
    return dict(rejections=bad,loose=high,shorter=a['hot'][1],longer=v['hot'][1])
def verify(write=False):
    links=parents();geom=corridor.cuts();clocks=corridor.timing()
    D=geom['east']['charge']
    s=fountain.spring(D,geom['full']['charge'])
    cold=fountain.cold();u=fountain.fresh()
    y=sweep5.test(77,D);z=inverse5.back(D,77)
    b=bill(local(s,y,z,u));safe=turns.signatures(b)
    bad=adversaries(s,y,z,u,b)
    print('cross',D,y['hot'][1][0],z['shortX'][1][0],b['lower'],b['west'],flush=True)
    logic=prove5.run(write)
    data=rightful.local('5',rightful.chapter())
    a=sample5.measure(data);h=kick5.candidates(data);i=kick5.follow(data)
    need(a['film']['src'][:3]==cert('capstan')['comparisons'][0]['src'][:3]and
         [a[k]for k in ('edges','dash','experiments')]==[638,231,748]and a['trigger'][0]==83
         and a['cross']==[79,[1285,-898]] and a['burst'][0]==0,'film')
    need(h['hot']==125 and h['best']==[7,42,5,48,[1149,-806],[-170,-290]],'WB')
    files='shaft5.py corridor.py sweep5.py inverse5.py fountain.py After.lean Winch.lean prove5.py sample5.py kick5.py verify_winch.py'.split()
    return dict(files={n:sh(U/n)for n in files},parents=links,logic=logic,geometry=geom,clocks=clocks,
         cold=cold,reset=u,spring=s,enumeration=y,inverse=z,adverse=bad,bill=b,safety=safe,
         physical=[a,h,i],advancedGame=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    t=p.parse_args();v=verify(t.write)
    x=(json.dumps(v,ensure_ascii=False,indent=1)+'\n').encode()
    path=U/'certificate.json'
    if t.write:path.write_bytes(x)
    need(path.read_bytes()==x,'certificate mismatch')
    print('verified',v['bill']['ms'],v['bill']['westMs'],len(v['logic']),len(v['adverse']['rejections']))
~~~~~~
