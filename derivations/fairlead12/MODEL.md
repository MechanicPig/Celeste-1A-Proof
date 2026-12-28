# fairlead12 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Fairlead.lean](Fairlead.lean)

- [checksFA.py](#src-checksfa-py)
- [fair.py](#src-fair-py)
- [fan.py](#src-fan-py)
- [flap.py](#src-flap-py)
- [Pay.lean](#src-pay-lean)
- [portals.py](#src-portals-py)
- [renew.py](#src-renew-py)
- [verify_fairlead.py](#src-verify-fairlead-py)

<a id="src-checksfa-py"></a>
## checksFA.py

[回到本节](README.md)

~~~~~~python
"""A positive plate trace and a real out-and-back trace. Never read
subpixel frame logs as the feet of the collider. No game actions."""
from portals import *
def samplesFA():
    p,q=startFA(B),startFA(C)
    proof=read(qbase.QT/'z.json')
    need(len(proof['frames'])==3106 and proof['frames'][0][0]==915,'start offset')
    need(q[:len(p)]==p and [len(p),len(q)]==[2676,2863],'local indices')
    films=[['1,L,G,K',str(i-1)]for i in range(2,10)]+[['1,K','7'],['1,L,G,K','8,G','30,D,G']]
    bounce=['9,R,U,Y','3,L,G,J','3,L','18,L,G','86,L,D','1,R,Z,J','80,R']
    tests=runFA([p+w for w in films]+[q+bounce])
    for z,s in zip(tests,[p]*len(films)+[q],strict=True):
        n=len(s)
        need(z['frames'][:n]==proof['frames'][:n] and z['times'][:n]==proof['times'][:n],'continuity')
    raw=[]
    for w,t in zip(films,tests[:-1],strict=True):
        a=t['player'];s=t['frames'][-1];t0=t['times'][-1]//170000
        r=a['Position'];v=a['movementCounter']
        need(r[1]==round(s[2])and abs(r[1]+v[1]-s[2])<.0003,'true position')
        need(t['room']==B and s[0]==3590+t0-2484,'steady')
        raw.append([t0,r,v,a['Speed'],s])
    need(raw[4][0]==2490 and raw[4][1]==[3436,-2696]and raw[4][-1][2]==-2695.75 and
         raw[4][-1][-1]==0 and raw[4][3][1]<0 and all(r[1][1]<=-2696 for r in raw[4:]),'collision versus display')
    turn=tests[-1]
    events=turn['events'][-5:]
    need(events==[[3777,'entered',C],[3856,'room',B],[3896,'entered',B],[3901,'room',C],[3941,'entered',C]],'delivered return')
    # Tracked ids are reused. Each item is an explicit *world* frame,x,y.
    solid={f:[x,y]for f,x,y in turn['tracked']['Celeste.ZipMover@12a#1']}
    key=[3777,3810,3856,3902,3941]
    positions=[solid[i]for i in key]
    need(positions==[[3840,-2816],[3841,-2816],[3896,-2816],[3840,-2816],[3840,-2816]],'new actor')
    picked=set([f for f,k,r in events]+key)
    body=[[n//170000,*v,solid.get(v[0])]for v,n in zip(turn['frames'],turn['times'],strict=True)if v[0]in picked]
    need(body[0][2:4]==[3828,-2758]and body[-1][2:4]==[3828,-2720]and body[0][4]!=body[-1][4],'poses')
    return dict(inputs=films,plate=raw,roundtrip=bounce,events=events,body=body,off=914,
                lengths=[len(p),len(q)],seed=sh(qbase.g.START))
if __name__=='__main__':
    s=samplesFA();print(s['plate'][4]);print(s['body'])
~~~~~~

<a id="src-fair-py"></a>
## fair.py

[回到本节](README.md)

~~~~~~python
"""Re-entry can be paid by another copy of an already checked receiving
class. Not a restart of the bill, and not an import of a simulated state."""
from pathlib import Path
import sys,json,collections,inspect
from fractions import Fraction as F
FA=Path(__file__).resolve().parent
sys.path.insert(0,str(FA.parent/'needle12a'))
import nbase
from nbase import *
from nclock import freshN
TFA=FA/'trial';CFA=FA/'checks'
KNOT='d57cefe7ab5ab195469bc36be529d61611ad51d42597a01cf8e0ccd9a6db5c4c'
def oldFA():
    need(sh(P/'knot9/certificate.json')==KNOT,'synchronized')
    d=cert('knot9')
    need(d['bill']['lower']==2630 and d['bill']['west']==2675 and d['bill']['after9']==[936,981],'predecessor')
    return d
def sourcesFA():
    d=oldFA()
    paths=d['parents']
    need(all(sh(P/k/'certificate.json')==h for k,h in paths.items()),'old')
    for t in ('cleft12','needle12a','knot9'):
        for rel,h in cert(t)['files'].items():need(sh(P/t/rel)==h,'payer '+t+'/'+rel)
    for k in ['lock12','arc12a','sluice12','gantry12a','terrace12','keystone12','isthmus','abutment','sieve','flintlock']:
        h=sh(P/k/'certificate.json');need(paths.get(k,h)==h,'rate '+k);paths[k]=h
    paths['knot9']=KNOT
    return paths
def runFA(jobs):
    return qbase.g.runs([dict(inputs=x,time=True,player=True,stop_on_room=False,track=['ZipMover','FallingBlock'])for x in jobs])
def startFA(room):
    g=qbase.g
    proof=read(qbase.QT/'z.json')
    index=next(f for f,k,v in proof['events'] if v==room and k=='entered')
    text=['1'+(','+w if w else '')for w in g.sim.expand(g.join(g.ROW))]
    absolute=index
    index=index+1-proof['frames'][0][0]
    need(proof['frames'][index-1][0]==absolute and 0<index<len(text),'world frame ≠ local time')
    return text[:index]
~~~~~~

<a id="src-fan-py"></a>
## fan.py

[回到本节](README.md)

~~~~~~python
"""All ordinary histories from the first upper chamber B to the first
terminal chamber D. Graph-closing lemma with an explicit return language."""
from renew import *
from itertools import product
def componentFA():
    # Only after paying for ordinary upward transfer, i.e. prior-flight
    # histories are not allowed to use this operator.
    prev=oldFA()
    g=cert('bubblegate')['cut']['adj']
    # A free transfer to the start does not skip the rest of the chapter.
    label={'1':0}
    for _ in range(len(g)):
        for x,t in list(label.items()):
            if x==D:continue
            for y in g[x]:
                q=t+int(y!='1')
                if q<label.get(y,10**6):label[y]=q
    need(label[D]==19 and all(label[y]<=label[x]+(y!='1')for x in label if x!=D for y in g[x]),'rewind')
    high={B,C,Z,D}
    sub={x:sorted(y for y in g[x]if y in high) for x in (B,C,Z)}
    need(sub=={B:[C,Z],C:[B,D],Z:[B]},'pockets')
    gone=sorted([x,y]for x in sub for y in g[x]if y not in high and y!='1')
    cuts=collections.Counter(x for x,y in gone)
    # The first possible Z-cassette after the first B would require a
    # return to 1 before Z. Until that date the ordinary test applies.
    charged=prev['bill']['first9']+min(413+179,413+37+111+102+37,511+179)+label[D]*37
    need(charged==2989 and charged>2886,'clock gate')
    sterile=[]
    for index,(room,fork,phase,mask)in enumerate(prev['product']['automaton']['states']):
        if room==D and mask&4 and not mask&24:sterile.append(index)
    need(len(sterile)==16,'pre-flight filter')
    return dict(drop=gone,counts=dict(cuts),graph=sub,reset=dict(sorted(label.items())),ifLate=charged,labels=sterile)
def wordFA():
    ref=cert('needle12a')['loops'];c=componentFA()
    atlas=ref['doors']
    need(len(atlas)==110 and sum(v is None for _,v,_ in atlas)==20,'old list')
    tags=priorFA()['categories']
    cost=[]
    by={}
    for moves in [4,6,8]:
        for path in product([C,Z],repeat=moves//2-1):
            w=[B]
            for k in path:w.extend((k,B))
            w.extend((C,D))
            need(all(y in c['graph'][x]for x,y in zip(w,w[1:])),'walk')
            if moves==4:
                if path[0]==C:n=min(v for k,v in tags.items()if k!='shutter')
                else:n=tags['shutter']
            else:
                # six ordinary cameras are already covered in the
                # previous audit. Eight only use the independent tariff.
                n=(240 if moves==6 else moves*37)+(112 if path[0]==C else 82)+26
            need(n>=337,'four/six/eight')
            by[tuple(w)]=n
    removed=collections.Counter()
    for w,v,_ in atlas:
        edges=[list(t) for t in zip(w,w[1:]) if list(t)in c['drop']]
        key=tuple(w)
        if edges:
            need(key not in by,'disjoint')
            removed['outside'if v is None else 'withdrawn']+=1
            cost.append([w,None,edges[0],v])
        else:
            n=by.pop(key)
            need(n>=v,'no weakening')
            cost.append([w,n,None,v])
    need(not by and removed=={'outside':20,'withdrawn':76},'complete')
    need(9*37+26>=337 and 19*37>=337,'everything else')
    active=min(v for _,v,_,_ in cost if v is not None)
    return dict(cost=active,skipped=dict(removed),doors=cost,long=9*37+26)
def circuitFA():
    knot=oldFA()
    rates=wordFA()
    birth=birthFA()
    b=cert('needle12a')['loops']
    prices=[b['straight'],112+birth['absolute']+80,rates['cost']]
    need(prices==[297,323,337]and b['cost']==297 and b['rebuild']==302,'margin')
    def value(i,j=0):
        # i=uniform improvement of the (three) direct unreset windows;
        # j=improvement of L alone for the independent local-reset arm.
        return min(297+i,323+j,337)
    sensitivity=[[i,value(i)-297,value(i,i)-297]for i in range(55)]
    need(all(t==[i,min(i,26),min(i,40)]for i,t in enumerate(sensitivity)),'capacity')
    # Public clock is unchanged. No upper bound has been played.
    x=read(ROOT/'fork1/race_resume/result.json')
    need(knot['recorded']==sh(ROOT/'fork1/race_resume/result.json')and x['paid_game_ticks']==2887 and
        all(x[s]for s in ['valid','completed','recorded_from_start']),'record')
    return dict(before=b['cost'],loops=rates,reset=birth,ceilings=prices,sensitivity=sensitivity,
       **{k:knot[k]for k in ['bill','official','arms','recorded','joint']},gameAdvanced=False)
if __name__=='__main__':
    print(componentFA()['drop'])
    print(circuitFA()['ceilings'])
~~~~~~

<a id="src-flap-py"></a>
## flap.py

[回到本节](README.md)

~~~~~~python
"""The first upward arrival starts BELOW the semi-solid, so the existence
of its tiles is not a cut. Prove a seven-update forced prefix first."""
from fair import *
import struct
from itertools import product
def single(v):return struct.unpack('<f',struct.pack('<f',v))[0]
dt=single(.0166667)
B='12';C='12a';Z='12z';A='11:E';D='end'
def shelfFA():
    lift=[u for u in city[B]['entities']if u['id']==0]
    need(len(lift)==1 and [lift[0][k]for k in ('type','x','y','width')]==['jumpThru',3432,-2696,24],'lip')
    need(city[B]['spawns']==[[3440,-2696],[3816,-2720],[3440,-2856]] and not city[B]['triggers'],'no low spawn')
    nearby=[[u['id'],u['type'],u['x'],-u['y']] for u in city[B]['entities'] if u['x']<3470]
    need({v[1]for v in nearby}=={'fakeWall','jumpThru'},'no lift/no LedgeBlocker')
    ledge=[u['x']for u in city[B]['entities']if u['type'].startswith('spikes')]
    need(min(ledge)>=3480,'blocker')
    # Full map: the component below the shelf, not just the most visible row.
    counts=collections.Counter()
    for x,g,h in product(range(3412,3479),range(2667,2696),(6,11)):
        need(atW(x,g,h)==(3436<=x<=3452),'exact vertical channel')
        counts['stone']+=1
        if 3436<=x<=3452 and g>=2685:
            inside=(x+4>3432 and x-4<3456 and g<2696 and g+h>2691)
            need(inside==(g>2685 or h==11),'overlap')
            counts['drift']+=int(inside)
            need(all(atW(x,w,h)for w in (g-1,g-2,g-3,g,g+1)),'no catch or bonk')
            counts['freedom']+=1
    # Width margin, solid even through the survival boundary.
    for h in (6,11):
        for y in range(2667,2688):
            need([x for x in range(3408,3825)if atW(x,y,h)]==list(range(3436,3453)),'only descending outlet')
        for x in range(3436,3453):
            need(x+4>3432 and x-4<3456 and 2695+h>2691 and atW(x,2696,h),'lid')
            counts['lid']+=1
        for g in range(2667,2696):
            need(not any(atW(x,g,h)for x in range(3453,3484))and not any(atW(x,g,h)for x in range(3408,3436)),'thickness')
            counts['sealed']+=1
    # No trailing platform can *place* the body below the lip. Only #21
    # has any reach near the bottom. All lateral squish repairs there are
    # well to the east of this channel. Force-follow uses MoveVExact.
    mov=[[q['id'],q['x']-4,q['x']+q['width']+4]for q in city[B]['entities']if q['type']=='fallingBlock']
    need(min(r[1]for r in mov)-10>3480,'no forced placement')
    return dict(checks=dict(counts),west=nearby,body=mov,bounds=[3436,3452,2667,2695])
def pulseFA(omit=0):
    # Deliberately wider than the real controller: allow a fresh -105
    # or -160 at every step, both apex rates anywhere, and arbitrary
    # retention. When evaluating a width/credit counterfactual, omit
    # one or more boosts immediately after the initial state.
    def step(pos,sub,move):
        v=single(sub+single(move*dt));z=round(v)
        return pos+z,single(v-z)
    live={(2685,0.,105.)};rows=[];hits=[]
    for j in range(1,8):
        fresh=set();ok=0
        for x,r,u in sorted(live):
            need(2685<=x<2696 and -0.5<=r<=0.5,'interior')
            assertive=[105.,160.]
            if j>1:assertive.extend([u,single(u-single(900*dt)),single(u-single(450*dt))])
            times=(0,1)if x==2685 else (0,)if omit>>(j-1)&1 else (1,)
            for p,b in product(set(assertive),times):
                need(p>0,'calm')
                g,c=(step(x,r,40) if b else (x,r))
                if g<2696:g,c=step(g,c,p)
                if g>=2696:ok+=1;continue
                fresh.add((g,c,p))
        live=fresh
        rows.append([j,len(live),ok,min((g for g,c,p in live),default=None)])
        hits.append(ok)
    return dict(days=rows,partial=[list(v)for v in sorted(live)[:2]])
def forcedFA():
    # Work with the true subpixel g - counterY, not a rounded frame log.
    need(F(dt)==F(4473933,1<<28)and F(single(900*dt))<F(15001,1000),'step')
    # Each operation has much more than its float error allowance. Values
    # never exceed five before the round-to-integer subtraction.
    eps=F(1,10**5)
    move=[1749,1499,1249,999,749,499,249]
    for i,v in enumerate(move):
        speed=F(105000-i*15001,1000)
        need(speed>0 and speed*F(dt)-eps>F(v,1000),'outward')
    need(40*F(dt)-eps>F(666,1000)and 8*F(1,1<<21)<eps,'residue')
    total=sum(move)+666*6
    need(move[0]>1500 and total>10500 and total-666<10500,'margin')
    good=pulseFA()
    broken=[pulseFA(1<<k)for k in range(1,7)]
    need(good['days'][-1][1]==0 and all(r['partial']for r in broken),'one drift matters')
    # At the true start the ordinary jump guarantee must hold for step one.
    c=single(.2);timer=[]
    for i in range(12):
        c=single(c-dt);timer.append(c.hex())
        need((c>0)==(i<11),'cooldown')
    return dict(main=move,drifts=6,gain=total,margin=total-10500,window=timer,
                numerical=good,missing=broken)
if __name__=='__main__':
    print(shelfFA());p=forcedFA();print(p['numerical'],p['missing'][0]['partial'])
~~~~~~

<a id="src-pay-lean"></a>
## Pay.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 1200000
namespace Fairlead
-- Vertical displacement is in thousandths of a pixel, positive upwards.
def stair (c : Nat → Int) : Prop :=
    c 0 = 0 ∧
    (∀ j, j < 7 → c j ≤ 10500 → c (j+1) ≥ c j +
        (1749 - 250*(j:Int)) + (if j=0 then 0 else 666))
theorem first (u : Nat → Int) (h : stair u) : u 1 > 1500 := by
  have a:=h.2 0 (by decide) (by rw [h.1]; decide)
  have b:=h.1
  simp at a
  omega
theorem capture (u : Nat → Int) (h : stair u) : ∃ j, j ≤ 7 ∧ u j >10500 := by
  by_cases r : ∃ j, j ≤ 7 ∧ u j >10500
  · exact r
  exfalso
  have n : ∀ j, j ≤ 7 → u j ≤ 10500 := by
    intro j a
    by_cases k : u j > 10500
    · exact False.elim (r ⟨j,a,k⟩)
    · omega
  have r0:=h.1
  have r1:=h.2 0 (by decide) (n 0 (by decide))
  have r2:=h.2 1 (by decide) (n 1 (by decide))
  have r3:=h.2 2 (by decide) (n 2 (by decide))
  have r4:=h.2 3 (by decide) (n 3 (by decide))
  have r5:=h.2 4 (by decide) (n 4 (by decide))
  have r6:=h.2 5 (by decide) (n 5 (by decide))
  have r7:=h.2 6 (by decide) (n 6 (by decide))
  have t:=n 7 (by decide)
  simp at r1 r2 r3 r4 r5 r6 r7
  omega

theorem crossed (g v : Int) (h : v >10500) (debt : v ≤ (g-2685)*1000+500) :
    2696 ≤ g := by omega
theorem staysOut (possible : Nat → Prop) (start : ¬possible 0)
    (rule : ∀ k, possible (k+1) → possible k) : ∀ k, ¬possible k := by
  intro k
  induction k with
  | zero => exact start
  | succ i ih => exact fun a => ih (rule _ a)
theorem oneStep : 1749+1499+1249+999+749+499+249+6*666=10989 ∧
    10989-666<10500 := by decide

-- After B the only nonfree transient rooms are B, C, Z.
inductive Place where | b | c | z | d deriving DecidableEq
open Place
inductive Word : Place → Nat → Prop where
  | done : Word d 0
  | viaC {k : Nat} : Word c k → Word b (k+1)
  | viaZ {k : Nat} : Word z k → Word b (k+1)
  | zBack {k : Nat} : Word b k → Word z (k+1)
  | cBack {k : Nat} : Word b k → Word c (k+1)
  | pay {k : Nat} : Word d k → Word c (k+1)

theorem even {p : Place} {n : Nat} (w : Word p n) :
    (p=b → n≥2 ∧ n%2=0) ∧
    ((p=z ∨ p=c) → n≥1 ∧ n%2=1) ∧ (p=d → n=0) := by
  induction w <;> simp_all <;> omega

theorem short (n : Nat) (w : Word b n) :
    n=2 ∨ n=4 ∨ n=6 ∨ n≥8 := by
  have v := (even w).1 rfl
  omega
theorem guarded : 1694 + 413 + 179 + 19*37 > 2886 := by decide
theorem gap : 15+8+32+12<128 ∧ 2864-16-10*8>2747 ∧ 2720-16>2696 := by decide
theorem more {n : Nat} (p : n≥8) : 37*n+82+26≥337 := by omega
theorem prices : 240+82+26 ≥ 337 ∧ 160+82+11+84=337 ∧
    160+135+42=337 ∧ 160+112+23+42=337 ∧
    160+112+1+64=337 ∧ 160+112+26+42≥337 := by decide
theorem timing : 2744000+13*4001<2797000 ∧ 2720000+14*4001<2797000 ∧
    2744000+22*4001<2840000 ∧ 4089687<4095000 := by decide
theorem spawn (r k a : Nat) (q : k≥15) (motor : a≥23)
    (prior : r≥105 ∨ r≥k+90 ∨ r≥a+82) : 105≤r := by omega
theorem grant (l r : Nat) (p : l≥112) (q : r≥105) :
    80+l+26+r≥323 := by omega
theorem carry (x y : Nat) :
    min (min (297+x) (323+y)) 337 = 297+min (min x (26+y)) 40 := by omega
theorem obstacle (n : Nat) (earlier : n≥297 ∨ n≥323 ∨ n≥337) :
    1694+413+179+n+47≥2630 := by omega
~~~~~~

<a id="src-portals-py"></a>
## portals.py

[回到本节](README.md)

~~~~~~python
"""Room-level closure after first B. Do not assume an outgoing 1 edge
has been removed. This lemma is for the integer (not launched) history."""
from flap import *
def refsFA():
    wanted={
       'Level':['Session.DoNotLoad.Contains(entityID)','new JumpthruPlatform(entity3, vector)',
                'new FallingBlock(entity3, vector)','new ZipMover(entity3, vector)',
                'private IEnumerator TransitionRoutine','GetEntitiesExcludingTagMask((int)Tags.Persistent | (int)Tags.Global)',
                'LoadLevel(Player.IntroTypes.Transition);','UnloadEntities(toRemove);',
                'Session.RespawnPoint = Session.LevelData.Spawns.ClosestTo(to);','player.OnTransition();',
                'public void EnforceBounds', 'player.Left = bounds.Left;', 'player.Right = bounds.Right;',
                'player.Center - Vector2.UnitY * 12f', 'player.Center + Vector2.UnitY * 12f','player.Top > (float)(bounds.Bottom + 4)'],
       'Actor':['public bool MoveV(float','public bool MoveVExact','CollideFirst<Solid>',
           'if (moveV > 0 && !IgnoreJumpThrus)','CollideFirstOutside<JumpThru>','Y += num;'],
       'Player':['dashCooldownTimer -= Engine.DeltaTime;', 'climbHopSolid = null;', 'MoveVExact((int)vector.Y);',
        'Speed.Y <= 0f && (StateMachine.State != 1 || lastClimbMove == -1) && CollideCheck<JumpThru>()',
        'MoveV(-40f * Engine.DeltaTime);','MoveVExact(3);','MoveH(Speed.X * Engine.DeltaTime',
        'MoveV(Speed.Y * Engine.DeltaTime','public void OnTransition()', 'jumpGraceTimer = 0f;',
        'forceMoveXTimer = 0f;', 'ZeroRemainderY();','public void BeforeUpTransition()',
        'varJumpSpeed = (Speed.Y = -105f);','AutoJump = true;', 'varJumpTimer = 0.2f;', 'dashCooldownTimer = 0.2f;',
        'private void WallJump(int dir)','Speed.Y = -105f;', 'private void ClimbJump()', 'Jump(',
        'protected override void OnSquish','private int NormalUpdate()',
        'if (Speed.Y >= 0f && Math.Sign(Speed.X)','if (CanDash)','900f * num7 * Engine.DeltaTime',
        'AutoJump || Input.Jump.Check','Speed.Y = Math.Min(Speed.Y, varJumpSpeed);',
        'private bool JumpThruBoostBlockedCheck()', 'private void ReflectionFallBegin()', 'IgnoreJumpThrus = true;',
        'private void IntroRespawnBegin()', 'deadOffset = from;'],
       'JumpThru':['Collider = new Hitbox(width, 5f);'],
       'JumpthruPlatform':[': base(position, width, safe: true)', 'data.Position + offset, data.Width'],
       'LedgeBlocker':['JumpThruBoostCheck(Player player)','player.Position - Vector2.UnitY * 2f'],
       'FallingBlock':['IEnumerator Sequence()','yield return 0.2f;', 'timer = 0.4f;', '500f * Engine.DeltaTime'],
       'ZipMover':['new Coroutine(Sequence())','IEnumerator Sequence()', 'HasPlayerRider()', 'yield return 0.1f;']}
    src={}
    for name,words in wanted.items():
        f=KB/(name+'.cs');s=f.read_text(encoding='utf-8-sig')
        lines=[];i=0
        for w in words:
            j=s.find(w,i);need(j>=0,name+': '+w)
            lines.append(s.count('\n',0,j)+1);i=j+len(w)
        if name in ('ZipMover','FallingBlock','JumpThru','JumpthruPlatform'):
            need(all(t not in s for t in ('Tags.Global','Tags.Persistent','Tags.TransitionUpdate','DoNotLoad')),'not renewed '+name)
        if name=='Player':need(s.count('IgnoreJumpThrus = true')==1,'cut')
        src[name]=[sh(f),lines]
    return src
def freshFA():
    area=atlas()[2]
    need(border(B)==(3412,3820,2680,2912)and border(C)==(3828,4140,2680,3024)
         and border(Z)==(3092,3404,2808,3008),'bounds')
    actors={}
    for k in (B,Z,C):
        t=city[k];ids=[a['id']for a in t['entities']]
        need(len(ids)==len(set(ids)) and not area[k].get('dummy',False),'map ids')
        actors[k]=[[u['type'],u['id'],u['x'],-u['y'],u.get('nodes',[])]for u in t['entities']
                    if u['type']in ('zipMover','fallingBlock','jumpThru')]
        need(all(a['type']in ['wire','strawberry','refill','fakeWall','jumpThru','fallingBlock','zipMover',
                          'spikesUp','spikesLeft','spring'] for a in t['entities']),'inventory')
    need(actors[C][:2]==[['zipMover',1,3840,2816,[[3896,-2816]]],['jumpThru',4,3872,2736,[]]]
       and actors[C][2]==['zipMover',6,4104,2840,[[4104,-2904]]],'home')
    need(not any(u[0]in ('zipMover','fallingBlock')for u in actors[Z]),'static west')
    need(city[Z]['spawns']==[[3400,-2864]]and city[C]['spawns']==[[3832,-2720]],'station')
    # side transitions from Z or C into B. Require Y of the actual
    # receiving sample (probe plus center) to lie in the destination.
    bands=[]
    for w in (6,11):
        for l,r,y,z in ((3400,3412,2864,2888),(3813,3835,2720,2792)):
            for x in range(l,r+1):
                # The vertical query can use at most eight more descent,
                # one primary rise plus optional board boost. Give 16
                # BOTH ways even if the actual transition has no shift.
                rows=rangesW([g for g in range(2660,2932)if atW(x,g,w)])
                need(rows==[[y,z-w]],'column '+str([x,rows]))
            bands.append([w,l,r,y,z-w])
    # A future crossing of the low shaft after a horizontal return
    # therefore also starts over the shelf. Check the weaker margins.
    need(2720-16>2696 and 2864-16>2696,'shelf margin')
    # No route from the high western reentry to B's eastern side
    # in the first ten physical updates: even ignoring the moving
    # shutter, the middle ridge has uniform width SEVEN.
    for x,g in product(range(3669,3676),range(2747,2941)):
        need(not atW(x,g,6),'ridge low hole')
    need(2864-16-10*8>2747 and 2912+24<=2940 and 7>5,'edges')
    # At most 12 environment reads up to P10, short even if
    # immediate rider: the block is still in its 0.2-second wait.
    v=single(.2);ticks=0
    while v>0:ticks+=1;v=single(v-dt)
    need(ticks==12 and 10+2<=1+ticks,'early pressure')
    return dict(actors=actors,side=bands,reach=[2864-16-10*8,11],delay=ticks)
def separationFA():
    # In a side query the sampling Y stays INSIDE this room. Upper map
    # rows have no *lower* Y neighbor. Only a downward probe merits
    # checking another room, and X is then clamped in bounds.
    out={}
    for k in (B,C,Z):
        x1,x2,b,t=border(k)
        width=atlas()[2]
        lower=[]
        for q,u in width.items():
            if q in ('12','12a','12z','end')or u.get('dummy',False):continue
            top=-u['y']
            need(top<=2680,'side '+str((k,q)))
            if x1<u['x']+u['width'] and x2>=u['x']:lower.append((top,q))
        cover=sorted(lower,reverse=True)
        out[k]=[[g,q]for g,q in cover[:3]]
        if k==B:need(cover[0][0]==2680,'real lower room')
        else:need(cover[0][0]+64<b,'out of reach')
    # In Z, even giving an extra 15 and one full main move +8.
    # In C, allow +32 in addition to the main move; no lift can
    # directly engage at g<=2700. Downward probe allowance is 12.
    need(15+8+32+12<128 and 15+8+32+12<264,'reach')
    return out
if __name__=='__main__':
    print(refsFA()['Player'][1]);print(freshFA()['side']);print(separationFA())
~~~~~~

<a id="src-renew-py"></a>
## renew.py

[回到本节](README.md)

~~~~~~python
"""Geometry and the relative cutoff of a rebuilt chamber. In this 12a
job only, all elapsed dates below are since the final spawn."""
from portals import *
sys.path.insert(0,str(P/'cleft12'))
import ticket as tk
def birthFA():
    # Day 0 is a fresh player, not the late car under a different label.
    need(city[C]['spawns']==[[3832,-2720]]and not any('respawn'in t['type'].lower()for t in city[C]['triggers']),'reset')
    # The *real* spawn only has height 2720. Low grants finish their
    # triggering update at or below 2744. H timing uses a deliberately
    # earlier free low launch; k does not.
    need(2720000+14*4001<2797000 and 2744000+13*4001<2797000,'k')
    # H grants: earliest H can be touched on day 10; even use day 8.
    # q=j-14 gives the leading sample by day 15. At day 22 an early
    # customer still can't reach V's roof. A left grip relies on a
    # previous approach, not a free wall grab at the end of a sweep.
    need(2744000+9*4001<2782000 and 2744000+22*4001<2840000,'H and V')
    actual=tk.yb.tunnelY(325,21,-6,False)
    import inspect
    body=inspect.getsource(tk.expandC)
    old='g=max(0,tick-7) if live else 0'
    need(body.count(old)==1,'reference chronology')
    ns=dict(tk.expandC.__globals__)
    exec(body.replace(old,'g=max(0,tick-14)'),ns)
    independent=ns['expandC'](325,21,False)
    control=tk.yb.tunnelY(325,21,1,False)
    need(tk.expandC(325,21,False)==control and control[-1]==4109622,'unpriced motor')
    need(independent==actual and max(actual)<4095000,'two frontiers')
    # First day from X=3832 has zero speed/retention, no multiplier.
    need(3827+math.ceil(F(325*16667,10**6))>=3832,'lateral entrance')
    # Any east contact test in this 22-day window is either at the
    # beginning of an action, or a top contact (already covered).
    # A trigger written on the western wall cannot bridge the open span
    # that same day even at an overestimated rate.
    # Use only possible launch ages 1..8; one grant each.
    c=tk.yb.calY()
    need(max(c['speed'][:9])<=100,'small motor')
    v=F(329+22*49+8*170,1)*F(1201,1000)**2
    distance=math.ceil(v*F(16667,10**6))+13
    need(3919+distance<4095,'western slide')
    # True k >=15 and a>=23.  With r<=104 both conditions for the
    # previously certified joint contradiction are active.
    need(104-15<=89 and 104-23<=81 and cert('needle12a')['loops']['straight']==297,'previous limits')
    return dict(k=15,a=23,front=actual,early=control,first=105,echo=distance,absolute=26+105)
def priorFA():
    s=cert('needle12a')['clocks']['fresh']
    need(freshN()==s and max(s['free'])==2909000,'reloaded')
    # Fresh car C in the echo from B. Assume 112 for *first* L.
    # A previously touched V has paid L+a before it can give anything;
    # an untapped V cannot give a vertical loan over the western handoff.
    q=s['unrestricted']
    need(q==42 and s['normal']==84 and cert('cleft12')['loops']['thresholds']==[112,127,135],'present')
    four={
        'vertical':160+135+q, # prior real V rider
        'long':160+112+23+q, # even H returning
        'cold':160+112+1+2+62, # 1st visit no V, no H return
        'anyRebuild':160+112+26+q,
        'shutter':160+82+11+84}
    need(min(four.values())==337,'disjunction')
    return dict(terminal=s,categories=four)
if __name__=='__main__':
    print(birthFA());print(priorFA()['categories'])
~~~~~~

<a id="src-verify-fairlead-py"></a>
## verify_fairlead.py

[回到本节](README.md)

~~~~~~python
"""Construct gate, verify graph reduction and recheck true replay.
The contact experiments do not seed the proof induction."""
from fan import *
from checksFA import samplesFA
def perturbFA():
    variants=[]
    for t in range(2,8):
        v=pulseFA(1<<(t-1))
        need(v['days'][-1][1]>0,'mutation undetected')
        variants.append(v['days'][-1][1])
    lex=componentFA()
    e=sorted([b for a,b in lex['drop']if a==B])
    need(e==['10','10a','11:E','11:W','9','9b'],'open')
    q=cert('needle12a')['loops']['doors']
    old=sorted([w for w,v,t in q if v==297])
    need(len(old)==3 and all(p[1]=='11:E' for p in old),'old obstruction')
    one=wordFA()
    l=[(v,o) for w,v,b,o in one['doors']if v is not None]
    leaf=[v for w,v,b,o in one['doors']if w[1]=='11:E'and v is not None]
    need(len(l)==14 and not leaf,'closed')
    # If one removes the alleged repeated word, the new non-direct
    # answer must not change for an unrelated reason. The real film
    # precludes ruling out that door order by topology alone.
    two=[w for w,v,b,o in one['doors']if v==337]
    need(sorted(two)==sorted([[B,C,B,C,D],[B,Z,B,C,D]]),'separate')
    return dict(noDrift=variants,former=old,new=two)
def filesFA():
    return {p.name:sh(p)for p in sorted(FA.iterdir())if p.is_file()and p.suffix in ('.lean','.py','.log','.md')}
def verifyFA(mode):
    p=FA/'certificate.json'
    need(mode!='write'or not p.exists(),'immutable')
    docs=filesFA()
    anc=sourcesFA()
    src=refsFA();s=shelfFA();f=forcedFA();h=freshFA();g=separationFA()
    w=componentFA();c=circuitFA();r=priorFA()
    negative=perturbFA()
    proof=chan.panes.proofs(False,FA,'Pay.lean','Fairlead');need(len(proof)==16,'declarations')
    films=samplesFA()
    data=dict(**c,parents=anc,sources=src,shelf=s,forced=f,actors=h,below=g,region=w,home=r,
              controls=negative,logic=proof,films=films,files=docs)
    need(docs==filesFA(),'race')
    print(f['margin'],negative['noDrift'],len(w['drop']),len(w['labels']),c['loops']['skipped'],c['ceilings'],c['bill']['lower'])
    if mode!='preview':
        keep(p,data,mode=='write')
        print(sh(p))
if __name__=='__main__':
    need(sys.argv[1:]in ([],['--preview'],['--write']),'command')
    verifyFA(sys.argv[1][2:] if sys.argv[1:]else 'read')
~~~~~~
