# shaftgate · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[ShaftGate.lean](ShaftGate.lean)

- [boardflight.py](#src-boardflight-py)
- [check.py](#src-check-py)
- [emitshaft.py](#src-emitshaft-py)
- [envelope.py](#src-envelope-py)
- [lastshaft.py](#src-lastshaft-py)
- [shaftfilms.py](#src-shaftfilms-py)
- [wide.py](#src-wide-py)
- [winch.py](#src-winch-py)

<a id="src-boardflight-py"></a>
## boardflight.py

[回到本节](README.md)

~~~~~~python
"""Short *complete* airborne prefixes until the first stand, not a set
of favourite jumps. After the cutoff the universal slat bill suffices."""
import itertools
import math
from envelope import need,f32,S,GOAL,offers
D=f32(.0166667)
def inc(y,r,v):
    r=f32(r+f32(v));q=round(r);return y+q,f32(r-q)
def towards(v,t,s):
    return min(t,f32(v+s)) if v<t else max(t,f32(v-s))

def ints(Y,lo,hi,d):
    l,h=f32(lo+d),f32(hi+d);out=set()
    for q in range(math.ceil(l-.5),math.floor(h+.5)+1):
        out.add((Y+q,f32(max(l,q-.5)-q),f32(min(h,q+.5)-q)))
    return out

def xbox():
    # This class has no forceMove, old WSR, or active refund. Prior to
    # a first purchase all horizontal velocities stay positive, and the
    # minimum/maximum velocity are attained by braking/same-direction.
    # Binary32 after 7 steps differs from summing these velocities over R
    # by much less than .0001. Work with the unrounded x+r in the bound.
    X=3711;ulo=uhi=un=130.;lo=.1;hi=.5;ln=.1;hn=.5;rows=[]
    for k in range(8):
        rows.append([math.ceil(X+lo-.0001-.5),math.floor(X+hi+.0001+.5)])
        if k<7:
            ulo=towards(ulo,-90,f32(f32(1000*f32(.65))*D))
            uhi=towards(uhi,90,f32(f32(400*f32(.65))*D) if uhi>90 else f32(f32(1000*f32(.65))*D))
            un=towards(un,0,f32(f32(1000*f32(.65))*D))
            lo+=f32(ulo*D);hi+=f32(uhi*D);ln+=f32(un*D);hn+=f32(un*D)
    neutral=[math.ceil(X+ln-.0001-.5),math.floor(X+hn+.0001+.5)]
    need(all(3711<=a<=b<=3729 for a,b in rows[:-1]) and
         all(b<3717 if j<=2 else a>=3717 and b<=3739 for j,(a,b) in enumerate(rows)) and
         3720<=neutral[0]<=neutral[1]<=3724,'not a uniform mask or construction')
    return dict(xRealResidue=[.1,.5],allX=rows,neutralStandX=neutral)

def fastest_interval(lo,hi):
    # Only the FULL gravity response can pay at k=7. Any wall-free hold
    # clamping back to -105 or half-gravity already loses >=7.5, dwarfing
    # 7*0.00004. Do not infer this from a single native trajectory.
    a={(-2313,f32(lo),f32(hi))};v=-105.;history=[]
    for j in range(7):
        v=f32(v+f32(900*D));b=set()
        for y,l,h in a:
            c=ints(y,l,h,f32(-40*D)) if v<=0 and j>=3 and -2320<y<-2304 else [(y,l,h)]
            for yy,ll,hh in c:b.update(ints(yy,ll,hh,f32(v*D)))
        a=b;history.append([v,[list(o) for o in sorted(a)]])
    need(0<v<.001 and history[-2][0]<-14.99 and v<7.5,'early apex')
    return history

def families():
    x=xbox();q=[]
    # Explicit steering for the faster class: R for the first three
    # reads then neutral. Check both ends of the expanded x+r domain;
    # ordinary movement is monotone, outward .0001 px covers rounding.
    u=130.;s=0;pb=[]
    for k in range(8):
        pb.append([math.ceil(3711-.45+s-.0001-.5),math.floor(3711+.5+s+.0001+.5)])
        m=k<3;u=towards(u,90 if m else 0,f32(f32((400 if m and u>90 else 1000)*f32(.65))*D))
        s+=f32(u*D)
    need(all((b<3717 if k<3 else 3717<=a<=b<3730) for k,(a,b) in enumerate(pb)) and
         3720<=pb[-1][0]<=pb[-1][1]<=3724,'fast class not covered')
    for lo,hi,c in [(-.49,-.17,39),(-.16,-.005,38),(.005,.49,39)]:
        seq=fastest_interval(lo,hi)
        need(all(f==-2320 and ((-.5<=l<=h<=-.251) if c==38 else (-.249<=l<=h<=.5))
                 for f,l,h in seq[-1][1]),'ambiguous first-purchase bucket')
        q.append(dict(initialRy=[lo,hi],initialRx=[-.45 if c==38 else .1,.5],exact=c,fastestFlight=seq))
    return dict(xProof=x,fastSteering=pb,intervals=q)
def canfly(root,k):
    x,y=root['Position'];rx,ry=map(f32,root['movementCounter']);u,v=map(f32,root['Speed'])
    var=f32(root['varJumpTimer']);vk=f32(root['varJumpSpeed'])
    # Generate only X/button schedules, not thousands of merged fake
    # mixed X/Y states. Body never touches a side wall in this prefix.
    vx=f32(0.65);slow=f32(f32(400*vx)*D);acc=f32(f32(1000*vx)*D)
    ax={(x,rx,u,())};before=[]
    for j in range(k):
        actual=[r[0] for r in ax];before.append([min(actual),max(actual)])
        # At a 3-pixel probe, touching the boundary isn't overlap.
        need(min(actual)>=3711 and max(actual)<=3729,'allow a wall branch')
        na=set()
        for X,R,U,word in ax:
            for m in (-1,0,1):
                val=towards(U,90*m,slow if abs(U)>90 and (1 if U>0 else -1)==m else acc)
                xx,rr=inc(X,R,f32(val*D))
                na.add((xx,rr,val,word+(X>=3717,)))
        ax=na
    masks={w+(X>=3717,) for X,R,U,w in ax}
    out=set();tests=0
    for mask in sorted(masks):
        now={(y,ry,v,var)}
        for j in range(k+1):
            todo=set()
            for Y,R,V,T in now:
                if mask[j] and Y==-2320 and V>=0:
                    out.add((j,R));continue # onGround in following Player.Update
                if j==k:continue
                for jump in (False,True):
                    tests+=1;nt=f32(T-D) if T>0 else T;nv=V
                    fall=f32(f32(900*(.5 if abs(V)<40 and jump else 1.0))*D)
                    nv=towards(nv,160,fall)
                    if nt>0:
                        if jump:nv=min(nv,vk)
                        else:nt=0
                    yy,rr=Y,R
                    if nv<=0 and mask[j] and -2320<Y<-2304:yy,rr=inc(yy,rr,f32(-40*D))
                    fy,fr=inc(yy,rr,f32(nv*D))
                    # Act.MoveV lands on crossing the one-way from above,
                    # not when embedded below. At these initial poses the
                    # downward path never skips a different support.
                    if mask[j+1] and yy<=-2320 and fy>-2320:
                        fy,fr,nv=-2320,0.0,0.0
                    need(-2350<fy<-2294,'out of this uniform shaft band')
                    todo.add((fy,fr,nv,nt))
            now=todo
    return dict(horizon=k,xBefore=before,boardMasks=[list(map(int,m)) for m in sorted(masks)],
                firstStands=sorted([j,r] for j,r in out),nativeFloatChoices=tests)
~~~~~~

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Read-only by default. Offline public simulator, map pack, C# source
and Lean checks; no native controller calls, no human movie inputs."""
import argparse,importlib.util,json,os,tempfile
from pathlib import Path
from envelope import ROOT,HERE,GOAL,need,mapcheck,local
from turngeom import read,sh,atlas,KB,inner,evidence
from mapaudit import verify
from lastshaft import matrix
from boardflight import families
from wide import wider
from winch import east,climb,positions
from shaftfilms import runfilms,kickfilms,runs,ready_prices
from emitshaft import code

def guards():
    what={'Coroutine':['if (waitTimer > 0f)','waitTimer -='],
          'FallingBlock':['yield return 0.2f;', 'while (!Triggered && (finalBoss || !PlayerFallCheck()))',
                          'MoveVCollideSolids(speed * Engine.DeltaTime'],
          'Solid':['entity.MoveVExact(moveV, entity.SquishCallback, this);','entity.LiftSpeed = LiftSpeed;'],
          'ZipMover':['if (!HasPlayerRider())','yield return 0.1f;','2f * Engine.DeltaTime','MoveTo(vector);','yield return 0.5f;'],
          'Level':['base[Tags.TransitionUpdate]','transition.Update();','player.Right > (float)bounds.Right',
                   'OnEndOfFrame += () =>','transition = new Coroutine(TransitionRoutine(next, direction));',
                   'while (!player.TransitionTo(playerTo, direction) || cameraAt < 1f)',
                   'cameraAt = Calc.Approach(cameraAt, 1f, Engine.DeltaTime / NextTransitionDuration);',
                   'Session.Time += ticks;',
                   'player.Bottom < (float)bounds.Bottom','while (direction.X != 0f && playerTo.Y >= (float)Bounds.Bottom)',
                   'player.Right = bounds.Right;','Session.LevelData.Spawns.ClosestTo(to)'],
          'Input':['SaveData.Instance.Assists.ThreeSixtyDashing','LastAim = new Vector2(0f, -1f);'],
          'Actor':['public float LiftSpeedGraceTime = 0.16f;','movementCounter.Y = 0f;','MidpointRounding.ToEven'],
          'Player':['if (Speed.Y >= 0f','ClimbCheck((int)Facing, -i)','if (Speed.Y == 0f && Speed.X != 0f)',
                    'Position += new Vector2(-j, -1f);','Speed.Y *= 0.75f;','Speed = DashDir * 160f;',
                    'varJumpTimer = 0.25f;', 'varJumpSpeed = (Speed.Y = -105f);','dashCooldownTimer = 0.2f;',
                    'if (Math.Abs(DashDir.X) <= 0.2f)','Speed.Y = Math.Min(Speed.Y, -120f);',
                    'varJumpTimer -= Engine.DeltaTime;','if (wallSpeedRetentionTimer > 0f)',
                    'yield return 0.15f;','Dashes = Math.Max(0, Dashes - 1);','lift','if (!onGround && Speed.Y <= 0f',
                    'MoveVExact((int)(entity.Top - Bottom));','climbHopSolid.Position - climbHopSolidPosition']}
    res={}
    for n,ss in what.items():
        f=(KB if n!='Coroutine' else KB.parent/'Monocle')/(n+'.cs');txt=f.read_text(encoding='utf-8-sig')
        need(all(s in txt for s in ss),(n,[s for s in ss if s not in txt]))
        if n in ('FallingBlock','ZipMover'):need('Tags.TransitionUpdate' not in txt,n)
        res[n]=sh(f)
    return res
def opponents(words):
    from upseam import rows_from_receipt,join,wslpath
    D=ROOT/'fork1/race_resume';e=ROOT/'continuation/elevator18.head'
    req=[dict(inputs=join(rows_from_receipt(e)),track=['ZipMover'],rows='last',time=True,stop_on_room=False)]
    for tag in ('early-3720','early-3723'):
        for dash in ('X','Z'):
            req.append(dict(inputs=words[tag]['inputs']+['3,R,J',f'1,U,{dash}','14,U'],time=True,stop_on_room=False))
    for room in ('12','12a'):
        req+=[dict(state=wslpath(D/(room+'.state'))),dict(inputs=read(D/(room+'.plan'))['inputs'],time=True)]
    z=runs(req);v=z[0]
    entry=next(t for t,n,d in v['events'] if (n,d)==('entered','12a'))
    tr=v['tracked']['Celeste.ZipMover@12a#6']
    first=next(t for t,x,y in tr if y!=-2840)
    need(first==3863 and entry==3777 and all(y==-2840 for t,x,y in tr if t<=entry),'car phase canary')
    corners=[]
    for v in z[1:5]:
        tail=v['frames'][-15:]
        turns=[q[2] for p,q in zip(tail,tail[1:]) if p[1]!=q[1]]
        corners.append([turns,tail[-1][2],tail[-1][4]])
    need(corners==[[[-2358],-2368,-120],[[-2363],-2365,-120],[[],-2357,0],[[],-2362,0]],
         'standing/duck ceiling or blocked move changed')
    pts=[z[i]['info']['player'] for i in (5,7)]
    need([(p['x'],p['y']) for p in pts]==[(3437,-2685),(3828,-2758)],'upper side witness')
    return dict(castCorrection= corners,earlyCar=[entry,first],movingInputSHA=sh(e),
                upperInlets=[[p['x'],p['y']] for p in pts],doors=[z[6]['events'][-1],z[8]['events'][-1]])

def main(write=False):
    P=ROOT/'optimality';base=P/'turngate/certificate.json';old=read(base);bb=read(P/'bubblegate/certificate.json')
    need(old['bill']['lower']==996 and old['bill']['upper']==2887,'different published task')
    m,r,at,F=atlas();need(verify(m,at,F)==read(P/'gateway/certificate.json')['geometry'],'original grid drift')
    ge=evidence(r,F);cut=inner(r,F);need(ge==old['geometry'] and cut==old['separator'],'fold mismatch')
    native=guards();geom=mapcheck(r,F,old);lk=local();co=families();tb,bills=matrix(ge,cut);wi=wider(old,bb)
    side=east(r,F,at);wc=climb(r,positions(),side['sideReadyFootAtLeast'])
    w=read(HERE/'control-words.json');kw=read(HERE/'kick-words.json')
    controls=runfilms(w,scan=True);k=kickfilms(kw);sidefilm=opponents(w);ready=ready_prices(w,controls)
    clean=min(v['paid'] for v in bills.values());wide=wi['paid'];two=min(111,side['firstPaid']+wc['paid'])
    parts=[213,502,min(clean,74+wide),54,two,13];remain=111+wide+54+two+13
    fee=bb['bill']['observedTapeRoomTime'];need(fee==2577 and bb['bill']['minEndFromPreEastTape']==342,'old cutoff')
    bill=dict(clean=clean,wide=wide,twoUpper=two,parts=parts,lower=sum(parts),lowerMillis=sum(parts)*17,
        upper=2887,tapeRemaining=remain,cutoff=2887-remain,paidTape=fee,paidTapeEarliestEnd=fee+remain)
    need(sum(parts)>996 and clean<74+wide and remain>342 and two<111,'no independent gain')
    record=dict(basis=sh(base),source=native,geometry=geom,slat=lk,kickIntervals=co,hood=tb,
        conditional=bills,wide=wi,side=side,winch=wc,controls=controls,kickControls=k,
        geometricControls=sidefilm,ready=ready,inputFiles=[sh(HERE/n) for n in ('control-words.json','kick-words.json')],
        bill=bill,liveAdvanced=False)
    src=code(bill);sp=importlib.util.spec_from_file_location('shaftLean',P/'endvalue/check.py')
    mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod)
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        f=Path(tmp)/'ShaftGate.lean';f.write_text(src,encoding='utf-8')
        print(mod.lean([f],os.environ.copy()))
    jf=HERE/'certificate.json';lf=HERE/'ShaftGate.lean'
    if write:jf.write_text(json.dumps(record,ensure_ascii=False,indent=1)+'\n',encoding='utf-8');lf.write_text(src,encoding='utf-8')
    need(read(jf)==json.loads(json.dumps(record)) and lf.read_text(encoding='utf-8')==src,'different receipt')
    print('slat prices',lk['exactPrices'],'kick prices',[(n,o['paid'],o['exitPaid']) for n,o in k.items()])
    print('new universal bills',bill)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');main(p.parse_args().write)
~~~~~~

<a id="src-emitshaft-py"></a>
## emitshaft.py

[回到本节](README.md)

~~~~~~python
"""Lean checks a second, closed-form implementation of the late-board
deadline screen. It shares the source-audit hypotheses, not the Python
loop over fast-Dash contact states."""
def code(b):
    s="""import Init
set_option maxHeartbeats 10000000
set_option maxRecDepth 250000
namespace ShaftGate
def unit : Nat := 60000
def mov (v : Nat) := v*1000+1
def corner (z c : Nat) := if c*unit+30000 ≤ z then max z ((c+1)*unit) else z
def delays (z c b : Nat) (outside : Bool) : Nat :=
  (List.range b).foldl (fun v i =>
    let w := v+mov (if i==0 then 120 else 105)
    if i>0 || outside then corner w c else w) z
def wb (n : Nat) := (min n 15)*mov 160 +
    (min (n-15) 1)*mov 145 + (min (n-16) 1)*mov 130 +
    (min (n-17) 1)*mov 115 + (n-18)*mov 105
def offer (a b c : Nat) (outside : Bool) :=
  let rem := 20-a-b
  let h := if a==1 && outside then min (14940+a*mov 105) 30000 else 14940+a*mov 105
  let f := mov 240
  let edge := c*unit+30000
  let z := h+10*f
  let free := if outside then min z edge else z
  let slow := delays free c b outside
  -- First possible contact in a monotone ten-update pure-up stroke.
  let j := max 1 ((edge-h+f-1)/f)
  let alt := if outside && j≤10 then delays ((c+1)*unit+(10-j)*f) c b false else 0
  -- At max(slow,alt) >= 37 pixels already; even the smallest *first*
  -- WB impulse dominates a possible 38-pixel correction result.
  if rem==0 then true else (max slow alt + mov 160 ≥ 38*unit &&
                             max slow alt + wb rem < 5430000)
def row (a : Nat) := (List.range 8).all (fun b =>
    offer a b 37 false && offer a b 37 true && offer a b 42 false && offer a b 42 true)
"""
    # Separate reductions bound kernel memory.
    s+='\n'.join(f'theorem row{i} : row {i} = true := by decide' for i in range(21))+'\n'
    s+="""
theorem shortWindow :
  90000 + 10*mov 240 + 15*mov 160 + mov 145 + mov 130 + 2*mov 120 < 5430000 ∧
  90000 + 9*mov 240 + 15*mov 160 + mov 145 + mov 130 + 4*mov 120 < 5430000 ∧
  90000 + 10*mov 240 + 18*mov 160 + 1 < 5430000 := by decide
theorem construction :
  5414968+15060>5430000 ∧ 5514968-30000>5430000 := by decide
"""
    s+=f"""theorem chapter (a f t e r g : Nat) (ha : 213≤a) (hf : 502≤f)
 (ht : {b['clean']}≤t ∨ 74+{b['wide']}≤t) (he : 54≤e)
 (hr : {b['twoUpper']}≤r ∨ 111≤r) (hg : 13≤g) :
 {b['lower']}≤a+f+t+e+r+g := by omega
theorem tape (g r : Nat) (h : {b['cutoff']}≤g) (k : {b['tapeRemaining']}≤r) :
 2887≤g+r := by omega
#print axioms row3
#print axioms shortWindow
#print axioms construction
#print axioms chapter
#print axioms tape
end ShaftGate
"""
    return s
~~~~~~

<a id="src-envelope-py"></a>
## envelope.py

[回到本节](README.md)

~~~~~~python
"""Ceiling and clock accounts for the highest recharge in 10a.
All quantities in this file are UPPER bounds on vertical progress. No
search grammar for real inputs is assumed. Foot -2320 is height zero."""
import math,sys
from pathlib import Path
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'optimality/turngate'))
from turngeom import need,f32,box,runs
S=60000
E=1                         # per active integration, 1/60000 pixel
GOAL=90*S+S//2
def step(v):return v*1000+E
def mapcheck(rs,F,old):
    a=rs['10a'];tab=old['geometry']['surfaces']['shaft']
    need(list(map(int,tab['refunds']))==[-2320] and tab['slats']==[-2320] and
         list(map(int,tab['grounds']))==[-2320,-2224,-2216],'shaft support')
    lips={}
    for h in (6,11):
        last=None;r=[]
        for y in range(-2414,-2300):
            xs=runs(x for x in range(a['x']+4,3745) if not box(x-4,y-h,8,h)&F)
            if xs!=last:r.append([y,xs]);last=xs
        need(r==[[-2414,[[3708,3724]]],[-2368+h,[[3708,3732]]]],('step geometry',r))
        lips[str(h)]=r
    need(old['separator']['line']==3828 and old['geometry']['lowFootAtLeast']==-2273,'hood')
    dt=f32(.0166667);wait=f32(.15);ticks=1
    while wait>0:wait=f32(wait-dt);ticks+=1
    t=f32(.25);holds=0
    while True:
        t=f32(t-dt)
        if t<=0:break
        holds+=1
    need(ticks==10 and 1+holds==15 and
         240*abs(Q(dt)-Q(1,60))+Q(1,2**20)<Q(1,S) and 900*dt>=15,'clock/error')
    return dict(lips=lips,fastReads=ticks,fullWB=holds+1,unit=S)

def density(n,zero=0,fast=10,paidF0=1,oldWB=False):
    """Order-free, intentionally overfunded. Start/board credit 1/2,
    plus 1/2 each for the ONLY two helpful Y-counter resets."""
    k=max(0,n-zero-paidF0)
    gains=[240]*fast+[160]*15+[145,130]+[120]*40
    if oldWB:gains += [160]*15+[145,130]
    return 3*S//2+sum(step(v) for v in sorted(gains,reverse=True)[:k])

def post(i):
    return 160 if i<=15 else max(105,160-15*(i-15))
def apply_corner(top,lip):
    # Even upon a successful correction only ONE pixel of the blocked
    # portion is recovered, not the rest of the requested movement.
    if lip is not None and top>=lip*S+S//2:top=max(top,(lip+1)*S)
    return top

def maxprofile(n,pre,delay,duck,outside,h,magnet=False,launched=False):
    """One pure-UP F0, all ten active upward moves then delay slow moves
    and a WB. h bounds height just before the new cast. outside is a
    permission for (or the opposite of) x>3724 when the cast was bought.
    An outside fast branch cannot pass the actual obstacle for free."""
    rem=n-pre-(0 if launched else 1)-10-delay
    if rem<=0:return -1000*S
    oldlip=42 if duck else 37
    if magnet:h=min(h,S//2)
    # (exterior/inside, ever failed). A positive vertical correction
    # must place the centre back in the unobstructed x-interval.
    d={(outside,False):h}
    def add(d,k,v):
        if k not in d or d[k]<v:d[k]=v
    for _ in range(10):
        q={}
        for (o,fail),v in d.items():
            if fail:add(q,(o,fail),v);continue
            v+=step(240)
            if not o:add(q,(False,False),v);continue
            add(q,(True,False),min(v,oldlip*S+S//2))
            if v>=oldlip*S+S//2:
                add(q,(False,False),(oldlip+1)*S);add(q,(True,True),oldlip*S)
        d=q
    best=-1000*S
    for (o,failed),v in d.items():
        # After the END of a full up dash, the first non-WB update has
        # vy=-120 and vx=0; the former fast x is still in force. On
        # later updates ordinary gravity, or an old var jump, can offer
        # at most -105 until a vertical obstruction/Climb.
        w=v
        for k in range(1,delay+1):
            w+=step(120 if k==1 else 105)
            if k>1 or o:
                w=apply_corner(w,oldlip)
        # Successful WB unducks and clears the attack. Gift ANY position
        # at the normal-height lip and keep either side of the correction.
        for k in range(1,rem+1):
            w=apply_corner(w+step(post(k)),37)
        best=max(best,w)
    return best

def offers(n,rlo,launched=False,initx='any',stan=None,base=-2320):
    h=math.ceil((-2320-base-Q(rlo))*S)
    rows=[]
    for a in ([0] if launched else range(n-10)):
        # In a competitive pre-F0 prefix there is no idle/Climb entry.
        # -105 is available on EVERY pre-read, not just real wall taps.
        v=h+a*step(105)
        for b in range(8):
            for duck in ((False,True) if stan is None else (not stan,)):
                for out in [False,True]:
                    if (a==0 or launched) and initx!='any' and out!=(initx>3724):continue
                    magnet=(not launched and a==1 and out)
                    z=maxprofile(n,a,b,duck,out,v,magnet,launched)
                    rows.append([z,a,b,int(duck),int(out)])
    return sorted(rows,reverse=True)

def local():
    # Frontier reduction is applied only to the one-tick faster
    # deadline; slower/equal runs need not have this controller shape.
    gap=density(31,zero=1); miss=density(31,fast=9)
    gate=offers(31,Q(-249,1000))[0]
    premax=max((3*S//2+a*step(120)+10*step(240)+(20-a)*step(160)
                for a in range(16,21)),default=0)
    nopulse=3*S//2+10*step(240)+21*step(120)
    need(max(density(30),gap,miss,premax,nopulse)<GOAL and gate[0]<GOAL,
         'open 31-read class')
    # Construct immediate regular UP + exactly two intervening steps
    # after its ten fast samples. WB then persists for 15 reads; normal
    # gravity after those reads. No second jump is needed. Even outward
    # error 1/60000 px per integration on 32 reads leaves strict margins.
    err=32
    reach31=1000*(240*10+120+105+160*15+145+130+115)-err # 90.25 px (minus roundoff)
    reach32=reach31+100*1000
    need(reach31+251*S//1000>GOAL and reach32-S//2>GOAL,'failed uniform construction')
    return dict(unit=S,all30Max=density(30),oneIdle31Max=gap,onlyNineFast31Max=miss,
                pre16OrMoreMax=premax,noWB31Max=nopulse,all31LateMax=gate,
                fastCellUpperGainLower=reach31,slowCellUpperGainLower=reach32,
                boardX=[3720,3724],fastCell=[-.5,-.251],slowCell=[-.249,.5],
                exactPrices=[31,32])
~~~~~~

<a id="src-lastshaft-py"></a>
## lastshaft.py

[回到本节](README.md)

~~~~~~python
"""Every last-hood -> roof film either buys a new charge on the western
slat or doesn't. Charge with nonnegative vy is an observation BEFORE the
controller; do not double count its action."""
from envelope import S,E,GOAL,step,apply_corner,need

def adv(z,v,snap=True):
    d=z
    if z>=-17*S:d=max(d,min(z+step(40),S//2))
    if snap and z>=-13*S//2:d=max(d,S//2)
    y=d+step(v)
    # Covers BOTH shapes/offsets including loss/gain on the blocked
    # pixel. Lower hood corners are behind our starting envelope.
    for p in (-59,-54,37,42):y=apply_corner(y,p)
    return y

def prices(a,c):
    fast=max(0,10-a)+10*c
    # Donate a free F0 for any future dash, free ordering of all fast
    # samples, and permanent full WB speed on EVERY remaining sample.
    best=[-46*S-S//2]+[None]*fast
    roof=board=None
    samples=[]
    for k in range(85):
        z=max(x for x in best if x is not None)
        if z>=GOAL and roof is None:roof=k
        last=z
        # Last four completed player reads before a TRUE floor reload:
        # the fresh F0 and direction acquisition are both excluded.
        # Query: vy>=0. Backward gravity bound using 16 rather than 15.
        for speed in (48,32,16,0):last=adv(last,speed)
        if last>=-S//2 and board is None:board=k+4
        if k in (0,8,10,12,14,16,18,20,30,35,40,45,50):samples.append([k,z,last])
        if board is not None and roof is not None:break
        nxt=[None]*len(best)
        for i,t in enumerate(best):
            if t is None:continue
            v=adv(t,160)
            nxt[i]=v if nxt[i] is None else max(nxt[i],v)
            if i<fast:
                v=adv(t,240)
                nxt[i+1]=v if nxt[i+1] is None else max(nxt[i+1],v)
        best=nxt
    need(roof is not None and board is not None,'unpriced suffix')
    # A last (possibly first) real recharge cannot be followed by TWO
    # fresh fast-UP spans. Even give every slow read the full -160 WB
    # speed, and allow BOTH ceiling-round credits plus a board half-cell.
    max29=S*3//2+10*step(240)+18*step(160)+E
    need(max29<GOAL,'extra slat no longer costs thirty')
    return dict(age=a,charge=c,oldOrNewFastBudget=fast,withoutRefill=roof,
        earliestPreRefill=board,lastRefillTail=30,lower=min(roof,board+30),screen=samples)

def matrix(geo,cross):
    from relax import compute,up,down,surface
    from westlabels import price
    s=surface(geo,'shaft');hi=-2345;lo=-2295;p=-46*S-S//2
    for _ in range(4):
        hi=down(hi,4,s[1],s[3],True,True)
        lo=up(lo,4,s[2],True);p=adv(p,240)
    need(hi<-2320 and lo>-2320 and p<-S//2,'four-read inverse band failed')
    table={(a,c):prices(a,c) for a in range(42) for c in (0,1)}
    bills={}
    for n in ('old','ordinary','reset'):
        fi=price(geo,cross,n,50)
        upto=90;low=compute(geo,n,fi,upper=upto,hood_values=True)
        arr=[[v+table[a,e]['lower'],v,a,e,j,table[a,e]['withoutRefill'],table[a,e]['earliestPreRefill']+30]
             for (a,e,j),v in low.items()]
        body,early=min(z[0] for z in arr),min(q['lower'] for q in table.values())
        need(body<upto+1+early and body<142,'unseen interface could win')
        bills[n]=dict(body=body,paid=body-2+37+(8 if n=='reset' else 0),lastPrefixLayer=upto,
                      beyondAtLeast=upto+1+early,closedClasses=len(arr),
                      limitingInterfaces=[v for v in sorted(arr) if v[0]<=body+1])
    return {str(a)+','+str(c):v for (a,c),v in table.items()},bills
~~~~~~

<a id="src-shaftfilms-py"></a>
## shaftfilms.py

[回到本节](README.md)

~~~~~~python
"""Only self-authored chapter-start inputs. No edited/checkpoint state is
accepted as a positive answer. Archived coordinates nominate inputs only."""
import gzip,json,struct
from envelope import ROOT,HERE,S,need
import sys
sys.path.insert(0,str(ROOT/'optimality/bubblegate'))
from tape_search import expand,pack
from upseam import runs,join,START

def unpackword(h):
    b=bytes.fromhex(h)
    return pack([','.join('LRUDGJKXYZV'[k] for k in range(11) if v&(1<<k))
                 for v, in struct.iter_unpack('<H',b)])
def candidates():
    dir=ROOT/'host_port/needle'
    gs=json.load(gzip.open(dir/'ground.gz'));rt=json.load(gzip.open(dir/'roots.gz'))
    found={}
    for i,h,t,v,fr in gs:
        x,y,u,w,st,d,on=v;X=round(x)
        if not (3719.501<x<3724.499 and -2320.49<y<-2319.51 and w>=0 and st=='Normal'):continue
        label='early' if y<-2320.252 else 'late' if y>=-2320.248 else None
        if label is None:continue
        tag=f'{label}-{X}'
        if tag not in found or (t,i)<found[tag][:2]:found[tag]=(t,i,h)
    rs={}
    for tag,(t,i,h) in sorted(found.items()):
        root=rt[i];inputs=join(root[-1],enter_after_last=True)+unpackword(h)
        rs[tag]=dict(slatPaidAt=t,inputs=inputs)
    return rs

def kickwords():
    d=ROOT/'host_port/needle';old=json.load(gzip.open(d/'WJ.gz'));roots=json.load(gzip.open(d/'roots.gz'))
    pick={}
    for i,h,t,(x,y,u,w,st,count,on),f in old:
        if u!=130 or w!=-105 or st!='Normal' or count or on:continue
        lab=('38' if 3710.55<x<3711.50001 and -2313.16<y<-2313.005 else
             '39' if 3711.10<x<3711.5 and -2312.82<y<-2312.68 else None)
        if lab and (lab not in pick or (t,i)<pick[lab][:2]):pick[lab]=(t,i,h)
    need(set(pick)=={'38','39'},'missing two chapter-start witnesses')
    return {k:dict(paid=t,inputs=join(roots[i][-1],enter_after_last=True)+unpackword(h)) for k,(t,i,h) in pick.items()}

def kickfilms(rows):
    from boardflight import canfly
    req=[];keys=[]
    for lab,v in sorted(rows.items()):
        n=int(lab)
        # Release old WJ immediately; enough right steering on the early
        # group to receive its own third-read board overlap. NEVER alter
        # the starting state to implement the steering.
        w=['3,R','4'] if n==38 else ['7']
        for name,seq in [('root',[]),('stand',w),('roof',w+['1,U,X','15,U',f'{n-20},J'])]:
            keys.append((lab,name));req.append(dict(inputs=v['inputs']+seq,rows='last',time=True,player=True,stop_on_room=False))
    out={}
    for (lab,name),z in zip(keys,runs(req),strict=True):
        p=z['player'];n=int(lab);t=z['time']//170000;fr=z['frames'][-1][0]
        if name=='root':
            need(p['Position']==[3711,-2313] and p['Speed']==[130,-105] and p['Dashes']==0 and
                 not p['forceMoveXTimer'] and p['varJumpSpeed']==-105 and p['varJumpTimer']==.2 and
                 p['dashAttackTimer']<=0 and p['jumpGraceTimer']<=0 and not p['AutoJump'] and
                 p['wallSpeedRetentionTimer']<=0 and p['wallBoostTimer']<=0 and p['lastLiftSpeed']==[0,0] and
                 p['currentLiftSpeed']==[0,0] and t==rows[lab]['paid'],'not the real kick')
            x,y=p['movementCounter']
            need((-.45<=x<=.5 and -.16<=y<=-.005) if n==38 else (.1<=x<=.5 and .18<=y<=.32),'phase changed')
            out[lab]=dict(paid=t,frame=fr,position=p['Position'],counter=p['movementCounter'],firstSeven=canfly(p,7))
        elif name=='stand':
            need(t==out[lab]['paid']+7 and p['Position'][1]==-2320 and 3720<=p['Position'][0]<=3724 and p['Speed'][1]>=0,'unsupported first bill')
            r=p['movementCounter'][1];need(r<-.251 if n==38 else r>-.249,'wrong continuation cell')
            out[lab].update(stand=p['Position'],standR=r)
        else:
            need(z['events'][-1]==[fr,'room','11'] and t==out[lab]['paid']+n,'unbought sharp endpoint')
            out[lab].update(exitPaid=t,exitX=p['Position'][0],exactToTrigger=n)
    return out

def ready_prices(rows,controls):
    """No-room-stop, check the actual 40 post-trigger native updates.
    We do not substitute these X prices for a price indexed by WSR."""
    from turngeom import f32
    tag='late-3722';v=controls[tag];xs=sorted(map(int,v['exits']))
    need(xs==list(range(3708,3725)),'missing an optimal column')
    step=f32(f32(.0166667)/f32(.65));c=0.;cam=[c]
    for _ in range(39):c=min(1.,f32(c+step));cam.append(c)
    need(cam[-2]<1 and cam[-1]==1,'different camera count')
    ts=[];n=v['local']
    for X in xs:
        (b,a,s),_,__=v['exits'][str(X)];r=n-11-b
        w=['1,U,X',f'{13+b},U',f'{a},{s},J']
        if a<r:w.append(f"{r-a},{'L' if s=='R' else 'R'},J")
        ts.append(dict(inputs=rows[tag]['inputs']+w+['40'],rows='last',player=True,time=True,stop_on_room=False))
    out=[]
    for X,z in zip(xs,runs(ts),strict=True):
        events=z['events'][-2:];p=z['player'];ready=z['time']//170000
        need(z['room']=='11' and not z['transitioning'] and p['Position']==[X,-2421] and events[0][1:]==['room','11']
             and events[1][1:]==['entered','11'] and events[1][0]-events[0][0]==40 and
             ready-v['actualOrigin'][0]==n+40,'failed complete successor price')
        out.append([X,n,n+40,ready,p['wallSpeedRetentionTimer'],p['wallSpeedRetained']])
    return dict(cameraAt38And39=cam[-2:],afterTrigger=40,source=tag,sharpReadyColumns=out)

def runfilms(rows,scan=False):
    tasks=[];keys=[]
    def add(k,w):
        keys.append(k);tasks.append(dict(inputs=w,rows='last',player=True,stop_on_room=False,time=True))
    for name,z in rows.items():
        pre=z['inputs'];add((name,'start'),pre)
        # Whole-from-start simulator. End exactly at the predicted first
        # crossing, don't use a later camera frame for a clock comparison.
        n=31 if name.startswith('early') else 32
        for b in (1,2) if scan else (2,):
            if n==31 and b==1:continue
            rem=n-1-10-b
            for a in range(1,rem+1) if scan else (1,rem):
                for v in ('R','L') if scan else ('R',):
                    tail=['1,U,X',f'{13+b},U',f'{a},{v},J']
                    if a<rem:tail.append(f"{rem-a},{'L' if v=='R' else 'R'},J")
                    add((name,'body',b,a,v),pre+tail)
    out={}
    for beg in range(0,len(tasks),80):
        for k,z in zip(keys[beg:beg+80],runs(tasks[beg:beg+80]),strict=True):
            name,kind,*code=k
            p=z['player'];u=p['Position'][0];ft=z['frames'][-1][0]
            t=z['time']//170000
            if kind=='start':
                check=z['room']=='10a' and p['Position'][1]==-2320 and p['Speed'][1]>=0 and p['dashAttackTimer']<=0 and p['varJumpTimer']<=0 and p['dashCooldownTimer']<=0 and p['dashRefillCooldownTimer']<=0 and p['forceMoveXTimer']<=0 and p['lastLiftSpeed']==p['currentLiftSpeed']==[0,0] and p['wallSpeedRetentionTimer']<=0 and p['wallBoostTimer']<=0
                need(check and t==rows[name]['slatPaidAt'] and str(u)==name.split('-')[1],('slat is not the claimed price source',name,t,ft,z['room']))
                ry=p['movementCounter'][1]
                need(-.5<=ry<-.251 if name.startswith('early') else -.249<=ry<=.5,(name,ry))
                out[name]=dict(inputRef=name,actualOrigin=[t,ft,u,p['movementCounter'],p['Speed']],
                               local=31 if name.startswith('early') else 32,exits={})
            else:
                v=out[name];arr=[e for e in z['events'] if e[1]=='room']
                need(t==v['actualOrigin'][0]+v['local'] and arr[-1]==[ft,'room','11'] and p['dashAttackTimer']<=0,(name,k,'wrong terminal',t,arr[-1:]))
                dst=v['exits'];dst.setdefault(str(u),[code,p['wallSpeedRetentionTimer'],p['wallSpeedRetained']])
    return out

if __name__=='__main__':
    z=candidates();res=runfilms(z)
    print([(k,v['actualOrigin'][0],v['actualOrigin'][3][1],v['local'],list(v['exits'])) for k,v in res.items()])
    (HERE/'control-words.json').write_text(json.dumps(z,separators=(',',':'))+'\n',encoding='utf-8')
~~~~~~

<a id="src-wide-py"></a>
## wide.py

[回到本节](README.md)

~~~~~~python
"""Previously visited / fractional 10a. Do not use the clean signed
register lemma here. Isolate when an inherited boost can last be read."""
from envelope import need
from relax import up,down
def wider(old,prior):
    a=old['geometry']['surfaces'];allground=list(map(int,a['back']['grounds']))
    # F >= -2216 on either aperture or new local reload. Tile-foot ceil(F)
    # moves by the integer Actor displacement. For the first climb charge
    # a full 6 ordinary pixels even when the old lift is still present.
    z=-2217;first=[z]
    while z>-2336:z=up(z,6,[-2216,-2336],True);first.append(z)
    # Falling authority in this chamber is <=240 even for inherited
    # lift, whose *vertical* component is never positive. Give a surface
    # at EVERY multiple of 8, not only the integer-route tested ones.
    d=-2335;middle=[d]
    while d<-2273:d=down(d,4,range(-2424,-2176,8),[],True,True);middle.append(d)
    # Even if the latest high was at the first possible sample, at t=24
    # a body that has since been dropping at the loose 8px/tick cap is
    # STILL too high for the hood. If high occurs after 24 start THERE.
    t0=len(first)-1
    lim=-2336+max(0,24-t0)*8
    need(lim<-2296-5 and not any(-2295<=j<=-2270 for j in allground) and
         not any(-2295<=j<=-2270 for j in a['back']['slats']),'old boost can re-arm below')
    # Reachable from last UP: ten completed Actor reads erase lift,
    # latest charged WB variable hold is at most .25 (14 more reads).
    # Past t24 a stale vy < -240 can persist, but not reappear in Normal
    # after slowing. On the compulsory descent there is an entire band
    # with no possible floor magnet, slat, warp, or downward lift; a
    # still-rising <-240 main movement cannot cross this band downwards.
    q=-2274;last=[q]
    while q>-2410:q=up(q,4,[-2320],True);last.append(q)
    need(prior['interior']['highSampleAtMost']==-2336 and prior['interior']['lowSampleAtLeast']==-2273 and
         prior['interior']['rates']['other']['paid']==80 and t0>=20,'old basis')
    times=[len(x)-1 for x in [first,middle,last]]
    return dict(first=first,middle=middle,last=last,bodyParts=times,lateHotFootAtMost=lim,
                fractionalNecessaryExitCeil=-2410,paid=sum(times)-2+37)
~~~~~~

<a id="src-winch-py"></a>
## winch.py

[回到本节](README.md)

~~~~~~python
"""Disjoint first-12 / first-12a path bills. An early *freshly loaded*
elevator cannot start at its top. Its Y and future tracking movement are
indexed by the SAME position in the first stroke."""
import math,sys,json,subprocess
from fractions import Fraction as Q
from envelope import ROOT,need,box,runs
from relax import up
sys.path.insert(0,str(ROOT/'optimality/bubblegate'))
from gates import owners

def east(rs,F,attrs):
    a=rs['12'];l,t,w,h=(a[k] for k in ('x','y','width','height'));b=t+h
    prev=json.loads((ROOT/'optimality/forkcut/certificate.json').read_text(encoding='utf-8'))
    need(prev['room11']['directNormalSocket12']['x']==[[3436,3452]] and
         prev['room11']['directNormalSocket12']['foot']==[-2690,-2685],'old upper inlet')
    fruits=[e for e in a['entities'] if e['type']=='fallingBlock']
    need({e['type'] for e in a['entities']}=={'spikesUp','spikesLeft','jumpThru','fakeWall','fallingBlock'} and
         not a['triggers'] and a['spawns']==[[3440,-2696],[3816,-2720],[3440,-2856]],'room12 intake')
    starts=set()
    for x in range(3435,3454):
        for y in range(-2692,-2682):
            starts.add(tuple(min(a['spawns'],key=lambda p:(p[0]-x)**2+(p[1]-y)**2)))
    need(starts=={(3440,-2696)} and len(fruits)==3 and max(e['x']+e['width'] for e in fruits)<=3616,'reset/warp')
    # Prior to any possible falling motion the initial rock separates
    # east from west. For an arbitrarily fast side-sweep, the dispatch
    # frame must still contain the whole body vertically in old room 12.
    need(box(3568,-2752,8,b+16+2752)<=F and box(3816,t-24,16,-2792-(t-24))<=F,'pillar and side plug')
    need(not attrs['12'].get('disableDownTransition') and all(
         box(x,b-20,8,32)<=F for x in (l,l+w-8)),'side/bottom clamps')
    dc=[]
    for x in range(l+4,l+w-3):
        for f in range(b+1,b+10):
            for ht in (6,11):
                if box(x-4,f-ht,8,ht)&F:continue
                need(not box(x-4,f+4-ht,8,ht)&F and all(owners(rs,x+k,j)==['11'] for k in (0,1)
                     for j in range(math.floor(f-1-ht/2+12),math.floor(f-ht/2+12)+1)),'uncommitted bottom')
                need(all(not(e['x']-5<=x<=e['x']+e['width']+5) for e in fruits),'moving stopper')
                dc.append(x)
    need(runs(dc)==[[3436,3452]],'unexpected hole')
    # Even assuming a trigger on the FIRST scene read, its .2 shake
    # must precede translation. Budget 2 extra entity reads. No block
    # has a rider or a remote activation in the entry camera. A moved
    # block from before a local reload is not imported into a new room.
    z=-2697;feet=[z]
    while z>-2752:z=up(z,6,[-2696,-2808],True);feet.append(z)
    n=len(feet)-1
    need(n+2<13,'cannot ignore early fall')
    return dict(physicalSidePlug=[3816,t-24,16,-2792-(t-24)],floorFirstDown=runs(dc),
                firstDownPoses=len(dc),entryOrResetFootAtLeast=-2696,optimisticFirstFeet=feet,
                firstBody=n,firstPaid=n-2+37,sideReadyFootAtLeast=-2808)

def positions():
    raw=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(ROOT/'optimality/gateway/zipaudit.ps1')],
                   check=True,capture_output=True,text=True,timeout=25).stdout)
    # Home is integer. Permit both sides of round-to-even and library
    # interpolation error; do not use a fitted curve from gameplay.
    phases=[]
    for row in (v for v in raw if v['s']==2):
        u=64*Q(row['e']); d=Q(1,64)
        phases.append(list(range(math.ceil(u-Q(1,2)-d),math.floor(u+Q(1,2)+d)+1)))
    need(len(phases)==31 and phases[0]==[0] and phases[-1]==[64],'wrong stroke')
    return phases

def climb(rs,ph,start):
    a=rs['12a'];sl=sorted({e['y'] for e in a['entities'] if e['type']=='jumpThru'})
    cars=[(e['x'],e['y'],e['width'],e['height'],e['nodes']) for e in a['entities'] if e['type']=='zipMover']
    need(cars==[(3840,-2816,16,24,[[3896,-2816]]),(4104,-2840,24,32,[[4104,-2904]])]
         and a['spawns']==[[3832,-2720]] and len([e for e in a['entities'] if e['type']=='spring'])==1 and
         [(e['x'],e['y']) for e in a['entities'] if e['type']=='spring']==[(3872,-2736)] and
         set(e['type'] for e in a['entities'])=={'spikesUp','wire','jumpThru','zipMover','spring'},'winch/spring')
    need(start>=-2828,'starved early-fork branch')
    # Even credit a vertical-car supply at its actual current top -12
    # and a further 7 of stale tracker. Horizontal car and static spring
    # never supply a higher origin. On the last contact forget all
    # earlier accumulated player rise. Only tracked motion can follow.
    D={};layers=[]
    for t in range(1,40):
        # t+3 raw scene reads, charge only FOUR of the positive .1s startup
        # wait. Delayed start is arbitrary. Can hold or advance up to two
        # reads between body samples; cumulative phase still bounded.
        ixlim=min(30,max(0,t+3-4))
        for j in range(ixlim+1):
            for u in ph[j]:
                k=(j,u);D[k]=min(D.get(k,0),-2840-u-12-7)
        N={}
        for (j,u),y in D.items():
            for i in range(j,min(j+2,ixlim)+1):
                for v in ph[i]:
                    if v<u:continue
                    d=v-u
                    out=min(up(y-q,6,sl,True)-(d-q) for q in range(d+1))
                    N[i,v]=min(N.get((i,v),0),out)
        D=N;best=min(D.values());layers.append([t,ixlim,max(v for i,v in D),best])
        if best<=-3019:break
    n=len(layers)
    need(best<=-3019 and n+3<30+28,'return stroke or unpriced horizon')
    return dict(firstCarReads=ph,staleGift=7,body=n,paid=n-2+37,
                layerMinimumFeet=layers,slats=sl)
~~~~~~
