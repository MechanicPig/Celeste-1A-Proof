# turngate · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[TurnGate.lean](TurnGate.lean)

- [check.py](#src-check-py)
- [chimney.py](#src-chimney-py)
- [emit.py](#src-emit-py)
- [relax.py](#src-relax-py)
- [turngeom.py](#src-turngeom-py)
- [westlabels.py](#src-westlabels-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Offline proof regeneration. Never sends gameplay inputs to the bridge."""
import argparse,hashlib,importlib.util,json,os,sys,tempfile
from pathlib import Path
from turngeom import HERE,ROOT,KB,read,sh,need,atlas,evidence,inner,old_lift,f32
from relax import compute
from westlabels import price
from chimney import table,holds,value
from emit import emit

def source():
    strings={'Player':['dashCooldownTimer = 0.2f;', 'dashRefillCooldownTimer = 0.1f;',
        'varJumpTimer = 0.25f;', 'Speed.X = 170f * (float)dir;', 'Speed.Y = -160f;',
        'Speed.X += 40f * (float)moveX;', 'Speed.Y = Math.Min(Speed.Y, varJumpSpeed);',
        'Speed.Y = Math.Min(Speed.Y, -120f);','Speed.Y *= 0.2f;', 'MoveVExact(-i);',
        'wallSpeedRetentionTimer = 0.06f;', 'wallSpeedRetained = Speed.X;',
        'Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained)','Speed.X = wallSpeedRetained;',
        'hopWaitXSpeed = (float)Facing * 100f;', 'beforeDashSpeed = Speed;',
        'speed.X = beforeDashSpeed.X;', 'Speed.X *= 1.2f;', 'Speed.X *= 1.25f;',
        'Dashes = Math.Max(0, Dashes - 1);','DashDir = Vector2.Zero;',
        'MoveV(-40f * Engine.DeltaTime);','MoveVExact((int)(entity.Top - Bottom))','MoveVExact(3);',
        'if (Speed.Y == 0f && Speed.X != 0f)', 'if (Speed.X >= -0.01f)',
        'Position += new Vector2(k, -1f);','yield return 0.15f;',
        'Speed.Y = Calc.Approach(Speed.Y, target, 900f * num7 * Engine.DeltaTime);'],
      'Actor':['public float LiftSpeedGraceTime = 0.16f;','Math.Round(movementCounter.Y, MidpointRounding.ToEven)',
          'movementCounter.Y -= num;', 'LiftSpeed = Vector2.Zero;', 'liftSpeedTimer -= Engine.DeltaTime;'],
      'Level':['player.CenterY < (float)bounds.Top','Session.MapData.CanTransitionTo(this, player.Center - Vector2.UnitY * 12f)'],
      'Refill':['new Hitbox(16f, 16f, -8f, -8f)','respawnTimer = 2.5f;'],
      'Spikes':['new Hitbox(size, 3f, 0f, -3f)','new Hitbox(3f, size)'],
      'Solid':['entity.LiftSpeed = LiftSpeed;']}
    out={}
    for n,ss in strings.items():
        f=KB/(n+'.cs');src=f.read_text(encoding='utf-8-sig')
        need(all(s in src for s in ss),(n,[s for s in ss if s not in src]));out[n]=sh(f)
    return out

def films():
    sys.path.insert(0,str(ROOT/'optimality/bubblegate'))
    from tape_search import expand,pack,wslpath
    from upseam import runs
    D=ROOT/'fork1/race_resume';base=D/'10a.state';tape=D/'10a.plan'
    s=expand(read(tape)['inputs'])
    def req(seq):return dict(inputs=pack(seq),time=True,rows='last',player=True,stop_on_room=True)
    def prefix(t):return s[:t-3145]
    events=[3172,3235,3254,3255,3281]
    times=list(range(3332,3347));words=['L,J','R,J','J']
    rr=runs([dict(state=wslpath(base))]+[req(prefix(t)) for t in events+times]+
        [req(prefix(t)+[w]*19) for t in times for w in words])
    real=[]
    for t,z in zip(events,rr[1:]):
        p=z['player'];real.append([t,*p['Position'],p['Dashes'],p['Speed'],p['wallSpeedRetentionTimer']])
    need(real[0][1]==3884 and real[1][1]>=3894 and real[1][2]<=-2344 and
        real[2][1]>3828>=real[3][1] and real[2][2]<=-2344 and real[3][2]<=-2339 and
        real[4][1]<=3744 and real[4][2]>=-2273,'film does not realize ordered gates')
    vals=[];start=1+len(events);replies=rr[start+len(times):]
    for i,(t,z) in enumerate(zip(times,rr[start:])):
        p=z['player'];x,y=p['Position'];r=f32(p['movementCounter'][1])
        need(p['Speed'][1]==p['varJumpSpeed']==-160 and not p['Dashes'] and
            not p['dashAttackTimer'] and not p['jumpGraceTimer'] and
            p['currentLiftSpeed']==p['lastLiftSpeed']==[0,0] and
            3708<=x<=3724 and -2410<=y<=-2364,'not a cold WB source')
        h=holds(p['varJumpTimer']);ns=value(y,r,h);need(ns==[3349-t],'source not in exact cell')
        ends=[]
        for j in range(3):
            u=replies[3*i+j];v=u['player']
            need(u['stop']=='room' and u['detail']=='11' and u['frames'][-1][0]==3349 and
                 u['time']-z['time']==ns[0]*170000,'uniform construction differs')
            ends.append([*v['Position'],v['wallSpeedRetentionTimer'],v['wallSpeedRetained']])
        vals.append(dict(frame=t,startXY=[x,y],remY=r,holds=h,minBody=ns[0],outgoing=ends))
    need(len(set(q[0] for q in vals[0]['outgoing']))>1,'no unequal endpoint control')
    return dict(start=sh(base),input=sh(tape),orderedBodyReadings=real,heldWords=words,localOptima=vals)

def main(write):
    prev=ROOT/'optimality/bubblegate/certificate.json';bb=read(prev);m,rs,attrs,F=atlas()
    from mapaudit import verify
    need(verify(m,attrs,F)==read(ROOT/'optimality/gateway/certificate.json')['geometry'],'changed atlas')
    need(bb['bill']['lower']==965 and bb['bill']['dirtyToll']==80 and bb['cut']['required']==
         [['9b','10a'],['10a','11:E'],['11:E','12']],'changed prerequisite')
    ge=evidence(rs,F);cross=inner(rs,F);lift=old_lift(rs,F);ex=table(rs,F)
    frontier=next(v for v in read(ROOT/'optimality/landmarks/certificate.json')['firstFrontiers']['10/10a']
                  if v['dest']=='10a')
    need(frontier['source']=='9b' and frontier['mode']=='U' and frontier['integerProvedBeforeThisFirstGate']
         and frontier['floorX']==[[3812,3828]] and frontier['readyFloorY']==[-2197,-2197],
         'different first upper seam')
    need(all(int(y)%8==0 for y in ge['surfaces']['back']['grounds']) and
         all(x%8==0 for x in ge['surfaces']['back']['slats']),'inner crossing down-magnet floor')
    q=films();sources=source();rows={};old={};ms={}
    for name in ('old','ordinary','reset'):
        fees,meta=price(ge,cross,name,50)
        fee=8 if name=='reset' else 0
        rows[name]=compute(ge,name,(fees,meta),fee,keep=True)
        old[name]=compute(ge,name,resetFee=fee)
        ms[name]=meta
    clean=min(row['paid'] for row in rows.values())
    parts=[213,502,min(clean,74+80),54,37,47,13]
    g=sum(parts)
    need(g>965 and g<2887 and rows['old']['paid']>old['old']['paid'],'no independent fold improvement')
    bill=dict(parts=parts,lower=g,lowerMillis=g*17,cleanToll=clean,upper=2887,minSameRoomReloadFeeCharged=8,
              oldDirtyToll=80,extraDoors=74)
    obj=dict(basis=sh(prev),sources=sources,inlet=frontier,geometry=ge,separator=cross,oldLift=lift,west=ms,
        withFold=rows,withoutFold=old,exact=ex,witness=q,bill=bill,liveAdvanced=False)
    txt=json.dumps(obj,ensure_ascii=False,indent=1)+'\n'
    code=emit(inner(rs,F,True),ex,bill)
    l=ROOT/'optimality/endvalue/check.py';sp=importlib.util.spec_from_file_location('turnlean',l)
    mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod)
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        f=Path(tmp)/'TurnGate.lean';f.write_text(code,encoding='utf-8');print(mod.lean([f],os.environ.copy()))
    fn=HERE/'certificate.json';ln=HERE/'TurnGate.lean'
    if write:fn.write_text(txt,encoding='utf-8');ln.write_text(code,encoding='utf-8')
    need(read(fn)==json.loads(txt) and ln.read_text(encoding='utf-8')==code,'receipt mismatch')
    print('min clean bill by entry/old attack or reload:',[rows[n]['paid'] for n in rows])
    print('exact terminal intervals:',ex['numberOfExactOpenCells'],'first canary',q['localOptima'][0])
    print('chapter',parts,'=',g,'..',2887)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');main(p.parse_args().write)
~~~~~~

<a id="src-chimney-py"></a>
## chimney.py

[回到本节](README.md)

~~~~~~python
"""Exact (lower=construction) interior values; not an exact price from
the entrance of 10a, still less a claim about the complete chapter."""
from fractions import Fraction as Q
from turngeom import need,f32,box,runs
from relax import up
EPS=Q(1,1024)
def rise(h,n):
    j=max(0,n-h)
    return Q(320*n-15*j*(j+1),120)

def holds(timer):
    d=f32(.0166667);t=f32(timer);h=0
    while True:
        t=f32(t-d)
        if t<=0:return h
        h+=1

def value(f,r,h):
    dist=Q(f)+Q(r)+Q(4821,2)
    return [n for n in range(1,h+4) if rise(h,n-1)+EPS<dist<rise(h,n)-EPS]

def table(rs,F):
    dt=Q(f32(.0166667))
    rr=rs['10a'];ns=rs['11']
    a=range(3708,3725);ys=range(-2414,-2357)
    for y in ys:
        need([x for x in range(rr['x']+4,3746) if not box(x-4,y-11,8,11)&F]==list(a),'not a clear shaft')
    need(all(ns['x']<=x<ns['x']+ns['width'] and ns['y']<y-Q(11,2)-12<ns['y']+ns['height']
             for x in a for y in range(-2414,-2410)),'different UP receiving room')
    need(all(e['x']>=3749 or e['y']>=-2320 for e in rr['entities']),'upper shaft authority')
    # Buying ANY left-slat interaction is too late even if all future
    # steps become UP casts. West/east excursions require the even lower
    # hood and obey the same comparison on the return. No free reset.
    y=-2333
    for i in range(17):y=up(y,4,[-2320],True)
    need(y>-2411 and -2360-16*3>-2411,'insufficient detour screen')
    # Binary32 errors: gravity, integration, two residue/round operations
    # per update. Away from half-pixel ties we need NOT model a favourable
    # tie-break. Permit four gravity applications, even though only 3 are
    # used. Slower alternatives are only compared through update n-1.
    g=Q(f32(900*float(dt)))
    vError=4*(abs(g-15)+Q(1,2**16))
    per=160*abs(dt-Q(1,60))+vError*dt+Q(3,2**21)
    need(holds(.25)==14 and 17*per<EPS and 130*dt>2 and
         all(rise(h,n)>rise(h,n-1)+2*EPS for h in range(15) for n in range(1,h+4)),
         'timer or fixed-point enclosure')
    cells=[]
    for h in range(15):
        for n in range(1,h+4):
            lo=rise(h,n-1)+EPS;hi=rise(h,n)-EPS
            # Units 1/15360 pixel. d = F+r+2410.5, OPEN intervals.
            need((lo*15360).denominator==(hi*15360).denominator==1,'cell unit')
            cells.append([h,n,int(lo*15360),int(hi*15360)])
    return dict(startX=[3708,3724],startF=[-2410,-2364],timerBuckets=15,unit=15360,
                detourBestAfter17=y,floatErrorTimes17=str(per*17),
                numberOfExactOpenCells=len(cells),cells=cells)
~~~~~~

<a id="src-emit-py"></a>
## emit.py

[回到本节](README.md)

~~~~~~python
import json
def emit(masks,table,bill):
    p,s=masks
    cells=table['cells']
    text="""import Init
set_option maxRecDepth 200000
set_option maxHeartbeats 15000000
namespace TurnGate
"""
    # Distinct actual neighbours, NOT a Cartesian product of the row
    # masks. Repeatedly reducing a 249-entry Array literal inside a
    # kernel decision needlessly costs multiple GB.
    cs=sorted({(s[i],p[j],s[j],int(i<=88),1 if i==j else 5)
               for i in range(len(s)) for j in range(max(i-1,0),min(i+2,len(s)))})
    text+=f"""def lowBits (k : Nat) : Nat := (1 <<< k)-1
def west : Nat := lowBits {3828-3676+1}
def east : Nat := (lowBits {3992-4-3676+1}) - west
def expand (v r : Nat) : Nat := ((List.range (r+1)).foldl
  (fun a k => a ||| (v <<< k) ||| (v >>> k)) 0)
def adj (v clip r : Nat) : Nat :=
  if clip == 1 then expand (v &&& west) r ||| (expand v r &&& east)
  else expand v r
def neighbours : List (List Nat) := {json.dumps(cs)}
def closed : List Nat → Bool
  | [src,dstFree,dst,clip,r] =>
     let v := adj src clip r &&& dstFree
     (v &&& dst) == v && (src &&& lowBits {3744-3676+1}) == 0
  | _ => false
theorem closedRaster : neighbours.all closed = true := by decide
theorem starts : ((List.range 17).all (fun i => (({s[235]} : Nat) >>> (136+i)) &&& 1 == 1)) = true ∧
  (({s[216]} : Nat) >>> 148) &&& 1 = 1 := by decide
def climb (h n : Nat) : Nat := let j := n-h; (320*n - 15*j*(j+1))*128
def cells : List (List Nat) := {json.dumps(cells)}
def checkCell : List Nat → Bool
  | [h,n,l,r] => h ≤ 14 && 1 ≤ n && n ≤ h+3 &&
     l == climb h (n-1)+15 && r+15 == climb h n && l < r
  | _ => false
theorem ranges : cells.length = 150 ∧ cells.all checkCell = true := by decide
theorem openCell (d lo hi witness upper : Int)
  (hl : lo+15 < d) (hr : d < hi-15)
  (actualEarly : upper ≤ lo+15) (actualHeld : hi-15 ≤ witness) :
  upper < d ∧ d < witness := by omega
theorem chapter (a b c e p q v : Nat) (A : 213 ≤ a) (B : 502 ≤ b)
  (C : {bill['cleanToll']} ≤ c ∨ 74+80 ≤ c) (E : 54 ≤ e) (P : 37 ≤ p)
  (Q : 47 ≤ q) (V : 13 ≤ v) : {bill['lower']} ≤ a+b+c+e+p+q+v := by omega
#print axioms closedRaster
#print axioms starts
#print axioms ranges
#print axioms openCell
#print axioms chapter
end TurnGate
"""
    return text
~~~~~~

<a id="src-relax-py"></a>
## relax.py

[回到本节](README.md)

~~~~~~python
"""A forward Bellman inclusion, not a collection of controller macros.

F is the integer physical foot. In a rising leg the value stored is a
LOWER bound on floor(F+2*min(rY,0)+t/1000); in the falling leg it is an
UPPER bound on ceil(F+2*max(rY,0)-t/1000). t<150. This lets a repeated
4.000008 px dash cost 4 cells/tick without rounding away genuine motion.
"""
from turngeom import need
OUT,RETURN,SHAFT=range(3)
START,FREE=40,41  # pre-new-cast states, potentially with/without old WB
HI,LOW,EXIT=-2344,-2273,-2411

def surface(g,n):
    row=g['surfaces'][n]
    return tuple(map(int,row['refunds'])),tuple(map(int,row['grounds'])),tuple(row['slats']),tuple(row['ceilings'])

def up(z,v,sl,fast):
    # z is favourable: actual foot >= z (not <= z). Any admissible slat
    # edge first repays the distance to its height, then takes the local
    # impulse. Give all dash orientations the alignment, even an up dash.
    base=z
    for s in sl:
        if z<=s+19:base=min(base,max(z-1,s-2))
        if fast and z<=s+8:base=min(base,max(z-7,s-2))
    return base-v

def down(z,cap,grounds,ceils,corner,snap):
    base=z
    for s in grounds:
        if snap and z>=s-3:base=max(base,min(z+3,s+1))
    q=base+cap
    if corner:
        # Downward H corner replaces the main vertical motion (vy == 0).
        for c in ceils:
            if base>=c-4:q=max(q,min(base+4,c+1))
    return q

def add(d,k,v):
    if k not in d or (v>d[k] if k[0]==RETURN else v<d[k]):d[k]=v

def compute(g,kind='old',foldInfo=None,resetFee=0,upper=141,keep=False,hood_values=False):
    """foldInfo supplies projected horizontal lower bounds at the actual
    ridge time, charge and cooldown; post-horizon fees use an infinite
    speed gift, not an extrapolation from the early cells."""
    s=[surface(g,n) for n in ('out','back','shaft')]
    history=[];ridges={};lows={};end=None
    # Key stage, raw body updates since latest F0 (capped), held charge,
    # available crystal, falling-leg age (capped), live down-fast lease.
    # No new dash is disabled by guessing actual facing/aim/stamina.
    a=FREE if kind in ('ordinary','reset') else START
    root=-2217 if kind=='reset' else -2198
    d={(OUT,a,1,1,0,0,0):root}
    for t in range(1,upper+1):
        nxt={};hls=[None]*3
        for (p,a,c,j,fall,dfast,owed),z0 in d.items():
            floors,gr,sl,ce=s[p];rising=p!=RETURN
            pre=[(z0,c)]
            # Real refill tests precede StateMachine's current update. Do
            # NOT give the earlier best height and a slat recharge at once.
            if not c and (a>=5):
                for v in floors:
                    if (z0<=v if rising else z0>=v):
                        pre.append((max(z0,v-1) if rising else min(z0,v+1),1))
            for z,c1 in pre:
                ok=(a>=11 and c1 and (a<START or kind=='reset' or t>=11))
                for cast in range(1+int(bool(ok))):
                    fast=not cast and a<11
                    age=0 if cast else (a if a>=START else min(39,a+1))
                    cc=0 if cast else c1
                    # A fresh F0 has zero speed; its first DashUpdate is
                    # NEXT body read. It can nevertheless ground-snap.
                    # Cap 3 permanently after any cast or possible old WB.
                    cap=0 if cast else 4 if fast else 2 if a==FREE else 3
                    if rising:
                        v=up(z,cap,sl,fast)
                    else:
                        # At the first high sample the ongoing vy is <=48,
                        # or the first-high tick itself was primary upward/
                        # an H corner, whose vy<=0. Further ordinary reads
                        # can add at most gravity +15.0001. A real new
                        # down/diag launch *can* start at 240; keep that
                        # privilege until the end of this falling leg.
                        # A previous F0 may be due on the first down step;
                        # this is separately granted at the handoff below.
                        downCap=4 if dfast else min(4,(48+16*(fall+1)+59)//60)
                        if cast:downCap=0
                        v=down(z,downCap,gr,ce,fast,True)
                    nf=min(12,fall+1) if not rising else 0
                    nd=int(bool(dfast or cast)) if not rising else 0
                    post=[(v,cc,j)]
                    # Refill.Update may be before OR after Player.Update
                    # by scene order. A before-read is included by the
                    # separate same-layer pre-grant below.
                    if j and p!=SHAFT and (v<=-2300 if rising else v>=-2328):
                        post.append((max(v,-2328) if rising else min(v,-2300),1,0))
                    for w,e,jj in post:
                        def take(q):
                            add(nxt,(p,age,e,jj,nf,nd,max(0,owed-1)),q)
                        take(w)
                        if p==OUT and w<=HI:
                            # Transform between potentials at a COMPLETED
                            # first-high tick. No extra motion on an edge.
                            key=(age,e,jj)
                            if key not in ridges:ridges[key]=t
                            # While in an active old cast allow its full
                            # downward speed for free; this also covers
                            # snapping before its direction was chosen.
                            wait=0
                            if foldInfo is not None:
                                fees,meta=foldInfo
                                if t<=meta['horizon'] and (t,age,e,jj) not in fees:continue
                                wait=fees.get((t,age,e,jj),1)+meta['extraFall']
                            add(nxt,(RETURN,age,e,jj,0,int(age<11),wait),g['highFootAtMost']+1)
                        if p==RETURN and w>=LOW:
                            if owed>1:continue
                            key=(age,e,jj)
                            if key not in lows:lows[key]=t
                            add(nxt,(SHAFT,age,e,jj,0,0,0),LOW-1)
                        if p==SHAFT and w<=EXIT:end=t if end is None else end
        # A crystal may be picked up immediately before the next player
        # update, including following an earlier after-read miss. Regrant
        # on the CURRENT boundary; a real next F0 is therefore covered.
        for (p,a,c,j,f,b,h),z in list(nxt.items()):
            if j and p!=SHAFT and (z<=-2300 if p==OUT else z>=-2328):
                add(nxt,(p,a,1,0,f,b,h),max(z,-2328) if p==OUT else min(z,-2300))
        for k,v in nxt.items():
            p=k[0]
            if hls[p] is None or (v>hls[p] if p==RETURN else v<hls[p]):hls[p]=v
        history.append([t,*hls,len(nxt)])
        d=nxt
        if end is not None and not hood_values:break
    if hood_values:return lows
    need(end is not None and end<149,'horizon exhausted')
    def by_charge(am):
        return {str(c):min((t for (a,e,j),t in am.items() if e==c),default=None) for c in (0,1)}
    return dict(kind=kind,body=end,atRidge=min(ridges.values()),atHood=min(lows.values()),
                ridgeByCharge=by_charge(ridges),hoodByCharge=by_charge(lows),
                paid=end-2+37+resetFee,ridgeAgeChargeRecords=len(ridges),
                hoodAgeChargeRecords=len(lows),layers=history if keep else history[-3:])
~~~~~~

<a id="src-turngeom-py"></a>
## turngeom.py

[回到本节](README.md)

~~~~~~python
"""10a signed kinetic gates. Uses only the original map, not a recorded speed
distribution. All x/f enumerations here are for the clean integer upper seam."""
import sys,math,collections
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'optimality/forkcut'))
from geometry import box,overlaps,basin,runs,need
from mapaudit import KB,read,sh,atlas
from gategeom import f32
def evidence(rs,F):
    r=rs['10a'];L,T,W,H=[r[k] for k in ('x','y','width','height')];B=T+H
    S=basin(box(L,-2344,W,B+8+2344)-F,(3824//8,-2200//8))
    A=box(L,T-16,W,H+24)-F
    sp=[(e['x'],e['y']-3,e['width'],3) if e['type']=='spikesUp' else
        (e['x'],e['y'],3,e['height']) for e in r['entities'] if e['type'].startswith('spikes')]
    ju=[(e['x'],e['y'],e['width'],5) for e in r['entities'] if e['type']=='jumpThru']
    need({e['type'] for e in r['entities']}=={'spikesUp','spikesRight','refill','jumpThru'} and
         {e['type'] for e in r['triggers']}=={'cameraOffsetTrigger'},'review static chamber')
    facts={}
    # Low/right shore before first high, the whole return, and the final
    # left shaft after the last passage under stone column 3740.
    for n,Xs,rscope,ys in [('out',range(L+4,L+W-3),S,range(-2343,B+10)),
                          ('back',range(L+4,L+W-3),A,range(T-13,B+10)),
                          ('shaft',range(L+4,3745),A,range(T-13,B+10))]:
        floor=collections.defaultdict(set);charge=collections.defaultdict(set)
        left=collections.defaultdict(set);ceil=collections.defaultdict(set);sl=set()
        for x,f,h in product(Xs,ys,(6,11)):
            p=x-4,f-h,8,h;cells=box(*p)
            if cells&F or not (box(x-4,f-6,8,6)&rscope):continue
            down=x-4,f+1-h,8,h
            for j in ju:
                if overlaps(p,j) or overlaps(down,j):sl.add(j[1])
            if box(*down)&F or any(overlaps(down,j) and not overlaps(p,j) for j in ju):
                floor[f].add(x)
                if not any(overlaps(p,j) for j in sp):charge[f].add(x)
            if box(x-4,f-h-1,8,h)&F:ceil[f].add(x)
            if box(x-5,f-h,8,h)&F:left[x].add(f)
        facts[n]=dict(grounds={str(f):runs(xs) for f,xs in sorted(floor.items())},
            refunds={str(f):runs(xs) for f,xs in sorted(charge.items())},slats=sorted(sl),
            ceilings=sorted(ceil),leftStops={str(x):runs(fs) for x,fs in sorted(left.items())})
    walls=list(map(int,facts['out']['leftStops']))
    need(walls==[3812,3844,3860,3892,3900] and [int(f) for f in facts['out']['refunds']]==[-2336,-2216],
         'possible extra wall memory or alternative recharge')
    # If the old west register is BLOCKED at its read, pre-refund Speed.X
    # cannot be positive: a positive speed cancels the register instead.
    # A pending dash with a different arbitrarily fast launch is impossible
    # at that read (NormalEnd/ClimbEnd clear WSR before a fresh DashBegin;
    # F0 has zero velocity). Grant 100 hop, 250 lift, 325 and full gultra.
    maxBound=Q(6,5)*max(Q(5,4)*(260+250),170+250,100+40+250,240)
    dt=Q(f32(.0166667));primary=math.ceil(maxBound*dt+Q(1,1000))
    # Ordinary unduck wiggle, new ClimbBegin alignment, main H (+spare
    # corner step), ANY final upward/low-v ceiling correction.
    dx=1+2+primary+1+5;gate=3884;prior=max(c for c in walls if c<gate)
    need(dx<=23 and prior+dx<gate and gate-1+3<min(c for c in walls if c>=gate),'no one-check gap')
    # In particular a first-high sampled foot cannot get left of 3894:
    # slat pre-H corrections cannot reach -2344, grab/nudge enters Climb,
    # a horizontal corner ends that sweep and allows just ONE more pixel.
    # Check the slats which actually exist on the right side of the ridge.
    need(min(facts['out']['slats'])==-2336 and min(facts['shaft']['slats'])==-2320 and
         3900-6>=3894 and gate<3894,'ridge/turn chronological separation')
    return dict(surfaces=facts,blockedReadPositiveCap=float(maxBound),primaryEastPixels=primary,
                extraEastCover=dx,priorStop=prior,firstEastFilter=gate,firstFilterWestCap=325,
                highXAtLeast=3894,highFootAtMost=-2343,lowXAtMost=3744,lowFootAtLeast=-2273)

def old_lift(rs,F):
    # Between the old carrier and the first EAST crossing there are TWO
    # paid activity windows, not just the tiny lifespan within 10a.
    C=read(ROOT/'optimality/landmarks/certificate.json')
    cluster={'9','9b','9c'};inlet=C['source']['forkCastInlets']
    need(len(inlet)==1 and inlet[0][:3]==['8b','9','U'] and inlet[0][3]>=-2018,'bad cluster root')
    es=[e for s in cluster for e in rs[s]['entities']]
    cars=[e for e in es if e['type']=='zipMover']
    need(len(cars)==3 and all(e['y']==e['nodes'][0][1] for e in cars) and
        not any(e['type'] in ('fallingBlock','cassetteBlock') for e in es),'unexpected vertical carrier')
    sl=sorted({e['y'] for e in es if e['type']=='jumpThru'})
    anchors=[-2018]+[e['y']-12 for e in es if e['type'] in ('spring','zipMover')]
    need(min(anchors)==-2132 and min(rs[n]['y']+rs[n]['height']-6 for n in cluster)>=-2018,'camera/anchor')
    # F is integral on this first-fork prefix. Use 6 main, drift <=1;
    # generously force a horizontal slat alignment even on a pure U dash.
    # End the short window at the UP query, not the camera's -2197 target.
    y=min(anchors)-1;ys=[y]
    for _ in range(8):
        v=[y-6]
        for s in sl:
            if y<=s+18:v.append(max(y-7,s-9))
            if y<=s+8:v.append(max(y-13,s-8))
        y=min(v);ys.append(y)
    need(ys[7]>-2187 and C['source']['verticalLeaseHGainStrictlyGreaterTwice']==105,'old-lift reach')
    # A body must pass over the full low wall before it can cross 3884.
    # In the first four ordinary updates there is no new cast; old WB
    # gives at most 3 main +1 slat drift, with no positional moving solid.
    need(box(3832,-2216,24,32)<=F and -2197-4*(3+1)>-2216,'no early east sweep')
    # One-sided old assignment or request may straddle an Actor.Update.
    # Donate both edge reads in the outgoing burst; the first FOUR of
    # the five subsequent 10a player updates have finished Actor.Update
    # before even the beginning of the fifth. That is 6+4 full decrements.
    need(8+5-3>=10,'old lease not spent')
    return dict(supplierFoot=min(anchors),slatYs=sl,optimisticFeet=ys,bodyUntilUpAtLeast=8,
                first10aToFilterAtLeast=5,oldXAtFilter=0,
                wholeDecrementsEvenGivingEdges=8+5-3)

def inner(rs,F,masks=False):
    """A separator of the integer *body* graph. Unlike a single column
    of solid tiles this accounts for going around one end of the ridge."""
    r=rs['10a'];l,t,w,h=(r[k] for k in ('x','y','width','height'));b=t+h
    P={(x,y) for x in range(l+4,l+w-3) for y in range(t-16,b+9)
       if not box(x-4,y-6,8,6)&F}
    # Diagonal corner correction is a DIRECT assignment. Include BOTH
    # signs vertically and all dx <=5, checking only its free endpoints.
    steps=[(dx,dy) for dy in (-1,1) for dx in range(-5,6)]+[(-1,0),(1,0)]
    S={(x,-2197) for x in range(3812,3829)}|{(3824,-2216)}
    barrier=3828
    reject=lambda x,y,xx,yy:x>barrier>=xx and y<=-2344
    need(S<=P,'inner initial')
    q=collections.deque(S);borders=set()
    while q:
        x,y=q.popleft()
        for dx,dy in steps:
            v=(x+dx,y+dy)
            if v not in P:continue
            if reject(x,y,*v):borders.add((x,y,*v));continue
            if v in S:continue
            S.add(v);q.append(v)
    need(not any(x<=3744 or y<=t-10 or x==l+w-4 for x,y in S) and borders,'inner not a separator')
    # A visit to the cut MUST be after the first right-hand ridge: its
    # foot already reached -2344 and it is too far west to be the first
    # high completed update or any subsequent 5px correction on it.
    # After this first cut hit: if during primary H, the ONLY further
    # downward requests are a horizontal corner (<=4, vy=0) OR main V
    # (<=5 incl corner slip). Pre-H the 3-pixel magnet cannot carry a
    # foot across -2344: every solid/slat top is a multiple of 8. A
    # direct upward ceiling correction during primary V finishes its sweep.
    trials=sorted(borders)
    need(all(3829<=v[0]<=3833 and v[1]<=-2344 for v in trials),'edge probe')
    if masks:
        def rows(s):
            out=[0]*(b+9-(t-16))
            for x,y in s:out[y-(t-16)]|=1<<(x-(l+4))
            return out
        return rows(P),rows(S)
    return dict(line=barrier,priorFootAtMost=-2344,poses=len(P),unreachedIfRemoved=len(P)-len(S),
                reachable=len(S),leftmostReach=min(x for x,y in S),border=len(trials),
                borderExtrema=[min(v[0] for v in trials),max(v[0] for v in trials),
                               min(v[1] for v in trials),max(v[1] for v in trials)],
                maxEndF=-2344+5,westFromHigh=3894-barrier)
~~~~~~

<a id="src-westlabels-py"></a>
## westlabels.py

[回到本节](README.md)

~~~~~~python
"""Westgoing speed is priced, not imported from the best rightgoing film.
All motion keys here are over-approximations; INF is genuine infinity.
"""
from relax import START,FREE,HI,LOW,up,down,surface
from turngeom import need
from functools import lru_cache
INF=10000

def bound(u):
    return INF if u>2485 else 325+40*max(0,(u-325+39)//40)

def scaled(u):
    # Round the actual binary32 product OUTWARD. At finite bins the
    # margin is much larger than one floating-point rounding error.
    return bound((12001*u+9999)//10000)

def add(d,k,z):
    if k not in d or z<d[k]:d[k]=z

def prune(d):
    groups={}
    for (a,c,j,m,u),z in d.items():groups.setdefault((a,c,j,m),[]).append((u,z))
    o={}
    for key,pairs in groups.items():
        mz=0
        for u,z in sorted(pairs,reverse=True):
            if z<mz:o[(*key,u)]=z;mz=z
    return o

@lru_cache(None)
def fold(u,a,mark,dist):
    """Time to touch the inland directed edge, not time to END a sweep
    at its x. Side excursions and non-zero x remainder are admitted.
    Component maxima for speed and distance MAY have different witnesses:
    using them together only makes this a cheaper, optimistic bill."""
    d={(a,mark):(u,0)}
    for k in range(1,16):
        n={}
        for (age,m),(b,x) in d.items():
            for cast in range(1+int(age>=11)):
                an=0 if cast else min(39,age+1)
                # Give every non-F0 a west jump, even in a live U dash;
                # give any fresh cast a charge without testing support.
                if cast:offers=[(b,1,3)]  # no primary displacement
                else:
                    w=bound(b+40);offers=[]
                    for mul in range(1+m):
                        v=scaled(w) if mul else w
                        # 1 for unduck wiggle, 5 for any V corner. An H
                        # corner replaces ONE blocked main-H pixel. A
                        # ClimbBegin aligns <=2 but has no main H.
                        dx=dist if v==INF else (v*1666671+100000+99999999)//100000000+6
                        offers.append((v,m and not mul,dx))
                for v,mm,dx in offers:
                    t=x+dx
                    if t>=dist:return k
                    key=(an,int(mm));old=n.get(key,(0,0))
                    n[key]=(max(old[0],v),max(old[1],t))
        d=n
    raise ValueError('no relaxed fold crossing')

def price(g,inner,kind='old',horizon=55):
    refunds,grounds,sl,_=surface(g,'out')
    grounds=tuple(sorted(set(grounds)|{HI})) # even allow the top on the crossing tick
    # 'pump' grants +40 to the fastest usable WEST register. Actual
    # Jump/ClimbJump assigns vy=-105, so cannot simultaneously take a
    # 4px up-dash main step. Both orderings of a ground-based x1.2:
    # (i) ground observed before input; (ii) collided at end of motion.
    # The shadow value need not dominate the body west of the signed
    # gate: it is monotone >=325 and the real bank is <=325 AT the gate.
    a=FREE if kind in ('ordinary','reset') else START
    d={(a,1,1,1,325): -2217 if kind=='reset' else -2198}
    toll={};summary=[];active=[];groups=[]
    for t in range(1,horizon+1):
        nxt={};this={};db={}
        for (a,c,j,m,u),z0 in d.items():
            pre=[(z0,c)]
            if not c and a>=5:
                pre.extend((max(z0,s-1),1) for s in refunds if z0<=s)
            for z,c1 in pre:
                ok=c1 and a>=11 and (a<START or kind=='reset' or t>=11)
                for cast in range(1+int(bool(ok))):
                    fast=not cast and a<11
                    an=0 if cast else a if a>=START else min(39,a+1)
                    cn=0 if cast else c1
                    cap=0 if cast else 4 if fast else 2 if a==FREE else 3
                    for pump in range(1+int(not cast)):
                        v=min(2,cap) if pump else cap
                        z1=up(z,v,sl,fast);u1=bound(u+40*pump)
                        opt=[(z1,u1,1 if cast else m)]
                        if not cast and m:
                            atfloor=[]
                            for s in grounds:
                                if z<=s:atfloor.append(up(max(z,s-1),v,sl,fast))
                                if z1<=s:atfloor.append(max(z1,s-1))
                            if atfloor:opt.append((min(atfloor),scaled(u1),0))
                        for zz,uu,mm in opt:
                            post=[(zz,cn,j)]
                            if j and zz<=-2300:post.append((max(zz,-2328),1,0))
                            for w,e,jj in post:
                                add(nxt,(an,e,jj,mm,uu),max(w,HI))
                                if w<=HI:
                                    k=(t,an,e,jj)
                                    v=fold(uu,an,mm,inner['westFromHigh'])
                                    if k not in toll or v<toll[k]:toll[k]=v
                                    this[(an,e,jj,mm)]=max(uu,this.get((an,e,jj,mm),0))
                                    db[v]=max(db.get(v,0),uu)
        # An unspent crystal is also available immediately BEFORE the
        # next core update when inside its actual contact band.
        for (a,c,j,m,u),z in list(nxt.items()):
            if j and z<=-2300:add(nxt,(a,1,0,m,u),max(z,-2328))
        d=prune(nxt);active.append(len(d))
        if this:
            summary.append([t,min(db),max(this.values()),len(this)])
            groups.append([t,[[k,db[k]] for k in sorted(db)]])
    s=surface(g,'back');f=inner['maxEndF']+1;feet=[f]
    while f<LOW:f=down(f,4,s[1],s[3],True,True);feet.append(f)
    return toll,dict(kind=kind,horizon=horizon,capByTick=summary,foldFeeByTick=groups,
               survivors=active,afterInnerFastestFall=feet,extraFall=len(feet)-1)
~~~~~~
