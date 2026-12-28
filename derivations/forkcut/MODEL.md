# forkcut · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[ForkCut.lean](ForkCut.lean)

- [check.py](#src-check-py)
- [geometry.py](#src-geometry-py)
- [kernel.py](#src-kernel-py)
- [prices.py](#src-prices-py)
- [witness.py](#src-witness-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Offline certificate rebuild. No real game/input, no simulator state editing."""
import argparse,json,os,sys,tempfile
from importlib.util import spec_from_file_location,module_from_spec
from geometry import HERE,ROOT,need,cork,separator
from prices import east,dual,gategraph
from fractions import Fraction as Q
import csv
from mapaudit import KB,read,sh,atlas,verify
D=ROOT/'fork1/race_resume'
def mod(n,p):
    s=spec_from_file_location(n,p);m=module_from_spec(s);s.loader.exec_module(m);return m
def source_guards():
    points={
      'CrumblePlatform':[': base(position, width, 8f','GetPlayerOnTop() != null','GetPlayerClimbing() == null',
                         'Collidable = false;'],
      'Solid':['return CollideFirst<Player>(Position - Vector2.UnitY)','CollideCheck(entity, Position + Vector2.UnitX)',
               'CollideCheck(entity, Position - Vector2.UnitX)','entity.MoveVExact(moveV, entity.SquishCallback, this)'],
      'Player':['if (Input.GrabCheck && !IsTired && !Ducking)','else if (CanUnDuck)','Position += new Vector2(-j, -1f)',
                'TrySquishWiggle(data, 3, 5)','if (!onGround && Ducking && CanUnDuck)',
                'if (CanUnDuck && Input.Jump.Pressed && jumpGraceTimer > 0f)','forceMoveXTimer = 0f;',
                'climbHopSolid = null;','MoveVExact((int)vector.Y)','MoveV(fromY - Bottom);',
                'new Hitbox(8f, 9f, -4f, -11f)','beforeDashSpeed','if (InControl && !Dead'],
      'Level':['Session.LevelData.Spawns.ClosestTo(to)','player.CollideFirst<RespawnTargetTrigger>()?.Target ?? player.Position',
               'player.Center - Vector2.UnitY * 12f','player.Position + Vector2.UnitY * 4f','player.Left = bounds.Left;'],
      'Spring':['Collider = new Hitbox(16f, 6f, -8f, -6f)','player.SuperBounce(Top);'],
      'ZipMover':['start = Position;','if (!HasPlayerRider())','2f * Engine.DeltaTime','0.5f * Engine.DeltaTime'],
      'JumpThru':['Collider = new Hitbox(width, 5f)']}
    out={}
    for f,keys in points.items():
        path=KB/(f+'.cs');s=path.read_text(encoding='utf-8-sig')
        need(all(k in s for k in keys),(f,[k for k in keys if k not in s]));out[f]=sh(path)
    return out
def controls():
    sys.path.insert(0,str(ROOT/'optimality/upseam'))
    from upseam import runs,wslpath
    from branch import expand,pack
    L=ROOT/'optimality/landmarks'
    alpha=lambda r:expand(read(D/(r+'.plan'))['inputs'])+['']*40
    a=pack(alpha('9b')+alpha('10a')+alpha('11'))
    w=read(L/'branch10-west.json')['inputs'];q=read(HERE/'to-11z.json')
    offered=[('east-reaches-12',a,'12',3437,-2685,516),('west-first-11',w,'11',3401,-2421,432),
             ('west-uses-11z',w+q['extra'],'11z',3347,-2480,609)]
    z=runs([dict(state=wslpath(D/'9b.state'))]+[dict(inputs=i[1],time=True,rows='last',stop_on_room=False,player=True)
              for i in offered]);ans={}
    with (D/'native_splits.tsv').open(encoding='utf-8-sig') as f:
        spl={v['room']:Q(v['entry_native_s'])/Q(17,1000) for v in csv.DictReader(f,delimiter='\t')}
    base=int(spl['9b'])
    for (key,_,n,x,y,k),r in zip(offered,z[1:],strict=True):
        need(r['room']==n and r['stop']=='done' and not r['transitioning'] and r['time']==170000*k and
             r['player']['Position']==[x,y] and [r['frames'][-1][0],'entered',n] in r['events'],('control',key))
        if n=='11z':need(r['events']==q['events'] and r['frames'][-1]==q['newFrame'],'optional receipt changed')
        ans[key]=dict(room=n,foot=[x,y],paidFrom9b=k,absolute=base+k)
    need(base==spl['9b']==1968 and base+516==spl['12']==2484,'native prefix time changed')
    orig=read(D/'result.json');need(orig['recorded_from_start'] and orig['valid'] and orig['completed'] and
             not orig['strict_target_met'] and orig['paid_game_ticks']==2887,'bad official reference')
    return dict(source=sh(D/'9b.state'),offers=ans,oldOfficial=sh(D/'result.json'))
def run(write):
    m,rs,attrs,F=atlas();L=read(ROOT/'optimality/landmarks/certificate.json')
    old=read(ROOT/'optimality/gateway/certificate.json')
    from motion import source_basis
    need(verify(m,attrs,F)==old['geometry'] and source_basis()==old['source'] and
         sh(ROOT/'optimality/gateway/certificate.json')==L['gatewayBasis'],'terrain/basis mismatch')
    c=cork(rs,F,L);g=separator(rs,F,attrs,L);cut=gategraph(L);u=east(rs);d=dual(rs,F,L);native=controls()
    mid=min(cut['westPrice'],u['paidDirect'],cut['indirectEastPrice'])
    parts=[L['pre'],d['pre'],mid,d['post'],L['tail']];lo=sum(parts)
    bill=dict(middle=mid,parts=parts,lower=lo,upper=2887,lowerMillis=17*lo,
        westFirst12AtLeast=native['offers']['west-first-11']['absolute']+cut['westPrice'])
    proof=dict(basis=sh(ROOT/'optimality/landmarks/certificate.json'),source=source_guards(),
               cork=c,room11=g,gate=cut,east=u,dual=d,replays=native,bill=bill,liveAdvanced=False)
    proof=json.loads(json.dumps(proof))
    lean=mod('fork_generated',HERE/'kernel.py').emit(g,u,d,bill)
    checker=mod('leanexe',ROOT/'optimality/endvalue/check.py')
    with tempfile.TemporaryDirectory(dir=HERE) as temp:
        f=Path(temp)/'ForkCut.lean';f.write_text(lean,encoding='utf-8');print(checker.lean([f],os.environ.copy()))
    dst=HERE/'certificate.json';src=HERE/'ForkCut.lean'
    if write:
        dst.write_text(json.dumps(proof,indent=1)+'\n',encoding='utf-8')
        src.write_text(lean,encoding='utf-8')
    need(read(dst)==proof and src.read_text(encoding='utf-8')==lean,'certificate mismatch')
    print('first fork:',cut['alternatives'],'optional door:',native['offers']['west-uses-11z'])
    print('west/east prices',cut['westPrice'],mid,'native west prefix cannot reach 12 before',bill['westFirst12AtLeast'])
    print('global',parts,lo,'..',bill['upper'],'paid ticks')
from pathlib import Path
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');run(p.parse_args().write)
~~~~~~

<a id="src-geometry-py"></a>
## geometry.py

[回到本节](README.md)

~~~~~~python
"""First-residency separator, not a flood fill on recorded player samples."""
from pathlib import Path
from itertools import product
import sys
HERE=Path(__file__).resolve().parent; ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'optimality/gateway'))
from mapaudit import need

def box(x,y,w,h):
    return {(i,j) for i in range(x//8,(x+w-1)//8+1)
                  for j in range(y//8,(y+h-1)//8+1)}
def overlaps(a,b):
    x,y,w,h=a;X,Y,W,H=b
    return x<X+W and X<x+w and y<Y+H and Y<y+h
def runs(vals):
    out=[]
    for i in sorted(set(vals)):
        if out and i==out[-1][1]+1:out[-1][1]=i
        else:out.append([i,i])
    return out
def near_air(A,x,y,dx=11,dy=15):
    return box(x-dx,y-dy,2*dx+1,dy+8)&A
def basin(A,q):
    s={q};ls=[q]
    for i,j in ls:
        for v in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
            if v in A and v not in s:s.add(v);ls.append(v)
    return s
def spawn(r,x,y):
    a=sorted(((sx-x)**2+(sy-y)**2,sx,sy) for sx,sy in r['spawns'])
    need(a[0][0]<a[1][0],'tie in declared respawn interval')
    return a[0][1:]

def cork(rs,F,C):
    r=rs['10'];s=C['roof']['10']
    need(s['ok'] and s['survivingFootAtLeast']==-2413 and s['rise']<=12 and
         s['minUpFoot']>=-2425 and not r['triggers'],'different cap or respawn modifier')
    z=next(e for e in r['entities'] if e['type']=='crumbleBlock')
    x,y,w,h=z['x'],z['y'],z['width'],8
    need((x,y,w,h)==(3576,-2352,24,8),'different cork')
    # The separating walls extend above any possible near-roof H sweep.
    sides=[(x-24,-2432,24,96),(x+w,-2432,24,96)]
    need(all(box(*s)<=F for s in sides),'missing cork frame')
    plug=x,y,w,h
    hits={'top':set(),'left':set(),'right':set()};samples=0
    for u,f,sz in product(range(x-8,x+w+9),range(y-12,y+h+13),(6,11)):
        p=(u-4,f-sz,8,sz)
        if box(*p)&F or overlaps(p,plug):continue
        samples+=1
        for tag,dx,dy in [('top',0,-1),('left',1,0),('right',-1,0)]:
            if overlaps(p,(x+dx,y+dy,w,h)):hits[tag].add((u,f,sz))
    need(not hits['left'] and not hits['right'] and
         {f for _,f,_ in hits['top']}=={y} and len(hits['top'])==34,'activation from below or side')
    z=movers(rs['10'])
    need(len(z)==1 and max(a[0]+a[2] for a in z)<=3544,'possible squish near cork')
    sources=C['firstFrontiers']['10/10a'][0]
    need(sources['dest']=='10' and sources['readyFloorY']==[-2197,-2197] and
         sources['floorX']==[[3580,3612]],'west intake changed')
    resp={spawn(r,u,-2197) for u in range(3580,3613)}
    need(resp=={(3592,-2208)},'high reset discovered')
    return dict(plug=list(plug),solidWalls=sides,validSensorPosesChecked=samples,
        activatingTopX=runs(u for u,_,_ in hits['top']),activatingTopFoot=y,
        activatingSidePoseCount=0,sourceFloorX=[3580,3612],sameVisitRespawn=list(resp.pop()),
        direct10to11X=[[3396,3412]],conditionalOn='first 9b->10 stay; no intervening other room')

def movers(r):
    out=[]
    for e in r['entities']:
        if e['type']!='zipMover':continue
        x,y=e['x'],e['y'];X,Y=e['nodes'][0]
        # Actual pusher, its rider, requested flush target, and wiggle.
        out.append((min(x,X)-16,min(y,Y)-22,e['width']+abs(X-x)+32,e['height']+abs(Y-y)+44))
    return out

def separator(rs,F,attrs,C):
    r=rs['11'];L,T,W,H=[r[k] for k in ('x','y','width','height')];B=T+H
    need((L,T,W,H)==(3352,-2680,408,264) and not attrs['11'].get('disableDownTransition') and
         {e['type'] for e in r['triggers']}=={'cameraTargetTrigger'},'changed in-room controller')
    allowed={'spikesUp','spikesDown','spikesRight','spikesLeft','jumpThru','crumbleBlock',
             'zipMover','spring','lightbeam','strawberry'}
    need({e['type'] for e in r['entities']}<=allowed,'unpriced mover/script')
    A=box(L,T-32,W,H+32+13)-F
    E=basin(A,(3710//8,-2422//8));S=basin(A,(3401//8,-2422//8))
    need(not E&S,'west and east are physically connected in generous tile cover')
    jlo=(T-32)//8;jhi=(B+12)//8
    def rows(a):return [sum(1<<(i-L//8) for i,k in a if k==j) for j in range(jlo,jhi+1)]
    # A successful in-room movement, including a checked diagonal nudge,
    # leaves an 8x6 air core. Two such boxes with |dx|<8,|dy|<6 overlap
    # on an integer cell even when the L-shaped in-between corner is solid.
    rr=C['firstFrontiers']['11'];foot=[(u,tuple(e['readyFloorY']),e['source']) for e in rr
             for a,b in e['floorX'] for u in range(a,b+1)]
    owners={'west':set(),'east':set()}
    for x,(lo,hi),p in foot:
        name='west' if p=='10' else 'east';s=S if name=='west' else E
        for f in range(lo,hi+1):
            # An 11-tall player might already intersect the room above/below
            # a target correction. The common tiny physical foot core suffices.
            need(box(x-4,f-6,8,6)<=s,'bad admission')
            sx,sy=spawn(r,x,f);need(box(sx-4,sy-11,8,11)<=s,'reset crosses separator')
            owners[name].add((sx,sy))
    Z=movers(r);spring=next(e for e in r['entities'] if e['type']=='spring')
    # Floor spring checks support directly below itself, not a remote mover.
    need((spring['x'],spring['y'])==(3672,-2456) and len(Z)==2,'changed mover inventory')
    zones=Z+[(3652,-2478,40,45)]
    for z in zones:
        known=box(*z)&A
        need(known and (known<=S or known<=E),'non-local push connects shores')
    westBox=next(z for z in Z if box(*z)&S)
    need(westBox==(3344,-2526,112,68),'west carrier sweep')
    # The ordinary clamp can return from arbitrarily far outside in X:
    # do NOT presume the motion stops at the leftmost tile of this box.
    # Any escape from an inside body intersects an actual rim aperture,
    # or is a local squish near the west mover. The whole rest of that
    # update/late mover is given 32 px of Y; a later local push restarts
    # this allowance at its own zone. Reentry and embedded clamps get
    # all nearby FREE cells, not just the raw visible pose.
    yr=sorted(j for i,j in S if i==L//8)
    need(yr==[-313,-312,-311] and not any(i==(L+W-1)//8 for i,j in S),'changed lateral gate')
    low=min(min(yr)*8-1,westBox[1])-32;high=max((max(yr)+1)*8+11,westBox[1]+westBox[3])+32
    need(T+8<low and high<=B-1,'lateral detour could skip a vertical boundary')
    sideZones=box(L,low-18,20,high-low+27)&A
    need(sideZones<=S,'side reentry connects shores')
    # If both sides could be crossed in one update through the exterior,
    # it would have to cross the entire in-room X interval in this Y strip.
    need(all(( (L+W-8)//8,j) in F for j in range((low-8)//8,(high+7)//8+1)),
         'no proof against far-right clamp after a left escape')
    need(min(j for _,j in S)*8==-2584 and low>=-2584,'west component approaches Upper probe')
    # East may attempt both normal side/bottom exits, but for the direct
    # vertical PRICE we also need to know it cannot reach the west mover
    # without a transition. Audit its actual wall contacts; see README.
    rims={u:[j for i,j in E if i==u] for u in (L//8,(L+W-1)//8)}
    need(not any(rims.values()),'east ordinary rim escape must now be included')
    zE=next(z for z in Z if box(*z)&E)
    # The crude box + 32 would include upper-room air (tile 467,-337).
    # A vertical pusher's target has UNCHANGED X. An accepted rescue
    # tests Solid and can shift X by at most 3 (less than the body width).
    # No such escape can skip a solid rim while remaining collision-free.
    ez0=zE[1]-8;ez1=zE[1]+zE[3]+8
    need(box(L+W-8,ez0,8,ez1-ez0+1)<=F and zE==(3720,-2646,48,140),
         'right rim no longer blocks a local squish')
    # A first near-bottom update has no actual mover/spring there. West
    # carries no vertical hop; east is far below its moving car, but can
    # carry a remembered vertical shift (<=7 in two active reads).
    # Test a wider 20-pixel band separately below for east.
    def down(shore,cap):
        hits=[]
        for x,f,h in product(range(L+4,L+W-3),range(B+1,B+cap+1),(6,11)):
            if not box(x-4,f-6,8,6)<=shore:continue
            q=2*f-h+24 # 2*(CenterY+12)
            targets=[n for n,a in rs.items() if a['x']<=x<a['x']+a['width'] and
                        2*a['y']<=q<2*(a['y']+a['height'])]
            need(len(targets)==1 and targets[0] in ('10','10a') and
                 not(box(x-4,f-h+4,8,h)&F),'noncommitting first bottom crossing')
            hits.append(x)
        return dict(columns=runs(hits),probes=len(hits),cap=cap)
    westdown=down(S,12)
    # For east: ordinary active contact/reset above, no lower nonlocal
    # warp. Include a wider bottom cover to catch any stale zip correction.
    A2=box(L,T-32,W,H+32+21)-F;E2=basin(A2,(3710//8,-2422//8))
    need(E2&A==E,'deep allowance changes room partition')
    eastdown=down(E2,20)
    # Induct BEFORE the first upper exit: the previous successful survivor
    # had F>=T+3. No local mover/board in the roof strip. 6 own + 7 stale
    # following; grant the checked foot strip even without a full free body.
    up=[];checks=0
    for x,f,h in product(range(L+4,L+W-3),range(T+3-13,T+6),(6,11)):
        if 2*f-h>=2*T or not box(x-4,f-1,8,1)<=E:continue
        q=2*f-h-24
        need([n for n,a in rs.items() if a['x']<=x<a['x']+a['width'] and
              2*a['y']<=q<2*(a['y']+a['height'])]==['12'],'unguarded normal roof clamp')
        up.append(x);checks+=1
    need(runs(up)==[[3436,3452]],'new direct aperture')
    return dict(tileOrigin=[L//8,jlo],width=W//8,airRows=rows(A),westRows=rows(S),eastRows=rows(E),
         airCount=len(A),westCount=len(S),eastCount=len(E),sourceRanges=rr,
         restart={n:sorted(v) for n,v in owners.items()},pusherZones=zones,
         leftClampBand=[low,high],rightSquishWallY=[ez0,ez1],westBottom=westdown,eastBottom=eastdown,
         westHighestPossibleAir=-2584,directNormalSocket12=dict(x=runs(up),foot=[T-10,T-5],probes=checks))
~~~~~~

<a id="src-kernel-py"></a>
## kernel.py

[回到本节](README.md)

~~~~~~python
"""Small checked refinements of the existing kernel-checked whole-map dual."""
def emit(g,u,d,bill):
    p=d['pairs'];e=d['arcs'];adj=[[] for _ in p]
    for a,b,c in e:adj[a].append((b,c))
    arr=lambda xs:'#['+','.join(map(str,xs))+']'
    ls=lambda xs:'['+','.join(map(str,xs))+']'
    pair=lambda z:'('+str(z[0])+','+str(z[1])+')'
    g11=ls(d['first11']);g12=ls(d['first12']);ge=ls(d['end'])
    return f'''/- Regenerate from the shipped map; no external Lean packages. -/
import Init
namespace ForkCut
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
def air : Array Nat := {arr(g['airRows'])}
def west : Array Nat := {arr(g['westRows'])}
def east : Array Nat := {arr(g['eastRows'])}
def sub (a b : Nat) := a &&& b == a
def neighbors (s : Array Nat) (j : Nat) : Nat :=
  let row := s.getD j 0
  (row <<< 1) ||| (row >>> 1) ||| (s.getD (j+1) 0) ||| (if j == 0 then 0 else s.getD (j-1) 0)
abbrev Row := Fin {len(g['airRows'])}
theorem closedMasks : ∀ j : Row,
  (sub ((neighbors west j.val) &&& air.getD j.val 0) (west.getD j.val 0) &&
   sub ((neighbors east j.val) &&& air.getD j.val 0) (east.getD j.val 0) &&
   ((west.getD j.val 0 &&& east.getD j.val 0) == 0)) = true := by decide
def firstCarParts : Array (Nat × Nat) := {arr(pair(r[1:3]) for r in u['firstTopCostRows'])}
theorem allFirstCarHeights : ∀ i : Fin 65,
  let v := firstCarParts[i.val]'(by decide +revert)
  {u['bodyLower']} ≤ v.1 + v.2 := by decide
abbrev B := Fin {len(p)}
def prices : Array (Nat × Nat) := {arr(map(pair,p))}
def arcs : Array (List (B × Nat)) := {arr(ls(map(pair,row)) for row in adj)}
def val (v : B) := prices[v.val]'(by decide +revert)
def outs (v : B) := arcs[v.val]'(by decide +revert)
def valid (v : B) := (outs v).all (fun e =>
  decide ((val v).1 ≤ e.2 + (val e.1).1 ∧ (val v).2 ≤ e.2 + (val e.1).2))
theorem everyArc : ∀ v : B, valid v = true := by decide
inductive Path : B → B → Nat → Prop where
  | nil (v : B) : Path v v 0
  | step {{v w z : B}} {{c t : Nat}} : (w,c) ∈ outs v → Path w z t → Path v z (c+t)
theorem dual {{v z : B}} {{t : Nat}} (h : Path v z t) :
    (val v).1 ≤ t+(val z).1 ∧ (val v).2 ≤ t+(val z).2 := by
  induction h with
  | nil => simp
  | @step v w z c t mem _ ih =>
    have chk := everyArc v
    unfold valid at chk
    have hh := List.all_eq_true.mp chk (w,c) mem
    simp at hh
    omega
def first4 : B := {d['first4']}
def eleven : List B := {g11}
def twelve : List B := {g12}
def goalRoom : List B := {ge}
theorem elevenPrice : ∀ v : B, v ∈ eleven → (val v).1 = 0 := by decide
theorem twelvePrice : ∀ v : B, v ∈ twelve → {d['post']} ≤ (val v).2 := by decide
theorem endPrice : ∀ v : B, v ∈ goalRoom → (val v).2 = 0 := by decide
theorem atFour : (val first4).1 = {d['pre']} := by decide
theorem whole {{i j e : B}} {{headCost a m b tail : Nat}}
    (hi : i ∈ eleven) (hj : j ∈ twelve) (he : e ∈ goalRoom)
    (ha : Path first4 i a) (hb : Path j e b)
    (hp : 213 ≤ headCost) (hm : {bill['middle']} ≤ m) (ht : 13 ≤ tail) :
    {bill['lower']} ≤ headCost + a + m + b + tail := by
  have h1 := (dual ha).1
  have h2 := (dual hb).2
  have h3 := elevenPrice i hi
  have h4 := twelvePrice j hj
  have h5 := endPrice e he
  have h6 := atFour
  omega
#print axioms whole
#print axioms closedMasks
end ForkCut
'''
~~~~~~

<a id="src-prices-py"></a>
## prices.py

[回到本节](README.md)

~~~~~~python
"""Backward prices for the two first-11 shores. Upper bounds require a film."""
import json,math,subprocess,sys
from fractions import Fraction as Q
from geometry import HERE,ROOT,need
from mapaudit import read
sys.path.insert(0,str(ROOT/'optimality/landmarks'))
from prefix import build_map,tighten_rates,price,storeH
from graph import shortest

def variation():
    # Actual native unit-rate phase arguments, two float-rounding choices
    # at near ties. Omit BOTH waits; allow arbitrary holds. Holds cannot
    # oscillate the actor's integer Y while the real platform is stationary.
    cmd=['pwsh','-NoProfile','-File',str(ROOT/'optimality/gateway/zipaudit.ps1')]
    rows=json.loads(subprocess.run(cmd,capture_output=True,text=True,check=True,timeout=20).stdout)
    seq=[];cuts=[]
    for rate,a,b in [(2,-2560,-2624),(.5,-2624,-2560)]:
        rr=[r for r in rows if r['s']==rate];cuts.append(len(rr))
        for r in rr:
            y=Q(a)+(b-a)*Q(r['e'])
            seq.append(list(range(math.ceil(y-Q(33,64)),math.floor(y+Q(33,64))+1)))
    need(cuts==[31,121] and all(z for z in seq),'changed zip clock')
    by={};K=65
    for i,s in enumerate(seq):
        for t in s:
            u=by.setdefault(t,[0]*(K+1));d={t:0}
            for k in range(1,K+1):
                d={w:max(v+max(y-w,0) for y,v in d.items()) for w in seq[(i+k)%len(seq)]}
                u[k]=max(u[k],u[k-1],*d.values())
    for u in by.values():
        for k in range(1,len(u)):u[k]=max(u[k],u[k-1])
    need(sorted(by)==list(range(-2624,-2559)) and max(v[2] for v in by.values())<=7,'stale hop allowance')
    return by

def east(rs):
    r=rs['11'];target=Q(2*r['y']+11,2)
    root=min(f for _,f in r['spawns']) # later restarts are harmless
    slats={e['y'] for e in r['entities'] if e['type']=='jumpThru'}
    springs=[e['y'] for e in r['entities'] if e['type']=='spring']
    need(slats=={-2432} and springs==[-2456] and root==-2432,'changed ordinary reset')
    # A slat intersects [F-11,F] with its 5-high box, or aligns from
    # at most 6 below the top. For the spring, hurtbox.Top >= F-11 and
    # spring.Bottom = S; snap uses its top S-6 (allow one rounding pixel).
    bands=[(springs[0]-7,springs[0]+11),(root-3,root+18)]
    H=lambda y:storeH(y,bands)
    motion=variation();prices=[]
    for t,delta in sorted(motion.items()):
        # Before *any* possible vertical-car acquisition: no old pointer
        # after OnTransition; the other moving car belongs to the west.
        # Free part of the handoff tick to BOTH one-sided estimates.
        p=max(0,math.ceil((H(root)-H(t+32+20))/6)-1)
        k=next(k for k in range(1,60) if H(t-12)-H(target)<=6*(k+1)+7+delta[k+2])
        prices.append([t,p,k,p+k])
    n0=math.ceil((H(root)-H(target))/6)
    n=min(n0,min(p[-1] for p in prices))
    return dict(freeBands=bands,initialFoot=root,twiceUpperQuery=int(2*target),noVerticalCarBody=n0,
                firstTopCostRows=prices,bodyLower=n,paidDirect=n-2+37,
                arbitraryFirstCarPhase=True,phaseLengths=[31,121],twoStepMax=max(z[2] for z in motion.values()))

def dual(rs,F,L):
    g=read(ROOT/'optimality/gateway/certificate.json')['socket']
    ar,roof,_,_,_=build_map(rs,F,g);tighten_rates(ar,rs)
    pri=price(ar,rs,roof)
    V,I,E,R=ar.graph();start=I['4',ar.arrival('4',pri[-1]['targetReadyFloorAtLeast'])]
    a=shortest(R,[i for i,(r,f) in enumerate(V) if r=='11'])
    b=shortest(R,[i for i,(r,f) in enumerate(V) if r=='end'])
    pre=a[start];post=min(b[i] for i,(r,f) in enumerate(V) if r=='12')
    # Factor beliefs no further than necessary: these are pairs of LOWER
    # potentials, not true-value equivalence classes.
    QV=[(min(x,pre),min(y,post)) for x,y in zip(a,b,strict=True)]
    blocks=sorted(set(QV));idx={t:i for i,t in enumerate(blocks)}
    arcs=sorted({(idx[QV[v]],idx[QV[w]],c) for v,es in enumerate(E) for w,c in es})
    need(all(blocks[v][j]<=c+blocks[w][j] for v,w,c in arcs for j in (0,1)), 'joint dual mismatch')
    groups=lambda n:sorted({idx[QV[i]] for i,(r,_) in enumerate(V) if r==n})
    need(pre==539 and post==76 and L['startPrefixPrices']==pri and L['tail']==13,'upstream bill changed')
    return dict(pre=pre,post=post,states=len(V),edges=sum(map(len,E)),pairs=blocks,arcs=arcs,
                first4=idx[QV[start]],first11=groups('11'),first12=groups('12'),end=groups('end'))

def gategraph(C):
    # Split 11 on the west/east socket until either upper component or
    # 11z. Untrusted scripts AFTER first 11z are intentionally unrestricted.
    A=C['projection'];W='11:west';cut0=('10a','11');cut1=('11','11z')
    s={'1'};q=['1'];clean=[]
    for n in q:
        owner='11' if n==W else n
        for v in A[owner]+['1']:
            if (owner,v) in (cut0,cut1):continue
            if n==W and v in ('12z','12'):continue
            if v=='11':
                need(n=='10','non-UP west enrolment before first cassette/upper')
                v=W
            clean.append((n,v))
            if v not in s:q.append(v);s.add(v)
    need(not s&{'12','12z','11z','end'} and W in s,'fork not separating')
    # From first WEST 11 no direct upper. Giving a free golden return to 1
    # does not help; at least 3 camera edges to first 12. After the first
    # door hand the player unrestricted original labels (even another 11).
    real=sorted(set(A['11'])-{'12','12z'})
    need('12' not in A['1'] and all('12' not in A[v] for v in real) and
         all('12' not in A[v] for v in A['1']),'two-door shortcut from west/reset')
    return dict(alternatives=[list(cut0),list(cut1)],shore=sorted(s),admitted=sorted(set(clean)),
                firstWestDoor=real,westCamerasTo12=3,westPrice=111,indirectEastPrice=74)
~~~~~~

<a id="src-witness-py"></a>
## witness.py

[回到本节](README.md)

~~~~~~python
"""One positive optional-cassette-room witness, not part of the lower search."""
import argparse,collections,json,subprocess,sys,time
from geometry import HERE,ROOT,need
sys.path[:0]=[str(ROOT/'optimality/landmarks'),str(ROOT/'optimality/upseam')]
from branch import expand,pack
from upseam import REPO,EXE,wslpath,compact,read
def find(budget):
    base=expand(read(ROOT/'optimality/landmarks/branch10-west.json')['inputs'])
    src=ROOT/'fork1/race_resume/9b.state'
    cmd=['wsl.exe','--exec','env','CELESTE_SIM_MAPS='+wslpath(REPO/'maps'),wslpath(EXE),'serve','--state',wslpath(src)]
    start=time.monotonic();count=0
    with subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,
                          text=True,encoding='utf-8') as sim:
        def req(x):
            sim.stdin.write(compact(x)+'\n');sim.stdin.flush()
            return json.loads(sim.stdout.readline())
        try:
            heads=[([], [3482,3401,-2421,0,-105,'Normal',1,0])]
            tried=collections.Counter()
            for it in range(32):
                orders=[]
                for s,f in heads:
                    j='K' if s and 'J' in s[-1].split(',') else 'J'
                    words=['8,L','12,L','7,R','8','9,U,G','9,L,G','7,L,G,U',
                           '10,L,'+j,'8,R,'+j,'8,L,G,'+j,'8,R,G,'+j,'6,'+j]
                    if f[6]:
                        words+=['14,L,Z','14,L,U,X','14,U,X','13,R,U,X','9,L,X','6,U,X']
                    for w in words:orders.append(s+[w])
                items=req({'batch':[dict(inputs=pack(base)+s,stop_on_room=False,rows='last',time=True)
                                    for s in orders]})['results'];count+=len(items)
                keep={};win=[]
                for s,r in zip(orders,items,strict=True):
                    e=next((v for v in r['events'] if v[1:]==['room','11z']),None)
                    if e:win.append((e[0],s));continue
                    if r['stop']!='done' or r['room']!='11' or r['transitioning']:continue
                    f=r['frames'][-1];t,x,y,u,v,st,d,g=f
                    if x>3475:continue
                    # Preserve different activation times on the horizontal
                    # car even when the player is at the same coarse pose.
                    k=(round(x/4),round(y/4),round(u/65),round(v/55),st,d,(t-3482)//16)
                    px=max(0,x-3354);py=max(0,y+2490)+max(0,-2500-y)
                    score=px+.85*py+.09*(t-3482)+6*tried[k]-2*d
                    if k not in keep or score<keep[k][0]:keep[k]=score,s,f
                if win:
                    t,s=min(win,key=lambda p:p[0])
                    extra=expand(s)[:t-3482]+['']*40
                    z=req(dict(inputs=pack(base+extra),player=True,time=True,stop_on_room=False,rows='last'))
                    need(z['room']=='11z' and not z['transitioning'] and z['stop']=='done','unfinished optional door')
                    data=dict(relativeTo='optimality/landmarks/branch10-west.json',extra=pack(extra),
                              newFrame=z['frames'][-1],paidFrom9b=z['time']//170000,events=z['events'])
                    (HERE/'optional-exploratory.json').write_text(json.dumps(data,indent=1)+'\n',encoding='utf-8')
                    print('optional door witnessed',z['frames'][-1],data['paidFrom9b'],'tested',count);return
                heads=[];zones=collections.Counter()
                for k in sorted(keep,key=lambda i:keep[i][0]):
                    _,s,f=keep[k];z=(round(f[1]/8),round(f[2]/8))
                    if zones[z]>=4:continue
                    zones[z]+=1;tried[k]+=1;heads.append((s,f))
                    if len(heads)>=32:break
                if it%5==0:print('layer',it,'offers',count,flush=True)
                if not heads or time.monotonic()-start>budget:break
        finally:sim.stdin.close()
    print('no witness within budget',count)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=float,default=75);find(p.parse_args().seconds)
~~~~~~
