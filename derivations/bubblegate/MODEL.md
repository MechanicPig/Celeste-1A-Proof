# bubblegate · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[BubbleGate.lean](BubbleGate.lean)

- [bubble.py](#src-bubble-py)
- [check.py](#src-check-py)
- [emit.py](#src-emit-py)
- [gates.py](#src-gates-py)
- [toll.py](#src-toll-py)

<a id="src-bubble-py"></a>
## bubble.py

[回到本节](README.md)

~~~~~~python
"""Conservative envelopes for the shipped 11z. No limit on total run time,
horizontal momentum, cassette-block vertical drift, or time spent pausing."""
from pathlib import Path
import json,math,sys,subprocess
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'optimality/forkcut'))
from geometry import box,overlaps,need,runs
from mapaudit import KB,sh

def family(r):
    es=r['entities'];bs=[e for e in es if e['type']=='cassetteBlock']
    z=next(e for e in es if e['type']=='zipMover')
    need(len(bs)==7 and len(es)==11 and not r['triggers'] and
         {e['type'] for e in es}=={'cassetteBlock','zipMover','crumbleBlock','jumpThru','cassette'},
         'room controller inventory changed')
    # FindInGroup is run at load. Even allowing an initial +/-2 shift,
    # none of the equal-colour colliders touch on either axis.
    for a in bs:
        for b in bs:
            if a is b or a['attrs']['index']!=b['attrs']['index']:continue
            need(not overlaps((a['x']-1,a['y']-5,a['width']+2,a['height']+10),
                              (b['x'],b['y'],b['width'],b['height'])), 'multi-block group: re-audit')
    groups=[]
    for e in sorted(bs,key=lambda e:e['x']):
        # 4 half-body + 1 side riding probe + 3 wiggle + 1 for rounding.
        l=e['x']-9;h=e['x']+e['width']+9
        if groups and l<=groups[-1][1]:
            groups[-1][1]=max(groups[-1][1],h);groups[-1][2].append(e)
        else:groups.append([l,h,[e]])
    need([len(g) for l,h,g in groups]==[2,2,2,1] and (z['x'],z['y'],z['width'],z['height'],
        z['nodes'])==(3080,-2584,32,24,[[3152,-2584]]),'re-price column handoffs')
    return [(l,h,[e['height'] for e in g]) for l,h,g in groups],z

def zipx():
    # Only this short extra displacement BEFORE the next primary H sweep
    # matters here. Same binary32 sampling and integer rounding enclosure
    # as Gateway's 64px vertical car, translated to the actual 72px X.
    a=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(ROOT/'optimality/gateway/zipaudit.ps1')],
        check=True,capture_output=True,text=True,timeout=20).stdout)
    seq=[];counts=[]
    for r,x,y in [(2,3080,3152),(.5,3152,3080)]:
        s=[]
        for e in a:
            if e['s']==r:
                v=Q(x)+(y-x)*Q(e['e'])
                s.append((math.ceil(v-Q(33,64)),math.floor(v+Q(33,64))))
        counts.append(len(s));seq+=s+[s[-1]]*4
    needs=max(max(h-H,H-h,l-L,L-l,h-L,H-l) for i,(l,h) in enumerate(seq)
              for L,H in (seq+seq[:2])[i:i+3])
    need(counts==[31,121] and needs<=9,'initial horizontal carrier jump')
    return needs

def prove(rs,F):
    r=rs['11z'];L,T,W,H=(r[k] for k in ('x','y','width','height'));R=L+W
    need((L,T,W,H)==(3032,-2640,320,180) and r['spawns']==[[3344,-2480]],'changed receiver')
    cols,z=family(r);size=max(len(hs) for l,h,hs in cols)
    # Two partial scene passes, even if depth order reverses. Each local
    # block can wiggle the player up by 4 and activate with a 1px upward
    # shift (or deactivate down). A squish rescue adds <=5. A WillToggle
    # of a SOLID block shifts DOWN, of a NONsolid one UP without carrying.
    # When downward extrusion starts deeply embedded its Y target is still
    # downwards; the wiggle can cost at most 5 UP. Delta is one-sided.
    single=4+1+5;will=5
    passive=2*size*(single+will)
    # Freeze(time) synchronously calls AdvanceMusic. Allow an EXTRA call
    # before primary H (new dash) AND after it (cassette). Even if the
    # player changes columns, each such pass can affect two local blocks.
    reactive=2*size*will
    # Up to 8 px of *old* mutable vertical attachment (2 entity passes
    # with Update+WillToggle, and extra synchronous passes). Primary and
    # all pre/post vertical motions, slat, snaps and corners: <=30 in all.
    main=30
    lower=min(T-24,z['y']-20)-passive-reactive-main
    qmin=lower-18
    upper={n:a['y']+a['height'] for n,a in rs.items() if a['y']<T and
           max(a['x'],L)<min(a['x']+a['width'],R)}
    need(upper=={'12z':-2808} and qmin>=upper['12z'],'normal upward lookup not excluded')
    # Pickup happens during the player collider loop, AFTER primary H/V.
    # Before the first Frozen pass there is at most one extra normal pawn
    # update. Until its long H the *only* positional cassette owner is G.
    cas=next(e for e in r['entities'] if e['type']=='cassette')
    X,Y=cas['x'],cas['y'];glo,ghi,gh=cols[-1]
    need((X,Y)==(3264,-2608) and cas['nodes']==[[3112,-2560],[3328,-2504]] and gh==[16],'new pickup')
    zx=zipx();preX=zx+6
    # Compare with the NEXT block's initial rider/touch interval (6px),
    # not the 9px envelope it could eject into AFTER it was touched.
    other=max(e['x']+e['width']+6 for e in r['entities'] if
              e['type']=='cassetteBlock' and e['x']<3256)
    need(glo<=X-12<X+12<=ghi and glo-preX>other and ghi+preX<3336 and
         z['nodes'][0][0]+z['width']+9<glo-preX,'second passive owner before long H')
    # At first touch t-6 <= foot <= t+h+15; after last touch
    # t-8 <= foot <= t+h+18. The top of this SAME block changes <=8
    # across the whole window, not by its absolute drift since load.
    dh=gh[0];preOwn=20
    before=[Y-6-(dh+15)-8-8-preOwn, Y+19+6+8+dh+18+preOwn]
    curtain=(3336,before[0]-6,16,before[1]-before[0]+13)
    need(box(*curtain)<=F,'real hole in pre-pickup side curtain')
    maxX=3336-4+1+5+1 # one last horizontal nudge, ceiling correction, and fraction
    need(maxX<R-4 and before[1]+12<T+H and
         not any(a['x']+a['width']<=L and max(T,a['y'])<min(T+H,a['y']+a['height'])
                 for a in rs.values()),'queued side or bottom while tape spins up')
    # After the last pre-freeze bounds check no extra pawn motion occurs.
    # Arbitrarily deep penetration is allowed. For each column, all possible
    # ejections fall into the union of the actual vertical bands; free
    # movement WITHIN a band cannot gain its entire width on every push.
    postD=max(sum(h+8+18+8 for h in hs) for l,h1,hs in cols)
    startMin=min(T-24,z['y']-20)-passive
    startMax=max(before[1]+12,z['y']+z['height']+20)+postD
    curve=[min(startMin,*(y for x,y in cas['nodes']))-1,max(startMax,*(y for x,y in cas['nodes']))+1]
    # Exact convex combination; 1px extra for the actual float expression.
    # Binary32 at magnitudes <8192 has abs round < 1/2048. A weight
    # subtraction/multiplication errs <2^-22 in [0,2]; even 20 such
    # errors at coord 4096, plus 12 output roundings, total <<1.
    eps=20*Q(4096,2**22)+Q(12,2048)
    need(eps<1 and curve[0]-20-18>=upper['12z'] and
         maxX+1+6<R-4,'bubble enclosure')
    return dict(columns=cols,oneBlockUpdateUp=single,oneWillToggleUp=will,passive=passive,
       extraSyncPhaseUp=reactive,normalBody=main,unwrittenMinFoot=lower,unwrittenMinLookup=qmin,
       onlyHigherOwner=upper,prePickupHorizontalFollow=zx,beforeLongH=before,preHWall=curtain,
       immediateMaxPhysicalX=maxX,postPickupFreeColumnSpan=postD,curveStartFoot=[startMin,startMax],
       curveWriteX=[L-1,maxX+1],curveWriteFoot=curve,curveCheckedFoot=[curve[0]-20,curve[1]+20],
       firstMovedAfterBoundIsNotIdentity=True)
~~~~~~

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Full offline regeneration, exact public-simulator canaries + kernel checks."""
import argparse,json,os,sys,tempfile
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from bubble import HERE,ROOT,KB,sh,need,prove
from gates import mark,ten
from toll import mountain,algebra,cut
from mapaudit import read,atlas,verify
def mod(n,p):
    s=spec_from_file_location(n,p);m=module_from_spec(s);s.loader.exec_module(m);return m
def guard():
    ep=ROOT.parents[2]/'Everest/Celeste.Mod.mm/Patches'
    files={KB/'CassetteBlock.cs':[': base(position, width, height, safe: false)','if (item.BlockedCheck())',
              'item2.ShiftSize(-1);','ShiftSize(Collidable ? 1 : (-1))','actor.Position -= Vector2.UnitY * i'],
          KB/'Celeste.cs':['?.AdvanceMusic(time);'],KB/'Cassette.cs':['Celeste.Freeze(0.1f)','level.Frozen = true;',
                  'player.StartCassetteFly(nodes[1], nodes[0]);'],
          KB/'Solid.cs':['int moveV = ((move <= 0)','entity.MoveVExact(moveV, entity.SquishCallback, this)'],
          KB/'Player.cs':['Position = cassetteFlyCurve.GetPoint','Position = cassetteFlyCurve.End',
                 'if (!Dead && StateMachine.State != 21)','wallSpeedRetentionTimer > 0f','Dashes = Math.Max(0, Dashes - 1)',
                 'yield return 0.15f;','dashRefillCooldownTimer = 0.1f;','if (dashRefillCooldownTimer > 0f)',
                 'if (CanUnDuck && Input.Jump.Pressed','if (Speed.Y == 0f && Speed.X != 0f)'],
          KB/'Level.cs':['item4.Update();','transition.Update();','Session.LevelData.Spawns.ClosestTo(to)'],
          KB/'Actor.cs':['CollideFirst<Solid>(Position + Vector2.UnitY * num)','Position = data.TargetPosition + vector2'],
          KB.parent/'Monocle/Collide.cs':['if (a != b && b.Collidable)'],
          KB.parent/'Monocle/StateMachine.cs':['currentCoroutine.Cancel()'],
          KB.parent/'Monocle/Coroutine.cs':['if (waitTimer > 0f)','waitTimer -=','waitTimer = (float)enumerator.Current'],
          KB.parent/'Monocle/SimpleCurve.cs':['num * num * Begin + 2f * num * percent * Control + percent * percent * End'],
          KB.parent/'Monocle/EntityList.cs':['entities.Sort(CompareDepth)','foreach (Entity entity in entities)'],
          ep/'CassetteBlockManager.cs':['beatTimer -= 0.166666672f','SetWillActivate','entity.WillToggle()'],
          ep/'CassetteBlock.cs':['DisableStaticMovers','PatchCassetteBlockAwake']}
    out={}
    for f,keys in files.items():
        t=f.read_text(encoding='utf-8-sig')
        need(all(k in t for k in keys),(str(f),[k for k in keys if k not in t]))
        out[('Everest/' if f.parent==ep else '')+f.stem]=sh(f)
    return out
def witnesses():
    from tape_search import head,pack,expand
    from upseam import runs,wslpath
    D=ROOT/'fork1/race_resume';p=head();t=read(HERE/'tape-event.json')
    req=[dict(state=wslpath(D/'9b.state'))]
    for words in [['78'],['67','1,U,X','10,U']]:
        req.append(dict(inputs=p+words,track=['CassetteBlock'],time=True,stop_on_room=False))
    req.append(dict(inputs=p+t['extra'],player=True,rows='last',time=True,stop_on_room=False))
    req.append(dict(state=wslpath(D/'10a.state')))
    s=expand(read(D/'10a.plan')['inputs'])
    for raw in [3244,3281,3322]:
        req.append(dict(inputs=pack(s[:raw-3145]),player=True,rows='last',time=True,stop_on_room=False))
    rr=runs(req);swaps=[]
    for z in rr[1:3]:
        a=z['tracked']['Celeste.CassetteBlock@11z#16']
        flips=[v[0] for u,v in zip(a,a[1:]) if 3700<v[0]<3740 and u[2]!=v[2]]
        need(len(flips)==1 and z['room']=='11z','phase read');swaps.append(flips[0])
    need(swaps==[3736,3733],'missed synchronous freeze')
    z=rr[3]
    need(z['stop']=='cutscene' and z['detail']=='Celeste.Cassette' and
         z['events']==t['observedEvents'] and z['frames'][-1]==t['frame'] and
         z['time']==794*170000 and z['room']=='11z','authored tape collection failed')
    pos=[v['player']['Position'] for v in rr[5:]]
    need(pos==[[3857,-2361],[3742,-2255],[3721,-2332]],'actual 10a ridge/shaft samples')
    return dict(tapeEvent=sh(HERE/'tape-event.json'),tapeFoot=z['player']['Position'],
                tapeTimeFrom9b=794,modelStopsAt='Celeste.Cassette (no bubble playback claimed)',
                block16WillToggle=swaps,source=sh(D/'9b.state'),tenAControl=pos)
def main(write=False):
    m,r,attrs,F=atlas();G=read(ROOT/'optimality/gateway/certificate.json')
    L=read(ROOT/'optimality/landmarks/certificate.json');C=read(ROOT/'optimality/forkcut/certificate.json')
    from motion import source_basis
    need(G['geometry']==verify(m,attrs,F) and G['source']==source_basis() and
         C['basis']==sh(ROOT/'optimality/landmarks/certificate.json'),'inherited map/engine drift')
    src=guard();b=prove(r,F);w=mark(r,F,b);wall=ten(r,F,attrs)
    # First a matched map/pose relation, then a price on each side.
    gates=cut(L);t=mountain(r,F);ds=algebra(r,F,L);z=witnesses()
    pCold,pWide=[d['lower'] for d in ds[:2]];c=t['rates']['clean']['paid'];v=t['rates']['other']['paid']
    tame=pCold+c;wide=min(pCold,pWide)+74+v
    need(C['bill']['middle']==54 and L['terminalLease']['minTouchedPlayerUpdates']==12 and
         L['pre']==213 and L['tail']==13,'review other active clock partitions')
    tail=37+(12-2+37)+13
    lb=213+min(tame,wide)+54+tail;remain=111+v+54+tail
    g=C['replays']['offers']['west-uses-11z']['absolute'];need(g==2577,'different pre-east 11z root')
    need('9b' not in gates['adj']['11z'] and gates['adj']['1']==['1','2'] and
         all('10a' not in gates['adj'][s] for s in gates['adj']['11z'] if s!='9b'),'two-door tape shortcut')
    bill=dict(parts=[213,min(tame,wide),54,37,47,13],firstForkPrices=[pCold,pWide],cleanToll=c,dirtyToll=v,
          branchBound=[tame,wide],last12aBody=12,minEndFromPreEastTape=remain,
          tapeCutoff=2887-remain,observedTapeRoomTime=g,observedEntryCannotFinishBefore=g+remain,
          lower=lb,upper=2887,lowerMillis=17*lb)
    report=json.loads(json.dumps(dict(basis=sh(ROOT/'optimality/forkcut/certificate.json'),extraSource=src,
        tape=b,west=w,tenRight=wall,cut=gates,interior=t,duals=ds,witness=z,bill=bill,liveAdvanced=False)))
    code=mod('bb_emit',HERE/'emit.py').emit(gates,ds,t,bill)
    kernel=mod('bb_lean',ROOT/'optimality/endvalue/check.py')
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        f=Path(tmp)/'BubbleGate.lean';f.write_text(code,encoding='utf-8');print(kernel.lean([f],os.environ.copy()))
    p=HERE/'certificate.json';l=HERE/'BubbleGate.lean'
    if write:p.write_text(json.dumps(report,indent=1)+'\n',encoding='utf-8');l.write_text(code,encoding='utf-8')
    need(read(p)==report and l.read_text(encoding='utf-8')==code,'receipt mismatch')
    print('mandatory before upper:',gates['required'])
    print('full-future bill for actual tape inlet:',g,'+',remain,'=',g+remain)
    print('all-route lower',bill['parts'],lb,'..',2887)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');main(p.parse_args().write)
~~~~~~

<a id="src-emit-py"></a>
## emit.py

[回到本节](README.md)

~~~~~~python
"""Emit decidable finite checks and arbitrary-length path inductions (Init)."""
def emit(g,duals,m,b):
    arr=lambda xs:'#['+','.join(map(str,xs))+']'
    ls=lambda xs:'['+','.join(map(str,xs))+']'
    pair=lambda z:'('+str(z[0])+','+str(z[1])+')'
    src='''import Init
namespace BubbleGate
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
'''
    names=sorted(g['adj']);ids=lambda s:[names.index(v) for v in s]
    mask=lambda s:sum(1<<i for i in ids(s))
    n=len(names);r=lambda v:names.index(v)
    R=arr(ls(ids(g['adj'][v])) if v not in g['upper'] else '[]' for v in names)
    src+=f'''
abbrev Room := Fin {n}
abbrev C := Fin 3
def links : Array (List Room) := {R}
def banned : Array (Room × Room) := {arr(pair(ids(t)) for t in g['required'])}
def shores : Array Nat := {arr(mask(s) for s in g['shores'])}
def next (v : Room) := links[v.val]'(by decide +revert)
def forbid (c : C) := banned[c.val]'(by decide +revert)
def bank (c : C) (v : Room) := (shores[c.val]'(by decide +revert)).testBit v.val
def chk (c : C) (v : Room) := !bank c v || (next v).all (fun w =>
   decide ((v,w) = forbid c) || bank c w)
theorem shoresClosed : ∀ c v, chk c v = true := by decide
def start : Room := {r('1')}
def top : Room := {r('12')}
def topZ : Room := {r('12z')}
inductive Avoid (c : C) : Room → Prop where
  | origin : Avoid c start
  | step {{v w}} : Avoid c v → w ∈ next v → (v,w) ≠ forbid c → Avoid c w
theorem inside {{c v}} (h : Avoid c v) : bank c v = true := by
  induction h with
  | origin => exact (by decide : ∀ i : C, bank i start = true) c
  | @step v w _ mem ok ih =>
    have a := shoresClosed c v
    simp [chk, ih] at a
    simpa [ok] using a w mem
theorem allThree (c : C) : ¬Avoid c top ∧ ¬Avoid c topZ := by
  have h := (by decide : ∀ i : C, bank i top = false ∧ bank i topZ = false) c
  constructor
  · intro z; have k := inside z; simp [h.1] at k
  · intro z; have k := inside z; simp [h.2] at k
'''
    for k,d in enumerate(duals):
        v=d['values'];adj=[[] for _ in v]
        for i,j,c in d['arcs']:adj[i].append((j,c))
        src+=f'''
namespace Price{k}
abbrev V := Fin {len(v)}
def amounts : Array Nat := {arr(v)}
def edges : Array (List (V × Nat)) := {arr(ls(map(pair,row)) for row in adj)}
def val (i : V) := amounts[i.val]'(by decide +revert)
def out (i : V) := edges[i.val]'(by decide +revert)
def chkPrice (i : V) := (out i).all (fun e => decide (val i ≤ e.2 + val e.1))
theorem ok : ∀ i, chkPrice i = true := by decide
inductive Path : V → V → Nat → Prop where
  | nil (v : V) : Path v v 0
  | step {{v w z}} {{c p}} : (w,c) ∈ out v → Path w z p → Path v z (c+p)
theorem dual {{v w p}} (h : Path v w p) : val v ≤ p+val w := by
  induction h with
  | nil => simp
  | @step v w z c p mem _ ih =>
    have h := ok v
    unfold chkPrice at h
    have q := List.all_eq_true.mp h (w,c) mem
    simp at q
    omega
def sources : List V := {ls(d['starts'])}
def destinations : List V := {ls(d['ends'])}
theorem endpoint {{s e p}} (a : s ∈ sources) (b : e ∈ destinations) (h : Path s e p) :
    {d['lower']} ≤ p := by
  have l := (by decide : ∀ i : V, i ∈ sources → val i = {d['lower']}) s a
  have r := (by decide : ∀ i : V, i ∈ destinations → val i = 0) e b
  have t := dual h
  omega
end Price{k}
'''
    cold=m['rates']['clean'];other=m['rates']['other']
    for label,data in [('Clean',cold),('Dirty',other)]:
        src+=f'''
def parts{label} : Array (Nat × Nat) := {arr(pair(z[1:3]) for z in data['upperParts'])}
theorem upper{label} : ∀ i : Fin 7, (let v := parts{label}[i.val]'(by decide +revert)
  {data['paid']} ≤ {data['toRidge']} + {data['mandatoryDescent']} + v.1 + v.2 + 35) := by decide
'''
    src+=f'''
def cells : Array Nat := {arr(m['sourceAirRows'])}
def lowerBank : Array Nat := {arr(m['lowerShoreRows'])}
def adjacent (s : Array Nat) (j : Nat) :=
  let v := s.getD j 0
  (v <<< 1) ||| (v >>> 1) ||| (s.getD (j+1) 0) ||| (if j == 0 then 0 else s.getD (j-1) 0)
theorem lowerShoreClosed : ∀ j : Fin {len(m['sourceAirRows'])},
  let z := adjacent lowerBank j.val &&& cells.getD j.val 0
  z &&& lowerBank.getD j.val 0 = z := by decide
theorem noTapeUp (foot probe : Int)
  (ordinaryOrWrite : -2774 ≤ foot ∨ -2745 ≤ foot) (probeRule : foot-18 ≤ probe) :
  -2808 < probe := by omega
theorem combined (a f r e p q t : Nat) (ha : 213 ≤ a)
  (branch : ({duals[0]['lower']} ≤ f ∧ {cold['paid']} ≤ r) ∨
            ({min(d['lower'] for d in duals[:2])} ≤ f ∧ 74+{other['paid']} ≤ r))
  (he : 54 ≤ e) (hp : 37 ≤ p) (hq : 47 ≤ q) (ht : 13 ≤ t) :
  {b['lower']} ≤ a+f+r+e+p+q+t := by omega
theorem cutoff (g d a e p q t : Nat) (hg : {b['tapeCutoff']} ≤ g)
  (hd : 111 ≤ d) (ha : {other['paid']} ≤ a) (he : 54 ≤ e)
  (hp : 37 ≤ p) (hq : 47 ≤ q) (ht : 13 ≤ t) :
  2887 ≤ g+d+a+e+p+q+t := by omega
#print axioms allThree
#print axioms Price0.endpoint
#print axioms combined
#print axioms cutoff
end BubbleGate
'''
    return src
~~~~~~

<a id="src-gates-py"></a>
## gates.py

[回到本节](README.md)

~~~~~~python
"""A fractional-safe tape return, and the bottom guard at the 10/10a seam."""
import json,math,subprocess
from itertools import product
from fractions import Fraction as Q
from bubble import ROOT,need,box,runs
from geometry import basin
def owners(rs,x,yy):
    return [n for n,a in rs.items() if a['x']<=x<a['x']+a['width'] and a['y']<=yy<a['y']+a['height']]
def mark(rs,F,d):
    r=rs['11'];L,T,W,H=(r[k] for k in ('x','y','width','height'));B=T+H
    C=box(L,T-32,W,H+32+13)-F;S=basin(C,(3401//8,-2422//8))
    # When Y<0 and X>0, the integer Grid rectangle of a physical foot
    # (x,f) is [floor x-4, floor x+4) x [ceil f-h,ceil f).
    # Fractional writes must not be rounded to the nearest foot.
    Lf,Hf=d['curveCheckedFoot'];lo=Lf-27;hi=Hf+30
    # Even a fresh curve pose planted inside rock on the OTHER side of the
    # camera can be clamped into rock. Any bounded first successful motion
    # touches native air; all interior candidates at this rim are still west.
    fringe=box(L,lo,24,hi-lo+1)
    need(not (fringe-F-S),'foreign basin within reach of planted rim pose')
    need(L+24<rs['12']['x'] and Lf-18>=rs['12z']['y']+rs['12z']['height'],'clamp can already see an upper level')
    opp=[n for n,a in rs.items() if n!='11z' and max(a['y'],rs['11z']['y'])<
         min(a['y']+a['height'],rs['11z']['y']+rs['11z']['height'])]
    need(opp==['11'] and d['curveWriteX'][1]+6<L-4,'a write can reach across the seam without a sweep')
    # If a main H sweep enters 11 through its rim, y within the till-now
    # generous write band, then the rim cells themselves are priced. Only
    # three native rows can admit it. Any later corrections intersect the
    # same basin. Permit room-11z ordinary exits the full side sensing
    # Y range, and a camera-normalized (possibly embedded) X on the rim.
    rim=box(L,lo,8,hi-lo+1)-F
    need(sorted(j for i,j in rim)==[-313,-312,-311] and rim<=S,'unexpected open lateral sensor')
    far=max(8*(i+1) for i,j in S)
    sp=sorted(rs['11']['spawns'])
    need(sp==[[3400,-2432],[3568,-2432],[3720,-2432]] and
         # one extra pixel for accepting a fractional centre
         2*(far+1)<sp[1][0]+sp[2][0] and far+1<rs['10a']['x'],'east spawn sold from west lateral')
    ndown=0;cols=set()
    for x,j,h in product(range(L+4,L+W-3),range(B+1,B+13),(6,11)):
        if not box(x-4,j-6,8,6)<=S:continue
        # Q at either end of the full ceil(F) interval. Horizontal owner
        # boundaries and tile walls are integral, giving the same floor X.
        loY=math.floor(j-1-h/2+12);hiY=math.floor(j-h/2+12)
        need(all(owners(rs,x,p)==['10'] for p in range(loY,hiY+1)) and
             not box(x-4,j-h+4,8,h)&F,'fractional west descent fails to commit')
        ndown+=1;cols.add(x)
    # Both initial west sockets from 10 retain a common free foot core
    # under every fractional Y and X; all re-entry positions on this shore
    # reselect only one of the two western native spawns.
    starts=0
    for a,b in [(3396,3412),(3580,3596)]:
        for x,j in product(range(a,b+1),range(-2426,-2419)):
            need(box(x-4,j-6,8,6)<=S,'fractional bottom arrival crosses rock')
            starts+=1
    # East NORMAL resident: a broader than necessary roof band at the final
    # check. At the previous check F>=T+3. Local primary up<=6 and stale
    # vertical ride <=7, no fresh roof movers. If center would go above
    # the source top, either lookup is 12 or we keep the counterexample.
    E=basin(C,(3710//8,-2422//8));up=set();nr=0
    for x,j,h in product(range(L+4,L+W-3),range(T-11,T+7),(6,11)):
        if j-1-h/2>=T or not box(x-4,j-1,8,1)<=E:continue
        for a in range(math.floor(j-1-h/2-12),min(T-12,math.floor(j-h/2-12))+1):
            need(owners(rs,x,a)==['12'],'fractional east roof lookup ambiguous');nr+=1
        up.add(x)
    need(runs(up)==[[3436,3452]],'direct upper socket grew')
    return dict(rimYSpan=[lo,hi],throughRimRows=[8*j for i,j in sorted(rim)],westAirCells=len(S),
        westRegionRightEdge=far,eastRespawnBisector=(sp[1][0]+sp[2][0])//2,
        westDownX=runs(cols),westDownPhaseProbes=ndown,westUpstreamStartCores=starts,
        eastUpPhaseProbes=nr,first12FloorX=runs(up),
        first12PhysicalFootCover=[T-11,T-4],normalization='lower inclusive, upper exclusive')

def ten(rs,F,attrs):
    r=rs['10'];L,T,W,H=[r[k] for k in ('x','y','width','height')];B=T+H
    x,y=3480,-2216
    z=next(e for e in r['entities'] if e['type']=='zipMover')
    need((z['x'],z['y'],z['width'],z['height'],z['nodes'])==(x,y,48,16,[[3480,-2264]]) and
         not attrs['10'].get('disableDownTransition') and not r['triggers'],'different bottom ejection')
    raw=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(ROOT/'optimality/gateway/zipaudit.ps1')],
                   capture_output=True,text=True,check=True,timeout=20).stdout)
    seq=[]
    for rate,a,b in [(2,y,y-48),(.5,y-48,y)]:
        for v in raw:
            if v['s']==rate:
                q=Q(a)+(b-a)*Q(v['e'])
                seq.append((math.ceil(q-Q(33,64)),math.floor(q+Q(33,64))))
        seq+=[seq[-1]]*3
    down=max(H-l for i,(l,h) in enumerate(seq) for L,H in (seq+seq[:2])[i:i+3])
    need(down==2,'stale downward following')
    # A late real squish from this car can only attempt feet up to its
    # bottom +18. Every such beyond-B target is rock; no living rescue can
    # be planted underneath the room by the mover.
    shove=(x-16,B-8,48+32,y+16+18-(B-8)+1)
    need(box(*shove)<=F,'possible under-floor mover placement')
    pre=down+3 # slat align/boost UP, ground pull/down snap <=3
    cap=pre+6 # <=5 down (corner slide in place of a blocked pixel); spare 1
    nb=0;cs=set()
    for x,j,h in product(range(L+4,L+W-3),range(B+1,B+cap+1),(6,11)):
        if box(x-4,j-6,8,6)&F:continue
        for q in range(math.floor(j-1-h/2+12),math.floor(j-h/2+12)+1):
            need(owners(rs,x,q)==['9b'],'first bottom check points elsewhere');nb+=1
        need(not box(x-4,j-h+4,8,h)&F,'receiving rock cancels bottom trigger');cs.add(x)
    need(runs(cs)==[[3580,3612]],'width of direct drop')
    # A fresh clamp at the instant of a bottom crossing must also be ruled
    # out. At both rims the whole near-bottom belt is rock: no exit/return
    # sweep can enter it from the side in this one regular update.
    rim=[(L-8,B-26,16,34),(L+W-8,B-26,16,34)]
    right=(L+W-8,T-24,16,B+8-(T-24))
    need(all(box(*z)<=F for z in rim+[right]),'broken side / bottom curtain')
    need(pre<8+6 and max(v[0] for v in r['spawns'])<=L+W-4,'underpass or beyond-rim restart')
    return dict(bodyDownBeforeMain=pre,firstDownFootOverrun=cap,downProbes=nb,downColumns=runs(cs),
                carEjectionShield=shove,nearBottomRims=rim,rightShield=right,noRightSideTo10a=True)
~~~~~~

<a id="src-toll-py"></a>
## toll.py

[回到本节](README.md)

~~~~~~python
"""Three ordered geometric cuts INSIDE 10a; keep costs on the same
last-charge interface rather than separately taking the best heights."""
import math,sys
from itertools import product
from fractions import Fraction as Q
from bubble import ROOT,need,box,runs
from geometry import basin
from gates import owners
from mapaudit import read
sys.path.insert(0,str(ROOT/'optimality/landmarks'))
from prefix import storeH,build_map,tighten_rates,price
from graph import shortest
from gategeom import f32

def fast_clock():
    # Coroutine sets waitTimer on the launch tick, subtracts one base
    # DeltaTime per ordinary entity update, and resumes on the NEXT tick.
    dt=f32(.0166667);t=f32(.15);wait=[]
    while t>0:wait.append(t);t=f32(t-dt)
    duration=1+len(wait)
    # If slat drift actually took a -1 pixel, the remaining fractional
    # credit cannot also round the following upward integration to -5.
    # A blocked first request zeros the counter instead.
    e=Q(1,2**18);drift=Q(f32(-40*dt));impulse=Q(f32(-240*dt))
    afterMinusOne=-Q(1,2)+drift-e+1-e
    need(duration<=11 and afterMinusOne+impulse-e>-Q(9,2) and
         -Q(1,2)+impulse-e>-Q(11,2) and 11*5<63 and
         f32(f32(.1)-dt)>0,'refill/flight or shared-remainder clock changed')
    return dict(binary32BaseDelta=dt,launchAndWaitUpdates=duration,admittedFast=11,
                maximumIntegerRiseWithSlatDrift=5,admittedSingleFastRise=55)

def mountain(rs,F):
    r=rs['10a'];L,T,W,H=[r[k] for k in ('x','y','width','height')];B=T+H
    need((L,T,W,H)==(3672,-2416,320,224) and r['spawns']==[[3824,-2216]] and
      {e['type'] for e in r['entities']}=={'spikesUp','spikesRight','jumpThru','refill'},'dynamic ascent')
    sl=sorted((e['x'],e['y'],e['width']) for e in r['entities'] if e['type']=='jumpThru')
    need(sl==[(3720,-2320,16),(3816,-2216,16),(3960,-2336,16)] and
         [(e['x'],e['y']) for e in r['entities'] if e['type']=='refill']==[(3928,-2320)],'different charge market')
    # Clipping the air graph at bottom+8 matters: bottom+9 would add
    # another WHOLE tile row of the lower room and a counterfeit bypass.
    ndown=0
    for x,j,h in product(range(L+4,L+W-3),range(B+1,B+10),(6,11)):
        if box(x-4,j-6,8,6)&F:continue
        need(not box(x-4,j-h+4,8,h)&F and
             all(owners(rs,x,q)==['9b'] for q in range(math.floor(j-1-h/2+12),math.floor(j-h/2+12)+1)),
             'uncommitted lower crossing')
        ndown+=1
    need(all(box(a,B-20,8,28)<=F for a in (L,L+W-8)), 'possible embedded rim/bottom warp')
    high=-2344;col=3740
    air=box(L,high,W,B+8-high)-F;S=basin(air,(3824//8,-2200//8))
    need(min(i*8 for i,j in S)==3808 and not any(i in [L//8,(L+W-1)//8,col//8] for i,j in S),
         'high rock can be bypassed')
    for x in range(3812,3829):
        for j in [-2197,-2196]:need(box(x-4,j-6,8,6)<=S,'source not in low-side chamber')
    need(box(3820,-2222,8,6)<=S,'local reset bypass')
    # Immediately before the first high crossing, the last surviving
    # clipped footprint includes the top row of this shore. Its WHOLE
    # 8-pixel width has to fit there, even for an upcoming diagonal nudge.
    eastColumn=runs(x for x in range(L+4,L+W-3) if box(x-4,high,8,1)<=S)
    need(eastColumn==[[3900,3972]],'different first ridge X window')
    # Every core spanning this column, including within a diagonal corner
    # correction, must fit the real 6-pixel height of the thinnest body.
    slots=runs(y for y in range(T-16,B+8) if (col//8,y//8) not in F)
    need(slots==[[-2272,-2217]],'shaft hood can be bypassed')
    # On the last passage only the western slat can ever affect the future.
    # Above it, there are no solid floors and no upward horizontal dash
    # corner (the latter would require a free target with Solid 1px below).
    poses=0
    for x,j,h in product(range(L+4,col+6),range(T-13,-2321),(6,11)):
        if box(x-4,j-h,8,h)&F:continue
        poses+=1;need(not box(x-4,j-h+1,8,h)&F,'upper shaft can refund or nudge up')
    # Buy complete tick boundaries: post-high F<=high+8, post-last-hood
    # F>=-2273. In the -2267 neighbourhood no slat can snap upward. The
    # three samples are ordered even if the horizontal sweep was enormous.
    hiF=high+8;lowF=-2273;tar=Q(2*T+11,2)
    a=[(-2339,-2318),(-2219,-2198)];b=[(-2323,-2302)]
    Hs=lambda f,bs:storeH(Q(f),bs)
    need(Hs(-2217,a)==Hs(-2198,a),'free reset may be faster; reprice')
    def up(delta,cold):return math.ceil(delta/(Q(4001,1000) if cold else 6))
    each={}
    for cold in (False,True):
        discount=1 if cold else 0
        n1=up(Hs(-2216-discount,a)-Hs(hiF,a),cold)
        n2=math.ceil(Q(lowF-hiF,8))
        rows=[]
        for j in range(-2336,-2329):
            # Last entry to the permanently high suffix: preceding completed
            # F>=-2330. No slat reposition can finish above that threshold
            # in one update; no movers. Give an extra integer rounding cell.
            n3=up(Hs(lowF-discount,b)-Hs(j,b),cold)
            gap=Q(j-1-discount)-tar
            if cold:
                # At most ONE acquisition of a faster-than-160 ascent can
                # affect this suffix: still in an UP/diag cast, or a new one.
                # The two are not independently purchasable. See README.
                n4=next(n for n in range(50) if min(n,11)*Q(4001,1000)+3*max(0,n-11)>=gap)
            else:n4=up(gap,False)
            rows.append([j,n3,n4,n3+n4])
        body=n1+n2+min(z[-1] for z in rows)
        each['clean' if cold else 'other']=dict(toRidge=n1,mandatoryDescent=n2,upperParts=rows,body=body,paid=body-2+37)
    def mask(A):
        return [sum(1<<(i-L//8) for i,jj in A if jj==j) for j in range(high//8,(B+7)//8+1)]
    return dict(solidOnlyAbove=high,sourceAirRows=mask(air),lowerShoreRows=mask(S),shoreCells=len(S),
            firstRidgePriorFloorX=eastColumn,shaftColumn=col,shaftWindows=slots,highSampleAtMost=hiF,lowSampleAtLeast=lowF,
            firstFreeBands=a,lastFreeBands=b,noFloorPoses=poses,firstDownProbes=ndown,
            finalArea='last passage under hood; ceil(F) and remaining charge coupled',fastClock=fast_clock(),rates=each)

def algebra(rs,F,C):
    g=read(ROOT/'optimality/gateway/certificate.json')['socket'];ar,rf,_,_,_=build_map(rs,F,g)
    tighten_rates(ar,rs);parts=price(ar,rs,rf)
    V,I,E,R=ar.graph();start=I['4',ar.arrival('4',parts[-1]['targetReadyFloorAtLeast'])]
    gates={'10','10a'}
    def price_to(target):
        # Stop at first of the two. Only a real 9b up passage can be first.
        rev=[[] for _ in V]
        for v,es in enumerate(E):
            if V[v][0] in gates:continue
            for w,c in es:
                if V[w][0] in gates and V[w][0]!=target:continue
                rev[w].append((v,c))
        d=shortest(rev,[i for i,(n,_) in enumerate(V) if n==target])
        return d
    a=price_to('10a');b=price_to('10')
    c=shortest(R,[i for i,(n,f) in enumerate(V) if n=='end'])
    post=min(c[i] for i,(n,f) in enumerate(V) if n=='12')
    # Store the 3 duals separately. Only edges in the corresponding
    # first-hit subgraph need the first two inequalities.
    out=[]
    for ds,cap,target in [(a,a[start],'10a'),(b,b[start],'10'),(c,post,'end')]:
        val=[min(cap,v) for v in ds];vs=sorted(set(val));ix={v:i for i,v in enumerate(vs)}
        arcs=set()
        for v,es in enumerate(E):
            if target!='end' and V[v][0] in gates:continue
            for w,k in es:
                if target!='end' and V[w][0] in gates and V[w][0]!=target:continue
                need(val[v]<=k+val[w],'bad first-hit dual')
                arcs.add((ix[val[v]],ix[val[w]],k))
        ids=lambda name:sorted({ix[val[i]] for i,(n,f) in enumerate(V) if n==name})
        src=ids('12') if target=='end' else [ix[val[start]]]
        need(all(vs[i]==cap for i in src) and all(vs[i]==0 for i in ids(target)),'failed endpoints')
        out.append(dict(target=target,lower=cap,values=vs,arcs=sorted(arcs),starts=src,ends=ids(target)))
    return out

def cut(C):
    A=C['projection'];gates={'12','12z'}
    # Product with the true 11 receiving side. Prior to upper, a return
    # from tape may have an active fly or a fractional foot; W includes
    # the proved planted left-rim class. Give it arbitrary old resources.
    W,E='11:W','11:E';targets=[('9b','10a'),('10a',E),(E,'12')]
    P={}
    for v in (set(A)-{'11'})|{E,W}:
        n='11' if v in (W,E) else v
        dest=[]
        for q in A[n]:
            if n=='10' and q=='10a':continue
            if v==W and q in {'10a','12','12z'}:continue
            if v==E and q=='12z':continue
            if n=='11z' and q=='12z':continue
            if q=='11':
                if n in ('10','11z'):dest.append(W)
                elif n=='10a':dest.append(E)
                else:dest.extend([E,W]) # post-upper deliberately unrestricted
            else:dest.append(q)
        P[v]=sorted(set(dest+['1']))
    def reach(block):
        S={'1'};todo=['1']
        for v in todo:
            # Stop the prefix at the FIRST upper component.
            if v in gates:continue
            for w in P[v]:
                if (v,w)!=block and w not in S:S.add(w);todo.append(w)
        return S
    shores=[sorted(reach(t)) for t in targets]
    need(all(not set(s)&gates for s in shores) and reach(None)&gates=={'12'},'a required edge missing')
    need(all('10a' not in P[n] for n in ('10',W,'11z')),'back-door 10a acquisition')
    pre=reach(('10a',E))
    need({n for n in pre if '10a' in P[n]}=={'9b'} and {n for n in pre if E in P[n]}=={'10a'},
         'unpriced first east 11 incoming')
    return dict(upper=sorted(gates),adj=P,required=targets,shores=shores,upperFirstOnly=['12'])
~~~~~~
