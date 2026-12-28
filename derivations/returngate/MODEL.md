# returngate · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[ReturnGate.lean](ReturnGate.lean)

- [check.py](#src-check-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Verify a question about ORDER, not a ban on western histories.

Only the new obligations are discharged here. Re-run the linked parent
checkers for the old obligations. Neither run uses a live game.
"""
from pathlib import Path
import itertools,sys,math,struct,json,subprocess,argparse
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
P=HERE.parent
sys.path.insert(0,str(P/'passgraph'))
from export import ROOT,read,sh,box,atlas,need
from interface import sources,KB
from films import START,EXE,rows_from_receipt,join,runs

def single(v):return struct.unpack('<f',struct.pack('<f',v))[0]
def clock(k):
    dt=single(.0166667)
    need(dt==k['source']['unitDelta'],'game clock')
    p=single(0);c=[]
    while p<1:
        c.append(p);p=single(p+single(dt/single(.65)))
    countdown=[]
    for delay in [.1,.2]:
        t=single(delay);n=0
        while t>0:t=single(t-dt);n+=1
        countdown.append(n)
    need(len(c)==39 and c[-1]<.976 and countdown==[6,12],'timer boundaries')
    # Error allowance on a velocity times dt plus local binary32 remainder.
    for u,x in [(40,667),(120,2001),(160,2668),(240,4001)]:
        need(Q(dt)*u+Q(1,2**18)<Q(x,1000),('step',u))
    need(Q(dt)+Q(1,2**21)<Q(1667,100000),'horizontal multiplier')
    return dict(dt=dt,cameraCalls=len(c)+1,after38=c[-1],counts=countdown)

def wires():
    tokens={
      'Player':['wallSpeedRetentionTimer > 0f','Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained)',
                'Speed.X = wallSpeedRetained;', 'Speed.X = 170f * (float)dir;',
                'hopWaitXSpeed = (float)Facing * 100f;', 'wallBoostTimer = 0f;',
                'Speed.Y = Math.Min(Speed.Y, -120f);','MoveV(-40f * Engine.DeltaTime);',
                'MoveVExact(3);','if (!OnGround(Position + new Vector2(i, 0f)))','Speed.X *= 1.2f;',
                'Speed.X = 260f * (float)Facing;', 'Speed.X *= 1.25f;', 'Speed.X += 40f * (float)moveX;',
                'if (SuperWallJumpAngleCheck)','private void SuperWallJump(int dir)',
                'return CollideCheck(solid, Position + Vector2.UnitX * (float)Facing);',
                'if (!onGround && DashAttacking && DashDir.Y == 0f'],
      'Solid':['return GetPlayerRider() != null;', 'return CollideFirst<Player>(Position - Vector2.UnitY)'],
      'LedgeBlocker':['JumpThruBoostCheck(Player player)','player.Position - Vector2.UnitY * 2f'],
      'Actor':['if (moveV > 0 && !IgnoreJumpThrus)','CollideFirstOutside<JumpThru>',
               'return CollideCheckOutside<JumpThru>', 'MidpointRounding.ToEven'],
      'CrumblePlatform':['yield return 0.2f;', 'GetPlayerOnTop() != null', 'Collidable = false;'],
      'ZipMover':['!HasPlayerRider()', 'yield return 0.1f;', 'MoveTo(vector);'],
      'Cassette':['level.PauseLock = true;','level.Frozen = true;','p < 1.5f','player.StartCassetteFly'],
      'CassetteBlock':['ShiftSize(1);','ShiftSize(2);','ShiftSize(Collidable ? 1 : (-1));'],
      'Level':['float cameraAt = 0f;', 'Session.Time += ticks;', 'OnEndOfFrame += () =>',
               'Engine.TimeRate = 1f;', 'NextTransitionDuration = 0.65f;', 'transition.Update();',
               'dirPad = direction * 12f;', 'while (direction.X != 0f && playerTo.Y >= (float)Bounds.Bottom)'],
      'CS01_Ending':['level.RegisterAreaComplete();']}
    res={}
    for stem,terms in tokens.items():
        p=KB/(stem+'.cs');s=p.read_text(encoding='utf-8-sig')
        need(all(t in s for t in terms),(stem,[t for t in terms if t not in s]))
        if stem in ('Player','ZipMover','CrumblePlatform','CassetteBlock'):need('Tags.TransitionUpdate' not in s,stem)
        if stem=='Level':
            seq=s[s.index('public override void Update()'):]
            need(seq.index('UpdateTime();',seq.index('int num = 10;'))<seq.index('transition.Update();'),'update ordering')
        res[stem]=sh(p)
    return res

def films():
    D=ROOT/'fork1/race_resume';res=read(D/'result.json')
    need([res[k] for k in ('completed','valid','recorded_from_start','map','side','slot','native_ticks_100ns')]
         ==[True,True,True,'Celeste/1-ForsakenCity','A',14,490790000],'not the official reference')
    movie=ROOT/res['source'];w0=P/'landmarks/branch10-west.json';z=P/'forkcut/to-11z.json'
    row=rows_from_receipt(movie);west=join(row[:14],enter_after_last=True)+read(w0)['inputs']
    words=[join(row),west,west+['8'],west+read(z)['extra']]
    a,b,n,c=runs([dict(inputs=p,stop_on_room=False,time=True,player=True,track=['ZipMover']) for p in words])
    need(all(r['ok'] and not r['warnings'] and not r['transitioning'] for r in [a,b,n,c]),'replay warning')
    need([r['time'] for r in [a,b,n,c]]==[t*170000 for t in [2887,2400,2408,2577]] and
         a['events'][-1][1:]==['cutscene','end_city'] and b['room']=='11' and c['room']=='11z','controls')
    base=read(START)['frame']
    def g(r,f):return r['times'][f-base-1]//170000
    def timeline(r):
        o=[];last=None
        for t,e,m in r['events']:
            if e=='room':last=t,m
            if e=='entered' and m in ('10','10a','11','11z','12','12a','end'):
                need(last==(t-40,m) and g(r,t)==g(r,t-40)+40,'camera clock')
                o.append([m,g(r,t-40),g(r,t)])
        return o
    o=timeline(a);w=timeline(c)
    need(w==[['10',2086,2126],['11',2360,2400],['11z',2537,2577]],'west history')
    wanted=dict(Position=[3401,-2421],Speed=[0,-105],movementCounter=[0,0],forceMoveXTimer=0,
        varJumpTimer=.2,varJumpSpeed=-105,AutoJump=True,dashCooldownTimer=.2,currentLiftSpeed=[0,0],
        hopWaitX=0,wallSpeedRetentionTimer=0,wallBoostTimer=0,IgnoreJumpThrus=False,wasDucking=False,
        DashDir=[0,-1],jumpGraceTimer=0)
    pr=b['player']
    need(all(pr[k]==v for k,v in wanted.items()) and pr['StateMachine.State']==0 and
        pr['liftSpeedTimer']<=0 and pr['EnforceLevelBounds'],'wrong western label')
    clock=b['frames'][-1][0]
    need([clock,'entered','11'] in b['events'] and b['frames']==c['frames'][:len(b['frames'])],'unaligned prefix')
    first=next([t,g(c,t),x] for t,x,y in c['tracked']['Celeste.ZipMover@11#41'] if x!=3360)
    need(first[1]>2420 and abs(n['frames'][clock-base][2]+2423.41667)<.001,'delayed winch/slat')
    return dict(assets=[sh(q) for q in (START,EXE,movie,w0,z)],east=o,west=w,westernPose=wanted,
            westFirstCarDisplacement=first,slatProbe=n['frames'][-8:],terminal=g(a,a['events'][-1][0]))

def terminal(r,F,k):
    e=r['end']
    need([e[v] for v in ('x','y','height')]==[3840,-3208,180] and
         [(v['x'],v['y'],v['width']) for v in e['entities'] if v['type']=='jumpThru']==[(3888,-3048,24)] and
         {v['type'] for v in e['entities']}=={'jumpThru','memorial','memorialTextController','bonfire'} and
         [(v['x'],v['y']) for v in e['triggers'] if v['type']=='eventTrigger' and v['attrs']['event']=='end_city']==[(4080,-3088)],
         'new terminal force')
    need(k['terminalLease']['completeLeaseDecrementsBeforeEntryAtLeast']>=10,'live lift')
    need(box(3976,-3080,48,64)<=F and box(3856,-3048,32,32)<=F and box(3912,-3048,32,32)<=F,
         'missing crest')
    # Separation even after a 5px probe against either side. No ceilings
    # during the short prefix: column heights increase only downward.
    for x in range(3844,4078):
        openFoot=lambda a,y:not box(a-4,y-6,8,6)&F
        solid=False
        for f in range(-3120,-3015):
            if not openFoot(x,f):solid=True;continue
            need(not solid,'ceiling')
            need(not (any(not openFoot(x-j,f) for j in range(1,6)) and
                      any(not openFoot(x+j,f) for j in range(1,6))),'two sides')
    # F + vertical remainder, scaled by 1000, lower is higher.
    # No early inherited WB. Starting with update 12, allow the board
    # to take the entire remainder band above its surface for free.
    v=[-3033000]
    for i in range(1,17):
        prev=v[-1]
        board=min(prev,max(-3049200,prev-667)) if i<12 else min(prev,-3049200)
        v.append(board-(2001 if i<12 else 2668 if i==12 else 4001))
    need(v[-1]-500>-3080000,'at ridge before H17')
    need(4*(2668+667)+667+500<15000 and 5*(1751+667)+667+500<15000,'early slot')
    # If the old attack was cashed, its wallbounce reset X. There is
    # no leftover diagonal-down multiplier. Give +40 every update,
    # one anticipatory 1.201 (including FUTURE additions), +5 laterally
    # every update after the earliest possible new aim.
    heads=[]
    for wb in range(1,12):
        start=5 if wb<=7 else 7
        x=3908 if wb<=7 else 3972
        vs=[]
        for t in range(start+1,18):
            v0=max(170,170+40*(t-wb))
            if t>=13:v0=math.ceil(Q(max(325+40*(t-13),v0)*1201,1000))
            # For WB 6 or 7 the preceding slots are still within x<=3908.
            if t<wb:continue
            x+=v0*1667//100000+1+(5 if t>=13 else 0)
            vs.append([t,v0,x])
        need(x<4076,('early WB may reach end',wb,x))
        heads.append(dict(wb=wb,upper=vs))
    return dict(noEarlyWB=v,afterWB=heads,maxWestColumn=max(q['upper'][-1][2] for q in heads),paid=18)

def paths(g,n,d,deny=()):
    if n=='10a':return [[n]]
    if not d:return []
    a=[]
    for q in g[n]:
        # One-way free golden reset, not a camera. Don't loop at 1.
        if q=='1' and n=='1' or (n,q) in deny:continue
        for p in paths(g,q,d-int(q!='1'),deny):a.append([n]+p)
    return sorted(a)

def tape(r,F,g,b):
    few=paths(g,'11z',3)
    need(few==[['11z','11:W','9b','10a'],['11z','9','9b','10a']],'short trace')
    need({n for n in g if '11z' in g[n]}=={'11:E','11:W','12z'},'not first tape')
    z=r['11z']
    need(z['y']+z['height']==-2460 and r['9']['y']==-2088 and r['9b']['y']==-2192,'room starts')
    cs=[v for v in z['entities'] if v['type']=='cassetteBlock']
    low=max(v['y']+v['height'] for v in cs)
    need(len(cs)==7 and low==-2464 and len(b['tape']['columns'])==4,'case family')
    need([v['y']+v['height'] for v in z['entities'] if v['type']=='zipMover']==[-2560],'other active lift')
    need(b['tape']['beforeLongH'][1]+12<-2460 and single(.0166667)*40<1.5,'late cassette')
    # No repeated loading on an under-148 path with three ordinary doors.
    budget=4*37-1-3*40
    need(0<budget<28,'reset not excluded')
    # Bottom of a last contacting block at clock k, plus independent
    # squish and stale follow. Credit the contact update to BOTH sides.
    # Additional silent init +2; reserve another 6 even before tick 1.
    desc=[]
    for t in range(1,budget+1):
        f=max([-2460+12*t]+[low+8+4*k+20+12*(t-k+1) for k in range(1,t+1)])
        desc.append(f)
    # In 11W after a legal side transfer the only mover is horizontal.
    other=max(-2460,b['west']['throughRimRows'][-1]+8,-2504+24+24)+8*budget
    need(max(desc)+12<r['9']['y'] and other+12<r['9b']['y'],'fast drop')
    return dict(triples=few,freeAfterThree=budget,maxFeetByStep=desc,into9AtMost=max(desc)+12,
                into9bAtMost=other+12,returnPrice=148)

def gates(r,F,g,b,fk,clk):
    n='11:W';w=r['11']
    need(g[n]==['1','10','11z','9','9b'] and b['west']['westDownX']==[[3396,3412],[3580,3596]] and
         b['tenRight']['downColumns']==[[3580,3612]],'drop sockets')
    deny=[(n,'9'),(n,'9b'),(n,'11z'),('10','9')]
    simple=paths(g,n,4,deny)
    need(simple==[[n,'10','9b','10a']],'unpriced ordinary detour')
    z=next(e for e in w['entities'] if e['type']=='zipMover' and e['id']==41)
    need([z[v] for v in ('x','y','width','height','nodes')]==[3360,-2504,24,24,[[3416,-2504]]],'west blocker')
    need(fk['room11']['pusherZones'][1]==[3344,-2526,112,68],'west car influence')
    # With the car HOME not even the 6px body can occupy this 7-column
    # ribbon. Count the counterfactuals when removing the car.
    def visits(a):
        return [[x,f] for x in range(3357,3364) for f in range(-2510,-2403) if not box(x-4,f-6,8,6)&a]
    bare=visits(F)
    need(not visits(F|box(3360,-2504,24,24)) and bare,'no interlock')
    h=[-2421]
    for t in range(1,21):
        h.append(min(h[-1],max(-2433,h[-1]-(1 if t<=11 else 6)))-(3 if t<=11 else 5))
    first=next(t for t,f in enumerate(h) if f-11<-2480)
    wall=next(t for t,f in enumerate(h) if f<=-2480)
    need(h[-1]>=-2510 and first+clk['counts'][0]>=20 and first==14 and wall==16,'changed contact time')
    need([(e['x'],e['y'],e['width']) for e in w['entities'] if e['type']=='jumpThru']==[(3392,-2432,24),(3704,-2432,24)],
         'missing slat')
    # West head: 2 mandatory auto steps followed by even a fully cut
    # jump at update 3 (a later one rises at least as far). Grant just
    # one overlap. Negative y through update 9.
    clear=[x for x in range(3396,3413) if not box(x-4-5,-2444,18,23)&F]
    need(clear==list(range(3401,3408)) and
         [e['type'] for e in w['entities'] if abs(e['x']-3401)<70 and abs(e['y']+2423)<42]==['jumpThru']
         and all(min(w['spawns'],key=lambda p:(x-p[0])**2+(-2421-p[1])**2)==[3400,-2432] for x in clear)
         and 105*2+sum(105-15*k for k in range(7))+40>11*60+5 and
         not box(3392,-2432,24,16)&F,'early leading board')
    # The initial all-rock test failed on the lower right corner. Check
    # its precise shape AND prove a continuous exclusion in body space.
    notch=sorted([8*x,8*y] for x,y in box(3416,-2432,40,32)-F)
    need(notch==[[3440,-2408],[3448,-2408]],'slat wall changed')
    sealed=0
    for x in itertools.chain(range(3356,3396),range(3413,3444)):
        for f in range(-2431,-2403):
            need(box(x-4,f-6,8,6)&F,('slat bypass',x,f))
            sealed+=1
    need(box(3512,-2480,32,80)<=F,'unguarded ridge')
    need(all(x-4<3416 and x+4>3392 for x in range(3396-4,3412+5)),'slip drops through')
    need(w['spawns']==[[3400,-2432],[3720,-2432],[3568,-2432]] and
         all(q['type']=='cameraTargetTrigger' for q in w['triggers']),'respawn')
    falls=math.ceil(Q(2480-2415,8))
    return dict(centralColumns=clear,noTapeShort=simple,openWithoutCar=len(bare),openWithCar=0,
                highFoot=h,notch=notch,blockedPoses=sealed,
                firstRider=first,firstToTape=21+40,firstRidge=wall,dropReads=falls,firstTo10=wall+falls-1)

def rebuild(r,F,fk,b):
    plug=fk['cork'];h=r['10'];a=r['9b']
    need(plug['plug']==[3576,-2352,24,8] and plug['activatingSidePoseCount']==0 and
         plug['activatingTopFoot']==-2352 and all(box(*z)<=F for z in plug['solidWalls']),'plug sensors')
    spawn=lambda x:min(h['spawns'],key=lambda p:(x-p[0])**2+(-2404-p[1])**2)
    need(not h['triggers'] and all(spawn(x)==[3592,-2400] for x in range(3580,3597)),'restart escape')
    need(b['west']['westDownX'][1]==[3580,3596] and
         all(not box(x-4,-2416,8,64)&F for x in range(3580,3597)),'shaft placement')
    tops=sorted({y for y in range(-2352,-2215,8) for x in range(3352,3672,8)
                 if (x//8,y//8) in F and (x//8,y//8-1) not in F})
    need(tops==[-2232,-2216] and {e['y'] for e in h['entities'] if e['type']=='jumpThru'}=={-2360,-2208}
         and [(e['x'],e['y'],e['width'],e['nodes']) for e in h['entities'] if e['type']=='zipMover']
         ==[(3480,-2216,48,[[3480,-2264]])],'new support before first car')
    need(9*5+3<52 and 8*5+3<48,'early crumble')
    # Z = F + 2 max(0,r). Permit the 3px floor snap and a whole
    # positive remainder credit even if it is not a legal dash day.
    stream=[-2351000]
    while stream[-1]<-2216000:
        v=stream[-1]
        stream.append(max([v]+[(x+1)*1000 for x in tops if v>=(x-3)*1000])+4001)
    need(len(stream)-1==33,'fall calendar')
    # Short timed test in 9b, including the upper trigger guard.
    need(b['tenRight']['firstDownFootOverrun']==11 and
         a['y']==-2192 and [(e['y'],e['nodes'][0][1]) for e in a['entities'] if e['type']=='zipMover']==[(-2120,-2120)],
         '9b secondary motion')
    need({e['y'] for e in a['entities'] if e['type']=='jumpThru'}=={-2160,-2128,-2104,-2088,-2040},'9b plates')
    missing=[(x,f) for x in range(3613,3620) for f in range(-2196,-2122) if not box(x-4,f-6,8,6)&F]
    need(not missing and -2180+7*8<-2122 and -2189-6>=-2196,'9b bottom gate')
    # After first reaching or crossing the underpass, even start at
    # -2146 and give away the entire 2160 board band whenever useful.
    rise=[-2146]
    while rise[-1]>-2187:rise.append(min(rise[-1],-2162)-6)
    need(len(rise)-1==5,'unexpected return rise')
    return dict(topBeforeFirstRide=tops,fall=stream,firstLanding=10,stall=12,
                shaft=10+12+len(stream)-1,wall9b=[3613,3619,-2196,-2123],passage=8,
                finalRise=rise,cross9b=8+len(rise)-1)

def order(graph):
    # The recognizer remembers whether W was taken before E. Reaching '12'
    # in this larger, deliberately optimistic graph is NOT a movie.
    origin=('1',False,False)
    walk={origin:['1']}
    queue=[origin]
    for r,w,e in queue:
        for s in graph[r]:
            nxt=(s,w or (not e and (r,s)==('9b','10')),e or (r,s)==('9b','10a'))
            if nxt not in walk:
                walk[nxt]=walk[r,w,e]+[s]
                queue.append(nxt)
    for n in ['12','12z','end']:
        for west in [False,True]:
            need((n,west,True) in walk and (n,west,False) not in walk,('wrong accepted language',n,west))
    return dict(reachable=len(queue),firstWestThenEast=walk['12',True,True],
                eastWithNoPriorWest=walk['12',False,True],neverEast=[])

def main(write=False,challenge=False):
    m,r,at,F=atlas()
    k,b,fk,s,pg=[read(P/n/'certificate.json') for n in
                 ['landmarks','bubblegate','forkcut','shaftgate','passgraph']]
    need(sources(k,r,F,at,m)==pg['native'],'rebuild parent checkers')
    need(pg['bill']==dict(startTo6=454,west=539,east=537,from6ToEast11=673,
            suffix=[54,98,13],lower=1292,lowerMillis=21964,officialUpper=2887),'graph change')
    g=b['cut']['adj']
    need(b['cut']['required']==[['9b','10a'],['10a','11:E'],['11:E','12']] and
         k['roof']['9b']['survivingFootAtLeast']==-2189 and k['roof']['10']['survivingFootAtLeast']==-2413,
         'missing phase boundary')
    clk=clock(k);a=order(g);e=terminal(r,F,k);h=tape(r,F,g,b)
    w=gates(r,F,g,b,fk,clk);d=rebuild(r,F,fk,b)
    if challenge:
        # Perturb the *abstract graph*, not the game. A spurious upper
        # exit must invalidate necessity, and a shortcut the short price.
        for source,dest,test,err in [
            ('11:W','12',order,'wrong accepted language'),
            ('11z','9b',lambda gg:tape(r,F,gg,b),'short trace')]:
            gg={**g,source:g[source]+[dest]}
            try:test(gg)
            except ValueError as v:need(err in str(v),('wrong negative control',v))
            else:raise AssertionError('accepted invented edge')
            print('rejected abstract shortcut',source,dest,flush=True)
    # Re-price the ordinary transitions. No deletion of the two old
    # gifts for positioning at the ends of a body segment.
    cam=clk['cameraCalls']
    clean=min(z['body']-2+cam+8*(t=='reset') for t,z in s['conditional'].items())
    wide=sum(s['wide']['bodyParts'])-2+cam
    east=min(2*37,fk['east']['bodyLower']-2+cam)
    last=min(3*37,s['side']['firstBody']+s['winch']['body']-4+2*cam)
    need((clean,wide,east,last,e['paid'])==(139,102,57,104,18),'price dependency')
    rest=east+last+e['paid']
    bill=pg['bill']
    split=[bill['east']+min(clean,2*37+wide),bill['west']+2*37+wide]
    lo=bill['startTo6']+min(split)+rest
    tail=wide+rest
    fromTape=h['returnPrice']+tail
    m1=min(w['firstToTape'],2*37,28+37)+h['returnPrice']
    m2=w['firstTo10']+min(5*37,3*cam+d['shaft']+d['cross9b'])
    westEnd=2400+min(m1,m2)+tail
    need((lo,tail,m1,m2,westEnd,fromTape)==(1309,281,209,209,2890,429),'bridge to Lean')
    f=HERE/'ReturnGate.lean'
    v=subprocess.run([str(ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'),
          '-DwarningAsError=true',str(f)],capture_output=True,encoding='utf8',timeout=120)
    need(v.returncode==0 and all('ReturnGate.'+name in v.stdout for name in
         ['ranks','tube','tapeFall','westWitness','allWays']) and
         not any(t in v.stdout+v.stderr for t in ['sorryAx','Lean.ofReduceBool']),v.stdout+v.stderr)
    print(v.stdout.strip(),flush=True)
    scores=dict(parts=[454,split,rest],lower=lo,lowerMs=17*lo,upper=2887,
        clean=clean,wide=wide,east11=east,from12ToEnd=last,universalTerminal=e['paid'],
        postReturn=tail,firstTapeRemaining=fromTape,tapeCutoff=2887-fromTape,
        oldTapeEarliest=2577+fromTape,westernWithoutTape=m2,westernViaTape=m1,
        westOnlyThree=w['firstTo10']+3*cam+d['shaft']+d['cross9b'],
        conditionalCentralCutoff=2887-(westEnd-2400),firstWestWitnessEarliest=westEnd,firstWestWitnessMs=17*westEnd)
    record=dict(parent=sh(P/'passgraph/certificate.json'),sources=wires(),kernel=sh(f),clock=clk,
                order=a,terminal=e,tape=h,west=w,eastwardReturn=d,films=films(),bill=scores,liveAdvanced=False)
    dst=HERE/'certificate.json'
    if write:dst.write_bytes((json.dumps(record,indent=1)+'\n').encode('utf8'))
    need(read(dst)==record,'certificate mismatch')
    print(scores)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for flag in ('write','challenge'):parser.add_argument('--'+flag,action='store_true')
    main(**vars(parser.parse_args()))
~~~~~~
