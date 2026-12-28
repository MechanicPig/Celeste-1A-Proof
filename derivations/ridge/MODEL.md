# ridge · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Ridge.lean](Ridge.lean)

- [check.py](#src-check-py)
- [lean.py](#src-lean-py)
- [rates.py](#src-rates-py)
- [terrain.py](#src-terrain-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Recheck the high spine against the map, code guards, positive and
negative controls, inverse inequalities and Lean. Never sends live input."""
from terrain import *
from lean import lean
from films import START,EXE,rows_from_receipt,join,runs,sim
import argparse

def topology(g):
    # Lower door counts, through a third room as well as straight.
    nn=['11:E','12','12a','12z','end']
    incoming={w:sorted(u for u in g if w in g[u]) for w in nn}
    need(incoming=={'11:E':['10a','12','12z'],'12':['11:E','12a','12z'],
                    '12z':['12'],'12a':['12','end'],'end':['12a']},'new bypass')
    d={(v,w):0 if v==w else int(w!='1') if w in g[v] else 100 for v,w in itertools.product(g,repeat=2)}
    for k in g:
        for v,w in itertools.product(g,repeat=2):
            d[v,w]=min(d[v,w],d[v,k]+d[k,w])
    loop={x:min(int(v!='1')+d[v,x] for v in g[x]) for x in nn[:3]}
    need(min(loop.values())>=2,'short indirect loop')
    return dict(predecessors=incoming,repeat=loop)

def controls(ph):
    D=ROOT/'fork1/race_resume'
    result=read(D/'result.json')
    need([result[k] for k in ('map','side','slot','completed','recorded_from_start','valid','native_ticks_100ns')]
         ==['Celeste/1-ForsakenCity','A',14,True,True,True,490790000],'unverified upper')
    cand=ROOT/result['source']; hot=ROOT/'continuation/elevator18.head'
    archived=read(P/'eastmerge/certificate.json')
    rows=rows_from_receipt(cand)
    west=join(rows[:14],enter_after_last=True)+archived['controls']['inputsFrom9b'][2]+join(rows[15:])
    grab=read(D/'11.plan')['inputs'][:6]+['9,R,J','27,R','80,R,G']
    lift=join(rows[:16],enter_after_last=True)+grab
    words=[join(rows),west,lift,join(rows_from_receipt(hot))]
    def req(p):return dict(inputs=p,time=True,player=True,stop_on_room=False,track=['ZipMover','FallingBlock'])
    c,w,l,h=runs([req(a) for a in words])
    def enters(movie):
        t0=movie['frames'][0][0]
        return {n:(f,movie['times'][f-t0]//170000) for f,e,n in movie['events'] if e=='entered'}
    def arm(m,k,y0):
        rows=m['tracked'][k];top=next(t for t,_,f in rows if f<y0)
        arm=[int(y0-f) for t,_,f in rows if top-3<=t<=top+27]
        need(len(arm)>=4 and arm==ph[:len(arm)],('unexpected native acceleration',arm))
        return [top,arm]
    c11=arm(l,'Celeste.ZipMover@11#17',-2560)
    c12=arm(h,'Celeste.ZipMover@12a#6',-2840)
    need(c11[0]==3491 and len(c11[1])==31 and c12[0]==3863,'timing of actual motors')
    z=enters(c);near=enters(w)
    for v,price in [(c,2887),(w,3363)]:
        need(v['stop']=='cutscene' and v['events'][-1][1:]==['cutscene','end_city'] and
             v['time']==price*170000,'wrong movie')
    path=['10a','11','12','12a','end']
    need([z[n][1] for n in path]==[2072,2298,2484,2659,2834] and
         all(near[n][1]==z[n][1]+476 for n in path),'nonmatching arrivals')
    # Read physical (not subpixel) body and timers from the same chapter
    # prefix by replaying through selected action samples. Observations
    # on either side of the chamber switch must match the complete film.
    checks=[3389,3508,3511,3528,3529,3550,3590,3638,3640,3658,3661,3737,3777,3918,3958]
    f0=read(START)['frame']
    raw=sim.expand(words[0])
    events=[]
    for t,a in zip(checks,runs([dict(inputs=sim.compress(raw[:j-f0]),stop_on_room=False,time=True,
                         player=True,rows='last') for j in checks]),strict=True):
        i=t-f0-1;p=a['player']
        need(a['frames'][-1]==c['frames'][i] and a['time']==c['times'][i],'checkpoint drift')
        events.append([t,a['time']//170000,*p['Position'],p['movementCounter'][1],
                       p['liftSpeedTimer'],p['forceMoveXTimer'],p['dashCooldownTimer']])
    E={q[0]:q for q in events}
    def at(t,x,y):return E[t][2] in x and E[t][3] in y
    need(at(3508,range(3549,3572),range(-2674,-2615)) and at(3529,range(3453,3468),range(-2618,-2600))
         and at(3638,range(3565,3580),range(-2790,-2751)) and at(3658,range(3625,3636),range(-2730,-2680)),
         'section check')
    need(E[3590][5]<=0 and E[3590][-1]==.2 and E[3737][3]==E[3777][3]==-2758 and
         E[3777][4]==0,'handoff receipt')
    return dict(official=sh(D/'result.json'),movie=sh(cand),sim=sh(EXE),start=sh(START),
                east=[z[n][1] for n in path],west=[near[n][1] for n in path],probes=events,
                eastGrab=grab,firstArm=c11,otherCar=sh(hot),secondArm=c12)

def counter(r,F,ph):
    fails=[]
    for tile in [(3552,-2616),(3456,-2632),(3568,-2752),(3624,-2744),(3720,-2520)]:
        try:terrain(r,F-{(tile[0]//8,tile[1]//8)})
        except ValueError as e:
            need('open gate' in str(e) or 'grip geometry' in str(e),('other failure',tile,str(e)))
            fails.append([*tile,str(e)])
        else:raise ValueError(('insensitive to missing rock',tile))
    old=car(ph,'11',0,True)['body']
    hi=min(car(ph,'12a',y,True)['body'] for y in L)
    need(old<36 and hi<31,'missing clock did not change price')
    return dict(removedTiles=fails,unclocked=[old,hi])

def bills(early,crown,side,b):
    pg=read(P/'passgraph/certificate.json')['bill'];f=read(P/'forkcut/certificate.json')
    s=read(P/'shaftgate/certificate.json')
    need(b['parts']==[454,[676,715],179] and b['lower']==1309 and b['upper']==2887 and
         pg['east']==537 and pg['west']==539 and b['wide']==102 and b['clean']==139 and
         b['firstTapeRemaining']==429 and b['westernWithoutTape']==b['westernViaTape']==209 and
         b['universalTerminal']==18 and b['from12ToEnd']==104,'parent price change')
    need(f['east']['bodyLower']==19 and s['winch']['body']==19 and s['side']['firstBody']==9 and
        28+f['east']['bodyLower']>=early['whole'] and 28+s['side']['firstBody']>=side['most12'] and
        28+s['winch']['body']>=side['most12a'],'unpriced local reload')
    need(early['body']==36 and crown['low']==22 and side['optimum']==65 and
        side['independent']==53,'new relaxation result')
    one=early['whole']-2+40
    upper=min(4*37,side['optimum']-4+80)
    rate=min(one+upper,2*37+b['east11']+b['from12ToEnd'])
    terminal=rate+b['universalTerminal']
    post=b['wide']+terminal
    fresh=b['clean']+terminal
    lower=pg['startTo6']+min(pg['east']+fresh,pg['west']+74+post)
    wc=209+post;tc=148+post
    need((one,upper,rate,post,fresh,lower)==(84,141,225,345,382,1373),'arithmetic')
    return dict(first11East=one,first12=upper,throughEnd=rate,end=terminal-rate,
         fromFirstE=post,fromFirstENo11z=fresh,freshCutoff=2887-fresh,anyCutoff=2887-post,
         centralWestCutoff=2887-wc,centralExample=2400+wc,tapeCutoff=2887-tc,
         westEchoExample=2548+fresh,lower=lower,lowerMs=17*lower,upper=2887)

def run(write,challenge):
    parents=['passgraph','turngate','shaftgate','bubblegate','forkcut','returngate','eastmerge']
    assets={n:sh(P/n/'certificate.json') for n in parents}
    B=read(P/'bubblegate/certificate.json')
    ret=read(P/'returngate/certificate.json')
    need(ret['parent']==assets['passgraph'],'wrong parent')
    r,F,src=source_map()
    T=terrain(r,F);clean=clean_guard(r,F,B,ret)
    p=topology(B['cut']['adj'])
    t=timing();ph=t['rail']
    a,b,c=price(ph)
    dual=reverse(ph,c['priceBands'],a)
    bil=bills(a,b,c,ret['bill'])
    print('forward + inverse',dual['tests'],dual['worstMiss'],'milli; bills',bil,flush=True)
    if challenge:print('guard checks',counter(r,F,ph),flush=True)
    log=controls(ph);k=lean(ph,write)
    entries=read(P/'eastmerge/certificate.json')['table']
    need(len(entries)==68 and min(z['late'] for z in entries)==2523 and
         all(z['late']+bil['fromFirstENo11z']>2887 for z in entries),'western cutoff')
    record=dict(parents=assets,assets=src,terrain=T,clock=t,order=p,cleanAdmission=clean,
          early=a,split=b,side=c,dual=dual,kernel=k,controls=log,bill=bil,liveAdvanced=False)
    dest=HERE/'certificate.json'
    if write:dest.write_bytes((json.dumps(record,indent=1)+'\n').encode('utf8'))
    need(read(dest)==record,'receipt difference')
    print('checked prices',bil['lower'],bil['upper'])

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for key in ['write','challenge']:ap.add_argument('--'+key,action='store_true')
    run(**vars(ap.parse_args()))
~~~~~~

<a id="src-lean-py"></a>
## lean.py

[回到本节](README.md)

~~~~~~python
"""Build the upper-potential certificates for the small conditional
step relation in Ridge.lean. Only data are generated; the monotone
relation, verifier, induction and glue are checked in Lean."""
from rates import *
import subprocess, tempfile, json

def sheets(ph):
    chunks=[];peaks=[]
    for u,n,home,h in [('false',16,2560,-2521001),('true',28,2840,-2801001)]:
        tag='east' if home==2560 else 'upper'
        room='11' if home==2560 else '12a'
        a=[[h]]
        for t in range(1,n+1):
            layer=[]
            for i in range(1+max(0,t-3)):
                arr=[]
                for j,z in enumerate(a[-1]):
                    if j<=i<=j+2:
                        d=(ph[i]-ph[j])*S
                        # home is POSITIVE altitude here; z is signed Y.
                        curr=min(z,max(z-d,(-home-ph[i]-2)*S))-d
                        arr.append(ramp(curr,t+19,room,i>0))
                layer.append(min(arr))
            a.append(layer)
        need(a[6][3]==h-3*4001-3*5000-2000,'first integer motion must allow both credits')
        content=',\n  '.join(json.dumps([-q for q in r],separators=(',',':')) for r in a)
        chunks.append(f"""def {tag} : Table := [
  {content}]
theorem {tag}Ok : good {u} {tag} {n} = true := by decide
theorem {tag}Steps {{t j a : Nat}} (w : Reach {u} t j a) (finish : roof {u} ≤ a) :
    {n+1} ≤ t := by
  apply Nat.le_of_not_lt
  intro ht
  exact Nat.not_le_of_lt (verified {tag}Ok w (by omega)) finish
#print axioms {tag}Steps
""")
        peaks.append([tag,n,sum(map(len,a)),min(a[-1])])
    return '\n'.join(chunks),peaks

def lean(ph,write=False):
    dest=HERE/'Ridge.lean';orig=dest.read_text(encoding='utf8')
    start=orig.index('-- TABLES')+len('-- TABLES')
    stop=orig.index('-- First ascent',start)
    code,peaks=sheets(ph)
    updated=orig[:start]+'\n'+code+'\n'+orig[stop:]
    cmd=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        fn=Path(tmp)/'Ridge.lean'
        fn.write_bytes(updated.encode('utf8'))
        p=subprocess.run([str(cmd),'-DwarningAsError=true',str(fn)],capture_output=True,encoding='utf8',timeout=120)
    print((p.stdout+p.stderr).strip(),flush=True)
    need(p.returncode==0 and all('Ridge.'+s in p.stdout for s in
        ['verified','eastSteps','upperSteps','shared','chapter']) and
        not any(s in p.stdout+p.stderr for s in ('sorryAx','Lean.ofReduceBool')),'kernel failure')
    if write:dest.write_bytes(updated.encode('utf8'))
    need(updated==dest.read_text(encoding='utf8'),'lean drift')
    return dict(source=sh(dest),layers=peaks)
~~~~~~

<a id="src-rates-py"></a>
## rates.py

[回到本节](README.md)

~~~~~~python
"""One-sided reachability.  Values are integer thousandths of pixels.
Never a controller or a simulated best time.  Smaller Z is better (higher).
See README for the inclusion of actual physics and scope of each phase."""
from pathlib import Path
from math import ceil
import sys
HERE=Path(__file__).resolve().parent
P=HERE.parent
sys.path.insert(0,str(P/'passgraph'))
from export import ROOT,box,atlas,read,need,sh

S=1000
FAST=4001
HOT=5000
SLOW=3000
BOUNCE=3170
U=2
L=range(-2792,-2679)
SL=(-2944,-2976,-2984,-2992)

def slat(z,bars):
    # Z = ceil(foot)+2 min(rY,0). The highest usable threshold
    # depends on the slat. Top-2 includes the final remainder.
    w=z
    for t in bars:
        if z<=(t+19)*S:w=min(w,max(z-S,(t-2)*S))
        if z<=(t+7)*S:w=min(w,max(z-7*S,(t-2)*S))
    return w

def ramp(z,i,room,hot):
    if room=='11':
        if z<=-2445*S:z=min(z,-2464*S)
        v=HOT if hot else BOUNCE if i<=11 else FAST
        z-=v
        return min(z,-2464*S) if z<=-2445*S else z
    return slat(z,SL)-(HOT if hot else FAST)

def car(ph,room,y,overdrive=False):
    # First body read possibly reaching the unstarted rider switch.
    # A horizontal cart is allowed throughout, but has no vertical lift.
    home,cap,origin=((-2560,-2616,-2434) if room=='11'
                      else (-2840,-3018,min(-2744,y-1)))
    sensor=(home+32+11)*S
    k=0; z=origin*S
    while z>sensor:
        k+=1;z=ramp(z,k,room,False)
    # Between reads, at most two moves by this solid.  Permit holds,
    # three extra scene updates overall and only six startup waits.
    # Phase 0 is at home.  The first nonzero phase may already confer
    # the max vertical impulse even if the actual integer move was zero.
    states={0:origin*S}; log=[]
    for t in range(1,61):
        edge=30 if overdrive else min(30,max(0,t-k+3-6))
        out={}
        for j,h in states.items():
            for i in range(j,min(edge,j+2 if not overdrive else 30)+1):
                d=(ph[i]-ph[j])*S
                # First actual carry, if any, limited by the height of
                # the same cart.  Additional remembered climbHopSolid
                # movement may double it, but not get a different phase.
                z=min(h,max(h-d,(home-ph[i]-2)*S))-d
                z=ramp(z,t,room,i>0)
                out[i]=min(out.get(i,0),z)
        states=out
        win=min(states.values())
        log.append([t,edge,win])
        if win<=cap*S:break
    need(win<=cap*S and t+3<30+28,'reprice returning elevator')
    return dict(sensor=k,body=t,before=log[-2][2],at=win,layers=log)

def static12():
    # Early 12: until the lower hanging block can move, no mobile
    # suppliers at all. Even allow the first slat to have aligned us.
    z=-2698*S;zs=[z]
    while z>-2752*S:
        t=len(zs)
        # Either no fast cast yet, or 11 slow reads followed by a
        # zero-speed F0, then only 4.001px reads. A late F0 is not faster.
        z=-2698*S-max(SLOW*t,11*SLOW+max(0,t-12)*FAST if t>=12 else 0)
        zs.append(z)
    touch=next(i for i,a in enumerate(zs) if a<=-2749*S)
    # Bound downward Z = ceil(foot)+2 max(rY,0). Only the 2744
    # and 2752 tops are possible floor snaps in the critical interval.
    v=-2751*S;ds=[v]
    while v<-2730*S:
        old=v
        for y in (-2752,-2744):
            if old>=(y-3)*S:v=max(v,min(old+3*S,(y+1)*S))
        v+=FAST;ds.append(v)
    up=len(zs)-1;drop=len(ds)-1
    low=up+drop-1
    need(low+3<touch+12,'rock motion before the low checkpoint')
    return dict(firstRise=zs,earliestTrigger=touch,up=up,descent=ds,drop=drop,low=low)

def group(rows):
    out=[]
    for y,*a in rows:
        if out and a==out[-1][2:]:out[-1][1]=y
        else:out.append([y,y,*a])
    return out

def price(ph):
    one=car(ph,'11',None)
    # From the underpass the last 55 potential pixels get the hot rate.
    # The pivot read is offered to both legs.
    need(10*HOT<55*S<=11*HOT,'last well')
    one['whole']=one['body']+11-1
    roof=static12()
    rows=[]; earlyWater=[];v={}
    for y in L:
        # Last time through the low corridor in 12. Give that read to
        # BOTH legs, and never charge fewer than low reads.
        q=max(0,-((y+2731)*S//FAST))
        l=roof['low']+max(0,q-1)
        v.setdefault(min(y,-2743),None)
        if v[min(y,-2743)] is None:v[min(y,-2743)]=car(ph,'12a',y)
        c=v[min(y,-2743)]
        r=c['body']
        rows.append([y,l,r,l+r,c['sensor']])
        earlyWater.append([y,c['before'],c['at']])
    cost=min(row[3] for row in rows)
    independent=min(row[1] for row in rows)+min(row[2] for row in rows)
    two=dict(priceBands=group(rows),certificateBands=group(earlyWater),
            optimum=cost,argmin=[y for y,l,r,u,t in rows if u==cost],independent=independent,
            cheapest12=min(row[1] for row in rows),cheapest12a=min(row[2] for row in rows),
            most12=max(row[1] for row in rows),most12a=max(row[2] for row in rows))
    return one,roof,two

def inverse(y,room,phase,k,n):
    """Backward thresholds. An edge with a smaller fifth component is
    better in car(), so take the LARGEST possible winning predecessor.
    Invert the two monotone non-linear caps, not a list of control words."""
    def spring(h):
        return max(h,-2445000) if h>=-2464000 else h
    def unslat(h):
        # Upper slats only. Lower spring/slat replaced by free floor.
        c=[h]
        for f in [-2992,-2984,-2976,-2944]:
            if h>=(f-2)*1000:
                c.extend([min(h+1000,(f+19)*1000),min(h+7000,(f+7)*1000)])
        return max(c)
    p=room=='11'
    home=-2560 if p else -2840
    goal=(-2616 if p else -3018)*1000
    def back(t,tab):
        new={}
        for i in range(1+min(30,max(0,t-1-k-3))):
            c=[goal]
            for j in range(i,i+3):
                if j not in tab:continue
                if p:
                    v=5000 if j else (3170 if t<=11 else 4001)
                    limit=spring(spring(tab[j])+v)
                else:limit=unslat(tab[j]+(5000 if j else 4001))
                d=(phase[j]-phase[i])*1000
                b=limit+d
                c.append(b+(d if b>=(home-phase[j]-2)*1000 else 0))
            new[i]=max(c)
        return new
    x={i:goal for i in range(1+min(30,max(0,n-k-3)))}
    for t in range(n,0,-1):x=back(t,x)
    return x[0]

def reverse(ph,bands,one):
    # Use inverse images at the two consecutive price levels for each
    # possible handed-off foot, plus the separate east room.
    audit=[]
    for y in [None,*L]:
        if y is None:
            room='11';origin=-2434000;n=one['body'];k=one['sensor']
        else:
            room='12a';origin=min(-2744000,(y-1)*1000)
            n=next(b[3] for b in bands if b[0]<=y<=b[1])
            k=-(-(2797000+origin)//4001)
        a,b=[inverse(y,room,ph,k,m) for m in (n-1,n)]
        need(a<origin<=b,('non-inverting predecessor',room,y,k,n,a,origin,b))
        audit.append([y or 0,k,n,a,origin,b])
    return dict(tests=len(audit),worstMiss=min(f-m for _,_,_,m,f,_ in audit),bounds=audit)

if __name__=='__main__':
    ph=[v[0] for v in read(P/'shaftgate/certificate.json')['winch']['firstCarReads']]
    a,b,c=price(ph)
    print(a);print(b);print({k:v for k,v in c.items() if k not in ('certificateBands',)})
~~~~~~

<a id="src-terrain-py"></a>
## terrain.py

[回到本节](README.md)

~~~~~~python
"""Necessity tests on physical grid cells; never on chosen film rows."""
from rates import *
from fractions import Fraction as Q
import struct, itertools, subprocess,json
from interface import sources,KB

def timing():
    fp=lambda a:struct.unpack('<f',struct.pack('<f',a))[0]
    dt=fp(.0166667)
    def steps(d):
        a=fp(d);n=0
        while a>0:a=fp(a-dt);n+=1
        return n
    waits=[steps(d) for d in (.1,.16,.2,.5)]
    need(waits==[6,10,12,30],'clock drift')
    for v,b in [(240,FAST),(160,SLOW),(185,BOUNCE),(290,HOT),(40,1000)]:
        u=Q(dt)*v+Q(1,2**18);m=int(u)
        need(m+min(1,2*(u-m))<=Q(b,S),('potential step',v,b))
    cap=Q(325)*Q(1201,1000)**2
    step=ceil(cap*Q(dt)+Q(1,1000))
    need(step<=8 and 3730-(steps(.2)+1)*18>3467,'tracker can reach exit lip')
    # Same original rate/rounding enclosure on the two actual rails.
    raw=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(P/'gateway/zipaudit.ps1')],
           capture_output=True,text=True,timeout=25,check=True).stdout)
    ph=[]
    for h in [-2560,-2840]:
        vals=[]
        for item in raw:
            if item['s']!=2:continue
            z=h-64*Q(item['e'])
            a,b=ceil(z-Q(33,64)),(z+Q(33,64)).__floor__()
            need(a==b,'ambiguous rail')
            vals.append(h-a)
        if ph:need(ph==vals,'phase mismatch')
        ph=vals
    need(len(ph)==31 and ph==sorted(ph) and ph[0]==0 and ph[-1]==64 and
         [[q] for q in ph]==read(P/'shaftgate/certificate.json')['winch']['firstCarReads'],'stroke')
    return dict(dt=dt,waits=waits,rail=ph,trackerXMin=3730-13*18,
                trackerSpeedCeil=ceil(cap),trackerMain=step)

def source_map():
    m,r,at,F=atlas()
    k=read(P/'landmarks/certificate.json')
    need(sources(k,r,F,at,m)==read(P/'passgraph/certificate.json')['native'],'fresh source/map failed')
    review={
      'Player':['private void ClimbHop()', 'climbHopSolid = CollideFirst<Solid>',
        'forceMoveX = 0;', 'forceMoveXTimer = 0.2f;', 'moveX = forceMoveX;',
        'else if (moveX != 0)', 'forceMoveXTimer = 0.16f;', 'wallSpeedRetentionTimer = 0f;',
        'Speed.X += 40f * (float)moveX;', 'climbHopSolidPosition = climbHopSolid.Position;',
        'Position += new Vector2(k, -1f);','liftSpeed.Y = -130f;', 'MoveV(fromY - Bottom);',
        'MoveVExact(3);','Speed.X *= 1.2f;', 'climbTriggerDir != 0','Speed.Y *= 0.2f;',
        'if (forceMoveXTimer > 0f)', 'if (Speed.Y == 0f && Speed.X != 0f)'],
      'Level':['player.Right > (float)bounds.Right','player.Right = bounds.Right;',
        'player.Bottom < (float)bounds.Bottom','player.BeforeSideTransition();',
        'Session.LevelData.Spawns.ClosestTo(to)','base[Tags.TransitionUpdate]'],
      'FallingBlock':['while (!Triggered && (finalBoss || !PlayerFallCheck()))','yield return 0.2f;',
        'return HasPlayerRider();','MoveVCollideSolids(speed * Engine.DeltaTime'],
      'Solid':['move - (int)(entity.Bottom - top)','entity.MoveVExact(moveV, entity.SquishCallback, this);',
        'entity.MoveVExact(move);','player.MoveV(1f);','entity.IsRiding(this)'],
      'ZipMover':['if (!HasPlayerRider())','yield return 0.1f;', 'MoveTo(vector);','yield return 0.5f;'],
      'Actor':['public float LiftSpeedGraceTime = 0.16f;', 'liftSpeedTimer -= Engine.DeltaTime;',
         'return CollideCheck(solid, Position + Vector2.UnitY);','MidpointRounding.ToEven'],
      'Spring':['new Hitbox(16f, 6f, -8f, -6f)','player.SuperBounce(Top);'],
      'Monocle/Grid':['return Collide(hitbox.Bounds);','(float)rect.Bottom - AbsoluteTop - 1f'],
      'Spikes':['new StaticMover'], 'FakeWall':[], 'JumpthruPlatform':[],
    }
    assets={}
    for name,terms in review.items():
        f=(KB.parent if '/' in name else KB)/(name+'.cs')
        src=f.read_text(encoding='utf-8-sig')
        need(all(w in src for w in terms),(name,[w for w in terms if w not in src]))
        if name in ('Spikes','JumpthruPlatform','FakeWall'):need('TriggerPlatform(' not in src,name)
        if name in ('FallingBlock','ZipMover'):need('Tags.TransitionUpdate' not in src,name)
        assets[name]=sh(f)
    return r,F,assets

def inventory(r):
    data=[
     ('11',[3352,-2680,408,264],[[3400,-2432],[3720,-2432],[3568,-2432]],
      'cameraTargetTrigger crumbleBlock jumpThru lightbeam spikesDown spikesLeft spikesRight spikesUp spring strawberry zipMover'),
     ('12',[3408,-2912,416,232],[[3440,-2696],[3816,-2720],[3440,-2856]],
      'fakeWall fallingBlock jumpThru spikesLeft spikesUp'),
     ('12a',[3824,-3024,320,344],[[3832,-2720]],
      'cameraTargetTrigger jumpThru spikesUp spring wire zipMover')]
    for n,rect,sp,kinds in data:
        a=r[n]
        need([a[k] for k in ('x','y','width','height')]==rect and a['spawns']==sp and
             set(e['type']for e in a['entities']+a['triggers'])==set(kinds.split()),n)
    E=[e for n,_,_,_ in data for e in r[n]['entities']]
    def bodies(s):
        return sorted([x['x'],x['y'],x.get('width',0),x.get('height',0),*x.get('nodes',[])]
                      for x in E if x['type']==s)
    need(bodies('zipMover')==[[3360,-2504,24,24,[3416,-2504]],[3736,-2560,16,32,[3736,-2624]],
        [3840,-2816,16,24,[3896,-2816]],[4104,-2840,24,32,[4104,-2904]]],'zip')
    need(bodies('spring')==[[3672,-2456,0,0],[3872,-2736,0,0]] and bodies('crumbleBlock')==
         [[3656,-2616,40,0]] and bodies('fallingBlock')==
         [[3496,-2784,16,24],[3520,-2888,24,40],[3592,-2848,24,32]],'prop')
    need([v[:3] for v in bodies('jumpThru')]==[[3392,-2432,24],[3432,-2696,24],[3512,-2808,8],
        [3704,-2432,24],[3728,-2712,16],[3872,-2736,8],[3920,-2976,16],[3968,-2976,32],
        [4016,-2984,16],[4080,-2992,32],[4080,-2944,40]],'slat supply')
    # Even a fractional upper dispatch is on the correct respawn shore.
    for name,xs,ys,sp in [('11',(3707,3725),(-2426,-2420),(3720,-2432)),
                           ('12',(3435,3453),(-2692,-2683),(3440,-2696))]:
        for x,y in itertools.product(xs,ys):
            d=lambda p:(x-p[0])**2+(y-p[1])**2
            need(all(d(p)>d(sp) for p in r[name]['spawns'] if tuple(p)!=sp),'other spawn')
    return {s:bodies(s) for s in ['zipMover','spring','jumpThru','fallingBlock','crumbleBlock']}

def terrain(r,F):
    def air(x,u,h=6):return not box(x-4,u-h,8,h)&F
    # Each exceptional delta-x at these sections is at most five and
    # is paired with a unit vertical correction. Long H sweeps are unit.
    tests=[]
    def forbid(xs,us):
        a,b=xs;c,d=us
        need(b-a+1>5 and all(not air(x,u) for x in range(a,b+1) for u in range(c,d+1)),
            ('open gate',xs,us))
        tests.append([a,b,c,d])
    forbid((3629,3651),(-2583,-2396))
    forbid((3549,3651),(-2583,-2563))
    forbid((3549,3571),(-2615,-2563))
    forbid((3453,3467),(-2685,-2619))
    forbid((3453,3756),(-2674,-2674))
    # 12: lower barrier, top plug and mandatory dive.  The right and
    # left clamps are not edges abutting either separator.
    forbid((3565,3579),(-2751,-2664))
    forbid((3625,3668),(-2759,-2747))
    forbid((3625,3635),(-2759,-2731))
    forbid((3669,3675),(-2930,-2747))
    forbid((3813,3835),(-2930,-2787))
    need(box(3456,-2688,368,16)<=F and box(3488,-2928,344,16)<=F,'roof/floor')
    # Unobstructed direct vertical pushes. Side riders not pushed by
    # overlap have no squish callback, even if their own carry is blocked.
    # The rail's SW neighbourhood is NOT empty. At y=-2520 rock
    # extends up to, but not into, the eight-wide grip slot. Verify
    # the full sensor band, and check the upper push corridor separately.
    corner=box(3726,-2637,26,122)&F
    need(corner=={(3720//8,-2520//8)} and -2520>-2560,'grip geometry')
    shafts=[[3726,-2637,26,117],[3728,-2520,24,5],
            [4094,-2917,34,109],[3840,-2830,94,54]]
    need(all(not box(*a)&F for a in shafts),'extra obstacle over cart')
    need(box(3752,-2637,8,122)<=F and box(4128,-2917,8,109)<=F,'side wall')
    # For valid bodies between crossing the pillar and the first low
    # pose, even a body overlapping the ceiling may not find a new
    # floor by shifting down if it starts disjoint. Record all top hits.
    floors=set()
    for x,y,h in itertools.product(range(3565,3669),range(-2755,-2730),(6,11)):
        if not air(x,y,h):continue
        for d in (1,2,3):
            if not air(x,y+d,h):floors.add(y+d-1);break
    need(floors=={-2752,-2744},('free third magnet',floors))
    # Earliest under-12 entry has no overlap with the east vertical
    # elevator. The tallest body has five pixels to spare.
    need(min(L)-1-11>-2808,'inserted inside vertical mover')
    return dict(sealed=tests,shafts=shafts,corner=[3720,-2520],floors=sorted(floors),moving=inventory(r))

def clean_guard(r,F,b,ret):
    # External sources for the last visit to {9,9b,9c} BEFORE the
    # first E, if 11z has never been loaded. Do not use first-fork-only
    # claims on an unexamined return path.
    g=b['cut']['adj'];pre={'1'};todo=['1'];C={'9b','9c','9'}
    for x in todo:
        for y in g[x]:
            if y not in pre and y not in ('11z','10a'):pre.add(y);todo.append(y)
    edges=sorted([x,y] for x in pre-C for y in g[x] if y in C)
    need(edges==[['10','9'],['10','9b'],['10z','9'],['11:W','9'],['11:W','9b'],['8b','9']],
        ('new cluster incoming',edges))
    m=lambda n:r[n]['y']+r[n]['height']
    need(all(m(n)+64<r['9']['y'] for n in ('10','10z','11')) and
        b['tenRight']['downColumns']==[[3580,3612]] and b['west']['westDownX']==[[3396,3412],[3580,3596]],
        'long look-up')
    need(not any((x['type'] in ('zipMover','fallingBlock','cassetteBlock')) for x in r['10z']['entities']),
         'special southern route')
    need(all(box(x-4,y-6,8,6)&F for x in range(3613,3620)
             for y in range(-2196,-2122)) and ret['eastwardReturn']['cross9b']==13,
         'early 10 descent')
    need([r[n]['y'] for n in ('9b','9','9c')]==[-2192,-2088,-2192] and
         box(3800,-2192,8,8)<=F and box(3832,-2192,8,8)<=F,'portal')
    a=read(P/'turngate/certificate.json')
    need(a['oldLift']['wholeDecrementsEvenGivingEdges']>=10 and
         a['inlet']['floorX']==[[3812,3828]] and a['inlet']['readyFloorY']==[-2197,-2197],'lease')
    return dict(previous=edges,oldLift=ret['eastwardReturn']['cross9b']-2,resetPoint=-2180)
~~~~~~
