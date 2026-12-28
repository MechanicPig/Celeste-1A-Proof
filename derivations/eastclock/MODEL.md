# eastclock · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[EastClock.lean](EastClock.lean) · [Window.lean](Window.lean)

- [park.py](#src-park-py)
- [single.py](#src-single-py)
- [verify.py](#src-verify-py)
- [windows.py](#src-windows-py)

<a id="src-park-py"></a>
## park.py

[回到本节](README.md)

~~~~~~python
"""The old bank's *magnitude* need not be known when it faces the tube.
The short motion below proposes inputs only; all claimed pairs are replayed.
"""
from heads import *
import math

def cls(t):
    return max(0,math.ceil(60*t))
def propose(r):
    # Coordinates measured towards the relevant wall, initially touching.
    # Initial velocity 0; first 12 jump reads are neutral.
    bank={}
    for steps in itertools.product((0,1,-1),repeat=7):
        if steps[-1]==0:continue
        rem=r;u=x=d=value=0
        for s in steps:
            if d:d=0 if u<0 or x<0 else d-1
            u+=max(-1,min(1,s*9-u))
            rem+=u*(.65*1000*.0166667**2)
            j=round(rem);rem-=j;x+=j
            if x>0:
                if not d:d=4;value=u
                u=x=rem=0
        if x or not d:continue
        bank.setdefault((steps[-1],d),{}).setdefault(value,steps)
    return bank
def wallwords(w,SIDE):
    keys=[(s,x)for s in SIDE for x in (3812,3828)]
    beginnings=list(go([SIDE[s]+w[s][str(x)] for s,x in keys],True))
    choices={}
    for (s,x),a in zip(keys,beginnings):
        d=-1 if x==3812 else 1
        choices[s,x]=propose(a['player']['movementCounter'][0]*d)
    out={}
    for x in (3812,3828):
        sgn=-1 if x==3812 else 1
        for f,life in itertools.product(('R','L'),range(1,5)):
            ident=((1 if f=='R' else -1)*sgn,life)
            u,v=[choices[s,x][ident] for s in SIDE]
            key=f'{x}:{f}:{life}'
            def cmd(t):
                seq=['J']*12+['J,R' if s*sgn==1 else 'J,L' if s else 'J' for s in t]
                return sim.compress(seq)+['40']
            out[key]=[cmd(u[min(u)]),cmd(v[max(v)])]
    return out
def free(f):
    opp='L' if f=='R' else 'R'
    return ['15,J','1,J,'+opp,'2,J,'+f,'1,J','40']
~~~~~~

<a id="src-single-py"></a>
## single.py

[回到本节](README.md)

~~~~~~python
"""Two authentic prefixes whose 143 exported player fields differ in ONE field."""
from verify import *
def test():
    a=read(DEST/'certificate.json')
    p=HEAD+straight+a['walk']['east']['3828']
    q=[p+[f'{19-n},J',f'{n},J,R','40']for n in (4,2)]
    u,v=runs([prior.launch(t)for t in q])
    need(price(u)==price(v)==2102 and u['player']['wallSpeedRetained']==21.666708
         and len(u['player'])==143 and dif(u,v)=={'wallSpeedRetentionTimer':[.0266666,.06]},'control changed')
    ends=[r['frames'][-1][3]for r in runs([prior.flight(t+x)for t in q for x in a['probes']['words'][:2]])]
    need(ends==[54.16677,54.16677,43.333416,90],'signature changed')
    print(price(u),dif(u,v),ends)
if __name__=='__main__':test()
~~~~~~

<a id="src-verify-py"></a>
## verify.py

[回到本节](README.md)

~~~~~~python
"""East-clock dominance: generated prefixes, exact source inputs only."""
import sys, argparse, json, collections, subprocess, hashlib, struct
from pathlib import Path
DEST=Path(__file__).resolve().parent
sys.path.insert(0,str(DEST.parent/'eastmerge'))
import check as prior
import park
from heads import *
from export import atlas,box
from upseam import compact
from interface import KB
# Each row supplies a single first cast; variants differ by the length
# of a neutral jump before it.  Keys = number of active U steps.
DAYS={False:[13,11,9,6,4,2,0], True:[16,13,11,8,6,4,2,0]}
SIDE={'east':straight,'west':loop+exitW}
COLS=range(3812,3829)
def labels():
    for x,f,d in names():
        for k in range(1,len(DAYS[d])+1):
            yield x,f,d,k
def prepare():
    res={}
    for side,lead in SIDE.items():
        raw=sorted([w+['7'] for w in walk()],key=lambda a:(len(sim.expand(a)),a))
        ws={}
        for w0,a in zip(raw,go([lead+w for w in raw],True),strict=True):
            p=a.get('player')
            if not p:continue
            x,y=p['Position'];u,v=p['Speed']
            # The east control still has a small nonzero v at the board.
            if (x in COLS and y==-2160 and u==0 and 0<=v<.001 and p['Dashes']==1
                 and p['dashCooldownTimer']<=0 and not p['wasDucking']):
                ws.setdefault(str(x),w0)
        need(sorted(map(int,ws))==list(COLS),'board walk')
        res[side]=ws
    return res
def cast(f,d,k):
    h=DAYS[d][k-1]
    return ([str(h)+',J'] if h else [])+[f'1,{f},'+('Z'if d else 'X'),str(3+k)+',U','40']
def buy(w,side,x,f,d,k):
    return HEAD+SIDE[side]+w[side][str(x)]+cast(f,d,k)
def digest(data):return hashlib.sha256(compact(data).encode()).hexdigest()
def fp(x):return struct.unpack('<f',struct.pack('<f',x))[0]
def attack(k):
    t=fp(.3)
    for _ in range(k):t=fp(t-fp(.0166667))
    return t
def scan(w):
    jobs=[(label,[buy(w,s,*label) for s in SIDE]) for label in labels()]
    # Ordinary chapter starts for BOTH routes. Validate the actual fork,
    # dispatch date, preceding path and entered date from full films.
    gen=iter(go([p for _,ps in jobs for p in ps],fn=prior.flight,part=5))
    base=None;vary=set();pairdiff=set();maxx=0;records=[]
    for (x,f,d,k),ps in jobs:
        a,b=next(gen),next(gen)
        z=prior.compare(a,b)
        pairdiff.update(z['different'])
        for side,movie,word in zip(SIDE,[a,b],ps):
            p=movie['player'];t=movie['frames'][-1][0]
            need(p['Position']==[x,-2197] and p['Facing']=={'R':'Right','L':'Left'}[f] and
                 p['wasDucking']==d and abs(p['dashAttackTimer']-attack(k))<1e-8,'clock label')
            need([t-40,'room','10a'] in movie['events'] and
                [v[2] for v in movie['events'] if v[1]=='entered'][13:]==
                  (['9b','10a'] if side=='east' else ['9b','10','9b','10a']),'unexpected history')
            need(t==readframe+len(sim.expand(word)) and
                 movie['times'][-1]-movie['times'][-41]==40*170000,'calendar')
            before=movie['frames'][-41-k]
            # Frame columns contain ExactPosition. The physical X before
            # the triggering move is exported separately on the actor.
            need(p['PreviousPosition'][0]==x and before[1]==movie['frames'][-41][1]
                 and -2190<=before[2]<=-2159.50001 and before[5]=='Dash','bad start')
            need(all(v[1]==before[1] and v[5]=='Dash' and v[3:5]==[0,-240]
                     for v in movie['frames'][-40-k:-41]),'cast not vertical')
            maxx=max(maxx,prior.fork(movie))
            if base is None:base=movie
            vary.update(dif(base,movie))
        aa,bb=price(a),price(b)
        records.append([x,f,int(d),k,aa,bb,aa+1-111,digest([z['world'],z['player']])])
        if len(records)%120==0:print('authentic clock pairs',len(records),flush=True)
    need(next(gen,None)is None and len(records)==510,'grid')
    variable=prior.masked|set('Position Facing wasDucking dashAttackTimer PreviousPosition highestAirY dashRefillCooldownTimer dashStartedOnGround dashTrailTimer dashTrailCounter gliderBoostTimer idleTimer'.split())
    need(vary<=variable,'clock: unexplained variation')
    return records,dict(vary=sorted(vary),within=sorted(pairdiff),maxX=maxx,
        common={k:v for k,v in base['player'].items()if k not in variable})
readframe=read(START)['frame']
def slow(w,arms,x,f,d):
    def plans():
        for i,side in enumerate(SIDE):
            tail=arms[f'{x}:{f}:{d}'][i] if d else park.free(f)
            yield HEAD+SIDE[side]+w[side][str(x)]+tail
    return list(plans())

def cold(w,arms):
    jobs=[((x,f,d),slow(w,arms,x,f,d)) for x in COLS for f in 'RL'
          for d in range(5 if x in (3812,3828) else 1)]
    it=iter(go([p for _,ps in jobs for p in ps],fn=prior.flight,part=5))
    logs=[];diffs=set();base=None;var=set();active={};seen=set()
    for (x,f,d),ps in jobs:
        a,b=next(it),next(it)
        for side,m,p in zip(SIDE,[a,b],ps):
            actor=m['player'];t=m['frames'][-1][0]
            need(m['room']=='10a' and m['stop']=='done' and not m['transitioning'] and
                t==readframe+len(sim.expand(p)) and [t-40,'room','10a'] in m['events']
                and [t,'entered','10a']in m['events'] and prior.fork(m)<=3836
                and not any(tag in ('collect','death','save_quit','restart','cutscene')for _,tag,_ in m['events'])
                and [v[2]for v in m['events']if v[1]=='entered'][13:]==
                   (['9b','10a']if side=='east'else['9b','10','9b','10a']),'cold entry')
            need(actor['Position']==[x,-2197] and actor['Facing'][0]==f and not actor['wasDucking']
                 and actor['DashDir']==[0,-1] and actor['dashAttackTimer']==0
                 and actor['StateMachine.State']==0 and actor['Speed']==[0,-105] and actor['AutoJump']
                 and actor['movementCounter']==[0,0] and actor['wallBoostTimer']<=0
                 and actor['dashCooldownTimer']==actor['varJumpTimer']==.2 and actor['varJumpSpeed']==-105
                 and actor['Stamina']==110 and actor['Dashes']==1 and actor['framesAlive']>=8
                 and actor['StrawberryCollectIndex']==0 and actor['StrawberryCollectResetTimer']<=0
                 and actor['forceMoveXTimer']<=0 and actor['hopWaitX']==0 and actor['liftSpeedTimer']<=0
                 and actor['Engine.FreezeTimer']==0 and actor['MInput.Current']==actor['MInput.Previous']==[]
                 and len(actor)==143 and actor['jumpGraceTimer']==0,'cold contract')
            life=park.cls(actor['wallSpeedRetentionTimer'])
            need(life==d and (not d or actor['wallSpeedRetained']*(x-3820)>0),'bank sign or life')
            live={k:v[-1][1:]for k,v in m['tracked'].items() if v and v[-1][0]==t}
            if base is None:base=m;objects=live
            need(live==objects and len(live)==4,'live objects')
            var.update(dif(base,m))
        deltas=dif(a,b);diffs.update(deltas)
        need(price(a)<price(b) and set(deltas)<=prior.masked|{'wallSpeedRetentionTimer',
             'canCurveDash','dashStartedOnGround'},('pair diff',x,f,d,deltas))
        bank=[v['player']['wallSpeedRetained'] for v in (a,b)] if d else []
        logs.append([x,f,d,price(a),price(b),price(a)+1-111,bank])
        if x in (3812,3828):active[x,f,d]=ps
        seen.add((x,f,d if x==3828 and d>=2 else 0))
    variable=prior.masked|set('Position Facing PreviousPosition highestAirY wallSpeedRetentionTimer canCurveDash dashStartedOnGround moveX lastAim Input.LastAim idleTimer'.split())
    need(var<=variable and len(logs)==50 and len(seen)==40 and next(it,None)is None,('cold variation',var-variable))
    return dict(records=logs,within=sorted(diffs),vary=sorted(var),quotient=len(seen),
        common={k:v for k,v in base['player'].items()if k not in variable}),active

def canary(active):
    # Same next words for both faces, both histories, all five lifetimes.
    two=[['1,R,G,J','6,R,J','1,R,G,K','4,R,K'],['1,R','1,R,G,J','5,R,J','1,R,G,K','4,R,K']]
    case=[(key,i,p)for key,ps in active.items() for i,p in enumerate(ps)]
    probes=two+[['1,L,J,G','7,L,J','1,L,G,K','6,L,K','8,R'],['4,R','10,L','4,R,U,X','12,R,J'],
        ['1,P','1,C','10','7,L,J','9,R,J'],['8,R,J','6,R,G,K','10,R']]
    stream=iter(go([p+s for _,_,p in case for s in probes],fn=prior.flight,part=5))
    groups={};signatures={}
    for (x,f,d),i,p in case:
        j=len(sim.expand(p))
        for h,s in enumerate(probes):
            a=next(stream)
            q=a['frames'][j:]
            shape=[[v[1:] for v in q],[u-a['time'] for u in a['times'][j-1:]],a['stop'],a['room']]
            group=(x,f,d if x==3828 and d>=2 else 0,h)
            need(groups.setdefault(group,shape)==shape,('transfer',x,f,d,h))
            if h<2 and x==3828:
                need(len(q)==12,'short probe')
                signatures.setdefault((f,d),{})[h]=q[-1][3]
    cols=[[signatures['R',d][j]for j in range(2)]for d in range(5)]
    need(all(signatures['L',d]==signatures['R',d]for d in range(5)) and cols[0]==cols[1]
         and len(set(map(tuple,cols)))==4,'coalesced live timers')
    return dict(words=probes,tests=len(case)*len(probes),rightSignatures=cols,
                relative=digest(list(groups.values())))

def terrain(at,r,F):
    old=prior.chute(r,F)
    q=r['10a'];b=r['9b']
    need(q['y']+q['height']==-2192==b['y'] and not at['10a'].get('disableDownTransition')
         and (b['x'],b['width'],b['height'])==(3560,320,180),'down')
    need(not box(3808,-2248,24,64)&F and box(3800,-2248,8,64)<=F
        and box(3832,-2216,8,24)<=F and box(3800,-2256,24,8)<=F,'tube')
    need([(e['x'],e['y'],e['width']) for e in q['entities'] if e['type']=='jumpThru'
          and e['y']>=-2256]==[(3816,-2216,16)] and
         all(e['type']=='jumpThru' or e['y']<-2264 or e['x']>=3832 or e['x']+e.get('width',0)<=3800
               for e in q['entities']+q['triggers']),'socket object')
    # Left column: wall on the left, never one to the right at +3,
    # no way around the top, no new support or lower obstruction.
    rows=0
    for h in (6,11):
        for y in range(-2248+h,-2191):
            need(not box(3808,y-h,8,h)&F and box(3807,y-h,8,h)&F and
                 not box(3811,y-h,8,h)&F,'left contact')
            rows+=1
        need(all(box(3808+dx,-2249,8,h)&F for dx in range(-5,6)),'uncap')
        for y in range(-2191,-2186):
            need(b['y']<y-h/2+12<b['y']+b['height'] and not box(3808,y+4-h,8,h)&F,'return')
        for y in range(-2208,-2196):
            need(box(3825,y-h,8,h)&F and not box(3821,y-h,8,h)&F,'right contact')
    p=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    u=(KB/'Input.cs').read_text(encoding='utf-8-sig')
    need('LastAim = Vector2.UnitX * (float)defaultFacing;' in u and
        'SaveData.Instance.Assists.DashAssist' in u and
        all(v in p for v in ['if (wallSpeedRetentionTimer <= 0f)','wallSpeedRetentionTimer = 0.06f;',
        'Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained)','wallSpeedRetentionTimer -= Engine.DeltaTime;',
        'canCurveDash = true;','dashStartedOnGround = onGround;', 'if (wallBoostTimer > 0f)',
        'wallBoostDir = 0 - Facing;', 'if (hopWaitX != 0)', 'PreviousPosition = Position;']),'source')
    t=fp(.06);life=[]
    for j in range(5):
        need(park.cls(t)==4-j,'expiry')
        life.append(t);t=fp(t-fp(.0166667))
    need((105+40)*fp(.0166667)*4+.5001<11 and 6*15.001<105,'ascent')
    return dict(plate=old,bankCalendar=life,leftContacts=rows)
def kernel():
    path=DEST/'EastClock.lean'
    job=subprocess.run([str(ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'),
        '-DwarningAsError=true',str(path)],capture_output=True,encoding='utf8',timeout=90)
    s=job.stdout+job.stderr
    need(job.returncode==0 and all('EastClock.'+f in s for f in ('align','top','remove','fork','strict','noPay'))
         and not any(v in s for v in ['sorryAx','Lean.ofReduceBool']),s[:1200])
    return s.strip().splitlines()
def main(write,derive):
    parent=read(P/'spindle/certificate.json');last=parent['westFirst']
    need(last['firstWToFirstE']==111 and parent['bill']['coil']==135 and
          len(parent['freeB'])==22 and max(parent['freeB'][:-1])==2186006,'fork fees')
    old=read(HERE/'certificate.json')
    need(sh(HERE/'certificate.json')==parent['parents']['eastmerge'] and
         [sh(z) for z in (MOVIE,WEST,START,EXE,HERE/'heads.py')]==old['assets'][1:6] and
         sh(HERE/'check.py')==old['assets'][-1] and SCORE['paid_game_ticks']==2887,'parent')
    m,r,attr,F=atlas()
    need(prior.codefacts(r,F)==old['code'] and prior.commitment(read(P/'bubblegate/certificate.json')
         ['cut']['adj'])==old['guard'],'consumer audit')
    data=terrain(attr,r,F)
    try:terrain(attr,r,F-{(479,-277)})
    except ValueError as exc:need(str(exc)=='tube','wrong geometry guard')
    else:raise ValueError('accepted missing right block')
    dst=DEST/'certificate.json'
    if write or derive:
        w=prepare();arms=park.wallwords(w,SIDE)
    else:w=read(dst)['walk'];arms=read(dst)['arms']
    logged,active=cold(w,arms)
    ctrl=canary(active)
    print('parked and quiet',len(logged['records']),'classes',logged['quotient'],
          'right signatures',ctrl['rightSignatures'],flush=True)
    rows,contract=scan(w)
    fee=[(u[4],u[5]) for u in rows]+[(u[3],u[4])for u in logged['records']]
    stats=dict(labels=len(rows)+logged['quotient'],pairs=len(fee),
         direct=[min(x for x,y in fee),max(x for x,y in fee)],
         via=[min(y for x,y in fee),max(y for x,y in fee)],
         savings=[min(y-x for x,y in fee),max(y-x for x,y in fee)],
         differentLive=sum(bool(v and v[0]!=v[1])for *_,v in logged['records']))
    need(stats['labels']==550 and stats['pairs']==560 and stats['direct'][1]==2102
        and stats['differentLive']==14,'fee change')
    cut=stats['direct'][1]+1-last['firstWToFirstE']
    stats.update(conditionalW=cut,conditional9b=cut-59,conditional9=cut-135,
                 exampleMargin=2126+111-stats['direct'][1])
    print('transfer:',stats,flush=True)
    rec=dict(parents={n:sh(P/n/'certificate.json') for n in ('spindle','eastmerge','bubblegate')},
         checks={k:sh(DEST/k)for k in ('EastClock.lean','verify.py','park.py')},sources={k:sh(KB/(k+'.cs'))
         for k in ['Player','Level','Input']},terrain=data,kernel=kernel(),walk=w,arms=arms,hot=rows,hotFields=contract,
         cold=logged,probes=ctrl,stats=stats,liveAdvanced=False)
    if write:dst.write_bytes((json.dumps(rec,indent=1)+'\n').encode('utf8'))
    need(read(dst)==rec,'receipt drift')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for opt in ['write','derive']:ap.add_argument('--'+opt,action='store_true')
    args=ap.parse_args()
    main(args.write,args.derive)
~~~~~~

<a id="src-windows-py"></a>
## windows.py

[回到本节](README.md)

~~~~~~python
"""At fixed position, posture and facing, which U clocks are observable?
No claim that every input bucket is reachable. Use only actual purchases
from the parent as price sources, including the expired standing family.
"""
from verify import *
from fractions import Fraction as Q
import math
def airborne():
    u=s=Q(0);vals=[[0,0,0]]
    dt=Q(fp(.0166667));error=Q(1,2**21)
    # |vx|<=90, so |vx*dt|<2 and adding a half-pixel gives <4.
    # Even allowing roundoff after the integral subtraction the total
    # per-move error is below 2^-21. A generic 240px/s error straddles
    # +6.5 at move eight and cannot certify the outreach of that move.
    need(90*dt<2 and Q(1,2**24)+Q(1,2**23)+Q(1,2**25)<error and
         dt*Q(1,2**15)+Q(1,2**21)+Q(1,2**18)<Q(1,65536),'horizontal error')
    # Bound the accumulator, not each position separately. Saturation
    # and roundoff in the velocity recurrence are included.
    for i in range(1,13):
        u=min(Q(90),u+1000*Q(str(fp(.65)))*dt)
        s+=u*dt
        e=i*error+Q(i*(i+1),2)*dt*Q(1,65536)
        lo=math.floor(s+Q(1,2)-e)
        hi=math.floor(s+Q(1,2)+e)
        need(lo==hi,('rounding unresolved',i,float(s),float(e)))
        vals.append([lo,math.floor((s-e)*10**6),math.ceil((s+e)*10**6)])
    need([r[0]for r in vals]==[0,0,1,1,2,3,4,5,7,8,10,11,13],'reach')
    return vals
DXY=airborne()
def action(x,d,t):
    dx=DXY[min(t-1,12)][0]
    if x-dx<=3816:sgn='L';n=max(0,x-3816)
    elif t<=9+d and x+dx>=3824:sgn='R';n=max(0,3824-x)
    else:return None
    h=next(i for i,row in enumerate(DXY) if row[0]>=n)
    need(h<t and DXY[h][0]<=n+1,'not parked')
    return ([str(t-1-h)]if t>h+1 else [])+([str(h)+','+sgn]if h else [])+['1,J']
def sig(x,d,k):
    return tuple(t for t in range(1,17) if k+t<18 and action(x,d,t))
def partition(data):
    out=[];paid={}
    for x,f,d,k,a,*_ in data['hot']:paid[x,f,d,k]=a
    for x,f,l,a,*_ in data['cold']['records']:
        if not l:paid[x,f,0,18]=a
    for x in COLS:
        for f in 'RL':
            for d in [0,1]:
                group=collections.defaultdict(list)
                for k in range(1,19):group[sig(x,d,k)].append(k)
                for g,ks in group.items():
                    priced=[(paid[x,f,d,k],k)for k in ks if (x,f,d,k)in paid]
                    cost,k=min(priced) if priced else (None,None)
                    out.append([x,f,d,ks[0],ks[-1],k,cost])
    bought=[b for b in out if b[-1]]
    cnt=sum(b[4]-b[3]+1 for b in bought)
    need(len(bought)==532 and cnt==642 and len(out)==1024,'clock range count')
    return out,dict(cleanLabels=len(out),cleanParameters=17*2*2*18,paidLabels=len(bought),
            paidParameters=cnt,additional=cnt-len(paid),withPark=len(bought)+6)
def game(data):
    # Adjacent timers with both representatives bought from the chapter
    # root. A missed wall gets the best possible left approach instead.
    jobs=[]
    for x,f,d,k in labels():
        if k==1:continue
        t=18-k
        cmd=action(x,d,t)
        path=cmd or [str(t-1)+',L','1,J']
        jobs.append(([x,f,int(d),k,t],cmd is not None,path,
                    [buy(data['walk'],'east',x,f,d,j)+path for j in (k,k-1)]))
    # For the earliest edge buckets, determine whether even the last
    # live clock is distinguishable from an expired standing code.
    for x in COLS:
        for f in 'RL':
            t=next(i for i in range(1,10) if action(x,0,i))
            path=action(x,0,t)
            jobs.append(([x,f,0,18,t],True,path,[
                slow(data['walk'],data['arms'],x,f,0)[0]+path,buy(data['walk'],'east',x,f,False,7)+path]))
    results=[]
    it=iter(go([p for *_,pair in jobs for p in pair],fn=prior.flight,part=6))
    for key,cut,word,pair in jobs:
        a,b=next(it),next(it)
        t=key[-1]
        for q,h in zip([a,b],pair):
            need(q['room']=='10a' and q['stop']=='done' and not q['transitioning'] and
                 [readframe+len(sim.expand(h))-t,'entered','10a'] in q['events'],'wrong window')
        fa,fb=[q['frames'][-t:]for q in (a,b)]
        need([z[1:]for z in fa[:-1]]==[z[1:]for z in fb[:-1]],('early deviation',key))
        need(fa[-1][4]!=-160 and ((fb[-1][4]==-160 and abs(fb[-1][3])==170)if cut
              else fa[-1][1:]==fb[-1][1:]),('wall test',key,word,fa[-1],fb[-1]))
        results.append([key,cut,word,fa[-1][1:5],fb[-1][1:5]])
        if len(results)%120==0:print('clock probes',len(results),flush=True)
    need(next(it,None)is None and len(results)==476 and sum(not q[1]for q in results)==12,'cases')
    return results
def align(data):
    # A real W trace entering with k=14, replaced by an expired clock.
    w=data['walk']
    fast=slow(w,{},3818,'R',0)[0]
    path=['7,L','4,R','1,L,J','3,J,R','24,R','15,U,X','3,R','40']
    slow0=HEAD+SIDE['west']+w['west']['3812']+path
    a,b=runs([prior.flight(p) for p in (fast,slow0)])
    common=data['cold']['common'];other=data['hotFields']['common']
    need([k for k in common if k in other and common[k]!=other[k]]==['lastDashes'],'new reader')
    need(sig(3818,0,14)==sig(3818,0,18)==() and (price(a),price(b))==(2097,2587),'wrong clock')
    for i,m in enumerate([a,b]):
        p=m['player'];f=m['frames'][-1][0]
        need(m['room']=='10a' and m['stop']=='done' and not m['transitioning'] and prior.fork(m)<=3836 and
             [f,'entered','10a']in m['events'] and [f-40,'room','10a'] in m['events'] and
             [v[2]for v in m['events']if v[1]=='entered'][13:]==
             (['9b','10','9b','10a'] if i else ['9b','10a']) and not any(
                 tag in ('collect','death','save_quit','restart','cutscene')for _,tag,_ in m['events']),'path')
        need(p['dashAttackTimer']==(0 if not i else .066666245) and p['wallSpeedRetentionTimer']<=0
            and p['wallBoostTimer']<=0 and p['forceMoveXTimer']<=0 and p['StrawberryCollectResetTimer']<=0
            and p['Position']==[3818,-2197] and p['Facing']=='Right' and not p['wasDucking']
            and p['hopWaitX']==0 and p['framesAlive']>=8 and p['Dashes']==1 and
            all(p[k]==common[k] for k in common if k!='lastDashes' and k in other),'contract')
    need(set(dif(a,b))<=prior.masked|set('PreviousPosition dashAttackTimer gliderBoostTimer lastDashes moveX'.split()),
            ('other difference',dif(a,b)))
    tests=[['2,L','1,J'],['3,L','1,J'],['4,L','1,J'],['4,R','1,J'],['7,R,J','1,L,K','12,L','18,U,X'],
         ['1,P','1,C','10','2,L','1,J','16,R'],['12,R','4,R,U,Z','9,R,J','10,L,K']]
    q=runs([prior.flight(p+s) for s in tests for p in (fast,slow0)])
    obs=[]
    for t,u,v in zip(tests,q[::2],q[1::2]):
        def outcome(m,p):
            j=len(sim.expand(p))
            return [[v[1:]for v in m['frames'][j:]],[u-m['times'][j-1]for u in m['times'][j:]],m['room'],m['stop']]
        need(outcome(u,fast)==outcome(v,slow0),('divergence',t))
        obs.append(u['frames'][-1][1:5])
    return dict(east=fast[len(HEAD):],west=slow0[len(HEAD):],dif=dif(a,b),early=price(a),late=price(b),
        checks=tests,ends=obs)

def checkmap(F,rs):
    need(not box(3808,-2248,48,32)&F and box(3800,-2248,8,56)<=F and
        box(3832,-2216,8,24)<=F and not box(3808,-2216,24,24)&F,'hot gap')
    need([(e['type'],e['x'],e['y'],e.get('width'))for e in rs['10a']['entities']+rs['10a']['triggers']
           if e['y']+e.get('height',0)>=-2248 and e['x']+e.get('width',0)>3800 and e['x']<3856]
          ==[('jumpThru',3816,-2216,16)],'unexpected motion')
    # At the missing right probes we need only consider X0 far
    # enough right that the left probe is impossible. All of those
    # prefixes necessarily overlap the board's horizontal projection
    # until they clear the shoulder (or kill the older clock).
    masks=[]
    for x in COLS:
        for d in (0,1):
            for t in range(1,17):
                if action(x,d,t):continue
                l=DXY[t-1][0]
                need(x-l>3816,'left contact')
                if t<=9+d:need(x+l<3824,'right contact')
                else:
                    need(t<=12 and x-l>=3817,'slat edge')
                    # At t=11 the duck has already drifted at least
                    # twice; at t=10 standing at least five times.
                    need((t-1)*1.75+(2 if d else 5)*.6666>18.501,'short ascent')
                masks.append([x,d,t])
    need(sum(t<=7 for _,_,t in masks)==2*(2+4+5+6+5+4+2) and
         [sum(t>7 and d==k for _,d,t in masks) for k in (0,1)]==[7,3] and
         len(masks)==66,'wrong mask size')
    return masks

def run(write):
    data=read(DEST/'certificate.json')
    need(all(sh(DEST/n)==v for n,v in data['checks'].items())
        and all(sh(KB/(k+'.cs'))==h for k,h in data['sources'].items())
        and [sh(START),sh(EXE)]==read(HERE/'certificate.json')['assets'][3:5],'upstream')
    m,r,at,F=atlas()
    terrain(at,r,F);masks=checkmap(F,r)
    try:checkmap(F|{(479,-278)},r)
    except ValueError as z:need(str(z)=='hot gap','wrong counterfact')
    else:raise ValueError('closed shoulder undetected')
    table,num=partition(data)
    more=align(data);print('one pair',more['early'],more['late'],num,flush=True)
    p=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    need(all(t in p for t in ('if (lastDashes != Dashes)','color = FlashHairColor;',
            'if (DashAttacking && Math.Abs(Speed.X) < 0.01f)', 'bool flag = DashAttacking && DashDir.X == 0f',
            'if (DashAttacking && SuperWallJumpAngleCheck)','varJumpSpeed = (Speed.Y = -105f);',
            '1000f * num2 * Engine.DeltaTime','float num2 = (onGround ? 1f : 0.65f);')),'source')
    actors=sorted(q.stem for q in KB.glob('*.cs')if '.DashAttacking' in q.read_text(encoding='utf-8-sig'))
    need(set(actors)<=set('HeartGem FakeHeart SummitGem FlyFeather Player'.split()),('attack readers',actors))
    lean=DEST/'Window.lean'
    z=subprocess.run([str(ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'),
          '-DwarningAsError=true',str(lean)],capture_output=True,encoding='utf8',timeout=90)
    need(not z.returncode and not any(s in z.stdout+z.stderr for s in ('sorryAx','Lean.ofReduceBool')) and
        all('Window.'+s in z.stdout for s in ['invisible','substitute','interval','margin','separate']),'logic')
    tests=game(data)
    obj=dict(parent=sh(DEST/'certificate.json'),code=sh(DEST/'windows.py'),logic=sh(lean),kernel=z.stdout.splitlines(),
            actors=actors,reach=DXY,skips=masks,classes=table,stats=num,pair=more,tests=tests,liveAdvanced=False)
    out=DEST/'windows.json'
    if write:out.write_bytes((json.dumps(obj,indent=1)+'\n').encode('utf8'))
    need(read(out)==obj,'report drift')
    print('verified',num,flush=True)
if __name__=='__main__':
    opt=argparse.ArgumentParser();opt.add_argument('--write',action='store_true')
    run(opt.parse_args().write)
~~~~~~
