# viaduct · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Viaduct.lean](Viaduct.lean)

- [check.py](#src-check-py)
- [fare.py](#src-fare-py)
- [lane.py](#src-lane-py)
- [seal.py](#src-seal-py)
- [sidewalk.py](#src-sidewalk-py)
- [span.cpp](#src-span-cpp)
- [terrain.py](#src-terrain-py)
- [tracks.py](#src-tracks-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Offline certificate replay. Default reconstructs all three dense
and incremental searches. --index checks the stored search reports only."""
from fare import *
import lane,sidewalk,tempfile,argparse
def kernel():
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    proc=subprocess.run([str(exe),'-DwarningAsError=true',str(HERE/'Viaduct.lean')],
        capture_output=True,encoding='utf8',timeout=90)
    names='forward envelope inverse reversal veto guard passage route startCar addDebt bridge total figures'.split()
    lines=proc.stdout.splitlines()
    need(proc.returncode==0 and not proc.stderr and all(s not in proc.stdout for s in ('sorryAx','Lean.ofReduceBool'))and
         len(names)==len(lines)and all("'Viaduct."+n+"'"in s for s,n in zip(lines,names)),proc.stdout+proc.stderr)
    return lines
def bad(F,r,a,k,old,lanes):
    tests=[]
    def fail(name,f,expected):
        try:f()
        except ValueError as ex:need(expected in str(ex),('wrong alarm',ex,name))
        else:raise ValueError(('missed change',name))
        tests.append([name,expected])
    for remove,text in [({(162,-132),(161,-132)},'west slot'),({(201,-141),(202,-141)},'east wall'),
                        ({(211,-134),(212,-134)},'D throat'),({(173,-144)},'spike cover')]:
        # Open the complete core at the chosen level when the 8px
        # column would otherwise overlap the adjoining tile.
        fail(str(sorted(remove)),lambda:shape(F-remove,r,a,k),text)
    h=deepcopy(k);h['projection']['6a'].append('end')
    fail('free express',lambda:finite(h),'lost a fee')
    l=deepcopy(lanes);l['limits'][2]['full']['accept']=1
    fail('admit early',lambda:pre(old,l),'lane invoice')
    badcar=deepcopy(old);badcar['lease']['pulse'][21]+=2
    badcar['lease']['perDate'][4][2]+=2
    need(badcar['lease']['perDate'][4][2]==1201,'broken fault injection')
    fail('increase lift',lambda:carriage(badcar),'lift date')
    early=deepcopy(old);early['pre']['support']['6a'].extend(range(-1123,-1057,2))
    fail('invent steps',lambda:pre(early,lanes),'D charge')
    return tests
def parents(old):
    for n,h in old['parents'].items():need(sh(P/n/'certificate.json')==h,'stale '+n)
    for n,h in old['impl'].items():need(sh(I/n)==h,'prior driver: '+n)
    need(meter.framework()==old['clock'],'old time')
    base=chain.main()
    for n,v in base.items():
        need(json.loads(json.dumps(v))==old[n],('mismatch',n))
    need(meter.control()==old['films'],'old control')
    need(old['bill']['lower']==1621 and old['bill']['westOnly']==1740 and
        old['closures']['walls']==[['6a','6b']] and old['closures']['last']==[['6b','6c']],'stage')
    return dict(ist=sh(I/'certificate.json'),links=old['parents'])
def run(index=False):
    old=read(I/'certificate.json');lanes=read(HERE/'lanes.json')
    k=read(P/'landmarks/certificate.json')
    _,r,a,F=atlas()
    for n,h in lanes['dep'].items():need(sh(HERE/n)==h,'modified controller '+n)
    v=dict(shape=shape(F,r,a,k),clock=finite(k),physics=framework(),base=parents(old))
    v['invoices']=pre(old,lanes)
    v['car']=carriage(old)
    v['bridge']=joint(old,v['car'])
    v['ledger']=bill(v['invoices'],v['bridge'],old)
    v['reject']=bad(F,r,a,k,old,lanes)
    v['kernel']=kernel()
    v['local']={n:sh(HERE/n)for n in ('check.py','fare.py','seal.py','sidewalk.py','Viaduct.lean','lanes.json')}
    v['liveAdvanced']=False
    print('preflight',v['ledger'],'negative controls',len(v['reject']),flush=True)
    with tempfile.TemporaryDirectory(dir=HERE)as d:
        folder=Path(d);path=grid(F,r,folder)
        need(sh(path)==lanes['grid'],'grid hash changed')
        for i,t in enumerate((60,34,37)):
            table=lanes['limits'][i]
            lane.match(table['full'],table['change'])
            need(table['full']['day']==t-1 and table['full']['lane']==i and
                not table['change']['accept'] and table['change']['day']==t-1,'threshold')
        # On a quick check still recompile and run all the film probes.
        if not index:
            need(lane.go(folder)==lanes,'new run disagrees')
            exe=folder/'span'
        else:
            exe=build(folder)
            tr=lane.tracks.sample(F,folder)
            need(tr==lanes['tracks'],'positive film')
            lane.tracks.verify(folder,tr,exe,path)
        v['stress']=sidewalk.extra(folder,exe,path)
    return json.loads(json.dumps(v))
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--index',action='store_true')
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    need(not (args.index and args.write),'require a full replay before export')
    path=HERE/'certificate.json';v=run(args.index)
    if args.write:path.write_bytes((json.dumps(v,indent=1,ensure_ascii=False)+'\n').encode())
    need(read(path)==v,'certificate changed')
    print('verified',('stored reports and live offline probes' if args.index else 'full replay'),v['ledger']['lower'],v['ledger']['upper'])
~~~~~~

<a id="src-fare-py"></a>
## fare.py

[回到本节](README.md)

~~~~~~python
"""Disjoint clocks and all continuations. Heights in milli-pixels."""
from seal import *
def carriage(old):
    v=old['lease'];need(v['wash']==14,'old boost')
    # Re-evaluate not only the upper swing but its timestamp.
    peak=v['pulse']
    need(len(peak)==31 and max(peak)==49 and cut.fp(.1)>5*dt,'zip order')
    phases=[]
    for r in range(61):
        z=min(30,r+17)
        h=1166+peak[z]+6
        mode='pre' if r<4 else 'late'
        b=1211 if r<4 else min(1226,1180+5*r)
        need(v['perDate'][r]==[r,z,h] and h<=b and h<=1191+3*r and h<=1226,('lift date',r,h,b))
        phases.append([r,z,h,b,mode])
    need(phases[3][2]==1197 and phases[3][2]>1180+5*3 and phases[4][2]==1199,
         'remove timing guard')
    # All dates >=61 follow from saturation. Check the debt windows
    # for both local propagators. Not a claim that 1180 alone pays debt.
    lines=[]
    for base,step in ((1211,4001),(1200,5000),(1226,5000)):
        a=[base*1000]
        for i in range(12):
            u=a[-1]
            need(1185000<=u<=1283000,'nonslack')
            a.append(gates.above(u,step,(1128,1288,1328)))
        lines.append(a)
    return dict(pre=min(1211,phases[0][3]),late=1180,byDate=phases,slack=lines)
def pre(old,lane):
    direct,reset,after=[u['release']['day']for u in lane['limits']]
    need((direct,reset,after)==(60,34,37) and all(
         u['full']['day']==u['release']['day']-1 and not u['full']['accept'] and u['release']['accept']
         for u in lane['limits']),'lane invoice')
    sup=tuple(old['pre']['support']['6a'])
    # Last H placement at the seam has F<=-1128. At most five
    # downward pixels remain that update, regardless of overshoot.
    drop=[[z,gates.down(-z,-1058,sup)] for z in range(1123,1203)]
    h=min(d for _,d in drop)
    need(h==16 and drop[0]==[1123,16],'D charge')
    body=min(direct,reset+28-2)
    # One, three or >=four earlier cameras before LAST 6a. Same-room
    # reload of 6a pays a separate mask on any such arrival.
    short=[body+40+h, body+40+28-2, 3*37+h-2,3*37+28-2]
    # D step already paid above. Only on a longer path do we retain
    # the earlier inclusive height bound for D through the next door.
    highest=min(gates.afterD(k)for k in range(1097,1211))
    cases=[q+after for q in short]+[4*37-2+highest]
    value=min(cases)+40
    return dict(body=body,byHeight=drop,throughD=short,excludeD=after,toSide=cases,first6b=value)
def joint(old,car):
    # k can be ANY receiving height. Both controllers intentionally
    # give the passive branch the best height 1210+1 for free.
    need([b[0]for b in old['late']['table']]==list(range(1097,1211)) and
         old['paths']['cap']==302,'height axes')
    T=gates.schedule(3170)
    slats=(1128,1288,1328)
    rows=[]
    for j in range(1277,1379):
        h=max(1304,j)
        slow=gates.up(car['pre'],h,slats,4001)
        live=gates.up(car['late'],h,slats,5000)
        reload=28+max(0,min(gates.up(1313,h,slats,5000),gates.up(1199,h,slats,5000))-2)
        # Before or after a spring. Grant the latter at time zero,
        # regardless of initial contact or capability to reach one.
        cold=next(t for t,q in enumerate(T)if max(j+1,1340)*1000+q>=1451000)
        hot=next(t for t,q in enumerate(T)if max((j+1)*1000+5000*t,1340000+q)>=1451000)
        price=[x+min(31,y)for x,y in ((slow,cold),(live,hot),(reload,hot))]
        rows.append([j,slow,live,reload,cold,hot,*price])
    best=[min(a[i] for a in rows)for i in (6,7,8)]
    need(best==[52,52,53],('axis',best))
    # Independent inversion: maximum j afforded in 6b and minimum j
    # required for 6c at every possible split of each losing deadline.
    def earn(start,v):
        s=[start*1000]
        for t in range(54):s.append(gates.above(s[-1],v,slats))
        return s
    q0=earn(1211,4001);q1=earn(1180,5000);q2=earn(1313,5000)
    miss=[]
    for kind,deadline in enumerate(best):
        bands=[]
        for n in range(deadline):
            t=deadline-1-n
            h=(q0[n],q1[n],q2[n-26]if n>=28 else 0)[kind]//1000
            upper=min(1378,h) if h>=1304 else 1276
            if t>=31 or 1340000+T[t]>=1451000:lower=1277
            else:
                z=T[t] if kind==0 else 5000*t
                lower=max(1277,(1451000-z+999)//1000-1)
            need(upper<lower,('contact',kind,n,t,upper,lower))
            bands.append([n,t,upper,lower])
        miss.append(bands)
    return dict(rows=rows,best=best,failedBudgets=miss,minGap=[min(j-i for _,_,i,j in a)for a in miss])
def bill(first,post,old):
    o=old['bill'];need([o[v]for v in ['first6','coil','E','W','WtoE','upper']]==
        [557,139,412,531,119,2887],'changed upstream bill')
    cost=first['first6b']
    main=cost+2*40+min(post['best'])+231
    other=cost+3*37+259
    mid=min(main,other)
    fork=557+mid+139
    need((cost,main,other,mid,fork)==(193,556,563,556,1252),'money')
    return dict(first6=557,first6b=557+cost,main=main,orbit=other,mid=mid,first9=557+mid,
        fork=fork,east=fork+412,west=fork+531,lower=fork+412,ms=(fork+412)*17,upper=2887,
        sufficientMatchedCost=o['priceMatch'],westCut=o['westCut'],eastCut=o['eastCut'])
~~~~~~

<a id="src-lane-py"></a>
## lane.py

[回到本节](README.md)

~~~~~~python
"""Finite maps: positive film probes, complete layer rescans, and
same-threshold relaxed counterfactuals. No positive trail required to prune."""
from terrain import *
import tracks,tempfile
def run(exe,gr,k,mode,t):
    row=list(map(int,wsl('timeout',205,exe,gr,k,mode,t,timeout=230).split()))
    need(len(row)==16 and row[:2]==[k,mode]and (row[2]==t or (row[2]<t and row[3])),'truncated layer')
    out=dict(zip(['lane','flags','day','accept'],row[:4]))
    for name,i in zip(['states','beforeSweep','afterSweep'],[4,8,12]):
        out[name]=dict(zip(['scanned','offers','occupied','checksum'],row[i:i+4]))
    print('layer',k,'mode',mode,'t',row[2],'admit',row[3],flush=True)
    return out
def match(x,y):
    for s in ['states','beforeSweep','afterSweep']:
        need(x[s]['occupied']==y[s]['occupied'] and x[s]['checksum']==y[s]['checksum']
            and x[s]['scanned']>y[s]['scanned'],'disagreement: '+s)
def go(folder,full=True,stored=None):
    _,r,_,F=atlas()
    path=grid(F,r,folder)
    exe=build(folder)
    data=tracks.sample(F,folder)
    tracks.verify(folder,data,exe,path)
    test=subprocess.run(['wsl.exe','--exec',wslpath(exe),wslpath(path),'0','8','0',wslpath(folder/'6.rows')],
        capture_output=True,text=True,timeout=30)
    need(test.returncode==5 and 'miss check=2 t=2 x=1324 y=-1038' in test.stderr,('missing WSR canary',test))
    out=dict(tracks=data,rejectMissingBank=test.stderr.splitlines(),grid=sh(path),limits=[],
         dep={n:sh(HERE/n)for n in ['span.cpp','terrain.py','tracks.py','lane.py']})
    for k,t in enumerate((60,34,37)):
        a=run(exe,path,k,0,t-1)
        b=run(exe,path,k,0,t)
        need(not a['accept'] and b['accept']and b['day']==t,'bad cutoff')
        v=run(exe,path,k,1,t-1)if full else stored['limits'][k]['full']
        need(not v['accept'] and v['day']==t-1,'full counterexample')
        match(v,a)
        out['limits'].append(dict(full=v,change=a,release=b))
    out['contrast']=[run(exe,path,k,h,t)for k,h,t in [(0,16,60),(2,16,37),(2,256,37)]]
    need(all(m['accept'] and m['day']<(37 if m['lane']==2 else 60)for m in out['contrast']),'no difference')
    return out
if __name__=='__main__':
    dest=HERE/'lanes.json'
    with tempfile.TemporaryDirectory(dir=HERE) as td:
        if '--write'in sys.argv:
            need('--delta'not in sys.argv,'full required')
            out=go(Path(td))
            dest.write_bytes((json.dumps(out,indent=1)+'\n').encode())
        else:out=go(Path(td),'--delta'not in sys.argv,read(dest))
        need(out==read(dest),'lane drift')
~~~~~~

<a id="src-seal-py"></a>
## seal.py

[回到本节](README.md)

~~~~~~python
"""Physical and financial interfaces of the Viaduct proof."""
from terrain import *
import cut,gates,meter,chain
from copy import deepcopy
from fractions import Fraction as Q
def shape(F,r,a,k):
    def clear(x,y,h=6):return not box(x-4,y-h,8,h)&F
    # Pre-6b handoffs. No vertical assistance from an unwatched actor.
    need([k['firstFrontiers']['6'][0][v]for v in ('source','mode','floorX','readyFloorY')]==
        ['5','U',[[1308,1324]],[-1036,-1033]],'six entry')
    origins=[[n,r[n]['x'],r[n]['y'],r[n]['width'],r[n]['height']]for n in ('6','6a','5','6z','6zb')]
    need(origins==[['6',1296,-1208,320,180],['6a',1616,-1216,392,192],['5',1024,-1024,320,288],
            ['6z',976,-1208,320,180],['6zb',656,-1208,320,180]],'wrong box')
    for n in ('6','6a'):
        need(a[n]['windPattern']in (None,'None')and not a[n].get('underwater')and not a[n].get('space')
             and not a[n].get('disableDownTransition'),'weather')
    need(set(e['type']for e in r['6']['entities'])==set('jumpThru refill spikesUp strawberry fakeWall dashBlock checkpoint'.split()) and
         set(e['type']for e in r['6a']['entities'])==set('jumpThru refill spikesUp spikesRight wire'.split()),'impulse')
    need([[e['x'],e['y'],e['width'],e['height']]for e in r['6']['entities']if e['type']=='dashBlock']==
            [[1544,-1096,16,24]],'breakable')
    spikes=sorted([e['x'],e['y'],e['width']]for e in r['6']['entities']if e['type']=='spikesUp'and e['y']<=-1152)
    need(spikes==[[1376,-1152,48],[1456,-1160,32],[1488,-1168,32]]and
         all(box(x,y,w,8)<=F for x,y,w in spikes),'spike cover')
    need(r['6']['spawns']==[[1312,-1040],[1304,-1120],[1608,-1128]] and r['6a']['spawns']==[[1624,-1128],[2000,-1128]]
         and [v['nodes']for v in r['6']['triggers']]==[[[1304,-1136]]] and
         [v['type']for v in r['6a']['triggers']]==['cameraTargetTrigger'],'extra reload')
    for x in range(1308,1325):
        for f in range(-1036,-1032):
            need(clear(x,f,11) and min(r['6']['spawns'],key=lambda t:(x-t[0])**2+(f-t[1])**2)==[1312,-1040],
                'bottom socket')
    # Any failed bounds clamp at the bottom would have to pass these checks.
    low=[]
    for x in range(1300,1608):
        for y in range(-1027,-1019):
            for h in (6,11):
                if clear(x,y,h):
                    need(1308<=x<=1324 and clear(x,y+4,h) and -1024<=y-h/2+12<-736,'not a down exit')
                    low.append((x,y,h))
    need(len(low)==17*8*2,'bottom drift')
    for x in range(1699,2000):
        for h in (6,11):
            need(not any(u['x']<=x<u['x']+u['width']and
                  u['y']<=-1008-h/2+12<u['y']+u['height']for u in r.values()),'possible lower receiver')
    caps=[]
    for l,u,cap in [(1300,1608,-1226),(1699,2000,-1234)]:
        for h in (6,11):
            tests=0
            for x in range(l,u):
                for y in range(cap-5,cap+h-6):
                    if clear(x,y,h):
                        need(clear(x,cap+h-6,h),'upper clamp embeds')
                        tests+=1
            caps.append([l,u,h,tests])
    # The west mouth lies wholly opposite 6z and 6zb. A long sweep
    # cannot run beyond them before seeing the column at 664.
    for x in range(1295,1300):
        need([y for y in range(-1231,-1019)if clear(x,y)]==list(range(-1146,-1119)),'west slot')
    need(box(656,-1152,16,40)<=F and 676-5-8>=656 and
         all(not a[n].get('dummy',False) for n in ('6z','6zb','5')),'west shutter')
    # Eastward check (also after returning to 6 from the west or east).
    for x in range(1613,1618):
        need(all(not clear(x,y) for y in range(-1127,-1008)),'east wall')
    need([y for y in range(-1239,-1000)if clear(1699,y)]==list(range(-1058,-1039)) and
         all(not clear(x,y)for x in range(1885,1890)for y in range(-1063,-1000)),'D throat')
    seed=sum(clear(x,y) for x in range(1699,1885)for y in range(-1063,-1008))
    slots=[]
    for n in ('6','6a'):
        bb=[(e['x']-3,e['x']+e['width']+3,e['y']+1,e['y']+16) for e in r[n]['entities'] if e['type']=='jumpThru']
        need(all(x1<u0 or u1<x0 or f1<v0 or v1<f0
               for i,(x0,x1,f0,f1)in enumerate(bb)for u0,u1,v0,v1 in bb[:i]),'mixed slats')
        slots.append(bb)
    rooms=chain.short(k['projection'],'6','6b',4,cut.early)
    need(rooms==[['6a','6b'],['5','6','6a','6b'],['6a','6','6a','6b'],['6z','6','6a','6b'],
         ['6zb','6','6a','6b']],'other route')
    return dict(bounds=origins,bottom=len(low),caps=caps,slot=[-1146,-1120],spikes=spikes,
            Dcells=seed,boards=slots,through=rooms)
def finite(k):
    # Include all arcs of the original broad graph, not our deleted shortcuts.
    g=k['projection'];d={'1':0};q=['1']
    for x in q:
        for y in g[x]:
            if y not in d:d[y]=d[x]+1;q.append(y)
    need(d['end']==19 and all(d[y]<=d[x]+1 for x,v in g.items()for y in v),'lost a fee')
    cap=1663-37*d['end']+20
    need(cap==980,'horizon')
    # e = elapsed since request, clipped at 11. The pending 1.2
    # mark is already on the ledger, not earned anew on a repayment.
    cells={11:900};trace=[]
    for i in range(1,cap+1):
        z={}
        for e,p in cells.items():
            w=(p*100001+99999)//100000+400
            j=min(11,e+1);z[j]=max(z.get(j,0),w)
            if e==11:z[0]=(1201*w+999)//1000
        cells=z
        if i%60==0 or i==cap:trace.append([i,max(cells.values())])
    top=max(cells.values())
    need(top<95000000000 and top*dt+256<2**31-1,'unsafe cast')
    # Multiply-by-dt and round in a correctly rounded binary32 unit.
    # In span.cpp an ordinary, untruncated move has size below 401.
    epsilon=Q(1,2**13)
    need(24000*(dt-Q(1,60))+epsilon<Q(2,1000)and
         240*(dt-Q(1,60))+Q(1,2**18)<Q(1,1000),'float cost')
    for i in range(330):
        need((i+1+epsilon)/dt<=60*(i+1)+Q(1,100) and
             (i+1+epsilon)/dt*Q(1201,1000)<=73*(i+1),'inverse drift')
    a=cut.fp(.06);rem=[]
    while a>0:rem.append(a);a=cut.fp(a-dt)
    need(len(rem)==4 and 6*901*dt<105 and 3*901*dt<52.5 and 325*dt+1<7,'phase')
    return dict(minDoors=d['end'],roomPotential=d,actorAllowance=cap,by60=trace,
        peak=top,retention=rem,unclipped=330)
def framework():
    files={
      'Player':['if (moveX == wallBoostDir)','if (Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained))',
            'wallSpeedRetained = Speed.X;','wallSpeedRetentionTimer = 0.06f;',
            'hopWaitX = (int)Facing;', 'hopWaitXSpeed = (float)Facing * 100f;',
            'new Hitbox(8f, 9f, -4f, -11f)', 'new Hitbox(8f, 4f, -4f, -6f)',
            'liftSpeed.X = 250f * (float)Math.Sign(liftSpeed.X);','Speed.X += 40f * (float)moveX;',
            'Speed.X *= 1.25f;', 'Speed.X *= 1.2f;', 'Speed.X = 170f * (float)dir;',
            'if (Speed.Y == 0f && Speed.X != 0f)','varJumpSpeed = (Speed.Y = -105f);'],
      'Actor':['MidpointRounding.ToEven','public bool MoveHExact(', 'movementCounter.X = 0f;'],
      'Spikes':['new Hitbox(size, 3f, 0f, -3f)','player.Speed.Y >= 0f && player.Bottom <= Bottom'],
      'DashBlock':['return DashCollisionResults.Rebound;'],
      'ChangeRespawnTrigger':['SceneAs<Level>().GetSpawnPoint(Target)'],
      'Checkpoint':['SaveData.Instance.SetCheckpoint('],
      'Level':['Vector2 dirPad = direction * 4f;','player.Top = bounds.Top - 24;', 'player.Left = bounds.Left;',
              'player.Center + Vector2.UnitY * 12f','player.Top > (float)(bounds.Bottom + 4)'],
      'MapData':['return !transitionTarget.Dummy;'],
      'ZipMover':['if (!HasPlayerRider())','yield return 0.1f;','yield return null;','MoveTo(vector);']}
    hashes={n:meter.require_lines(KB/(n+'.cs'),s)for n,s in files.items()}
    hashes['Coroutine']=meter.require_lines(KB.parent/'Monocle'/'Coroutine.cs',['if (waitTimer > 0f)','waitTimer -='])
    p=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    order=['if (moveX == wallBoostDir)','moveX = Input.MoveX.Value;','if (wallSpeedRetentionTimer > 0f)',
        'if (hopWaitX != 0)','base.Update();','MoveH(Speed.X * Engine.DeltaTime, onCollideH);',
        'MoveV(Speed.Y * Engine.DeltaTime, onCollideV);','Collider = hurtbox;','level.EnforceBounds(this);']
    j=0
    for t in order:j=p.index(t,j)+len(t)
    need(p.count('wallSpeedRetained =')==1 and p.count('wallBoostTimer = 0.2f;')==1 and
         p.count('hopWaitX = (int)Facing;')==1 and
         'TransitionUpdate' not in (KB/'ZipMover.cs').read_text(encoding='utf-8-sig'),'new sources')
    return hashes
~~~~~~

<a id="src-sidewalk-py"></a>
## sidewalk.py

[回到本节](README.md)

~~~~~~python
"""Falsification harness, independent of the reachability calculation.
Continue real room words with reversals, holds, and new dash releases."""
from tracks import *
import tempfile
def extra(folder,exe,grid,keep=False):
    _,_,_,F=atlas()
    strokes=[['4,L','1,R,G,J','4,R,J','1,R,K,G','3,R,K'],['1,G,J','4,G,U','2,L,K','2,R,G,J','7,R'],
      ['1,R,D,Z','4,R,D','1,R,G,J','8,R'],['5,R,U,X','1,L,G,J','1,R,G,K','9,R'],
      ['2,D','1,L,J,G','6,L,J','3,R','2,R,G'],['3,G,U','1,L,G,J','1,G,K','1,G,J','7,R,U,G'],
      ['5,U,Z','4','1,R,K','5,R,K'],['5,R,Z','3,R,J','1,R,G,K','5,R'],
      ['1,R,K,G','1,L,J,G','1,R,K,G','1,L,J,G','5,R,J','4,L']]
    stats={}
    for n,lane,j,start in [('6',0,6,[0,3,9,16,24,35,42,57,66,73,79,88,97,109]),
            ('6a',2,7,[52,55,63,70,82,93,102,110,120,129,140,150])]:
        src=film.D/(n+'.state')
        base=film.sim.expand(film.ROW[j])
        cases=[];allreq={}
        for t in start:
            for i,s in enumerate(strokes):
                tape=base[:t]+film.sim.expand(s)
                path=[]
                for p in range(1,len(tape)+1):
                    w=tuple(film.sim.compress(tape[:p]))
                    if w not in allreq:allreq[w]=len(allreq)
                    path.append(allreq[w])
                cases.append([t,i,path])
        rr=[dict(inputs=list(w),stop_on_room=False,rows='last',time=True,player=True)for w in allreq]
        req=[dict(state=wslpath(src))]+[dict(batch=rr[i:i+64])for i in range(0,len(rr),64)]
        films=[r for pack in film.runs(req)[1:]for r in pack['results']]
        need(len(films)==len(rr),'short tests')
        root=player(read(src))
        runs=[];seen=set()
        for t,i,keys in cases:
            word=[root]
            for key in keys:
                r=films[key]
                need(r.get('ok')and not r.get('warnings'),'bad film')
                if r['stop']!='done' or r['transitioning']:break
                if r['time']==(len(word)-1)*170000:continue
                need(r['time']==len(word)*170000,'clock')
                p=r['player']
                if p['StateMachine.State']not in (0,1,2):raise ValueError('unexpected state')
                word.append(p)
            k=0 if not lane else 1+max(h for h,p in enumerate(word)if p['Position'][0]<1699)
            if k+1>=len(word):continue
            rows=[]
            for p in word[k:]:
                a=point(p,len(rows),F,rows[-1]if rows else None)
                rows.append(a)
                if a[1]>=(1608 if n=='6' else 2000)or(n=='6'and a[1]>=1532 and a[2]>=-1100):break
            for l,u in zip(rows,rows[1:]):seen.add(tuple(l[1:]+u[1:]))
            runs.append((t,i,rows))
        tests=folder/(n+'.adversary')
        tests.write_bytes(''.join(' '.join(map(str,z))+'\n'for t,i,v in runs for z in v).encode())
        count=sum(len(v)for t,i,v in runs)
        cmd=['wsl.exe','--exec',wslpath(exe),wslpath(grid),str(lane),'0','0',wslpath(tests)]
        raw=subprocess.run(cmd,capture_output=True,encoding='utf8',timeout=90)
        if raw.returncode:
            idx=int(raw.stderr.split('miss check=')[1].split()[0]) if 'miss check='in raw.stderr else 0
            for t,i,v in runs:
                if idx<len(v):break
                idx-=len(v)
            s=dict(room=n,cut=t,index=i,input=strokes[i],at=idx,rows=v[max(0,idx-2):idx+1],stderr=raw.stderr)
            if keep:
                data=json.dumps(s,indent=1).encode()
                f=HERE/('miss-'+n+'-'+str(t)+'-'+str(i)+'.json')
                if not f.exists():f.write_bytes(data)
            raise ValueError(s)
        need(list(map(int,raw.stdout.split()))==[lane,count],'probe count')
        stats[n]=dict(distinctEdges=len(seen),rows=count,probes=len(runs),heroRequests=len(rr),hash=sh(tests),
            wallEdges=sum(bool(max(u[11:19]))for u in seen))
        print(n,stats[n],flush=True)
    return stats
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=HERE)as d:
        extra(Path(d),HERE/'span',HERE/'mid.grid',keep=True)
~~~~~~

<a id="src-span-cpp"></a>
## span.cpp

[回到本节](README.md)

~~~~~~cpp
// Viaduct. A deadline certificate, not a forward player simulator.
// All movement resources are upper bounds. Take independent maxima,
// including for the four possible remaining checks of an old impact.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <memory>
#include <vector>
#include <smmintrin.h>
using namespace std;
static void ask(bool c,const char* s){if(!c){cerr<<s<<'\n';exit(4);}}
constexpr int W=352,Y=264,N=W*Y,Y0=-1256,INF=32767;
enum Phase{Free,Cast,North,Slant,Other,Jump};
constexpr int Count=43+7*12;
bool undashed(int q){return q==Free||q>=Jump;}
int code(int q,int clk){
    if(q>=Jump)return 43+12*(q-Jump)+clk-1;
    return q==Free?clk-1:q==Cast?12:13+10*(q-North)+clk-2;
}
int kind(int k){
    if(k>=43)return Jump+(k-43)/12;
    return k<12?Free:k==12?Cast:North+(k-13)/10;
}
constexpr int idx(int x,int f,int q=0){return x+W*f+N*q;}
constexpr int budget(int u){return u>24000?INF:u;}
constexpr int boost(int u){return budget((1201*u+999)/1000);}
constexpr int dist(int u){return u>24000?1000*(W+2):(1000*u+59)/60+2;}
struct alignas(16) A {
    // clk=1+min(11,updates since dash). n=remaining possible fast moves.
    uint16_t r,l,rx,lx,up,clk,grace,n;
    uint16_t sr[4],sl[4];
    void putR(int v){for(auto& b:sr)b=max(v,int(b));}
    void putL(int v){for(auto& b:sl)b=max(v,int(b));}
    void pass(bool R,bool L){
        for(int i=0;i<3;i++){sr[i]=R?sr[i+1]:0;sl[i]=L?sl[i+1]:0;}
        sr[3]=sl[3]=0;
    }
    void clear(){for(int i=0;i<4;i++)sr[i]=sl[i]=0;}
    bool join(A a){
        struct Pair{__m128i x,y;};
        auto t=bit_cast<Pair>(*this),s=bit_cast<Pair>(a);
        Pair u{_mm_max_epu16(t.x,s.x),_mm_max_epu16(t.y,s.y)};
        auto b=_mm_or_si128(_mm_xor_si128(u.x,t.x),_mm_xor_si128(u.y,t.y));
        if(_mm_testz_si128(b,b))return false;
        *this=bit_cast<A>(u);return true;
    }
    bool under(A b)const{return !b.join(*this);}
};
static_assert(sizeof(A)==32);
static ostream& operator<<(ostream& o,A a){
    for(auto v:bit_cast<array<uint16_t,16>>(a))o<<' '<<v;
    return o;
}
struct Stage{
    vector<A> v;vector<int> todo,seen;vector<char> mark;
    uint64_t visits=0,tries=0,raised=0;
    Stage():v(N*Count),mark(N*Count){}
    void add(int k,A a){
        tries++;
        bool fresh=!v[k].clk;
        if(!v[k].join(a))return;
        raised++;
        if(fresh)seen.push_back(k);
        if(!mark[k]){mark[k]=1;todo.push_back(k);}
    }
    void reset(){
        for(int k:seen){mark[k]=0;v[k]={};}
        todo.clear();seen.clear();
    }
    template<class F> void map(bool full,F apply){
        auto &s=full?seen:todo;
        visits+=s.size();
        for(int k:s){mark[k]=0;apply(k%W,k/W%Y,kind(k/N),v[k]);}
        todo.clear();
    }
    uint64_t digest()const{
        uint64_t h=0x959e47;
        for(int i=0;i<int(v.size());i++)if(v[i].clk){
            h=(h^i)*0x100000001b3ULL;
            for(auto b:bit_cast<array<uint64_t,4>>(v[i]))h=(h^b)*0x100000001b3ULL;
        }
        return h;
    }
};
struct Cell{
    bool rock=false,high=false,bl=false,br=false,ml=false,mr=false;
    bool west=false,east=false,base=false,snap=false,plate=false,slip=false;
    bool hazard=false;
    int a=0,b=0,bar=0;
    unsigned corner=0,corrL=0,corrR=0;
};
struct Board{int x,y,w;};
struct Map{
    vector<Board> boards;
    string fg[Y/8];
    void get(istream& in){
        int n=-1;in>>n;ask(0<=n&&n<=4,"boards");
        boards.resize(n);
        for(auto&b:boards)in>>b.x>>b.y>>b.w;
        for(auto&s:fg){in>>s;ask(s.size()==W/8,"row");}
    }
    bool rock(int x,int y,int h)const{
        for(int j=(y-h)/8;j<=(y-1)/8;j++)
            for(int i=(x-4)/8;i<=(x+3)/8;i++)
                if(fg[j][i]=='1')return true;
        return false;
    }
};
struct Machine{
    Map geo;
    vector<Cell> z;
    Stage src,prep,mid;
    int lane,mode,x0,L,R,top,bot,age=0;
    bool full,paid=false;int hint=0;
    // Data for independent prefix tests. Climb starts are submitted
    // after consuming the whole source, never during its iteration.
    vector<pair<int,A>> delayed;
    Cell& c(int x,int y){return z[idx(x,y)];}
    bool floor(int x,int y)const{
        if(geo.rock(x,y+1,6))return true;
        for(auto b:geo.boards)if(y==b.y&&x>b.x-4&&x<b.x+b.w+4)return true;
        return false;
    }
    Machine(Map g,int k,int m):geo(g),z(N),lane(k),mode(m){
        full=mode&1;
        bool d=k==2;x0=d?1680:1280;
        L=(d?1699:1300)-x0;R=(d?2000:1608)-x0;
        top=(d?-1234:-1226)-Y0;bot=(d?-1009:-1028)-Y0;
        for(auto &b:geo.boards){b.x-=x0;b.y-=Y0;}
        for(int f=10;f<=Y-5;f++){
            for(int x=L-7;x<=R;x++){
                auto &a=c(x,f);
                a.rock=geo.rock(x,f,6);
                a.high=geo.rock(x,f,11);
                a.bl=geo.rock(x-1,f,6);a.br=geo.rock(x+1,f,6);
                a.ml=geo.rock(x-1,f,11);a.mr=geo.rock(x+1,f,11);
                a.a=(x==L-7||a.bl)?x:c(x-1,f).a;
                a.base=floor(x,f)||a.high;
                if(lane!=2){
                    int X=x+x0,F=f+Y0;
                    a.hazard=(F==-1152&&X>=1373&&X<=1427)||(F==-1160&&X>=1453&&X<=1484)||
                        (F==-1168&&X>=1485&&X<=1523);
                    if(a.hazard&&!(mode&512))a.base=false;
                }
                for(int k=1;k<=5;k++){
                    a.west|=geo.rock(x-k,f,11);
                    a.east|=geo.rock(x+k,f,11);
                }
                for(auto b:geo.boards)if(x>b.x-4&&x<b.x+b.w+4&&b.y<f&&f<=b.y+16){
                    a.plate=true;
                    a.bar=f<=b.y+6?f-b.y:1;
                }
                for(int k=0;k<=3;k++)a.snap|=floor(x,f+k)||geo.rock(x,f+k,11);
                for(int i=-4;i<=4;i++)if(i!=0)
                    for(int s:{f-1,f})
                        if((floor(x,s)||geo.rock(x,s,11))&&!geo.rock(x+i,s+1,6))a.slip=true;
                if(mode&512)a.slip=floor(x,f)||floor(x,f-1)||a.high;
                for(int h:{6,11}){
                    if(geo.rock(x,f,h)&&!geo.rock(x,f+1,h))
                        for(int s:{-1,1})for(int j=1;j<=5;j++)if(!geo.rock(x+s*j,f,h)){
                            a.corner|=1u<<(5+s*j);break;
                        }
                    // H collision at (x,f). Preserve full speed for a
                    // horizontal correction, even if the V lift fails.
                    if(!geo.rock(x,f,h))for(int s:{-1,1})if(geo.rock(x+s,f,h)){
                        for(int u:{-1,1})for(int j=1;j<=4;j++){
                            int y=f+u*j;
                            if(geo.rock(x+s,y,h)||!geo.rock(x+s,y-u,h))continue;
                            for(int b=0;b<=j;b++)
                                (s<0?a.corrL:a.corrR)|=1u<<(4+u*b);
                        }
                    }
                }
            }
            for(int x=R;x>=L-7;x--)c(x,f).b=(x==R||c(x,f).br)?x:c(x+1,f).b;
        }
    }
    void done(int x,int y,int q,A a){
        if(x<L||y>bot)return;
        if(x>=R){paid=true;hint|=1;return;}
        if(lane!=2&&c(x,y).hazard&&(q==Cast||q==Other)&&!(mode&512))return;
        // Before touching the optional breakable we accept even its
        // whole approach. No assumptions on collision or subsequent play.
        if(lane!=2&&x+x0>=1532&&y+Y0>=-1100){paid=true;hint|=2;return;}
        auto emit=[&](int f,A b){
            int t=q;
            if(q>=Jump&&(c(x,f-1).high||y<top+5||(mode&1024)))t=Free;
            if(!c(x,f).rock)src.add(idx(x,f,code(t,b.clk)),b);
        };
        if(y<top+5){A s=a;s.up=1000;emit(top+5,s);}
        emit(max(y,top),a);
    }
    void rise(int x,int f,int q,A p){
        int gain=q==North?4001:q==Slant?2830:q==Free?2667:q>=Jump?1751:0;
        int u=gain+p.up;
        int low=f-u/1000,high=f+((q==Other||q==Free)?5:0);
        for(int j=low;j<=high;j++){
            A v=p;v.up=min(1000,u+(j-f)*1000);
            auto &a=c(x,j);
            if(j<f&&a.corner){
                A b=v;b.up=max(500,int(v.up));
                for(unsigned r=a.corner;r;r&=r-1)
                    done(x+countr_zero(r)-5,j,q,b);
            }
            if(j>=f&&q==Other&&a.slip){
                v.rx=v.lx=1000;v.up=max(500,int(v.up));
                for(int i=x-4;i<=x+4;i++)done(i,j,q,v);
            }else if(!a.rock)done(x,j,q,v);
        }
    }
    void correction(int x,int f,int s,unsigned bands,A a){
        if(s<0)a.r=0;else a.l=0;
        a.rx=a.lx=a.up=1000;
        for(;bands;bands&=bands-1){
            int y=f+countr_zero(bands)-4;
            done(x,y,Other,a);done(x+s,y,Other,a);
        }
    }
    void sweep(int x,int f,int q,A p){
        int m=code(q,p.clk);
        if(q==Cast||q==North){mid.add(idx(x,f,m),p);return;}
        auto &a=c(x,f);
        int el=p.lx+dist(p.l),er=p.rx+dist(p.r);
        if(mode&4)el=er=1000*W;
        int left=max(a.a,x-el/1000),right=min(a.b,x+er/1000);
        if(right>=R){paid=true;hint|=1;right=R-1;}
        // Test the wide lower cutoff at a successful horizontal
        // placement even when no sample would land on the column.
        if(lane!=2&&right+x0>=1532&&f+Y0>=-1100){paid=true;hint|=2;}
        for(int i=left;i<=right;i++){
            auto &b=c(i,f);int e=i-x;
            A v=p;
            if(!(mode&256)){
                if(e < -6)for(auto& t:v.sr)t=0;
                if(e > 6)for(auto& t:v.sl)t=0;
            }
            v.rx=min(1000,er-e*1000);v.lx=min(1000,el+e*1000);
            v.r=e<0?0:min(int(p.r),73*(1+e));
            v.l=e>0?0:min(int(p.l),73*(1-e));
            if(e>=0&&b.mr){
                v.putR(p.r);v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((q==Other||q==Slant)&&!b.br)v.r=p.r;
                if(q==Other&&b.corrR){A h=v;h.r=p.r;correction(i,f,1,b.corrR,h);}
            }
            if(e<=0&&b.ml){
                v.putL(p.l);v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((q==Other||q==Slant)&&!b.bl)v.l=p.l;
                if(q==Other&&b.corrL){A h=v;h.l=p.l;correction(i,f,-1,b.corrL,h);}
            }
            if((mode&8))v.clear();
            if(!(mode&16)&&age>4){
                if(e<0&&!b.ml)for(auto& t:v.sr)t=min<int>(205,t);
                if(e>0&&!b.mr)for(auto& t:v.sl)t=min<int>(205,t);
            }
            mid.add(idx(i,f,m),v);
        }
    }
    void plan(int x,int f,int q,A p){
        q=code(q,p.clk);
        auto &a=c(x,f);
        if(a.plate)p.up=1000;
        if(a.snap)p.up=max(500,int(p.up));
        prep.add(idx(x,f,q),p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(c(x,f+i).rock)break;
            A v=p;v.up=1000;prep.add(idx(x,f+i,q),v);
        }
        if(a.plate)for(int i=1;i<=a.bar;i++){
            if(c(x,f-i).rock)break;
            A v=p;v.up=1000;prep.add(idx(x,f-i,q),v);
        }
    }
    void act(int x,int f,int q,A a){
        auto& b=c(x,f);
        A v=a;
        // Wall offer under the shortest possible body. Retaining a
        // record is also allowed for the taller body.
        if(!b.br)v.r=max(a.r,a.sr[0]);
        if(!b.bl)v.l=max(a.l,a.sl[0]);
        v.pass(b.mr,b.ml);
        v.clk=min(12,a.clk+1);
        v.grace=b.base&&q<Jump?5:max(0,a.grace-1);
        v.n=0;
        bool grace=(b.base&&q<Jump)||a.grace;
        // Actual F0. No moving or fresh attack on this step.
        if(undashed(q)&&a.clk>=12){
            A z=v;z.clk=1;z.n=10;z.clear();
            z.r=max(157,int(v.r));z.l=max(157,int(v.l));
            plan(x,f,Cast,z);
        }
        if(q==Cast){
            A s=v;s.clear();s.n=9;
            s.r=max(170,int(a.r));s.l=max(170,int(a.l));
            plan(x,f,Slant,s);
            s.r=max(240,boost(a.r));s.l=max(240,boost(a.l));
            plan(x,f,Other,s);
            s.r=s.l=0;
            plan(x,f,North,s);
            v.l=v.r=0;
        }else if(!undashed(q)&&a.n){
            A s=v;s.n=a.n-1;
            plan(x,f,q,s);
            if(q==Slant)plan(x,f,Other,s);
        }
        // A fast ordinary continuation of an unspent dash needs a
        // real jump. Natural downward ends can keep their speed.
        A k=v;
        bool coast=undashed(q)||(q==Other&&!a.n);
        k.r=coast?budget(max(205,int(v.r)-(undashed(q)?4:0))):205;
        k.l=coast?budget(max(205,int(v.l)-(undashed(q)?4:0))):205;
        plan(x,f,q>=Jump&&q<Jump+6?q+1:Free,k);
        if(grace||b.east||b.west||b.plate){
            A j=k;j.grace=0;
            int seed=!undashed(q)&&grace?260:205;
            j.r=budget(max(seed,int(v.r)-(undashed(q)?4:0)+((grace||b.east||b.plate)?49:0)));
            j.l=budget(max(seed,int(v.l)-(undashed(q)?4:0)+((grace||b.west||b.plate)?49:0)));
            plan(x,f,Jump,j);
            if(seed==260){j.r=j.l=325;plan(x,f,Jump+3,j);}
            // The -160 jump resets speed. An ordinary walljump can
            // replace a jump while its upward lock is still running.
            j.r=j.l=205;plan(x,f,Free,j);
        }
        if(q==Free){
            // Pre-climb adjustment: no H speed, no upward main
            // motion. Also allow the board pixel and a downward fall.
            for(int i=0;i<=2;i++){
                auto& e=c(x,f-i);
                if(e.rock)break;
                if(!(e.east||e.west))continue;
                A j=v;j.rx=j.lx=j.up=1000;j.r=j.l=0;j.clear();
                for(int dx=-2;dx<=2;dx++)if(!c(x+dx,f-i).rock){
                    int bottom=f-i+5;
                    for(int y=f-i-1;y<=bottom;y++)
                        delayed.emplace_back(idx(x+dx,y),j);
                }
            }
            if(b.high){
                A j=v;j.rx=j.lx=1000;j.r=j.l=205;
                for(int i:{-1,1})if(!c(x+i,f).rock)plan(x+i,f,Free,j);
            }
        }
    }
    void advance(){
        age++;
        src.map(full,[&](int x,int f,int q,A p){act(x,f,q,p);});
        for(auto &[key,a]:delayed)done(key%W,key/W,Free,a);
        delayed.clear();
        prep.map(full,[&](int x,int f,int q,A p){sweep(x,f,q,p);});
        mid.map(full,[&](int x,int f,int q,A p){rise(x,f,q,p);});
    }
    void init(){
        A b{};
        b.rx=b.lx=b.up=(lane==2?1000:500);
        b.clk=lane?12:1;
        if(lane!=1&&!(mode&8)){b.putR(INF);b.putL(INF);}
        if(lane==0){
            for(int x=1308;x<=1324;x++)for(int f=-1036;f<=-1033;f++)done(x-x0,f-Y0,Free,b);
        }else if(lane==1){
            done(1304-x0,-1120-Y0,Free,b);done(1312-x0,-1040-Y0,Free,b);
        }else{
            b.grace=5;
            for(int x=1699;x<=1884;x++)for(int f=-1063;f<=-1009;f++){
                for(int i=0;i<43;i++){
                    int q=kind(i);
                    A t=b;t.clk=i<12?i+1:i==12?1:2+(i-13)%10;t.n=q?11-t.clk:0;
                    if(q==North||q==Cast)t.clear();
                    if(q!=North)t.r=t.l=INF;
                    done(x-x0,f-Y0,q,t);
                }
            }
        }
    }
    void check(istream& in){
        int t,x,f,q,n=0,prev=-1,last=-1;A old{};
        while(in>>t>>x>>f>>q){
            array<uint16_t,16> fields{};
            for(auto& v:fields)ask(bool(in>>v),"sample");
            A a=bit_cast<A>(fields);
            int k=idx(x-x0,f-Y0,code(q,a.clk));
            bool finish=x-x0>=R||(lane!=2&&x>=1532&&f>=-1100);
            ask(finish||(x-x0>=L&&f-Y0<=bot&&f-Y0>=top&&!c(x-x0,f-Y0).rock),"sample boundary");
            paid=false;hint=0;
            if(!t){age=0;init();}
            else{
                ask(prev>=0&&last+1==t,"trace gap");
                src.add(prev,old);advance();
            }
            if(finish?!paid:!a.under(src.v[k])){
                cerr<<"miss check="<<n<<" t="<<t<<" x="<<x<<" y="<<f<<" q="<<q<<" from "<<prev%W+x0<<","<<prev/W%Y+Y0<<","<<(prev<0?-1:kind(prev/N))<<"\nold"<<old<<"\nneed"<<a;
                if(!finish)cerr<<"\nhave"<<src.v[k];
                cerr<<endl;exit(5);
            }
            src.reset();prep.reset();mid.reset();n++;
            prev=finish?-1:k;last=t;old=a;
        }
        cout<<lane<<" "<<n<<endl;
    }
    void run(int limit){
        init();
        while(!paid&&age<limit){
            advance();
        }
        cout<<lane<<" "<<mode<<" "<<age<<" "<<hint;
        for(Stage*s:{&src,&prep,&mid})cout<<" "<<s->visits<<" "<<s->tries<<" "<<s->seen.size()<<" "<<s->digest();
        cout<<endl;
    }
};
int main(int argc,char**argv){
    ask(argc==5||argc==6,"span file lane mode limit [samples]");
    ifstream in(argv[1]);Map a,b;a.get(in);b.get(in);
    int lane=atoi(argv[2]);
    auto g=make_unique<Machine>(lane==2?b:a,lane,atoi(argv[3]));
    if(argc==6){ifstream s(argv[5]);g->check(s);}else g->run(atoi(argv[4]));
}
~~~~~~

<a id="src-terrain-py"></a>
## terrain.py

[回到本节](README.md)

~~~~~~python
"""Local grids for the two static eastern sweeps; no route file is read."""
import sys, json, subprocess
from pathlib import Path
HERE=Path(__file__).resolve().parent
P=HERE.parent; I=P/'isthmus'; ROOT=P.parent
sys.path.insert(0,str(I))
from cut import read,need,sh,atlas,box,KB,dt
from films import wslpath
def wsl(*args,capture=True,timeout=175,**kw):
    cmd=['wsl.exe','--exec',*[wslpath(q) if isinstance(q,Path) else str(q) for q in args]]
    t=subprocess.run(cmd,capture_output=capture,text=True,encoding='utf8',check=True,timeout=timeout,**kw)
    return t.stdout
def build(folder,src='span.cpp',extras=()):
    dest=folder/'span'
    wsl('g++','-std=c++20','-O3','-msse4.1','-Wall','-Wextra','-Werror',*extras,HERE/src,'-o',dest,capture=False)
    return dest
def grid(F,r,folder):
    lines=[]
    for n,x0 in (('6',1280),('6a',1680)):
        l=[(e['x'],e['y'],e['width'])for e in r[n]['entities']if e['type']=='jumpThru']
        lines.append(str(len(l)))
        for x,y,w in l:lines.append(f'{x} {y} {w}')
        for y in range(-1256,-992,8):
            lines.append(''.join('1' if (x//8,y//8)in F else '0'for x in range(x0,x0+352,8)))
    path=folder/'mid.grid'
    path.write_bytes(('\n'.join(lines)+'\n').encode('ascii'))
    return path
if __name__=='__main__':
    m,r,a,F=atlas()
    path=grid(F,r,HERE)
    build(HERE)
~~~~~~

<a id="src-tracks-py"></a>
## tracks.py

[回到本节](README.md)

~~~~~~python
"""Counterexample-seeking samples. Official local movie is also checked
against the original whole chapter, including which updates are unpaid."""
from terrain import *
import math,collections
import meter
film=meter.film
def point(p,t,F,old=None):
    x,y=p['Position']
    vx,vy=p['Speed']
    dx,dy=p['DashDir']
    clk=1+min(11,12-round(60*max(0,p['dashCooldownTimer'])))
    q=0
    if p['StateMachine.State']==2:
        if clk==1:
            q=1;vx=p['beforeDashSpeed'][0]
        elif dy>=0:q=4
        elif dx:q=3
        else:q=2
    elif t and not p['AutoJump'] and p['varJumpTimer']==.2 and vy in (-105,-52.5):
        q=5 if vy==-105 else 8
    elif old and 5<=old[3]<11 and vy>=-105:q=old[3]+1
    if q>=5 and (y<=-1221 or box(x-4,y-12,8,11)&F):q=0
    n=11-clk if 1<=q<=4 else 0
    grace=max(0,round(60*p['jumpGraceTimer'])-1)
    ox,oy=p['movementCounter']
    k=math.ceil(max(0,p['wallSpeedRetentionTimer'])*60)
    b=p['wallSpeedRetained'] if k else 0
    # An opposite-signed motion vetoes the pending payment before
    # it could be used, unless the old moveX refunds first.
    if b*vx<0 and not (p['wallBoostTimer']>0 and p['moveX']==p['wallBoostDir']):b=0
    def v(s):return math.ceil(max(0,s)*(1.201 if dx and dy>0 else 1))
    return [t,x,y,q,v(vx),v(-vx),math.ceil(1000*(.5+ox)),math.ceil(1000*(.5-ox)),
        math.ceil(1000*(.5-oy)),clk,grace,n,*[v(u)if i<k else 0 for u in (b,-b) for i in range(4)]]
def player(state):
    item,=(u for u in state['entities'] if u['type']=='Celeste.Player')
    m,=(u['f']['state']for u in item['c'] if u['type']=='Monocle.StateMachine')
    return {**item['f'],'StateMachine.State':m}
def sample(F,folder):
    ctrl,=film.runs([dict(inputs=film.join(film.ROW),time=True,stop_on_room=False)])
    need((ctrl['stop'],ctrl['time'],ctrl['events'][-1][1:])==('cutscene',2887*170000,['cutscene','end_city']),'wrong chapter')
    f0=read(film.START)['frame']
    req=[];meta=[];sources={}
    for j,n,g in [(6,'6',818),(7,'6a',973)]:
        file=film.D/(n+'.state')
        s=read(file);hero=player(s)
        raw=film.sim.expand(film.ROW[j]);start=s['frame']
        need([start,'entered',n]in ctrl['events']and
             ctrl['times'][start-f0-1]==g*170000 and hero['Position']==ctrl['frames'][start-f0-1][1:3],'parent')
        group=[];memo=[]
        for i in range(len(raw)):
            u=start-f0+i;fee=ctrl['times'][u]//170000-g
            if fee==len(group):continue
            need(fee==len(group)+1,'gap')
            group.append(dict(inputs=film.sim.compress(raw[:i+1]),player=True,rows='last',time=True,stop_on_room=False))
            memo.append((fee,u,i+1))
        req.extend([dict(state=wslpath(file)),dict(batch=group)])
        meta.extend([None,(n,g,hero,memo)])
        sources[n]=sh(file)
    report={}
    for row,sub in zip(meta,film.runs(req),strict=True):
        if not row:continue
        n,g,hero,memo=row
        rr=[hero]
        for (t,u,i),p in zip(memo,sub['results'],strict=True):
            need(p['ok'] and not p['warnings'] and p['frames'][-1]==ctrl['frames'][u] and
                p['time']==170000*t and p['transitioning']==(t==len(memo)),('disagreement',n,t))
            rr.append(p['player'])
        k=0 if n=='6' else 1+max(i for i,h in enumerate(rr) if h['Position'][0]<1699)
        poses=[]
        for i,p in enumerate(rr[k:]):
            a=point(p,i,F,poses[-1] if poses else None)
            poses.append(a)
            if a[1]>=(1608 if n=='6' else 2000) or (n=='6'and a[1]>=1532 and a[2]>=-1100):break
        file=folder/(n+'.rows')
        file.write_bytes((''.join(' '.join(map(str,t))+'\n' for t in poses)).encode('ascii'))
        report[n]=dict(source=sources[n],tested=len(poses),entrance=rr[0]['Position'],dispatch=rr[-1]['Position'],
            active=len(memo),start=g+k,first=poses[0],stop=g+k+len(poses)-1,last=poses[-1],
            phases=dict(sorted(collections.Counter(str(u[3]) for u in poses).items())),
            retained=sum(1 for u in poses if max(u[12:])),rows=sh(file))
    return report
def verify(folder,r,exe,grid):
    for n,lane in [('6',0),('6a',2)]:
        a=wsl(exe,grid,lane,0,0,folder/(n+'.rows'))
        need(list(map(int,a.split()))==[lane,r[n]['tested']],'trace loss')
if __name__=='__main__':
    result=sample(atlas()[-1],HERE)
    print(result,flush=True)
    verify(HERE,result,HERE/'span',HERE/'mid.grid')
~~~~~~
