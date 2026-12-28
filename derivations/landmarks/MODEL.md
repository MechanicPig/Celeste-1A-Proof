# landmarks · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[LandmarkCuts.lean](LandmarkCuts.lean)

- [audit.py](#src-audit-py)
- [branch.py](#src-branch-py)
- [check.py](#src-check-py)
- [kernel.py](#src-kernel-py)
- [prefix.py](#src-prefix-py)
- [product.py](#src-product-py)
- [roofs.py](#src-roofs-py)
- [sweep.py](#src-sweep-py)
- [westdoor.py](#src-westdoor-py)

<a id="src-audit-py"></a>
## audit.py

[回到本节](README.md)

~~~~~~python
"""Second construction of the discrete price relation, from an inverse
height coordinate and saved portal intervals rather than the search loops."""
import bisect,functools
from sweep import groups
from mapaudit import need
def audit(rs,rules,rf,side,d):
    B=[];ix={};arcs=set()
    for n in sorted(rs):
        for l,h,p in d['backward'][n]:
            i=len(B);B.append([n,l,h,p])
            for j in range(l,h+1):ix[n,j]=i
    top=lambda n:rs[n]['y'];bt=lambda n:top(n)+rs[n]['height'];lo=lambda n:top(n)-24;hi=lambda n:bt(n)+32
    spawn={n:min(y for _,y in r['spawns']) for n,r in rs.items()}
    anchor={n:min([10**7]+[min([o['y']]+[v[1] for v in o.get('nodes',[])])-12
          for o in r['entities'] if o['type'] in ('fallingBlock','zipMover')]) for n,r in rs.items()}
    @functools.lru_cache(None)
    def ray(n,f):
        r=rules[n]
        if n=='6zb':return top(n)-24-12-194
        if r['relaxedScript']:return -10**7
        def H(y):return y-sum(max(0,min(y,b)-a) for a,b in r['liftBands'])
        t=H(f)-r['budget'];l=-10**7;h=f
        while h-l>1:
            c=(h+l)//2
            if H(c)>=t:h=c
            else:l=c
        return h
    def clamp(n,y):return max(lo(n),min(hi(n),y))
    def arrive(n,y):return clamp(n,ray(n,min(y,spawn[n])))
    count=0
    for (n,f),i in ix.items():
        if n=='end':continue
        u=ray(n,f);r=rs[n];out={(n,clamp(n,u),1),(n,arrive(n,spawn[n]),0),('1',lo('1'),0)}
        if f<hi(n):out.add((n,f+1,0))
        for nn,s in rs.items():
            if nn==n:continue
            X,Y=s['x'],s['y'];bb=bt(nn);raw=[]
            key=n,nn
            if key in side:
                a=side[key];j=bisect.bisect_left(a,u)
                if j<len(a):raw.append(('S',min(a[j],bb-2)))
            if max(r['x'],X)<min(r['x']+r['width'],X+s['width']):
                if bt(n)<bb:raw.append(('D',Y+12))
                if Y<top(n) and max(u,Y+12)<=min(top(n)+8,bb+20):
                    if nn=='end':v=-3033 if u<=-3019 and n=='12a' else None
                    else:v=min(max(u,Y+12),bb-6)
                    if v is not None and (not rf[n]['ok'] or nn in rf[n]['targets']):
                        if rf[n]['ok']:v=max(v,min(rf[n]['minUpFoot'],bb-6))
                        raw.append(('U',v))
            for k,v in raw:
                if k!='D':
                    v=Y if n in ('11','11z') else max(Y,min(v,anchor[n]))
                out.add((nn,arrive(nn,v),37))
        count+=len(out)
        for m,g,c in out:
            j=ix[m,g];need(B[i][3]<=c+B[j][3],('invalid dual',n,f,m,g,c));arcs.add((i,j,c))
    return B,ix,sorted(arcs),count
~~~~~~

<a id="src-branch-py"></a>
## branch.py

[回到本节](README.md)

~~~~~~python
"""Pay the west fork's next room too, if possible. Heuristic ONLY for witnesses."""
import argparse,collections,json,math,subprocess,sys,time
from westdoor import ROOT,HERE,atlas,read,compact,need,REPO,EXE,wslpath
def expand(s):
    v=[]
    for a in s:
        n,_,x=a.partition(',');v.extend([x]*int(n))
    return v
def pack(v):
    import itertools
    return [str(sum(1 for _ in g))+(','+k if k else '') for k,g in itertools.groupby(v)]
def make(t='west',budget=90):
    _,rs,_,F=atlas();r=rs['10'];d=read(HERE/'westdoor.json')
    before=expand(d['inputs'])[:d['localRawConsumed']]+['']*40;pre=pack(before)
    x0,T,w,h=[r[k] for k in ('x','y','width','height')]
    def free(x,y):
        if not all((k//8,j//8) not in F for k in (x-4,x+3) for j in (y-11,y-6,y-1)):return False
        # For WEST planning forbid spike sides of central shaft. Do not
        # introduce the crumble as a universal barrier in the theorem.
        return not (t=='west' and y>-2353 and y-10< -2264 and (3484<=x<=3492 or 3516<=x<=3524))
    pts={(x,y) for x in range(x0+4,x0+w-2,4) for y in range(T-8,T+h+5,4) if free(x,y)}
    R=(3395,3413) if t=='west' else (3579,3599);ends=[k for k in pts if R[0]<=k[0]<=R[1] and k[1]<=T]
    D={p:0 for p in ends};q=ends[:]
    for x,y in q:
        for i in (-4,0,4):
            for j in (-4,0,4):
                p=x+i,y+j
                if p in pts and p not in D:D[p]=D[x,y]+4;q.append(p)
    def price(x,y):
        a=round(x/4)*4;b=round(y/4)*4
        return min(D.get((a+i,b+j),1200)+abs(i)+abs(j) for i in (-4,0,4) for j in (-4,0,4))
    seed=ROOT/'fork1/race_resume/9b.state';st=time.monotonic();tr=0;best=9999
    with subprocess.Popen(['wsl.exe','--exec','env','CELESTE_SIM_MAPS='+wslpath(REPO/'maps'),
                wslpath(EXE),'serve','--state',wslpath(seed)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,text=True,encoding='utf-8') as sim:
        try:
            heads=[([], [3196,3605,-2197,0,-105,'Normal',1,0])];seen=collections.Counter()
            for it in range(48):
                cand=[]
                for s,fr in heads:
                    _,x,y,u,v,sta,das,_=fr;j='K' if s and 'J' in s[-1].split(',') else 'J'
                    words=[['8,L'],['8,R'],['15,L'],['6'],['6,'+j],['8,G,U'],['15,U,G'],['11,L,G,U'],['11,R,G,U']]
                    for dx in ('R','L'):words+= [[f'8,{dx},{j}'],[f'12,{dx},G,{j}'],[f'6,{dx},G,{j}']]
                    if das:
                        words += [[v] for v in ('14,L,U,X','14,R,U,X','14,U,X','10,L,Z','10,R,Z')]
                        words += [['8,U,X','10,R,'+j],['8,U,X','10,L,'+j],['7,L,Z','8,L,'+j],['7,R,Z','8,R,'+j]]
                    for w0 in words:cand.append(s+w0)
                req={'batch':[dict(inputs=pre+s,rows='last',time=True,stop_on_room=False) for s in cand]}
                sim.stdin.write(compact(req)+'\n');sim.stdin.flush();res=json.loads(sim.stdout.readline())['results'];tr+=len(res)
                keep={};wins=[]
                for s,z in zip(cand,res,strict=True):
                    door=next((e for e in z['events'] if e[1:] == ['room','11']),None)
                    if door:
                        wins.append((door[0],s));continue
                    if z['stop']!='done' or z['room']!='10' or z.get('transitioning'):continue
                    f=z['frames'][-1];tm,x,y,u,v,sta,das,g=f
                    if y>T+h+6:continue
                    key=round(x/4),round(y/4),round(u/60),round(v/50),sta,das,s[-1].endswith(('J','K'))
                    h0=price(x,y);best=min(best,h0);val=h0+seen[key]*8+(tm-3196)*.04-das*4
                    if key not in keep or val<keep[key][0]:keep[key]=(val,s,f)
                if wins:
                    f,s=min(wins,key=lambda a:a[0]);v=pack((before+expand(s))[:f-3032]+['']*40)
                    query=dict(inputs=v,rows='last',player=True,stop_on_room=False,time=True)
                    sim.stdin.write(compact(query)+'\n');sim.stdin.flush();ret=json.loads(sim.stdout.readline())
                    need(ret['room']=='11' and not ret['transitioning'] and any(e[1:] == ['entered','11'] for e in ret['events']),'wrong camera receipt')
                    (HERE/('branch10-'+t+'.json')).write_text(json.dumps(dict(source=str(seed.relative_to(ROOT)),
                          inputs=v,frame=ret['frames'][-1],localPaid=ret['time']//170000,events=ret['events'],
                          x=ret['player']['Position'][0]),indent=1)+'\n',encoding='utf-8')
                    print('11 ready',t,ret['frames'][-1],ret['time']//170000,'checked',tr,flush=True);return
                heads=[];zones=collections.Counter()
                for k in sorted(keep,key=lambda a:keep[a][0]):
                    val,s,f=keep[k];zone=round(f[1]/8),round(f[2]/8)
                    if zones[zone]>=4:continue
                    zones[zone]+=1;seen[k]+=1;heads.append((s,f))
                    if len(heads)==64:break
                if it%4==0:print('round',it,'proposals',tr,'relaxed remaining',best,flush=True)
                if not heads or time.monotonic()-st>budget:break
        finally:sim.stdin.close()
    print('not completed',t,tr,best)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('target',choices=('east','west'));p.add_argument('--seconds',type=float,default=90)
    a=p.parse_args();make(a.target,a.seconds)
~~~~~~

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Replay our fork and verify room cuts, prefix and backward-dual certificates."""
import argparse,functools,json,os,sys,tempfile
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from prefix import *
from product import product
from audit import audit
from kernel import emit
from mapaudit import KB,atlas,sh,read,need
from graph import measure
sys.path.insert(0,str(ROOT/'optimality/liftgate'))
from lift import proof as resource, terminal
G=ROOT/'optimality/gateway';D=ROOT/'fork1/race_resume'
def mod(n,p):
    s=spec_from_file_location(n,p);t=module_from_spec(s);s.loader.exec_module(t);return t
def controller_audit():
    # Finite non-ascending impulse after a 6zb dummy. Source references and
    # assumptions in README. The first possible UP lookup remains below s1.
    v=352;steps=[]
    while v>0:
        steps.append(math.ceil(Q(16667,10**6)*v))
        v-=14 if v>=40 else 7
    need(sum(steps)==92 and -1208-24-12-17*6-sum(steps)-18>-1484,'dummy/portal guard')
    # binary32 multiplication and remainder-sum error are <1/20000 px
    # at |vy|<=240, |rem|<=.5. Verify the rounding envelope's margin.
    from gategeom import f32
    err=240*Q(f32(.0166667))-4+Q(1,2**18)
    need(0<err<Q(1,20000) and 2*err<Q(1,1000),'average-climb error allowance')
    snaps=['Player','Actor','Solid','Platform','Level','ZipMover','CrumblePlatform','Spring','TalkComponent','NPC',
           'NPC01_Theo','HeartGem','ForsakenCitySatellite','ScreenWipe','PlayerDeadBody','Cassette',
           'DashBlock','Strawberry','LevelData','ChangeRespawnTrigger']
    return dict(dummyTail=steps,avgErrorBound='1/20000',unitDelta=f32(.0166667),
                originalCS={n:sh(KB/(n+'.cs')) for n in snaps})
def pending_fly(rs):
    # Could StartCassetteFly overwrite a BeforeUpTransition which ran just
    # BEFORE it? Check the pickup -> Frozen scheduling edge, not an arbitrary
    # point sampled from the visible Bezier. A queued SIDE is harmless here.
    a=rs['11z'];es=a['entities'];e=next(e for e in es if e['type']=='cassette');x,y=e['x'],e['y']
    l,h=x-12,x+12;owners=set()
    while True:
        hits=[v for v in es if v['type'] in ('cassetteBlock','zipMover') and
           min([v['x']]+[p[0] for p in v.get('nodes',[])])-4<=h and
           max([v['x']]+[p[0] for p in v.get('nodes',[])])+v['width']+4>=l]
        nxt={v['id'] for v in hits}
        if owners==nxt:break
        owners=nxt
        for v in hits:
            l=min(l,min([v['x']]+[p[0] for p in v.get('nodes',[])])-7)
            h=max(h,max([v['x']]+[p[0] for p in v.get('nodes',[])])+v['width']+7)
    need(len(hits)==1 and hits[0]['type']=='cassetteBlock' and hits[0]['height']==16,'review pickup pusher closure')
    push=16+16+8+15 # actual swept block height, oversized shifts, low/high overlap margins
    ymin=y-8-push-48-18;ymax=y+8+11+push+48+12
    V=[n for n,r in rs.items() if n!='11z' and min(a['x']+a['width'],r['x']+r['width'])>max(a['x'],r['x']) and
       ymin<r['y']+r['height'] and r['y']<=ymax]
    need(not V,'late queued vertical transfer at fly start')
    return dict(pickupXClosure=[l,h],verticalLookupCover=[ymin,ymax],intersectingVerticalDestinations=V,
                extraSource={n:sh(KB.parent/n) for n in ('Celeste/CassetteBlock.cs','Celeste/CassetteBlockManager.cs',
                'Monocle/ComponentList.cs','Monocle/EntityList.cs','Monocle/Coroutine.cs')})
def positive(replay):
    d=read(HERE/'westdoor.json');w=read(HERE/'branch10-west.json')
    from branch import expand,pack
    p=expand(read(D/'9b.plan')['inputs']);q=expand(read(D/'10a.plan')['inputs'])
    east0=pack(p+['']*40);east1=pack(p+['']*40+q+['']*40)
    west0=pack(expand(d['inputs'])[:d['localRawConsumed']]+['']*40)
    cases=[('east0',east0,'10a',3815,-2197,104),('west0',west0,'10',3605,-2197,158),
           ('east1',east1,'11',3710,-2421,330),('west1',w['inputs'],'11',3401,-2421,432)]
    out={};native={}
    if replay:
        from upseam import runs,wslpath
        sim=runs([dict(state=wslpath(D/'9b.state'))]+[dict(inputs=t[1],stop_on_room=False,rows='last',
            player=True,time=True) for t in cases])
        for (name,s,n,x,y,c),r in zip(cases,sim[1:],strict=True):
            p0=r['player']
            need(r['room']==n and r['stop']=='done' and not r['transitioning'] and r['time']==c*170000 and
                 p0['Position']==[x,y] and p0['movementCounter']==[0,0] and
                 p0['Speed']==[0,-105] and p0['Dashes']==1 and p0['Stamina']==110 and
                 [r['frames'][-1][0],'entered',n] in r['events'],'fork native mismatch: '+name)
            if n in ('10','10a'):
                need(p0['currentLiftSpeed'][1]==p0['lastLiftSpeed'][1]==0,'vertical lift canary')
    for name,s,n,x,y,c in cases:out[name]=dict(room=n,x=x,y=y,paidFrom9b=c)
    for n in ('1','2','3','4','3b','5','6','8b','9','9b','10a','11','12','12a','end'):
        p0=next(e['f'] for e in read(D/(n+'.state'))['entities'] if e['type']=='Celeste.Player')
        native[n]=dict(xy=p0['Position'],v=p0['Speed'],currentLift=p0['currentLiftSpeed'],lastLift=p0['lastLiftSpeed'])
    need(native['end']['currentLift']==native['end']['lastLift']==[0,0] and native['9b']['v']==[654,90],
         'static/carry split canaries')
    return dict(controls=out,nativePoses=native,source=sh(D/'9b.state'),westInput=sh(HERE/'westdoor.json'),
                west11Input=sh(HERE/'branch10-west.json'),official=sh(D/'result.json'))
def build(replay):
    m,rs,attrs,F=atlas();old=mod('gatebase',G/'check.py')
    saved=read(G/'certificate.json')
    # Re-check the map, inherited geometry, source and lease inputs directly.
    from mapaudit import verify
    from motion import source_basis
    from gategeom import socket
    geom=socket(rs,F)
    need(verify(m,attrs,F)==saved['geometry'] and source_basis()==saved['source'] and
         json.loads(json.dumps(geom))==saved['socket'],'gateway evidence changed')
    lease=resource(rs,F);ter=terminal()
    ar,roof0,side,plates,details=build_map(rs,F,geom);tighten_rates(ar,rs);d=measure(ar)
    pe=price(ar,rs,roof0);A=d['roomEdges'];rsort=ar.rooms
    P,reachP,clean,cuts,inc=product(ar,rs,F)
    proofCuts=[(s,sorted(reachP(s))) for s in cuts]
    singular=[s[0] for s in cuts if len(s)==1]
    for i,n in enumerate(singular):
        need(all(later not in {p for p,g in reachP([n])} for later in singular[i+1:]),
             'ordered cut not actually ordered')
    cutedges=[(n,nn) for n in rsort for nn in A[n] if
              'end' not in reach({**A,n:[v for v in A[n] if v!=nn]})]
    cr=controller_audit();cr['pendingFly']=pending_fly(rs)
    need(d['firstDiscoveries']>=19 and len(singular)>=14 and ['10','10a'] in cuts,'lost key barriers')
    # The candidate arriving in the upper 9b socket has spent a controlled
    # ascent in a cluster with horizontally moving solids only.
    C={'9','9b','9c'};S=reach(A,('10','10a'))
    inC=[(n,nn,k,y) for n in sorted(S-C) for nn,k,y in ar.portals(n,ar.lo(n)) if nn in C]
    need(len(inC)==1 and inC[0][:3]==('8b','9','U') and inC[0][3]>=-2018,'unsecured 9b intake')
    need(all(e['nodes'][0][1]==e['y'] for n in C for e in rs[n]['entities'] if e['type']=='zipMover') and
         all(not any(e['type']=='fallingBlock' for e in rs[n]['entities']) and ar.rules[n]['trackY']==0 for n in C),
         'new vertical moving source')
    merged=[]
    for l,h in sorted(sum([ar.rules[n]['liftBands'] for n in C],[])):
        if merged and l<=merged[-1][1]:merged[-1][1]=max(merged[-1][1],h)
        else:merged.append([l,h])
    need(all(rs[n]['y']+rs[n]['height']-6>=-2018 for n in C),'price an extra camera lift')
    need(storeH(-2018,merged)-storeH(Q(-4373,2),merged)==Q(105,2),'9b climb threshold changed')
    # One can also use the actual pre-11 integer phase: the nonintegral part
    # of intro jump is out-of-control and restores its integral start. No
    # visiting cassette fly before first 11; normal real heart never writes XY.
    need('11z' not in reach(A,['11']),'do not assert integer phase')
    receipts={}
    for group in [[u] for u in singular if u!='1']+[['10','10a']]:
        prior=reach(A,group);edges=[]
        for n in sorted(prior):
            for nn,k,v in ar.portals(n,ar.lo(n)):
                if nn not in group:continue
                row=dict(source=n,dest=nn,mode=k)
                if k=='U' and roof0[n]['ok']:
                    rr=rs[nn]
                    op=sorted(x for l,h in roof0[n]['upFloorXRanges'] for x in range(l,h+1)
                              if rr['x']<=x<rr['x']+rr['width'])
                    need(bool(op),'missing actual x range')
                    lo=roof0[n]['minUpFoot'];b=rr['y']+rr['height']
                    if nn=='end':lo=max(lo,geom['worstFootBeforeUP'])
                    row.update(floorX=groups(op),readyFloorY=[min(lo,b-5),b-5],
                               integerProvedBeforeThisFirstGate=('11z' not in prior))
                edges.append(row)
        receipts['/'.join(group)]=edges
    B,ix,E,count=audit(rs,ar.rules,roof0,side,d)
    nodes,_,actual,_=ar.graph()
    need(count==d['heightEdges'] and set(E)=={(ix[nodes[i]],ix[nodes[j]],c) for i,t in enumerate(actual)
          for j,c in t},'independent Bellman relation differs')
    startF=ar.arrival('4',pe[-1]['targetReadyFloorAtLeast']);p0=ix['4',startF];p1=ix['end',ar.lo('end')]
    mid=B[p0][-1];pre=sum(r['prefixPart'] for r in pe);tail=ter['arbitraryOldAttack']['lower']
    need(pre==213 and B[p1][-1]==0 and tail==13,'joint certificate changed')
    ledger=pre+mid+tail
    cr.update(openingCluster=sorted(reach(A,['4'])),forkCluster=sorted(C),forkCastInlets=inC,
              verticalLeaseHGainStrictlyGreaterTwice=105,earlyClusterFreeBands=merged)
    code=emit(ledger,B,E,p0,p1,proofCuts,P,rsort,old,d['roomPotential'])
    report=dict(gatewayBasis=sh(G/'certificate.json'),source=cr,terminalLease=lease,terminal=ter,
      startPrefixPrices=pe,roof=roof0,conditionedRoof=clean,sourceBeforeH=details,
      allowedSideFeet={n+'>'+v:groups(g) for (n,v),g in side.items()},
      priceRules=ar.rules,priceDualBlocks=B,priceDualArcs=E,originalStatesChecked=len(nodes),originalEdgesChecked=count,
      rooms=rsort,projection=A,projectionPrice=d['roomPotential'],minimumDoorCount=d['firstDiscoveries'],
      twoStateAdj={n+str(g):v for (n,g),v in P.items()},cutShores=proofCuts,mustInOrder=singular,
      singleMandatoryEdges=cutedges,firstFrontiers=receipts,
      transferWitnesses=positive(replay),coarseToFirstEnd=d['firstEndLower'],
      pre=pre,mid=mid,tail=tail,globalLower=ledger,practiceOrRecordingAdvanced=False)
    return json.loads(json.dumps(report)),code
def run(write=False,replay=True):
    d,l=build(replay);backend=mod('leancheck',ROOT/'optimality/endvalue/check.py')
    dest=HERE/'certificate.json';src=HERE/'LandmarkCuts.lean'
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        n=Path(t)/'LandmarkCuts.lean';n.write_text(l,encoding='utf-8')
        print(backend.lean([n],dict(os.environ,PYTHONUTF8='1')),end='')
    if write:
        dest.write_text(json.dumps(d,indent=1)+'\n',encoding='utf-8');src.write_text(l,encoding='utf-8')
    need(read(dest)==d and src.read_text(encoding='utf-8')==l,'saved receipt drift')
    print('mandatory',d['mustInOrder'],'real doors >=',d['minimumDoorCount'])
    print('weighted',d['pre'],d['mid'],d['tail'],'global',d['globalLower'],
          'height edges',d['originalEdgesChecked'],'cuts',len(d['cutShores']))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--no-replay',action='store_true')
    a=p.parse_args();run(a.write,not a.no_replay)
~~~~~~

<a id="src-kernel-py"></a>
## kernel.py

[回到本节](README.md)

~~~~~~python
"""Emit a small, standalone kernel check of cut invariance and paid paths."""
def emit(ledger,B,E,p0,p1,cuts,P,rooms,old,roomPot):
    source=old.lean_src(B,E,p0,p1,0).split('-- Checked induction')[0].replace('namespace Gateway','namespace Landmarks')
    def ix(v):return rooms.index(v[0])*2+v[1]
    n=2*len(rooms)
    rows=','.join('['+','.join(str(ix((m,g))) for m,g,c in P[(r,i)])+']' for r in rooms for i in (0,1))
    mask=lambda vs:sum(1<<ix(z) for z in vs)
    data=[(mask([(q,i) for q in s for i in (0,1)]),mask(shore)) for s,shore in cuts if not ('1' in s or 'end' in s)]
    arr=','.join('('+str(b)+','+str(g)+')' for b,g in data)
    dt=','.join(str(roomPot[n]) for n in rooms for g in (0,1))
    tariff=','.join('['+','.join('('+str(ix((m,h)))+','+str(int(c>0))+')' for m,h,c in P[(n,g)])+']'
                    for n in rooms for g in (0,1))
    return source+f'''
abbrev R := Fin {n}
abbrev C := Fin {len(data)}
def links : Array (List R) := #[{rows}]
def fences : Array (Nat × Nat) := #[{arr}]
def next (v : R) := links[v.val]'(by decide +revert)
def getC (c : C) := fences[c.val]'(by decide +revert)
def banned (c : C) (v : R) := (getC c).1.testBit v.val
def bank (c : C) (v : R) := (getC c).2.testBit v.val
def origin : R := {ix(('1',1))}
def e0 : R := {ix(('end',0))}
def e1 : R := {ix(('end',1))}
def doorValues : Array Nat := #[{dt}]
def transitions : Array (List (R × Nat)) := #[{tariff}]
def rank (v : R) := doorValues[v.val]'(by decide +revert)
def offers (v : R) := transitions[v.val]'(by decide +revert)
theorem jumpTest : ∀ v : R, (offers v).all (fun e => decide (rank e.1 ≤ rank v + e.2)) = true := by decide
inductive Travel : R → Nat → Prop where
  | start : Travel origin 0
  | move {{v w q c}} : Travel v q → (w,c) ∈ offers v → Travel w (q+c)
theorem rankBound {{v q}} (z : Travel v q) : rank v ≤ q := by
  induction z with
  | start => decide
  | @move v w q c _ mem ih =>
    have h := List.all_eq_true.mp (jumpTest v) (w,c) mem
    have k : rank w ≤ rank v + c := by simpa using h
    omega
theorem nineteen {{v q}} (z : Travel v q) (done : v=e0 ∨ v=e1) : 19≤q := by
  have a := rankBound z
  have b : rank e0 = 19 ∧ rank e1 = 19 := by decide
  rcases done with f|f <;> subst v <;> omega
def closed (c : C) (v : R) : Bool :=
  if bank c v then (next v).all (fun w => banned c w || bank c w) else true
theorem allClosed : ∀ c v, closed c v = true := by decide
theorem cutEnds : ∀ c, bank c origin = true ∧ bank c e0 = false ∧ bank c e1 = false := by decide
inductive Avoid (c : C) : R → Prop where
  | init : Avoid c origin
  | move {{v w}} : Avoid c v → w ∈ next v → banned c w = false → Avoid c w
theorem enclosed {{c v}} (p : Avoid c v) : bank c v = true := by
  induction p with
  | init => exact (cutEnds _).1
  | @move v w _ m free ih =>
    have h := allClosed c v
    simp [closed, ih] at h
    have z := h w m
    simpa [free] using z
theorem mustVisit (c : C) : ¬Avoid c e0 ∧ ¬Avoid c e1 := by
  constructor
  · intro p
    have h := enclosed p
    rw [(cutEnds c).2.1] at h
    contradiction
  · intro p
    have h := enclosed p
    rw [(cutEnds c).2.2] at h
    contradiction
-- Engine-to-integer hypotheses: u units per pixel, eps outward error.
-- Includes a lost positive remainder on a collision/corner correction.
theorem climbAccounting (u eps r s z : Int) (u0 : u>0) (e0' : eps≥0)
    (rr : 2*s≥ -u) (cases_ :
      z≥ -3*u ∨ (z≥ -4*u ∧ min s 0 ≥ min r 0-eps) ∨
      (z≥ -5*u ∧ 2*r≤ -u+2*eps ∧ s≥0)) :
    z + 2*min s 0 - 2*min r 0 ≥ -4*u-2*eps := by omega
theorem price1 (n : Nat) (h : 275*1000 ≤ 2*4001*n) : 35≤n := by omega
theorem price2 (n : Nat) (h : 259*1000 ≤ 2*4001*n) : 33≤n := by omega
theorem price3 (n : Nat) (h : 319*1000 ≤ 2*4001*n) : 40≤n := by omega
theorem expired (n : Nat) (h : 135 < 12*n) : 11<n := by omega
def foot (n : Nat) : Int := match n with
  | 0 => -3033
  | i+1 => if i<11 then min (foot i) (max (-3049) (foot i-1))-3
           else min (foot i) (max (-3050) (foot i-7))-5
theorem notAtHill : ∀ i : Fin 13, -3080 < foot i.val := by decide
theorem chapter {{packed pre mid tail actual : Nat}} (path : Path start last packed)
    (first : 213≤pre) (impl : packed≤mid) (hill : 13≤tail) (pay : pre+mid+tail≤actual) :
    {ledger}≤actual := by
  have m := firstDoor path
  omega
end Landmarks
#print axioms Landmarks.mustVisit
#print axioms Landmarks.chapter
#print axioms Landmarks.nineteen
#print axioms Landmarks.climbAccounting
#print axioms Landmarks.notAtHill
'''
~~~~~~

<a id="src-prefix-py"></a>
## prefix.py

[回到本节](README.md)

~~~~~~python
"""A room-average vertical bound, conditional on a proven compulsory cut."""
from fractions import Fraction as Q
import math
from roofs import *
def storeH(y,intervals):
    return y-sum(max(0,min(y,b)-a) for a,b in intervals)
def price(ar,rs,roofs):
    A=ar.room_graph();data=[];arrivals={'1':144}
    for n,nn in (('1','2'),('2','3'),('3','4')):
        before=reach(A,[nn]);R=rs[n];s=roofs[n]
        need(before==set(('1','2','3')[:len(data)+1]),'unexpected first-visit set')
        need(all(e['type'] not in ('zipMover','fallingBlock','cassetteBlock','birdForsakenCityGem','cassette','npc')
                 for r in before for e in rs[r]['entities']),'moving lift or alternative script in prefix')
        need(s['ok'] and s['targets']==[nn],'not a unique certified up')
        ts=[]
        for e in R['entities']:
            y=e['y']
            if e['type']=='jumpThru':ts.append((y-3,y+18))
            if e['type']=='spring':ts.append((y-9,y+13))
        bands=[]
        for l,h in sorted(ts):
            if bands and l<=bands[-1][1]:bands[-1][1]=max(bands[-1][1],h)
            else:bands.append([l,h])
        # Before this first crossing, the last arrival is from its compulsory
        # predecessor OR a fresh spawn. Even allow the most favourable spawn.
        init=min(arrivals[n],min(y for _,y in R['spawns']))
        require=storeH(init-1,bands)-storeH(R['y']+Q(11,2),bands)
        k=math.ceil(require/Q(4001,1000))
        b=rs[nn]['y']+rs[nn]['height'];lo=min(s['minUpFoot'],b-5)
        arrivals[nn]=lo
        data.append(dict(source=n,target=nn,startFootAtLeast=init,halfHeightGain=int(2*require),
                         bands=bands,bodyAtLeast=k,paidBody=max(0,k-2),interior=37,
                         prefixPart=max(0,k-2)+37,targetReadyFloorAtLeast=lo))
    return data
~~~~~~

<a id="src-product-py"></a>
## product.py

[回到本节](README.md)

~~~~~~python
"""Do not sell a dirty ceiling entry to a film that used a clean prior door."""
from roofs import *
def product(base,rs,F):
    zs=zipped(rs);cert={};fees={};allin={}
    for n in rs:
        inc=inlet_floor(base,rs,n);allin[n]=inc
        for p,k,q in inc:fees[p,n,k]=q
        cert[n]=roof(base,rs,F,n,zs[n],inlets=[v for v in inc if v[2]>=rs[n]['y']+6])
    A={};start=('1',1)
    for n in rs:
        eligible=cert[n]['ok']
        for good in (0,1):
            src=n,good;E=set()
            for nn,k,q in base.portals(n,base.lo(n)):
                if k=='U' and good and eligible and nn not in cert[n]['targets']:continue
                v=fees[n,nn,k];T=rs[nn]['y']
                if k=='U' and good and eligible:
                    # No source mover can hit the sensed top band. The true
                    # camera target cannot rise past min(pos,destination-5).
                    v=max(v,min(cert[n]['minUpFoot'],T+rs[nn]['height']-6))
                E.add((nn,int(v>=T+6),37))
            # Reload is allowed at zero price in this cover. Declaring one
            # good is valid only if ALL its original spawn points are deep.
            ok=all(y>=rs[n]['y']+6 for _,y in rs[n]['spawns'])
            E.add((n,int(ok),0));E.add(('1',1,0))
            A[src]=sorted(E)
    def reachP(block):
        block=set(block);seen={start} if '1' not in block else set();todo=list(seen)
        for v in todo:
            for n,g,c in A[v]:
                w=n,g
                if n not in block and w not in seen:seen.add(w);todo.append(w)
        return seen
    def stop(block):return not any(n=='end' for n,g in reachP(block))
    singles={n for n in rs if stop([n])};cand=sorted(set(rs)-singles)
    twos=set(p for p in itertools.combinations(cand,2) if stop(p))
    threes=[p for p in itertools.combinations(cand,3) if not any(q in twos for q in itertools.combinations(p,2)) and stop(p)]
    order=sorted(singles,key=lambda n:len(reachP([n])))
    cuts=[[s] for s in order]+[list(t) for t in sorted(twos)]+[list(t) for t in threes]
    return A,reachP,cert,cuts,allin
~~~~~~

<a id="src-roofs-py"></a>
## roofs.py

[回到本节](README.md)

~~~~~~python
"""Inductive roof socket certificates. Failed screens KEEP the original edges."""
import collections,json,math,subprocess
from fractions import Fraction
from sweep import *
from mapaudit import KB
def zipped(rs):
    src=ROOT/'optimality/gateway/zipaudit.ps1'
    z=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(src)],capture_output=True,
                                text=True,check=True,timeout=20).stdout)
    def span(a,b):
        if a==b:return 0
        seq=[]
        for r,s,t in ((2.,a,b),(.5,b,a)):
            for q in z:
                if q['s']!=r:continue
                v=Fraction(s)+(t-s)*Fraction(q['e'])
                seq.append((math.ceil(v-Fraction(33,64)),math.floor(v+Fraction(33,64))))
            seq += [seq[-1]]*3
        seq+=seq[:3]
        return max(max(H-l,h-L) for i,(l,h) in enumerate(seq) for L,H in seq[i:i+3])
    return {n:max([0]+[span(e['y'],e['nodes'][0][1]) for e in a['entities'] if e['type']=='zipMover'])
            for n,a in rs.items()}
def inlet_floor(ar,rs,n):
    """Target of a successful camera transfer is always in the destination.
    A late solid move can separate the body from the lookup. Widen accordingly.
    These prices are ONLY for deciding whether to apply the close roof lemma."""
    T=rs[n]['y'];low=[]
    for p,a in rs.items():
        if p==n:continue
        for nn,k,_ in ar.portals(p,ar.lo(p)):
            if nn!=n:continue
            if k=='D':q=T+12 # enforced by final dirPad
            else:
                if k=='U':q=max(ar.ray(p,ar.lo(p)),T+15)
                else:q=max(a['y']+6,T+3)
                # All actual post-query displacements are from late solids
                # (springs are checked by the player BEFORE the query).
                tops=[min([e['y']]+[pt[1] for pt in e.get('nodes',[])])-12 for e in a['entities']
                      if e['type'] in ('zipMover','fallingBlock')]
                if p in ('11','11z'):q=T
                else:q=min(q,*tops) if tops else q
                q=max(T,min(q,T+rs[n]['height']-6))
            low.append([p,k,q])
    return low
def roof(ar,rs,F,n,zipbound,inlets=None,seedCols=()):
    """Output floor Xs at a possibly successful UP only after the survivor
    invariant is closed for all stances. May deliberately include clamp columns.
    seedCols: allowed embedded admissions at top..top+6 (proven separately)."""
    if n in ('11','11z','6zb','end'):return dict(ok=False,why='opaque or terminal')
    a=rs[n];x,T,w,h=[a[k] for k in ('x','y','width','height')]
    es=a['entities'];inc=inlet_floor(ar,rs,n) if inlets is None else inlets
    if any(q<T+3 for p,k,q in inc):return dict(ok=False,why='high initial foot')
    if any(q<T+6 for p,k,q in inc) and not seedCols:return dict(ok=False,why='possible embedded admission',inlets=inc)
    if min(y for _,y in a['spawns'])<T+6:return dict(ok=False,why='spawn at roof')
    # Main ordinary rising integration <=6 (normal vy>=-352); a +2 grab enters Climb with vy>=0,
    # a horizontal dash nudge uses vy==0. These cannot add to a full rising
    # integration; the upward ceiling correction replaces its blocked pixel.
    U=6+zipbound
    anchors=[]
    for e in es:
        t=e['type'];y=e['y']
        if t=='jumpThru':anchors.append(y-2)
        if t in ('fallingBlock','zipMover'):anchors.append(min([y]+[v[1] for v in e.get('nodes',[])])-12)
        if t=='spring':
            dz=max([0]+[abs(z['nodes'][0][1]-z['y']) for z in es if z['type']=='zipMover'])
            anchors.append(y-dz-12)
    # Include ALL solid pushes with a vertical component, not just an upwards
    # case. A later anchor would then reset the same estimate.
    if anchors and min(anchors)-U<=T+6:return dict(ok=False,why='interacting roof mechanism')
    y0=T+3-U-2;y1=T+6+U+1
    def sealed(k):
        return all((xx//8,yy//8) in F for xx in range(k-8,k+8) for yy in range(y0,y1+1))
    closed=[sealed(k) for k in (x,x+w)]
    # In the thin belt, allow free motion along any chain of free bottom
    # strips, including corner jumps of five columns and up to two rows.
    # Even an embedded previous frame must make a collision-checked first
    # displacement to rise: it can enter this graph from ANY deep free cell.
    # At either outer limit the omitted exterior may re-enter at any height.
    lo=x-16;hi=x+w+16
    def air(i,j):
        # Grid.Collide(Hitbox.Bounds) truncates toward zero. In room 1
        # we only use the foothold's core (one pixel margin on each side)
        # and also permit the adjacent row to cover a sign/stance change.
        if n=='1':
            return any(all((c//8,k//8) not in F for c in range(i-3,i+3)) for k in (j-1,j,j+1))
        return all((c//8,j//8) not in F for c in range(i-4,i+4))
    pts={(i,j) for i in range(lo,hi+1) for j in range(y0,y1+1) if air(i,j)}
    reached={(i,j) for i,j in pts if j>=T-1 and x-6<=i<=x+w+6}
    todo=list(reached);outer=set()
    for i,j in todo:
        # A direct checked nudge can skip over the artificial outer boundary.
        side=-1 if i<lo+6 else 1 if i>hi-6 else 0
        if side and side not in outer:
            outer.add(side)
            extra=[p for p in pts if (p[0]<lo+6 if side<0 else p[0]>hi-6) and p not in reached]
            todo.extend(extra);reached.update(extra)
        for u in range(i-5,i+6):
            for v in range(j-2,j+3):
                z=u,v
                if z in pts and z not in reached:todo.append(z);reached.add(z)
    # Only a reachable outside path can be freshly clamped. An admission
    # ghost (when explicitly supplied) is still kept. The row can be off
    # by one at a rounding/stance change; don't use such a tie as a barrier.
    exceptions=set(seedCols)
    if not closed[0] and any(i<=x+4 for i,j in reached):exceptions.add(x+4)
    if not closed[1] and any(i>=x+w-4 for i,j in reached):exceptions.add(x+w-4)
    # All columns near the top for the induction, including both sides of a
    # fractional rounding boundary. At query the final centre is within room.
    def options(j):
        # At an actual UP all source rooms have F-h<0 (including room 1);
        # final native grid bottom pixel is ceil(F)-1, and X-4>=0.
        return {i for i in range(x+4,x+w-3) if ((i,j-1) in reached or (n=='1' and (i,j-2) in reached))
                and all((c//8,(j-1)//8) not in F for c in range(i-4,i+4))}|exceptions
    # j=ceil(F) at negative Y (and for room 1, F-h<=0 here).
    # Since T+5.5 is strict for standing, T+6 is the last possible row.
    columns=set().union(*(options(j) for j in range(T+3-U,T+7)))
    # Prove any F<T+3 results in a successful UP: all possible floor points
    # of the centre-minus-12 sample must belong to some non-dummy rectangle.
    def owners(c,ty):
        return {s for s,b in rs.items() if b['x']<=c<b['x']+b['width'] and b['y']<=ty<b['y']+b['height']}
    targets=set()
    for j in range(T+3-U,T+7):
        for c in options(j):
            for ty in range(math.floor(j-1-5.5-12),min(T-12,j-3-12)+1):
                who=owners(c,ty)
                # An empty lookup for an optional above-trigger candidate is
                # harmless only if we know it cannot break the survivor bound.
                if not who and j<=T+3:
                    return dict(ok=False,why='unguarded high column',bad=[c,j,ty],closed=closed)
                targets|={s for s in who if s!=n}
    need(len(targets)>0 or not columns,'no up target')
    return dict(ok=True,rise=U,survivingFootAtLeast=T+3,nearBand=[y0,y1],edgeCurtains=closed,
                admittedExtra=sorted(exceptions),upFloorXRanges=groups(columns),targets=sorted(targets),
                minUpFoot=T+3-U,inlets=inc,anchorFloor=min(anchors,default=None))

def build_map(rs,F,geo):
    base,side,rows,detail=make_arena(rs,F,geo);zs=zipped(rs)
    cert={n:roof(base,rs,F,n,zs[n]) for n in rs}
    class Gates(type(base)):
        def portals(self,n,f):
            for nn,k,v in super().portals(n,f):
                b=rs[nn];t=b['y'];r=cert[n]
                if k=='U' and r['ok']:
                    if nn not in r['targets']:continue
                    v=max(v,min(r['minUpFoot'],t+b['height']-6))
                # The query fixes the next room, not a snapshot of the body.
                # A solid can still push after Player.EnforceBounds. Widen the
                # receiving Y by any source mover's most optimistic high anchor.
                if k=='D':v=t+12  # guaranteed by completed camera target
                elif n in ('11','11z'):v=t
                else:
                    high=[min([e['y']]+[z[1] for z in e.get('nodes',[])])-12 for e in rs[n]['entities']
                          if e['type'] in ('fallingBlock','zipMover')]
                    if high:v=min(v,min(high))
                    v=max(t,v)
                yield nn,k,v
    ar=Gates(rs);ar.rules=base.rules
    return ar,cert,side,rows,detail

def tighten_rates(ar,rs):
    # Lower the *upward* signed travel only; horizontal velocity is never
    # capped. Nonordinary source rooms are kept opaque, except room 1 whose
    # intro cannot carry a free player out of the room.
    zs=zipped(rs)
    for n,r in rs.items():
        q=ar.rules[n]
        if n=='1':q['relaxedScript']=False
        if q['relaxedScript']:continue
        body=5 if n in ('12','12z','12a','end') else 6
        q['body']=body;q['budget']=body+zs[n]
        bands=q['liftBands']+[[e['y']-2,e['y']+18] for e in r['entities'] if e['type']=='jumpThru']
        out=[]
        for l,h in sorted(bands):
            if out and l<=out[-1][1]:out[-1][1]=max(h,out[-1][1])
            else:out.append([l,h])
        q['liftBands']=out
    return ar
~~~~~~

<a id="src-sweep-py"></a>
## sweep.py

[回到本节](README.md)

~~~~~~python
"""First-discovery landmarks, not locations merely visited by our record."""
import bisect,collections,itertools,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'optimality/gateway'))
from mapaudit import need
from graph import Arena
from gategeom import scoped_arena
def groups(xs):
    out=[]
    for x in sorted(set(xs)):
        if out and x==out[-1][1]+1:out[-1][1]=x
        else:out.append([x,x])
    return out
def prepare(rs,F,base,side12=True):
    allowed={};rows={};detail={}
    for n,a in rs.items():
        ax,ay,w,h=[a[k] for k in ('x','y','width','height')];ar=ax+w;bot=ay+h
        movers=[e for e in a['entities'] if e['type'] in ('zipMover','fallingBlock')]
        zipdx=max([0]+[abs(e['x']-e['nodes'][0][0]) for e in movers if e['type']=='zipMover'])
        left=[ax];right=[ar]
        for e in movers:
            xs=[e['x']]+[p[0] for p in e.get('nodes',[])]
            left.append(min(xs)-12);right.append(max(xs)+e['width']+12)
        prelo=min(left)-zipdx-6;prehi=max(right)+zipdx+6
        # After the last arbitrarily long swept MoveH: up/down side-corner
        # at most 4, main vertical collision or correction <=10 up / 5 down.
        # Floor springs post-movement are the only upward positional impact
        # here. Intentionally budget all of them, and extra endpoint pixels.
        up=15+18*sum(e['type']=='spring' for e in a['entities']);down=11
        detail[n]=dict(preHorizontal=[prelo,prehi],riseAfterMain=up,fallAfterMain=down)
        for nn,b in rs.items():
            bx,by,bw,bh=[b[k] for k in ('x','y','width','height')]
            if n==nn or min(bot,by+bh)<=max(ay,by):continue
            fs=range(max(ay,by),min(bot,by+bh+8)+1)
            if side12 and (n,nn)==('12z','12a'):
                allowed[n,nn]=[];rows[n,nn]=[];continue
            if base.rules[n]['relaxedScript']:
                allowed[n,nn]=list(fs);rows[n,nn]=[];continue
            # Rects with overlapping Y on this map do not overlap in X.
            need(bx>=ar or bx+bw<=ax,'overlapping play rectangles')
            if bx>=ar:
                target=max(ar-4,bx-8)
                # A blocked main sweep stops at or to the west of T-4;
                # give +1 H corner step and +5 for a later ceiling nudge.
                x0=prehi+8;x1=target-4
            else:
                target=min(ax+3,bx+bw+7)
                # T denotes the tile's LEFT; stop before going west of T+8+4.
                x0=target+4-8;x1=prelo-8-8
            tileCols=range(-(-x0//8),x1//8+1)
            rowmin=(fs.start-down-2)//8;rowmax=(fs.stop+up+1)//8
            wall={j:next((i for i in tileCols if (i,j) in F),None) for j in range(rowmin,rowmax+1)}
            goodrows={j for j,i in wall.items() if i is None}
            ok=[f for f in fs if any(j in goodrows for j in range((f-down-1)//8,(f+up)//8+1))]
            allowed[n,nn]=ok
            rows[n,nn]=[[j,i] for j,i in wall.items() if i is not None]
    return allowed,rows,detail
def make_arena(rs,F,geo):
    orig=scoped_arena(rs,geo)
    # Satellite creates a real map heart in s1. It animates the GEM, not the
    # player; PointBounce changes bounded speed only. The fake-heart dummy
    # coroutine cannot be entered. Room 1's introductory jump restores start.
    for n in ('1','s1'):orig.rules[n]['relaxedScript']=False
    allowed,blocks,detail=prepare(rs,F,orig)
    class StrictSides(type(orig)):
        def ray(self,n,f):
            if n=='6zb':return rs[n]['y']-24-12-(17*6+92)
            return super().ray(n,f)
        def portals(self,n,f):
            a=rs[n];q=self.ray(n,f)
            for nn,k,v in super().portals(n,f):
                if k!='S':yield nn,k,v;continue
                ok=allowed[n,nn];i=bisect.bisect_left(ok,q)
                if i<len(ok):yield nn,k,min(ok[i],rs[nn]['y']+rs[nn]['height']-2)
    ar=StrictSides(rs);ar.rules=orig.rules
    return ar,allowed,blocks,detail
def reach(A,deny=(),start='1'):
    blocked=set(deny);seen={start}-blocked;todo=list(seen)
    for r in todo:
        for v in A[r]:
            if v not in blocked and v not in seen:seen.add(v);todo.append(v)
    return seen
def cutsets(A,end='end'):
    single={r for r in A if end not in reach(A,[r])}
    cand=sorted(set(A)-single);old=[]
    for k in (2,3):
        for es in itertools.combinations(cand,k):
            if k==3 and any(tuple(q) in es2 for q in itertools.combinations(es,2)):continue
            if end not in reach(A,es):old.append(es)
        if k==2:es2=set(old)
    order=sorted(single,key=lambda n:len(reach(A,[n])))
    return order,old
~~~~~~

<a id="src-westdoor-py"></a>
## westdoor.py

[回到本节](README.md)

~~~~~~python
"""A positive control only: find an ordinary way into 10 from our recorded 9b.
Never used in the exclusion proof. Public offline C# serve; no synthetic seed."""
import argparse,collections,heapq,json,os,subprocess,sys,time
from pathlib import Path
from sweep import ROOT,HERE
sys.path.insert(0,str(ROOT/'optimality/upseam'))
from upseam import EXE,REPO,compact,need,wslpath,read
from mapaudit import atlas
def find(limit=85):
    _,rs,_,F=atlas();r=rs['9b'];p=ROOT/'fork1/race_resume/9b.state'
    def safe(x,y):
        return all((c//8,d//8) not in F for c in (x-4,x+3) for d in range(y-10,y,4))
    pts={(x,y) for x in range(3564,3877,4) for y in range(-2200,-1999,4) if safe(x,y)}
    start=[k for k in pts if k[1]<=-2192 and 3578<=k[0]<=3612];D={k:0 for k in start};todo=start[:]
    for x,y in todo:
        for dx,dy in ((0,-4),(0,4),(-4,0),(4,0),(-4,-4),(4,-4),(-4,4),(4,4)):
            k=x+dx,y+dy
            if k in pts and k not in D:D[k]=D[x,y]+4;todo.append(k)
    def price(x,y):
        xx=round(x/4)*4;yy=round(y/4)*4
        return D.get((xx,yy),min((D.get((xx+i,yy+j),999)+abs(i)+abs(j) for i in (-4,0,4) for j in (-4,0,4)),default=999))
    st=time.monotonic();bn=0;best=999
    with subprocess.Popen(['wsl.exe','--exec','env','CELESTE_SIM_MAPS='+wslpath(REPO/'maps'),wslpath(EXE),
        'serve','--state',wslpath(p)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,
        text=True,encoding='utf-8') as sim:
        try:
            heads=[([], [3032,3564,-2044,654,90,'Normal',1,0])];seen=collections.Counter()
            for rnd in range(36):
                cand=[]
                for s,fr in heads:
                    x,y,u,v,sta,d=fr[1:7];j='J' if not s or 'J' not in s[-1].split(',') else 'K'
                    words=[['8,R'],['8,L'],['7'],['14,L'],['14,R'],['7,'+j],
                           ['8,L,'+j],['8,R,'+j],['12,R,G,'+j],['12,L,G,'+j],
                           ['8,R,G,U'],['8,L,G,U'],['5,G,'+j],['12,G,U']]
                    if d:
                        words+= [['14,U,X'],['14,L,U,X'],['14,R,U,X'],['14,L,X'],['10,U,Z'],
                                ['7,U,X','9,L,'+j],['7,U,X','9,R,'+j],['10,L,Z','9,L,'+j]]
                    for w in words:cand.append(s+w)
                data={'batch':[dict(inputs=s,rows='last',stop_on_room=True) for s in cand]}
                sim.stdin.write(compact(data)+'\n');sim.stdin.flush()
                rr=json.loads(sim.stdout.readline())['results'];bn+=len(rr);keep={}
                for s,z in zip(cand,rr,strict=True):
                    if z['stop']=='room' and z['detail']=='10':
                        raw=sum(int(k.split(',')[0]) for k in s);z0=z['frames'][-1]
                        out=dict(source='fork1/race_resume/9b.state',inputs=s,frame=z0,earlyStop='first room',
                                 localRawConsumed=z0[0]-3032,attemptedRaw=raw,events=z['events'])
                        (HERE/'westdoor.json').write_text(json.dumps(out,indent=1)+'\n',encoding='utf-8')
                        print('witness',z0,bn,flush=True);return
                    if z['stop']!='done':continue
                    f=z['frames'][-1];x,y,u,v,sta,d,g=f[1:]
                    if not(3562<=x<=3760 and y< -2003):continue
                    key=(round(x/3),round(y/3),round(u/60),round(v/45),sta,d,s[-1].split(',')[-1] in ('J','K'))
                    h=price(x,y);best=min(best,h)
                    val=h+max(0,(f[0]-3032)*.025)-d*3+seen[key]*8
                    if key not in keep or val<keep[key][0]:keep[key]=(val,s,f)
                order=sorted(keep,key=lambda k:keep[k][0]);counts=collections.Counter();heads=[]
                for k in order:
                    v,s,f=keep[k];xy=(round(f[1]/7),round(f[2]/7))
                    if counts[xy]>=4:continue
                    counts[xy]+=1;heads.append((s,f));seen[k]+=1
                    if len(heads)>=56:break
                if rnd%3==0:print('round',rnd,'trials',bn,'closest relaxed distance',best,flush=True)
                if not heads or time.monotonic()-st>=limit:break
        finally:
            sim.stdin.close()
    print('no witness in this bounded run',bn,best)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--seconds',type=float,default=85);find(ap.parse_args().seconds)
~~~~~~
