# passage · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Passage.lean](Passage.lean)

- [check.py](#src-check-py)
- [films.py](#src-films-py)
- [price_passage.py](#src-price-passage-py)
- [probe.py](#src-probe-py)
- [reach.cpp](#src-reach-cpp)
- [spawn.py](#src-spawn-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Short audit.  For state expansion rerun price_passage.py (see README)."""
import argparse,json,tempfile,subprocess,heapq
from fractions import Fraction as F
from pathlib import Path
from price_passage import HOME,ROOT,P,SOURCE,FLAGS,compile_binary,coverage,inspect,items,literal,read,need,sha,wslpath
from films import replay,RACE
from testmotion import f32
from spawn import run as reload_price
from value import validate_geometry
KB=ROOT.parents[1]/'local/kb_views/<local-view>/reference/celeste-source'
MAP=ROOT/'game/map/Celeste_1-ForsakenCity_A.json'
def actor_grid(room):
    q=read(RACE/(room+'.state'))['solids'];ox,oy=q['origin']
    need(q['cellWidth']==q['cellHeight']==8,'geometry units')
    def tile(x,y):
        j=(y-oy)//8;i=(x-ox)//8
        need(0<=j<len(q['rows']) and 0<=i<len(q['rows'][j]),(room,x,y,'outside original rows'))
        return int(q['rows'][j][i])
    return tile
def geometry():
    validate_geometry()
    end=actor_grid('end');tube=actor_grid('12a')
    m={r['name']:r for r in read(MAP)['rooms']}
    d=m['end'];b=m['12a']
    need([d[k] for k in ('x','y','width','height')]==[3840,-3208,320,180],'limits')
    need({a['type']for a in d['entities']}=={'memorial','jumpThru','bonfire','memorialTextController'}
         and [(a['x'],a['y'],a['width'])for a in d['entities'] if a['type']=='jumpThru']==[(3888,-3048,24)],'slat')
    need({a['type']for a in d['triggers']}=={'eventTrigger','goldenBerryCollectTrigger'} and
         [(t['x'],t['y'],t['width'],t['height'],t['attrs']['event']) for t in d['triggers']if t['type']=='eventTrigger']
         ==[(4080,-3088,64,32,'end_city')],'goal')
    need(b['y']==-3024 and min(q['y'] for a in b['entities'] for q in [a]+[{'y':y}for _,y in a.get('nodes',[])])>=-2992,'unexpected item')
    need(all(q['type']not in ('cassette','eventTrigger') for name in ('11','12','12z','12a')for q in m[name]['entities']+m[name]['triggers']),'special movement')
    def col(x):
        return next(h for k,h in [(3856,-8),(3888,0),(3912,90),(3960,0),(3968,-8),
                                   (3976,-16),(4024,-32),(4048,-24),(4064,-16),(4200,-8)]if x<k)
    count=0;sur=[]
    # At most 26 columns westward before Level clamps position.  Check
    # BODY clearance there; the padding need not be a literal room copy.
    for x in range(3818,4078):
        h=min(col(xx)for xx in range(x-4,x+4))
        rows={f:any(end(xx,f-3048)for xx in range(x-4,x+4))for f in range(-182,36)}
        for y in range(-170,36):
            for height in (6,11):
                need(any(rows[j]for j in range(y-height,y))==(y>h),(x,y,height,h))
                count+=1
        if h==90:sur.append(x)
    need(sur==list(range(3892,3909)),'entry support')
    for f in range(-3026,-3013):
        for h in (6,11):
            xs=[x for x in range(3828,4141)if not any(tube(xx,y)for xx in range(x-4,x+4)for y in range(f-h,f))]
            need(xs==sur,('12a gap',h,f,xs[:4],xs[-4:]))
    return dict(terrain=count,predecessorCases=13*2*313,tube=sur,
                ground=(min(sur),max(sur)),trigger=4077,plate=-3048)
def arithmetic():
    q=1<<22;dt=F(f32(.0166667))
    need(dt==F(f32(read(RACE/'end.state')['engine']['deltaTime'])),'delta time')
    # Signed 32-bit coordinates, power-of-two bins and binary32 residuals.
    need(1500*dt+F(1,2)<26 and 240*dt+F(1,2)<5,'residue domains')
    need(q*F(1,2**20)<=8 and q*F(1,2**22)<=1,'outward addition')
    need((F(8,q)+F(1,2**20)+F(1,2**20))/dt+F(1,2**14)<F(1,1000),'inverse u')
    need((233+27)*q < 1<<31 and (200+23)*q<1<<31 and
         (234*11*12*2*8*6*9)<1<<25 and 223*32<8192 and 1500/4<512,'key overflow')
    for n in (400,1000):
        f=f32(.65)
        options=sorted(set([f32(f32(n*f)*float(dt)),f32(f32(n*float(dt))*f),f32(n*f*float(dt)),f32(n*f32(float(dt)*f))]))
        need(options==sorted(set([f32(n*f*float(dt)),f32(f32(n*f)*float(dt))])),'uncovered FP order')
        if n==1000:need(options==[10.833353996276855,10.833354949951172],'step pins')
    need(6*15001<105000 and 3*15001<52500 and
         5*2418+667+500<15000 and 6*2418<15000 and
         145*dt+F(2,2**20)<F(2418,1000) and 40*dt+F(2,2**20)<F(667,1000) and
         240*dt-F(2,2**20)>4 and 325*dt+F(2,2**20)<6,'tube')
    return dict(Q=q,dt=float(dt),air=options)
def regression(folder):
    path=Path(folder)/'old'
    subprocess.run(['wsl.exe','--exec','g++',*FLAGS,'-DOLD_STEER',wslpath(SOURCE),'-o',wslpath(path)],check=True,timeout=75)
    first=literal(items()[0])
    saved=(HOME/'first-fail-7.txt').read_bytes()
    for level in (7,8,9):
        q=subprocess.run(['wsl.exe','--exec',wslpath(path),'0',str(level)],input=first.encode(),capture_output=True,timeout=30)
        need(q.returncode==12 and q.stderr==saved and q.stderr.startswith(b'case 0 step 3 '),'old acceleration defect must reproduce')
    return sha(HOME/'first-fail-7.txt')
def lean():
    q=subprocess.run([ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-DwarningAsError=true',
                      HOME/'Passage.lean'],capture_output=True,text=True,encoding='utf8',timeout=60)
    s=q.stdout+q.stderr
    need(q.returncode==0 and 'sorryAx' not in s and 'ofReduceBool' not in s and
         all('Passage.'+t in s for t in ('reverseMask','sieve','exactDate','replace','tube','endPrice','cleanE','fork')),s[:1000])
    return s.strip().splitlines()
def distance(g,u,v,ban=()):
    pq=[(0,u)];done=set()
    while pq:
        n,z=heapq.heappop(pq)
        if z in done or z in ban:continue
        if z==v:return n
        done.add(z)
        for t in g[z]:heapq.heappush(pq,(n+(t!='1'),t))
    return 10000
def bill():
    g=read(P/'bubblegate/certificate.json')['cut']['adj'];r=read(P/'ridge/certificate.json')['bill']
    sp=read(P/'spindle/certificate.json')['westFirst'];pre=read(P/'baton/certificate.json')['bill']
    ds=[distance(g,*e) for e in [('10a','11z',('11:E',)),('11z','11:E'),('11:E','11z'),('11z','end'),('10','11z',('10a',))]]
    need(ds==[3,4,1,7,2] and distance(g,'1','end',('10a',))==10000,'door graph')
    need(r['throughEnd']==225 and r['fromFirstENo11z']-r['end']-r['throughEnd']==139 and
         r['fromFirstE']==345 and sp['firstWToFirstE']==111 and sp['viaNoTapeOrTape']==[493,567],'ancestor prices')
    need(pre['firstFork']==1172 and pre['upper']==2887,'prefix bill')
    terminal=min(37+1-2,59,65,74)
    E=[139+225+terminal,139+(ds[2]+ds[3])*37,(ds[0]+ds[1])*37+225]
    W=[111+min(E),ds[4]*37+148+345]
    v=1172+min(E+W)
    need((terminal,E,W,v)==(36,[400,435,484],[511,567],1572),'chapter')
    return dict(doors=ds,body=38,terminal=terminal,E=E,W=W,prefix=1172,lower=v,lowerMs=17*v,
                ifWestFirst=1172+min(W),eastCutoff=2887-min(E),westCutoff=2887-min(W),upper=2887)
def kernel():
    d=read(P/'end52/chamber.json')['sourceSHA256']
    need(all(sha(KB/k)==v for k,v in d.items()),'changed native code')
    need(read(P/'endheight/reentry.json')['saveFamilyL']==59,'save certificate')
    return dict(geometry=geometry(),numeric=arithmetic(),proof=lean(),bill=bill())
def main(write):
    checks=kernel()
    print('geometry, numeric, Lean, graph',checks['bill'],flush=True)
    with tempfile.TemporaryDirectory(dir=HOME) as t:
        tests=coverage(compile_binary(t))
        mutant=regression(t)
    print('input coverage and negative control',tests,flush=True)
    save=reload_price()
    need(save==read(HOME/'price-spawn.json') and save['postSave']==59,'changed reload price')
    films=replay()
    print('authenticated',len(films['rows']),flush=True)
    tasks=['joint','six','east','tube','tie','second'];traces={}
    for name in tasks:traces[name]=inspect(name,read(HOME/('price-'+name+'.json')))
    center=read(P/'endheight/center.json')
    price_range={r['x']:r['ttl'][0]for r in center['cleanUpTimerClasses'] if 3896<=r['x']<=3901}
    need(center['roots']==['3900_0_0_0','3900_1_0_0'] and price_range[3900]==[0,18],'center')
    exact={}
    for a in films['rows']:
        g=a['g'];x=a['params'][0];v=2887-g
        if g==2834 and x>=3900:v=54
        if a['head']=='3900_1_0_0':
            need(a['params'][1:]==[16,0,-1,0,0,1],'matched class')
            v=54
        need(v<=a['tail'],'excluded real word')
        if v==a['tail']:exact[a['head']]=v
        a['lowerRemaining']=v
    need(len(exact)==7 and min(a['final'] for a in films['rows'])==2887,'witnesses')
    codes=['reach.cpp','check.py','price_passage.py','films.py','probe.py','Passage.lean','spawn.py']
    parents=['end52/chamber.json','endheight/reentry.json','endheight/center.json','endheight/contacts.json.gz',
             'endheight/controls.json.gz','liftgate/lift.py']+[p+'/certificate.json'for p in
             ('gateway','landmarks','bubblegate','returngate','ridge','spindle','baton')]
    report=dict(**checks,spawn=sha(HOME/'price-spawn.json'),code={n:sha(HOME/n)for n in codes},parents={n:sha(P/n)for n in parents},
        evidence={n:sha(HOME/('price-'+n+'.json')) for n in tasks},map=sha(MAP),films=films,
        oldFailure=mutant,controls=tests,minimumAmong56=2887,exact=exact,first=traces,liveAdvanced=False)
    f=HOME/'certificate.json'
    if write:f.write_bytes((json.dumps(report,indent=1)+'\n').encode())
    need(read(f)==json.loads(json.dumps(report)),'changed audit')
    print('56 paired optimum 2887; exact',exact,'all routes',checks['bill']['lower'],'..2887')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    main(p.parse_args().write)
~~~~~~

<a id="src-films-py"></a>
## films.py

[回到本节](README.md)

~~~~~~python
"""Replay the 56 prefix/finish pairs and the existing formal final room.
Offline, original starts only. No bridge interaction and no synthesized states.
"""
import json,subprocess,math
from probe import HOME,ROOT,EXE,START,sha,need,nleft,read,items,wslpath
from data import plan,words,runs,req,srow
from upseam import REPO
KEY=ROOT/'fork1/kemap'
RACE=ROOT/'fork1/race_resume'
TICK=170000

def run_native_snapshot():
    # The time returned from a historical snapshot can be relative. Price
    # the interval itself, independently of the saved native clock.
    d=read(RACE/'end.state');o=read(RACE/'end.obs')['obs']
    p=next(z['f'] for z in d['entities'] if z['type']=='Celeste.Player')
    need(d['frame']==o['frame'] and o['level']['chapterTimeValid'] and
         o['level']['chapterTimeTicks']==2834*TICK and not o['player']['ducking'] and
         o['player']['state']=='Normal' and o['player']['pos']==p['Position']==[3897,-3033] and
         d['engine']['freezeTimer']==0 and not d['level']['transitioning'],'formal boundary')
    q=read(RACE/'end.plan')['inputs']
    command=['wsl.exe','--exec','env','CELESTE_SIM_MAPS='+wslpath(REPO/'maps'),
             wslpath(EXE),'serve','--state',wslpath(RACE/'end.state')]
    raw=subprocess.run(command,input=json.dumps(dict(req(q),rows='all'))+'\n',text=True,
                       capture_output=True,encoding='utf-8',check=True,timeout=45)
    end=json.loads(raw.stdout)
    need(end['ok'] and not end['warnings'] and end['stop']=='cutscene' and end['detail']=='end_city'
         and end['times'][-1]-end['times'][0]==52*TICK and len(end['times'])==62 and
         end['frames'][0][0]==d['frame']+1 and end['frames'][0][3]<0,'formal final interval')
    a=read(RACE/'result.json')
    need(a['recorded_from_start'] and a['valid'] and a['completed'] and a['paid_game_ticks']==2887
         and a['native_ticks_100ns']==2887*TICK,'old native result')
    check_actor(p,[3897,0,0,-1,0,0,1],True)
    return dict(files={n:sha(RACE/n) for n in ('end.state','end.obs','end.plan','result.json')},
                X=p['Position'][0],g=2834,remaining=53,nativeTicks=a['native_ticks_100ns'])

def check_actor(p,ps,standing):
    x,k,boost,m,w,t,st=ps
    age=nleft(p['wallSpeedRetentionTimer'])
    v=p['wallSpeedRetained'] if age else 0
    bound=math.ceil(abs(v))*(-1 if v<0 else 1)
    need(p['Position']==[x,-3033] and p['Speed']==[0,-105] and p['movementCounter']==[0,0] and
         p['AutoJump'] and p['Dashes']==1 and p['Stamina']==110 and
         p['varJumpTimer']==p['dashCooldownTimer']==.2 and p['varJumpSpeed']==-105 and
         p['jumpGraceTimer']==p['forceMoveXTimer']==p['hopWaitX']==0 and
         p['currentLiftSpeed']==[0,0] and p['liftSpeedTimer']<=0 and p['DashDir'][1]<0,
         'actor at unpaid boundary')
    need((k,boost,m,w,t,st)==(nleft(p['dashAttackTimer']) if p['DashDir']==[0,-1] else 0,
              p['wallBoostDir'] if p['wallBoostTimer']>0 else 0,p['moveX'],bound,age,int(standing)),
         'entry parameter mismatch')

def replay():
    terms=[a for a in items() if a['kind']=='terminal']
    need(len(terms)==56 and {a['head'] for a in terms}=={p.stem for p in KEY.glob('*.head')},'sample')
    lookup=words();result=[]
    for i in range(0,len(terms),6):
        jobs=[]
        for a in terms[i:i+6]:
            prefix,w=plan(KEY/(a['head']+'.head'),lookup)
            need(w==a['word'],'wrong membership')
            jobs.extend([req(prefix),req(prefix+['1']),dict(req(prefix+w),rows='all')])
        refs=iter(runs(jobs))
        for a in terms[i:i+6]:
            g,neutral,h=next(refs),next(refs),next(refs)
            n=g['count'];f=g['frames'][-1];base=a['g']*TICK
            need(g['room']=='end' and g['stop']=='done' and not g['transitioning'] and
                 [f[0],'entered','end'] in g['events'] and g['player']['StateMachine.State']==0 and
                 g['time']==base and f==h['frames'][n-1] and h['times'][n-1]==base,'actual cut')
            z=srow(neutral)
            need(neutral['time']==base+TICK and z[5]==-105 and z[9]==0,'neutral probe')
            check_actor(g['player'],a['params'],abs(z[1]+z[3]+3035.41667)<.001)
            cuts=[];prev=base
            for j,t in enumerate(h['times'][n:],1):
                need(t-prev in (0,TICK),'fee jump')
                if t!=prev:cuts.append(j)
                prev=t
            need(h['stop']=='cutscene' and h['detail']=='end_city' and cuts==a['raw'] and
                 len(cuts)==len(a['steps']) and prev==h['time'] and h['room']=='end' and
                 srow(h)==a['steps'][-1],'different finish')
            for j,s in zip(cuts,a['steps'],strict=True):
                _,x,y,u,v,state,q,_=h['frames'][n-1+j]
                need(abs(x-s[0]-s[2])<.0004 and abs(y-s[1]-s[3])<.0004 and v==s[5] and
                     u==(0 if s[6]==3 else s[4]) and state==('Normal','Climb','Dash')[s[9]]
                     and q==s[8],(a['head'],j,'visible motion'))
            result.append(dict(head=a['head'],g=a['g'],params=a['params'],tail=len(cuts),
                               final=prev//TICK,startDigest=g['digest'],endDigest=h['digest']))
    return dict(native=run_native_snapshot(),sim=sha(EXE),start=sha(START),rows=result)
if __name__=='__main__':
    d=replay()
    print(len(d['rows']),'authenticated films; earliest',min(z['final'] for z in d['rows']),
          'formal remaining',d['native']['remaining'])
~~~~~~

<a id="src-price-passage-py"></a>
## price_passage.py

[回到本节](README.md)

~~~~~~python
"""Rebuild a single offline deadline certificate; compare unless --write.
No file supplied by the game is written. WSL clocks and logging are not hashed.
"""
import argparse,hashlib,json,os,subprocess,tempfile
from pathlib import Path
from probe import HOME,ROOT,sha,need,read,items,literal,wslpath
P=HOME.parent
SOURCE=HOME/'reach.cpp'
FLAGS=['-std=c++20','-Wall','-Wextra','-Werror','-ffp-contract=off','-O3','-march=native']
# Last level included, not the number of refinement iterations after it.
# Evidence rows contain ONLY ordinary activity. Interruption bills are separate.
TASKS={'tube':(37,3,-3,0),'six':(52,5,0,0),'tie':(53,5,0,4),
       'east':(53,7,0,0),'joint':(52,5,0,0),'second':(54,7,0,2)}
def digest(b):return hashlib.sha256(b).hexdigest()
def compile_binary(tmp):
    b=Path(tmp)/'bridge'
    subprocess.run(['wsl.exe','--exec','g++',*FLAGS,wslpath(SOURCE),'-o',wslpath(b)],timeout=75,check=True)
    return b
def ask(b,args,s,limit=565):
    q=subprocess.run(['wsl.exe','--exec','timeout',str(limit),wslpath(b),*map(str,args)],
        input=s,encoding='utf8',capture_output=True,timeout=limit+12)
    need(q.returncode==0,(q.returncode,q.stdout[-500:],q.stderr[-500:]))
    return q.stdout.strip()
def cases():
    d=[a for a in items() if a['kind']=='terminal']
    need(len(d)==56 and len({a['head'] for a in d})==56 and min(a['g'] for a in d)==2834,'incomplete roots')
    return d
def seed(task):
    h,l,typ,n=TASKS[task]
    a=[] if typ else cases()
    if task in ('six','tie','east','second'):a=[x for x in a if x['g']==2834]
    if task in ('east','second'):a=[x for x in a if x['params'][0]>=3900]
    if task not in ('tube','joint'):
        need([x['params'][0] for x in a]==list(range(3900 if task in ('east','second') else 3896,3902))
             and all(x['params'][1:3]==[0,0] and x['params'][4:]==[0,0,1] for x in a),'wrong scope')
    rows=[[x['g']-2834,*x['params']]for x in a]
    raw=(str(len(rows))+'\n'+''.join(' '.join(map(str,r))+'\n'for r in rows))if a else ''
    controls=[x for x in a if x['g']+len(x['steps'])<=2834+h]
    need(len(controls)==n,'missing or unexpected better witness')
    raw+=''.join(str(x['g']-2834)+' '+literal(x) for x in controls)
    args=[h,l+1,typ,0,1]
    return dict(solver=sha(SOURCE),flags=FLAGS,task=task,args=args,stdin=digest(raw.encode()),
                roots=rows,heads=[x['head']for x in a],tested=[x['head']for x in controls]),raw
def inspect(task,data):
    base,_=seed(task)
    need({k:v for k,v in data.items()if k!='passes'}==base,'different proof basis: '+task)
    h,l,typ,n=TASKS[task];results=data['passes']
    need(1<=len(results)<=l,'pass count')
    for i,p in enumerate(results,1):
        need(set(p)==set('level first cells peak keep visits accepted digest traced'.split()) and
             p['level']==i and p['traced']==n and p['cells']>=p['peak']>0 and
             p['cells']>=p['keep']>=0 and 0<=p['first']<=h,'invalid row')
        need(p['first']>0 or (not p['keep'] and i==len(results)),'unneeded later pass')
    if n:
        need(len(results)==l and results[-1]['first']>0,'lost positive control')
    else:
        need(results[-1]['first']==0 and not results[-1]['keep'],'deadline not empty')
    return [p['first'] for p in results]
def run(task,b,write):
    base,raw=seed(task)
    lines=ask(b,base['args'],raw)
    results=[]
    for s in lines.splitlines():
        v=('level '+s).split()
        need(len(v)==18,'malformed solver output')
        results.append({k:int(t) for k,t in zip(v[::2],v[1::2],strict=True)})
    data=dict(**base,passes=results);values=inspect(task,data)
    dest=HOME/('price-'+task+'.json')
    if write:dest.write_bytes((json.dumps(data,indent=1)+'\n').encode())
    need(data==read(dest),'receipt drift '+task)
    print(task,'first',values,'traces',len(data['tested']),'cells',sum(x['cells'] for x in results),flush=True)
def coverage(b):
    v=items();raw=''.join(map(literal,v));n=sum(len(i['steps'])for i in v)
    need((len(v),n)==(146,9729),'wrong reference count')
    for level in range(1,10):
        ans=ask(b,[0,level],raw,60)
        need(ans==f'pass {len(v)} {n}','missing reference')
    return dict(levels=list(range(1,10)),cases=len(v),reads=n,stream=digest(raw.encode()))
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('tasks',choices=tuple(TASKS)+('check',),nargs='+')
    parser.add_argument('--write',action='store_true')
    request=parser.parse_args()
    with tempfile.TemporaryDirectory(dir=HOME) as folder:
        binary=compile_binary(folder)
        for t in request.tasks:
            if t=='check':print(coverage(binary),flush=True)
            else:run(t,binary,request.write)
~~~~~~

<a id="src-probe-py"></a>
## probe.py

[回到本节](README.md)

~~~~~~python
from pathlib import Path
import sys,math,gzip,json
HOME=Path(__file__).resolve().parent
sys.path.insert(0,str(HOME.parent/'endheight'))
import price
from price import ROOT,read,need,wslpath,sha
from data import nleft,sim,EXE,START
def items():
    controls=price.controls()
    contacts=json.loads(gzip.decompress((HOME.parent/'endheight/contacts.json.gz').read_bytes()))
    need(contacts['rootSHA']==sha(START) and contacts['simSHA']==sha(EXE),'fixture drift')
    return controls+contacts['cases']
def project(s,hop=-1):
    x,y,rx,ry,u,v,m,c,q,st,w,t,g,j,js,b,bdir,atk,(ax,ay),sta=s
    if st==2:
        phase=5 if ax==ay==0 else 6 if ay==0 else 7 if not ax and ay<0 else 8 if ay<0 else 9 if not ax else 10
    elif st==1:phase=3+(m==2)
    elif st==0:phase=m
    else:raise ValueError(('outside',st))
    return [x,y+3048,rx,ry,u,v,phase,c,q,w,t if w>=0 else -t,max(0,g-1),j,js,
            b if bdir==1 else 0,b if bdir==-1 else 0,nleft(atk) if ay==-1 else 0,
            nleft(atk)if ax and not ay else 0,hop]
def literal(a):
    lines=[[len(a['steps']),*a['params']]]
    for i,s in enumerate(a['steps']):
        h=-1
        if 'extras'in a:
            k=a['extras'][i][0]
            h=1 if k>0 else 2 if k<0 else 0
        lines.append(project(s,h))
    return ''.join(' '.join(map(str,r))+'\n'for r in lines)
if __name__=='__main__':
    (HOME/'sample').write_bytes(''.join(map(literal,items())).encode())
~~~~~~

<a id="src-reach-cpp"></a>
## reach.cpp

[回到本节](README.md)

~~~~~~cpp
// A forward reachability proof followed by reverse deadline masks.
// All coordinates below are physical bottom center with relative y.
// Each entry contains sets, NOT a representative character.
#include <bits/stdc++.h>
using namespace std;
using K=uint64_t; using Byte=uint8_t;
constexpr int Q=1<<22,R=Q/2,LO=3844,GO=4077,MAXT=65,DEEP=90;
constexpr float dt=.0166667f;
enum {AUTO,NORM,MARK,CL,CLM,F0,HORIZ,VERT,ANGLE,PLUNGE,DIVE};
static_assert(numeric_limits<float>::is_iec559 && numeric_limits<float>::digits==24);
constexpr float dLo=169.70560f,dHi=169.70566f;
int hard[4100],east[4100],west[4100];
int col(int x){
 return x<3856?-8:x<3888?0:x<3912?DEEP:x<3960?0:x<3968?-8:x<3976?-16:
        x<4024?-32:x<4048?-24:x<4064?-16:-8;
}
int roof(int x){return min(hard[x],0);}
int wall(int x,int d,int dist){return hard[x+d*dist]<hard[x]?hard[x+d*dist]:DEEP;}
void init(){
 for(int x=3834;x<4092;++x){
    hard[x]=DEEP;
    for(int j=x-4;j<x+4;j++)hard[x]=min(hard[x],col(j));
 }
 for(int x=LO;x<GO;++x){
    east[x]=x;while(east[x]<GO&&hard[east[x]+1]>=hard[x])east[x]++;
    west[x]=x;while(west[x]>LO&&hard[west[x]-1]>=hard[x])west[x]--;
 }
}
struct I{
 int l,h;
 bool clip(int a,int b){l=max(l,a);h=min(h,b);return l<=h;}
 bool good()const{return l<=h;}
 void add(int z){l+=z;h+=z;}
 void join(I z){l=min(l,z.l);h=max(h,z.h);}
};
struct V {
 float l,h;
 bool clip(float a,float b){l=max(l,a);h=min(h,b);return l<=h;}
 void join(V z){l=min(l,z.l);h=max(h,z.h);}
 void add(float a){l+=a;h+=a;}
 void sale(){l*=1.2f;h*=1.2f;}
 V neg()const{return {-h,-l};}
};
I shifted(I p,V v,int err=1){
 // product rounded by the same binary32 operation as the game.
 // extra: rounding relative to the actor residue, NOT world position.
 p.l+=int(floorf((v.l*dt)*Q))-err;
 p.h+=int(ceilf((v.h*dt)*Q))+err;
 return p;
}
struct State{
 I xx,yy; V u,v;
 V save{}; // signed bank amount
 float jumpLo=0,jumpHi=0;
 int x,m,cd,q,lock=0,gr=0,bank=0;
 int hold=0,wb=0,flat=0;
 int be=0,bw=0,hop=0,standing=0;
 void unite(const State& a){
    xx.join(a.xx);yy.join(a.yy);u.join(a.u);v.join(a.v);save.join(a.save);
    hold=max(hold,a.hold);jumpLo=min(jumpLo,a.jumpLo);jumpHi=max(jumpHi,a.jumpHi);
    wb=max(wb,a.wb);flat=max(flat,a.flat);
    be=max(be,a.be);bw=max(bw,a.bw);hop|=a.hop;standing&=a.standing;
 }
 void drop(){bank=0;save={};}
 void relax(){hold=0;jumpLo=jumpHi=0;}
 void setU(float a){u={a,a};}
 void setV(float a){v={a,a};}
 void center(int j){x=j;xx={(x-LO)*Q,(x-LO)*Q};}
};
void show(const State& a){
 cerr<<a.x<<" "<<setprecision(9)<<a.xx.l/double(Q)+LO<<".."<<a.xx.h/double(Q)+LO<<" y "<<a.yy.l/double(Q)<<".."<<a.yy.h/double(Q)
 <<" u "<<a.u.l<<".."<<a.u.h<<" v "<<a.v.l<<".."<<a.v.h<<" m"<<a.m<<" c"<<a.cd<<" q"<<a.q
 <<" g"<<a.gr<<" j"<<a.hold<<" l"<<a.lock<<" b"<<a.bank<<" "<<a.save.l<<".."<<a.save.h<<" wb"<<a.wb<<" e"<<a.be<<" w"<<a.bw<<endl;
}
K mix(K k){k^=k>>29;k*=0x9e3779b97f4a7c15ULL;k^=k>>29;return k;}
struct Map{
 vector<unsigned> slots;vector<State> a;vector<K> keys;
 void reset(){slots.clear();a.clear();keys.clear();}
 void resize(size_t n){
    slots.assign(n,0);
    for(size_t j=0;j<keys.size();j++){
        size_t t=mix(keys[j])&(n-1);
        while(slots[t])t=(t+1)&(n-1);
        slots[t]=j+1;
    }
 }
 void add(K k,const State& s){
    if(a.size()*10>=slots.size()*7)resize(max<size_t>(1024,slots.size()*2));
    size_t bit=slots.size()-1,i=mix(k)&bit;
    while(unsigned j=slots[i]){
        if(keys[j-1]==k){a[j-1].unite(s);return;}
        i=(i+1)&bit;
    }
    a.push_back(s);keys.push_back(k);slots[i]=a.size();
 }
};
struct Set{
 vector<K> a;
 size_t mask=0;
 void create(int n){
    mask=1;while(mask<size_t(n)*2) mask*=2;
    a.assign(mask,0);mask--;
 }
 void add(K k){
    size_t j=mix(k)&mask;
    while(a[j]&&a[j]!=k)j=(j+1)&mask;
    a[j]=k;
 }
 bool has(K k)const{
    if(a.empty())return false;
    size_t j=mix(k)&mask;
    while(a[j]){if(a[j]==k)return true;j=(j+1)&mask;}
    return false;
 }
};
constexpr int yOrg=200*Q+R;
struct Partition{
 // x cuts per column, y bands in units of Q, v-speed, u-speed
 // power of two refinement, except for the first unbounded split
 int x,y,v,u;
};
struct Grid{
 Partition p;
 Set live[MAXT];
 static int base(const State& a){
    // 234 * 11 modes * 12 cooldown * 2 stock * 8 lock * 6 grace * 9 bank
    return ((((((a.x-LO+1)*11+a.m)*12+a.cd)*2+a.q)*8+a.lock)*6+a.gr)*9+a.bank+4;
 }
 static K key(int b,int x,int y,int v,int u){
    // 25 bits b, 7 x, 13 y, 9 v, 10 u
    return (K(b)<<39)|(K(x)<<32)|(K(y)<<19)|(K(v)<<10)|K(u);
 }
};
int dec(int a){return a? a-1:0;}
struct Root{int x,atk,boost,move,wsr,life,st;int t0=0;};
struct Obs {
 int x,y,m,c,q,life,gr,h,be,bw,wb,flat,hop;
 float rx,ry,u,v,w,j;
 void read(istream& in){
   in>>x>>y>>rx>>ry>>u>>v>>m>>c>>q>>w>>life>>gr>>h>>j>>be>>bw>>wb>>flat>>hop;
   assert(in);
 }
 bool match(State& a)const{
   double X=((x-LO)+double(rx))*Q,Y=(y+double(ry))*Q;
   if(a.x!=x||!(a.m==m||(a.m==AUTO&&m==NORM))||a.q!=q||a.cd!=c)return false;
   if(a.xx.l>X||a.xx.h<X||a.yy.l>Y||a.yy.h<Y||a.u.l>u||a.u.h<u||a.v.l>v||a.v.h<v)return false;
   if(a.gr!=gr||a.bank!=life||(life&&(a.save.l>w||a.save.h<w)))return false;
   if(a.hold<h||(h&&(a.jumpLo>j||a.jumpHi<j))||a.be<be||a.bw<bw||a.wb<wb||a.flat<flat)return false;
   if(hop>=0&&(a.hop&hop)!=hop)return false;
   a.xx={int(floor(X)),int(ceil(X))};a.yy={int(floor(Y)),int(ceil(Y))};
   a.setU(u);a.setV(v);
   if(life)a.save={w,w};
   a.hold=h;if(h)a.jumpLo=a.jumpHi=j;
   a.be=be;a.bw=bw;a.wb=wb;a.flat=flat;if(hop>=0)a.hop=hop;
   return true;
 }
};
struct Search {
 Grid *filter=nullptr, *work=nullptr, *required=nullptr;
 int witnessTime=0;
 vector<Map> layers;
 int time=0,lim=0,level=0,kind=0;
 bool reverse=false,live=false,debug=false,testing=false,trace=false;
 uint64_t calls=0,merged=0,trials=0;
 vector<K> path;
 K want=0,found=0;
 int last=0;
 void succeed(int code,const State& a){
    live=true;kind=code;
    if(!last){last=time; if(debug){cerr<<"reached "<<code<<" t="<<time<<" ";show(a);}}
    if(trace&&want==0&&time==last){found=1;}
 }
 static int group(float v,int size,int bias){return size?int(floorf(v/size))+bias:0;}
 inline void store(State a){
    if(reverse&&live)return;
    calls++;
    if(!a.xx.good()||!a.yy.good()||a.u.l>a.u.h||a.v.l>a.v.h)return;
    if(a.x>=GO){succeed(1,a);return;}
    if(a.yy.l< -169*Q || a.u.h>1500||a.u.l< -1500){succeed(2,a);return;}
    if(a.yy.l>21*Q)return;
    a.yy.h=min(a.yy.h,21*Q);
    assert(a.x>=LO&&a.m>=0&&a.m<=10&&a.gr<=5&&a.lock<=7&&a.cd>=0&&a.cd<=11);
    if(!testing&&time==lim)return;
    const auto &p=work->p;
    int y0=(a.yy.l+yOrg)/p.y,y1=(a.yy.h+yOrg)/p.y;
    int sub=Q/p.x,origin=(a.x-LO)*Q-R;
    int x0=min(p.x-1,(a.xx.l-origin)/sub),x1=min(p.x-1,(a.xx.h-origin)/sub);
    int v0=group(a.v.l,p.v,256),v1=group(a.v.h,p.v,256);
    int u0=group(a.u.l,p.u,512),u1=group(a.u.h,p.u,512);
    assert(x0>=0&&x1<p.x&&y1<8192&&v0>=0&&v1<512&&u0>=0&&u1<1024);
    int base=Grid::base(a);
    for(int i=x0;i<=x1;i++)for(int j=y0;j<=y1;j++)
    for(int k=v0;k<=v1;k++)for(int l=u0;l<=u1;l++){
        K key=Grid::key(base,i,j,k,l);
        if(reverse){
            if(work->live[time].has(key)){
                if(!trace||key==want){live=true;found=key;return;}
            }
            continue;
        }
        if(required&&!required->live[witnessTime].has(key))continue;
        if(filter){
           const auto &c=filter->p;
           int x=i*c.x/p.x,y=j*p.y/c.y;
           int v=c.v?k*p.v/c.v-256*p.v/c.v+256:0;
           int u=c.u?l*p.u/c.u-512*p.u/c.u+512:0;
           const K before=Grid::key(base,x,y,v,u);
           if(!filter->live[time].has(before))continue;
        }
        State z=a;
        if(x1>x0)z.xx.clip(origin+i*sub,origin+(i+1)*sub);
        if(y1>y0)z.yy.clip(j*p.y-yOrg,(j+1)*p.y-yOrg);
        if(v1>v0)z.v.clip((k-256)*p.v,(k+1-256)*p.v);
        if(u1>u0)z.u.clip((l-512)*p.u,(l+1-512)*p.u);
        merged++;layers[time].add(key,z);
    }
 }

 // primary V after the complete horizontal pass
 void vertical(State a){
    if(reverse&&live)return;
    if(a.x>=GO){succeed(1,a);return;}
    if(a.v.l==0&&a.v.h==0){store(a);return;}
    int x=a.x,h=roof(x)*Q;
    // In the open slot a downward sweep can start below the one-way.
    if(hard[x]==DEEP&&a.yy.h>=R){
        State z=a;z.yy.l=max(z.yy.l,R);z.yy=shifted(z.yy,z.v);
        store(z);a.yy.h=min(a.yy.h,R);if(!a.yy.good())return;
    }
    a.yy=shifted(a.yy,a.v);
    if(a.yy.h>=h+R && a.v.h>0){
       if(a.m==DIVE||a.m==PLUNGE){
          for(int d:{-1,1}){
            bool ok=false;
            for(int i=1;i<=4;i++)if(roof(x+d*i)*Q>h){ok=true;break;}
            if(!ok)continue;
            for(int i=0;i<=4;i++){
                State b=a;b.x=clamp(x+i*d,LO,GO);b.xx.add((b.x-x)*Q);
                b.xx.join({(b.x-LO)*Q,(b.x-LO)*Q});
                b.yy={h,h};if(roof(b.x)*Q>h)b.yy.h+=Q;
                store(b);
            }
          }
       }
       State b=a;b.yy={h,h};b.setV(0);b.flat=b.wb=0;
       if(a.m==DIVE||a.m==MARK||a.m==CLM){
           b.u.sale();b.m=a.m==DIVE?HORIZ:a.m==CLM?CL:NORM;b.standing=0;
       }
       store(b);
    }
    a.yy.h=min(a.yy.h,h+R);
    store(a);
 }
 // Main H can be cut short by a higher step in either direction.
 // Window after a hit: X residual clears, y sweep is still pending.
 int openSide=0;
 void horizontal(State a){
    if(reverse&&live)return;
    if(a.u.h>1500||a.u.l< -1500){succeed(2,a);return;}
    int x=a.x;
    if(a.m==F0||(a.u.l==0&&a.u.h==0)){vertical(a);return;}
    I dest=shifted(a.xx,a.u,8);
    int l=(dest.l+R-1<0?LO:max(LO,LO+(dest.l+R-1)/Q));
    int r=(dest.h+R<0?LO:min(GO,LO+(dest.h+R)/Q));
    if(dest.l<=-R){State z=a;z.center(LO);z.xx={-R,R};z.setU(0);vertical(z);}
    auto go=[&](int i,int limit){
       int X=(i-LO)*Q;
       State z=a;z.x=i;z.xx=dest;
       if(!z.xx.clip(X-R,X+R))return;
       z.yy.h=min(z.yy.h,limit*Q+R);if(!z.yy.good())return;
       // Include float rounding in both product and accumulator.
       if(!z.u.clip((z.xx.l-a.xx.h)/float(Q)/dt-.001f,(z.xx.h-a.xx.l)/float(Q)/dt+.001f))return;
       // With zero or reversed velocity a half-pixel tie rounds to
       // zero; it cannot move a column in the other direction.
       if(i!=x&&!z.u.clip(i>x?numeric_limits<float>::denorm_min():-2000.f,i<x?-numeric_limits<float>::denorm_min():2000.f))return;
       vertical(z);
    };
    if(x>=l&&x<=r)go(x,hard[x]);
    for(int d:{1,-1}){
        int h0=hard[x];
        int last=d>0?r:l;
        for(int i=x+d;(i-last)*d<=0;i+=d){
            int h=hard[i];
            if(h<h0){
                if(a.yy.h>=h*Q+R&&!(i==x+d&&d==openSide)){
                    State z=a;z.center(i-d);z.yy.clip(h*Q+R,h0*Q+R);
                    z.u.clip(d>0?0:-2000,d>0?2000:0);
                    if(z.xx.good()&&z.u.l<=z.u.h&&z.yy.good()){
                        if(a.m==HORIZ&&a.yy.l<=(h+4)*Q+R){
                            State b=z;b.center(i);b.yy={h*Q-R,h*Q+R};vertical(b);
                        }
                        // No overhangs and no door flush with a step.
                        if(!z.bank){z.bank=4*d;z.save=z.u;}
                        z.setU(0);z.flat=z.wb=0;vertical(z);
                    }
                }
                h0=h;
                if(a.yy.l>h0*Q+R)break;
            }
            if(i==GO){
                if(a.yy.l<=h0*Q+R){State z=a;z.x=GO;z.xx=dest;succeed(1,z);}
            }else if(i>=l&&i<=r)go(i,h0);
        }
    }
 }
 // Snap on attack and drift on the sole static pass-through slab.
 void snap(State b,bool ground,bool flat){
    if(ground||!flat){horizontal(b);return;}
    // On the first paid freeze request DashDir=0 and the attack is
    // definitely active. Afterwards flat is an upper bound only.
    if(b.m!=F0&&b.yy.l<=roof(b.x)*Q+R&&b.yy.h>=roof(b.x)*Q-2*Q-R)horizontal(b);
    int h=roof(b.x)*Q;
    // Only feet in h-2 .. h can snap. In the slot feet already
    // below the platform can't use it as a *new* support.
    if(b.yy.l<=(h+R)&&b.yy.h>=h-2*Q-R){
        State z=b;z.yy={h,h};horizontal(z);
        if(b.yy.l>h-2*Q-R&&b.yy.h<h+R)return;
        if(hard[b.x]!=DEEP || b.yy.h<h+R)b.yy.h=min(b.yy.h,h-2*Q-R);
    }
    horizontal(b);
 }
 void pre(State b,bool ground,bool flat){
    if(reverse&&live)return;
    if(!ground&&hard[b.x]==DEEP&&b.v.l<=0&&b.yy.l<=15*Q+R&&b.yy.h>=R){
       State z=b;z.yy.clip(R,15*Q+R);z.v.h=min(0.f,z.v.h);
       z.yy=shifted(z.yy,{-40,-40});
       snap(z,ground,flat);
       if(b.v.h<=0&&b.yy.l>R&&b.yy.h<(b.standing?15:10)*Q+R&&b.m!=CL&&b.m!=CLM)return;
    }
    snap(b,ground,flat);
 }
 static float steer(float v,int d,bool ground,bool high){
    float target=d*90.f;
    float rate=(v>90&&d==1)||(v< -90&&d==-1)?400.f:1000.f;
    float friction=ground?1.f:.65f;
    // Include both roundings of rate * friction * dt.  In particular
    // 650f*dt rounds UP relative to (1000f*dt)*.65f.  A degenerate
    // interval around only one of the results loses the other.
    float amount=rate*friction*dt;
#ifndef OLD_STEER
    if(!ground && rate==1000.f){
       float smaller=float(double(rate)*double(friction)*double(dt));
       if((v>target)==high)amount=smaller;
    }
#else
    (void)high;
#endif
    return v>target?max(target,v-amount):min(target,v+amount);
 }
 V walk(V a,bool ground,int d=2){
    V z{steer(a.l,d==2?-1:d,ground,false),steer(a.h,d==2?1:d,ground,true)};
    if(ground){
       float amount=500.f*dt;
       auto duck=[=](float v){return v>0?max(v-amount,0.f):min(v+amount,0.f);};
       z.join({duck(a.l),duck(a.h)});
    }
    return z;
 }
 void launchJ(State b,V u,float jump,bool ground,int refund){
    b.setV(jump); b.u=u;b.lock=jump==-52.5f?4:7;
    b.hold=jump==-160?15:12;b.jumpLo=b.jumpHi=jump;
    b.gr=b.wb=b.flat=0;b.be=refund==1?12:0;b.bw=refund==-1?12:0;
    pre(b,ground,false);
 }
 void kicks(State b,bool ground,bool steering,bool fromClimb,bool fromUp){
    for(int d:{1,-1}){
        if(openSide==d&&wall(b.x,d,1)!=DEEP)continue;
        int h=wall(b.x,d,fromClimb?1:b.wb?5:3);
        if(h==DEEP||(!fromClimb&&b.yy.h<h*Q+R))continue;
        State z=b;
        if(!fromClimb)z.yy.l=max(z.yy.l,h*Q+R);
        z.m=(b.m==MARK||b.m==CLM||b.m==DIVE)?MARK:NORM;
        if(fromClimb)z.drop();
        if(z.wb){State c=z;c.standing=1;launchJ(c,{-170.f*d,-170.f*d},-160,ground,0);}
        if(!fromUp){
            State c=z;c.standing=1;
            launchJ(c,{-130.f*d,-130.f*d},-105,ground,0);
            V v=steering?walk(z.u,ground,d):z.u;
            v.add(40.f*d);
            launchJ(z,v,-105,ground,0);
            launchJ(z,steering?walk(z.u,ground,0):z.u,-105,ground,-d);
        }
    }
 }
 void gravity(State z,bool ground){
    if(ground){
       if(z.hold){
          State k=z;k.v={min(k.v.l,z.jumpLo),min(k.v.h,z.jumpHi)};
          pre(k,true,k.flat);
       }
       pre(z,true,z.flat);return;
    }
    float l=z.v.l,h=z.v.h;
    bool slide=wall(z.x,1,1)!=DEEP||wall(z.x,-1,1)!=DEEP;
    auto fall=[&](float v,bool hi){
       float inc=900.f*dt;
       if(v>=0){
          if(hi)return min(240.f,v+inc);
          float cap=slide?20.f:160.f;
          if(v>=cap)return max(cap,v-inc);
          return min(cap,v+(v<40?450.f*dt:inc));
       }
       return v+((!hi&&v> -40)?450.f*dt:inc);
    };
    auto finish=[&](V v){
       State a=z;a.v=v;
       if(a.hold){
          State k=a;
          k.v={min(k.v.l,a.jumpLo),min(k.v.h,a.jumpHi)};
          pre(k,false,k.flat);
          a.relax();
       }
       pre(a,false,a.flat);
    };
    if(level>=7&&l> -40&&h<40&&(!slide||h<4)){
       V v=z.v;v.add(450.f*dt);finish(v);
       v=z.v;v.add(900.f*dt);finish(v);return;
    }
    V v={fall(l,false),fall(h,true)};
    if(l<=-40&&h> -40)v.l=min(v.l,-40.f+450.f*dt);
    finish(v);
 }

 void wallhold(State s,bool ground){
    bool marked=s.m==CLM;
    kicks(s,ground,false,true,false);
    State a=s;
    a.m=marked?MARK:NORM;
    a.setU(0);a.drop();
    // Let go. Charge, attack and any previous jump survive.
    pre(a,ground,a.flat);
    for(int d:{1,-1}){
       int h=wall(a.x,d,1);
       if(h==DEEP)continue;
       State b=a;b.setV(-120);b.setU(d*100);
       pre(b,ground,b.flat);
       b.setU(0);b.hop|=d>0?1:2;
       pre(b,ground,b.flat);
       State c=s;c.setU(0);
       c.yy.l=max(c.yy.l,h*Q+R);
       if(c.yy.good()){
          c.v={-45,80};pre(c,ground,c.flat);
          // Stamina can expire AFTER vertical steering in ClimbUpdate.
          c.m=marked?MARK:NORM;c.drop();pre(c,ground,c.flat);
       }
    }
 }
 void dashing(State b,bool ground){
    if((b.m==F0||b.m==HORIZ)&&hard[b.x]==DEEP&&b.yy.h>=R&&b.yy.l<=6*Q+R){
        // Alignment (preserves remainder) before F4 or wall/ground cancel.
        b.yy.l=min(b.yy.l,-R);
    }
    bool head=b.m==F0;
    State s=b;
    if(head)s.setU(0);
    if((head||b.m==HORIZ)&&canJump){
       s.m=NORM;s.standing=1;
       for(int d:{-1,1}){
          launchJ(s,{d*325.f,d*325.f},-52.5f,ground,0);
          launchJ(s,{d*260.f,d*260.f},-105,ground,0);
       }
    }else kicks(s,ground,false,false,b.m==VERT);
    if(head){
       b.flat=0;b.standing=0;
       for(int d:{1,-1}){
          State a=b;a.m=HORIZ;a.flat=17;
          V u=d==1?b.u:b.u.neg();
          a.u={max(240.f,u.l),max(240.f,u.h)};
          if(d<0)a.u=a.u.neg();
          pre(a,ground,true);
          V diagV{max(dLo,u.l),max(dHi,u.h)};
          a.u=d==1?diagV:diagV.neg();
          if(ground){
             a.u.sale();pre(a,ground,true);
          }else{
             a.m=DIVE;a.flat=0;a.v={dLo,dHi};pre(a,false,false);
          }
          a.m=ANGLE;a.flat=0;a.standing=0;a.u=d==1?diagV:diagV.neg();a.v={-dHi,-dLo};
          pre(a,ground,false);
       }
       b.setU(0);b.m=PLUNGE;b.setV(240);
       pre(b,ground,false);
       b.m=VERT;b.setV(-240);b.wb=17;pre(b,ground,false);
    }else{
       if(b.cd==0){
           if(b.m==HORIZ){b.u={-160,160};b.setV(0);}
           if(b.m==VERT){b.setU(0);b.setV(-120);}
           if(b.m==ANGLE){b.u={-113.138f,113.138f};b.v={-84.854f,-84.851f};}
           b.m=b.m==DIVE?MARK:NORM;
       }
       pre(b,ground,b.flat>0);
    }
 }
 bool canJump=false;
 void think(State a,bool ground){
    if(reverse&&live)return;
    if(ground&&a.cd<=5)a.q=1;
    bool can=!a.cd&&a.q;
    canJump=ground||a.gr>0;
    a.cd=dec(a.cd);a.gr=ground?5:dec(a.gr);a.lock=dec(a.lock);
    a.be=dec(a.be);a.bw=dec(a.bw);a.flat=dec(a.flat);a.wb=dec(a.wb);
    if(!(a.hold=dec(a.hold)))a.relax();
    if(a.m>=F0){dashing(a,ground);return;}
    if(can){
       State s=a;s.m=F0;s.q=0;s.cd=11;s.lock=0;s.setV(0);s.drop();
       s.wb=s.flat=s.standing=s.be=s.bw=s.hop=0;
       pre(s,ground,true);
    }
    if(a.m==CL||a.m==CLM){wallhold(a,ground);return;}
    bool automatic=a.m==AUTO;
    if(automatic&&a.cd==0)a.m=NORM;
    if(!canJump)kicks(a,ground,true,false,false);
    if(a.v.h>=0)for(int d:{1,-1}){
       int h=wall(a.x,d,2);
       if(h==DEEP||a.yy.h<h*Q+R)continue;
       for(int i=0;i<=2;i++){
           int j=a.x+i*d;
           if(j<LO||j>=GO||wall(j,d,1)==DEEP)continue;
           State c=a;c.m=c.m==MARK?CLM:CL;c.drop();c.x=j;c.xx.add(i*d*Q);c.setU(0);
           c.v={0,a.v.h*.2f};c.yy.l=max(c.yy.l-2*Q,h*Q+R);c.yy.h=min(c.yy.h,hard[j]*Q+R);
           c.be=c.bw=c.hop=0;c.standing=1;
           if(c.yy.good())pre(c,ground,c.flat);
       }
    }
    if(canJump){
       State j=a;if(j.m==AUTO)j.m=NORM;if(ground)j.standing=0;
       if(level>=7){
          for(int d:{-1,0,1}){
             V u=walk(a.u,ground,d);u.add(40.f*d);
             launchJ(j,u,-105,ground,0);
          }
       }else{
          V u=walk(a.u,ground);u.l-=40;u.h+=40;
          launchJ(j,u,-105,ground,0);
       }
    }
    auto coast=[&](int d){
       State z=a;z.u=walk(a.u,ground,d);if(ground)z.standing=0;
       if(automatic){z.setV(-105);pre(z,ground,z.flat);}
       else gravity(z,ground);
    };
    if(level>=7){for(int d:{-1,0,1})coast(d);}
    else coast(2);
 }
 void floorCase(State a){
    const int y=roof(a.x)*Q;
    if(a.v.h<0||a.lock||a.yy.l>y+R||a.yy.h<y-R){think(a,false);return;}
    State b=a;b.yy.clip(y-R,y+R);b.v.l=max(0.f,b.v.l);
    think(b,true);
    if(a.v.l<0){b=a;b.v.h=0;think(b,false);}
    if(a.yy.l<=y-R){b=a;b.yy.h=y-R;think(b,false);}
    if(hard[a.x]==DEEP&&a.yy.h>=R){b=a;b.yy.l=R;think(b,false);}
 }
 void from(State a){
    openSide=0;
    // Previous moveX refund is BEFORE the old wall-speed test.
    if(a.be)a.u.join({130,130});
    if(a.bw)a.u.join({-130,-130});
    auto go=[&](State b){
        if(b.hop&1)b.u.join({100,100});
        if(b.hop&2)b.u.join({-100,-100});
        floorCase(b);
    };
    if(!a.bank){go(a);return;}
    int d=a.bank>0?1:-1;
    int h=wall(a.x,d,1)*Q+R;
    State b=a;b.drop();
    // opposite sign cancels; the other sign can collect only if clear
    if(d>0?a.u.l<0:a.u.h>0){
        if(d>0)b.u.h=min(b.u.h,0.f);else b.u.l=max(b.u.l,0.f);
        go(b);
    }
    if(d>0?a.u.h>=0:a.u.l<=0){
        if(a.yy.l<=h){b=a;b.drop();b.u=a.save;b.yy.h=min(b.yy.h,h);openSide=d;go(b);openSide=0;}
        if(a.yy.h>=h){
           b=a;b.bank-=d;if(!b.bank)b.drop();b.yy.l=max(b.yy.l,h);
           if(d>0)b.u.l=max(b.u.l,0.f);else b.u.h=min(b.u.h,0.f);
           go(b);
        }
    }
 }
 State seed(Root p){
    State a{};a.center(p.x);a.yy={15*Q,15*Q};a.setV(-105);a.m=AUTO;a.cd=11;a.q=1;
    a.hold=12;a.jumpLo=a.jumpHi=-105;a.wb=p.atk;a.standing=p.st;
    if(p.boost>0)a.be=12;
    if(p.boost<0)a.bw=12;
    if(p.life&&p.wsr){
       a.bank=p.life*(p.wsr>0?1:-1);a.save={float(min(p.wsr,0)),float(max(p.wsr,0))};
    }
    return a;
 }
 // No old U: the first 6 horizontal sweeps are inside the tube.
 // At read 6 the credit for unspent diagonal sale is still separate.
 void inject(Root p){
    if(p.x==-1){
        assert(time==6);
        for(int x=3892;x<=3908;x++)for(int b=-4;b<=4;b++)for(int m:{NORM,MARK}){
            State z{};z.x=x;z.xx={(x-LO)*Q-R,(x-LO)*Q+R};z.yy={-R,15*Q+R};
            z.u={-240,240};z.v={-105,-14};
            z.be=z.bw=z.hold=12;z.hop=3;z.jumpLo=-105;z.jumpHi=0;
            z.q=1;z.cd=5;z.m=m;z.flat=m==MARK?0:18;
            z.bank=b;z.save={b<0?-280.f:0,b>0?280.f:0};
            store(z);
        }
    }else if(p.x==-2){
        assert(!time);
        for(int x=3892;x<=3908;x++){
            State z=seed({x,18,0,0,0,0,0});
            z.be=z.bw=12;z.hop=3;
            store(z);
        }
    }else store(seed(p));
 }

 void audit(int who,int n,Root r,Partition p,Grid* required0=nullptr,istream& in=cin){
    Grid temp;
    testing=true;work=&temp;work->p=p;filter=nullptr;
    reverse=live=false;time=1;lim=2;layers.resize(3);
    required=required0;
    vector<State> src,dst;
    auto& m=layers[1];
    m.reset();witnessTime=r.t0;store(seed(r));src=m.a;
    assert(!src.empty());
    for(int i=1;i<=n;i++){
        Obs v;v.read(in);witnessTime=i+r.t0;
        m.reset();live=false;
        for(auto b:src)from(b);
        dst.clear();
        if(v.x>=GO&&live&&i==n&&kind==1)return;
        for(State a:m.a)if(v.match(a))dst.push_back(a);
        if(dst.empty()){
            cerr<<"case "<<who<<" step "<<i<<" branches "<<m.a.size()<<endl;
            for(auto s:src)show(s);
            cerr<<"need "<<v.x<<" "<<v.y<<" r "<<setprecision(10)<<v.rx<<" "<<v.ry<<" vel "<<v.u<<" "<<v.v<<" m"<<v.m
               <<" c"<<v.c<<" q"<<v.q<<" g"<<v.gr<<" j"<<v.h<<" js"<<v.j<<" b"<<v.life<<" bank "<<v.w<<" wb"<<v.wb<<" e"<<v.be<<" w"<<v.bw<<" flat"<<v.flat<<endl;
            int z=0;for(auto a:m.a)if(a.x==v.x&&z++<10)show(a);
            exit(12);
        }
        src.swap(dst);
    }
    assert(!required0);
 }
 struct Tape{
    K digest=0;size_t alive=0,total=0,peak=0;
 };
 Tape compute(vector<Root> roots,Partition p,int lim0,Grid* prev,Grid* self){
    filter=prev;work=self;work->p=p;
    layers.clear();layers.resize(lim0+1);
    lim=lim0;reverse=false;time=0;live=false;last=0;
    for(auto r:roots)if(!r.t0)inject(r);
    Tape tally{};
    auto now=[](){return chrono::steady_clock::now();};
    auto start=now();
    for(time=1;time<=lim;time++){
       auto &s=layers[time-1];s.slots={};s.slots.shrink_to_fit();
       for(auto& b:s.a)from(b);
       for(auto r:roots)if(r.t0==time)inject(r);
       tally.total+=s.a.size();
       tally.peak=max(tally.peak,s.a.size());
       if(debug&&(time%5==0||time+2>lim||time==last)){
          cerr<<"P"<<level<<" t"<<time<<" "<<s.a.size()<<" sum "<<tally.total<<" last "<<last
          <<" sec "<<chrono::duration<double>(now()-start).count()<<endl;
       }
       if(tally.total>48000000||s.a.size()>6000000){cerr<<"space guard"<<endl;exit(8);}
       if(last&&trace)break;
    }
    if(!last)return tally;
    reverse=true;
    for(time=trace?last:lim;time>=1;--time){
       auto &s=layers[time-1];
       vector<K> keep;
       int xl=9000,xh=0;
       float best=-1e9;int pathNode=-1;
       for(size_t i=0;i<s.a.size();i++){
           live=false;from(s.a[i]);
           if(live){
              keep.push_back(s.keys[i]);xl=min(xl,s.a[i].x);xh=max(xh,s.a[i].x);
              auto &v=s.a[i];float rate=v.x+max(v.u.h,v.save.h)*.2f;
              if(trace&&rate>best){best=rate;pathNode=int(i);}
           }
       }
       if(trace){
           assert(pathNode>=0);want=s.keys[pathNode];
           cerr<<time-1<<" ";show(s.a[pathNode]);
       }
       work->live[time-1].create(keep.size());
       for(K k:keep){work->live[time-1].add(k);tally.digest=(tally.digest^k)*1099511628211ull;}
       tally.alive+=keep.size();
       if(debug&&(time%5==0||time+2>lim))cerr<<" b"<<time-1<<" "<<keep.size()<<"/"<<s.a.size()<<" x"<<xl<<".."<<xh<<endl;
       s=Map();
    }
    return tally;
 }
};
int main(int argc,char**argv){
    init();
    int h=argc>1?atoi(argv[1]):52;
    int n=argc>2?atoi(argv[2]):1;
    Root r={3896,0,0,-1,0,0,1};
    if(argc>3)r.x=atoi(argv[3]);
    if(argc>4)r.atk=atoi(argv[4]);
    vector<Partition> ladder={
      {1,8*Q,0,0},{1,4*Q,64,0},{1,2*Q,32,128},{1,Q,16,64},
      {2,Q,8,32},{4,Q/2,4,16},{8,Q/4,2,8},{16,Q/8,1,4},
      {32,Q/16,1,4},{64,Q/32,1,4}
    };
    if(!h){
       Search solver;solver.level=n;
       int who=0,m,total=0;
       while(cin>>m>>r.x>>r.atk>>r.boost>>r.move>>r.wsr>>r.life>>r.st){
           solver.audit(who++,m,r,ladder.at(n));total+=m;
       }
       cout<<"pass "<<who<<" "<<total<<"\n";return 0;
    }
    assert(h>0&&h<MAXT);
    vector<Root> roots;string challenge;
    if(r.x==0){
        int size;cin>>size;
        while(size-->0){cin>>r.t0>>r.x>>r.atk>>r.boost>>r.move>>r.wsr>>r.life>>r.st;assert(cin);roots.push_back(r);}
        challenge=string(istreambuf_iterator<char>(cin),istreambuf_iterator<char>());
    }else if(r.x==-3){
        roots.push_back({-2,0,0,0,0,0,0});
        roots.push_back({-1,0,0,0,0,0,0,6});
    }else{if(r.x==-1)r.t0=6;roots.push_back(r);}
    assert(!roots.empty());
    auto g=make_unique<Grid>();
    Search s;s.debug=true;
    for(int i=argc>5?atoi(argv[5]):0;i<n;i++){
       s.level=i;
       auto next=make_unique<Grid>();
       s.calls=s.merged=0;
       s.trace=argc>6&&i+1==n;
       auto q=s.compute(roots,ladder.at(i),h,g->p.x?g.get():nullptr,next.get());
       g=move(next);
       istringstream stream(challenge);
       int test_count=0,m;
       while(stream>>r.t0>>m>>r.x>>r.atk>>r.boost>>r.move>>r.wsr>>r.life>>r.st){
           assert(s.last&&m+r.t0<=h);
           Search test;test.level=i;test.audit(test_count++,m,r,ladder.at(i),g.get(),stream);
       }
       cout<<i<<" first "<<s.last<<" cells "<<q.total<<" peak "<<q.peak<<" keep "<<q.alive<<" visits "<<s.calls<<" accepted "<<s.merged<<" digest "<<q.digest<<" traced "<<test_count<<endl;
       if(!s.last)break;
    }
}
~~~~~~

<a id="src-spawn-py"></a>
## spawn.py

[回到本节](README.md)

~~~~~~python
"""An independent clean-origin price with the same motion/range code.
Changes the abstract initial set, never simulator state or gameplay.
"""
import argparse,subprocess,json,tempfile
from pathlib import Path
from price_passage import HOME,ROOT,need,read,sha,wslpath,SOURCE,FLAGS,ask
from data import plan,words,runs,req
from reentry import menu
def actual():
    pre,_=plan(ROOT/'fork1/kemap/3896_0_0_0.head',words())
    # Witness a real release into first Normal. Distinct bindings.
    jobs=[]
    for k in ('','R,D,X','U,Z','L,G','J,R','K,G,D'):
        for i in (0,31,66,67,68):
            tail=[] if not i else [str(i)+(','+k if k else '')]
            jobs.append(dict(req(pre+menu+tail),stop_on_death=False))
    r=iter(runs(jobs));results=[]
    for _ in range(6):
        depart,a,b,e,nextstep=[next(r) for j in range(5)]
        p=e['player']
        need(all(v['player']['Position']==[3896,-3048] and v['player']['Speed']==[0,0] and
                 v['player']['movementCounter']==[0,0] and v['time']==e['time'] for v in (a,b,e)),'entry motion')
        need(a['player']['StateMachine.State']==b['player']['StateMachine.State']==14 and
             e['time']==depart['time']+31*170000 and nextstep['time']==e['time']+170000 and
             [q[1] for q in e['events'] if q[1] in ('save_quit','reenter')]==['save_quit','reenter'],'entry time')
        need(p['StateMachine.State']==0 and p['hopWaitX']==0 and p['Dashes']==1 and
             not p['AutoJump'] and p['currentLiftSpeed']==[0,0] and p['DashDir']==[0,0] and
             all(p[q]<=0 for q in ('wallSpeedRetentionTimer','forceMoveXTimer','wallBoostTimer',
                        'dashCooldownTimer','dashAttackTimer','varJumpTimer','liftSpeedTimer')),'unclean spawn')
        results.append(e['digest'])
    return results
def run():
    digests=actual()
    pattern='    if(p.x==-1){'
    code=SOURCE.read_text(encoding='utf8')
    need(code.count(pattern)==1,'wrong abstract entry')
    # Include every grace value. First floor check reestablishes it.
    code=code.replace(pattern,"""    if(p.x==-4){
       for(int g=0;g<=5;g++){
           State a{};a.center(3896);a.yy={0,0};a.m=NORM;a.q=1;a.gr=g;store(a);
       }
    }else if(p.x==-1){""")
    with tempfile.TemporaryDirectory(dir=HOME)as t:
        f=Path(t)/'spawn.cpp';b=f.with_suffix('');f.write_bytes(code.encode())
        subprocess.run(['wsl.exe','--exec','g++',*FLAGS,wslpath(f),'-o',wslpath(b)],check=True,timeout=75)
        out=ask(b,[30,5,-4,0,1],'',250).splitlines()
        need(out and ' first 0 'in out[-1],'open spawn bound: '+out[-1])
        return dict(code=sha(f),base=sha(SOURCE),digests=digests,passes=out,spawn=31,postSave=30+31-2)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    args=p.parse_args();data=run();target=HOME/'price-spawn.json'
    if args.write:target.write_bytes((json.dumps(data,indent=1)+'\n').encode())
    need(data==read(target),'changed')
    print(data['passes'],'save family',data['postSave'])
~~~~~~
