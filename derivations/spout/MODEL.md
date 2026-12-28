# spout · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Spout.lean](Spout.lean)

- [check11.py](#src-check11-py)
- [clock11.py](#src-clock11-py)
- [east.cpp](#src-east-cpp)
- [pay11.py](#src-pay11-py)
- [scan11.py](#src-scan11-py)
- [verify_spout.py](#src-verify-spout-py)
- [well11.py](#src-well11-py)

<a id="src-check11-py"></a>
## check11.py

[回到本节](README.md)

~~~~~~python
"""Positive and adversarial local receipts using our own official room 11
entry. No sample is used to restrict the unconditional tables."""
from clock11 import *
from run_reed import wslpath
from calibrate8 import f,rightful,recheck
def get():
    d,run,inputs,src=rightful.chapter()
    state=d/'11.state';snapshot=read(state);target=d/'11.plan';plan=read(target)['inputs']
    init=snapshot['frame'];offset=init-read(f.START)['frame'];raw=f.sim.expand(plan)
    need(plan in inputs and [i for i,k,v in run['events']if k=='entered'and v=='11']==[init],'entry')
    def runs(items):return f.runs([dict(state=wslpath(state))]+items)[1:]
    q,=runs([dict(inputs=plan,time=True,track=['ZipMover'],stop_on_room=False)])
    index=offset+len(raw)
    t0=run['times'][offset-1]
    need(q['events'][-1][1:]==['room','12'] and q['time']==146*170000 and
         q['frames']==run['frames'][offset:index] and q['times']==[i-t0 for i in run['times'][offset:index]],'movie')
    cars=sorted(q['tracked'].values(),key=lambda k:k[0][1])
    need(len(cars)==2 and all(all(r[1:]==v[0][1:]for r in v) for v in cars),'old ride')
    cut=next(q['times'][i]//170000 for i,row in enumerate(q['frames'])if row[1]<=3571)
    setup=f.sim.compress(raw[:q['times'].index(49*170000)])
    r,=runs([dict(batch=[dict(inputs=setup+[str(k)+',R,J','100,R,G,U'],
          time=True,track=['ZipMover'],player=True) for k in range(1,16)])])
    traces=[]
    for k,o in enumerate(r['results'],1):
        need(o['ok']and not o.get('warnings'),'proposal')
        motor,=[l for l in o['tracked'].values() if l[0][1]==3736]
        dates=[t//170000 for t in o['times']];p=o['frames']
        contact=[(t,w[1:5])for t,w in zip(dates,p,strict=True)if len(w)>5 and w[5]=='Climb']
        motion=[t for t,w in zip(dates,motor,strict=True)if w[2]!=-2560]
        ts=min(motion,default=0)
        first=contact[0][0] if contact else 0
        if ts:
            need(ts==96 and first==86 and all(w[2]==-2560 for t,w in zip(dates,motor)if t<96),'start')
        detail=[[t,u[2],w[1:6]]for t,w,u in zip(dates,p,motor)if t in (86,95,96,105,120)]
        traces.append([k,o['stop'],first,ts,detail])
    need([i for i,_,_,u,_ in traces if u]==list(range(2,10)),'active controls')
    player=next(g for g in snapshot['entities']if g['type']=='Celeste.Player')
    kind,=[o['f']['state']for o in player['c']if o['type']=='Monocle.StateMachine']
    b={**player['f'],'StateMachine.State':kind}
    hist=[recheck.state(b,0)]
    requests=[];indices=[]
    for j,button in enumerate(raw):
        t=q['times'][j]//170000
        if t>cut or (j and q['times'][j]==q['times'][j-1]):continue
        for k,v in enumerate(dict.fromkeys([button,'','R','L','L,G','R,G','R,J,K','L,J,K','L,G,J,K','R,G,J,K',
                                             'L,D,X','R,U,Z','U,X','R,G,U','L,Z,J','G,U','R,X','L,X'])):
            requests.append(dict(inputs=f.sim.compress(raw[:j]+[v]),rows='last',time=True,player=True))
            indices.append((j,t,k))
    res=runs([dict(batch=requests[i:i+90])for i in range(0,len(requests),90)])
    pairs=[];spring=[];hot=0;cross=0
    for a,(j,t,k) in zip((o for g in res for o in g['results']),indices,strict=True):
        need(a['ok'] and not a.get('warnings'),'challenge')
        if not k:need(a['frames'][-1]==q['frames'][j]and a['time']==170000*t,'check')
        if a['stop']=='death':continue
        need(a['stop']=='done' and a['time']==t*170000,'scope')
        pre=hist[t-1];p=a['player'];nxt=recheck.state(p,1,pre)
        if not k:
            need(len(hist)==t,'order');hist.append(nxt)
        if p['varJumpSpeed']==-185 and p['varJumpTimer']==.2:spring.append(t)
        hot+=int(p['Speed'][1]<-120.008)
        cross+=int(nxt[1]<=3571)
        pairs.append(([0]+pre[1:],nxt))
    return dict(film=src+[sh(state),sh(target)],entry=t0//170000,paid=146,cut=cut,reach=cross,hot=hot,
            springs=spring,offers=traces,base=setup,count=len(pairs),distinct=len(set(tuple(u+v)for u,v in pairs))),pairs
def check(d):
    a,pairs=get()
    q=d/'probe.cpp';data=d/'pairs';exe=d/'probe';w=ground(d)
    data.write_bytes((''.join(' '.join(map(str,t))+'\n'for row in pairs for t in row)).encode())
    q.write_bytes((kernel()+'''
static bool hit(int,int,A){return false;}
int main(int c,char**v){
    require(c==3,"grid checks");Map m;ifstream z(v[1]),h(v[2]);m.read(z);
    auto k=make_unique<Game>(m,110,393248);k->start.exact=k->prepared.exact=k->swept.exact=true;
    k->probes(h);
}
''').encode())
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',q,'-o',exe,capture=False)
    try:note=wsl(exe,w,data).strip()
    except subprocess.CalledProcessError as e:
        print(e.stderr[:560]);raise
    need(note=='2 tested '+str(a['count']),'checks')
    return dict(**a,signature=sh(data),test=sh(q))
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=S11)as root:
        a=check(Path(root));print({k:v for k,v in a.items()if k not in ('base','offers','film')})
~~~~~~

<a id="src-clock11-py"></a>
## clock11.py

[回到本节](README.md)

~~~~~~python
"""The first real influence, the last direct contact, and the pointer.
All dates are local paid player reads, not submitted input offsets."""
from well11 import *
from fractions import Fraction as R
import scan11
sys.path.insert(0,str(P/'aqueduct'))
import verify_aqueduct as aq
def calendar():
    need(cert('capstan')['physics']==aq.spill.portals.timer(),'controller hashes')
    old=cert('gantry')['physical']['timing']
    script=P/'gateway/zipaudit.ps1'
    need(sh(script)==old['script'] and cert('spindle')['timing']['waits']==[6,9,10,12,30],'motor recipe')
    a=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(script)],text=True,capture_output=True,check=True,timeout=25).stdout)
    e=[R(z['e'])for z in a if z['s']==2]
    dt=R(cert('switchback')['physics']['dt']);eps=R(1,64)
    need(len(e)==31 and e[0]==0 and e[30]==1,'stroke')
    out={}
    for span in [56,64,136]:
        v=[x*span for x in e]
        low=[math.ceil(x-eps-R(1,2))for x in v]
        high=[math.floor(x+eps+R(1,2))for x in v]
        speed=[0]+[math.ceil((v[i]-v[i-1]+2*eps)/dt)for i in range(1,len(v))]
        need(all(high[i-1]<=low[i]and v[i]-v[i-1]>2*eps for i in range(1,31)),('stroke order',span))
        if span==136:
            # The 136 horizontal ancestor stores LiftBoost, capped at 250,
            # not the raw speed. Our 56/64 rows retain the raw ceiling.
            need([[r[1],r[2],r[6]]for r in old['samples']]==
                 [[x,y,min(250,g)]for x,y,g in zip(low,high,speed)],'calibration')
        else:out[str(span)]=dict(low=low,high=high,speed=speed)
    need(out['56']['high'][4]<=1 and out['64']['high'][1]==0 and
         max(out['64']['speed'][:7])<=80,'launch')
    return out
def scan(a,v):
    out={}
    for k,opt in scan11.tasks.items():
        r=v[k];l,n,b=opt.split(',');w=r['rows'];t=w[-1][0]
        need(r['source']==a[-1]and r['key']==opt and r['head'][:3]==[ord(l),int(n),int(b)],'scan parameters')
        need([z[0]for z in w]==list(range(1,1+t)) and len(w)<=int(n) and
             all(len(z)==13 and not z[11] and bool(z[10])==(z[0]==t)for z in w),'early handoff')
        for i in (1,2,3,4,5):
            last=w[-1][i]
            need(0<last<=t and [z[i]for z in w]==[0 if u<last else last for u in range(1,t+1)],'event first')
        for i in (6,7,8,9,12):
            need([z[i]for z in w]==sorted([z[i]for z in w],reverse=i!=6),'ordered maxima')
        need(w[4][12]>2416,'immediate return')
        out[k]=w[-1][:6]+[w[4][12]]
    need(out=={'wide':[62,39,38,39,43,61,2418],'normal':[62,39,39,39,43,61,2418],
         'wall':[65,42,42,42,46,64,2418],'fine':[63,40,39,40,43,61,2418]},('lane signatures',out))
    return out
def geo():
    _,r,a,F=atlas()
    z=r['11']
    need(z['x']==3352 and z['width']==408 and z['y']==-2680 and z['height']==264
        and a['11']['windPattern']=='None' and not a['11'].get('space',False)
        and all(b['type']=='cameraTargetTrigger' for b in z['triggers']),'eleven')
    cars=sorted([o['x'],o['y'],o['width'],o['height'],*o['nodes']] for o in z['entities']if o['type']=='zipMover')
    need(cars==cert('ridge')['terrain']['moving']['zipMover'][:2],'vehicles')
    need(box(3752,-2560,8,160)<=F and box(3648,-2560,8,160)<=F,'lower walls')
    # At acquisition: only exact contact, floor absent, no vertical
    # correction at X=3732 in the entire initial rising stroke.
    need(not box(3728,-2644,8,90)&F,'vertical channel')
    need(box(3752,-2640,8,80)<=F,'east roof')
    # First five player updates may not pass a lethal lower cutoff
    # without being represented in the table.
    need(2680-279==2401 and 2416-4-11==2401,'bottom')
    # Tilted old approach from 10: give six per tick even though
    # the roof is far past all possible pre-activations here.
    n=0
    for shift in (0,1):
        for x in range(3358,3364):
            for g in range(2395,2581):
                n+=1
                need(box(x-4,-g-6,8,6)&F or (
                    x+4>3360+shift and x-4<3384+shift and g<2504 and g+6>2480),'west slit')
    need(2434+6*5<2470 and 2434+6*17<2580 and 17-(6+8)+1==4 and 3364-3358>5,'west calendar')
    return dict(vehicles=cars,footTests=n,west=18)
def attached():
    # Acquisition itself, then fourteen further reads.
    dist=[0];fees=[];dt=R(cert('switchback')['physics']['dt'])
    for e in range(1,16):
        speed=R(325) if e<=12 else R((325+40*(e-12))*1201,1000)
        columns=math.ceil(speed*dt+R(1,100000))
        fees.append(columns);dist.append(dist[-1]+columns+5)
    need(fees[:14]==[6]*12+[8,9] and dist[14]==159 and 3732-dist[14]>3571,'forced aperture')
    return dict(x=3732,fees=fees,dist=dist)
def moving(m,span=12,cheap=6,margin=1):
    # i=1 at date start+8; pre-move voluntary lift observation and
    # all cumulative physical movements under the same clock.
    v=[]
    for j in range(1,span+1):
        cap=2560+m['high'][j]+(margin if j==1 else 5)
        rise=sum(4001 if i<=cheap else 5000 for i in range(j,span+1))
        v.append([j,cap,rise,1000*cap+rise])
    return v
def local(sc,cal,car):
    up=cal['64']
    rows=moving(up)
    high=max(z[-1]for z in rows)
    need(high<2616000,('admit early',high))
    prices={}
    for k in ['wide','normal','wall']:
        stop,arm,_,_,gp,_,floor=sc[k]
        # Through arm+19 the last g_0 buyer has at most 12
        # updates after the ZipMover's 6 decrement ticks + coroutine yield.
        need(gp>=arm+4 and gp<arm+8 and floor>2416,'pointer date')
        pointer=gp+1+next(i for i,n in enumerate(car['dist'])if n>=car['x']-3571)
        pulse=arm+8+len(rows)
        must=min(stop,pointer,pulse)
        need(must>=arm+20,'first ascent')
        prices[k]=[stop,pointer,pulse,must,must+11-1,must+11-1+40]
    return dict(rows=rows,maxH=high,prices=prices)
if __name__=='__main__':
    cal=calendar();print(cal['64']['high'][:13],cal['64']['speed'][:13])
    print(geo());car=attached()
    v={k:read(scan11.file(k))for k in scan11.tasks}
    sc=scan([v['wide']['source']],v);print(sc)
    print(local(sc,cal,car))
~~~~~~

<a id="src-east-cpp"></a>
## east.cpp

[回到本节](README.md)

~~~~~~cpp
#include "kernel.inc"
// Eastern 11 from 10a. Give any approach from outside this sector
// an early acceptance, and never rely on a disappearing crumble.
static int t=0,first=0,grab=0,upper=0,arm=0,contact=0;
static int high=0,west=4000,wfree=4000,sw=4000,win=0,bottom=4000;
static bool hit(int stage,int key,A p){
    if(!t)return false;
    int f=key/W%Y,x=3480+key%W,g=2680-f,q=key/N;
    if(!stage)bottom=min(bottom,g);
    if(x<=3571||g>=2660){
        win++;
        return true;
    }
    if(g>=2515&&(x>=3726||g>=2549)&&!first)first=t;
    if(g>=2518&&x>=3732&&x<=3756&&!contact)contact=t;
    if(!stage){
        if(g>=2518&&x>=3732&&x<=3756&&!arm)arm=t;
        if(g>=2554&&g<2560&&(x==3732||x==3756)&&normal(q)&&rate(q)<=3&&!grab)grab=t;
        if(g>=2616&&!upper)upper=t;
        high=max(high,g*1000+max(0,2*int(p.cred)-1000));
        if(g>=2520)west=min(west,x);
        if(g>=2584)wfree=min(wfree,x);
        if(g>=2616)sw=min(sw,x);
    }
    return false;
}
int main(int argc,char**argv){
    require(argc==5,"grid lane horizon mode");Map m;ifstream in(argv[1]);m.read(in);
    char l=*argv[2];int n=atoi(argv[3]),mode=atoi(argv[4]);
    require(m.bx==3480&&m.by==-2680&&m.room==2&&n<=100,"parameters");
    auto a=make_unique<Game>(m,n,mode);Game& e=*a;
    e.prepared.stage=1;e.swept.stage=2;
    e.start.exact=e.prepared.exact=e.swept.exact=mode&262144;
    A v{};v.clk=1;v.lease=12;v.rx=v.lx=v.cred=500;
    if(l=='R'){v.clk=12;e.start.add(adr(m.sx,m.sy,1),v);}
    else{
        require(l=='I'||l=='A'||l=='W',"lane");
        if(l!='W')v.attack=18;
        if(l!='A'){v.saveL(INF);v.saveR(INF);}
        for(int x=m.left;x<=m.right;x++)e.start.add(adr(x,m.foot,36),v);
    }
    vector<array<int,13>> days;
    while(t<n&&!e.won&&!win){
        t++;e.advance();
        days.push_back({t,arm,first,contact,grab,upper,high,west,wfree,sw,win,int(e.won),bottom});
    }
    cout<<int(l)<<" "<<n<<" "<<mode<<" "<<e.rows<<endl;
    for(auto row:days){for(auto k:row)cout<<k<<" ";cout<<endl;}
}
~~~~~~

<a id="src-pay11-py"></a>
## pay11.py

[回到本节](README.md)

~~~~~~python
from clock11 import *
def bill(q,s,g,body=6):
    root=cert('aqueduct')['bill']
    r=cert('runnel')['upperRooms'];tb=cert('thimble')['bill']
    lanes=q['prices']
    east=lanes['wide'][-1]
    need(east==109 and lanes['normal'][-1]==109 and lanes['wall'][-1]==112,'upper corridor')
    need(s['wide'][-1]>2416 and body>=6,'return to 10a too early')
    need(tb['narrow']==min(tb['side']['prices'])+80==170 and r['four']==186 and r['more']==185,'through side')
    direct=min(east,r['reloadBody']+40)+min(tb['narrow'],r['four'],r['more'])
    need(r['side']['floor']==min(t[-1]for t in r['side']['broad'])==56 and r['retreat']==273,'retreat inputs')
    leave=min(80+body,3*37)+57+min(56+80,4*37)
    through=min(direct,leave)
    need([through,direct,leave]==[279,279,279],'east price')
    h=tb['tail']
    need(h['E']==[487,493,521] and h['W']==[608,608] and h['tape10']==115 and
         h['earlyDoors']==[3,4,4,17] and tb['westWall']['body']==[23,12],'tape parent')
    def tail(a):
        return [a+through+47,a+326,h['E'][2]]
    post=tail(tb['legs']['open']);cold=tail(tb['legs']['cold'])
    pre=min(2*40+23+g['west'],4*37)
    alt=[121+min(post),pre+148+345]
    rails=[min(post),min(alt)]
    need([pre,post,cold,alt]==[121,[493,493,521],[496,496,521],[614,614]],'tape')
    v={k:root[k]for k in ['first6','mid','first9','fork','segment','upper']}
    base=v['first6']+v['mid']
    need(base==v['first9']==1244 and [base+d for d in v['segment']]==v['fork'],'first choice')
    after=[a+b for a,b in zip(v['segment'],rails,strict=True)]
    E,W=[base+k for k in after]
    need([E,W]==[1894,2017],'global')
    return dict(**v,direct=direct,leave=leave,through=through,post=post,cold=cold,pre=pre,alt=alt,tail=rails,
        after9=after,lower=E,west=W,ms=17*E,westMs=17*W,gap=v['upper']-E,optimal=False)
def guards(b):
    base=cert('aqueduct')
    seal=aq.turns.gt.windows(b)
    # The same strict replacements; suffix prices are not charged
    # against the stored approach deadline.
    need([b[k]for k in ['mid','segment','fork']]==[base['bill'][k]for k in ['mid','segment','fork']],
          'new matching conditions')
    old=aq.turns.signatures(base['bill'])
    need(old==base['safety'],'matches')
    return dict(windows=seal,matched=old['onlyMatched'],scope=old['condition'],count=old['counts'])
if __name__=='__main__':
    a={k:read(scan11.file(k))for k in scan11.tasks}
    s=scan([a['wide']['source']],a);q=local(s,calendar(),attached())
    b=bill(q,s,geo());print(b);print(guards(b)['windows']['early'])
~~~~~~

<a id="src-scan11-py"></a>
## scan11.py

[回到本节](README.md)

~~~~~~python
from well11 import *
import argparse
tasks={'wide':'I,74,393248','normal':'A,74,393248','wall':'W,74,393248','fine':'I,74,262176'}
def file(k):return S11/('sheet-'+k+'.json')
def run(keys,write):
    with tempfile.TemporaryDirectory(dir=S11)as p:
        a=build(Path(p))
        for k in keys:
            v=scan(a,tasks[k])
            w=(json.dumps(v,indent=1)+'\n').encode()
            if write:file(k).write_bytes(w)
            need(file(k).read_bytes()==w,('rebuild',k))
if __name__=='__main__':
    c=argparse.ArgumentParser()
    c.add_argument('--write',action='store_true');c.add_argument('keys',nargs='*')
    t=c.parse_args();run(t.keys or list(tasks),t.write)
~~~~~~

<a id="src-verify-spout-py"></a>
## verify_spout.py

[回到本节](README.md)

~~~~~~python
"""Recompute the 11 certificate with all ancestry and sensitivity tests.
scan11.py regenerates the four more expensive independent grid histories."""
from pay11 import *
import clock11,pay11,check11,copy,argparse,well11
def ancestry():
    parent=cert('aqueduct')
    need(aq.ancestry()==parent['parents'],'precedents')
    for k,h in parent['files'].items():need(sh(P/'aqueduct'/k)==h,('parent',k))
    for m in [scan11,clock11,pay11,check11,well11]:need(Path(m.__file__).parent==S11,'path')
    return dict(**parent['parents'],aqueduct=sh(P/'aqueduct'/'certificate.json'))
def logic():
    cmd=[ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-DwarningAsError=true',S11/'Spout.lean']
    v=subprocess.run(cmd,timeout=90,capture_output=True,encoding='utf8',check=False)
    rows=v.stdout.splitlines()
    if v.returncode:print(v.stdout[:600],v.stderr[:200],flush=True)
    names='cover grows last reject short passage eastExit twoDoors via11 ordinary alternative total'.split()
    need(v.returncode==0 and not v.stderr and not any(x in v.stdout for x in ('sorryAx','ofReduceBool'))
        and len(rows)==len(names)and all(z.startswith("'Spout."+k+"'")for z,k in zip(rows,names)),'Lean')
    return rows
def reject(a,v,sc,cal,car,q,g,b):
    records={}
    def trap(k,r,f):
        try:f()
        except ValueError as e:
            need(r in str(e),('wrong target',k,e))
            records[k]=str(e)[:96];return
        raise ValueError('accepted '+k)
    for idx,col,val,r in [(4,12,2416,'immediate return'),(59,10,1,'early handoff'),(38,1,0,'event first')]:
        w=copy.deepcopy(v);w['wide']['rows'][idx][col]=val
        trap('wide:'+str(idx),r,lambda:scan(a,w))
    w=copy.deepcopy(v);w['normal']['source'][2]='changed'
    trap('grid','scan parameters',lambda:scan(a,w))
    u=copy.deepcopy(sc);u['wide'][4]-=1
    trap('tether','pointer date',lambda:local(u,cal,car))
    x=copy.deepcopy(car);x['dist'][14]=161
    trap('distance','first ascent',lambda:local(sc,cal,x))
    trap('retreat','return to 10a too early',lambda:bill(q,sc,g,5))
    bad=dict(g,west=17)
    trap('west','tape',lambda:bill(q,sc,bad))
    trap('clock','ordinary',lambda:guards(dict(b,west=2193)))
    m=cal['64']
    changed=[max(z[3]for z in moving(m,**kw))for kw in (dict(span=13),dict(cheap=5),dict(margin=5))]
    need(changed==[2620006,2616005,2619006],'loose controls')
    return dict(caught=records,relaxed=changed)
def verify():
    links=ancestry()
    data={k:read(scan11.file(k))for k in scan11.tasks}
    with tempfile.TemporaryDirectory(dir=S11)as tmp:
        d=Path(tmp)
        a=build(d)
        s=scan(a,data);g=geo();cal=calendar();c=attached()
        q=local(s,cal,c)
        b=bill(q,s,g);times=guards(b)
        fails=reject(a,data,s,cal,c,q,g,b)
        print(q['maxH'],q['prices']['wide'],b['post'],b['alt'],flush=True)
        tests=check11.check(d)
        need([tests[k]for k in ('entry','paid','cut','count','distinct','reach','hot')]==
             [2298,146,107,1875,411,17,699] and tests['springs']==[18]*7,'local receipts')
    loc='well11.py east.cpp scan11.py clock11.py pay11.py check11.py Spout.lean verify_spout.py'.split()
    loc+=[scan11.file(k).name for k in scan11.tasks]
    return dict(parents=links,files={k:sh(S11/k)for k in loc},logic=logic(),geometry=g,scans=s,motors=cal,
                tether=c,contact=q,bill=b,safety=times,reject=fails,history=tests,liveAdvanced=False)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    t=p.parse_args();v=verify()
    out=S11/'certificate.json'
    w=(json.dumps(v,ensure_ascii=False,indent=1)+'\n').encode()
    if t.write:out.write_bytes(w)
    need(out.read_bytes()==w,'certificate mismatch')
    print('verified',v['bill']['ms'],v['bill']['westMs'],len(v['logic']),len(v['reject']['caught']))
~~~~~~

<a id="src-well11-py"></a>
## well11.py

[回到本节](README.md)

~~~~~~python
"""Full frozen eastern lift including all first contacts.
Only a surface paid from the actual inlet can start the motor."""
from pathlib import Path
import sys
S11=Path(__file__).resolve().parent
sys.path.insert(0,str(S11.parent/'runnel'))
from core import *
from config import atlas,box
def ground(p):
    _,r,a,F=atlas()
    x,y=3480,-2680;z=r['11']
    actors=sorted((e['type'],e['x']-x,e['y']-y,e.get('width',0),e.get('height',0)) for e in z['entities']if
        e['x']>=x and not e['type'].startswith(('spikes','strawberry','wire')))
    need(actors==[('crumbleBlock',176,64,40,0),('jumpThru',224,248,24,0),
        ('spring',192,224,0,0),('zipMover',256,120,16,32)],actors)
    F=F|box(3736,-2560,16,32)
    z=['2 3480 -2680 228 244 259 240 248 0 0','1 224 248 24 5','0','1 184 218 16 6','1 176 64 40 8']
    for j in range(-3,41):
        z.append(''.join('1'if (x//8+i,y//8+j)in F else'0'for i in range(-3,43)))
    g=p/'frozen'
    g.write_bytes(('\n'.join(z)+'\n').encode());return g
def kernel():
    s=monitor()
    def sub(a,b):
        nonlocal s
        need(s.count(a)==1,('source',a));s=s.replace(a,b)
    sub('Y=216','Y=304');sub('array<string,33>', 'array<string,44>')
    sub('if(f>195||','if(f>279||');sub('y<196','y<280')
    sub('auto cut=[&](A h,int v){','auto cut=[&](A h,int v){v=INF;')
    sub('h.late=min(6,int(h.late));','h.late=min(22,int(h.late));')
    sub('if(a.spring){','if(a.spring&&!locked(q)&&!up(q)&&!diag(q)){')
    return s
def build(p):
    g=ground(p)
    inc=p/'kernel.inc';inc.write_bytes(kernel().encode())
    src=S11/'east.cpp';e=p/'east'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,src,'-o',e,capture=False)
    return e,g,[sh(k)for k in (g,inc,src)]
def scan(a,key):
    t=time.monotonic()
    try:raw=wsl(*a[:2],*key.split(','))
    except subprocess.CalledProcessError as e:
        print(e.stderr[:500]);raise
    rows=[list(map(int,s.split()))for s in raw.splitlines()];head=rows.pop(0)
    end=rows[-1];day=end[1]
    print(key,head,end,'arm+7',rows[min(len(rows),day+7)-1],round(time.monotonic()-t,2),flush=True)
    return dict(head=head,rows=rows,key=key,source=a[-1])
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=S11)as p:
        e=build(Path(p))
        for key in sys.argv[1:]:
            v=scan(e,key)
            for row in v['rows']:
                if row[0]%4==0 and row[0]>=36:print(*row,flush=True)
~~~~~~
