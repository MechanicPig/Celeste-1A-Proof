# runnel · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Runnel.lean](Runnel.lean)

- [account.py](#src-account-py)
- [approach.cpp](#src-approach-cpp)
- [check_runnel.py](#src-check-runnel-py)
- [controls.py](#src-controls-py)
- [core.py](#src-core-py)
- [harp.cpp](#src-harp-cpp)
- [harp.py](#src-harp-py)
- [pair.py](#src-pair-py)
- [pillar.cpp](#src-pillar-cpp)
- [pillar.py](#src-pillar-py)
- [scans.py](#src-scans-py)
- [shape.py](#src-shape-py)
- [stage4.py](#src-stage4-py)
- [summit.py](#src-summit-py)

<a id="src-account-py"></a>
## account.py

[回到本节](README.md)

~~~~~~python
"""First cut to last cut with tape and re-entry branches left in."""
from core import *
from summit import sealclock
from config import atlas,box
def tolls(g):
    # Free reset-to-1 arcs remain in the graph. Once traversed they
    # require at least 15 paid doors to the late district.
    s=sealclock.steps
    points=[s(g,x,y)for x,y in [('1','10a'),('1','12'),('10','11z'),
         ('11:E','11z'),('11z','12'),('11z','end'),('10','10a'),('12','11z')]]
    need(points==[15,17,2,1,5,7,2,2],'door protection')
    loop=[v for v in g['11:E']if v!='12'and '11:E'in g[v]]
    short=[v for v in g['10'] if '11z'in g[v] and v!='10a']
    need(loop==['10a']and short==['11:W'],'exceptional return')
    thin=cert('sieve')['upperRooms']['geometry']['sockets']
    def walks(u,k):
        if k==0:return [[u]]if u=='end'else []
        return []if u=='end'else [[u]+p for v in g[u]for p in walks(v,k-1)]
    need([walks('12',i)for i in range(5)]==thin,'other cheap upper exit')
    return dict(distances=points,loop=loop,short=short,rooms=thin)
def first_west(start=14):
    src=cert('keystone')['barrier']
    need(src['earliestRider']==6 and src['earliestMotion']==start and start==14,'first stroke')
    # To rule out crossing 10 before its 21st paid player update:
    # allow reads up to 20 plus two extra zipper updates after waking.
    count=(20+2)-start+1
    d=cert('ridge')['clock']['rail']
    # Reuse 64 as a bound on 48. Allow 2 pixels order/rounding slack.
    need(d[:10]==[0,0,0,1,1,2,3,4,6,7] and count==9,'phase')
    z=d[count]+2
    # Full stroke displacement credited twice, even after giving
    # the top, extra correction space and all hero turns.
    reach=2216+16+z+z+20*6+21
    need(reach<2411,'upper toll')
    q=min(21+40+40,28+40+40,3*37)
    return dict(source=start,steps=count,motion=z,optimistic=reach,rejectThrough=20,toll=q)
def ticket(q):
    old=cert('returngate')['bill'];g=cert('bubblegate')['cut']['adj'];dist=tolls(g)
    need(old['from12ToEnd']==104 and cert('ridge')['bill']['fromFirstE']==345 and
         old['firstTapeRemaining']==429 and cert('keystone')['prices']['WtoE']==121,'old tickets')
    added=first_west()
    from10a=cert('switchback')['bill']['room']
    end=cert('sieve')['bill']['afterE'][0]-from10a-cert('sieve')['bill']['after11']
    early=cert('passage')['bill']['E'][2]
    need([from10a,end,early]==[155,47,484],'ordinary charge')
    # Late cassette: strictly first 12 still to come, OR at least
    # two cameras already owed before that cassette.
    spare=[5*37+old['from12ToEnd']-7*37,37]
    after=from10a+8*37+min(spare)
    E=[from10a+q+end,after,early]
    W=[121+min(E),added['toll']+148+345]
    need(E==[473,481,484]and W==[594,594],'terminal price')
    guards=[[2887-c,sealclock.peak(1201000,c-1+20)] for c in (min(E),min(W))]
    need(all(v[-1]>0 for _,v in guards),'local date')
    return dict(graph=dist,west=added,margin=spare,E=E,W=W,local=guards)
def join(four,pairing):
    # Cost of a last local rebuild from the only fresh spawn. To
    # disallow 25 updates, grant both copies of the entire rail,
    # the high slat band, and unrestricted fast moves.
    need(atlas()[1]['4']['spawns']==[[776,-392]],'spawn in 4')
    max25=394000+16000+21000+25*4001
    need(max25<547000,'reset sky')
    rebuild=28-2+26+40
    a=four['4A']['body'];w=four['4W']['body']
    need(pairing['hands']==[68,68]and all(v[-1][0]==53 for v in pairing['cold']),'handoff')
    rows=[[105,min(w+40,53+40,rebuild,111)],
          [106,min(a+40,w+40,rebuild,111)],
          [111,min(a+40,w+40,rebuild,111)]]
    q=min(sum(z)for z in rows)
    need(q==197,'cross fee')
    return dict(cold=pairing,cap=max25,parts=rows,combined=q)
def sums(four,late,pairing):
    p=cert('reed')['bill'];prev=cert('baton')['bill']['firstSix'][3]
    need(p['prices']==[95,104,105,89,102,112] and p['mid']==603 and prev[3:5]==[91,111],'early')
    costs=p['prices'][:]
    costs[3]=min(40+min(x['body']for x in four.values()),*prev[3:5])
    pair=join(four,pairing)
    extra=pair['combined']-sum(costs[2:4])
    h=sum(costs)+extra;nine=h+603
    fork=[nine+c for c in [142,146]]
    tail=ticket(late['after11'])
    low,west=[t+min(tail[k])for t,k in zip(fork,['E','W'])]
    need([h,nine,fork,low,west]==[610,1213,[1355,1359],1828,1953],'aggregate')
    return dict(prices=costs,interface=pair,extra=extra,first6=h,mid=p['mid'],first9=nine,fork=fork,tail=tail,
             lower=low,west=west,ms=low*17,westMs=west*17,upper=2887,gap=2887-low,optimal=False)
def clock(b):
    p=cert('sieve')['windows']
    need(sealclock.limits()==p and b['west']<=p['uniform']==2192,'ordinary clock')
    need(cert('switchback')['bill']['camera']['all']==15*37 and
         cert('reed')['clocks']['gates']==[[1355,15],[1798,24],[1923,26]],'camera counts')
    # If a tape follows the first 11:E, only bound the moves to 11:E.
    # The 30 requires no sign-sensitive pillar or speed bound.
    bonus=min(b['tail']['margin'])
    need(bonus==30,'cassette costs')
    terms=[[b['fork'][1]-1,15,0],[b['lower']-1,24,bonus],[b['west']-1,26,bonus]]
    guards=[sealclock.peak(900,n-37*c-a+20)for n,c,a in terms]
    failed=sealclock.peak(900,b['west']-1-26*37+20)
    need(min(g[-1]for g in guards)>0 and failed[-1]<0,'sign window')
    # Independent segmented check through the same late event.
    seg=cert('flume')['lateWindow']
    need(seg['throughFirst11EastOnly']==p['uniform']and
         seg['checks']==[sealclock.peak(s,n)for s,n in zip(p['seeds'],[965,892,692])],'segmented check')
    f=ROOT/'fork1/race_resume/result.json';o=read(f)
    need(sh(f)==cert('reed')['clocks']['upper']and
        [o[k] for k in ('map','side','slot','completed','recorded_from_start','valid','native_ticks_100ns','paid_game_ticks')]==
        ['Celeste/1-ForsakenCity','A',14,True,True,True,490790000,2887],'unmatched record')
    return dict(uniform=2192,windows=terms,values=guards,withoutBonus=failed,official=sh(f),split=seg['checks'])
~~~~~~

<a id="src-approach-cpp"></a>
## approach.cpp

[回到本节](README.md)

~~~~~~cpp
#include "kernel.inc"
struct Meter{
    bool armed=false;
    int base,gate;
    array<int,48> high{};
    uint64_t n=0;
} meter;
static bool hit(int stage,int key,A p){
    if(!meter.armed)return false;
    int x=key%W,f=key/W%Y,q=key/N;
    if(x<meter.gate||f+meter.base>-440)return false;
    int h=1000*(-f-meter.base)+max(0,2*int(p.cred)-1000);
    bool slow=normal(q);
    int a=slow?11:age(q);
    // Even if the dash is lost to the car, its window is not shortened.
    if(stage)h+=(slow?3000:q==2?0:4001);
    bool full=slow?stock(q):(p.clk>=16);
    int k=a+(stage?12:0)+(full?24:0);
    meter.high[k]=max(meter.high[k],h);meter.n++;
    return true;
}
int main(int argc,char**argv){
    require(argc==5,"grid lane through mode");
    ifstream source(argv[1]);Map m;m.read(source);
    int n=atoi(argv[3]),mode=atoi(argv[4]);char lane=*argv[2];
    require(n<=56&&m.bx==736&&m.by==-552&&m.room==1,"grid");
    require(lane=='A'||lane=='W'||lane=='R'||lane=='C',"lane");
    auto ptr=make_unique<Game>(m,n,32+(mode==1?16:0));
    Game& g=*ptr;
    g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.prepared.exact=g.swept.exact=(mode==2);
    meter.base=m.by;meter.gate=m.gx;
    A a{};a.rx=a.lx=a.cred=500;a.clk=1;a.lease=12;
    if(lane=='W'){
        g.tick=5;a.clk=6;a.rx=a.lx=a.cred=1000;
        a.r=a.l=289;a.saveR(337);a.saveL(337);
        for(int x=m.left;x<=m.right;x++)for(int y=m.foot-12;y<=m.foot;y++)
            if(!g.at(x,y).inside)for(int j=1;j<=7;j++)
                g.start.add(adr(x,y,tier(j,true)),a);
    }else if(lane=='R'){
        a.clk=12;g.start.add(adr(m.sx,m.sy,1),a);
    }else{
        a.attack=18;
        int hi=lane=='C'?783-m.bx:m.right;
        for(int x=m.left;x<=hi;x++)g.start.add(adr(x,m.foot,36),a);
    }
    meter.armed=true;
    vector<array<int,49>> out;
    while(g.tick<n){
        g.advance();require(!g.won,"roof before column");
        array<int,49> row{};row[0]=g.tick;
        copy(meter.high.begin(),meter.high.end(),row.begin()+1);
        out.push_back(row);
    }
    cout<<int(lane)<<" "<<n<<" "<<mode<<" "<<g.rows<<" "<<meter.n<<endl;
    for(auto &v:out){for(int x:v)cout<<x<<' ';cout<<endl;}
}
~~~~~~

<a id="src-check-runnel-py"></a>
## check_runnel.py

[回到本节](README.md)

~~~~~~python
"""Runnel's read-only checker. To re-execute the large closures, run
scans.py and pair.py first. See README.md for the scope of this receipt."""
import pair
from core import *
import argparse,copy,controls,stage4,scans,account,shape,summit,harp,pillar
from config import atlas
for module in pair,controls,stage4,scans,account,shape,summit,harp,pillar:
    need(Path(module.__file__).parent==D,('wrong module',module.__file__))
def sources():
    parents={}
    for key in ['reed','sieve','flume']:
        q=cert(key)
        for k,v in q['parents'].items():
            need(sh(P/k/'certificate.json')==v,'parent '+k)
            parents[k]=v
        parents[key]=sh(P/key/'certificate.json')
    for key,q in [('reed','files'),('sieve','files'),('abutment','files'),('baton','code'),
                 ('flume','files'),('switchback','files'),('viaduct','local'),('isthmus','impl')]:
        for k,v in cert(key)[q].items():need(sh(P/key/k)==v,'different file '+k)
    need(cert('reed')['bill']['lower']==1799 and cert('reed')['bill']['west']==1924,'previous bill')
    return parents
def lean():
    names=('forward backward overflowCap inverseStep arm slat vacancy reload4 cannotAdd before6 lip thermal '
           'lastDecline power earlyRock sidePair away alternative normal cassette stillLow westFees '
           'converge charge within reject compare westDate').split()
    e=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    q=subprocess.run([e,'-DwarningAsError=true',D/'Runnel.lean'],text=True,encoding='utf8',capture_output=True,timeout=75)
    ls=q.stdout.splitlines()
    need(q.returncode==0 and not q.stderr and len(ls)==len(names) and
         all(v.startswith("'Runnel."+n+"'")for v,n in zip(ls,names))and
         'sorryAx'not in q.stdout and 'ofReduceBool'not in q.stdout,('Lean',q.stdout[:360],q.stderr[:360]))
    return ls
def inject(art,bill,four,fusion):
    reject={}
    def breaks(key,fragment,fn):
        try:fn()
        except (AssertionError,ValueError,RuntimeError)as e:
            need(fragment in str(e),('other error',key,str(e)[:180]))
            reject[key]=str(e)[:200];return
        raise ValueError('accepted: '+key)
    a,r=art['12A'];t=copy.deepcopy(r);t['chron']['rows'][-1][-4]=22
    breaks('advance shaking','movement too early',lambda:scans.check(a,'12A',t))
    a,r=art['11I'];t=copy.deepcopy(r);t['chron']['rows'][-2][-1]=1
    breaks('early influence','premature',lambda:scans.check(a,'11I',t))
    a,r=art['4A'];t=copy.deepcopy(r);t['source'][0]='changed'
    breaks('grid','wrong scan',lambda:scans.check(a,'4A',t))
    t=copy.deepcopy(r);t['delta']['rows'][-4][16]+=1
    breaks('transfer','incremental',lambda:scans.check(a,'4A',t))
    a,r=art['hand'];t=copy.deepcopy(r);t['chron'][0][-1]=1
    breaks('gift old attack','late U',lambda:pair.check(a,t))
    m,rs,attrs,F=atlas()
    breaks('shaft gap','open curtain',lambda:shape.masks(F-{(456,-317)},rs))
    s=copy.deepcopy(rs);s['12']['spawns'].append([3441,-2686])
    breaks('new spawn','different respawn',lambda:shape.interfaces(F,s))
    q=copy.deepcopy(rs)
    e=next(k for k in q['4']['entities']if k['type']=='spikesUp');e['width']=8
    breaks('bare shelf','supports',lambda:shape.masks(F,q))
    g=copy.deepcopy(cert('bubblegate')['cut']['adj']);g['11z'].append('12')
    breaks('tape shortcut','door protection',lambda:account.tolls(g))
    breaks('early motion','first stroke',lambda:account.first_west(12))
    breaks('free pillar','side charge',lambda:summit.twelfth(34,29,38,30))
    breaks('spend age twice','side charge',lambda:summit.twelfth(35,29,38,29))
    c=copy.deepcopy(bill);c['west']=2020
    breaks('overflow','sign window',lambda:account.clock(c))
    c=copy.deepcopy(bill);c['tail']['margin'][0]=29
    breaks('late price','cassette costs',lambda:account.clock(c))
    t=copy.deepcopy(four);t['4W']['body']=51
    breaks('wrong lane','cross fee',lambda:account.join(t,fusion))
    return reject
def audit():
    parents=sources();logic=lean();shapes=shape.check()
    signatures={};prev=None;art={}
    with tempfile.TemporaryDirectory(dir=D)as root:
        p=Path(root)
        need(set(scans.jobs)=={'4A','4W','11I','11R','12A','12U','12R','12I'},'lanes missing')
        for k,j in scans.jobs.items():
            if prev!=j[1]:a=scans.compiled(p,k);prev=j[1]
            r=read(scans.file(k));art[k]=(a,r)
            signatures[k]=scans.check(a,k,r)
        art['hand']=(pair.hand(p),read(D/'handoff.json'))
        fusion=pair.daily(p)
        four={k:stage4.evaluate(k)for k in ['4A','4W']}
        upper=summit.late(signatures)
        bill=account.sums(four,upper,fusion)
        guards=account.clock(bill)
        failed=inject(art,bill,four,fusion)
        print('receipts',bill['lower'],bill['west'],flush=True)
        checks=controls.collect(p)
    for k in ['upper','film','start','exe']:
        need(checks[k]==cert('reed')['replay']['stamp'][('movie' if k=='film'else k)],'different film')
    for k,n in [('4A','4'),('11I','11'),('12U','12')]:
        need(checks['tests'][n]['kernel']==art[k][1]['source'],'probe program differs')
    files=sorted(f.name for f in D.iterdir() if f.suffix in ('.json','.py','.cpp','.lean')and f.name!='certificate.json')
    return dict(files={k:sh(D/k)for k in files},parents=parents,logic=logic,
          geometry=shapes,signatures=signatures,afterGate=four,upperRooms=upper,
          bill=bill,clocks=guards,controls=checks,rejections=failed,liveAdvanced=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    args=p.parse_args();out=audit()
    f=D/'certificate.json';s=json.dumps(out,ensure_ascii=False,indent=1)+'\n'
    if args.write:f.write_bytes(s.encode())
    need(read(f)==json.loads(s),'differs from saved audit')
    print('verified',out['bill']['ms'],out['bill']['westMs'],len(out['logic']),len(out['rejections']))
~~~~~~

<a id="src-controls-py"></a>
## controls.py

[回到本节](README.md)

~~~~~~python
"""Offline authentic replay and labelled one-step checks. No movie is
read by the three pricing programs. The C++ probe uses the very same
monitored kernels, with their cut callback disabled."""
from core import *
import scans,recheck,batonfilms as b
points={'4':49,'11':46,'12':62}
def probes(a,n,d,path,count):
    # Recompile against this room's temporary include, with no cutoff.
    leaf={'4':'approach','11':'harp','12':'pillar'}[n]
    cpp=d/('probe'+n+'.cpp');exe=d/'check'
    s=(D/(leaf+'.cpp')).read_text(encoding='utf8').split('int main(')[0]
    s+='''int main(int argc,char**argv){
        require(argc==3,"grid labels");Map m;ifstream data(argv[1]);m.read(data);
        auto ptr=make_unique<Game>(m,190,32);
        ifstream file(argv[2]);ptr->probes(file);
    }
'''
    cpp.write_bytes(s.encode())
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',d,cpp,'-o',exe,capture=False)
    try:msg=wsl(exe,a[1],path)
    except subprocess.CalledProcessError as e:
        print(n,e.stderr,flush=True);raise
    need(msg.strip().split()[1:]==['tested',str(count)],'one-step probes')
    return sh(cpp)
def collect(d,write=False):
    result=read(b.D/'result.json');movie=ROOT/result['source']
    words=b.rows_from_receipt(movie)
    z,=b.runs([dict(inputs=b.join(words),stop_on_room=False,time=True,track=['ZipMover','FallingBlock'])])
    need(z['stop']=='cutscene'and z['events'][-1][1:]==['cutscene','end_city'] and
         z['time']==2887*170000 and not z.get('warnings'),'upper control')
    base=read(b.START)['frame'];doors=[(fr,n)for fr,k,n in z['events']if k=='entered']
    need(len(doors)==19 and len(words)==20,'word count')
    log={};globalpos={}
    for (t,n) in doors:
        if n not in points:continue
        file=b.D/(n+'.state');s=read(file)
        need(s['frame']==t,'join '+n)
        j=doors.index((t,n))+1
        raw=b.sim.expand(words[j])
        actor=next(k for k in s['entities']if k['type']=='Celeste.Player')
        ma,=[u['f']['state']for u in actor['c']if u['type']=='Monocle.StateMachine']
        p={**actor['f'],'StateMachine.State':ma}
        need(not ma and p['Position']==z['frames'][t-base-1][1:3]and p['movementCounter']==[0,0],'spawn')
        start=z['times'][t-base-1];trial=[];original=[];examples=[]
        for i,key in enumerate(raw):
            f=t-base+i
            day=(z['times'][f]-start)//170000
            if day==len(original):continue
            need(day==len(original)+1,'ticks')
            if day>points[n]:break
            original.append((i,f))
            for other in ('','R','L','U','D','R,G','L,G','R,J,K','L,J,K','G,J,K',
                    'R,G,J,K','L,G,J,K','D,R,X','U,R,Z','L,D,X,J','R,G,U,X','R,Z,J'):
                if key!=other:trial.append((day,other))
        need(len(original)==points[n],'short')
        samples=[dict(inputs=b.sim.compress(raw[:i+1]),time=True,player=True,rows='last') for i,f in original]
        samples+=[dict(inputs=b.sim.compress(raw[:original[day-1][0]]+[other]),time=True,player=True,
                   rows='last')for day,other in trial]
        replies=b.runs([dict(state=b.wslpath(file))]+[dict(batch=samples[l:l+128])for l in range(0,len(samples),128)])
        trials=[v for pack in replies[1:]for v in pack['results']]
        need(len(trials)==len(samples)and all(v['ok']and not v.get('warnings')for v in trials),'offline errors')
        def project(u,prev):
            a=recheck.state(u,0 if not prev else 1,prev)
            if u['varJumpSpeed']==-185 and u['varJumpTimer']==.2 and u['Speed'][1]==-185:
                a[3]=23+u['Dashes'];a[11]+=a[-1];a[-1]=0
            return a[1:]
        first=recheck.state(p,0)
        seq=[first];votes=[]
        for day,(i,f)in enumerate(original,1):
            v=trials[day-1];u=v['player']
            need(v['frames'][-1]==z['frames'][f] and v['time']==170000*day and v['stop']=='done',
                ('altered control',n,day))
            seq.append([day,*project(u,seq[-1])])
            if u['Speed'][1]in (-185,-160)or day in(1,points[n]):
                examples.append([day,u['Position'],u['Speed'],u['Dashes'],u['varJumpTimer']])
        lines=seq[:]
        for (day,other),v in zip(trial,trials[len(original):],strict=True):
            if v['stop']=='death':continue
            need(v['time']==day*170000 and v['stop']=='done',('probe stop',n,day,v['stop']))
            prev=seq[day-1]
            lines.extend(([0,*prev[1:]],[1,*project(v['player'],prev)]))
            votes.append((day,other))
        movers={k:v[0][1:] for k,v in z['tracked'].items() if k.split('@')[1].split('#')[0]==n}
        need(movers and all(f[1:]==movers[k]for k in movers for f in z['tracked'][k]),'moving control')
        rows=d/('room'+n+'.rows');rows.write_bytes(''.join(' '.join(map(str,u))+'\n'for u in lines).encode())
        if write:(D/('sample'+n+'.rows')).write_bytes(rows.read_bytes())
        count=len(votes)+len(original);print(n,count,flush=True)
        art=scans.compiled(d,{'4':'4A','11':'11I','12':'12U'}[n])
        chk=probes(art,n,d,rows,count)
        log[n]=dict(state=sh(file),start=start//170000,seq=len(seq)-1,trial=len(votes),
                    rows=sh(rows),kernel=art[2],test=chk,events=examples,movers=movers)
    need(len(log)==3,'incomplete')
    return dict(upper=sh(b.D/'result.json'),film=sh(movie),start=sh(b.START),exe=sh(b.EXE),tests=log)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D)as f:
        p=collect(Path(f),'--cache'in sys.argv)
        print(p['upper'])
~~~~~~

<a id="src-core-py"></a>
## core.py

[回到本节](README.md)

~~~~~~python
"""Static first approach to the untouched lift in 4. No game process."""
from pathlib import Path
import sys,math,subprocess,json,tempfile,time
D=Path(__file__).resolve().parent
P=D.parent
R=P/'reed';B=P/'abutment'
sys.path.insert(0,str(R))
from run_reed import gen,world,read,ROOT,wsl,sh,need
sys.path.insert(0,str(B))
import throat,walkway
for q in throat,walkway:need(Path(q.__file__).parent==B,'wrong abutment')
def cert(n):return read(P/n/'certificate.json')
def monitor():
    s=gen()
    import hashlib
    need(hashlib.sha256(s.encode()).hexdigest()==read(R/'3A.json')['source'][0],'kernel hash')
    s=s[:s.index('int main(')]
    def edit(old,new):
        nonlocal s
        need(s.count(old)==1,'anchor '+old[:38])
        s=s.replace(old,new)
    edit('struct Table{','static bool hit(int,int,A);\nstruct Table{\n    int stage=0;')
    edit('arc++;','arc++;if(hit(stage,key,p))return;')
    return s
def grid(p):
    s=monitor()
    inc=p/'kernel.inc';inc.write_bytes(s.encode())
    g=throat.grids(p)
    need(sh(g)==read(B/'lane-4A.json')['sources'][1],'wrong geometry')
    e=p/'run'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,D/'approach.cpp','-o',e,capture=False)
    return e,g,[sh(f)for f in (g,inc,D/'approach.cpp')]
def scan(art,lane,horizon=50,mode=2):
    st=time.monotonic()
    raw=wsl(art[0],art[1],lane,str(horizon),str(mode))
    rows=[list(map(int,z.split())) for z in raw.splitlines()]
    head=rows.pop(0)
    need(head[:3]==[ord(lane),horizon,mode],'approach headers')
    need([z[0]for z in rows]==list(range(6 if lane=='W'else 1,horizon+1)) and all(len(z)==49 for z in rows),'timeline')
    print('approach',lane,mode,head[3:],round(time.monotonic()-st,2),flush=True)
    return dict(lane=lane,head=head,rows=rows,source=art[-1])
def run(lane,mode,t,write):
    with tempfile.TemporaryDirectory(dir=D)as d:
        a=grid(Path(d))
        z=scan(a,lane,t,mode)
    for r in z['rows']:
        if max(r[1:]) and r[0]<=31:print(r[0],[(j,v)for j,v in enumerate(r[1:]) if v and v>=max(r[1:])-1700])
    if write:(D/('gate'+lane+str(mode)+'.json')).write_bytes((json.dumps(z,indent=1)+'\n').encode())
if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),'--write'in sys.argv)
~~~~~~

<a id="src-harp-cpp"></a>
## harp.cpp

[回到本节](README.md)

~~~~~~cpp
#include "kernel.inc"
// No vertical lift before this height. Catch the full first crossing
// irrespective of the side or direction used.
static int tick_now=0,base_y=0;
static int high=0,post=0,counted=0,earliest=0;
static bool hit(int phase,int k,A v){
    if(tick_now==0)return false;
    int height=-(k/W%Y+base_y);
    if(!phase)post=max(post,1000*height+max(0,2*int(v.cred)-1000));
    high=max(high,height);
    if(height<2515)return false;
    if(!earliest)earliest=tick_now;
    if(k%W+3536<3726&&height<2549)return false;
    counted++;
    return true;
}
int main(int argc,char**argv){
    require(argc==5,"grid family horizon schedule");Map m;ifstream source(argv[1]);m.read(source);
    char lane=*argv[2];int n=atoi(argv[3]),mode=atoi(argv[4]);
    require(m.room==2&&m.bx==3536&&m.by==-2592&&n<=60,"grid");
    require(lane=='A'||lane=='U'||lane=='I'||lane=='R'||lane=='F',"lane");
    auto ptr=make_unique<Game>(m,n,32+(mode==1?16:0)+(lane=='F'?1:0));
    Game& g=*ptr;
    g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.prepared.exact=g.swept.exact=(mode==2);
    base_y=m.by;
    A a{};a.lease=12;a.clk=1;a.rx=a.lx=a.cred=500;
    if(lane=='R'){
        a.clk=12;
        g.start.add(adr(m.sx,m.sy,1),a);
    }else{
        if(lane!='U')a.attack=18;
        if(lane!='A'){a.saveL(INF);a.saveR(INF);}
        for(int x=m.left;x<=m.right;x++)g.start.add(adr(x,m.foot,36),a);
    }
    vector<array<int,5>> out;
    while(g.tick<n&&!counted){
        tick_now=g.tick+1;
        g.advance();require(!g.won,"roof before cut");
        out.push_back({g.tick,high,post,earliest,counted});
    }
    cout<<int(lane)<<" "<<n<<" "<<mode<<" "<<g.rows<<" "<<counted<<endl;
    for(auto &v:out){for(int x:v)cout<<x<<' ';cout<<endl;}
}
~~~~~~

<a id="src-harp-py"></a>
## harp.py

[回到本节](README.md)

~~~~~~python
from core import *
from config import atlas,box
def plain(d):
    m,r,a,F=atlas();x=3536;y=-2592
    b=sorted([e['x'],e['y'],e['width']]for e in r['11']['entities']if e['type']=='jumpThru')
    springs=[[e['x'],e['y']]for e in r['11']['entities']if e['type']=='spring']
    need(b==[[3392,-2432,24],[3704,-2432,24]]and springs==[[3672,-2456]],'board or spring')
    lines=['2 3536 -2592 172 188 171 184 160 0 0','1 168 160 24 5','0','1 128 130 16 6','0']
    for j in range(-3,30):lines.append(''.join('1' if (x//8+i,y//8+j)in F else'0'for i in range(-3,43)))
    g=d/'spring'
    g.write_bytes(('\n'.join(lines)+'\n').encode())
    return g
def assemble(d):
    s=monitor()
    def edit(a,b):
        nonlocal s
        need(s.count(a)==1,('spring kernel',a[:25]))
        s=s.replace(a,b)
    edit('auto cut=[&](A h,int v){','auto cut=[&](A h,int v){v=INF;')
    edit('h.late=min(6,int(h.late));','h.late=min(22,int(h.late));')
    edit('if(a.spring){','if(a.spring&&!locked(q)&&!up(q)&&!diag(q)){')
    inc=d/'kernel.inc';inc.write_bytes(s.encode())
    g=plain(d);e=d/'harp'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',d,D/'harp.cpp','-o',e,capture=False)
    return e,g,[sh(k)for k in (g,inc,D/'harp.cpp')]
def scan(a,lane,n,mode):
    t=time.monotonic()
    rows=[list(map(int,s.split()))for s in wsl(a[0],a[1],lane,str(n),str(mode)).splitlines()]
    head=rows.pop(0);z=rows[-1]
    need(head[:3]==[ord(lane),n,mode] and head[3]>0 and [u[0] for u in rows]==list(range(1,z[0]+1))
        and (z[0]==n or z[-1]),'timeline')
    print(lane,mode,head[3:],z,round(time.monotonic()-t,2),flush=True)
    return dict(head=head,rows=rows,source=a[2])
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D)as d:
        a=assemble(Path(d))
        for s in sys.argv[1:]:
            k=s[0];m=int(s[1]);n=int(s[2:]);v=scan(a,k,n,m)
            (D/('harp'+s+'.json')).write_bytes((json.dumps(v,indent=1)+'\n').encode())
~~~~~~

<a id="src-pair-py"></a>
## pair.py

[回到本节](README.md)

~~~~~~python
"""Test whether the two local minimum prices are compatible."""
from core import *
import stage4,hashlib
def hand(folder):
    # Print every optimistic accept, including crouched early admissions.
    s=gen()
    need(hashlib.sha256(s.encode()).hexdigest()==read(R/'3A.json')['source'][0],'stale')
    old='if(z<=5){won=true;'
    need(s.count(old)==1,'missing terminal')
    s=s.replace(old,'''if(z<=5){
        cout<<"end "<<tick<<" "<<x+m.bx<<" "<<z<<" "<<q<<" "<<p.sr<<" "<<p.sl<<" "<<int(p.attack)<<endl;
        won=true;''')
    p=folder/'hand.cpp';p.write_bytes(s.encode())
    g=folder/'hand.map';g.write_bytes(world()[0].encode('ascii'))
    e=folder/'hand'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',p,'-o',e,capture=False)
    return e,g,[sh(p),sh(g)]
def printout(a):
    z=dict(source=a[2])
    for k in ['chron','delta']:
        h,ext=read(R/'3A.json')[k]
        vals=wsl(a[0],a[1],'3',str(h[3]),str(h[2]),'0').splitlines()
        t=vals.pop().split()
        need([list(map(int,t[:12])),t[12:]]==[h,ext],'not Reed')
        z[k]=[list(map(int,s.split()[1:]))for s in vals if s.startswith('end ')]
    return z
def check(a,z):
    need(z['source']==a[2],'missed tag')
    for n in ('chron','delta'):
        v=z[n];need(v and all(len(q)==7 and q[0]==65 and 0<=q[2]<=5 for q in v),'no table')
        need(sorted(set(q[1]for q in v))==list(range(764,784))and all(q[-1]==0 for q in v),'late U')
    return [len(z[k]) for k in ('chron','delta')]
def cold(d):
    art=grid(d)
    s=(D/'approach.cpp').read_text(encoding='utf-8')
    need(s.count('a.attack=18;')==1,'tag')
    p=d/'without.cpp';p.write_bytes(s.replace('a.attack=18;','a.attack=0;').encode())
    e=d/'without'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',d,p,'-o',e,capture=False)
    return e,art[1],[*art[2][:2],sh(p)]
def check_cold(a,z):
    need(z['source']==a[-1],'wrong cold')
    days=[]
    for k,i in [('chron',2),('delta',0)]:
        v=z[k]
        need(v['head'][:3]==[ord('A'),53,i] and v['source']==a[2] and
             [row[0]for row in v['rows']]==list(range(1,54)),'missing day')
        seq,_=stage4.advance(v['rows'])
        need(seq[-2][1]<547000<=seq[-1][1] and seq[-1][0]==53,'cold price')
        days.append(seq[-2:])
    return days
def daily(folder,write=False,compare=False):
    a=hand(folder);dest=D/'handoff.json'
    if compare or write:
        q=printout(a);print('hands',check(a,q),flush=True)
        if write:dest.write_bytes((json.dumps(q,indent=1)+'\n').encode())
        need(q==read(dest),'handoff record')
    cases=check(a,read(dest));a=cold(folder);f=D/'inactive.json'
    if compare or write:
        q=dict(source=a[-1],chron=scan(a,'A',53,2),delta=scan(a,'A',53,0))
        print('cold ceilings',check_cold(a,q),flush=True)
        if write:f.write_bytes((json.dumps(q,indent=1)+'\n').encode())
        need(q==read(f),'cold receipt')
    return dict(hands=cases,cold=check_cold(a,read(f)))
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D)as folder:
        print(daily(Path(folder),'--write'in sys.argv,True))
~~~~~~

<a id="src-pillar-cpp"></a>
## pillar.cpp

[回到本节](README.md)

~~~~~~cpp
#include "kernel.inc"
// A first footprint probe for room 12, not a goal on the right boundary.
struct Meter{
    int bx=0,by=0,t=0;int col=0,sensor=0,high=0;
    int east=0,potential=0,north=0,room=0;
    int early=0;
    uint64_t cuts=0;
} meter;
static bool hit(int stage,int key,A p){
    if(!meter.t)return false;
    int x=meter.bx+key%W,y=key/W%Y+meter.by;
    meter.east=max(meter.east,x);
    if(stage==0){
       meter.north=max(meter.north,-y);
       meter.potential=max(meter.potential,-y*1000+max(0,2*int(p.cred)-1000));
    }
    if(y<=-2749&& !meter.high)meter.high=meter.t;
    // A pre-H / post-H crossing of the height alone is credited early.
    if(((x>=3490&&x<=3518&&y<=-2749)||y<=-2805)&&!meter.sensor)meter.sensor=meter.t;
    if(x>=3565 && !meter.early)meter.early=meter.t;
    if((x>=3625&&y>=-2730)||y<=-2824){
        if(!meter.col)meter.col=meter.t;
        meter.cuts++;return true;
    }
    return false;
}
int main(int argc,char**argv){
    require(argc==5,"grid lane through mode");
    ifstream source(argv[1]);Map m;m.read(source);
    int n=atoi(argv[3]),mode=atoi(argv[4]);char lane=*argv[2];
    require(n<=70&&m.bx==3408&&m.by==-2856&&m.room==1,"grid");
    require(lane=='A'||lane=='W'||lane=='R'||lane=='I'||lane=='U',"lane");
    auto ptr=make_unique<Game>(m,n,32+(mode==1?16:0));
    Game& g=*ptr;
    g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.prepared.exact=g.swept.exact=(mode==2);
    meter.bx=m.bx;meter.by=m.by;
    A a{};a.rx=a.lx=a.cred=500;a.clk=1;a.lease=12;
    if(lane=='W'){
        g.tick=5;a.clk=6;a.rx=a.lx=a.cred=1000;
        a.r=a.l=289;a.saveR(337);a.saveL(337);
        for(int x=m.left;x<=m.right;x++)for(int y=m.foot-12;y<=m.foot;y++)
            if(!g.at(x,y).inside)for(int j=1;j<=7;j++)
                g.start.add(adr(x,y,tier(j,true)),a);
    }else if(lane=='R'){
        a.clk=12;g.start.add(adr(m.sx,m.sy,1),a);
    }else{
        a.attack=18;
        if(lane=='U')a.attack=0;
        if(lane=='I'||lane=='U'){a.saveR(INF);a.saveL(INF);}
        for(int x=m.left;x<=m.right;x++)g.start.add(adr(x,m.foot,36),a);
    }
    vector<array<int,8>> out;
    while(g.tick<n&&!meter.col){
        meter.t=g.tick+1;
        g.advance();require(!g.won,"high before column");
        out.push_back({g.tick,meter.east,meter.north,meter.potential,meter.high,meter.sensor,meter.early,meter.col});
    }
    cout<<int(lane)<<" "<<n<<" "<<mode<<" "<<g.rows<<" "<<meter.cuts<<endl;
    for(auto &v:out){for(int x:v)cout<<x<<' ';cout<<endl;}
}
~~~~~~

<a id="src-pillar-py"></a>
## pillar.py

[回到本节](README.md)

~~~~~~python
from core import *
from config import atlas,box
def rockgrid(d):
    _,r,_,F=atlas()
    x,y=3408,-2856
    need([r['12'][v]for v in ('x','y','width','height')]==[3408,-2912,416,232],'room changed')
    field=F.copy();boards=[];solid=[]
    for e in r['12']['entities']:
        if e['type']=='jumpThru':boards.append([e['x']-x,e['y']-y,e['width'],5])
        elif e['type']=='fallingBlock':
            u=[e[k] for k in ['x','y','width','height']];solid.append(u)
            need(all(v%8==0 for v in u),'unaligned rock')
            field|=box(*u)
    need(solid==[[3520,-2888,24,40],[3592,-2848,24,32],[3496,-2784,16,24]],solid)
    spikes=[[e['x']-x,e['y']-y-3,e['width'],3]for e in r['12']['entities']
             if e['type']=='spikesUp' and e['y']>=-2752 and e['x']<3625]
    lines=['1 3408 -2856 28 44 171 32 160 157 157',
             str(len(boards))+' '+' '.join(str(k)for b in boards for k in b),
             str(len(spikes))+' '+' '.join(str(k)for b in spikes for k in b),'0','0']
    for j in range(-3,30):lines.append(''.join('1' if (x//8+i,y//8+j)in field else'0' for i in range(-3,43)))
    f=d/'rocks';f.write_bytes(('\n'.join(lines)+'\n').encode())
    return f
def assemble(d):
    # Reuse the same monitored Reed table except for the cut.
    s=monitor()
    # Even spike supports remain available. No death filter.
    inc=d/'kernel.inc';inc.write_bytes(s.encode())
    g=rockgrid(d);e=d/'pillar'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',d,D/'pillar.cpp','-o',e,capture=False)
    return e,g,[sh(k) for k in (g,inc,D/'pillar.cpp')]
def scan(a,lane,n,mode):
    t=time.monotonic()
    rows=[list(map(int,s.split()))for s in wsl(a[0],a[1],lane,str(n),str(mode)).splitlines()]
    head=rows.pop(0);r=rows[-1]
    need(head[:3]==[ord(lane),n,mode]and head[3]>0 and
       [u[0]for u in rows]==list(range(6 if lane=='W'else 1,r[0]+1)) and(r[0]==n or r[0]==r[-1]),'ledger')
    print(lane,mode,head[3:],r,round(time.monotonic()-t,2),flush=True)
    return dict(head=head,rows=rows,source=a[2])
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D)as d:
        a=assemble(Path(d))
        for s in sys.argv[1:]:
            k=s[0];m=int(s[1]);n=int(s[2:]);v=scan(a,k,n,m)
            (D/('pillar'+s+'.json')).write_bytes((json.dumps(v,indent=1)+'\n').encode())
~~~~~~

<a id="src-scans-py"></a>
## scans.py

[回到本节](README.md)

~~~~~~python
"""Replay every tick, alternate dense scans, and check all receipts."""
import core,harp,pillar,argparse
from core import *
jobs={'4A':(51,core,51),'4W':(52,core,52),'11I':(43,harp,39),'11R':(43,harp,36),
      '12A':(41,pillar,35),'12U':(41,pillar,36),'12R':(41,pillar,29),'12I':(41,pillar,34)}
def compiled(root,name):
    mod=jobs[name][1]
    return (grid if mod==core else mod.assemble)(root)
def check(art,name,v):
    lim,mod,n=jobs[name]
    lane=name[-1]
    need(v['name']==name and v['source']==art[-1],'wrong scan')
    for mode,k in enumerate(['delta','rescan','chron']):
        h=v[k]['head'];rr=v[k]['rows']
        need(h[:3]==[ord(lane),lim,mode] and len(h)==5 and min(h[3:])>0 and
             [z[0]for z in rr]==list(range(6 if name=='4W'else 1,n+1)),('schedule',name,k))
        if mod!=core:need(rr[-1][-1]>0 and all(z[-1]==0 for z in rr[:-1]),'premature')
        if mod==pillar:
            height,sensor,x,t=rr[-1][-4:]
            need(sensor>=height and n<=height+12 and t==n and x<=t,'movement too early')
        if mod==harp:need(rr[-1][3]==(25 if lane=='R'else 28),'threshold')
    # All maps lose nothing by adding states, and the deltas in the
    # cumulative, unpruned version re-expand the contributing cells.
    cols=49 if mod==core else (7 if mod==pillar else 4)
    for a,b,c in zip(*(v[k]['rows']for k in ['delta','rescan','chron']),strict=True):
        need(a[:cols]==b[:cols],('incremental',name,a[:8],b[:8]))
        if mod==core:need(all(x>=y for x,y in zip(b,c,strict=True)),'lost envelope')
    return [name,n,[v[k]['head'][3]for k in ('chron','rescan','delta')]]
def fresh(art,name):
    t,mod,_=jobs[name]
    z=dict(source=art[2],name=name)
    for k,m in [('chron',2),('rescan',1),('delta',0)]:
        v=mod.scan(art,name[-1],t,m)
        need(v.pop('source')==z['source'],'sources')
        z[k]=v
    return z
def file(name):return D/('ledger-'+name+'.json')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('lanes',nargs='*');p.add_argument('--write',action='store_true')
    arg=p.parse_args();last=None
    with tempfile.TemporaryDirectory(dir=D)as folder:
        for name in arg.lanes or jobs:
            if jobs[name][1]!=last:art=compiled(Path(folder),name);last=jobs[name][1]
            v=fresh(art,name);print(check(art,name,v),flush=True)
            f=file(name)
            if arg.write:f.write_bytes((json.dumps(v,indent=1)+'\n').encode())
            need(read(f)==v,'receipt differs')
~~~~~~

<a id="src-shape-py"></a>
## shape.py

[回到本节](README.md)

~~~~~~python
"""Map and engine side conditions for the three interfaces."""
from core import *
from config import atlas,box
import rails,spurs
from fractions import Fraction as Q
def sources():
    k=cert('ridge')['assets']
    base=rails.KB
    names=['Player','PlayerCollider','Actor','Solid','Spring','JumpThru','JumpThruPlatform',
        'Spikes','ZipMover','Level','FallingBlock','FakeWall','LevelLoader','PlayerDeadBody',
        'ChangeRespawnTrigger','Session','CrumblePlatform']
    files={n:base/(n+'.cs') for n in names}
    files['Coroutine']=base.parent/'Monocle'/'Coroutine.cs'
    hashes={n:sh(p)for n,p in files.items()}
    for group in (k,cert('sieve')['physics']['sources'],cert('baton')['rails']['files']):
        for n,s in group.items():
            if n in hashes:need(hashes[n]==s,'changed mechanics: '+n)
    tags={'Player':['if (dashRefillCooldownTimer > 0f)','!CollideCheck<Spikes>(Position)',
        'dashRefillCooldownTimer = 0.1f;', 'varJumpSpeed = (Speed.Y = -185f);', 'public void SuperBounce(float fromY)',
        'MoveV(fromY - Bottom);','MoveV(-40f * Engine.DeltaTime);','public override bool IsRiding(Solid solid)',
        'new Hitbox(8f, 11f, -4f, -11f)','new Hitbox(8f, 6f, -4f, -6f)','Bottom - entity.Top <= 6f'],
        'JumpThru':['Collider = new Hitbox(width, 5f);'],
        'Spring':['if (player.Speed.Y >= 0f)','new Hitbox(16f, 6f, -8f, -6f)','player.SuperBounce(Top);'],
        'Level':['Session.RespawnPoint = Session.LevelData.Spawns.ClosestTo(to);',
               'player.CollideFirst<RespawnTargetTrigger>()?.Target ?? player.Position',
               'NextTransitionDuration = 0.65f;','player.TransitionTo(playerTo, direction)'],
        'Actor':['movementCounter.Y','MidpointRounding.ToEven','LiftSpeedGraceTime = 0.16f;'],
        'FallingBlock':['while (!Triggered && (finalBoss || !PlayerFallCheck()))',
                        'yield return 0.2f;', 'return HasPlayerRider();','while (timer > 0f && PlayerWaitCheck())'],
        'ZipMover':['if (!HasPlayerRider())','yield return 0.1f;','Ease.SineIn(at)'],
        'Spikes':['new Hitbox(size, 3f, 0f, -3f);'],
        'PlayerCollider':['base(active: false, visible: false)']}
    evidence={}
    for n,seq in tags.items():
        s=files[n].read_text(encoding='utf-8-sig')
        evidence[n]=[1+s.count('\n',0,s.index(z))for z in seq]
    need('TriggerPlatform('not in files['Spikes'].read_text(encoding='utf8'),'external trigger')
    return dict(hashes=hashes,lines=evidence)
def masks(F,r):
    need(all((r[n]['x'],r[n]['y'],r[n]['width'],r[n]['height'])==b for n,b in [
        ('4',(736,-552,320,180)),('11',(3352,-2680,408,264)),('12',(3408,-2912,416,232))]),'window origin')
    for n in ('4','10','10a','11','12','12a'):
        need(all(t['type']in ('cameraTargetTrigger','cameraOffsetTrigger')for t in r[n]['triggers']),'changing trigger')
    sets={n:sorted({e['type'] for e in r[n]['entities']}) for n in ['4','10','11','12','12a']}
    need(sets['4']==['jumpThru','spikesLeft','spikesRight','spikesUp','wire','zipMover']and
       sets['11']==['crumbleBlock','jumpThru','lightbeam','spikesDown','spikesLeft','spikesRight','spikesUp','spring','strawberry','zipMover']
       and sets['12']==['fakeWall','fallingBlock','jumpThru','spikesLeft','spikesUp'],'extra actor')
    cars={n:[[u['x'],u['y'],u['width'],u['height'],*u['nodes'][0]] for u in r[n]['entities']if u['type']=='zipMover']for n in ['4','10','11','12a']}
    need(cars['4']==[[848,-472,24,16,920,-480]] and cars['10']==[[3480,-2216,48,16,3480,-2264]]
       and sorted(cars['11'])==[[3360,-2504,24,24,3416,-2504],[3736,-2560,16,32,3736,-2624]],'rail')
    for slab in [(3648,-2560,8,164),(3752,-2560,8,164),(3408,-2824,24,164),
                 (3456,-2688,112,24),(3672,-2824,8,40)]:
        need(box(*slab)<=F,('open curtain',slab))
    # No head collision is possible in the entire reversible spring band.
    count=0
    for x in range(3661,3684):
        for y in range(-2461,-2455):
            need(not box(x-4,y-12,8,12)&F,'spring roof')
            count+=1
        need(bool(box(x-4,-2456,8,1)&F),'spring pad')
    need([e['y'] for e in r['11']['entities']if e['type']=='crumbleBlock']==[-2616],'early crumble')
    # Every 4 support: the only intermediate top is wholly spiked.
    def strip(n,kind):
        return [[e['x'],e['y'],e['width']] for e in r[n]['entities']if e['type']==kind]
    need(strip('4','spikesUp')==[[816,-440,16]]and strip('4','jumpThru')==[[760,-392,32],[816,-480,16]],'supports')
    need(strip('10','jumpThru')==[[3576,-2208,24],[3488,-2360,32]],'other board')
    data={}
    for y in range(-552,-371,8):
        xs=[x for x in range(740,1053)if not box(x-4,y-6,8,6)&F and box(x-4,y-5,8,6)&F]
        if xs:data[-y]=xs
    need(set(data)=={392,408,440,480}and data[440]==list(range(820,836))and
        all(816<x+4 and x-4<832 for x in data[440]),'unprotected recharge')
    # Collision with the slat -480 measured before the main sweep.
    cases=[[x,y,h]for x in range(810,838)for y in range(-480,-457)for h in (6,11)
        if x+4>816 and x-4<832 and y>-480 and y-h<-475]
    need(min(-y for _,y,_ in cases)==465 and max(x for x,_,_ in cases)==835 and
        max(x for x,_,_ in cases)+4+5<848 and 439+11+5<456,'gate/slat separation')
    return dict(objects=sets,cars=cars,clear=count,slat=len(cases),support={str(k):[min(v),max(v),len(v)]for k,v in data.items()})
def interfaces(F,r):
    k=cert('sieve')['upperRooms']
    need(spurs.masks(r,F)==k['geometry'],'high throat')
    need(r['10a']['y']==-2416 and r['11']['y']+r['11']['height']==-2416 and
        r['10a']['x']>=3640,'lower throat')
    # For 10a -> 11 even the pre-state can be admitted at -2413.
    for f in range(-2421,-2410):
        need([x for x in range(3664,3757)if not box(x-4,f-6,8,6)&F]==list(range(3708,3725)),'aperture')
    need(-2413-5>-2421 and -2677-5>-2685,'target overshot')
    def closest(n,left,right,y,to):
        sp=r[n]['spawns'];margin=10**10
        for x in range(left,right+1):
            f=lambda st:(st[0]-x)**2+(st[1]-y)**2
            need(to in sp,'spawn absent')
            margin=min(margin,min(f(u)-f(to)for u in sp if u!=to))
        need(margin>0,'different respawn')
        return margin
    limits=[closest('11',3708,3724,-2421,[3720,-2432]),closest('12',3436,3452,-2685,[3440,-2696])]
    need(not any('respawn'in u['type'].lower() for n in ['11','12']for u in r[n]['entities']+r[n]['triggers']),'spawn trigger')
    # The barriers protecting the low cut are inherited, not fitted to movies.
    x=cert('ridge')['terrain']
    need(x['floors']==[-2752,-2744] and [3625,3635,-2759,-2731] in x['sealed'] and
         [3669,3675,-2930,-2747]in x['sealed'],'unsealed upper cavity')
    need(3496+16+6==3518 and 3592+24+4<3625 and
         2848-32-11==2805,'sensor band')
    for n,y in [('4',-372),('11',-2416),('12',-2680)]:
        origin={'4':-552,'11':-2592,'12':-2856}[n]
        need(y+15<=origin+195,'bottom clip')
    need(2514+2+11<2528 and 3725+5+4<3736,'old mover contact')
    return dict(margins=limits,roofs=x['sealed'],reentry=k['geometry']['sockets'])
def check():
    m,r,a,F=atlas()
    return dict(native=sources(),world=masks(F,r),joins=interfaces(F,r))
if __name__=='__main__':print(check()['joins']['margins'])
~~~~~~

<a id="src-stage4-py"></a>
## stage4.py

[回到本节](README.md)

~~~~~~python
"""Translate the static intercept into a moving-region deadline in 4.
A value is an upper bound of H; it need NOT be a jointly reached state."""
from core import *
from scans import file
Z=walkway.d4
INF=10**8
def candidates(r,*,free=False,forget=False):
    for index,h in enumerate(r[1:]):
        if h:
            for a in (range(12)if forget else [index%12]):
                yield (0,0,a,int(free or index>=24)),h
def armby(rows):
    return min(t+max(0,(445000-max(z)+4000)//4001) for t,*z in rows if max(z))
def edges(key,upto,free=False,spike=False,board=465000):
    i,w,a,tank=key
    s=min(11,a+1)
    for j in range(i,min(i+2,upto)+1):
        e=1000*(Z[j]-Z[i]);p=e if w else 0
        cap=474000+1000*Z[j]
        r=max(0,w-1)
        # For a new charge restrict the height *before following*.
        opts=[(tank,0,INF)]
        if not tank and a>=5:
            opts.extend(((1,0,(441000 if spike else 409000)+p),(1,472000,481000+p)))
        for full,g,c in opts:
            # each arc: dst, direct movement, pre-follow cap, following,
            # renewal threshold, renewal cap, slat threshold, extra rise, max total
            def arc(dst,low,add,end):
                return (dst,e,cap,p,g,c,low,add,end)
            if full and a==11:
                yield arc((j,r,0,int(free)),0,0,INF)
                yield arc((j,r,0,int(free)),board,1000,481000)
            v=4001 if a<10 else 3201 if j else 3000
            dst=(j,r,s,full)
            yield arc(dst,0,v,INF)
            yield arc(dst,board,v+1000,481000+v)
            yield arc(dst,474000,v+6000,481000+v)
            yield arc((j,12,s,full),0,2001,473000+1000*Z[j]+2001)
def apply(h,b):
    _,e,cap,p,g,c,low,add,end=b
    z=max(h,min(cap,h+e))+p
    if z<g or min(z,c)<low:return -INF
    return min(min(z,c)+add,end)
def inverse(t,b):
    _,e,cap,p,g,c,low,add,end=b
    if t>end or c<low or t>c+add:return None
    h=max(low,t-add,g)-p
    return h-e if h<=cap else h
def advance(rows,*,free=False,forget=False,spike=False,board=465000):
    arm=armby(rows)
    series=[];v={};layers=[]
    for row in rows:
        t=row[0]
        for src,h in candidates(row,free=free,forget=forget):
            v[src]=max(v.get(src,0),h)
        peak=max(v.values(),default=0);layers.append(v)
        series.append([t,peak,len(v)])
        if peak>=547000:break
        next={}
        for src,h in v.items():
            for b in edges(src,min(30,max(0,t+1-arm-6)),free,spike,board):
                u=apply(h,b)
                if u>next.get(b[0],0):next[b[0]]=u
        v=next
    return series,layers
def back(rows,end,layers):
    # No reliance on the reachable-key list from the forward pass.
    # Tabulate only times on or after the first possible touch.
    arms=armby(rows)
    exposures={r[0]:r for r in rows}
    first=min(t for t,r in exposures.items() if max(r[1:]))
    n=0;m=0;answers=[];tab={}
    for t in range(end,first-1,-1):
        z={};limit=min(30,max(0,t-arms-6));after=min(30,max(0,t+1-arms-6))
        for i in range(limit+1):
            for w in range(13):
                for q in range(12):
                    for u in (0,1):
                        key=(i,w,q,u);a=547000
                        if t<end:
                            for b in edges(key,after):
                                nxt=tab[b[0]];h=inverse(nxt,b);n+=1
                                if h is None:
                                    need(apply(INF,b)<nxt,'missed inverse')
                                else:
                                    need(apply(h-1,b)<nxt<=apply(h,b),'inverse boundary')
                                    a=min(a,h)
                        z[key]=a
        for key,h in candidates(exposures[t]):
            answers.append((z[key]-h,t,*key,h,z[key]));m+=1
        tab=z
    need(bool(answers),'empty reverse')
    return [min(answers),n,m]
def evaluate(name,raw=None):
    r=read(file(name))if raw is None else raw
    dates=dict()
    for k in ('chron','rescan','delta'):
        w=r[k]['rows'];seq,_=advance(w)
        dates[k]=[armby(w),seq[-2:]]
    need(len(set(str(v)for v in dates.values()))==1,'price disagreement')
    rows=r['chron']['rows'];s,ls=advance(rows);n=s[-1][0]
    need(armby(rows)==24 and s[-2][1]<547000<=s[-1][1]and n=={'4A':51,'4W':52}[name],'fourth reach')
    inv=[back(rows,t,ls)for t in (n-1,n)]
    need(inv[0][0][0]>0>=inv[1][0][0],'directional costs')
    variants=[]
    for opt in [dict(free=True,forget=True),dict(free=True),dict(board=461000),dict(spike=True)]:
        alt=advance(rows,**opt)[0][-1]
        variants.append([opt,*alt[:2]])
    return dict(scans=dates,timeline=s,reverse=inv,variants=variants,body=n)
if __name__=='__main__':
    for n in ['4A','4W']:
        z=evaluate(n);print(n,z['scans']['chron'],z['reverse'],z['variants'])
~~~~~~

<a id="src-summit-py"></a>
## summit.py

[回到本节](README.md)

~~~~~~python
"""Reprice the late rooms, keeping the actual shared side height.
Fresh movers are bounded by the date of their first possible activation.
All lengths are nonfreeze player updates; all H stored in milli-pixels."""
from core import *
import dial,spurs,sealclock
from fractions import Fraction as Q
for mod in dial,spurs,sealclock:need(Path(mod.__file__).parent==P/'sieve','wrong slope')
def lift(stage='11',loose=False,start=None,delay=6):
    need(stage in ['11','12a'],'stage')
    h=(2553001 if stage=='11'else 2802000)if start is None else start
    # Ultra-wide 12a: even at cold take five per update and give a
    # full follow. Keep the fresh sensor date. No pointer-lifetime claim.
    def edges(j,w,t):
        if not loose:
            yield from dial.arrows(stage,t,j,w,delay)
        else:
            need(stage=='12a','loose')
            yield from dial.arrows('wide',t,j,w,delay)
    key0=(0,0);v={key0:h};peaks=[h];target=dial.high(stage)
    for t in range(1,45):
        z={}
        for (j,w),u in v.items():
            for b in edges(j,w,t):
                key=b[:2]
                z[key]=max(z.get(key,0),dial.reach(u,b))
        v=z;peaks.append(max(v.values()))
        if peaks[-1]>=target:break
    n=len(peaks)-1
    need(peaks[-2]<target<=peaks[-1],'no bracket')
    dual=[]
    for end in [n-1,n]:
        nxt={};cnt=0
        for t in range(end,-1,-1):
            v={}
            for j in range(dial.cap(t,delay)+1):
                for w in range(1 if loose else 13):
                    a=target
                    if t!=end:
                        for b in edges(j,w,t+1):
                            cnt+=1
                            price=nxt[b[:2]]
                            r=dial.want(price,b)
                            if r is not None:
                                need(dial.reach(r-1,b)<price<=dial.reach(r,b),'height threshold')
                                a=min(a,r)
                            else:need(dial.reach(10**7,b)<price,'no inverse')
                    v[j,w]=a
            nxt=v
        dual.append([v[key0],cnt])
    need(dual[0][0]>h>=dual[1][0],'reverse')
    return dict(steps=n,start=h,peaks=peaks,dual=dual)
def twelfth(straight,reset,normal,hot):
    u=cert('sieve')['upperRooms']
    k=spurs.start12a()
    need(k==u['sensor']and normal==u['rails']['12a']['deadline']==38 and
        u['rails']['wide']['deadline']==28,'sensor chain')
    rows=[];blunt=[]
    for f in range(2680,2793):
        q=max(1,math.ceil(Q((f-2731)*1000,4001)))
        h=1000*max(2744,f+1)
        j=next(v for v,g in enumerate(k) if h+g>=2797000)
        need(j>=1 and h+k[j-1]+4001<=2801001,'overshoot')
        a=straight-1+q
        b=28-2+reset-1+q
        c=j+normal
        d=28-2+28
        rows.append([f,q,j,a,b,c,d,a+c,a+d,b+c,b+d])
        # After re-entering 11:E use an independent all-hot proof.
        # The first eastbound cut from 12 is still an up-then-down.
        q1=max(1,math.ceil(Q(f-2731,5)))
        k1=math.ceil(Q(2797-max(2744,f+1),5))
        need(k1>=1 and h+5000*(k1-1)<2797000<=h+k1*5000,'loose split')
        # Last restart in 12 comes from its west spawn and also
        # crosses the low hole. Additional mask price simply forgone.
        blunt.append([f,q1,k1,14+q1+min(k1+hot,d)])
    minima=[min(z[i]for z in rows)for i in range(7,11)]
    broad=min(p[-1]for p in blunt)
    need(minima==[88,89,108,109] and broad==56,('side charge',minima,broad))
    return dict(rows=rows,minima=minima,broad=blunt,floor=broad)
def late(charts):
    u=cert('sieve')['upperRooms'];q=cert('sieve')['bill']
    need(q['arm']==48 and q['wide12']==115 and u['before']['wide']==11,'untrusted tail')
    normal=lift('12a',False,2801001)
    cold=lift('11')
    hot=lift('12a',True)
    need([cold['steps'],normal['steps'],hot['steps']]==[14,38,30],'lift dates')
    arrival=charts['11I'][1]
    arm=arrival+cold['steps']+11-1
    # Last reload either pays 28 or approaches no faster than the
    # reset at day 36. All of the same generous cold lift granted.
    reboot=28-2+charts['11R'][1]+cold['steps']+10
    eleven=min(arm,reboot)+40
    cross=twelfth(min(charts[s][1]for s in ('12A','12U')),charts['12R'][1],normal['steps'],hot['steps'])
    narrow=min(cross['minima'])+2*40
    # Exactly four ordinary cameras, plus either the approach to
    # the first low hole, or a fresh first 12a out of an unknown 12.
    four=min(35,28,28-2)+4*40
    many=5*37
    other=min(four,many)
    late12=min(narrow,other)
    # A two-edge loop before reaching 12 has exactly one realization
    # in the wide graph. Three or more cost at least 3*37.
    west=cert('returngate')['bill']['east11']
    recoil=min(2*40,3*37)+west+min(2*40+cross['floor'],other)
    total=min(eleven+late12,recoil)
    need([arm,reboot,eleven,narrow,four,many,west,recoil,total]==[63,86,103,168,186,185,57,273,271],'retreat protection')
    return dict(cold=cold,normal=normal,hot=hot,regularBody=arm,reloadBody=reboot,to12=eleven,side=cross,
                narrow=narrow,four=four,more=many,retreat=recoil,after11=total)
if __name__=='__main__':
    import scans
    x=late({n:[n,k[2]]for n,k in scans.jobs.items()})
    for k,v in x.items():
        if type(v)==int:print(k,v)
        elif 'dual'in v:print(k,v['steps'],v['dual'])
~~~~~~
