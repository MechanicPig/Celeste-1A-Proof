# portcullis · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Portcullis.lean](Portcullis.lean)

- [check_portcullis.py](#src-check-portcullis-py)
- [cost8.cpp](#src-cost8-cpp)
- [echo8.py](#src-echo8-py)
- [lattice.py](#src-lattice-py)
- [lintel.py](#src-lintel-py)
- [ramp.py](#src-ramp-py)
- [rebuild.py](#src-rebuild-py)
- [satchel.py](#src-satchel-py)
- [total.py](#src-total-py)
- [westward.py](#src-westward-py)

<a id="src-check-portcullis-py"></a>
## check_portcullis.py

[回到本节](README.md)

~~~~~~python
"""Check the Portcullis certificate. rebuild.py separately runs every full grid."""
from lattice import *
import rebuild,satchel,lintel,total,echo8,westward
import argparse,copy
def lean():
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    r=subprocess.run([exe,'-DwarningAsError=true',C/'Portcullis.lean'],capture_output=True,encoding='utf8',timeout=60)
    rows=r.stdout.splitlines()
    names='mono inverse cover coldRock ramp reset preFast noRefill firstRefill noFreeCast notch car paid westFar right left neither cut subsume through stockBill detours whole tape'.split()
    need(r.returncode==0 and not r.stderr and len(rows)==len(names) and
         all(s.startswith("'Portcullis."+z+"'")for s,z in zip(rows,names)) and
         'sorryAx' not in r.stdout and 'ofReduceBool' not in r.stdout,('kernel',r.stderr,rows[:3]))
    return rows
def provenance():
    for k in ['abutment','sieve','sash']:
        s=cert(k)
        need(all(sh(P/k/f)==v for f,v in s['files'].items()),'stale '+k)
    for k in ('abutment','sieve'):
        need(all(sh(P/a/'certificate.json')==v for a,v in cert(k)['parents'].items()),'stale parents')
    need(sh(T/'baton.cpp')==cert('baton')['code']['baton.cpp'],'static kernel')
    return {k:sh(P/k/'certificate.json') for k in
        'abutment sieve portico sash keystone isthmus viaduct spindle baton switchback landmarks'.split()}
def failcases(r,at,F,lanes,art,legs,doors,lift,prefix):
    tests=[]
    def reject(name,reason,fn):
        try:fn()
        except ValueError as e:need(reason in str(e),('different failure',e));tests.append(name)
        else:raise ValueError('missed '+name)
    reject('open eastern tooth','gate changed',lambda:lintel.shape(r,at,F-{(3096//8,-1808//8)}))
    reject('open 8 lintel','gate changed',lambda:lintel.shape(r,at,F-{(2880//8,-1768//8)}))
    reject('withdraw straight lip','wall',lambda:lintel.slot(r,F-{(2736//8,-1696//8)}))
    a=copy.deepcopy(r);a['8']['entities']=[q for q in r['8']['entities']if q.get('id')!=23]
    reject('omit west crumble','moving geometry',lambda:lintel.shape(a,at,F))
    a=copy.deepcopy(lanes['A'])
    a['delta']['rows'][29][2]+=1000
    reject('wrong envelope','unequal closure',lambda:rebuild.verify(art,'A',a))
    a=copy.deepcopy(lanes['A'])
    for k in ('delta','full'):a[k]['rows'][17][3]=1
    reject('premature pulse','moving block',lambda:rebuild.verify(art,'A',a))
    a=copy.deepcopy(doors);a['minimum']=325
    reject('free shortcut','cap',lambda:total.combine(lanes,legs,a,lift))
    a=copy.deepcopy(prefix['real']);a['hero']['Position'][0]=3286
    reject('lost clearance','too close',lambda:westward.ceiling(a))
    a=copy.deepcopy(prefix['real']);a['hero']['climbHopSolidPosition'][1]=-1780
    reject('unpaid hop history','remaining time',lambda:westward.ceiling(a))
    mask=satchel.lift(lag=8)
    need(mask['upper']>=1899 and legs['simultaneous']==29 and
         legs['withoutStock']==[58,29] and lanes['both']['bill']['first']==8,'controls')
    return dict(mutants=tests,earlierCar=mask['upper'],falseFast=29,unrestricted=legs['withoutStock'])
def audit():
    pred=provenance();_,r,at,F=atlas()
    lg=lean();src=lintel.native();geo=lintel.shape(r,at,F);slot=lintel.slot(r,F)
    red=total.red(geo);d=total.doors(red)
    v=satchel.vertical();lift=satchel.lift()
    with tempfile.TemporaryDirectory(dir=C)as folder:
        fd=Path(folder);art=build(fd)
        lanes={k:rebuild.check(art,k)for k in rebuild.jobs}
        bills=total.combine(lanes,v,d,lift)
        guards=total.safety(bills)
        echo=echo8.verify(fd,art)
        early=westward.newcut()
        need(echo['root']==cert('sieve')['relation']['root']and
             echo['simulator']==cert('sieve')['relation']['sim']and
             early['real']['officialInputs']==echo['source'],'other chapter')
        tests=failcases(r,at,F,lanes,art,v,d,lift,early)
    files=sorted(f.name for f in C.iterdir() if f.suffix in ('.py','.cpp','.lean','.json')and f.name!='certificate.json')
    return dict(files={n:sh(C/n)for n in files},parents=pred,source=src,kernel=lg,
            geometry=geo,opening=slot,stock=v,car=lift,lanes={k:w['bill']for k,w in lanes.items()},
            red=red,orbits=d,bill=bills,clocks=guards,
            direct=echo,early=early,negative=tests,advancedGame=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    z=p.parse_args()
    b=audit();out=C/'certificate.json'
    v=json.dumps(b,indent=1,ensure_ascii=False)+'\n'
    if z.write:out.write_bytes(v.encode())
    need(read(out)==json.loads(v),'changed certificate')
    print({k:b['bill'][k]for k in ('body','middle','first9','firstFork','lower','western','upper')},
         'dominance',b['early']['dominance']['saving'],'Lean',len(b['kernel']),
         'mutants',len(b['negative']['mutants']),'physical',b['direct']['calls'])
~~~~~~

<a id="src-cost8-cpp"></a>
## cost8.cpp

[回到本节](README.md)

~~~~~~cpp
// Observe all three transition stages, without ever adding the first
// eastern contact to the successor set. The mover is still at rest.
#include "kernel.inc"
struct Stats{
    int gate=0,after=0,pre=0,sensor=0,mx=0,height=0;
} z;
static bool hit(int stage,int key,A p){
    if(!z.gate)return false;
    int x=key%W+2696,f=(key/W)%Y-1856;
    int h=-1000*f+max(0,2*int(p.cred)-1000);
    if(!stage){
        z.height=max(z.height,h);
        if(x>=2804&&x<=2828&&f<=-1734)z.sensor=1;
    }
    z.mx=max(z.mx,x);
    if(x<z.gate)return false;
    int& h0=stage?z.pre:z.after;
    h0=max(h0,h);
    return true;
}
static uint64_t digest(Game& g){
    uint64_t h=268;
    for(auto t:{&g.start,&g.prepared,&g.swept}){
        for(int i=0;i<int(t->m.size());i++)if(t->m[i].clk){
            h=(h^i)*0x100000001b3ull;
            for(auto b:bit_cast<array<uint64_t,4>>(t->m[i]))h=(h^b)*0x100000001b3ull;
        }
    }
    return h;
}
int main(int argc,char**argv){
    require(argc==6||argc==7,"cost8 grid family last dense x [probes]");
    ifstream in(argv[1]);Map m;m.read(in);
    int family=atoi(argv[2]),n=atoi(argv[3]),dense=atoi(argv[4]);
    auto proc=make_unique<Game>(m,n,32+(dense?16:0));
    Game& g=*proc;
    g.prepared.stage=1;g.swept.stage=2;
    if(argc==7){ifstream file(argv[6]);g.probes(file);return 0;}
    z.gate=atoi(argv[5]);
    require(z.gate>=2880&&z.gate<=2930,"outside static interval");
    A a{};a.rx=a.lx=a.cred=500;a.clk=1;
    if(family==0||family==3){
        a.attack=18;
        if(family==3){a.saveR(INF);a.saveL(INF);}
        for(int i=m.left;i<=m.right;i++)g.start.add(adr(i,m.foot,1),a);
    }else if(family==1){
        a.r=a.l=289;a.rx=a.lx=a.cred=1000;a.clk=6;
        a.saveR(337);a.saveL(337);g.tick=5;
        for(int i=m.left;i<=m.right;i++)
            for(int f=m.foot-12;f<=m.foot;f++){
                require(!g.at(i,f).inside,"shaft");
                for(int q:{1,36,38,40,42,44})g.start.add(adr(i,f,q),a);
            }
    }else{
        require(family==2,"family");a.clk=12;
        g.start.add(adr(m.sx,m.sy,1),a);
    }
    vector<array<int,6>> rows;
    while(g.tick<n){
        g.advance();
        rows.push_back({g.tick,z.after,z.pre,z.sensor,z.mx,z.height});
        if(g.won)break;
    }
    cout<<family<<' '<<g.tick<<' '<<dense<<' '<<z.gate<<' '<<g.won<<' '<<g.rows<<' '<<digest(g)<<'\n';
    for(auto a:rows){for(auto b:a)cout<<b<<' ';cout<<'\n';}
}
~~~~~~

<a id="src-echo8-py"></a>
## echo8.py

[回到本节](README.md)

~~~~~~python
"""A stricter check than just replaying a coarsened maximal row.
No instruction to run or load any synthetic state; every probe starts at 1A."""
from lattice import *
import probes, hashlib,collections
import satchel
g=probes.g
def paths():
    u=g.sim.expand(g.ROW[10])
    for j in [0,6,7]:
        pre=g.join(g.ROW[:10],enter_after_last=True)
        tail=g.ROW[10]if not j else g.sim.compress(u[:-j])+[str(j)+',R,J']
        yield str(j),pre+tail+['40'],g.ROW[11]if j!=7 else ['3','3,R,G,J','5,R','6,R,U,X','12,R,G,K','7,R,G,J']
def films():
    def play(u):return dict(inputs=u,stop_on_room=False,time=True,track=['FallingBlock','ZipMover'])
    req=list(paths())
    ctrl,*rs=g.runs([play(g.join(g.ROW))]+[play(pre+tail)for _,pre,tail in req])
    need(ctrl['time']==2887*170000 and ctrl['events'][-1][1:]==['cutscene','end_city'],'control')
    base=read(g.START)['frame'];clock=lambda t:ctrl['times'][t-base-1]//170000
    stamps={n:t for t,k,n in ctrl['events']if k=='entered'}
    obs=[]
    for first,second,rate in [('7','8',60),('8','8b',42),('8b','9',33)]:
        a=stamps[first];b=stamps[second]
        near=next(t for t,k,n in ctrl['events']if k=='room' and n==second)
        need(clock(b)-clock(near)==40 and clock(near)-clock(a)>=rate,'camera or price')
        obs.append([first,clock(a),clock(near)-clock(a),clock(b)])
    need(obs==[['7',1438,94,1572],['8',1572,98,1710],['8b',1710,87,1837]],'formal split')
    hit=[]
    for t,x,y,*_ in ctrl['frames']:
        if stamps['8']<t<stamps['8b'] and x>2891.5 and not hit:hit=[clock(t)-1572,t,x,y]
    eq=[]
    for k,data in sorted(ctrl['tracked'].items()):
        if '@8b#' in k or '@8#' in k or '@7#' in k:
            changed=next((t for t,x,y in data if y!=data[0][2]),None)
            room=k.split('@')[1].split('#')[0]
            eq.append([k,clock(changed)-clock(stamps[room])if changed is not None else None])
    needs=[];meta=[]
    for (k,pre,tail),run in zip(req,rs,strict=True):
        n=len(g.sim.expand(pre));raw=g.sim.expand(tail);next_time=0
        need([n+base,'entered','8']in run['events'] and run['times'][n-1]==1572*170000,'premise')
        if k=='0':need(run['frames']==ctrl['frames'][:len(run['frames'])],'changed control')
        for i in range(len(raw)+1):
            z=n+i-1
            if z>=len(run['frames']):break
            t=run['times'][z]//170000-1572
            if t>31:break
            if t<next_time:continue
            need(t==next_time,'price clock')
            needs.append(probes.query(pre+g.sim.compress(raw[:i])))
            meta.append((k,t,run['frames'][z]));next_time+=1
    # Verify all 7 input clocks too, including reload eligibility on
    # both moving supports. Each subrequest runs from the root.
    h=g.join(g.ROW[:10],enter_after_last=True);u=g.sim.expand(g.ROW[10])
    num=0;off=len(g.sim.expand(h))
    for i in range(len(u)):
        t=clock(base+off+i)-1438
        if t<num:continue
        need(t==num,'wrong seven clock')
        num+=1
        needs.append(probes.query(h+g.sim.compress(u[:i])))
        meta.append(('7r',t,ctrl['frames'][off+i-1]))
    poses=collections.defaultdict(list);recharges=[]
    results=[]
    for j in range(0,len(meta),64):
        results+=g.runs([dict(batch=needs[j:j+64])])[0]['results']
    seven=[]
    for (k,t,a),v in zip(meta,results,strict=True):
        n='7'if k=='7r'else'8';p=v['player']
        need(v['ok']and not v['warnings']and v['frames'][-1]==a and v['room']==n and
            not v['transitioning'] and v['time']==170000*(t+(1438 if n=='7' else 1572)),'phase')
        x,y=p['Position']
        if t==0:
            need(p['Speed']==[0,-105] and p['Dashes']==1 and p['movementCounter']==[0,0]and
                 p['dashCooldownTimer']==.2 and p['forceMoveXTimer']==0 and p['liftSpeedTimer']<=0,'upper pose')
        if n=='7':
            # Old cooldown is not a continuing Dash. During the lock
            # it uses the no-old-ray sentinel, while launch is inhibited
            # by the independent absolute time guard of satchel.table.
            age=min(11,12-round(60*max(p['dashCooldownTimer'],0)))
            if t<=11:need(age==t and p['StateMachine.State']!=2,'old lock')
            key=(11 if t<=11 else age,p['Dashes'])
            h=math.ceil(-y*1000-2000*min(0,p['movementCounter'][1]))
            if t:
                old,z=seven[-1]
                offers=[min(b,z+d)for src,dst,r,d,b in satchel.table(7,t<=11,False,False)
                         if src==old and dst==key and z>=r]
                if not old[1] and key[1]:recharges.append([t,old,z,key,h])
                need(max(offers+[satchel.inject(7,t).get(key,0)])>=h,('missing 7',t,key,h,z,old))
            seven.append((key,h))
            continue
        if t==0:need((p['wallSpeedRetentionTimer']>0)==(k!='0'),'bank')
        group=poses[k]
        z=probes.p.state(p,t,group[-1]if t else None)
        if k!='0'and t==5:
            need(z[3]in [1,36,38,40,42,44] and max(z[4:6])<=289 and max(z[6:8])<=337 and
                 z[8]==6 and z[9]==z[11]==z[12]==0 and 2716<=x<=2732 and -1693<=y<=-1681,'W layer')
        need(t==len(group) and x<2892,'past gate')
        group.append(z)
    need(len(seven)==94 and set(poses)=={'0','6','7'} and min(map(len,poses.values()))>=16,'short probe')
    return poses,dict(root=sh(g.START),source=sh(g.MOVIE),simulator=sh(g.EXE),splits=obs,first=hit,
        sensors=eq,seventh=len(seven),stock=recharges,calls=len(meta),
        samples={k:[v[0],v[5],len(v)]for k,v in poses.items()})
def verify(folder,art):
    poses,e=films();f=folder/'steps8';cnt=0
    with f.open('w',encoding='ascii')as file:
        for rows in poses.values():
            for z in rows:print(*z,file=file)
            cnt+=len(rows)-1
    r=wsl(art[0],art[1],0,31,0,2892,f)
    need(r.split()==['1','tested',str(cnt)],'missing checks')
    e.update(edges=cnt,stepSha=sh(f))
    return e
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=C)as d:
        f=Path(d);x=verify(f,build(f))
        print(x['first'],x['sensors'],x['stock'],x['calls'],x['edges'])
~~~~~~

<a id="src-lattice-py"></a>
## lattice.py

[回到本节](README.md)

~~~~~~python
"""A static prefix in 8. The original falling block has not translated.
All costs are from the original room, never from a film."""
import sys, tempfile, json, subprocess, math
from pathlib import Path
C=Path(__file__).resolve().parent
sys.path.insert(0,str(C.parent/'abutment'))
from throat import *
import throat
def grid(folder):
    _,r,_,F=atlas()
    x=2696;y=-1856
    u=r['8'];v,=[k for k in u['entities'] if k['type']=='fallingBlock']
    need([v[k]for k in ('x','y','width','height')]==[2808,-1800,16,56],'stone')
    F=F|box(2808,-1800,16,56)
    a=[(e['x']-x,e['y']-y,e['width'],5)for e in u['entities']if e['type']=='jumpThru']
    c=[(e['x']-x,e['y']-y,e['width'],8)for e in u['entities']if e['type']=='crumbleBlock']
    line=lambda v:str(len(v))+' '+' '.join(str(q)for b in v for q in b)
    out=['1 2696 -1856 20 36 175 24 152 184 184',line(a),'0','0',line(c)]
    for j in range(-3,30):
        out.append(''.join('1' if (x//8+i,y//8+j)in F else '0'for i in range(-3,43)))
    path=folder/'stone.grid';path.write_bytes(('\n'.join(out)+'\n').encode())
    return path
def build(folder):
    h=throat.header(folder);g=grid(folder);exe=folder/'cost8'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',folder,
        C/'cost8.cpp','-o',exe,capture=False)
    return exe,g,[h,sh(g),sh(C/'cost8.cpp')]
def run(a,family,n,dense=0,target=2880):
    text=wsl(a[0],a[1],family,n,dense,target,timeout=260)
    data=[list(map(int,t.split()))for t in text.splitlines()]
    return dict(head=data[0],rows=data[1:])
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=C) as d:
        a=build(Path(d))
        for i in [0,1,2]:
            b=run(a,i,int(sys.argv[1]),target=int(sys.argv[2]))
            print(b['head'],flush=True)
            print(*[t for t in b['rows']if t[0]%4==0 or t[1] or t[2]][:15],sep=' ',flush=True)
~~~~~~

<a id="src-lintel-py"></a>
## lintel.py

[回到本节](README.md)

~~~~~~python
"""Validate the original spatial cuts in the three rooms.  No state
or position read from the movie is used as a condition here."""
from lattice import *
import socketcut
def shape(r,at,F):
    s=cert('spindle')['sections']
    for k in ('6c','7','7z','8z','8','8b'):
        u=r[k]
        need(not at[k].get('space',False)and at[k]['windPattern']=='None'and not u['triggers'],'unexpected field')
        need([u[t]for t in ('x','y','width','height')]==s['rooms'][k],'wrong room')
        if k in ('7','8','8b','8z'):
            objs=sorted([o['type'],o['x'],o['y'],o.get('width'),o.get('height'),o.get('nodes',[])]
                 for o in u['entities']if o['type']not in ('wire','fakeWall','strawberry')
                  and not o['type'].startswith('spikes'))
            need(objs==s['facts'][k],('moving geometry',k))
    need([r[k]['spawns']for k in ('7','8','8b')]==[[[2600,-1480]],
         [[2720,-1704],[3008,-1808],[2960,-1680],[2908,-1792]],[[3024,-1808]]],'respawn')
    need(all(o['type']in ('wire','strawberry','jumpThru','refill')or o['type'].startswith('spikes')
             for o in r['8zb']['entities']) and
         [o['type']for o in r['8zb']['triggers']]==['cameraTargetTrigger'] and
         at['8zb']['windPattern']=='None'and not at['8zb'].get('space',False),'detour impulse')
    # Enumerate the ENTIRE extended strip including false floors
    # beyond the first vertical target. Preserve the split components.
    supports={};above={}
    for k,w,e,a,b in [('7',2540,2852,-1690,-1441),('8b',3108,3332,-1922,-1709)]:
        t={};other={}
        for j in range(a,b+1,1):
            if j%8:continue
            v=[i for i in range(w,e+1)if not box(i-4,j-6,8,6)&F and box(i-4,j,8,1)&F]
            if v:
                if j<(-1672 if k=='7'else -1904):
                    other[str(j)]=[[min(z),max(z)]for _,g in itertools.groupby(enumerate(v),lambda a:a[1]-a[0])
                          if (z:=[x for _,x in g])]
                    continue
                need(v==list(range(min(v),max(v)+1)),'split floor')
                t[str(j)]=[min(v),max(v)]
        supports[k]=t;above[k]=other
    need(above=={'7':{'-1688':[[2756,2772],[2844,2852]],'-1680':[[2812,2820]]},
                 '8b':{'-1920':[[3332,3332]]}},'outer shelves')
    need(supports=={'7':{'-1488':[2629,2659],'-1480':[2613,2628]},
        '8b':{'-1872':[3285,3300]}},'new recharge')
    def strip(left,right,y,z,p,q):
        for i in range(left,right+1):
            v=[j for j in range(y,z+1)if not box(i-4,j-6,8,6)&F]
            need(v==list(range(p,q+1)),('gate changed',i,y,v[:2],v[-2:]))
        return [left,right,y,z,p,q]
    gaps=[strip(2696,2703,-1856,-1661,-1786,-1768),
          strip(2877,2891,-1880,-1659,-1754,-1680),
          strip(3093,3107,-1922,-1736,-1794,-1736),
          strip(2368,2375,-1888,-1660,-1866,-1856),
          strip(2688,2696,-1884,-1660,-1786,-1768)]
    need(box(3008,-1808,24,152)<=F and box(2384,-1816,8,72)<=F,'end sweep or side return')
    need(all(box(2421-4,j-6,8,6)&F for j in range(-1866,-1855)),'red overshoot')
    # The first bottom departure in the lattice must enter room 7.
    under=0
    for h in (6,11):
        for j in range(-1675,-1667):
            cols=[i for i in range(2700,2892)if not box(i-4,j-h,8,h)&F]
            need(cols==list(range(2716,2733)) and all(not box(i-4,j-h+4,8,h)&F
                  for i in cols)and -1672<=j-h/2+12<-1456,'bottom')
            under+=len(cols)
    need(not at['8'].get('disableDownTransition',False),'lower shutter')
    # Eight's western cut, 7's shaft and the eastern confinement of 8b.
    need(box(3328,-1920,8,192)<=F and box(2824,-1672,16,216)<=F,'outer boundary')
    g=cert('landmarks')['conditionedRoof']
    for i,b in [('6c',[2596,2612]),('7',[2716,2732]),('8b',[3276,3300])]:
        need(g[i]['ok'] and g[i]['upFloorXRanges']==[b],'upper opening')
    for x in range(2716,2733):
        need(min(r['8']['spawns'],key=lambda a:(a[0]-x)**2+(a[1]+1670)**2)==[2720,-1704],'reset')
    return dict(support=supports,outer=above,sections=gaps,slots=s['facts']['8'],bottom=under)
def slot(r,F):
    # Same 5-check shape proof as at Abutment 4/5, but here the
    # straight approach is 16 pixels wide, not 24.
    t=-1672;left=2716;right=2732;f=-1681
    g=cert('landmarks')['conditionedRoof']['7']
    need(g['survivingFootAtLeast']==t+3 and g['rise']<=6 and all(
         e['y']>t+42 for e in r['7']['entities']),'old roof')
    for j in range(t+3,t+36):
        legal=[i for i in range(2540,2853)if not box(i-4,j-6,8,6)&F]
        if j<=t+11:need(legal==list(range(left,right+1)),('late corner',j))
        need(not any(box(i-4,j-5,8,6)&F for i in legal),'coyote')
    for j in range(f-10,f+1):
        for h in (6,11):
            need(not box(left-4,j-h,24,h)&F and
              all(box(v-4,j-h,8,h)&F for v in (left-1,right+1)),('wall',j,h))
    need(not box(left-4,f-12-11,24,23)&F,'new shoulder')
    step=lambda n:n*dt+Q(1,2**18)
    times=[]
    for i in range(1,6):
        u=(i-1)*step(105)+i*step(40)+Q(1,2)
        times.append([math.floor(u),math.floor(u+step(105))])
    need(times==[[1,2],[3,5],[6,7],[8,10],[10,12]] and waits(.06)==4 and
       240*dt-Q(1,2**18)>4 and 16>6 and 337>=280*1.201,'hold')
    # Up-transition clamp with 4 pixels clearance.
    need(r['8']['height']+r['8']['y']-5==f and r['7']['y']==t,'anchor')
    return dict(wall=[left,right,f],steps=times,free=289,bank=337,clock=6)
def native():
    t=socketcut.physics()
    need(t['waits']==[4,6,10,12,15],'timer')
    for file,h in cert('baton')['rails']['files'].items():
        need(sh(KB/(file+'.cs'))==h,'changed source')
    for item,tests in [
       ('FallingBlock',['private bool PlayerFallCheck()', 'return HasPlayerRider();','private IEnumerator Sequence()', 'yield return 0.2f;', 'float speed = 0f;', 'MoveVCollideSolids(']),
       ('Player',['if (dashRefillCooldownTimer > 0f)','else if (!Inventory.NoRefills)', 'else if (onGround &&', 'RefillDash();', 'base.Update();','MoveH(Speed.X * Engine.DeltaTime, onCollideH);', 'MoveV(Speed.Y * Engine.DeltaTime, onCollideV);']),
       ('Player',['private void OnCollideH(', 'if (Speed.Y == 0f && Speed.X != 0f)','for (int i = 1; i <= 4; i++)','!CollideCheck<Solid>(vector2) && CollideCheck<Solid>(vector2 - Vector2.UnitY * num)', 'MoveVExact(i * num);']),
       ('Player',['private void ClimbBegin()', 'Speed.X = 0f;', 'for (int i = 0; i < 2; i++)']),
       ('Player',['public override bool IsRiding(Solid solid)','Position + Vector2.UnitX * (float)Facing', 'return base.IsRiding(solid);']),
       ('Actor',['protected bool TrySquishWiggle(', 'i <= wiggleX', 'k <= wiggleX']),
       ('Player',['protected override void OnSquish(', 'TrySquishWiggle(data, 3, 5)']),
       ('ZipMover',['private IEnumerator Sequence()', 'if (!HasPlayerRider())','yield return 0.1f;', 'yield return null;', 'MoveTo(vector);','yield return 0.5f;']),
       ('CrumblePlatform',['base(position, width, 8f','private IEnumerator Sequence()']),
       ('Level',['public void EnforceBounds(', 'player.Left < (float)bounds.Left', 'player.Right > (float)bounds.Right','player.BeforeSideTransition()', 'player.BeforeUpTransition()'])]:
        socketcut.order(KB/(item+'.cs'),tests)
    return {k:sh(KB/(k+'.cs'))for k in 'Player Actor Solid Level Spring FallingBlock ZipMover CrumblePlatform Spikes Platform'.split()}
if __name__=='__main__':
    _,r,a,F=atlas()
    print(len(native()),slot(r,F),shape(r,a,F)['sections'])
~~~~~~

<a id="src-ramp-py"></a>
## ramp.py

[回到本节](README.md)

~~~~~~python
"""H=-foot-2*min(0,r). Units 0.001 pixels. A horizontal
exit needs height 1808 before the read in which the camera starts."""
from lattice import *
def packets(day):
    # threshold, advance, saturating credit before the main move
    b=1749000 if day>=32 else 1722000
    return [(0,0,3000000),(0,b,b),(1773000,1000,1793000),(1786000,6000,1793000)]
def arms(a):
    yield min(11,a+1),(4001 if a<10 else 3170)
    if a==11:yield 0,0
def value(v,day):
    return max(min(top,v+d)for test,d,top in packets(day)if v>=test)
def tail(t,h):
    row={i:h for i in range(12)};log=[]
    while True:
        log.append(max(row.values()))
        if log[-1]>=1808000:break
        q={};day=t+len(log)
        for i,v in row.items():
            base=value(v,day)
            for j,d in arms(i):q[j]=max(q.get(j,0),base+d)
        row=q
        need(len(log)<64,'impossible')
    return log
def reverse(t,n):
    # Backsolve for starting height to reach the 1808 line in
    # n or fewer more player updates. Check the two adjacent values.
    th=[1808000]*12
    for day in range(t+n,t,-1):
        r=[]
        for a in range(12):
            alts=[max(test,th[k]-m-d)for k,m in arms(a)
                    for test,d,top in packets(day)if th[k]-m<=top]
            r.append(min([1808000]+alts))
        th=r
    v=min(th)
    need(v>0 and len(tail(t,v-1))>n+1>=len(tail(t,v)),('inverse',t,n,v))
    return v
def cost(t,h):
    a=tail(t,h);n=len(a)-1
    r=reverse(t,n-1)
    need(a[-2]<1808000<=a[-1] and h<r,'weak inverse')
    return [t,h,n,a[-2],a[-1],r,t+n+1]
def prices(rows):
    # The mover cannot operate through read 31. After this, even
    # bypassing every hazard, the tooth still forces a low sweep.
    early=[cost(t,max(post,(pre+4001 if pre else 0),1688000)) for t,post,pre,*_ in rows if post or pre]
    return early+[cost(32,1759001)]
def main():
    with tempfile.TemporaryDirectory(dir=C) as d:
        a=build(Path(d))
        for i in (0,1,2,3):
            row=run(a,i,31 if i!=2 else 18,target=2892)['rows']
            print(i,next((u for u in row if u[3]),None),prices(row)if i!=3 else min(v[-1]for v in prices(row)),flush=True)
if __name__=='__main__':main()
~~~~~~

<a id="src-rebuild-py"></a>
## rebuild.py

[回到本节](README.md)

~~~~~~python
"""Run both the dense closure and the delta scheduler from the raw terrain."""
from ramp import *
import argparse,time
# The last job is diagnostic only: allow an arbitrary sign & size of
# return on the very same arrival as a live upward attack.
jobs={'A':(0,31),'W':(1,31),'R':(2,15),'both':(3,25)}
def verify(art,k,v):
    i,n=jobs[k]
    need(art[2]==v['source'],'version')
    a,b=v['delta'],v['full']
    for data,dense in ((a,0),(b,1)):
        need(data['head'][:5]==[i,n,dense,2892,0],'early cutoff')
        rows=data['rows']
        need([x[0]for x in rows]==list(range(6 if i==1 else 1,n+1)),'coverage')
        need(all(len(t)==6 and t[-1]<1851000 for t in rows),'upper seam')
    need(a['head'][-1]==b['head'][-1]and a['head'][5]<b['head'][5]and
         a['rows']==b['rows'],'unequal closure')
    wake=next((t[0]for t in rows if t[3]),n+1)
    touch=next((t[0]for t in rows if t[1]or t[2]),n+1)
    if i==3:
        need(touch==8,'counterfactual')
        return dict(first=touch,notUsed=True)
    # Even leave out one full wait call at the end. At least
    # 12 calls after the yielding call are required before movement.
    need(min(wake,touch)+waits(.2)>n,'moving block')
    if i==2:
        need(wake==touch==n+1,'early reload')
        return dict(earliestPossible=touch,withMask=28-2+touch)
    data=prices(rows)
    need(wake==20+i and touch==25 and min(u[-1]for u in data)==42+i,'shift')
    return dict(first=touch,activation=wake,body=min(u[-1]for u in data),tail=data)
def check(art,k):
    v=read(C/('case-'+k+'.json'))
    need(v['bill']==verify(art,k,v),'wrong tail')
    return v
def rebuild(art,k,write):
    tic=time.monotonic()
    i,n=jobs[k]
    print('run',k,flush=True)
    b=dict(source=art[2],delta=run(art,i,n,0,2892),full=run(art,i,n,1,2892))
    b['bill']=verify(art,k,b)
    if write:(C/('case-'+k+'.json')).write_bytes((json.dumps(b,indent=1)+'\n').encode())
    need(b==check(art,k),'changed run')
    print(k,b['bill'].get('body'),b['full']['head'][5:],round(time.monotonic()-tic,1),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true');p.add_argument('names',nargs='*')
    z=p.parse_args()
    with tempfile.TemporaryDirectory(dir=C)as d:
        art=build(Path(d))
        for k in z.names or jobs:rebuild(art,k,z.write)
~~~~~~

<a id="src-satchel-py"></a>
## satchel.py

[回到本节](README.md)

~~~~~~python
"""Vertical price in 7, and 8b after the final tooth (unassisted).
An edge (r,d,c) tests h>=r and offers min(h+d,c).  Floors
below the current supremum cannot raise it when buying stock."""
from lattice import *
from functools import lru_cache
import hashlib
KEYS=tuple((i,m) for i in range(12)for m in range(2))
target={7:1667000,88:1899000}
INF=9000000
def combine(a,b):
    r,d,c=a;lo,inc,cap=b
    if c>=lo:yield max(r,lo-d),d+inc,min(c+inc,cap)
@lru_cache(None)
def table(n,before11,free,clone):
    edges=[]
    for i,m in KEYS:
        src=(i,m)
        supply=[(m,(0,0,INF))]
        if free:supply.append((1,(0,0,INF)))
        if not m and i>=5:supply.append((1,(0,0,1593000) if n==7 else (1872000,0,1873000)))
        for c,origin in supply:
            for launch in (False,True):
                if launch and (not c or i!=11 or before11):continue
                dst=(0,0) if launch else (min(11,i+1),c)
                grants=[(0,0,INF)]
                if n==7:
                    for s in (1480000,1488000):
                        grants.append((s-19000,1000,s+1000))
                        if i<=10:grants.append((s-6000,6000,s+1000))
                main=[(0,0 if launch else 3000,INF)]
                if i<10:
                    if n==7 or not c or clone:main.append((0,4001,INF))
                    else:main.append((1868000,4001,1873000))
                for p in grants:
                    for b in combine(origin,p):
                        for q in main:
                            for r,d,cap in combine(b,q):
                                edges.append((src,dst,r,d,cap))
    return tuple(edges)
def inject(n,t):
    if n==88:return {(i,j):1795000 for i,j in KEYS}if not t else {}
    if not t:return {(11,1):1461000}
    if t>=12:return {q:(1489000 if t<30 else 1561000)for q in KEYS}
    return {}
def need_before(n,deadline):
    val=target[n]
    q={k:val for k in KEYS}
    margin=[]
    for t in range(deadline,-1,-1):
        for k,h in inject(n,t).items():margin.append([q[k]-h,t,*k,h,q[k]])
        if t==0:break
        prev={k:val for k in KEYS}
        for src,dst,r,d,b in table(n,n==7 and t<=11,False,False):
            if b<q[dst]:continue
            l=max(r,q[dst]-d)
            need(min(l+d,b)>=q[dst] and (l<=r or min(l-1+d,b)<q[dst]),'inverse edge')
            prev[src]=min(prev[src],l)
        q=prev
    return min(margin)
def compute(n,free=False,clone=False):
    layer=[inject(n,0)];p=target[n];arcs=0
    while max(layer[-1].values())<p:
        t=len(layer);q=inject(n,t);a=layer[-1]
        for src,dst,r,d,c in table(n,n==7 and t<=11,free,clone):
            if a.get(src,-1)>=r:
                q[dst]=max(q.get(dst,0),min(a[src]+d,c));arcs+=1
        layer.append(q)
        need(t<=100,'cutoff')
    if free or clone:return t
    rev=[need_before(n,t-1),need_before(n,t)]
    need(rev[0][0]>0>=rev[1][0],'failed inverse')
    return dict(steps=t,peak=[max(a.values())for a in layer],
           inverse=rev,edges=arcs,cells=sum(map(len,layer)),digest=hashlib.sha256(
                repr([sorted(a.items())for a in layer]).encode()).hexdigest())
def vertical():
    a=compute(7);b=compute(88)
    s=cert('spindle')
    gates=[next(i for i,h in enumerate(s['calendarPeaks'][0])if h>=u)for u in (1478000,1550000)]
    need(gates==[4,22] and waits(.2)>8 and waits(.1)==6,'early rock')
    need(s['fall'][2]<-1794000 and s['fall'][9]<-1760000,'down')
    acts=[a['steps'],b['steps']]
    need(acts==[60,31],('stock',acts))
    return dict(seven=a,dry=b,firstPossible=gates,
          withoutStock=[compute(7,True),compute(88,True)],
          simultaneous=compute(88,clone=True))
def lift(n=32,lag=15):
    # Both rails start from rest; a remembered rail need not be
    # the last one physically touched. Use a separate prefix maximum
    # for its ENTIRE unclaimed stroke. No common car index assumed.
    h=cert('baton')['rails']['phases']['80'][1]
    need(len(h)==31 and h==sorted(h)and h[0]==0,'upper phases')
    a=[]
    for j in range(10,n+1):
        k=min(30,max(0,j-lag))
        y=min(30,max(0,min(n,j+12)-lag))
        direct=1766+h[k];grant=h[y];steps=5*(n-j+1)
        a.append([j,k,y,direct,grant,steps,direct+grant+steps])
    return dict(days=a,upper=max(x[-1]for x in a))
if __name__=='__main__':
    for n in (7,88):
        z=compute(n)
        print(n,z['steps'],z['peak'][-3:],z['inverse'],compute(n,True),compute(n,clone=True))
    print(lift()['upper'])
~~~~~~

<a id="src-total-py"></a>
## total.py

[回到本节](README.md)

~~~~~~python
"""Prices include player updates and transition tolls separately.
Abutment before entry into 6; Portico + Sieve after arriving at 9."""
from lattice import *
import chain,sealclock,satchel,rebuild
def red(g):
    k=cert('landmarks')['conditionedRoof'];a=cert('isthmus')
    need(k['7z']['upFloorXRanges']==[[2164,2188]] and
         [u for u in k['7z']['inlets']if u[0]in ('6b','6c')]==[['6b','U',-1420],['6c','S',-1450]] and
         k['7z']['minUpFoot']==-1587 and len(a['via']['before8z'])-1==20 and
         len(a['via']['trigger8z'])-1==21,'approach')
    need(max(t[-1]for t in a['geometry']['rays']['upperBlue']['bands'])==2722,'eastern entry')
    need(g['sections'][3][5]==-1856 and g['sections'][4][4]==-1786,'red link')
    def power(h,s,step,goal):
        v=[h*1000];s*=1000
        while v[-1]<goal*1000:
            z=v[-1]
            if z>=s-19000:z=max(z,min(z+7000,s+2000))
            v.append(z+step)
        return v
    tower=power(1590,1608,4001,1725)
    # Even discount seven pixels of rise at every chance at 1792.
    low=power(1755,1792,5000,1808)
    drop=list(range(-1844,-1786+8,8))
    need(len(tower)-1==31 and len(low)-1==8 and len(drop)-1==8 and
        drop[-2]<-1786<=drop[-1],'side price')
    prices=[20,min(28,len(tower)-1),len(drop)-1,len(low)-1,23]
    return dict(tower=tower,drop=drop,rise=low,fees=prices,total=6*40+sum(prices))
def doors(side):
    g=cert('landmarks')['projection']
    a=cert('isthmus')
    t=chain.short(g,'6c','9',8,chain.last)
    need([row[0]for row in a['paths']['after6c']]==t[:27]and len(t)==124,'orbits')
    b=chain.short(g,'6b','6c',3,chain.middle)
    need(b==[['6c'],['6a','6b','6c'],['7zb','6b','6c'],['s0','6b','6c']],'middle')
    rows=[]
    for v in t[1:]:
        n=len(v)
        need(v[-3:]==['8','8b','9'] and v[0] in ('7','7z','6b'),'ending')
        if n<=7:need(not set(v)&{'6zb','s1','11z','10','10a'},'exceptional camera')
        if n==6:
            if v[-5:]==['6c','7','8','8b','9']:
                why='return';price=240+36+28+23
            elif v[:2]==['7','8']:
                why='begin';price=240+12+55+23
            else:
                need(v==['7z','8z','8zb','8','8b','9'],'red')
                why='red';price=side['total']
        elif n==7:
            if ['6c','7','8']in [(['6c']+v)[j:j+3]for j in range(6)]:
                why='7 via 7';price=280+36+23
            else:
                need(v[:2]==['7z','8z'] or v[:3]==['6b','7z','8z'],'red at 7')
                why='7 via 7z';price=280+20+21+23
        elif n==8:
            why='8';price=3*40+5*37+23
        else:raise ValueError(v)
        rows.append([v,why,price])
    lowest=min(9*37+23,min(q[2]for q in rows))
    need(t[0]==['7','8','8b','9'] and lowest==327,'cheap escape')
    return dict(nonstandard=rows,three=b,minimum=lowest)
def combine(lanes,v,d,lift):
    old=cert('viaduct')
    q=cert('abutment')['bill']
    need(old['bridge']['best']==[52,52,53] and old['ledger']['first6b']-557==193 and
         q['prices']==[95,104,98,89,94,112],'early')
    need(lift['upper']==1886 and len(lift['days'])==23,'mover')
    # Reload of 7 uses the old 36; two boundary discounts around
    # any reconstruction. 8b still has to pass beneath the tooth.
    rise7=min(28+36-2,v['seven']['steps'])
    across=min(lanes['A']['bill']['body'],lanes['W']['bill']['body'],lanes['R']['bill']['withMask'])
    rise8b=min(v['dry']['steps']+3-1,33,28+21-2)
    from7=3*40+rise7+across+rise8b
    need([rise7,across,rise8b,from7]==[60,42,33,255]and
          d['minimum']>=40+31+from7,'cap')
    # Direct initial 6b->6c: reuse each j and the truncation 31,
    # not a sum of separately maximized gains.
    through=[]
    for j,a,b,c,x,y,*_ in old['bridge']['rows']:
        row=[j]+[h+40+min(d['minimum'],min(t,31)+40+from7) for h,t in [(a,x),(b,y),(c,y)]]
        through.append(row)
    main=[min(row[i]for row in through)for i in (1,2,3)]
    # 3 intermediate doors do not pass s1; from the first 6c
    # we can still use the old 55. Four or more: fall back to 259.
    other=[3*37+min(4*40+12+55+28+23,d['minimum']),4*37+259]
    need(main==[387,387,388]and other==[389,407],('overlap',main,other))
    middle=193+min(main+other)
    p=cert('portico')['fees'];s=cert('sieve')
    base=sum(q['prices'])+middle
    forks=[base+p[k]for k in ('from9','from9West')]
    end=[min(s['bill'][k])for k in ('afterE','afterW')]
    east,west=[a+b for a,b in zip(forks,end,strict=True)]
    need([middle,base,forks,end,east,west]==[580,1172,[1314,1318],[447,568],1761,1886],'sum')
    return dict(body=[rise7,across,rise8b],from7=from7,joins=through,standard=main,other=other,
        middle=middle,first9=base,firstFork=forks,tail=end,lower=min(east,west),western=west,
        ms=17*min(east,west),westMs=17*west,upper=2887,open=2887-min(east,west),optimal=False)
def safety(b):
    h=cert('sieve');p=h['windows'];e=cert('switchback')['bill']
    need(p==sealclock.limits() and p['uniform']==2192 and b['western']-1<=p['uniform'],'sign window')
    need(e['camera']['all']==15*37 and p['doors']==[6,7,2,4] and
         h['bill']['afterE'][1]==155+8*37 and h['bill']['afterW']==[568,568],'tape prices')
    # This gate only covers through the first 11:E (not beyond
    # a cassette). If W is first there is at least one extra camera
    # between reaching W and E, even granting the false direct link.
    cut=[(b['firstFork'][1]-1,15),(b['lower']-1,24),(b['western']-1,25)]
    terms=[sealclock.peak(900,t-37*k+20) for t,k in cut]
    stale=sealclock.peak(900,b['western']-1-24*37+20)
    need(stale[-1]<0 and min(q[-1]for q in terms)>0,'unprotected tape')
    file=ROOT/'fork1/race_resume/result.json';z=read(file)
    need(sh(file)==h['bill']['formal'] and
        [z[k]for k in ('map','slot','side','valid','completed','recorded_from_start','paid_game_ticks','native_ticks_100ns')]==
        ['Celeste/1-ForsakenCity',14,'A',True,True,True,2887,490790000],'score')
    return dict(uniform=p['uniform'],limits=cut,guards=terms,oldUnusable=stale,official=sh(file))
if __name__=='__main__':
    import lintel
    _,r,a,F=atlas();s=red(lintel.shape(r,a,F));d=doors(s)
    print(s['total'],d['minimum'])
    v=satchel.vertical()
    z=combine({k:read(C/('case-'+k+'.json'))for k in rebuild.jobs},v,d,satchel.lift())
    print({k:w for k,w in z.items()if k!='joins'},safety(z))
~~~~~~

<a id="src-westward-py"></a>
## westward.py

[回到本节](README.md)

~~~~~~python
"""Specific real prefix at 8b. Do not fix the input after the cut.
All direct prices below come from proved ordinary last-E offers."""
from lattice import *
from echo8 import g
import collections
def marker():
    base=g.join(g.ROW[:12],enter_after_last=True)
    loc=g.sim.expand(g.ROW[12])[:79]
    movement=base+g.sim.compress(loc)
    b,full=g.runs([dict(inputs=v,time=True,player=True,stop_on_room=False,track=['ZipMover'])
                   for v in [movement,g.join(g.ROW)]])
    n=len(b['frames']);start=read(g.START)['frame'];f=n+start
    need(full['frames'][:n]==b['frames'] and full['times'][:n]==b['times'] and
         b['room']=='8b' and not b['transitioning'] and f==2835 and
         b['frames'][-1][0]==f and b['time']==1777*170000 and
         full['time']==2887*170000 and full['events'][-1][1:]==['cutscene','end_city'],'prefix')
    carts=[]
    for key,t in sorted(b['tracked'].items()):
        if '@8b#' not in key:continue
        k=next(i for i,x,y in t if y!=t[0][2])
        hit=next((i for i,x,y in t if y==-1808),None)
        need(max(a[2]-c[2]for a,c in zip(t,t[1:]))<=3,'direct steps')
        carts.append([key,k,hit,t[-1]])
    need(carts==[['Celeste.ZipMover@8b#0',2802,2829,[f,3152,-1808]],
                 ['Celeste.ZipMover@8b#5',2815,None,[f,3240,-1780]]],('zip clocks',carts))
    p=b['player'];initial={k:p[k]for k in ('Position','movementCounter','Speed','DashDir',
           'dashCooldownTimer','StateMachine.State','beforeDashSpeed','wallSpeedRetentionTimer',
           'currentLiftSpeed','lastLiftSpeed','hopWaitX','climbHopSolidPosition','forceMoveXTimer','Dashes')}
    need(list(initial.values())==[[3292,-1781],[-.23409435,-.15000343],[0,-240],[0,-1],
         .18333331,2,[0,-250],0,[0,0],[0,-133.76195],0,[3240,-1778],.16666661,0],'state')
    return dict(officialInputs=sh(g.MOVIE),local=loc,raw=n,baseFrame=start,frame=f,paid=1777,
               hero=initial,carts=carts)
def ceiling(f,n=15):
    p=f['hero']
    need(f['paid']==1777 and 0<=n<=15 and waits(.5)>=30,'turnaround')
    # 10 main, one pre-sweep, 5 correction, 3 vertical-pusher.
    # Give even the 325 reset at the very first control.
    s=325+5*41
    step=math.ceil(s*dt+Q(1,2**16)+1)+1+5+3
    x=p['Position'][0]-step*5
    need(s==530 and step==19 and x>3191 and p['dashCooldownTimer']>6*dt,'too close')
    a=-f['carts'][1][-1][-1]
    remaining=1808+p['climbHopSolidPosition'][1]
    need(a==1780 and remaining==30 and f['frame']-f['carts'][0][2]+n<30,'remaining time')
    points=[['free',0,1782+5*n+remaining]]
    for j in range(1,n+1):
        pts=remaining+5*(n-j+1)
        points.append(['R',j,min(1808,a+3*j)+6+pts])
        if j>=6:points.append(['L',j,1808+6+pts])
    peak=max(v for _,_,v in points)
    need(peak==1894<1899,'missed threshold')
    return dict(x=x,length=n,pointer=remaining,cases=points,peak=peak)
def prices(f,q):
    a=cert('keystone');b=cert('sash');c=cert('sieve')['relation']
    v=[t[-2]for t in a['coverage']['table']]+[t[-2]for t in b['proof']['new']]+[t[8]for t in c['rows']]
    need(len(v)==1450 and max(v)==2099 and a['prices']['WtoE']==121 and
         cert('portico')['fees']['from9West']==146,'parent offers')
    first=f['paid']+min(q['length']+1+40,2*37,28+38)
    west=first+146;last=west+121
    need(first==1833 and west==1979 and last==2100 and
         c['strictFromW']==west and c['strictAtPrevious']==sum(u<last-1 for u in v)==1443,'price')
    return dict(first9=first,firstW=west,lastE=last,labels=len(v),guarantees=sorted(
        [k,n]for k,n in collections.Counter(last-u for u in v).items()),
        saving=min(last-u for u in v),strictIfEarlier=sum(u<last-1 for u in v))
def newcut():
    f=marker();q=ceiling(f)
    return dict(real=f,bound=q,dominance=prices(f,q))
if __name__=='__main__':print(newcut()['dominance'])
~~~~~~
