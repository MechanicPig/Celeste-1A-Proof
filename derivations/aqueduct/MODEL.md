# aqueduct · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Aqueduct.lean](Aqueduct.lean)

- [basin.py](#src-basin-py)
- [calibrate8.py](#src-calibrate8-py)
- [channels.py](#src-channels-py)
- [eight.cpp](#src-eight-cpp)
- [library8.py](#src-library8-py)
- [rock8.py](#src-rock8-py)
- [spill.py](#src-spill-py)
- [verify_aqueduct.py](#src-verify-aqueduct-py)

<a id="src-basin-py"></a>
## basin.py

[回到本节](README.md)

~~~~~~python
"""Keep all short histories, including returns and the red bank."""
from channels import *
import turns
from collections import Counter
def bank():
    _,r,a,F=atlas()
    g=cert('landmarks')['conditionedRoof']
    u=cert('spindle')
    sr=cert('capstan')['westPath']
    need(sr['costs']==[23,28,15,9,23] and sr['total']==346,'red record')
    need(['s0','S',-1522]in g['7z']['inlets'] and 1523+10*5<1579,'high side')
    need(g['7z']['upFloorXRanges']==[[2164,2188]]and g['7z']['ok'],'8z inlet')
    z=r['8z'];need(z['spawns']==[[2168,-1608],[2368,-1856]]and not z['triggers']and
        a['8z']['windPattern']=='None'and not a['8z'].get('space',False),'red respawn')
    for x in range(2164,2189):
        for y in range(-1590,-1578):
            need((x-2168)**2+(y+1608)**2<(x-2368)**2+(y+1856)**2,'spawn assignment')
    facts=sorted([o['type'],o['x'],o['y'],o.get('width'),o.get('height'),o.get('nodes',[])]
             for o in z['entities']if o['type']not in ('wire','fakeWall','strawberry')and not o['type'].startswith('spikes'))
    need(facts==u['sections']['facts']['8z'],'red map')
    old=cert('portcullis')['red']['tower']
    need(old[30]==1724030 and old[31]>=1725000,'old sensor')
    # Fire from 31, even permit first movement on 38. Before the
    # next plate, supply all movement up front at 38, plus five/read.
    rail=u['timing']['rail']['64']
    need(rail[6]==20 and 30+13==43 and 43-38+1==6,'pursuit')
    first=old[30]+7000*5
    # The uniform any-window bound alone fails. This is a freshly
    # started upward car: even a stroke of 80 cannot exceed four.
    broad=max(first,1774000)+2*rail[6]*1000+6*5000
    early=cert('baton')['rails']['phases']['80'][1]
    need(early[:7]==[0,0,0,1,2,3,4] and broad==1844000,'launch from rest')
    upper=max(first,1774000)+2*early[6]*1000+6*5000
    need(upper<1837000,'late board')
    fresh=1610000+17*5000
    need(fresh<1725000 and 28-2+18==44,'low rebuild')
    return dict(old=old[30],arm=31,first=first,slab=upper,reload=fresh,price=44,anyWindow=broad)
def detours(mid8,red):
    pc=cert('capstan');w=pc['detours']
    # Regenerate every one of the inherited upper walks first.
    need(turns.orbits([69,42,35],turns.red())==w,'changed bypass map')
    before=cert('flume')['detours']['after']
    need(len(before)==len(w['paths'])==123,'count')
    out=[]
    for (v,base,u,prior),(v0,_,tag,fee) in zip(w['paths'],before):
        need(v0==v and base==fee,'order')
        n=len(v);k=u;c=prior;a=['6c']+v
        to7=any(a[i:i+3]==['6c','7','8']for i in range(n-1))
        red8=any(a[i:i+3]in (['6c','7z','8z'],['6b','7z','8z'])for i in range(n-1))
        if n==6 and u=='head':
            need(v[:2]==['7','8'] and v[2]in ('7','7a','8b','8zb','9z'),'head')
            if v[2]=='7':
                need(v[3:]==['8','8b','9'],'returns')
                c=prior-2+28;k='down again'
            else:
                c=prior-2+18
        elif n==6 and u=='red':
            need(v==['7z','8z','8zb','8','8b','9'],'red')
            c=prior-28+red['price']
        elif u=='return':
            need(v[-5:]==['6c','7','8','8b','9']and to7 and n in (6,7),'via 7')
            c=prior-28+42 if n==6 else prior+42
        elif n==7 and u=='red':
            need(red8,'red via 7')
            c=prior-28+red['price']
        elif n==8 and prior<360:
            if red8:
                # No need to rely on precise 8z activation here; add the
                # other half of the two-room price when only one is paid.
                if u=='via 7z':
                    need(tag not in ('red 8z','broad seven')and prior==fee+20,'short red')
                    c=prior+21
                else:
                    need(u=='other'and tag=='red 8z'and prior==fee,'wide red')
                    c=prior+20
            else:
                need(any(a[i:i+3]==['s0','7z','8z']for i in range(n-1))and
                     tag in ('red 8z','west sill') and u in ('other','via 8z'),'far red')
                c=prior+11;k='upper side'
        need(c>=360,('competing path',k,c,v))
        out.append([v,prior,k,c])
    # Last two normal cameras even on longer histories.
    long=7*37+2*40+23
    counts=Counter((len(v),k)for v,b,k,c in out)
    stats=[[n,k,counts[n,k],min(c for v,b,u,c in out if k==u and len(v)==n)]for n,k in sorted(counts)]
    best=min(long,min(z[-1]for z in out))
    cut=best-40-(69+mid8+35+120)
    need(cut>=40,'6c truncation')
    return dict(bases=w['before'],moves=w['into6c'],paths=out,groups=stats,long=long,minimum=best,cap=cut)
def bill(eight,arms):
    old=cert('capstan')['bill'];head=cert('winch')['bill'];v=cert('viaduct')
    f=cert('flume')
    costs=[69,eight,35]
    need(old['body']==[69,42,35] and costs==[69,56,35]and
         head['first6']==616 and head['mid']==614 and head['lower']==1874,'parts')
    p=sum(costs)+120
    cap=arms['minimum']
    need(p==280,'main')
    need(cap>=40+40+p and arms['cap']==cap-40-p and arms['cap']>=40,'6c truncation')
    need(min(x[-1]for x in f['first'])==64 and f['joint']['total']==124,'middle')
    base=64+40+124+120+p
    rows=[[j]+[u+40+min(cap,min(v1,31)+40+p)for u,v1 in ((a,x),(b,y),(c,y))]
          for j,a,b,c,x,y,*_ in v['bridge']['rows']]
    need([w[0]for w in rows]==list(range(1277,1379)),'portal set')
    leg=[min(r[i]for r in rows)for i in (1,2,3)]
    direct=min(cap,12+40+p)
    extra=[3*37+direct,4*37+direct,5*37+259]
    bridge=min(leg+extra)
    other=[h-398+bridge for h in old['other'][:4]]+[199+u for u in extra]
    mid=min(base,*other);pre=head['first6'];t=pre+mid;fork=[t+x for x in head['segment']]
    E,W=[x+y for x,y in zip(fork,head['tail'],strict=True)]
    need([base,leg,mid,t,E,W]==[628,[412,412,413],628,1244,1888,2011],('full',base,leg,mid,t,E,W))
    return dict(body=costs,from7=p,cap=arms['cap'],first6=pre,after6a=mid-104,core=base,
          spine=bridge,census=rows,legs=leg,other6b=extra,other=other,mid=mid,first9=t,
          fork=fork,segment=head['segment'],tail=head['tail'],after9=head['after9'],
          lower=E,west=W,ms=17*E,westMs=17*W,upper=2887,gap=2887-E,optimal=False)
if __name__=='__main__':
    red=bank();print(red)
    d=detours(56,red);print(d['groups'])
    b=bill(56,d);print({k:v for k,v in b.items()if k!='census'})
    print(turns.signatures(b)['onlyMatched'])
~~~~~~

<a id="src-calibrate8-py"></a>
## calibrate8.py

[回到本节](README.md)

~~~~~~python
"""One-step falsification tests on original room film. In addition,
test the entire eastern tail from its actual passage, not its spawn."""
from channels import *
import rightful,recheck
from run_reed import wslpath
f=rightful.films
def sample():
    d,full,z,src=rightful.chapter()
    state=d/'8.state';u=read(d/'8.plan')['inputs'];snap=read(state)
    raw=f.sim.expand(u)
    need(u in z and src==cert('winch')['physical'][0]['film']['src'][:3],'recording')
    t0=snap['frame'];off=t0-read(f.START)['frame'];base=1572
    _,q=f.runs([dict(state=wslpath(state)),dict(inputs=u,time=True,track=['FallingBlock'],stop_on_room=False)])
    need(full['times'][off-1]==base*170000 and q['frames']==full['frames'][off:off+len(raw)]
         and q['times']==[x-170000*base for x in full['times'][off:off+len(raw)]]and
         q['events'][-1][1:]==['room','8b'] and q['time']==98*170000,'local clock')
    rock,=q['tracked'].values()
    need(all(a[1:]==[2808,-1800]for a in rock),'motion during film')
    p=next(x for x in snap['entities']if x['type']=='Celeste.Player')
    kind,=[o['f']['state']for o in p['c']if o['type']=='Monocle.StateMachine']
    b={**p['f'],'StateMachine.State':kind}
    hist=[recheck.state(b,0)]
    req=[];ident=[]
    for i,k in enumerate(raw):
        t=q['times'][i]//170000
        if i and q['times'][i-1]==q['times'][i]:continue
        for j,tap in enumerate(dict.fromkeys([k,'','L','R','G','R,J,K','L,J,K','L,G,J,K',
              'R,G,J,K','U,G','R,U,G','U,X','U,R,X','R,D,X','G,D,R,Z','X,J','R,Z,J','D'])):
            req.append(dict(inputs=f.sim.compress(raw[:i]+[tap]),time=True,stop_on_room=False,player=True,rows='last'))
            ident.append((i,j,t))
    results=f.runs([dict(state=wslpath(state))]+[dict(batch=req[i:i+88])for i in range(0,len(req),88)])[1:]
    pairs=[];count=[0,0,0];edge=[];skipped=0
    for (i,j,t),a in zip(ident,(s for u in results for s in u['results']),strict=True):
        need(a['ok']and not a.get('warnings'),'probe')
        if not j:need(a['frames'][-1]==q['frames'][i]and a['time']==170000*t,'paid')
        if a['stop']=='death' or a['transitioning']:continue
        p=a['player'];need(a['stop']=='done','output')
        b=hist[t-1];k=recheck.state(p,1,b)
        if not j:
            need(len(hist)==t,'timeline');hist.append(k)
            if k[1]>=2892 and b[1]<2892:edge.append([t,b[1:4],k[1:4]])
        if p['varJumpSpeed']==-185 and p['varJumpTimer']==.2:skipped+=1;continue
        pairs.append(([0]+b[1:],k))
        count[0]+=int(t>=36)
        count[1]+=int(b[1]<2892<=k[1])
        count[2]+=int(k[1]>=2892)
    return pairs,hist,dict(paid=len(hist),pairs=len(pairs),unique=len(set(tuple(b+k) for b,k in pairs)),
         counters=count,cut=edge,spring=skipped,sources=src+[sh(state),sh(d/'8.plan')])
def body(p):
    c=code()
    h=p/'kernel.inc';h.write_bytes(c.encode())
    src=p/'check.cpp';s=(Q8/'eight.cpp').read_text()
    s=s.replace('require(argc==7,','require(argc==8,')
    s=s.replace('    A z{};', '''    if(lane=='P'){
        ifstream cases(argv[7]);e->probes(cases);return 0;
    }
    A z{};''')
    s=s.replace('    vector<array<int,14>> out;', '''    ifstream tail(argv[7]);
    int t,x,y,q,v,h,b,cl,gr,ls,la,tested=0;A a{};
    vector<array<int,14>> out;''')
    s=s.replace('        e->advance();','''        e->advance();
        if(!(tail>>t))break;
        tail>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
         >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la;
        a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;a.hot=h;a.attack=b;
        v=adr(x-m.bx,y-m.by,q);require(g.t==t,"sample clock");
        if(!a.le(e->start.m[v])){
           cerr<<"synthetic tail at "<<t<<" x="<<x<<" y="<<y<<" q="<<q<<endl;
           return 5;
        }
        tested++;''')
    s=s[:s.index('    cout<<int(lane)')]+'''    cout<<"tail "<<tested<<endl;
}
'''
    src.write_bytes(s.encode())
    exe=p/'check';wsl('g++','-std=c++20','-O3','-msse4.1','-Wall','-Wextra','-Werror',
                     '-I',p,src,'-o',exe,capture=False)
    return exe,grid(p,0),grid(p,1),sh(src)
def probes(p):
    a=body(p);pairs,hist,res=sample()
    need(len(res['cut'])==1,'film path')
    i=res['cut'][0][0]
    report=[]
    for lane,items in [('P',[row for pair in pairs for row in pair]),
                       ('D',[[t+1]+v[1:]for t,v in enumerate(hist[i:i+20])])]:
        out=p/'challenge'
        out.write_bytes((''.join(' '.join(map(str,row))+'\n'for row in items)).encode())
        try:r=wsl(*a[:3],lane,'20','393248','0',out).strip()
        except subprocess.CalledProcessError as e:
            print(e.stderr[:430],flush=True);raise
        report.append([r,sh(out)])
        print(lane,r,flush=True)
    return dict(**res,tests=report,driver=a[-1])
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=Q8)as d:print(probes(Path(d)))
~~~~~~

<a id="src-channels-py"></a>
## channels.py

[回到本节](README.md)

~~~~~~python
"""8. Eligibility measured from room opening. Same grid as Portcullis
until the falling body can leave its old position."""
from pathlib import Path
import sys
Q8=Path(__file__).resolve().parent
sys.path.insert(0,str(Q8.parent/'winch'))
from shaft5 import *
def grid(folder,loose):
    _,r,_,F=atlas()
    x,y=2696,-1856
    u=r['8']
    v,=[e for e in u['entities']if e['type']=='fallingBlock']
    need([v[k]for k in ('x','y','width','height')]==[2808,-1800,16,56],'boulder')
    a=[[e['x']-x,e['y']-y,e['width'],5]for e in u['entities']if e['type']=='jumpThru']
    c=[[e['x']-x,e['y']-y,e['width'],8]for e in u['entities']if e['type']=='crumbleBlock']
    if loose:c += [[112,56+i,16,56]for i in range(0,146)]
    else:F=F|box(2808,-1800,16,56)
    line=lambda v:str(len(v))+' '+' '.join(str(q)for b in v for q in b)
    out=['2 2696 -1856 20 36 175 24 152 184 184',line(a),'0','1 240 170 16 6',line(c)]
    for j in range(-3,30):out.append(''.join('1' if (x//8+i,y//8+j)in F else'0'for i in range(-3,43)))
    path=folder/('loose'if loose else'fixed');path.write_bytes(('\n'.join(out)+'\n').encode())
    return path
def code(dry=True):
    s=monitor()
    def edit(a,b):
        nonlocal s
        need(s.count(a)==1,('eight kernel',a[:25]))
        s=s.replace(a,b)
    if dry:
        edit('m.room==2?3084:2667','m.room==3?3084:2667')
        edit('if(a.spring){','if(a.spring&&m.room==3){')
    else:
        edit('auto cut=[&](A h,int v){','auto cut=[&](A h,int v){v=INF;')
        edit('h.late=min(6,int(h.late));','h.late=min(22,int(h.late));')
        edit('if(a.spring){','if(a.spring&&!locked(q)&&!up(q)&&!diag(q)){')
    edit('HI=316','HI=317')
    edit('if(f>195||(m.room>1','if(f>195||(m.room>2')
    return s
def build(p):
    inc=p/'kernel.inc';inc.write_bytes(code().encode());e=p/'eight'
    a=grid(p,0);b=grid(p,1);f=Q8/'eight.cpp'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,f,'-o',e,capture=False)
    return e,a,b,[sh(q) for q in (inc,a,b,f)]
def run(t,s):
    now=time.monotonic()
    try:r=wsl(*t[:-1],*s.split(','))
    except subprocess.CalledProcessError as e:
        print(e.stderr[:500]);raise
    data=[list(map(int,l.split()))for l in r.splitlines()]
    head=data.pop(0)
    print(s,head,data[-1],round(time.monotonic()-now,2),flush=True)
    return dict(key=s,source=t[-1],head=head,rows=data)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=Q8)as tmp:
        t=build(Path(tmp))
        for s in sys.argv[1:]:
            a=run(t,s)
            for q in a['rows']:
                if not q[0]%5:print(q,flush=True)
~~~~~~

<a id="src-eight-cpp"></a>
## eight.cpp

[回到本节](README.md)

~~~~~~cpp
#include "kernel.inc"
struct Trace{
    int t=0,sense=0,hop=0,gate=0,far=0,north=0,high=0,rise=0,handoff=0,free=0;
    int64_t events=0;
    int highClimb=0,face=0,base=0,ever=0,near=0,warm=0;
    int spring=0,cold=0,hanging=0;
} g;
static bool hit(int stage,int key,A p){
    if(!g.t)return false;
    int x=2696+key%W,h=1856-key/W%Y,q=key/N;
    if(!stage){
        if(h>=1794&&x>=2804&&x<=2828&&!g.hanging)g.hanging=g.t;
        if(x>=2933&&x<=2955&&h>=1670&&h<=1683){
            if(!g.spring)g.spring=g.t;
            if(!locked(q)&&!up(q)&&!diag(q)&&!g.cold)g.cold=g.t;
        }
        if(h>=1732&&normal(q)&&rate(q)<=3&&!g.highClimb)g.highClimb=g.t;
        if(h>=1732&&normal(q)&&rate(q)<=3&&x>=2802&&x<=2830&&!g.face)g.face=g.t;
        if(h>=1732&&normal(q)&&!locked(q)&&!g.ever)g.ever=g.t;
        if(h>=1732&&normal(q)&&!locked(q)&&x>=2802&&x<=2830&&!g.near)g.near=g.t;
        if(h>=1734&&normal(q)&&rate(q)<=3&&(x==2804||x==2828)&&!g.warm)g.warm=g.t;
        if(h==1800&&x>=2805&&x<=2827&&!g.base)g.base=g.t;
        if(x>=2804&&x<=2828&&h>=1734&&!g.sense)g.sense=g.t;
        if((x==2804||x==2828)&&h>=1794&&h<1800&&normal(q)&&rate(q)<=3&&!g.hop)g.hop=g.t;
        if(h>=1808&&x>=2892&&!g.rise)g.rise=g.t;
        if(h>=1808&&x>=2892)g.free=max(g.free,x);
        g.north=max(g.north,h);
    }
    if(x>=2892){
        if(!g.gate)g.gate=g.t;
        g.high=max(g.high,h);
    }
    g.far=max(g.far,x);
    if(x>=3013){
        g.events++;
        if(!g.handoff)g.handoff=g.t;
        return true;
    }
    (void)p;
    return false;
}
int main(int argc,char**argv){
    require(argc==7,"grid grid lane steps flags date");Map m;ifstream f(argv[1]);m.read(f);
    int n=atoi(argv[4]),mode=atoi(argv[5]),first=atoi(argv[6]);
    char lane=argv[3][0];
    auto start=[&](int index){
        Map v;ifstream a(argv[index]);v.read(a);
        auto e=make_unique<Game>(v,n,mode);e->prepared.stage=1;e->swept.stage=2;
        e->start.exact=e->prepared.exact=e->swept.exact=(mode&262144);
        return e;
    };
    auto e=start(first==1?2:1);
    A z{};z.rx=z.lx=z.cred=500;z.clk=1;z.lease=12;
    if(lane=='D'||lane=='N'||lane=='F'){
        z.clk=12;z.hot=18;z.attack=18;z.late=6;z.grace=5;
        z.rx=z.lx=z.cred=1000;z.r=z.l=INF;z.saveR(INF);z.saveL(INF);
        for(int x=2877-2696;x<=3004-2696;x++)for(int f=1856-1754;f<=195;f++){
            if(e->at(x,f).inside)continue;
            for(int k=0;k<Q;k++){
                if(k>=53&&k<=58)continue;
                A a=z;if(!normal(k))a.clk=17+age(k);
                if(lane=='D'&&(up(k)||k==2||(k>=59&&k<69))&&x+2696>2894)continue;
                if(lane!='F'&&(up(k)||(k>=59&&k<69))){a.r=a.l=0;a.clearWall();}
                if(lane!='F'&&hot(k)){a.r=a.l=240;a.clearWall();a.saveL(240);a.saveR(240);}
                a.late=18;
                e->swept.add(adr(x,f,k),a);
            }
        }
    }else if(lane=='E'){
        z.clk=12;z.hot=18;z.attack=18;z.late=6;z.grace=5;
        z.rx=z.lx=z.cred=1000;z.r=z.l=INF;z.saveR(INF);z.saveL(INF);
        for(int x=2892-2696;x<=3004-2696;x++)for(int f=1856-1759;f<=195;f++){
            if(e->at(x,f).inside)continue;
            for(int k=0;k<Q;k++){
                if(k>=53&&k<=58)continue;
                A a=z;if(!normal(k))a.clk=17+age(k);
                e->start.add(adr(x,f,k),a);
            }
        }
    }else if(lane=='R'){
        z.clk=12;e->start.add(adr(m.sx,m.sy,1),z);
    }else if(lane=='W'){
        z.r=z.l=289;z.rx=z.lx=z.cred=1000;z.clk=6;
        z.saveR(337);z.saveL(337);e->tick=5;
        for(int i=m.left;i<=m.right;i++)
            for(int y=m.foot-12;y<=m.foot;y++)
                for(int q:{1,36,38,40,42,44})e->start.add(adr(i,y,q),z);
    }else{
        if(lane!='U')z.attack=18;
        if(lane!='A'){z.saveL(INF);z.saveR(INF);}
        for(int i=m.left;i<=m.right;i++)e->start.add(adr(i,m.foot,36),z);
    }
    vector<array<int,14>> out;
    while(e->tick<n&&!g.handoff&&!e->won){
        if(first>1&&e->tick==first-1){
            auto b=start(2);swap(e->cells,b->cells);swap(e->m,b->m);
            e->start.all();e->prepared.all();e->swept.all();
        }
        g.t=e->tick+1;
        e->advance();
        out.push_back({g.t,g.sense,g.hop,g.gate,g.far,g.north,g.high,g.rise,g.free,g.handoff,int(e->won),g.spring,g.hanging,g.cold});
    }
    cout<<int(lane)<<" "<<n<<" "<<mode<<" "<<first<<" "<<e->rows<<" "<<g.events<<" "<<g.highClimb<<" "<<g.face<<" "<<g.base<<" "<<g.ever<<" "<<g.near<<" "<<g.warm<<" "<<g.spring<<" "<<g.cold<<endl;
    for(auto &v:out){for(int k:v)cout<<k<<" ";cout<<endl;}
}
~~~~~~

<a id="src-library8-py"></a>
## library8.py

[回到本节](README.md)

~~~~~~python
"""Price independent entrance classes with a full per-tick table."""
from channels import *
import argparse
tasks={'east':'D,26,393248,0','main':'A,65,393248,0','retained':'W,65,393248,0','reset':'R,34,393248,0',
       'noClock':'N,25,393248,0','all':'F,25,393248,0'}
def dest(k):return Q8/('flow-'+k+'.json')
def execute(tags,write):
    with tempfile.TemporaryDirectory(dir=Q8)as tmp:
        t=build(Path(tmp))
        for k in tags:
            x=run(t,tasks[k])
            w=(json.dumps(x,indent=1)+'\n').encode()
            if write:dest(k).write_bytes(w)
            else:need(w==dest(k).read_bytes(),('scan changed',k))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('tags',nargs='*')
    v=p.parse_args();execute(v.tags or list(tasks),v.write)
~~~~~~

<a id="src-rock8-py"></a>
## rock8.py

[回到本节](README.md)

~~~~~~python
"""Test the actual first-motion bound, outside the old stationary movie.
Only the inputs are varied; the chapter and room files stay unmodified."""
from calibrate8 import f,wslpath,read,sh,need
def check(src):
    d=f.D;state=d/'8.state';plan=d/'8.plan'
    need([sh(state),sh(plan)]==src[-2:],'test source')
    u=read(plan)['inputs']
    _,q=f.runs([dict(state=wslpath(state)),dict(inputs=u,time=True)])
    j=q['times'].index(29*170000)
    pre=f.sim.compress(f.sim.expand(u)[:j])+['14,U,Y']
    sets=[[f'{i},R,U,G','32,L']for i in (11,12,13,32)]
    sets.append(['12,R,U,G','12,R,G,J','55,R,U,G'])
    batch=[dict(inputs=pre+t,time=True,track=['FallingBlock'],player=True)for t in sets]
    _,v=f.runs([dict(state=wslpath(state)),dict(batch=batch)])
    rows=[]
    for t,a in zip(sets,v['results'],strict=True):
        need(a['ok']and not a.get('warnings') and a['frames'][:j]==q['frames'][:j],'prefix')
        rock,=a['tracked'].values()
        days=[h//170000 for h in a['times']]
        motion=[];climb=[];near=[]
        for day,m,b in zip(days,a['frames'],rock,strict=True):
            need(m[0]==b[0] and b[1]==2808,'phase')
            if b[2]!=-1800:motion.append(day)
            if m[5]=='Climb':climb.append(day)
            if day in (51,66,92,93):near.append([day,b[2],m[1:6]])
        rows.append([t,min(climb,default=0),min(motion,default=0),days[-1],a['stop'],near])
    need([(c,b,t,z)for _,c,b,t,z,_ in rows]==
        [(0,0,82,'done'),(51,66,82,'death'),(51,66,83,'death'),
         (51,76,103,'done'),(51,90,118,'done')],('early movement',[(x[1:5])for x in rows]))
    need(rows[-1][-1][-1][2][-1]=='Climb' and a['player']['climbHopSolidPosition']==[0,0],'side contact')
    return dict(prefix=j,base=pre,tests=rows)
if __name__=='__main__':
    d=f.D
    t=check([sh(d/'8.state'),sh(d/'8.plan')])
    print(t['prefix'],[k[1:5]for k in t['tests']])
~~~~~~

<a id="src-spill-py"></a>
## spill.py

[回到本节](README.md)

~~~~~~python
"""Local physical inequalities and synthetic underpass envelope."""
from channels import *
import library8,portals
from functools import lru_cache
def peak(h):
    v=[h]
    while v[-1]<1808000:
        t=v[-1];b=t
        for s in (1680000,1704000,1720000,1792000):
            if t>=s-19000:b=max(b,min(s+1000,t+1000))
            if t>=s-6000:b=max(b,min(s+1000,t+7000))
        v.append(b+4001)
    return v
def shape():
    _,r,a,F=atlas()
    z=r['8']
    need(not z['triggers'] and not a['8'].get('space',False)and a['8']['windPattern']=='None','eight field')
    pieces=sorted([o['type'],o['x'],o['y'],o.get('width'),o.get('height'),o.get('nodes',[])]
             for o in z['entities']if o['type']not in ('wire','fakeWall','strawberry')and not o['type'].startswith('spikes'))
    need(pieces==cert('spindle')['sections']['facts']['8']and
         z['spawns']==[[2720,-1704],[3008,-1808],[2960,-1680],[2908,-1792]],'pieces')
    need(cert('capstan')['physics']==portals.timer(),'timing')
    need(3013-2696==317 and box(3008,-1808,24,151)<=F,'wall')
    openings=cert('landmarks')['conditionedRoof']
    need(openings['7']['upFloorXRanges']==[[2716,2732]] and openings['8']['upFloorXRanges']==[[2908,2908]],'inlet')
    # Exact closed band through which the terminal crossing goes.
    slit=[]
    def block(x,g,h):return bool(box(x-4,-g-h,8,h)&F)
    # A downward squish must stop on the floor before the callback.
    # Only an edge can escape horizontally; at the first such offset
    # the original floor height itself is open (Actor tries j=0 first).
    edge=[]
    for x in range(2805,2828):
        floors=[g for g in range(1661,1745)if not block(x,g,6) and block(x,g-1,6)]
        need(floors==([1680] if 2812<=x<=2820 else [1704]),'squish floor')
        if min(x-2804,2828-x)<=3:
            y=2804 if x<=2816 else 2828
            need(floors==[1704] and not block(y,1704,11),'side escape')
            edge.append(x)
    for x in range(2877,2892):
        ok=[g for g in range(1659,1881) if not block(x,g,6)]
        need(ok and max(ok)<=1754 and min(ok)>=1680,'slot')
        slit.append([x,min(ok),max(ok)])
    need(not any(2887<=o['x']+o.get('width',0)+3 and o['x']-3<=2892
                for o in z['entities']if o['type']in ('jumpThru','crumbleBlock','spring')),'platform between')
    # A synthetic pure/launch horizontal displacement is limited to
    # a local correction. Aperture starts are after left-side clamping.
    need(max(3+2824,4+2824)+5<2877 and 2824+3+3<2833,'carrier')
    free=set()
    for x in range(2828,2892):
        for g in range(1659,1881):
            for H in (6,11):
                if block(x,g,H):continue
                for d,m in ((1,5),(-1,4)):
                    if block(x,g+d,H):
                        def clear(i):
                            return not block(x+i,g+d,H) and (d>0 or
                                    not any(o['type']=='jumpThru' and x+i>=o['x']-3 and
                                        x+i<=o['x']+o['width']+3 and g==-o['y']for o in z['entities']))
                        n=next((i for i in range(1,m+1)if clear(i)),0)
                        free.update(i for i in range(x,x+n)if 2833<=i<2892)
    need(free==set(range(2839,2844))|set(range(2856,2860))|set(range(2887,2892)),('pointer discount',free))
    # For early side detours.
    need(min(g for g in range(1659,1881)for x in range(2696,2704)if not block(x,g,6))>=1768,'west')
    return dict(facts=pieces,band=slit,free=sorted(free),width=2892-2833-len(free),sideEscapes=edge)
def audit(a,v):
    results={}
    for key,args in library8.tasks.items():
        z=v[key];h=z['head'];q=z['rows'];f=q[-1]
        need(z['source']==a[-1]and args==z['key'],'grid definition')
        l,n,m,b=args.split(',')
        need(h[:4]==[ord(l),int(n),int(m),int(b)]and h[2]==393248 and h[4]>0,'grid schedule')
        need([row[0]for row in q]==list(range((6 if l=='W'else 1),f[0]+1)),'ticks')
        need(all(len(r)==14 and not r[10] and (r==f or not r[9]) for r in q),'early acceptance')
        for c in (1,2,3,7,9,11,12,13):
            need(all(r[c]==(0 if r[0]<f[c]else f[c])for r in q),'event date')
        for c in (4,5,6,8):need([r[c]for r in q]==sorted(r[c]for r in q),'prefix range')
        need((h[5]>0 and f[9]==f[0])or(h[5]==0 and f[0]==int(n)and not f[9]),'terminal')
        results[key]=[f[i]for i in (0,1,2,3,7,9,11,12)]
        if l in ('A','W'):
            d=next(r for r in q if r[0]==17)
            need(d[4]<2852 and d[5]<1768 and not d[11],'early return')
            need(all(r[5]<1793 for r in q if r[0]<36),'tether before shake')
        if l=='R':need(all(r[5]<1793 for r in q if r[0]<29),'cold tether')
    need(results=={'east':[21,2,16,1,13,21,1,13],'main':[56,21,40,24,47,56,33,39],
                  'retained':[56,22,43,24,47,56,33,42],'reset':[34,14,34,18,0,0,28,33],
                  'noClock':[20,2,16,1,13,20,1,13],'all':[15,2,14,1,13,15,1,12]},
        ('scan history',results))
    return results
def local(z,width,delay=15):
    a=min(z[k][1]for k in ('main','retained'))+delay
    release=peak(1759000);spring=peak(1688000)
    # The first arm can only be above 1794 at the old location or
    # immediately below it after motion. At t=36 at most 1px of movement.
    need(width==45 and 7*6<width,'pointer purchase')
    static=min(z[k][5]for k in ('main','retained'))
    rerun=a+z['east'][5]-1
    firstSpring=min(z[k][6]for k in ('main','retained'))
    bouncing=min(a,firstSpring)+len(spring)
    pointer=37+8+len(release)-1
    reset=z['reset']
    # Reject earlier than 30: full static through 28; new geometry
    # before player read 29 still requires a new passage and a door.
    reboot=26+min(reset[0]+1,reset[6]+len(spring),reset[1]+delay+1)
    rates=[static,rerun,bouncing,pointer,reboot]
    return dict(onset=a,slit=release,bounce=spring,parts=rates,price=min(rates))
if __name__=='__main__':
    a=shape()
    v={k:read(library8.dest(k))for k in library8.tasks}
    z=audit([v['east']['source']],v)
    w=local(z,a['width']);print(z,w['parts'])
~~~~~~

<a id="src-verify-aqueduct-py"></a>
## verify_aqueduct.py

[回到本节](README.md)

~~~~~~python
"""Read-only check; use library8.py to regenerate all grid layers separately."""
from channels import *
import library8,spill,basin,calibrate8,copy,argparse,turns,rock8
def ancestry():
    v=cert('winch')
    links=dict(**v['parents'],winch=sh(U/'certificate.json'))
    for k,h in links.items():need(sh(P/k/'certificate.json')==h,('ancestor',k))
    for k,v in [('winch','files'),('capstan','files'),('gantry','files'),('portcullis','files'),
                ('flume','files'),('runnel','files'),('reed','files'),('baton','code')]:
        for f,h in cert(k)[v].items():need(sh(P/k/f)==h,('tracked code',k,f))
    for q in library8,spill,basin,calibrate8,rock8:
        need(Path(q.__file__).resolve().parent==Q8,('source',q.__file__))
    return links
def logic():
    lean=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    a=subprocess.run([lean,'-DwarningAsError=true',Q8/'Aqueduct.lean'],text=True,encoding='utf8',capture_output=True,timeout=90)
    rows=a.stdout.splitlines()
    if a.returncode or a.stderr:print(a.stdout[:630],a.stderr[:300],flush=True)
    names='rise gifts mono upper byDate afterBounce afterSlit spring attached loose cold triple fork globalBill'.split()
    need(not a.returncode and not a.stderr and len(rows)==len(names) and
        all(t.startswith("'Aqueduct."+k+"'")for k,t in zip(names,rows)) and not any(x in a.stdout for x in
          ('sorryAx','ofReduceBool')),'Lean')
    return rows
def rejections(a,v,area,z,d,h):
    bad={}
    def trap(name,reason,check):
        try:check()
        except ValueError as e:
            need(reason in str(e),('wrong reason',name,e))
            bad[name]=str(e)[:98];return
        raise ValueError('accepted '+name)
    for key,idx,col,x,reason in [('main',34,5,1794,'tether before shake'),
                    ('east',18,9,19,'early acceptance'),('retained',16,1,0,'event date'),
                    ('reset',26,11,27,'event date'),('main',16,4,2852,'early return')]:
        b=copy.deepcopy(v);b[key]['rows'][idx][col]=x
        if col in (4,5): # corrupt a cumulative envelope, not the path's monotonicity
            for row in b[key]['rows'][idx:]:row[col]=max(row[col],x)
        trap(f'{key}#{idx}:{col}',reason,lambda:spill.audit(a,b))
    b=copy.deepcopy(v);b['main']['source'][1]='other'
    trap('map','grid definition',lambda:spill.audit(a,b))
    trap('tether too cheap','pointer purchase',lambda:spill.local(z,42))
    b=copy.deepcopy(d);b['minimum']=359
    trap('reentry toll','truncation',lambda:basin.bill(56,b))
    b=copy.deepcopy(h);b['west']=2193
    trap('numeric range','ordinary',lambda:turns.signatures(b))
    k=area['width'];short=spill.local(z,k,14)['price']
    alt=[]
    for n in ('noClock','all'):
        b=copy.deepcopy(z);b['east']=z[n]
        alt.append(spill.local(b,k)['price'])
    need([short]+alt==[55,55,50],'sensitivity')
    return dict(caught=bad,early=short,unconditioned=alt)
def verify(write=False):
    parents=ancestry()
    v={k:read(library8.dest(k))for k in library8.tasks}
    area=spill.shape()
    with tempfile.TemporaryDirectory(dir=Q8)as tmp:
        p=Path(tmp)
        a=build(p);z=spill.audit(a,v)
        y=spill.local(z,area['width'],cert('capstan')['physics']['firstMove'])
        need(y['parts']==[56,56,58,56,56] and y['price']==56,'local')
        red=basin.bank();d=basin.detours(y['price'],red)
        b=basin.bill(y['price'],d)
        signs=turns.signatures(b)
        bad=rejections(a,v,area,z,d,b)
        print(y['parts'],b['mid'],b['lower'],b['west'],flush=True)
        samples=calibrate8.probes(p)
        need([t[0]for t in samples['tests']]==['2 tested 1733','tail 20'] and samples['paid']==98 and
           samples['cut']==[[48,[2891,-1729,44],[2895,-1730,46]]] and
           samples['counters']==[1111,15,887] and samples['unique']==395,'history')
    samples['rock']=rock8.check(samples['sources'])
    files='channels.py eight.cpp library8.py spill.py basin.py calibrate8.py rock8.py Aqueduct.lean verify_aqueduct.py'.split()
    files.extend(library8.dest(k).name for k in library8.tasks)
    return dict(files={k:sh(Q8/k)for k in files},parents=parents,geometry=area,logic=logic(),
                scans=z,fees=y,red=red,walks=d,bill=b,safety=signs,mutants=bad,tests=samples,advancedGame=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    t=p.parse_args()
    r=verify(t.write);s=Q8/'certificate.json'
    w=(json.dumps(r,ensure_ascii=False,indent=1)+'\n').encode()
    if t.write:s.write_bytes(w)
    need(s.read_bytes()==w,'certificate mismatch')
    print('verified',r['bill']['ms'],r['bill']['westMs'],len(r['logic']),len(r['mutants']['caught']))
~~~~~~
