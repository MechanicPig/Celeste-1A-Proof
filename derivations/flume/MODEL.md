# flume · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Flume.lean](Flume.lean)

- [basin.py](#src-basin-py)
- [cache.py](#src-cache-py)
- [check_flume.py](#src-check-flume-py)
- [conduit.py](#src-conduit-py)
- [flume.cpp](#src-flume-cpp)
- [margin.py](#src-margin-py)
- [pillars.py](#src-pillars-py)
- [pressure.py](#src-pressure-py)
- [relax.py](#src-relax-py)
- [ride.py](#src-ride-py)
- [silt.py](#src-silt-py)
- [sums.py](#src-sums-py)
- [verifygrid.py](#src-verifygrid-py)
- [well.py](#src-well-py)

<a id="src-basin-py"></a>
## basin.py

[回到本节](README.md)

~~~~~~python
"""Separate the lower spawn. There is no free high respawn
before one has actually entered ChangeRespawnTrigger."""
from conduit import *
def assembly(fd):
    h=gen(fd);p=grids(fd);e=fd/'low'
    cpp=(Z/'flume.cpp').read_text(encoding='utf8')
    key='g.done(1304-g.x0,-1120-Y0,Free,b);'
    need(cpp.count(key)==1,'other reset')
    f=fd/'low.cpp';f.write_bytes(cpp.replace(key,'').encode())
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',fd,f,'-o',e,capture=False)
    return e,p,[h,sh(p),sh(f)]
def validation(a,z):
    need(z['version']==a[2],'other program')
    u,v=z['full'],z['delta']
    need(u['head'][:3]==[1,1,37] and v['head'][:3]==[1,0,37] and
         u['rows']==v['rows']and [r[0]for r in v['rows']]==list(range(1,38)),'bad basin')
    need(all(not any(row[1:4]) for row in u['rows']),'early escape')
    for i in range(3,15,4):
        need(u['head'][i]>v['head'][i]and u['head'][i+2:i+4]==v['head'][i+2:i+4],'basin mismatch')
    return 38+28-2
def verify(fd,rebuild=False,write=False):
    a=assembly(fd);f=Z/'low.json'
    if rebuild:
        z=dict(version=a[2],delta=launch(a,1,0,37),full=launch(a,1,1,37))
        validation(a,z)
        if write:f.write_bytes((json.dumps(z,indent=1)+'\n').encode())
        need(read(f)==z,'basin report')
    return validation(a,read(f))
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=Z) as p:print('low',verify(Path(p),True,'--write'in sys.argv))
~~~~~~

<a id="src-cache-py"></a>
## cache.py

[回到本节](README.md)

~~~~~~python
"""Funded and dry supports are separate keys. Additional output:
upper bound for the largest eastward excursion before the first door."""
def install(fn):
    fn('constexpr int Count=43+7*12;', 'constexpr int Keys=43+7*12,Count=Keys*2;')
    fn('bool full,paid=false;', 'bool stock=true;int xEast=0;bool full,paid=false;')
    fn('kind(k/N),v[k]', 'kind(k/N%Keys),k/N>=Keys,v[k]')
    fn('if(!c(x,f).rock)src.add(idx(x,f,code(t,b.clk)),b);','''if(!c(x,f).rock){
                int X=x+x0,Y=f+Y0;
                bool gem=lane==2?(abs(X-1768)<=12&&Y>=-1152&&Y<=-1125):
                                 (abs(X-1440)<=12&&Y>=-1144&&Y<=-1117);
                bool have=stock||gem||(mode&8192);
                src.add(idx(x,f,code(t,b.clk)+Keys*have),b);
            }''')
    fn('int m=code(q,p.clk);','int m=code(q,p.clk)+Keys*stock;')
    fn('q=code(q,p.clk);','q=code(q,p.clk)+Keys*(stock&&q!=Cast);')
    fn('if(undashed(q)&&a.clk>=12){','''if(b.base&&q<Jump&&a.clk>=6)stock=true;
        if(stock&&undashed(q)&&a.clk>=12){''')
    # A live dash does not terminate on mere impact with terrain.
    fn('plan(x,f,q>=Jump&&q<Jump+6?q+1:Free,k);','''if(undashed(q)||a.clk==11||(mode&16384))
           plan(x,f,q>=Jump&&q<Jump+6?q+1:Free,k);''')
    fn('delayed.emplace_back(idx(x+dx,y),j);','delayed.emplace_back(idx(x+dx,y,Keys*stock),j);')
    for a in ['act','sweep','rise']:
        fn('[&](int x,int f,int q,A p){'+a+'(', '[&](int x,int f,int q,bool s,A p){stock=s;'+a+'(')
    fn('for(auto &[key,a]:delayed)done(key%W,key/W,Free,a);',
           'for(auto &[key,a]:delayed){stock=key/N>=Keys;done(key%W,key/W%Y,Free,a);}')
    # If a ceiling/wall correction enters the receiving side, it can
    # be at most 5 beyond the success threshold. A long sweep gives
    # its own more generous bound and includes later V correction.
    fn('hiE=max(hiE,-Y0-y);','hiE=max(hiE,-Y0-y);xEast=max(xEast,x+x0);')
    fn('hiE=max(hiE,-Y0-f+5);','''hiE=max(hiE,-Y0-f+5);
            xEast=max(xEast,x+x0+er/1000+5);''')
~~~~~~

<a id="src-check-flume-py"></a>
## check_flume.py

[回到本节](README.md)

~~~~~~python
"""Check the receipts. See verifygrid.py, basin.py and relax.py to
repeat the large scans from scratch. All defaults are read-only."""
from conduit import *
import verifygrid,basin,pressure,ride,pillars,sums,well,margin,copy,argparse,importlib.util
# A parent puts turngate/relax.py on sys.path. Do not change its imports.
_spec=importlib.util.spec_from_file_location('_flume_grants',Z/'relax.py')
relax=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(relax)
for _m in [verifygrid,relax,basin,pressure,ride,pillars,sums,well,margin]:
    need(Path(_m.__file__).resolve().parent==Z.resolve(),('wrong module',_m.__file__))
def sources():
    for n,ks in [('portcullis','files'),('abutment','files'),('sieve','files'),('viaduct','local'),('isthmus','impl')]:
        obj=cert(n)
        need(all(sh(P/n/u)==v for u,v in obj[ks].items()),'different '+n)
    a=cert('portcullis')
    need(all(sh(P/n/'certificate.json')==s for n,s in a['parents'].items()),'run parents')
    need(all(sh(V/t)==h for t,h in read(V/'lanes.json')['dep'].items()),'different core')
    return {n:sh(P/n/'certificate.json') for n in ['portcullis',*a['parents']]}
def lean():
    names='earliest restart brick drop higher loan lowPlate settle erased paidEarly lag speed hot afterSpring afterLowSpring noSplit towerJoin earlyGate lateGate west middle alternative sum signGuard replace toEast notStrict'.split()
    e=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    p=subprocess.run([e,'-DwarningAsError=true',Z/'Flume.lean'],capture_output=True,encoding='utf8',timeout=75)
    out=p.stdout.splitlines()
    need(p.returncode==0 and not p.stderr and len(out)==len(names)and 'sorryAx'not in p.stdout
       and 'ofReduceBool'not in p.stdout and all(w.startswith("'Flume."+n+"'")
        for w,n in zip(out,names)),('lean',p.stderr,out[:2]))
    return out
def check_bounds(v):
    # Confirm a single wave can be used, and that every amount of
    # prepaid following has enough slack BEFORE the current read.
    hi=v['rails']['samples'][1]
    need(hi==[0,0,0,1,1,2,2,3,4,5,6,8,9,11,12,14,16,18,20,22,24,26,28,31,33,36,38,41,43,46,48],'curve')
    need(v['rails']['samples'][0]==[h-int(i in (27,29))for i,h in enumerate(hi)],'curve lower')
    need(len(v['windows'])==143 and len(v['towers'])==39 and max(t[-1]for t in v['windows'])<1269,'older')
    high=well.fly(1226,2,True)
    need(high[11]<=1283000 and high[12]>1283000,'timing')
    # Check the no-free-cast test without invoking the recurrence.
    for n,carry,clean in v['quota']:
        for k,goal in [(0,clean),(10,carry)]:
            other=max(d*4001+(n-f-d)*3170 for f in range(n+1)for d in range(min(k+f*10,n-f)+1))
            need(goal==other,('quota',n,k))
    need(1336000+v['quota'][31][-1]<1451000<=1336000+v['quota'][32][-1] and
          1320000+v['quota'][36][-1]<1451000,'spring purchase')
    need(30-10-14>=6 and 290-6*14<=240 and cert('isthmus')['lease']['wash']==14,'expired')
    need(sums.gates.up(1226,1304,(1288,1328),5000)==14,'hold')
    return high[:13]
def challenges(r,a,F,art,grids,tables,terms,head,links,book):
    reject=[]
    def expect(name,reason,fn):
        try:fn()
        except ValueError as e:need(reason in str(e),('wrong failure',e));reject.append(name)
        else:raise ValueError(('missed',name))
    expect('thin pillar','pillar',lambda:pillars.transfer(F-{(2200//8,-1328//8)},r))
    # Open a *body* aperture at F=-1400; removing the single tile
    # under its foot is not enough. Preserve that control as well.
    need(pillars.transfer(F-{(2328//8,-1400//8)},r)==pillars.transfer(F,r),
         'a lower single tile does not open this band')
    gap=box(2328-4,-1400-6,8,6)
    need(gap<=F and len(gap)==2,'mutant aperture')
    expect('remote west sill','west exit',lambda:pillars.transfer(F-gap,r))
    p=copy.deepcopy(r)
    for t in p['6a']['entities']:
        if t['type']=='spikesUp':t['width']=16
    expect('spikes','scraper',lambda:pillars.screen(F,p,a))
    p=copy.deepcopy(grids['6a']);p['delta']['rows'][55][2]+=1
    expect('false transfer','unequal quotes',lambda:verifygrid.limits(art,'6a',p))
    p=copy.deepcopy(grids);p['6a']['full']['rows'][54][-1]=2200
    expect('high restart','early door may be missed',lambda:sums.pair(tables,p))
    p=copy.deepcopy(grids);p['6a']['full']['rows'][62][2]=1206
    expect('possible clamp','early door may be missed',lambda:sums.pair(tables,p))
    p=copy.deepcopy(terms);p['cap']=31
    expect('three-room tariff','old expenses',lambda:sums.price(p,head,links,592))
    expect('cheap low spawn','early price',lambda:sums.head(grids,63))
    expect('promote U','inverse',lambda:sums.inverted(1211,0,0,60))
    expect('undercharge hot','inverse',lambda:sums.inverted(1226,2,22,68))
    p=copy.deepcopy(book);p['west']=1990
    expect('displacement overflow','safety',lambda:sums.signs(p))
    return reject
def audit():
    parents=sources();logic=lean();_,r,a,F=atlas()
    mech=pillars.validate_source()
    shape=pillars.screen(F,r,a);gate=pillars.transfer(F,r)
    terms=sums.detours()
    tiers=well.charts();aux=check_bounds(tiers);inverse=sums.towerTest(tiers)
    with tempfile.TemporaryDirectory(dir=Z)as tmp:
        folder=Path(tmp)
        low=basin.verify(folder)
        art=assemble(folder)
        grids={k:verifygrid.test(art,k) for k in verifygrid.jobs}
        comparison=relax.price(art)
        head=sums.head(grids,low);joint=sums.pair(tiers,grids)
        b=sums.price(terms,head,joint,cert('abutment')['bill']['to6'])
        clocks=sums.signs(b);alt=margin.extend();sub=margin.backward(b,joint)
        challenges1=challenges(r,a,F,art,grids,tiers,terms,head,joint,b)
        actual=pressure.data(art,folder)
    step=ride.sample(tiers['rails'])
    need(actual['film']==step['movie'] and actual['sim']==cert('portcullis')['direct']['simulator'] and
       actual['root']==cert('portcullis')['direct']['root'],'different replay')
    files=sorted(f.name for f in Z.iterdir() if f.suffix in ('.cpp','.json','.lean','.py')and f.name!='certificate.json')
    return dict(files={k:sh(Z/k)for k in files},parents=parents,logic=logic,
        shapes=[shape,gate],mechanics=mech,detours=terms,grid={k:h['summary']for k,h in grids.items()},
        first=head,tower=tiers,prepaid=aux,inverse=inverse,joint=joint,bill=b,clocks=clocks,lateWindow=alt,
        strict=sub,probes=actual,zip=step,mutants=challenges1,ablations=comparison,advancedGame=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    args=p.parse_args()
    z=audit();path=Z/'certificate.json'
    out=json.dumps(z,indent=1,ensure_ascii=False)+'\n'
    if args.write:path.write_bytes(out.encode())
    need(read(path)==json.loads(out),'difference from certificate')
    print(z['bill'],'lean',len(z['logic']),'mutants',len(z['mutants']),'splits',sum(row[2]for row in z['inverse']))
~~~~~~

<a id="src-conduit-py"></a>
## conduit.py

[回到本节](README.md)

~~~~~~python
"""Recompile the immutable Viaduct controller with a lower flow
constraint in addition to the upward credit. Grids use the chapter atlas."""
import sys,subprocess,tempfile,math,time,hashlib,json
from pathlib import Path
Z=Path(__file__).resolve().parent
sys.path.insert(0,str(Z.parent/'portcullis'))
from lattice import *
V=P/'viaduct'
def grids(folder):
    _,r,_,F=atlas();lines=[]
    for n,lo in (('6',1280),('6a',1600)):
        bars=[(e['x'],e['y'],e['width'])for e in r[n]['entities']if e['type']=='jumpThru']
        lines.append(str(len(bars)))
        lines.extend('%d %d %d'%b for b in bars)
        for y in range(-1256,-992,8):
            lines.append(''.join('1' if (x//8,y//8)in F else '0' for x in range(lo,lo+424,8)))
    g=folder/'flume.grid';g.write_bytes(('\n'.join(lines)+'\n').encode())
    return g
def gen(folder):
    s=(V/'span.cpp').read_text(encoding='utf8')
    s=s[:s.index('    void init(){')]+'};\n'
    def change(a,b):
        nonlocal s
        need(s.count(a)==1,('patch anchor',a,s.count(a)))
        s=s.replace(a,b)
    change('W=352','W=424')
    change('x0=d?1680:1280','x0=d?1600:1280')
    change('L=(d?1699:1300)-x0;R=(d?2000:1608)-x0;',
           'L=(d?1620:1300)-x0;R=(d?2005:1613)-x0;')
    change('int hint=0;','int hint=0; int hiE=0,loE=0,hiD=0,hitD=0,hitBlock=0;')
    # All contributions at the right boundary (just after a low
    # approach or during a horizontal sweep). Grant the last vertical
    # motion when it might not yet have been taken.
    change('if(x>=R){paid=true;hint|=1;return;}','''if(x>=R){
            paid=true;hint|=1;hiE=max(hiE,-Y0-y);loE=max(loE,Y0+y+2000);return;
        }''')
    change('if(right>=R){paid=true;hint|=1;right=R-1;}','''if(right>=R){
            paid=true;hint|=1;hiE=max(hiE,-Y0-f+5);loE=max(loE,Y0+f+2005);right=R-1;
        }''')
    change('if(lane!=2&&c(x,y).hazard', '''if(lane==2&&x+x0<1699&&y+Y0<=-1124)return;
        if(lane==2&&x+x0>=1699){
            if(!hitD)hitD=age;
            hiD=max(hiD,-Y0-y);
        }
        if(lane!=2&&c(x,y).hazard''')
    change('{paid=true;hint|=2;return;}','{if(!hitBlock)hitBlock=age;return;}')
    change('{paid=true;hint|=2;}','{if(!hitBlock)hitBlock=age;right=min(right,1531-x0);}')
    # Note: do not clip a sweep on the high side of the brick.
    import silt
    silt.transform(change)
    import cache
    cache.install(change)
    (folder/'core.hpp').write_bytes(s.encode())
    return sh(folder/'core.hpp')
def assemble(folder):
    h=gen(folder);g=grids(folder);e=folder/'flume'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',folder,
        Z/'flume.cpp','-o',e,capture=False)
    return e,g,[h,sh(g),sh(Z/'flume.cpp')]
def launch(a,k,flags,n,probes=None):
    tic=time.monotonic()
    z=wsl('timeout','248',a[0],a[1],k,flags,n,*([probes]if probes else []),timeout=265)
    if probes:return z.strip()
    items=[list(map(int,row.split()))for row in z.splitlines()]
    need(items[0][:3]==[k,flags,n] and len(items)==n+1,'early')
    print('scan',k,flags,n,round(time.monotonic()-tic,2),flush=True)
    return dict(head=items[0],rows=items[1:])
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=Z)as tmp:
        art=assemble(Path(tmp))
        for job in sys.argv[1:]:
            a=launch(art,*map(int,job.split(',')))
            print(a['head'],[t for t in a['rows']if t[2]or t[0]%10==0],flush=True)
~~~~~~

<a id="src-flume-cpp"></a>
## flume.cpp

[回到本节](README.md)

~~~~~~cpp
#include "core.hpp"
static void seed(Machine& g){
    g.stock=true;
    A b{};b.rx=b.lx=b.up=b.dn=(g.lane==2?1000:500);
    b.clk=g.lane?12:1;
    if(g.lane!=1){b.putR(INF);b.putL(INF);}
    if(g.lane==0){
        for(int x=1308;x<=1324;x++)for(int f=-1036;f<=-1033;f++)g.done(x-g.x0,f-Y0,Free,b);
    }else if(g.lane==1){
        g.done(1304-g.x0,-1120-Y0,Free,b);g.done(1312-g.x0,-1040-Y0,Free,b);
    }else{
        b.grace=5;
        for(int x=1620;x<=1698;x++)for(int f=-1123;f<=-1116;f++){
            for(int i=0;i<43;i++){
                int q=kind(i);
                A t=b;t.clk=i<12?i+1:i==12?1:2+(i-13)%10;
                if(q==North||q==Cast)t.clear();
                if(q!=North)t.r=t.l=INF;
                g.done(x-g.x0,f-Y0,q,t);
            }
        }
    }
}
static void verify(Machine& g,istream& in){
    int t,x,y,q,prev=-1,last=-1,n=0;A old{};
    int charged;
    while(in>>t>>x>>y>>q>>charged){
        array<uint16_t,16> fields{};
        for(auto& v:fields)ask(bool(in>>v),"fields");
        A a=bit_cast<A>(fields);
        int k=idx(x-g.x0,y-Y0,code(q,a.clk)+charged*Keys);
        bool end=x-g.x0>=g.R;
        ask(end||(x-g.x0>=g.L&&y-Y0>=g.top&&y-Y0<=g.bot),"outside");
        if(t==0){g.age=g.hiE=0;seed(g);}
        else{
            ask(prev>=0&&t==last+1,"skipped");
            g.hiE=0;g.src.add(prev,old);g.advance();
        }
        if(end?(!g.hiE||g.hiE<-y||g.xEast<x):
           (!a.under(g.src.v[k])&&(charged||!a.under(g.src.v[k+Keys*N])))){
            cerr<<"miss "<<t<<" "<<x<<" "<<y<<" "<<q<<" prev"<<old<<" need"<<a;
            if(!end)cerr<<" actual"<<g.src.v[k];
            cerr<<endl;exit(5);
        }
        prev=end?-1:k;last=t;old=a;n++;
        g.src.reset();g.prep.reset();g.mid.reset();
    }
    cout<<g.lane<<" "<<n<<endl;
}
int main(int argc,char**argv){
    ask(argc==5||argc==6,"flume grid lane mode days [test]");
    ifstream input(argv[1]);Map a,b;a.get(input);b.get(input);
    int k=atoi(argv[2]),mode=atoi(argv[3]),n=atoi(argv[4]);
    auto p=make_unique<Machine>(k==2?b:a,k,mode);auto& g=*p;
    if(argc==6){ifstream f(argv[5]);verify(g,f);return 0;}
    seed(g);vector<array<int,7>> t;
    for(int i=1;i<=n;i++){
        g.advance();
        t.push_back({i,g.hitBlock,g.hiE,g.loE,g.hitD,g.hiD,g.xEast});
    }
    cout<<k<<" "<<mode<<" "<<n;
    for(Stage*s:{&g.src,&g.prep,&g.mid})cout<<" "<<s->visits<<" "<<s->tries<<" "<<s->seen.size()<<" "<<s->digest();
    cout<<endl;
    for(auto v:t){for(auto q:v)cout<<q<<" ";cout<<endl;}
}
~~~~~~

<a id="src-margin-py"></a>
## margin.py

[回到本节](README.md)

~~~~~~python
"""Reverse thresholds for earlier real cuts. Eligibility for a
representative is imported, never inferred from these prices."""
from sums import *
def offers():
    """Count rules, NOT reached states. Never match on the shared X alone.
    Row references use zero-based indices in the original certificates.
    """
    a,b,c=cert('keystone'),cert('sash'),cert('sieve')['relation']
    by={'keystone':a['coverage']['table'],'sash':b['proof']['new'],'sieve':c['rows']}
    w=a['prices']['WtoE']
    need([len(r) for r in by.values()]==[1036,383,31] and w==121,'origins')
    z=[(n,i,r[8]) for n,rs in by.items() for i,r in enumerate(rs)]
    need(all(r[9]==r[8]+1-w for rs in by.values() for r in rs),'old inequality')
    def classify(t):
        d=[t+w-price for n,i,price in z]
        return [sum(x>0 for x in d),d.count(0),sum(x<0 for x in d)]
    chart=[[t,*classify(t)] for t in range(1950,1980)]
    ties=[[n,i] for n,i,p in z if 1978+w==p]
    need(chart[0][1:]==[0,0,1450] and classify(1967)==[875,59,516]
         and chart[-2:]==[[1978,1443,7,0],[1979,1450,0,0]] and len(ties)==7,'ties')
    # Positive last-E witness really is a matching rule from Sieve.
    u,v=c['visits']
    e=[i for i,r in enumerate(by['sieve'])if r[:8]==c['key'] and r[8]==u[-1][-1]]
    need(e and u[-1]==['10a',2087] and v[-1]==['10a',2462] and c['totals']==[2927,3302]
         and c['totals'][0]-u[-1][-1]==c['totals'][1]-v[-1][-1]==840
         and c['length']==903 and c['feeMargin']==375,'last door')
    return dict(counts=chart,rowsTying1978=ties,positive=['sieve',e],margin=375,
                condition='Only AFTER last-E applicability, including world and input history. Not a classifier of raw actors.')
def backward(bills,w):
    reps=cert('portcullis')['early']['dominance']
    S=cert('sieve')['relation']
    lead=cert('portico')['fees']['from9West']
    wtoe=cert('keystone')['prices']['WtoE']
    need(reps['labels']==S['total']==1450 and wtoe==121 and lead==146 and
       S['strictFromW']==1979 and S['strictAtPrevious']==1443,'actual offers')
    # In the case of the 6a crossing, charge the suffix after a
    # particular observed passage. A later return through the same
    # cut can only increase the time. A change of rooms and return
    # pays two ordinary tolls even at the weakest rates.
    post=min(w['total']+40+335,28-2+16+37+40+387,2*37-2+19+40+387)
    limits=[]
    for k,q,doors in [('first6',bills['mid'],7),('atDrop',post,6)]:
        cutoff=1979-lead-q
        room=1978-cutoff-doors*37+20
        guard=sealclock.peak(1201000,room)
        need(guard[-1]>0,'unsafe projected state')
        limits.append([k,cutoff,q,doors,guard,cutoff+q+lead+wtoe])
    need([r[1]for r in limits]==[1230,1334],'reverse price')
    # Additional date bounds if a direct transfer has already
    # been observed by day t. Do not donate the slowest H to t=55.
    terms=[]
    for t,h,x,start,normal,high,static,car,reload,*_ in w['landings']:
        charge=min(static,car,reload)
        terms.append([t,h,x,charge,1979-lead-335-charge])
    # To refute b < 2100, protect all the way through an allegedly
    # early first E, not just the W. No further cameras charged.
    through=[[k,sealclock.peak(1201000,2099-cutoff-doors*37+20)]
             for k,cutoff,q,doors,guard,t in limits]
    need(all(s[-1]>0 for _,s in through),'last E')
    return dict(assumedCeiling=1000000,strict=limits,dated=terms,offers=1450,previousStrict=1443,
                guardE=through,calendar=offers())
def extend():
    # For a first cassette AFTER the first 11:E and before end.
    # Strictly greater downstream sign-free toll than the old 335.
    g=cert('bubblegate')['cut']['adj']
    l=cert('sieve')['windows'];s=sealclock.steps
    need(s(g,'11:E','11z')>=1 and s(g,'11z','end')>=7 and s(g,'9','10a')>=2 and
         s(g,'10a','11:E')>=1 and l['uniform']==2192,'cassette detour')
    head=[0,557,557+556]
    tail=[513+142+370,142-8+370,0]
    cam=[6*37,7*37,(2+1+8)*37]
    need(l['otherHead']==head and l['otherTail'][:2]==[990,469]and
      all(a>=b for a,b in zip(tail,l['otherTail'])),'old induction')
    raw=[2192-a-b-c+20 for a,b,c in zip(head,tail,cam)]
    probes=[sealclock.peak(n,x)for n,x in zip(l['seeds'],raw)]
    need(raw==[965,892,692] and min(r[-1]for r in probes)>0,('second check',raw))
    return dict(throughFirst11EastOnly=2192,head=head,tail=tail,cameras=cam,checks=probes)
if __name__=='__main__':print(extend())
~~~~~~

<a id="src-pillars-py"></a>
## pillars.py

[回到本节](README.md)

~~~~~~python
"""Facts connecting the proof grids and phase tables to unmodified
1A: exact body placements, triggers, ordinary movement order."""
from conduit import *
import seal,socketcut,meter,cut,gates
def plain(v):return json.loads(json.dumps(v))
def validate_source():
    b=seal.framework()
    need(b==cert('viaduct')['physics'],'changed player')
    timing=meter.framework()
    need(plain(timing)==cert('isthmus')['clock'],'clock')
    def file(n):return KB/(n+'.cs')
    for f,s in [('Player',['if (dashRefillCooldownTimer > 0f)','else if (!Inventory.NoRefills)',
           'else if (onGround &&','RefillDash();','base.Update();','MoveH(Speed.X * Engine.DeltaTime, onCollideH);',
           'MoveV(Speed.Y * Engine.DeltaTime, onCollideV);','Collider = hurtbox;', 'foreach (PlayerCollider component2','level.EnforceBounds(this);']),
       ('Player',['private int DashUpdate()','Math.Abs(DashDir.Y) < 0.1f','SuperJump();','SuperWallJump(-1);','ClimbJump();',
           'return 2;', 'private IEnumerator DashCoroutine()', 'yield return 0.15f;', 'Speed.Y *= 0.75f;']),
       ('Player',['private void OnCollideV(', 'StateMachine.State == 2 || StateMachine.State == 5',
            'if (!OnGround(Position + new Vector2(num, 0f)))', 'MoveHExact(num);','MoveVExact(1);']),
       ('Actor',['public bool MoveVExact(int moveV','if (moveV > 0 && !IgnoreJumpThrus)',
            'CollideFirstOutside<JumpThru>','movementCounter.Y = 0f;']),
       ('Level',['Vector2 dirPad = direction * 4f;', 'Vector2 playerTo = player.Position;',
            'while (direction.X != 0f && playerTo.Y >= (float)Bounds.Bottom)',
            'Session.RespawnPoint = Session.LevelData.Spawns.ClosestTo(to);','player.OnTransition();']),
       ('Player',['public void SuperBounce(float fromY)','MoveV(fromY - Bottom);','StateMachine.State = 0;',
           'varJumpSpeed = (Speed.Y = -185f);']),
       ('Spring',['new Hitbox(16f, 6f, -8f, -6f)', 'player.SuperBounce(Top);']),
       ('Refill',['new Hitbox(16f, 16f, -8f, -8f)', 'player.UseRefill(twoDashes)']),
       ('Player',['private void IntroRespawnBegin()', 'Vector2 from = Position;',
            'deadOffset = Vector2.Lerp(from, Vector2.Zero, t.Eased);','private void IntroRespawnEnd()']),
       ('Platform',['public void MoveToY(float y)','MoveV(y - ExactPosition.Y);'])]:
        socketcut.order(file(f),s)
    player=file('Player').read_text(encoding='utf8')
    need(player.count('IgnoreJumpThrus = true;')==1 and
         'IgnoreJumpThrus = true;'in player[player.index('private void ReflectionFallBegin()'):
                     player.index('private void ReflectionFallEnd()')],'through floors')
    need(240*dt+Q(1,2**18)<Q(4001,1000) and 900*dt<Q(15001,1000) and
         waits(.06)==4 and waits(.1)==6 and waits(.16)==10 and waits(.2)==12 and waits(.25)==15,'physical timers')
    return dict(charges=timing['charges'],hashes={f:sh(file(f))for f in ['Player','Spring','Refill','Actor',
              'Level','Solid','Spikes','JumpThru','Platform','ZipMover','ChangeRespawnTrigger']})
def screen(F,r,at):
    g=cert('landmarks')
    need(plain(seal.shape(F,r,at,g))==cert('viaduct')['shape'],'old cut')
    need(gates.surfaces(F,r)==cert('isthmus')['pre']['support'],'drop supports')
    need(all(not at[n].get('space')and at[n]['windPattern']=='None'for n in ['6','6a','6b','6c']),'wind')
    def free(x,y,h=6):return not box(x-4,y-h,8,h)&F
    # Leaving the west basin: the initial eastern side at 1613..1639
    # cannot be clamped into the vertical descent. The interior after
    # the shelf is strictly east of the side test.
    need(all(not free(x,y)for x in range(1613,1644)for y in range(-1127,-1000)),'west lower opening')
    need(all(not free(1620,y) for y in range(-1127,-1008)),'return clamp')
    # After the final descent start, no western end of a sweep has
    # to be remembered in a cropped row. D cannot be crossed in the
    # same update as the start. The top and eastern side invariants
    # are rechecked above by seal.shape.
    need(all(not free(x,y) for x in range(1699,1704)for y in range(-1239,-1058)),'D bypass')
    cells=[[x,y]for x in range(1620,1699)for y in range(-1123,-1115)if free(x,y)]
    need(cells and min(x for x,y in cells)==1644 and
         all(not any(q['x']<=x<q['x']+q['width']and q['y']<=y+12-h/2<q['y']+q['height']
             for q in r.values()) for x in range(1620,2005)for y in range(-1008,-1000)for h in [6,11]),
             'crop')
    for n,j,y in [('6',1440,-1136),('6a',1768,-1144)]:
        v,=[o for o in r[n]['entities']if o['type']=='refill']
        need(v['x']==j and v['y']==y and not v.get('attrs',{}).get('twoDash',False),'refill')
    for tag in ['jumpThru','spikesUp']:
        v,=[o for o in r['6a']['entities']if o['type']==tag and o['y']==-1080]
        need(v['x']==1664 and v['width']==32,'scraper')
    # Solid across X=2005: a return below 2005 via a vertical lip
    # would require a ceiling or an open floor pixel by the lip.
    need(all(not box(x-4,-1250,8,122)&F and box(x-4,-1128,8,1)&F
            for x in range(1996,2016)),'early return possible')
    need(all(not free(x,f)for x in range(2005,2010) for f in range(-1127,-1008)),'low side')
    need([r['6b'][k]for k in ('x','y','width','height')]==[2008,-1384,320,288]
        and r['6b']['spawns']==[[2016,-1128],[2320,-1304],[2016,-1312]]
        and not r['6b']['triggers'],'spawns')
    bill=0;gap=10**9
    for x in range(2005,2032):
        for f in range(-1210,-1122):
            need(2008<=x+8<2328 and -1384<=f-5.5<=f-3<-1096,'wrong receiving room')
            for a in (x,max(x,2012)):
                costs=[(a-i)**2+(f-j)**2 for i,j in r['6b']['spawns']]
                need(costs[0]<min(costs[1:]),'high spawn')
                gap=min(gap,min(costs[1:])-costs[0]);bill+=1
    return dict(origins=len(cells),phases=43*len(cells),x=[min(v[0]for v in cells),max(v[0]for v in cells)],
        choices=bill,squaredGap=gap)
def transfer(F,r):
    need(all(not r[n]['triggers'] for n in ('6b','6c')),'changing respawn')
    for n in ['6b','6c']:
        objects=sorted([z['type'],z['x'],z['y'],z.get('width'),z.get('height'),z.get('nodes',[])]
            for z in r[n]['entities']if not z['type'].startswith('spikes')and z['type']not in ('wire','fakeWall'))
        expected=cert('spindle')['sections']['facts'][n]
        if n=='6c':expected=[['dashBlock',2320,-1440,24,24,[]]]+expected
        need(objects==expected,('entities',n))
    need(r['6c']['spawns']==[[2336,-1304]],'6c death')
    # Entire barrier. A high slat paid in the west only helps if
    # one can reach the upper branch; otherwise that advance is lost.
    need(box(2200,-1328,8,80)<=F and all(box(x-4,f-6,8,6)&F for x in range(2197,2212)
                  for f in range(-1327,-1242)),'pillar')
    slats=sorted([e['x'],e['y'],e['width']] for e in r['6b']['entities'] if e['type']=='jumpThru')
    need(slats==[[2024,-1288,16],[2032,-1128,32],[2152,-1288,16],[2160,-1328,16]]
         and max(x+w+3 for x,y,w in slats)==2179,'slat width')
    need(all(max(a+wa+3,b+wb+3)-min(a-3,b-3)>0 and
             (a+wa+3<b-3 or abs(ha-hb)>22)for z,(a,ha,wa)in enumerate(slats)
             for b,hb,wb in slats[z+1:]),'two slats')
    # Recalculate all legal foot heights on the westward cut, before
    # any hitbox-based exclusion. A lookup from below cannot reach 7z.
    band=range(2326,2332)
    need(all([j for j in range(-1480,-1261) if not box(x-4,j-6,8,6)&F]==
         list(range(-1434,-1415))+list(range(-1370,-1303))for x in band),'west exit')
    need(r['7z']['y']+r['7z']['height']==-1384 and 1370+5+5.5<1384 and
         1379+7*5<1416 and 1379+12*5<1451,'west goal')
    return dict(pillar=[2197,2211,1242,1328],boards=slats,west=[min(band),max(band),1416],
        resetBound=26+math.ceil((1451-1340)/5))
if __name__=='__main__':
    _,r,at,F=atlas();print(validate_source()['charges']);print(screen(F,r,at));print(transfer(F,r))
~~~~~~

<a id="src-pressure-py"></a>
## pressure.py

[回到本节](README.md)

~~~~~~python
"""Replay the authentic chapter and vary the timing at the lip and
under the overhang. The generated pairs are counterexample tests only."""
from conduit import *
import tracks,collections
from terrain import wslpath
g=tracks.film
pulses=[['4,R,G,J','6,R,J','1,R,G,K','5,R,K'],['6,R,D,X','1,R,G,J','7,R'],
  ['1,R,X','4,R,U','1,G,J','6,R,J'],['1,D,X','8,D','3,L','9,R'],['4,L,D','4,D','7,R,D'],
  ['1,U,Z','6,U','1,R,J','6,R,G,K','1,G,J'],['3,D','2,R,G','1,L,K','4,L,K','5,R,G,J'],
  ['2','1,R,J','2,R,G,J','1,G,K','7,R'],['3,D','1,R,D,Z','5,R','6,R,K','1,R,J']]
def state(p,t,F,u):
    a=tracks.point(p,t,F,u)
    a[11]=math.ceil(1000*(.5+p['movementCounter'][1]))
    return a[:4]+[p['Dashes']]+a[4:]
def data(art,fd):
    _,r,_,F=atlas()
    ctrl,=g.runs([dict(inputs=g.join(g.ROW),stop_on_room=False,time=True)])
    base=read(g.START)['frame']
    need(ctrl['time']==2887*170000 and ctrl['events'][-1][1:]==['cutscene','end_city'],'whole')
    record={}
    for name,lane,rate,w in [('6',0,818,[0,12,25,40,47,60,69,88,99,113]),
              ('6a',2,973,[11,18,22,27,32,35,38,41,45,48,53,60,80,90,104,137])]:
        src=g.D/(name+'.state')
        scene=read(src);actor=tracks.player(scene)
        need([scene['frame'],'entered',name]in ctrl['events'],'origin')
        words=g.sim.expand(g.ROW[6 if not lane else 7])
        queries={};refs=[]
        for start,code in [(-1,0)]+[(j,k)for j in w for k in range(len(pulses))]:
            seq=words if start<0 else words[:start]+g.sim.expand(pulses[code])
            path=[]
            for i in range(1,len(seq)+1):
                z=tuple(g.sim.compress(seq[:i]))
                path.append(queries.setdefault(z,len(queries)))
            refs.append((start,code,path))
        qs=[dict(inputs=list(z),time=True,player=True,stop_on_room=False,rows='last')for z in queries]
        results=[u for d in g.runs([dict(state=wslpath(src))]+[dict(batch=qs[i:i+64])
             for i in range(0,len(qs),64)])[1:]for u in d['results']]
        packet=[];edges=set();example=[]
        for start,code,path in refs:
            chain=[actor]
            for raw,index in enumerate(path,1):
                a=results[index];need(a.get('ok')and not a.get('warnings'),'invalid')
                if start<0:
                    i=scene['frame']-base+raw-1
                    need(a['frames'][-1]==ctrl['frames'][i] and
                         a['time']+rate*170000==ctrl['times'][i],'different test')
                if a['stop']!='done':break
                if a['time']==(len(chain)-1)*170000:continue
                need(a['time']==len(chain)*170000,'missing price')
                chain.append(a['player'])
                if a['transitioning']:break
            pos=0
            if lane:pos=1+max(i for i,v in enumerate(chain)
                    if v['Position'][1]<-1123 and v['Position'][0]<1699)
            if pos+1>=len(chain):continue
            line=[]
            for i,p in enumerate(chain[pos:]):
                u=state(p,i,F,line[-1]if i else None)
                if lane and u[1]<1699 and u[2]<-1123:break
                if not lane and u[1]>=1532 and u[2]>=-1100:break
                if u[1]<(1620 if lane else 1300)or u[2]>(-1009 if lane else -1028):break
                if i:edges.add(tuple(line[-1][1:]+u[1:]))
                line.append(u)
                if u[1]>=(2005 if lane else 1613):break
            if len(line)>1:packet.append((start,code,line))
            if start<0:
                example=[[i+rate+pos,*u[1:5]]for i,u in enumerate(line)if i in(0,len(line)-1)or
                         (lane and -1092<=u[2]<=-1060 and u[1]<=1700)]
        tests=fd/(name+'.probes')
        tests.write_bytes((''.join(' '.join(map(str,a))+'\n'for _,_,v in packet for a in v)).encode())
        count=sum(len(v)for _,_,v in packet)
        cmd=['wsl.exe','--exec',wslpath(art[0]),wslpath(art[1]),str(lane),'0','0',wslpath(tests)]
        cr=subprocess.run(cmd,capture_output=True,encoding='utf8',timeout=90)
        if cr.returncode:
            print(name,cr.stderr[:420],flush=True)
            raise ValueError('bad physical step')
        need(cr.stdout.split()==[str(lane),str(count)],'short response')
        need(example[-1][0]==(933 if name=='6'else 1119),'incomplete control')
        record[name]=dict(origin=sh(src),requests=len(qs),packets=len(packet),frames=count,
           distinct=len(edges),path=example,hash=sh(tests))
        print(name,len(edges),len(packet),example[:2],example[-1],flush=True)
    return dict(film=sh(g.MOVIE),sim=sh(g.EXE),root=sh(g.START),tests=record)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=Z)as t:
        f=Path(t);data(assemble(f),f)
~~~~~~

<a id="src-relax-py"></a>
## relax.py

[回到本节](README.md)

~~~~~~python
"""Three deliberate loss-of-information tests, never used in the bill."""
from conduit import *
def price(a,rebuild=False,write=False):
    f=Z/'grants.json'
    if rebuild:
        groups=[]
        for mode in [2048+4096+8192+16384,8192+16384,4096]:
            v=launch(a,2,mode,55)
            groups.append(v)
        if write:f.write_bytes((json.dumps(dict(version=a[2],tests=groups),indent=1)+'\n').encode())
        need(groups==read(f)['tests'],'grant rerun')
    test=read(f)
    need(test['version']==a[2],'other code')
    tracks=[]
    for q in test['tests']:
        need(q['head'][0]==2 and q['head'][2]==55 and len(q['rows'])==55,'short ablation')
        tracks.append([q['head'][1],q['rows'][-1][4],next(k[0]for k in q['rows']if k[2])])
    need(tracks[:2]==[[30720,12,52],[24576,14,55]],('grant',tracks))
    return tracks
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=Z)as tmp:print(price(assemble(Path(tmp)),True,'--write'in sys.argv))
~~~~~~

<a id="src-ride-py"></a>
## ride.py

[回到本节](README.md)

~~~~~~python
"""Independent C# control. This is not the formal route through 6b.
Fly beneath the hanging tooth, jump over the raised spike and ride."""
from pressure import *
PAD=["1,D,X","12,D","15,R","1,R,X","9,R","16,R,J","4,R","12,R,J","5,R,X","22,R","48"]
def sample(arc):
    src=g.D/'6b.state'
    off=read(src)['frame']
    seq=g.sim.expand(PAD)
    word=g.join(g.ROW[:8],enter_after_last=True)
    cmd=lambda a:dict(inputs=a,time=True,player=True,stop_on_room=False,track=['ZipMover'])
    full,measured=g.runs([cmd(g.join(g.ROW)),cmd(word+PAD)])
    n=len(g.sim.expand(word))
    need([off,'entered','6b']in full['events']and n+read(g.START)['frame']==off and
          measured['frames'][:n]==full['frames'][:n] and full['time']==2887*170000,'root')
    xcut=[[full['times'][i]//170000,x,y]for i,(f,x,y,*_)in enumerate(full['frames'])
          if 1159<=full['times'][i]//170000<1257 and 2196.5<=x<=2211.5]
    need(len(xcut)==3 and max(y for _,x,y in xcut)<=-1328,'over the stone')
    jumps=[101,104,110,111,112,119,130,131,132]
    qs=[(t,False)for t in range(93,133)]+[(t,True)for t in jumps]
    a=[dict(inputs=g.sim.compress(seq[:t])+(['1,R,K']if jump else []),time=True,rows='last',
       player=True,stop_on_room=False)for t,jump in qs]
    _,loc,tests=g.runs([dict(state=wslpath(src)),cmd(PAD),dict(batch=a)])
    need(loc['frames']==measured['frames'][n:] and [t+1159*170000 for t in loc['times']]==
          measured['times'][n:] and loc['stop']=='done' and loc['room']=='6b','unaligned')
    lift=next(v for k,v in loc['tracked'].items()if '@6b#10'in k)
    control=next(v for k,v in full['tracked'].items()if '@6b#10'in k)
    need(all(y==-1160 for _,_,y in control),'unexpected formal activation')
    aboard=[];jumped=[];lo,hi=arc['samples']
    for (t,j),z in zip(qs,tests['results'],strict=True):
        need(z['ok'] and not z['warnings']and not z['transitioning'],'bad test')
        p=z['player'];c=z['time']//170000
        if j:
            jumped.append([t,c,p['Position'],p['Speed']])
            continue
        k=max(0,min(30,c-85-7))
        f,x,y=lift[t-1]
        need(c==t-9 and z['frames'][-1]==loc['frames'][t-1]and (f,x)==(off+t,2216)
           and lo[k]<=-1160-y<=hi[k],'timing')
        u=-p['currentLiftSpeed'][1]
        need(0<=u<=(arc['velocity'][k-1]if k else 0),'lift cap')
        if c>=85:need(y==p['Position'][1]and 2212<p['Position'][0]<2260,'missed rider')
        aboard.append([c,k,y,u])
    need([v[-1][1]for v in jumped]==[-105,-124.68014,-169.91443,-176.94566,-183.78647,
         -224.6189,-235,-235,-235]and aboard[0][2]==-1160 and aboard[-1][2]==-1208,'jumps')
    return dict(root=sh(src),movie=sh(g.MOVIE),alternative=PAD,formalGate=xcut,rail=aboard,jump=jumped)
if __name__=='__main__':
    import well
    x=sample(well.rails())
    print(len(x['rail']),x['rail'][-2:],x['jump'][-1])
~~~~~~

<a id="src-silt-py"></a>
## silt.py

[回到本节](README.md)

~~~~~~python
"""Change the conserved vertical credit and add the descending gate.
The phase index itself implies the old field 'n': it was 11-clk on a directed dash."""
def transform(fn):
    fn('r,l,rx,lx,up,clk,grace,n;', 'r,l,rx,lx,up,clk,grace,dn;')
    fn('int a=0,b=0,bar=0;', 'int a=0,b=0,bar=0; bool slat=false,skid=false;')
    fn('a.base=floor(x,f)||a.high;', '''a.base=floor(x,f)||a.high;
                for(auto b:geo.boards)if(f==b.y&&x>b.x-4&&x<b.x+b.w+4){
                    a.slat=true;
                    for(int d=-4;d<=4;d++)if(!floor(x+d,f))a.skid=true;
                }
                if(lane==2&&f+Y0==-1080&&a.slat&&!(mode&4096))a.base=false;''')
    fn('int u=gain+p.up;', '''int u=gain+p.up;
        int budgetY=p.dn+4001;''')
    fn('high=f+((q==Other||q==Free)?5:0);','''high=f+((q==Other||q==Free)?(mode&2048?5:budgetY/1000):0);''')
    fn('A v=p;v.up=min(1000,u+(j-f)*1000);','''A v=p;v.up=min(1000,u+(j-f)*1000);
            v.dn=1000;
            if(j>f){
                v.dn=(mode&2048)?1000:min(1000,budgetY-(j-f)*1000);
                if(c(x,j).base||c(x,j).slip||c(x,j).slat)v.dn=max(500,int(v.dn));
                if(c(x,j-1).slat&&!(mode&4096)){
                    if(q==Other&&c(x,j-1).skid){
                        v.rx=v.lx=v.dn=1000;
                        v.up=max(500,int(v.up));
                        for(int i=x-4;i<=x+4;i++)done(i,j,q,v);
                    }
                    break;
                }
            }''')
    fn('A b=v;b.up=max(500,int(v.up));','A b=v;b.dn=1000;b.up=max(500,int(v.up));')
    fn('v.rx=v.lx=1000;v.up=max(500,int(v.up));','v.dn=v.rx=v.lx=1000;v.up=max(500,int(v.up));')
    fn('a.rx=a.lx=a.up=1000;', 'a.dn=a.rx=a.lx=a.up=1000;')
    fn('if(a.plate)p.up=1000;', 'if(a.plate)p.up=1000;')
    fn('if(a.snap)p.up=max(500,int(p.up));','''if(a.snap){p.up=max(500,int(p.up));p.dn=max(500,int(p.dn));}''')
    fn('if(c(x,f+i).rock)break;', 'if(c(x,f+i).rock||(!(mode&4096)&&c(x,f+i-1).slat))break;')
    fn('A v=p;v.up=1000;prep.add(idx(x,f+i,q),v);','A v=p;v.up=v.dn=1000;prep.add(idx(x,f+i,q),v);')
    fn('A v=p;v.up=1000;prep.add(idx(x,f-i,q),v);','A v=p;v.up=v.dn=1000;prep.add(idx(x,f-i,q),v);')
    fn('v.n=0;', '')
    fn('z.clk=1;z.n=10;z.clear();','z.clk=1;z.clear();')
    fn('s.clear();s.n=9;','s.clear();')
    fn('!undashed(q)&&a.n','!undashed(q)&&a.clk<11')
    fn('s.n=a.n-1;', '')
    fn('q==Other&&!a.n','q==Other&&a.clk==11')
    fn('j.rx=j.lx=j.up=1000;', 'j.dn=j.rx=j.lx=j.up=1000;')
    fn('A s=a;s.up=1000;', 'A s=a;s.dn=s.up=1000;')
    fn('if(lane!=2&&c(x,y).hazard', '''if(lane==2&&y+Y0==-1080&&c(x,y).slat&&(q==Cast||q==Other)&&!(mode&4096))return;
        if(lane!=2&&c(x,y).hazard''')
~~~~~~

<a id="src-sums-py"></a>
## sums.py

[回到本节](README.md)

~~~~~~python
"""Prices, including exits through the west bank.  All elapsed costs
refer to the same chapter attempt and the first arrival cut indicated."""
from well import *
import chain,sealclock
def detours():
    g=cert('landmarks')['projection']
    a=chain.short(g,'6','6b',5,cut.early)
    # No 7zb springs in the initial part of any such list.
    need(len(a)==9 and a[0]==['6a','6b']and
         all(v[-3:]==['6','6a','6b']and '7zb'not in v for v in a[1:]),'preliminary')
    old=cert('portcullis')
    q=old['orbits']['nonstandard']
    p=chain.short(g,'6c','9',8,cut.last)
    need(len(p)==124 and [v[0]for v in q]==p[1:],'orbit count')
    prices=[]
    for w,label,fee in q:
        v=['6c']+w;cost=fee;tag='unchanged'
        if len(w)==6:
            if label in ('red','return'):
                if w[0]=='7z':extra=8;tag='west sill'
                elif w[0]=='7':extra=12;tag='first 7'
                else:
                    need(w[0:2]==['6b','6c'],'late entry')
                    extra=12;tag='second 6c'
                cost+=extra
            elif label=='begin':
                need(w[:2]==['7','8']and fee==330,'early 7')
                cost+=60-55;tag='full seven'
            else:raise ValueError(w)
        if len(w)==8:
            if w[0]=='7z':extra=8;tag='west sill'
            elif w[0]=='7':extra=12;tag='first 7'
            else:
                need(w[0]=='6b','8th')
                if any(v[i:i+3] in (['6b','6c','7'],['6b','6c','7z'])for i in range(7)):
                    extra=8;tag='late 6c'
                elif any(v[i:i+3]==['6c','7','8']for i in range(7)):
                    extra=36;tag='broad seven'
                elif any(v[i:i+3]==['7z','8z','8zb']for i in range(7)):
                    extra=21;tag='red 8z'
                else:raise ValueError(w)
            cost+=extra
        need(cost>=335,('orbit',w,cost))
        prices.append([w,fee,tag,cost])
    need(min(q[-1]for q in prices)==335 and 9*37+23>335 and old['bill']['from7']==255,'cap')
    return dict(before=a,after=prices,cases=dict(Counter(z[2]for z in prices)),cap=335-40-255)
def head(charts,low):
    sup=tuple(cert('isthmus')['pre']['support']['6a'])
    q=[['low reset',38,'single',0,0,low]]
    for n,base in [('6',0),('reset',27)]:
        g=charts[n]['full']['rows']
        for t,block,hi,lo,*_ in g:
            if hi:
                z=2000-lo
                need(1123<=z<=1202,'entry z')
                b=gates.down(-z,-1123,sup)
                q.append([n,t,'whole',z,b,t+b+base])
        a=g[-1][1]
        need(1101000+4001+2*11001<1128000 and a,'rise from the breakable')
        q.append([n,a,'brick',1101,3,a+base+3])
        q.append([n,len(g)+1,'late',1123,0,len(g)+1+base])
    need(min(z[-1]for z in q)==64,('early price',q))
    return q
def inverted(base,mode,fee,deadline):
    # Dual reachability test: with a fixed total, vary the split
    # (not the crossing height). n is already a paid number of reads.
    # Use cap=40 even if the specific continuation could be dearer.
    rows=[]
    for n in range(deadline-fee+1):
        m=deadline-fee-n
        if mode==0:gain=loans.quota(m)
        elif mode==1:gain=4001*m
        else:gain=4001*m+999*min(max(0,30-n),m)
        bare=math.ceil(Q(1451000-gain,1000))-1
        # 32 after the high spring. Without a 2nd contact or
        # height step, it must have been reachable on read 1.
        if m<33:spring=1400
        elif m==33:
            step=5000 if mode==2 else 4001
            spring=math.ceil(Q(1317000-step,1000))-1
        else:spring=1277
        low=max(1277,min(spring,bare))
        a=fly(base,mode,False)[n]//1000
        b=fly(base,mode,True)[n]//1000
        hi=min(1378,max(a if a>=1304 else 1276,b if b>=1328 else 1276))
        need(hi<low,('inverse',base,mode,fee,deadline,n,m,hi,low,bare,spring))
        rows.append([n,m,hi,low])
    return rows
def towerTest(t):
    trials=[]
    for name,q in t['towers'].items():
        day=int(name.split('-')[0])
        price=min(z[0]for z in q['prices'])
        z=inverted(q['start'],q['mode'],day-1,price-1)
        trials.append([name,price,len(z),min(j-i for _,_,i,j in z),bits(z)])
    return trials
def pair(t,charts):
    v=cert('viaduct')['bridge']['rows']
    # Reset of 6b. In the early group the high checkpoint is out
    # of range. Later keep H=1313 plus an independently priced motor.
    # Even the low reset must use at least one player update BEFORE
    # its final live car assistance. Or without assistance, the first
    # read still ends far below 1226.
    a=[[j,27+gates.up(1226,max(1304,j),(1288,1328),5000)+min(31,y)]
        for j,b,h,s,x,y,*_ in v]
    lift=min(row[1]for row in a)
    car=min(item[0]for q in t['towers'].values()for item in q['prices'])
    high=min(item[0]for item in summary(lists(0,1313)))+26
    need([lift,car,high]==[69,69,59],'activation')
    exits=charts['6a']['full']['rows']
    bill=[]
    for n,_,upper,lower,_,_,x in exits:
        if not upper:continue
        if n>=65:break
        # From the first eastern contact through n. Even when the
        # first use fails due to a high head, it consumes an update.
        if n<=63:
            need(upper<=1205 and lower<=877 and x<=2031,'early door may be missed')
        else:need(n==64 and x<=2031,'last direct')
        base=max(1158,min(1210,upper)+1)
        q=lists(0,base)
        bands=summary(q);best=min(u[0]for u in bands)
        inv=inverted(base,0,0,best-1)
        bill.append([n,upper,x,base,*bands,best,car,lift,n+min(best,car,lift),bits(q),bits(inv)])
    need([s[0]for s in bill]==list(range(55,65)),'dates')
    late=65+min(car,lift,high,*[u[0]for u in summary(lists(0,1211))])
    pair=min([line[-3]for line in bill]+[late])
    need(late==124 and pair==124,('coupled cost',pair,late))
    return dict(landings=bill,reset=a,lowReset=lift,highReset=high,motor=car,after64=late,total=pair)
def price(w,origins,links,prefix):
    v=cert('viaduct')
    h=min(x[-1] for x in origins)
    p=cert('portcullis')['bill']
    need(p['from7']==255 and w['cap']==40 and v['invoices']['first6b']==193 and
         p['standard']==[387,387,388] and p['other']==[389,407],'old expenses')
    # No same-room reload, direct all the way to the first 6c:
    # charge both side cameras, the 6b and 6c exits, and the
    # 255 continuation. The algorithm pays for 6c only up to 40.
    core=h+40+links['total']+40+40+40+255
    # 6a reconstruction, 3 or 4 cameras before final 6a,
    # or the older coarse estimate on >=5. Pre-6a use the old
    # layer 60 if no descent to the new cut is required.
    prev=v['invoices']
    need(prev['body']==60 and prev['excludeD']==37 and prev['throughD'][0]==116,'ordered cuts')
    spine=387
    other=[60+40+28-2+16+37+40+spine,
           18+3*37-2+16+37+40+spine,
           4*37-2+16+37+40+spine,
           5*37-2+19+40+spine]
    # Non-direct first 6b->6c. 3 has exactly three possibilities;
    # 4+ can use even the original 259 estimate after 6c.
    # Retime the *whole* 6b price via 64+40+55+40, not just 193.
    detourA=min(h+40+55+40,60+40+28-2+37+40)
    other.append(detourA+min(3*37+12+40+255,4*37+259))
    mid=min([core]+other)
    need(core==603 and mid==603,('middle',core,other))
    n=prefix+mid
    q=cert('portico')['fees'];p=cert('sieve')['bill']
    forks=[n+q[k]for k in ('from9','from9West')]
    tail=[min(p[k])for k in ('afterE','afterW')]
    low,west=[a+b for a,b in zip(forks,tail,strict=True)]
    need([prefix,n,forks,tail,low,west]==[592,1195,[1337,1341],[447,568],1784,1909],'price')
    return dict(core=core,alternatives=other,mid=mid,first6=prefix,first9=n,fork=forks,
         after=tail,lower=low,west=west,ms=low*17,westMs=west*17,upper=2887,gap=2887-low,optimal=False)
def signs(p):
    prev=cert('sieve')['windows'];b=cert('bubblegate')['cut']['adj']
    need(sealclock.limits()==prev and p['west']-1<=prev['uniform'],'ordinary timing')
    x=sealclock.steps(b,'10','10a')
    need('10a'not in b['10']and x==2 and cert('switchback')['bill']['camera']['all']==15*37,'false shortcut')
    gates=[(p['fork'][1]-1,15),(p['lower']-1,24),(p['west']-1,24+x)]
    results=[sealclock.peak(900,c-37*n+20)for c,n in gates]
    old=sealclock.peak(900,p['west']-1-25*37+20)
    need(min(z[-1]for z in results)>0 and old[-1]<0,'safety')
    f=ROOT/'fork1/race_resume/result.json'
    need(sh(f)==cert('portcullis')['clocks']['official']and
        [read(f)[z] for z in ('slot','side','valid','recorded_from_start','completed','paid_game_ticks','native_ticks_100ns')]==
        [14,'A',True,True,True,2887,490790000],'official')
    return dict(uniform=prev['uniform'],gates=gates,sign=results,fails=old,upper=sh(f))
if __name__=='__main__':
    import verifygrid
    w=detours();t=charts();u=towerTest(t)
    grids={n:read(Z/('grid-'+n+'.json')) for n in verifygrid.jobs}
    b=head(grids,64);x=pair(t,grids)
    p=price(w,b,x,592)
    print(p,signs(p))
~~~~~~

<a id="src-verifygrid-py"></a>
## verifygrid.py

[回到本节](README.md)

~~~~~~python
"""Rebuild all time-indexed supports, in two scheduling orders."""
from conduit import *
import argparse
jobs={'6':(0,64),'reset':(1,37),'6a':(2,71)}
def limits(art,key,d):
    k,n=jobs[key]
    need(d['version']==art[2],'version')
    u,v=d['full'],d['delta']
    for a,flag in ((u,1),(v,0)):
        need(a['head'][:3]==[k,flag,n]and len(a['head'])==15 and
             [row[0]for row in a['rows']]==list(range(1,n+1)),'incomplete scan')
        need(all(len(row)==7 and all(x>=y for x,y in zip(row,a['rows'][max(0,i-1)]))
                 for i,row in enumerate(a['rows'])),'backwards sample')
    for i in range(3,15,4):
        need(u['head'][i]>v['head'][i] and u['head'][i+2:i+4]==v['head'][i+2:i+4],'nonreproduction')
    need(u['rows']==v['rows'],'unequal quotes')
    A=u['rows']
    block,exitT,D=[next((t[0]for t in A if t[j]),0)for j in [1,2,4]]
    need([block,exitT,D]==[[62,62,0],[35,35,0],[0,55,14]][k],('time',key))
    if k==2:need(A[-1][-1]<2100,'overshoot')
    return dict(block=block,first=exitT,lower=D,eastern=A[-1][-1])
def test(art,key,write=False,rebuild=False):
    k,n=jobs[key];f=Z/('grid-'+key+'.json')
    if rebuild:
        print(key,'start',n,flush=True)
        d=dict(version=art[2],delta=launch(art,k,0,n),full=launch(art,k,1,n))
        d['summary']=limits(art,key,d)
        if write:f.write_bytes((json.dumps(d,indent=1)+'\n').encode())
        need(d==read(f),'different kernel output')
    x=read(f)
    need(limits(art,key,x)==x['summary'],'summary drift')
    return x
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('names',nargs='*')
    z=p.parse_args()
    with tempfile.TemporaryDirectory(dir=Z)as d:
        a=assemble(Path(d))
        for key in z.names or jobs:print(key,test(a,key,z.write,True)['summary'],flush=True)
~~~~~~

<a id="src-well-py"></a>
## well.py

[回到本节](README.md)

~~~~~~python
"""Vertical invoices west/east of the pillar, considering a
possible last vertical-rail lift, or a trace without any lift at all."""
from conduit import *
from functools import lru_cache
from collections import Counter
import gates,loans,cut
def rails():
    raw=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(P/'gateway/zipaudit.ps1')],
                  capture_output=True,text=True,encoding='utf8',timeout=35,check=True).stdout)
    h=[Q(t['e']) for t in raw if t['s']==2]
    low=[math.ceil(48*t-Q(33,64)) for t in h]
    high=[math.floor(48*t+Q(33,64)) for t in h]
    boost=[math.ceil((48*(y-x)+Q(1,128))/dt)for x,y in zip(h,h[1:])]
    need(len(h)==31 and low[0]==high[0]==0 and low[-1]==high[-1]==48 and
         all(low[i]<=high[i]<=low[i+1]for i in range(30)),'lift samples')
    need(1+waits(.1)+1==8 and max(boost[:10])<=80 and boost[10:12]==[80,86],'early speed')
    a=[]
    for j in range(1,24):
        for i in range(max(0,j-8)+1):
            end=min(30,j+12-8)
            d=high[end]-low[max(0,i-2)]
            H=1166+high[i]+d
            # Release the entire unused payment in advance. There
            # are no conflicting slat saturations until after expiry.
            a.append([j,i,1166+high[i],d,H])
    u=[max(h-3*(j-1) for j,i,_,_,h in a if not i),
       max(h-4*(j-1) for j,i,_,_,h in a if i and j<=18),
       max(h-5*(j-1) for j,i,_,_,h in a if j>=19)]
    need(u[0]==1168 and u[1]<=1148 and u[2]<=1112 and 1226-23*5<=1112,'dates')
    return dict(samples=[low,high],velocity=boost,offers=a,caps=u)
def bits(v):
    return hashlib.sha256(repr(v).encode('ascii')).hexdigest()
def gap(s):
    return next(i for i,u in enumerate(s)if u>=1451000)
@lru_cache(None)
def city(j,mode):
    # No new external upward force, except either of two springs.
    first=4001 if mode!=2 else 5000
    base=1000*(j+1)
    dry=gap([base+(loans.quota(t)if mode==0 else first*t)for t in range(68)])
    shots=[]
    for surface in (1328,1312):
        # If already sprung earlier then at least two active reads.
        trigger=1 if base+first>=(surface-11)*1000 else 2
        y=(surface+8)*1000
        shots.append(trigger+gap([y+loans.quota(t,0)for t in range(60)]))
    return [dry,*shots,min(dry,*shots)]
@lru_cache(None)
def fly(start,mode,high):
    # Monotone time layering. Moving phases are split into
    # [0], [1..10] within 18 reads, or unlimited assistance.
    a=[start*1000]*12;out=[max(a)]
    for t in range(82):
        b=[]
        for age,v in enumerate(a):
            z=v
            if high:
                for s in (1288000,1328000):
                    if v>=s-19000:z=max(z,min(s+1000,v+1000))
                    if v>=s-6000:z=max(z,min(s+1000,v+6000))
            b.append(z)
        if mode:
            # No clock needed. Even allow full 5 simultaneously
            # with an air snap; pending credit treated separately.
            a=[max(b)+(5000 if mode==2 and t<30 else 4001)]*12
        else:
            a=[b[-1]]+[v+4001 for v in b[:10]]+[max(b[10:])+3170]
        out.append(max(a))
    return out
def enter(base,mode,threshold,high):
    return next(t for t,h in enumerate(fly(base,mode,high))if h>=threshold*1000)
def lists(mode,base,cap=40,fee=0):
    ans=[]
    for j in range(1277,1379):
        c=city(j,mode)
        lp=enter(base,mode,max(1304,j),False)
        up=enter(base,mode,max(1328,j),True)
        rates=[]
        for local in (lp,up):
            bare=c[0]
            if mode==2:
                t=max(0,30-local)
                bare=gap([(j+1)*1000+4001*n+999*min(n,t)for n in range(66)])
            rates.append(min(bare,*c[1:3],cap))
        ans.append([j,lp,up,*c[:3],*rates,fee+lp+rates[0],fee+up+rates[1]])
    return ans
def summary(tables):
    return [list(min((x[-2+index],x[0],x[1+index],x[-4+index])for x in tables))for index in range(2)]
def charts():
    # Check support slack for every delayed grant, including entirely
    # unpriced (late) contacts. Direct U or cold loans expire in 12.
    r=rails()
    escrow=[]
    for j,i,v,d,h in r['offers']:
        mode=0 if not i else 1 if j<=18 else 2
        # Compare to the actual LOCAL price, not the discounted
        # value at the start of the room.
        need(v>=1166 and 1130+d<=h and h+11*5<1269,('debt',j,i))
        escrow.append([j,i,mode,h+55])
    old=cert('isthmus')['lease']
    need(old['wash']==14 and old['prepaidBands'][11][1]<=1283000 and
         len(old['pulse'])==31,'late lift')
    books={};first={}
    for j,i,v,d,h in r['offers']:
        mode=0 if not i else 1 if j<=18 else 2
        first[j,mode]=max(first.get((j,mode),0),h)
    # Any later date may be priced as 24, promoting the peak and
    # moving all 30 hot steps with it. It need not actually be hot.
    first[24,2]=1226
    for (day,mode),base in sorted(first.items()):
        t=lists(mode,base,fee=day-1)
        books[str(day)+'-'+str(mode)]=dict(start=base,mode=mode,prices=summary(t),digest=bits(t))
    # Grant an upward extra MoveV pixel plus one residue to each spring.
    qq=[[k,loans.quota(k),loans.quota(k,0)] for k in range(61)]
    return dict(rails=r,windows=escrow,towers=books,quota=qq)
if __name__=='__main__':
    a=charts()
    print(a['rails']['caps'])
    print({k:h['prices']for k,h in a['towers'].items()if k in ('1-0','9-1','19-2','24-2')})
    print(sorted((v['prices'][d],k)for k,v in a['towers'].items()for d in (0,1))[:5])
    grid=read(Z/'grid-6a.json')['full']['rows']
    print([(t,summary(lists(0,max(1168,min(1210,h)+1))))for t,b,h,*_ in grid if h][:15])
~~~~~~
