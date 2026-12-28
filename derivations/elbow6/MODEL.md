# elbow6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Elbow.lean](Elbow.lean)

- [absorb.cpp](#src-absorb-cpp)
- [absorb.py](#src-absorb-py)
- [audit.py](#src-audit-py)
- [base-pre.cpp](#src-base-pre-cpp)
- [base.cpp](#src-base-cpp)
- [carry6.py](#src-carry6-py)
- [charge_elbow.py](#src-charge-elbow-py)
- [checks.py](#src-checks-py)
- [compare.py](#src-compare-py)
- [east.cpp](#src-east-cpp)
- [match.cpp](#src-match-cpp)
- [mirror.py](#src-mirror-py)
- [mouth.py](#src-mouth-py)
- [stream.py](#src-stream-py)
- [test.cpp](#src-test-cpp)
- [tunnel.py](#src-tunnel-py)
- [verify_elbow.py](#src-verify-elbow-py)

<a id="src-absorb-cpp"></a>
## absorb.cpp

[回到本节](README.md)

~~~~~~cpp
// Compare two histories as disjoint families. No feedback into the reference.
// Use a single set of work arrays, and drain/restore raw table indices verbatim.
using Packet=vector<pair<int,A>>;
static void swapout(Table&t,Packet&b){
    b.clear();b.reserve(t.list.size());
    for(int k:t.list){
        b.emplace_back(k,t.m[k]);
        t.m[k]=A{};t.queued[k]=0;
    }
    t.list.clear();
}
static void restore(Table&t,const Packet&b){
    require(t.list.empty(),"nonempty table");
    for(auto&[k,p]:b){
        require(!t.m[k].clk&&!t.queued[k],"ghost");
        t.m[k]=p;t.list.push_back(k);t.queued[k]=1;
    }
}
int main(int argc,char**av){
    require(argc==6,"grid reference challenger horizon mode");
    ifstream fi(av[1]);Map m;m.read(fi);
    ifstream base(av[2],ios::binary),other(av[3],ios::binary);
    int n=atoi(av[4]),mode=atoi(av[5]);
    auto ptr=make_unique<Game>(m,n,32);
    Game&g=*ptr;
    g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.prepared.exact=g.swept.exact=true;
    Packet left,challenger;
    Meter wb,wd;
    size_t totalB=0,totalD=0;
    for(int day=1;day<=n;day++){
        if(day<=104 || !challenger.empty()){
            if(!g.start.list.empty())swapout(g.start,left);else left.clear();
            restore(g.start,challenger);
            w=wd;w.day=day;
            size_t a=g.rows;
            if(day>77){g.tick=day-1;g.advance();}
            if(day<=mode)add(g,day,other);
            totalD+=g.rows-a;
            wd=w;
            swapout(g.start,challenger);
            restore(g.start,left);
        }
        w=wb;w.day=day;
        size_t a=g.rows;
        if(day>77){g.tick=day-1;g.advance();}
        add(g,day,base);
        totalB+=g.rows-a;
        wb=w;
        size_t count=challenger.size(),alive=0,no=0;
        for(auto&[k,v]:challenger){
            auto&b=g.start.m[k];
            if(v.le(b))continue;
            if(!b.clk)no++;
            challenger[alive++]={k,v};
        }
        challenger.resize(alive);
        if(day>=77)
            cout<<day<<' '<<count<<' '<<alive<<' '<<no<<' '<<wd.first<<' '<<wd.rail<<' '<<wd.east<<' '
                <<wd.closest<<' '<<wd.westLeft<<' '<<wd.hidden<<' '<<wd.west<<' '<<wd.outer<<' '<<wd.roof<<' '
                <<wd.peak<<' '<<wd.low<<' '<<wd.ex<<' '<<wd.left<<' '<<wd.entrants<<' '<<totalD<<' '
                <<wb.first<<' '<<wb.rail<<' '<<wb.east<<' '<<wb.closest<<' '<<wb.westLeft<<' '<<wb.hidden<<' '
                <<wb.west<<' '<<wb.outer<<' '<<wb.roof<<' '<<wb.peak<<' '<<wb.low<<' '<<wb.ex<<' '<<wb.left<<' '
                <<wb.entrants<<' '<<g.start.list.size()<<' '<<totalB<<endl;
        if(day>=mode && !alive)break;
    }
}
~~~~~~

<a id="src-absorb-py"></a>
## absorb.py

[回到本节](README.md)

~~~~~~python
"""Replay and subtract two tables. The reference run must agree at every layer."""
from stream import *
def driver2():
    v=harbor.portDriver()
    return v[:v.index('int main(')]+word('absorb.cpp')
def oldrows():
    return json.loads((HERE.parent/'arcade6/river.json').read_bytes())['rows']
def part(F,n=112,until=104,write=False):
    with tempfile.TemporaryDirectory(dir=HERE)as t:
        p=Path(t)
        f=p/'new';f.write_bytes(parcel(F))
        a,g,srcs=tide.build(p,harbor.portSource(),harbor.fixed(),driver2())
        h=tide.HERE/'gate.dat'
        start=time.monotonic()
        try: z=wsl(a,g,h,f,str(n),str(until),timeout=535)
        except subprocess.CalledProcessError as err:
            print(err.stdout[-350:],err.stderr[:400]);raise
        rows=[list(map(int,s.split())) for s in z.splitlines()]
        print('absorbed?',not rows[-1][2],round(time.monotonic()-start,2),rows[-1],flush=True)
        for old,u in zip(oldrows(),rows[1:]):
            need(old[:-1]==[u[0]]+u[19:],('base',u[0],old[:-1],u[19:]))
        for v in rows:
            if v[2]or v[0]%5==0:print(*v[:6])
        res=dict(F=F,n=n,until=until,src=srcs,base=sh(h),challenger=sh(f),rows=rows)
        if write:archive('absorb-'+str(F)+'-'+str(until)+'-'+str(n),res,True)
        return res
if __name__=='__main__':part(*map(int,sys.argv[1:4]),write='--write'in sys.argv)
~~~~~~

<a id="src-audit-py"></a>
## audit.py

[回到本节](README.md)

~~~~~~python
"""Value-of-information screen only. The counterfactual numbers are NOT bounds."""
from charge_elbow import *
def baseline():
    f=vk.ROOT/'fork1/race_resume'
    r=read(f/'result.json')
    need(r['recorded_from_start'] and r['valid'] and r['completed'] and r['paid_game_ticks']==2887 and
         r['native_ticks_100ns']==170000*2887 and not r['strict_target_met'],'upper')
    d={};files={};session=set()
    for k in ['1','6','6a','6b','6c','7','9','11','12','end']:
        t=f/(k+'.obs');j=read(t)['obs']['level']
        need(j['room']==k and j['chapterTimeValid'] and j['chapterRecordedFromStart'],'checkpoint')
        z,rem=divmod(j['chapterTimeTicks'],170000)
        need(not rem,'time resolution')
        session.add(j['chapterSessionId']);d[k]=z;files[k]=sh(t)
    need(len(session)==1 and d['1']==0 and sh(f/'result.json')==cert('keel8')['security']['official'],'clock')
    return d,files
def screen():
    d,files=baseline();a=ledger();q=a['bill']
    gaps=[d['6']-q['first6'],d['9']-d['6']-q['mid'],2887-d['9']-q['after9'][0]]
    t=d['6b']-d['6']-80
    u=d['6c']-d['6b']-40
    v=d['7']-d['6c']-40
    # Split only the cost of THIS itinerary, not the minimum over the chapter.
    p=[t-170,u+min(40,v)-(168-78),v-min(v,40),d['9']-d['7']-288]
    need(gaps==[155,311,340]and p==[91,48,61,111]and sum(p)==gaps[1],'diagnostic reference')
    levels={k+str(i):c for k in ['direct','bypass','deep']for i,c in enumerate(a[k])}
    # Which original floors would prevent a proposed delta, even with infinite
    # improvement on all the other terms? Terms may share one physical lemma.
    cover={str(j):[k for k,v in levels.items()if v<q['mid']+j]for j in (1,2,3,5,9,10,16,20)}
    need([len(x)for x in cover.values()]==[1,3,5,6,7,8,11,12]and
        sorted(levels.values())==[708,709,709,710,710,711,716,717,722,723,723,724],'branch coverage')
    c=cert('cleft11')['receipts']
    eleven=[c['wide']['price'],c['wide']['scans']['last'][5],
        26+c['respawn']['price'],26+c['respawn']['scans']['last'][0]+1,86+31]
    need(eleven==[86,97,99,101,117]and q['ordinary']==86+40+193 and q['detour']==117+40+193,'11')
    w=cert('sluice12')
    twelve=[80+x for x in w['seams']]+[w['other']]
    need(twelve==[193,209,196,236,197]and q['after12']==193,'12')
    pre=q['through11']
    need(pre==[344,346] and q['east']==[710,744,748] and q['after9']==[710,791],'suffix')
    # Single-family ceiling with every other term frozen. No change to the bound.
    def after(e,t):
        return min(min(pre)+min(e)+40+min(t)+47,744,748,791)
    base=after(eleven,twelve)
    result={}
    for name,ix,iy in [('moving11',1,None),('entry11',2,None),('allFirst11',4,None),
                       ('straight12',None,1),('restarts12',None,4)]:
        result[name]=after(eleven[ix:]if ix else eleven,twelve[iy:]if iy else twelve)-base
    need(base==710 and list(result.values())==[11,13,31,3,4],'leverage')
    need(2162<2192 and 2081+31<=2192,'domain')
    return dict(stamps=d,obs=files,gaps=gaps,via6=p,levels=levels,cover=cover,eleven=eleven,twelve=twelve,ceilings=result,
                scopeWarning='do not extrapolate the numeric guard past 2192; hold the west bound fixed in this screen')
if __name__=='__main__':
    d=screen()
    print(d['stamps'],d['gaps'],d['via6'],d['ceilings'])
    for k,v in d['cover'].items():print(k,len(v))
~~~~~~

<a id="src-base-pre-cpp"></a>
## base-pre.cpp

[回到本节](README.md)

~~~~~~cpp
int main(int argc,char**argv){
    require(argc==5,"map group deadline export");
    ifstream fi(argv[1]); Map m;m.read(fi);require(m.room==6,"room");
    char k=argv[2][0];int n=atoi(argv[3]);
    auto ptr=make_unique<Game>(m,n,32);
    Game&g=*ptr;g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.prepared.exact=g.swept.exact=true;
    ofstream output(argv[4],ios::binary);
    if(k!='B')fill(g,k);
    cout<<n<<' '<<o.seeds<<' '<<g.start.list.size()<<endl;
    while(g.tick<n){
        if(k=='B'){
            // All 6 chamber breaks simultaneous paid injection in the
            // empty geometry. At most the first 9 further reads of -120.
            A a{};a.r=a.l=205;a.clk=12;a.attack=a.hot=a.late=18;a.grace=5;
            a.rx=a.lx=a.down=a.cred=1000;a.lease=12;
            for(int i:{1540,1564})for(int h=1056;h<=1095;h++){
                int u=i-1296,j=1248-h;
                if(!g.at(u,j).inside)g.start.add(adr(u,j,1),a);
            }
        }
        if(k!='B'&&g.tick==26)fill(g,'L');
        if(k!='B'&&g.tick==43)fill(g,'H');
        o.read=g.tick+1;o.records.clear();o.width=o.top=o.far=0;
        g.advance();
        int count=o.records.size(),u=0,v=0,w=0,topx=0;
        output.write((char*)&count,4);
        for(auto&[key,p]:o.records){
            u=max(u,int(p.r));v=max(v,int(p.l));w=max(w,int(p.sr));
            topx=max(topx,60*(key/(200*256))+int(max(p.sr,p.r)));
            output.write((const char*)&key,4);
            output.write((const char*)&p,sizeof(A));
        }
        require(bool(output),"export failed");
        cout<<o.read<<' '<<count<<' '<<o.width<<' '<<o.far<<' '<<o.top<<' '<<o.firstHigh<<' '
            <<u<<' '<<v<<' '<<w<<' '<<topx<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<endl;
    }
}
~~~~~~

<a id="src-base-cpp"></a>
## base.cpp

[回到本节](README.md)

~~~~~~cpp
int main(int argc,char**argv){
    require(argc==5,"map group deadline export");
    ifstream fi(argv[1]); Map m;m.read(fi);require(m.room==6,"room");
    char k=argv[2][0];int n=atoi(argv[3]);
    auto ptr=make_unique<Game>(m,n,32);
    Game&g=*ptr;g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.prepared.exact=g.swept.exact=true;
    ofstream output(argv[4],ios::binary);
    if(k!='B')fill(g,k);
    cout<<n<<' '<<o.seeds<<' '<<g.start.list.size()<<endl;
    while(g.tick<n){
        if(k=='B'){
            // All 6 chamber breaks simultaneous paid injection in the
            // empty geometry. At most the first 9 further reads of -120.
            A a{};a.r=a.l=205;a.clk=12;a.attack=a.hot=a.late=18;a.grace=5;
            a.rx=a.lx=a.down=a.cred=1000;a.lease=12;
            // Limit 1095 applies to the horizontal contact, not the
            // end of that update. Allow another three pixels at -120.
            for(int i:{1540,1564})for(int h=1056;h<=1098;h++){
                int u=i-1296,j=1248-h;
                if(!g.at(u,j).inside)g.start.add(adr(u,j,1),a);
            }
        }
        if(k!='B'&&g.tick==26)fill(g,'L');
        if(k!='B'&&g.tick==43)fill(g,'H');
        o.read=g.tick+1;o.records.clear();o.width=o.top=o.far=0;
        g.advance();
        int count=o.records.size(),u=0,v=0,w=0,topx=0;
        output.write((char*)&count,4);
        for(auto&[key,p]:o.records){
            u=max(u,int(p.r));v=max(v,int(p.l));w=max(w,int(p.sr));
            topx=max(topx,60*(key/(200*256))+int(max(p.sr,p.r)));
            output.write((const char*)&key,4);
            output.write((const char*)&p,sizeof(A));
        }
        require(bool(output),"export failed");
        cout<<o.read<<' '<<count<<' '<<o.width<<' '<<o.far<<' '<<o.top<<' '<<o.firstHigh<<' '
            <<u<<' '<<v<<' '<<w<<' '<<topx<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<endl;
    }
}
~~~~~~

<a id="src-carry6-py"></a>
## carry6.py

[回到本节](README.md)

~~~~~~python
from mouth import *
from concurrent.futures import ThreadPoolExecutor
def word(k):return (HERE/k).read_text(encoding='utf8')
def source(extra=False):
    # Same kernel as the verified 6-A graph, finish the vertical sweep
    # before deciding which upper-bound keys to export to 6a.
    t=s.code()
    t=sub(t,'static void bump(int f);','static void bump(int f);\nstatic bool send(int x,int f,int q,A p);')
    t=sub(t,'        if(margin(x,f))return;', '''        if(x+m.bx>=1613 && f>=0 && f<=m.sy && at(x,f).inside)return;
        if(send(x,f,q,p)){
            if(f+m.by>=-1197)return;
            x=1612-m.bx;
            p.rx=p.lx=1000;
        }
        if(margin(x,f))return;''')
    if extra:t=sub(t,'if(m.room==7&&tick<=10)plan','if(m.room==6)plan')
    return t
def driver(rebound):
    old=(s.S6/'tap.cpp').read_text(encoding='utf8')
    return word('east.cpp')+old[old.index('static void fill'):old.index('int main(')]+word('base.cpp' if rebound else 'base-pre.cpp')
def grid(solid):
    g=s.board('6').splitlines()
    if solid:
        for h in [1080,1088,1096]:
            y=5+3+(1248-h)//8
            i=3+(1544-1296)//8
            need(g[y][i:i+2]=='00','brick')
            g[y]=g[y][:i]+'11'+g[y][i+2:]
    return '\n'.join(g)+'\n'
def archive(k,q,write=False):
    b=(json.dumps(q,ensure_ascii=False,separators=(',',':'))+'\n').encode()
    name=HERE/(k+'.json')
    if write:name.write_bytes(b)
    need(name.read_bytes()==b,'data '+k)
    return sh(name)
def run(tag,n,write=False):
    k=tag[0];solid=tag.endswith('solid')
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        d=Path(t);p,g=comp(d,source(k=='B'),driver(k=='B'))
        g.write_bytes(grid(solid).encode())
        dat=d/'doors'
        start=time.monotonic()
        try: lines=wsl(p,g,k,str(n),dat,timeout=500).splitlines()
        except subprocess.CalledProcessError as err:
            (HERE/('failure-'+tag+'-'+str(time.time_ns())+'.txt')).write_text(str(err.stdout)+'\n'+str(err.stderr))
            print(tag,err.returncode,str(err.stderr)[:400],flush=True)
            raise
        stamp,*rows=[list(map(int,l.split()))for l in lines]
        print(tag,stamp,round(time.monotonic()-start,1),dat.stat().st_size,flush=True)
        for r in rows:
            if r[1]:print(tag,*r[:10],flush=True)
        q=dict(tag=tag,n=n,src=[sh(z)for z in(d/'t.inc',d/'price.cpp',g)],header=stamp,rows=rows,trace=sh(dat),size=dat.stat().st_size)
        if write:(HERE/(tag+'.dat')).write_bytes(dat.read_bytes())
        archive(tag,q,write)
        return q
if __name__=='__main__':
    def ticket(n):
        k,v=n.split(':');run(k,int(v),'--write'in sys.argv)
    with ThreadPoolExecutor(2)as pool:list(pool.map(ticket,[s for s in sys.argv[1:]if ':'in s]))
~~~~~~

<a id="src-charge-elbow-py"></a>
## charge_elbow.py

[回到本节](README.md)

~~~~~~python
"""Elbow contribution analysis. 92 is a potential, not a mandatory physical cut."""
from checks import *
def hashes(*t):return [s.sha(x) for x in t]
def chronological():
    L=cert('siphon')['layers'];v=cert('tidelock')['routes']
    need([L[k]['slab']or (L[k]['n']+1) for k in ('A','W','low','both')]==[74,78,57,48]and
         v['before']==[123,140,147,146]and 74==min(74,78,26+57,43+48),'prefix')
    stats={}
    for k in ['I-solid','I-open','B','pass-93-201']:
        b=k=='B';a=local(k);u=a['rows'];first=k!='pass-93-201'
        stats[k]=checkfile(k,first)
        if first:
            n=22 if b else 96
            need(len(u)==n and a['header']==[n,0 if b else 68,0 if b else 68],'header')
            need(a['src']==hashes(ab.source(b),ab.driver(b),ab.grid(k=='I-solid')),'build '+k)
            for j,r in enumerate(u,1):
                need(len(r)==13 and r[0]==j and min(r)>=0 and r[3]+5<1690,'right margin')
                need(r[1]>0 if j>=(14 if b else 82)else r[1]==0,'start')
                need(r[5]==(0 if b or j<85 else 85),'high arm')
                need(r[2]<=1647 and (j>=93 or r[2]<1644),'recovery transfer')
        else:
            need(a['header']==[201,0,0]and [a['days'],a['cost']]==[201,93] and len(u)==120,'dates')
            need(a['src']==hashes(ab.core(),ab.tide.landscape(),ab.program()),'tunnel build')
            for j,r in enumerate(u,82):
                need(len(r)==18 and r[0]==j and min(r)>=0 and 0<=r[1]<=r[3],'calendar')
                need((r[1]>0)==(j>=170)and (r[3]>0)==(j>=170),'first gate')
                need(r[4]==(107 if j>=107 else 0) and r[12]==(87 if j>=87 else 0) and
                    r[13]==(97 if j>=97 else 0),'cut')
                need(r[14]<=1692 and r[15]<=9 and (j<86 and r[16]<=1197 or j>=86),'west')
                need(r[5]<=2031 and r[6]<=1210 and r[7]<=872,'rebuilt')
            need(1198-8*(93-85)>1123 and 1198-8*(93-86)>1123,'high return')
    need(local('I-open')['trace']!=local('I-solid')['trace'],'different grids')
    need(stats['B']['first'][0]>10 and all(k['maxLeft']==0 for k in stats.values()),'seam history')
    return stats
def cold():
    z=local('stream-92');q=local('stream-93')
    base=cert('arcade6')['movement']
    for a in [z,q]:
        need(a['src']==hashes(ab.harbor.portSource(),ab.harbor.fixed(),ab.harbor.portDriver()),'build')
        need(a['door']==hashlib.sha256(ab.parcel(a['F'])).hexdigest(),'raw transfer')
        need(len(a['rows'])==72,'river sample')
        for d,r in enumerate(a['rows'],78):
            need(len(r)==18 and min(r)>=0 and d==r[0]and r[6]==r[9]==0,'river caps')
            need(all(not v or v<=d for v in r[1:10]),'river labels')
    need([z['F'],q['F']]==[92,93]and z['rows'][-1][1:10]==[85,93,146,92,104,0,79,142,0],'milestones')
    need(q['rows'][-1][1:3]==[84,92]and sum(v[1]for v in local('pass-93-201')['rows']if v[0]<=196)
          ==z['rows'][-1][14]==256542,'charge counterexample')
    need(base['joint']==168 and min(base['totals'].values())==168,'arc')
    check=tolls.window(z,'river',base['clock'],149)
    result=dict(base['totals'],river=check['cost'],outer=142+8+20,load=78+26+70)
    need(min(result.values())==168 and check['cost']>=170,'cold cut')
    return dict(tariff=result,window=check,failedPlusOne=q['rows'][-1][:10])
def compare_marks():
    import compare as c
    ref=c.rows(ab.tide.HERE/'gate.dat')
    sold=c.rows(HERE/'pass-93-201.dat')
    out=[]
    # Do not combine distinct sources here. This is the inexpensive
    # payload diagnostic, not the rolling-table induction.
    for F in [85,89,92,93]:
        older={};census=Counter()
        for day,v in ref.items():
            for k,p in v.items():older.setdefault(k,[]).append((day,p))
            for k,p in sold.get(day+F-81,{}).items():
                if k not in older:census['absent']+=1;continue
                match=next((d for d,u in reversed(older[k]) if all(a<=b for a,b in zip(p,u,strict=True))),0)
                census['today' if match==day else 'discount' if match else 'resource']+=1
        out.append([F]+[census[x]for x in ['today','discount','absent','resource']])
    need(out[2]==[92,254318,1846,0,378]and out[3][3:]==[3643,15057],'raw comparison')
    return out
def absorption():
    a=local('absorb-92-104-128');p=local('absorb-92-104');b=local('absorb-93-104-93')
    need(p['rows']==a['rows'][:39]and p['rows'][-1][2]==38,'unfinished trial')
    for v in [a,p,b]:
        need(v['src']==hashes(ab.harbor.portSource(),ab.harbor.fixed(),ab.driver2()),'delta build')
        need(v['base']==sh(ab.tide.HERE/'gate.dat') and
             v['challenger']==local('stream-'+str(v['F']))['door'] and v['until']==104,'reference')
        t=v['rows']
        for i,r in enumerate(t,77):
            need(i==r[0] and len(r)==35 and min(r)>=0 and r[1]>=r[2]>=r[3],'diff')
            if i>77:need(ab.oldrows()[i-78][:-1]==[i]+r[19:],'baseline replay')
    t=a['rows'];tail=t[-1]
    need(tail[:5]==[117,216,0,0,86] and all(r[2]>0 for r in t[1:-1])and
         tail[5:13]==[0,0,0,0,0,79,0,0] and tail[17:19]==[256542,615136],'absorption')
    need(b['rows'][-1][0:6]==[93,691823,332536,55876,84,92],'failure on larger fee')
    x=local('stream-92')['rows'][-1][16]
    need(x==262825093 and tail[34]==84083512 and 3*(tail[18]+tail[34])<x,'work')
    return dict(first=tail[:19],peak=max(u[2]for u in t),failed=b['rows'][-1][:19],
        checks=[tail[18],tail[34],x],raw=compare_marks())
def long_price(u):
    # Re-evaluate all heights. Don't charge 288 universally without checking detours.
    q=cert('viaduct')['bridge']['rows']
    a=cert('aqueduct')['bill']
    need([r[0]for r in q]==list(range(1277,1379))and a['other6b']==[443,480,444],'broad alternatives')
    def res(p,t):
        return [[j]+[y+40+min(t,min(v,31)+40+p)for y,v in [(a,x),(b,z),(c,z)]]for j,a,b,c,x,z,*_ in q]
    need(a['census']==res(280,360),'aqueduct control')
    b=res(u['rate'],u['detours']['cut'])
    g=[min(v)for v in list(zip(*b))[1:]]
    price=min(g+a['other6b'])
    need(g==[420,420,421]and price==420,'later 6b')
    return dict(rows=b,legs=g,through=price)
def ledger():
    past=cert('keel8');v=past['routes']
    need(v['rate']==288==v['credited']and v['detours']['cut']==368,'continuation')
    z=cert('arcade6')['walk']
    need(z['other']['minimum']==460 and z['legs']==[123,140,147,146] and z['deep']==[700,699],'entrance')
    need(v['straight']==[699,716,723,722]and v['notChanged']==[700,717,724,723,700,699],'base')
    extension=long_price(v)
    leg=[92+40,93+40]+z['legs'][1:]
    direct=[k+168+120+288 for k in leg]
    bypass=[k+77+40+460 for k in leg]
    prologue=[38+5*37-2,6*37-2]
    deep=[c+11+19+40+extension['through']for c in prologue]
    mid=min(direct+bypass+deep)
    need(direct==[708,709,716,723,722]and bypass==[709,710,717,724,723] and deep==[711,710],'ledger')
    v0=v['straight']+v['notChanged']
    cuts=[min(v0),min(direct+bypass+v0[-2:]),min(direct+v0[4:8]+deep),
         min(direct+bypass+[c-3 for c in deep]),min([699+4,700+4]+deep),mid,
         min([direct[0]+100]+direct[1:]+bypass+deep),min(direct[2:]+bypass[2:]+deep)]
    need(cuts==[699,699,700,707,703,708,709,710],'marginals')
    fees=past['bill'].copy()
    need(fees['mid']==699 and fees['first6']==663 and fees['after9']==[710,791]and fees['upper']==2887,'outside')
    n=fees['first6']+mid;e,w=[n+t for t in fees['after9']]
    fees.update(mid=mid,first9=n,fork=[n+t for t in fees['segment']],lower=e,west=w,
                ms=17*e,westMs=17*w,gap=2887-e)
    need([e,w,fees['gap']]==[2081,2162,806],'chapter')
    return dict(direct=direct,bypass=bypass,deep=deep,late=extension,ablation=cuts,
                bill=fees,security=vk.old.security(fees))
if __name__=='__main__':
    print(chronological().keys(),cold()['tariff'],ledger()['bill'])
    print(absorption())
~~~~~~

<a id="src-checks-py"></a>
## checks.py

[回到本节](README.md)

~~~~~~python
"""Bounds for the cheap direct 6 -> 6a -> 6b history. No candidate routes."""
from pathlib import Path
import sys,json,struct,hashlib
from collections import Counter
import absorb as ab
from carry6 import HERE,need,s,sh
P=HERE.parent
sys.path.insert(0,str(P/'keel8'))
import verify_keel as vk
from revenue import tolls
from pricing import cert,read,KB
PIN='e032ba3d8a246fd03c67900fcae86d8a768fb9f4be841f359bff4f3d18148e50'
def local(q):return read(HERE/(q+'.json'))
def frozen():
    need(sh(P/'keel8/certificate.json')==PIN,'keel pin')
    z=cert('keel8')
    for k,h in z['parents'].items():need(sh(P/k/'certificate.json')==h,'parent '+k)
    for k in ('keel8','arcade6','tidelock','siphon','aqueduct'):
        for name,h in cert(k)['files'].items():need(sh(P/k/name)==h,'source '+k+'/'+name)
    need(s.code()==(P/'siphon/sweep.inc').read_text(encoding='utf8'),'original grid')
    need(ab.tide.source()==(P/'tidelock/from6a.inc').read_text(encoding='utf8'),'expanded grid')
    need(ab.harbor.portSource()==(P/'tidelock/port.inc').read_text(encoding='utf8'),'receiver')
    need(ab.harbor.portDriver()==(P/'tidelock/port.cpp').read_text(encoding='utf8'),'driver')
    v=vk.revenue.combined()
    need(v.pop('bill')==z['bill'] and json.loads(json.dumps(v))==z['routes'],'price replay')
    return dict(**z['parents'],keel8=PIN)
def sources():
    def order(k,parts):
        f=KB/(k+'.cs')
        b=f.read_text(encoding='utf-8-sig')
        cur=0;out=[]
        for p in parts:
            cur=b.index(p,cur);out.append(b.count('\n',0,cur)+1);cur+=len(p)
        return [k,sh(f),out]
    return [
        order('DashBlock',['OnDashCollide = OnDashed;', 'public void Break(', 'Collidable = false;',
           'private DashCollisionResults OnDashed(', 'Break(player.Center, direction);','return DashCollisionResults.Rebound;']),
        order('Player',['wallSpeedRetentionTimer > 0f','MoveVExact(3);','MoveH(Speed.X','MoveV(Speed.Y','level.EnforceBounds(this);']),
        order('Player',['public void Rebound(', 'Speed.X = (float)direction * 120f;', 'Speed.Y = -120f;',
           'varJumpTimer = 0.15f;', 'dashAttackTimer = 0f;', 'StateMachine.State = 0;']),
        order('Player',['private void OnCollideH(', 'if (DashAttacking && data.Hit', 'case DashCollisionResults.Rebound:',
           'Rebound(-Math.Sign(Speed.X));','return;','wallSpeedRetentionTimer = 0.06f;', 'dashAttackTimer = 0f;',
           'private void OnCollideV(','!OnGround(Position + new Vector2(num, 0f))','MoveHExact(num);','MoveVExact(1);',
           'MoveHExact(i);','MoveVExact(1);']),
        order('Player',['private void NormalEnd()', 'wallSpeedRetentionTimer = 0f;', 'private void ClimbEnd()',
            'wallSpeedRetentionTimer = 0f;', 'private void DashBegin()', 'dashCooldownTimer = 0.2f;']),
        order('Player',['public void OnTransition()', 'jumpGraceTimer = 0f;', 'RefillDash();',
            'public bool TransitionTo(', 'ZeroRemainderX();','Speed.X = (int)Math.Round(Speed.X);']),
        order('Actor',['public bool MoveVExact(', 'CollideFirst<Solid>(', 'CollideFirstOutside<JumpThru>']),
        order('Level',['public void EnforceBounds', 'player.Left < (float)bounds.Left',
            'player.Center + Vector2.UnitX * -8f','player.Right > (float)bounds.Right','player.Center + Vector2.UnitX * 8f'])]
def geometry():
    _,r,_,F=s.atlas()
    def free(x,g,h=6):return not s.box(x-4,-g-h,8,h)&F
    def ent(k,a):return [v for v in r[k]['entities'] if v['type']==a]
    for k,v in [('6',[1296,-1208,320,180]),('6a',[1616,-1216,392,192])]:
        need([r[k][a] for a in ('x','y','width','height')]==v,'map')
    need(r['6']['spawns'][:2]==[[1312,-1040],[1304,-1120]]and r['6a']['spawns']==[[1624,-1128],[2000,-1128]],'points')
    d,=ent('6','dashBlock')
    need([d[k]for k in ('x','y','width','height')]==[1544,-1096,16,24]and d['attrs']['canDash'],'brick')
    brick=s.box(1544,-1096,16,24)
    need(not brick&F and s.box(1544,-1104,16,8)<=F and s.box(1544,-1072,16,8)<=F,'sealed')
    one=ab.grid(True).splitlines();two=ab.grid(False).splitlines()
    need(one[:5]==two[:5]and {(j+162-3,i-156-8)for i,(u,v)in enumerate(zip(one,two,strict=True)) if i>=5
            for j,(a,b)in enumerate(zip(u,v,strict=True)) if a!=b}==brick,'only brick differs')
    right={}
    for x in (1540,1564):
        pairs=[]
        for h in (6,11):
            for g in range(1073-h,1096):
                if not free(x,g,h):continue
                pairs.append(g)
                # After horizontal rebound and removal only upward motion remains.
                for j in range(g+1,g+4):
                    if free(x,j,h):continue
                    need(all(not free(x+u,j,h)for u in range(-5,6)),'brick corner')
                    break
        need(min(pairs)>=1056 and max(pairs)+3<=1098,'rebound range')
        right[str(x)]=[min(pairs),max(pairs),len(pairs)]
    plates=sorted((b['x'],-b['y'],b['width'])for b in ent('6a','jumpThru'))
    need(plates==[(1640,1128,24),(1664,1080,32),(1816,1136,40)],'slats')
    need(all(not free(x,1079)for x in range(1693,1701)),'east slat wall')
    need(all(free(x,g,11)for x in range(1606,1626)for g in range(1128,1205))and
         all(not free(x,1127)for x in range(1606,1626)),'west outlet')
    need(all(not free(x,1127)for x in range(1613,1644))and free(1644,1127),'lip')
    # Fresh 6a: old 6 grid has no solid in the lower adjacent gap.
    need(all(free(x,g,11)for x in range(1613,1640)for g in range(1128,1198)),'early side')
    for k in ['6','6a']:
        need(all(p['x']+p['width']<=1592 or p['x']>=1640 for p in ent(k,'jumpThru')),'no side slat')
    # Solid supports where a 3px pre-snap might interrupt the descent.
    support=sorted({g for x in range(1620,1699)for g in range(1081,1131)
        if free(x,g)and(not free(x,g-1)or any(a-4<x<a+w+4 and g==s0 for a,s0,w in plates))})
    need(support==[1128],'no early snap')
    descent=[1123]
    for _ in range(11):
        g=descent[-1]
        descent.append(g-(5 if g>=1084 else 8))
    need(descent[-1]>1058 and 1123-8*9<=1058,'deep cut')
    # independent check of the smaller 8*5+3*8 argument
    need(1123-7*5>=1084 and 1123-8*5-3*8>1058,'short descent')
    return dict(faces=right,brick=sorted(map(list,brick)),supports=support,fall=descent)
REC=struct.Struct('<i4H4BH2B16H')
def checkfile(k,side):
    a=local(k);b=HERE/(k+'.dat')
    need(b.stat().st_size==a['size']and a['trace']==sh(b),'binary '+k)
    raw=b.read_bytes();i=0;summary=[];legs=Counter()
    for row in a['rows']:
        n,=struct.unpack_from('<i',raw,i);i+=4
        need(n==row[1],'date')
        old=-1;high=0;low=2000;xmax=speed=left=0
        for u in REC.iter_unpack(raw[i:i+n*52]):
            key=u[0];q,leg=divmod(key%256,3)
            need(key>old and(q in [1,24]or 2<=q<=22 or 25<=q<=34 or 36<=q<=52 and q%2==0 or 59<=q<=78),'phase')
            old=key;legs[leg]+=1
            need((not leg or 25<=q<=34) and 1<=u[5]<=28 and(not 25<=q<=34 or leg==u[22]),'leg')
            need(not any(u[3:5]+u[12:18]),'unobserved wall record')
            if side:
                x=1620+key//51200;h=1100+key//256%200
                need(1123<=h<1300 and x<=1690,'side range')
            else:
                x=2012+key//76800;h=1000+key//256%300
                need(1128<=h<=1210 and x<=2031,'east range')
            high=max(high,h);low=min(low,h);xmax=max(xmax,x);speed=max(speed,u[1]);left=max(left,u[2])
        i+=n*52
        if not n:continue
        if side:need([max(1620,row[2]),row[4],row[6],row[7],row[8]]==[xmax,high,speed,left,0],'exit')
        else:need([xmax,high,2000-low,max(speed,left)]==row[5:9],'second exit')
        summary.append([row[0],n,xmax,low,high,speed,left])
    need(i==len(raw)and len(legs)==3,'trailing')
    return dict(first=summary[0],last=summary[-1],keys=sum(legs.values()),legs=[legs[i]for i in range(3)],
                maxLeft=max(u[-1]for u in summary),minHeight=min(u[3]for u in summary),sha=a['trace'])
if __name__=='__main__':
    print('parents',len(frozen()));print(geometry());print(len(sources()))
    for k in ['I-solid','I-open','B','pass-93-201']:print(k,checkfile(k,k!='pass-93-201'))
~~~~~~

<a id="src-compare-py"></a>
## compare.py

[回到本节](README.md)

~~~~~~python
"""Compatibility diagnostic ONLY. Never used to declare real histories equivalent."""
import struct,collections,sys
from pathlib import Path
BASE=Path(__file__).resolve().parent
item=struct.Struct('<i4H4BH2B16H')
def rows(p):
    b=p.read_bytes()
    i=0;out={}
    while i<len(b):
        n,=struct.unpack_from('<i',b,i);i+=4
        r={}
        for v in item.iter_unpack(b[i:i+n*52]):
            k=v[0];q=k%256//3
            normal=q in(1,24) or (36<=q<=52)
            r[k]=v[1:5]+(v[5] if normal else 0,v[6],v[8],v[10],v[11])+v[12:18]+(v[20],)
        out[len(out)+1]=r
        i+=n*52
    return out
def cmp(newFile,start,end,fees):
    old=rows(BASE.parent/'tidelock/gate.dat')
    new=rows(newFile)
    res={}
    for f in fees:
        past=collections.defaultdict(list)
        tab=[]
        for d in range(1,105):
            for k,v in old[d].items():past[k].append(v)
            now=new.get(f+d-start+1,{})
            if now:
                absent=0;bad=0;late=0
                for k,p in now.items():
                    for r,v in enumerate(reversed(past[k])):
                        if all(a<=b for a,b in zip(p,v)):
                            late+=r>0 or k not in old[d]
                            break
                    else:
                        absent+=k not in past or len(past[k])==0;bad+=1
                tab.append([d,len(now),absent,bad,late])
        res[f]=list(map(sum,zip(*tab)))[1:]
        print(f,res[f],next((v for v in tab if v[3]),None),flush=True)
    return res
if __name__=='__main__':
    cmp(BASE/sys.argv[1],82,204,map(int,sys.argv[2:]))
~~~~~~

<a id="src-east-cpp"></a>
## east.cpp

[回到本节](README.md)

~~~~~~cpp
// Stage 0 close only. Upper-clamp/declined east exit recorded separately.
#include "t.inc"
#include <map>
struct Channels{
    bool six=true;
    int read=0,nearest=0,far=0,top=0,firstHigh=0,width=0;
    size_t seeds=0;
    map<int,A> records;
}o;
static void bump(int){}
static bool hit(int,int,A){return false;}
static bool margin(int,int){return false;}
static void eastern(int x,int,int distance,int right){
    if(right+1296>=1613)o.far=max(o.far,x+1296+distance);
}
static bool send(int x,int f,int q,A p){
    x+=1296;
    if(x<1613)return false;
    int h=1248-f;
    o.width=max(o.width,x);
    o.top=max(o.top,h);
    if(h>1197&&!o.firstHigh)o.firstHigh=o.read;
    int a=max(x,1620);
    if(!(x<=1690&&h>=1123&&h<1300))
        cerr<<"boundary "<<o.read<<' '<<x<<' '<<h<<' '<<q<<' '<<p.r<<' '<<p.sr<<endl;
    require(x<=1690&&h>=1123&&h<1300,"handover range");
    if(normal(q)&&!stock(q))q++;
    int slot=q*3+(flat(q)?p.leg:0);
    // Remainders set to zero on actual transition. Preserve a speed
    // allowance even for an ongoing retained diagonal.
    int id=(a-1620)*256*200+(h-1100)*256+slot;
    o.records[id].grow(p);return true;
}
~~~~~~

<a id="src-match-cpp"></a>
## match.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Scan{
    size_t seeds=0;
    bool six=false, real=false,sample=false;
    int read=0,fee=0,x=0,low=0,u=0,w=0,east=0;
    int first=0,firstA=0,firstD=0,earliestWest=0,closed=0;
    long long entrants=0,high=0,firstEast=0;
}o;
static bool margin(int x,int f){
    x+=1616;int h=1248-f;
    if(!o.real)return x<1699&&h>=1124;
    if(x<1699&&h>=1124&&o.read>=o.fee){
        o.high++;return true;
    }
    return false;
}
static void bump(int){}
static bool send(int x,int,int,A){
    require(x+1616<2005,"reached 6b!");
    return false;
}
static bool hit(int st,int key,A p){
    if(!o.real)return false;
    int x=key%W+1616,h=1248-(key/W)%Y;
    if(st==0){
        o.x=max(o.x,x);o.low=max(2000-h,o.low);o.u=max(o.u,int(max(p.r,p.sr)));o.w=max(o.w,int(max(p.l,p.sl)));
        if(!o.first&&h<=1123)o.first=o.read;
        if(!o.firstA&&h<=1080)o.firstA=o.read;
        if(!o.firstD&&x>=1699)o.firstD=o.read;
    }
    return false;
}
static void eastern(int x,int f,int d,int right){
    if(right==HI)o.east=max(o.east,x+1616+d);
    (void)f;
}
static void western(int x,int f,int steps){
    if(!o.real)return;
    if(x-steps<LO){
        o.earliestWest=max(o.earliestWest,steps+LO-x);
        o.closed=max(o.closed,1248-f);
    }
}
~~~~~~

<a id="src-mirror-py"></a>
## mirror.py

[回到本节](README.md)

~~~~~~python
from carry6 import *
sys.path.insert(0,str(HERE.parent/'tidelock'))
import tide
def crossing():
    text=tide.words('port.cpp')
    v=text[text.index('static void send('):text.index('static void add(')]
    v=sub(v,'static void send','static void crossing')
    v=sub(v,'x-=1960;int f=1424-h;','x-=1616;int f=1248-h;')
    v=sub(v,'w.entrants','o.entrants')
    return v
def src():
    v=tide.source()
    v=sub(v,'static bool margin(int x,int f);','static bool margin(int x,int f);\nstatic void western(int,int,int);')
    v=sub(v,'        eastern(x,f,east/1000,r);','''        eastern(x,f,east/1000,r);
        if(l==LO)western(x,f,west/1000);''')
    return v
def drv():
    v=tide.driver()
    return word('match.cpp')+v[v.index('static void fill'):v.index('int main(')]+crossing()+word('test.cpp')
def run(a,F,n,diag=False):
    b=[HERE/(k+'.dat')for k in ['I-solid','A-open'if diag else'I-open','B']]
    start=time.monotonic()
    try: h,*r=wsl(*a[:2],str(F),str(n),'81',*b,timeout=490).splitlines()
    except subprocess.CalledProcessError as err:
        print(err.stdout[-235:],err.stderr[:400]);raise
    data=[list(map(int,v.split()))for v in r]
    print(F,round(time.monotonic()-start,1),h,'days',len(r)-1,flush=True)
    return dict(src=a[2],head=h,rows=data[:-1],end=data[-1])
def compile_water(d):return tide.build(d,src(),tide.landscape(),drv())
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=HERE)as t:
        a=compile_water(Path(t))
        for p in sys.argv[1:]:
            if p.startswith('--'):continue
            k,n=map(int,p.split(':'))
            z=run(a,k,n,'--diag'in sys.argv)
            for r in z['rows']: print(*r)
            print(z['end'])
            if '--write'in sys.argv:archive('mirror-'+p.replace(':','-'),z,True)
~~~~~~

<a id="src-mouth-py"></a>
## mouth.py

[回到本节](README.md)

~~~~~~python
"""Compile a provenance-checked probe on Siphon's first western & eastern
contacts. Never runs game input or changes the predecessor evidence."""
from pathlib import Path
import sys,json,hashlib,tempfile,time,subprocess,math
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'siphon'))
import siphon as s
from siphon import need,wsl,sh
def sub(t,p,q,n=1):
    need(t.count(p)==n,('pattern',p))
    return t.replace(p,q)
def patch():
    f=(s.S6/'tap.cpp').read_text(encoding='utf8')
    f=sub(f,'struct Price{','''struct East {
    int n=0,X=0,B=0,H=0,R=0,S=0,P=0,UR=0,TL=0,MX=0;
    void add(int x,int h,A v,int st,int q){
        n++;X=max(X,x);H=max(H,h);B=max(B,2000-h);
        R=max(R,int(v.r));S=max(S,int(v.sr));P=max(P,int(v.l));UR=max(UR,int(v.sl));
        TL=max(TL,int(st==1));MX=max(MX,60*x+(st==1?int(v.r):0));(void)q;
    }
    void print(){cout<<' '<<n<<' '<<X<<' '<<H<<' '<<2000-B<<' '<<R<<' '<<S<<' '<<P<<' '<<UR<<' '<<TL<<' '<<MX;}
} brick,door;
struct Price{''')
    f=sub(f,'static bool margin(int x,int f){','static bool margin(int x,int f,int q,A p){')
    f=sub(f,'o.slab(F,false);','brick.add(X,-F,p,0,q);o.slab(F,false);')
    f=sub(f,'if(X>=o.gate){o.bill','if(X>=o.gate){door.add(X,-F,p,0,q);o.bill')
    f=sub(f,'static void eastern(int x,int f,int distance,int right){','static void eastern(int x,int f,int distance,int right,int q,A p){')
    f=sub(f,'if(right+o.bx>=o.gate)o.bill','if(right+o.bx>=o.gate)door.add(x+o.bx+distance,-f-o.by,p,2,q); if(right+o.bx>=o.gate)o.bill')
    f=sub(f,'; if(right+o.bx>=o.gate)o.bill',';\n    if(right+o.bx>=o.gate)o.bill')
    f=sub(f,'static bool hit(int stage,int key,A){','static bool hit(int stage,int key,A p){')
    f=sub(f,'o.slab(y,stage!=0);','brick.add(x,-y,p,stage,key/N);o.slab(y,stage!=0);')
    f=sub(f,'if(stage==1&&!o.pre)','door.add(x,-y,p,stage,key/N);if(stage==1&&!o.pre)')
    f=sub(f,'g.advance();','''brick=East{};door=East{};
        g.advance();
        if(brick.n||door.n){cout<<o.read;brick.print();door.print();cout<<endl;}''')
    return f
def kernel():
    t=s.code()
    t=sub(t,'margin(int x,int f)','margin(int x,int f,int q,A p)')
    t=sub(t,'margin(x,f)','margin(x,f,q,p)')
    t=sub(t,'distance,int right);','distance,int right,int q,A p);')
    t=sub(t,'eastern(x,f,east/1000,r);','eastern(x,f,east/1000,r,q,p);')
    return t
def comp(d,T,H,r='6'):
    b=d/'grid';cpp=d/'price.cpp';inc=d/'t.inc'
    b.write_bytes(s.board(r).encode());cpp.write_bytes(H.encode());inc.write_bytes(T.encode())
    wsl('g++','-std=c++20','-O3','-msse4.1','-Wall','-Werror','-Wextra',cpp,'-o',d/'test',capture=False,timeout=60)
    return d/'test',b
def trial(a,k,n):
    h=time.monotonic()
    rows=[list(map(int,x.split()))for x in wsl(*a,k,str(n),'1',timeout=540).splitlines()]
    v=[t for t in rows if len(t)==21]
    print(k,round(time.monotonic()-h,1),len(v),'activity',rows[-1][9:12],flush=True)
    return v
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=HERE) as f:
        a=comp(Path(f),kernel(),patch())
        k=sys.argv[1];n=int(sys.argv[2])
        v=trial(a,k,n)
        (HERE/('initial-'+k+'.json')).write_text(json.dumps(v))
        for t in v:print(*t)
~~~~~~

<a id="src-stream-py"></a>
## stream.py

[回到本节](README.md)

~~~~~~python
"""Cold 6b calendar from the new (non-independent) 6+6a envelope."""
from tunnel import *
import harbor
from struct import unpack_from
def date(blob,read):
    n,=unpack_from('<i',blob,read)
    need(0<=n<500000 and read+4+52*n<=len(blob),'short input')
    return read+4+52*n
def parcel(F):
    blob=(HERE/'pass-93-201.dat').read_bytes()
    pos=0
    parts=[]
    for t in range(82,202):
        j=date(blob,pos)
        if t<=F or t<F+77:need(j-pos==4,'early')
        if F<t<=F+104:parts.append(blob[pos:j])
        pos=j
    need(pos==len(blob) and len(parts)==104,'calendar')
    return b''.join(parts)
def stream(F,write):
    with tempfile.TemporaryDirectory(dir=HERE)as x:
        d=Path(x);t,g,srcs=harbor.compileH(d)
        f=d/'input';f.write_bytes(parcel(F))
        start=time.monotonic()
        try:raw=wsl(t,g,f,'chron','149',timeout=540)
        except subprocess.CalledProcessError as err:
            print(err.stdout[-350:],err.stderr[:400]);raise
        rows=[list(map(int,l.split()))for l in raw.splitlines()]
        v=dict(src=srcs,F=F,door=sh(f),rows=rows)
        archive('stream-'+str(F),v,write)
        print(F,round(time.monotonic()-start,1),'last',rows[-1])
        for r in rows:
            if r[0]in r[1:9]or r[3]:print(*r)
        return v
if __name__=='__main__':stream(int(sys.argv[1]),'--write'in sys.argv)
~~~~~~

<a id="src-test-cpp"></a>
## test.cpp

[回到本节](README.md)

~~~~~~cpp
void beginDay(istream& in,Game&g){
    int k=0;in.read((char*)&k,4);require(in.good()&&k>=0&&k<400000,"count");
    for(int j=0;j<k;j++){
        int key;A p;
        in.read((char*)&key,4);in.read((char*)&p,sizeof(A));require(bool(in),"truncated");
        int x=1620+key/(256*200),h=1100+key/256%200,q=key%256/3;
        require(h>=1123&&h<1300&&x<=1690&&q<=78&&(!flat(q)||p.leg==key%256%3),"code");
        if(h<=1197)crossing(g,x,h,q,p);
    }
}
int main(int argc,char**av){
    require(argc==8,"grid cutoff horizon upper wall open broken");
    ifstream fi(av[1]);Map m;m.read(fi);require(m.room==7,"room");
    o.fee=atoi(av[2]);int cap=atoi(av[3]),start=atoi(av[4]);
    ifstream a(av[5],ios::binary),b(av[6],ios::binary),c(av[7],ios::binary);
    auto make=[&](){
        auto z=make_unique<Game>(m,150,32);
        z->start.exact=z->prepared.exact=z->swept.exact=true;
        z->prepared.stage=1;z->swept.stage=2;
        return z;};
    auto pre=make(),now=make();
    fill(*pre,'f');
    cout<<o.fee<<' '<<cap<<' '<<o.seeds<<' '<<pre->start.list.size()<<endl;
    for(int i=1;i<=cap;i++){
        o.read=i;o.real=true;o.x=o.low=o.u=o.w=o.closed=o.earliestWest=0;
        if(i>start){now->tick=i-1;now->advance();}
        if(i<o.fee){
            beginDay(a,*now);beginDay(b,*now);
            if(i>74)beginDay(c,*now);
        }
        require(!o.east,"east");
        size_t count=now->start.list.size(),top=0,newest=0;
        int near=0,down=0,maybe=0,maxR=0,maxL=0,span=0;
        if(i>=o.fee){
            o.real=false;
            if(i>o.fee)pre->advance();
            auto& T=now->start;
            for(int n:T.list){
                int code=unpack(n/N),x=1616+n%W,h=1248-(n/W)%Y;
                A u=T.m[n];bool good=u.le(pre->start.m[n]);
                if(!good){
                    maybe+=code<2;
                    span=max(span,int(max(u.sr,u.sl)));
                    down=max(down,2000-h);near=max(x,near);maxR=max(maxR,int(u.r));maxL=max(maxL,int(u.l));
                    T.list[top++]=n;
                }else{
                    T.m[n]={};T.queued[n]=0;
                }
            }
            T.list.resize(top);
            newest=pre->start.list.size();
        }
        if(count||i>=o.fee)
            cout<<i<<' '<<count<<' '<<o.x<<' '<<2000-o.low<<' '<<o.u<<' '<<o.w<<' '<<o.earliestWest<<' '<<o.closed<<' '<<newest<<' '<<top<<' '<<near<<' '<<2000-down<<' '<<maybe<<' '<<maxR<<' '<<maxL<<' '<<span<<endl;
        if(i>=o.fee&&top==0)break;
    }
    cout<<"0 "<<o.first<<' '<<o.firstA<<' '<<o.firstD<<' '<<o.entrants<<' '<<o.high<<endl;
}
~~~~~~

<a id="src-tunnel-py"></a>
## tunnel.py

[回到本节](README.md)

~~~~~~python
"""Transfer the first low approach all the way to the native 6b gate.
Use Tidelock's encoding, but do not seed the 6a descent with independent maxima."""
from mirror import *
def body():
    v=tide.words('duct.cpp')
    v=sub(v,'size_t seeds=0;', '''int fee=0,firstK=0,firstA=0,firstEast=0,west=0,westHigh=0,topLow=0;
    long long entrants=0;
    size_t seeds=0;''')
    v=sub(v,'static bool margin(int x,int f){return x+o.bx<1699&&f+o.by<=-1124;}','''static bool margin(int x,int f){return o.read>=o.fee&&x+o.bx<1699&&f+o.by<=-1124;}
static void western(int x,int f,int steps){
    if(o.read<=o.fee&&x-steps<LO){
        o.west=max(o.west,steps+LO-x);
        o.westHigh=max(o.westHigh,1248-f);
    }
}''')
    v=sub(v,'    if(!stage&&x>=1699&&!o.first)o.first=o.read;', '''    if(!stage&&x>=1699&&!o.first)o.first=o.read;
    if(!stage&&y>=-1123&&!o.firstK)o.firstK=o.read;
    if(!stage&&y>=-1080&&!o.firstA)o.firstA=o.read;
    if(!stage&&o.read<o.fee)o.topLow=max(o.topLow,x);''')
    v=sub(v,'if(y<=-1243)o.late++;','if(y<=-1243&&o.read>=o.fee)o.late++;')
    return v
def program():
    common=word('test.cpp').split('int main')[0]
    main=tide.words('deliver.cpp')
    main=sub(main,'argc==4','argc==8')
    main=sub(main,'n<=115','n<=235')
    main=sub(main,"    fill(g,'f');",'''    o.fee=atoi(argv[4]);
    ifstream a(argv[5],ios::binary),b(argv[6],ios::binary),c(argv[7],ios::binary);
    g.tick=81;''')
    main=sub(main,'o.start(g.tick+1);g.advance();','''o.start(g.tick+1);
        o.west=o.westHigh=0;
        g.advance();
        if(o.read<o.fee){
            beginDay(a,g);beginDay(b,g);beginDay(c,g);
        }''')
    main=sub(main,"    while(g.tick<n){",'''    // consume the early empty dates of each physical price file.
    for(int day=1;day<=81;day++){
        beginDay(a,g);beginDay(b,g);if(day>74)beginDay(c,g);
        require(!o.entrants,"first exposure");
    }
    while(g.tick<n){''')
    main=sub(main,'g.start.arc<<endl;',"""g.start.arc<<' '<<o.firstK<<' '<<o.firstA<<' '<<o.topLow<<' '<<o.west<<' '<<o.westHigh<<' '<<o.entrants<<endl;""")
    return body()+crossing()+common+main
def core():
    v=src()
    # A falling dash can only slide off a slat when the destination
    # has no support. This refinement applies to the spike ledge only.
    v=sub(v,'                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);',
        '''for(int j=max(LO,x-4);j<=min(HI,x+4);j++)
                        if(y+m.by!=-1079||j+m.bx<=1660)rise(j,y,q,v);''')
    return v
def compile_full(d):return tide.build(d,core(),tide.landscape(),program())
def table(cost,days,write):
    edges=[HERE/(n+'.dat')for n in ['I-solid','I-open','B']]
    with tempfile.TemporaryDirectory(dir=HERE)as x:
        d=Path(x);t,g,srcs=compile_full(d)
        f=d/'z'
        start=time.monotonic()
        try:raw=wsl(t,g,str(days),f,str(cost),*edges,timeout=560)
        except subprocess.CalledProcessError as err:
            print(err.stdout[-350:],err.stderr[:400]);raise
        h,*r=[list(map(int,l.split()))for l in raw.splitlines()]
        name='pass-'+str(cost)+'-'+str(days)
        q=dict(src=srcs,cost=cost,days=days,header=h,rows=r,trace=sh(f),size=f.stat().st_size)
        if write:(HERE/(name+'.dat')).write_bytes(f.read_bytes())
        archive(name,q,write)
        print('cost',cost,days,round(time.monotonic()-start),f.stat().st_size,flush=True)
        for row in r:
            if row[0]<=cost or row[1]and row[0]-next(a[0]for a in r if a[1])<=6:print(*row)
        print('end',r[-1])
        return q
if __name__=='__main__':table(int(sys.argv[1]),int(sys.argv[2]),'--write'in sys.argv)
~~~~~~

<a id="src-verify-elbow-py"></a>
## verify_elbow.py

[回到本节](README.md)

~~~~~~python
"""Offline checker. Rebuild stages separately; no game session required."""
from audit import *
import re,subprocess,argparse
def kernel():
    f=HERE/'Elbow.lean'
    names=re.findall('^theorem (\\w+)',f.read_text(encoding='utf8'),re.M)
    p=subprocess.run([vk.kernel8.LEAN,'-DwarningAsError=true','-j3',f],capture_output=True,
        encoding='utf8',timeout=120,check=True)
    lines=p.stdout.strip().splitlines()
    need(len(names)==len(lines)==10 and not p.stderr,'claims')
    for k,line in zip(names,lines,strict=True):
        need(line in ["'Elbow."+k+"' "+s for s in
             ['does not depend on any axioms','depends on axioms: [propext, Quot.sound]']],k)
    return lines
def check(progress=True):
    parent=frozen()
    geom=geometry();src=sources();logic=kernel()
    walk=chronological();coldrun=cold();pr=ledger()
    if progress:print('table days',walk['pass-93-201']['first'],'charged',pr['direct'],pr['bypass'],pr['deep'],flush=True)
    delta=absorption();audit=screen()
    files='''mouth.py carry6.py east.cpp base.cpp base-pre.cpp mirror.py test.cpp tunnel.py
              stream.py compare.py absorb.cpp absorb.py checks.py charge_elbow.py audit.py
              verify_elbow.py Elbow.lean I-solid.json I-open.json B.json pass-93-201.json
              stream-92.json stream-93.json absorb-92-104-128.json absorb-92-104.json absorb-93-104-93.json'''.split()
    traces={k:sh(HERE/k)for k in files}
    need(len(traces)==len(files),'dependencies')
    if progress:print('rolling',delta['checks'],'audit',audit['gaps'],'ceilings',audit['ceilings'],flush=True)
    return dict(parents=parent,files=traces,sources=src,geography=geom,logic=logic,gate=walk,
             cold=coldrun,delta=delta,audit=audit,**pr,liveGameAdvanced=False)
def regen(k):
    def shell(path,args,t):
        subprocess.run([sys.executable,'-u',str(path),*args],check=True,timeout=t)
    if k=='parent':shell(P/'keel8/verify_keel.py',[],400)
    elif k=='six':shell(HERE/'carry6.py',['I-solid:96','I-open:96','B:22','A-open:96'],510)
    elif k=='transfer':ab.table(93,201,False)
    elif k=='river':ab.stream(92,False)
    elif k=='counter':ab.stream(93,False)
    elif k=='delta':
        for F,days in [(92,128),(93,93)]:
            v=ab.part(F,days,104)
            need(v==local('absorb-%d-104-%d'%(F,days)),'differential replay')
    else:raise ValueError(k)
def main():
    opt=argparse.ArgumentParser()
    opt.add_argument('--write',action='store_true')
    opt.add_argument('--redo',choices=['parent','six','transfer','river','counter','delta'])
    args=opt.parse_args()
    if args.redo:regen(args.redo)
    v=check()
    result=HERE/'certificate.json'
    b=(json.dumps(v,indent=1,ensure_ascii=False)+'\n').encode()
    if args.write:result.write_bytes(b)
    need(result.read_bytes()==b,'changed evidence')
    print('verified',v['bill']['lower'],v['bill']['west'],len(v['logic']),sh(result))
if __name__=='__main__':main()
~~~~~~
