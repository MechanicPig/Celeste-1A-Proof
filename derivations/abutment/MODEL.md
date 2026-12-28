# abutment · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Abutment.lean](Abutment.lean)

- [charts.py](#src-charts-py)
- [check_abutment.py](#src-check-abutment-py)
- [front.cpp](#src-front-cpp)
- [frontier.py](#src-frontier-py)
- [invert4.py](#src-invert4-py)
- [loans.py](#src-loans-py)
- [probes.py](#src-probes-py)
- [sockets.py](#src-sockets-py)
- [throat.py](#src-throat-py)
- [walkway.py](#src-walkway-py)

<a id="src-charts-py"></a>
## charts.py

[回到本节](README.md)

~~~~~~python
"""Price the part above a frozen (time, east-gate) interface.
No example films in this module. Milli-pixels of the rising potential."""
from throat import *
from functools import lru_cache
d4=cert('baton')['rails']['phases']['8'][1]
lo,hi=cert('baton')['rails']['phases']['80']
def phase_table(k,n,gap=13,fee=8):
    # First possible body near the car = k. Last direct touch = j.
    # At that touch even grant the old delay AND as much as 13
    # mover updates' total pursuit. Phase 27 may round either way.
    table=[]
    for j in range(k,n+1):
        for i in range(min(30,max(0,j-k-fee))+1):
            # If i=0 the device cannot have left vertical lift.
            # Limit future collection ALSO by the activation date.
            bound=min(30,max(0,j+12-k-fee))
            opts=[]
            for s in range(max(0,i-2),i+1):
                end=min(30,bound,s+gap)
                opts.append((hi[end]-lo[s],s,end))
            plus,s,end=max(opts)
            table.append([j,i,766+hi[i],plus,s,end])
    return table
~~~~~~

<a id="src-check-abutment-py"></a>
## check_abutment.py

[回到本节](README.md)

~~~~~~python
"""Check every analytic price and recorded dense layer. Invoke
frontier.py separately to execute the large dynamic programs again."""
from throat import *
import sockets,frontier,probes,walkway,invert4,loans,sealclock
import argparse,copy,hashlib
def links():
    for n,T0 in [('baton',T),('sieve',S)]:
        g=cert(n)
        need(all(sh(T0/k)==h for k,h in g['code' if n=='baton'else'files'].items()),'changed '+n)
        need(all(sh(P/k/'certificate.json')==v for k,v in g['parents'].items()),'changed parent '+n)
    return {k:sh(P/k/'certificate.json')for k in 'baton sieve isthmus portico viaduct landmarks'.split()}
def lean():
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    p=subprocess.run([exe,'-DwarningAsError=true',B/'Abutment.lean'],text=True,capture_output=True,timeout=75)
    labels='curve rest prices dry dryCold preSpring preSpringCold firstSeven noHotWB earlySpring launch last never bonusLe preserves joins entry finish'.split()
    lines=p.stdout.splitlines()
    need(not p.returncode and not p.stderr and len(lines)==len(labels)and
         'sorryAx'not in p.stdout and 'ofReduceBool'not in p.stdout and
         all("'Abutment."+n+"'"in a for n,a in zip(labels,lines)),('lean',p.stderr,lines[:5]))
    return lines
def four(lanes):
    rows=lanes['4A']['cost']['rows'];west=lanes['4W']['cost']['rows']
    need(min(q[-1]for q in rows+west)==49 and rows[0][:2]==[22,442344],'4 price')
    tight=[invert4.verify(t[1])for t in (rows[0],west[0],rows[1])]
    # Treat the gate as already active at the instant of the intercept
    # if high enough. No dependence on the actual rider date.
    loose=walkway.fast(442344,loose=True)
    need(len(loose['height'])-1<27,'charging calendar inactive')
    return dict(inverse=tight,loose=loose,body=min(lanes[k]['cost']['bound'] for k in ('4A','4W')))
def phase_edges(k,n):
    # Check again using wall time last-contact prices. The local loan
    # can expire earlier than the globally available phase.
    t=loans.phase_table(k,n)
    need(len(t)==sum(1+min(30,max(0,j-20))for j in range(12,n+1)),'missing phase')
    weak=[]
    for j,i,b,d,s,end in t:
        lag=min(1,max(0,j-i-20))
        need(b==766+loans.hi[i] and s<=i<=s+2 and 0<=i<=end<=min(30,j-8,s+13),'phase')
        u=b+d
        if i==0:need(u<=720+4*j,'cold slope')
        else:
            need(j>=20+i+lag and u<=min(855,700+4*j,679+5*j),'charged slope')
            for r in range(max(0,i-2),i+1):
                a=b-loans.lo[r]
                short=a+loans.hi[min(30,r+13,i+7)]
                need(i>=23 or short+35<886,'old hot spring')
                need(a+loans.hi[min(30,r+13,j-8)]<=u,'double spend')
                if a+loans.hi[min(30,r+13)]>780+4*i:weak.append([j,i,r])
    need([21,1,1] in weak and [22,2,2] in weak,'missed loss of phase cap')
    return dict(deposits=len(t),withoutGlobal=weak[:2],
        hot4=max(b+d-4*j for j,i,b,d,*_ in t if i),
        hot5=max(b+d-5*j for j,i,b,d,*_ in t if i),
        cold4=max(b+d-4*j for j,i,b,d,*_ in t if not i))
def five(lanes):
    k=min(lanes[q]['cost'][0]for q in ('5A','5W'))
    arm=min(lanes[q]['cost'][0]for q in ('padA','padW'))
    need((k,arm)==(12,13),'5 price')
    # Activation can cost the same update as first touching the pad;
    # then there are 6 countdown calls and one separate null yield.
    need(arm+waits(.1)+1==20 and 71-arm<30+waits(.5)+waits(.1),'stroke bound')
    need(arm+7-k==8 and waits(.2)+1==13,'delay')
    old=loans.charge(k,71);allow=loans.charge(k,72)
    need(old['ceiling'][0]==1018021<1019000<=allow['ceiling'][0],'terminal')
    cases=loans.prices(k,71)
    h=hashlib.sha256(repr(cases).encode()).hexdigest()
    more=[loans.charge(k,71,**q)['ceiling'] for q in [dict(old=8),dict(extra=14),dict(delay=7)]]
    need(all(a[0]>=1019000 for a in more),'mutant still certified')
    need(loans.cold(11)==778000 and loans.cold(39)<886000 and
        loans.quota(31,0)==112028,'cold audit')
    need(all(loans.quota(t,0)<=loans.quota(t+1,0)for t in range(71)),'bad quota')
    return dict(body=72,lastCase=old,firstOpen=allow,edges=phase_edges(k,71),credit30=more,
          digest=h,quota=[loans.quota(n,0)for n in range(61)])
def combine(fourth,fifth):
    old=cert('baton')['bill']['firstSix'];c=cert('isthmus')['bill']['start']
    need([c[i]for i in (0,1,2,4)]==[95,104,98,94] and old[3][3:5]==[91,111] and
         old[5][3:5]==[117,120],'earlier ledger')
    for i,k in [(3,fourth),(5,fifth)]:
        c[i]=min(k['body']+40,*old[i][3:5])
    first=sum(c)
    l=cert('sieve');p=cert('portico')['fees']
    middle=cert('viaduct')['ledger']['mid']
    prices=[first+middle+p[v] for v in ('from9','from9West')]
    right,left=[min(l['bill'][k])for k in ('afterE','afterW')]
    western=prices[1]+left;total=min(prices[0]+right,western)
    need([first,middle,prices,right,left,total,western]==[592,556,[1290,1294],447,568,1737,1862],'sum')
    # Sieve used the old, weaker entry bills for its numeric guards.
    # They remain valid; no new lower bound is used to enable itself.
    m=western-1
    need(m<=l['windows']['uniform'],'ordinary coverage')
    extra=[sealclock.peak(900,j)for j in (prices[1]-1-15*37+20,m-24*37+20)]
    need(all(row[-1]>0 for row in extra),'tape guard')
    formal=ROOT/'fork1/race_resume/result.json'
    f=read(formal)
    need(sh(formal)==l['bill']['formal'] and
       [f[k]for k in ('slot','side','valid','completed','recorded_from_start','paid_game_ticks','native_ticks_100ns')]==
       [14,'A',True,True,True,2887,490790000],'official upper')
    return dict(prices=c,to6=first,to9=first+middle,toFork=prices,after=[right,left],
        lower=total,west=western,ms=total*17,westMs=western*17,guard=extra,
        priorWindow=l['windows']['uniform'],official=sh(formal),upper=2887,remaining=2887-total,provedOptimal=False)
def traps(r,at,F,lanes,summary):
    out=[]
    def fail(name,fn,why):
        try:fn()
        except ValueError as e:need(why in str(e),('different rejection',e))
        else:raise ValueError('unnoticed mutation: '+name)
        out.append(name)
    fail('open lip',lambda:sockets.shell(r,at,F-{(135,-92)}),'missing lip')
    fail('missing west plate wall',lambda:sockets.shell(r,at,F-{(130,-94)}),'shaft wall')
    fail('cover moving box',lambda:sockets.shell(r,at,F|{(109,-60)}),'squish 4')
    fail('expose west clamp',lambda:sockets.shell(r,at,F-{(128,-100)}),'open 5')
    changed=copy.deepcopy(lanes['4A']);changed['dense']['rows'][21][3]+=1000
    fail('wrong intercept height',lambda:frontier.compare(*frontier.jobs['4A'],changed),'closure mismatch')
    q=copy.deepcopy(lanes['padW'])
    for s in ('dense','delta'):q[s]['rows'][-2][3]=1
    fail('premature zip',lambda:frontier.compare(*frontier.jobs['padW'],q),'arrival')
    fail('repeat old clock',lambda:combine(dict(body=35),summary),'sum')
    return out
def audit():
    pr=links();_,r,at,F=atlas()
    k=lean();shell=sockets.shell(r,at,F);physics=sockets.speeds()
    with tempfile.TemporaryDirectory(dir=B)as d:
        directory=Path(d);art=build(directory)
        lanes={key:frontier.result(art,key)for key in frontier.jobs}
        ctrl=probes.proof(directory,art)
        # Forbid eliminating the attack/store distinction without
        # re-pricing its much earlier travel option.
        mixed=front(art,5,13,11)
        need(next(z[0]for z in mixed['rows']if z[3])<12,'old union')
    a=four(lanes);b=five(lanes);bill=combine(a,b)
    neg=traps(r,at,F,lanes,b)
    files=sorted([q.name for q in B.iterdir()if q.suffix in ('.py','.cpp','.lean','.json')and q.name!='certificate.json'])
    return dict(files={f:sh(B/f)for f in files},parents=pr,logic=k,seals=shell,physical=physics,
                opening={q:v['cost']for q,v in lanes.items()},four=a,five=b,bill=bill,positive=ctrl,
                negative=neg,overcredit=mixed,advancedGame=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    d=audit();obj=json.dumps(d,indent=1,ensure_ascii=False)+'\n'
    f=B/'certificate.json'
    if p.parse_args().write:f.write_bytes(obj.encode())
    need(read(f)==json.loads(obj),'different evidence')
    print(d['bill'],len(d['logic']),len(d['negative']),d['positive']['tested'])
~~~~~~

<a id="src-front-cpp"></a>
## front.cpp

[回到本节](README.md)

~~~~~~cpp
// Earliest physical access to a column, plus an upper potential at
// each price. All velocities and restoration registers are envelopes.
#include "kernel.inc"
struct Price{
    int gate,base,yGate=0,after=0,pre=0,largest=0,mx=0,up=0;
    unsigned long long n=0;
    void cut(int s,int f,A a){
        // Cover H=-F-2 min(rY,0); once at most 1 pixel on entry.
        int h=1000*(-f-base)+max(0,2*int(a.cred)-1000);
        (s?pre:after)=max(s?pre:after,h);n++;
        up=max(up,h);
    }
} meter;
static bool hit(int stage,int key,A p){
    if(!meter.gate)return false;
    int x=key%W,f=(key/W)%Y;
    meter.mx=max(meter.mx,x);
    if(x<meter.gate||f+meter.base>meter.yGate)return false;
    meter.cut(stage,f,p);return true;
}
static uint64_t hashAll(Game& g){
    uint64_t h=730149;
    for(auto t:{&g.start,&g.prepared,&g.swept}){
        for(int i=0;i<(int)t->m.size();i++)if(t->m[i].clk){
            h=(h^i)*0x100000001b3ull;
            for(auto b:bit_cast<array<uint64_t,4>>(t->m[i]))h=(h^b)*0x100000001b3ull;
        }
    }
    return h;
}
int main(int argc,char**argv){
    require(argc==6 || argc==7,"front grid room family deadline dense [probes]");
    ifstream in(argv[1]);Map left,right;left.read(in);right.read(in);
    int room=atoi(argv[2]),family=atoi(argv[3]),n=atoi(argv[4]),dense=atoi(argv[5]);
    bool pad=family>=20;if(pad)family-=10;
    bool box=family>=10;if(box)family-=10;
    require((room==4||room==5)&&family>=0&&family<=7,"case");
    auto m=room==4?left:right;
    // In room 5 the mover is initially embedded end-to-end between
    // the two lips. Until the *first* rider it is a stationary Solid.
    if(pad){
        require(room==5,"pad");
        for(int yy=0;yy<16;yy+=8)
            for(int xx=0;xx<32;xx+=8)
                m.tiles[(-760+yy-m.by+24)/8][(1128+xx-m.bx+24)/8]='1';
    }
    // room=1 selects no lower-left clip; bottom handled in the cover.
    auto proc=make_unique<Game>(m,n,32+(dense?16:0));
    Game& g=*proc;
    g.prepared.stage=1;g.swept.stage=2;
    if(argc==7){ ifstream rows(argv[6]);g.probes(rows);return 0; }
    meter.gate=m.gx;meter.base=m.by;
    if(box){
        if(room==4)meter.yGate=-440;
        else meter.gate+=2;
    }
    if(pad)meter.gate=1124-m.bx;
    A x{};x.rx=x.lx=x.cred=500;x.clk=1;
    if(family==0||family==3)x.attack=18; // A
    if(family==3){x.saveR(INF);x.saveL(INF);} // deliberately unrestricted
    if(family==1||family==4||family==6||family==7){
        // W after five closed-shaft movements. Allow 390+4*40
        // before the mark, even on a fresh horizontal source.
        g.tick=5;x.clk=6;x.cred=x.rx=x.lx=1000;
        x.r=x.l=family==1?289:661;
        x.saveR(661);x.saveL(661);
        if(family>=6){
            int c=family==6?301:337;
            x.clearWall();x.r=x.l=family==6?253:289;x.saveR(c);x.saveL(c);
        }
        for(int i=m.left;i<=m.right;i++)
            for(int f=m.foot-12;f<=m.foot;f++)
                if(!g.at(i,f).inside){
                    g.start.add(adr(i,f,1),x);
                    // Airborne wall jumps in the first five reads
                    // can still have the negative-velocity lock.
                    for(int q=36;q<=44;q+=2)g.start.add(adr(i,f,q),x);
                }
    }else if(family==2){
        x.clk=12;g.start.add(adr(m.sx,m.sy,1),x);
    }else{
        for(int i=m.left;i<=m.right;i++){
            A a=x;
            if(family==5){if(i>=m.right-6)a.saveR(INF);if(i<=m.left+6)a.saveL(INF);}
            g.start.add(adr(i,m.foot,1),a);
        }
    }
    vector<array<int,5>> events;
    while(g.tick<n){
        g.advance();
        require(!g.won,"unexpected roof before abutment");
        // Cumulative closure through tick t. Potential through a
        // horizontal intercept grants one entire final vertical rise.
        int high=max(meter.after,meter.pre?meter.pre+4001:0);
        events.push_back({g.tick,meter.after,meter.pre,high,meter.mx+m.bx});
    }
    cout<<room<<' '<<family+(box?10:0)+(pad?10:0)<<' '<<n<<' '<<dense<<' '<<g.rows<<' '<<meter.n<<' '<<hashAll(g)<<'\n';
    for(auto a:events)cout<<a[0]<<' '<<a[1]<<' '<<a[2]<<' '<<a[3]<<' '<<a[4]<<'\n';
}
~~~~~~

<a id="src-frontier-py"></a>
## frontier.py

[回到本节](README.md)

~~~~~~python
"""Rebuild each new case from the original maps; also run full scans
of all old cells. Old rejections of a different room are not imported."""
from throat import *
import argparse,time
from walkway import fee
# Room, family, end date. 10 means boxed aperture & old attack,
# 17 means boxed aperture after five steps of W. Both are necessary.
jobs={'4A':(4,10,48),'4W':(4,17,48),'5A':(5,10,12),'5W':(5,17,12),
      'padA':(5,20,13),'padW':(5,27,13)}
def compare(room,tag,t,z):
    i=z['dense'];j=z['delta']
    need(i['head'][:4]==[room,tag,t,1] and j['head'][:4]==[room,tag,t,0],'job identity')
    need([p[0]for p in i['rows']]==list(range(1 if tag%10==0 else 6,t+1)),'incomplete dates')
    # All maxima including front side physical extent must agree.
    need(i['rows']==j['rows']and i['head'][-1]==j['head'][-1]and i['head'][4]>j['head'][4],'closure mismatch')
    rows=i['rows'];reach=next(x for x in rows if x[3])
    need(reach[0]==({(4,10):22,(4,17):23}.get((room,tag),12 if tag<20 else 13)),'arrival')
    if room==5:return [reach[0],reach[3]]
    prices=fee(rows)
    bound=min(a[-1]for a in prices)
    need(bound==(49 if tag==10 else 50) and all(a[-4]<547000<=a[-3]for a in prices),'tail')
    # A price >49 on W only certifies >=49 when the cut is later.
    return dict(rows=prices,earliestGate=reach[0],bound=min(t+1,bound))
def execute(art,key):
    job=jobs[key]
    z=dict(delta=front(art,*job),dense=front(art,*job,1),sources=art[2])
    z['cost']=compare(*job,z)
    return z
def result(f,key,z=None):
    p=B/('lane-'+key+'.json')
    v=read(p)
    need(v['sources']==f[2]and compare(*jobs[key],v)==v['cost'],'case differs')
    if z is not None:need(z==v,'run does not reproduce')
    return v
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true');p.add_argument('names',nargs='*')
    a=p.parse_args()
    with tempfile.TemporaryDirectory(dir=B)as d:
        art=build(Path(d))
        for k in a.names or jobs:
            t=time.monotonic()
            print('running',k,flush=True)
            z=execute(art,k)
            if a.write:(B/('lane-'+k+'.json')).write_bytes((json.dumps(z,indent=1)+'\n').encode())
            result(art,k,z)
            print(k,z['cost']['bound']if k[0]=='4' else z['cost'],z['dense']['head'][4:],
                  round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':main()
~~~~~~

<a id="src-invert4-py"></a>
## invert4.py

[回到本节](README.md)

~~~~~~python
"""Check the closest deadlines of 4 in reverse: how much entry
height must be available, given the optimistic activation clock?"""
from throat import *
from walkway import d4,drift,fast
def unsnap(y,on):
    if y>481000:return y
    return min(y,max(461000,y-1000),max(474000,y-6000)if on else y)
def bounds(n,k):
    def edge(t):return min(30,max(0,t-k-6))
    q={}
    edges=0
    for t in range(n,-1,-1):
        s={}
        for j in range(edge(t)+1):
            for w in range(13):
                for age in range(12):
                    y=547000
                    if t<n:
                        for i in range(j,min(edge(t+1),j+2)+1):
                            v=3201 if i else 3000
                            a=4001 if age<10 else v
                            ad=min(age+1,11)
                            z=q[i,max(0,w-1),ad]-a
                            b=unsnap(z,True)
                            add=q[i,12,ad]-2001
                            if add<=473000+1000*d4[i]:b=min(b,add)
                            if age==11:b=min(b,unsnap(q[i,max(0,w-1),0],False))
                            d=(d4[i]-d4[j])*1000
                            s0=b-(d if w else 0)
                            if s0<=474000+1000*d4[i]:s0-=d
                            y=min(y,s0);edges+=1
                    s[j,w,age]=y
        q=s
    return [min(q[0,0,i] for i in range(12)),edges]
def verify(h):
    # Deadlines selected by the proximity cut, not by the successful movie.
    z=fast(h);n=len(z['height'])-1;k=z['arm']
    lower,upper=bounds(n-1,k),bounds(n,k)
    need(lower[0]>h>=upper[0],'reverse clock')
    return dict(optimisticAt=h,earliest=n,arm=k,old=lower,new=upper,levels=z)
~~~~~~

<a id="src-loans-py"></a>
## loans.py

[回到本节](README.md)

~~~~~~python
"""Vertical payment after the last moving contact in 5.
Use physical trigger dates, not a preferred boost sequence."""
from charts import *
@lru_cache(None)
def quota(t,initial=10):
    # At most ten directed moves per F0. After a spring there is
    # no remaining fast pulse. Requests pay zero, not a regular step.
    def value(k):
        f=min(t-k,initial+10*k)
        return 4001*f+3170*(t-k-f)
    return max(value(k)for k in range(t+1))
def motion(t,hot):
    p=min(30,t) if hot else 0
    # Even allow unlimited fresh fast moves after the hot period.
    return p*5000+(t-p)*4001
def cold(t):
    h=741000
    for _ in range(min(t,11)):h=max(h,min(h+1000,754000))+3000
    return h+quota(max(0,t-11),0)
def prices(k,n,old=7,extra=13,delay=8):
    # Each case: initial height, last contact j, phase i, cannot
    # start earlier than k; old pointer read at s. Noncontact cases
    # are represented by j=1, i<0 and have an exact low-shaft cut.
    log=[]
    def offer(j,i,base,post,high,early,held):
        t=n-j+1
        options=[]
        for r in range(1,t+1):
            # height needed by PlayerCollider, before SuperBounce
            if early(r)<886000:continue
            served=j+r-1
            if r<=old and i>0:peak=high+17000
            else:
                # Simultaneous direct height, pursuit and the 17-pixel
                # spring credit. Never add a second copy of the pursuit.
                credit=(base+post)*1000+motion(r,i>0)+17000
                if r>=13 or i<0:credit=min(credit,903000)
                # An ordinary jump with residual lift can still carry
                # -235. Do not place it in the capped slow class.
                tail=n-served
                peak=credit+(4001*tail if i>0 and r<=10 else quota(tail,0))
            options.append([peak,served,r])
        sp=max(options,default=[0,0,0])
        log.append([max(high,sp[0]),j,i,base,post,held,high,*sp])
    offer(1,-1,741,0,cold(n),cold,-1)
    for j,i,b,d,s,end in phase_table(k,n,extra,delay):
        def can(r):
            # In r reads from j through j+r-1, phase increases at
            # most r (possible switch from post- to pre-Player order).
            top=min(30,i+r,max(0,j+min(12,r-1)-k-delay))
            a=max(hi[min(top,p+extra)]-lo[p] for p in range(max(0,i-2),i+1))
            return (b+a)*1000+motion(r,i>0)
        # If the spring was earlier than j and never used later,
        # its current movement and latent speed are below this box.
        offer(j,i,b,d,(b+d)*1000+motion(n-j+1,i>0),can,s)
    return log
def charge(k,n,**kw):
    log=prices(k,n,**kw)
    return dict(day=n,ceiling=max(log),free=max(log,key=lambda u:u[6]),
          spring=max(log,key=lambda u:u[7]),rows=len(log))
~~~~~~

<a id="src-probes-py"></a>
## probes.py

[回到本节](README.md)

~~~~~~python
"""Positive controls for the pre-mover abstraction. These never change
a simulator state; every prefix requested starts at the chapter root."""
from throat import *
sys.path.insert(0,str(T))
import batonfilms as p
import tracks,hashlib,collections
g=tracks.film
def query(s):return dict(inputs=s,time=True,player=True,stop_on_room=False,rows='last')
def prefixes():
    a,b=g.ROW[2],g.ROW[4]
    a0=g.sim.compress(g.sim.expand(a)[:-3])+['3,L,G,J']
    b0=b[:-5]+['1,L,G,J','10,L,G,K']
    return {'4A':g.join(g.ROW[:3],enter_after_last=True),
            '4W':g.join(g.ROW[:2],enter_after_last=True)+a0+['40'],
            '5A':g.join(g.ROW[:5],enter_after_last=True),
            '5W':g.join(g.ROW[:4],enter_after_last=True)+b0+['40']}
def query_sets():
    for n,s in prefixes().items():
        j=3 if n[0]=='4' else 5
        for variant,u in enumerate([g.ROW[j],['5,R','6,R,J','12,R,X','4,R,G,K','16,R,J']]):
            yield n,variant,s,u
def physical():
    qs=list(query_sets())
    run=lambda a:dict(inputs=a,time=True,player=True,stop_on_room=False,track=['ZipMover'])
    z,*ds=g.runs([run(g.join(g.ROW))]+[run(h+u)for n,v,h,u in qs])
    f0=read(g.START)['frame']
    need(z['stop']=='cutscene'and z['events'][-1][1:]==['cutscene','end_city'] and z['time']==2887*170000,'movie')
    jobs=[];memo=[];stamps=[]
    for (n,v,h,u),d in zip(qs,ds,strict=True):
        off=len(g.sim.expand(h));a=g.sim.expand(u);room=int(n[0])
        t=f0+off;origin=d['times'][off-1]
        need([t,'entered',n[0]]in d['events'],('bad parent',n,t,d['events'][-3:]))
        nxt=0
        for k in range(len(a)+1):
            i=off+k-1
            if i>=len(d['frames']):break
            price=(d['times'][i]-origin)//170000
            if price<nxt:continue
            need(price==nxt,'gap')
            if price>(48 if room==4 else 12):break
            if d['frames'][i][1] is None:break
            jobs.append(query(h+g.sim.compress(a[:k])))
            memo.append((n,v,nxt,d['frames'][i],d['times'][i]))
            nxt+=1
        if not v and n[1]=='A':
            need(d['frames'][:off+nxt]==z['frames'][:off+nxt],'official prefix')
            first=next((f,x,y)for f,x,y,*_ in z['frames']if f>=t and
                x>=({4:835.5,5:1117.5}[room]) and y< -439.5)
            stamp=lambda f:(z['times'][f-f0-1]-origin)//170000
            ride=next(zs for key,zs in z['tracked'].items()if key.startswith('Celeste.ZipMover@'+n[0]+'#'))
            when=next((stamp(f)for f,x,y in ride if f>=t and (x!=ride[0][1]or y!=ride[0][2])),None)
            stamps.append([room,stamp(first[0]),*first,when])
    need([a[1]for a in stamps]==[49,20]and [a[-1]for a in stamps]==[None,31],'positive controls')
    groups=collections.defaultdict(list);tag={};count=0
    rr=[]
    for j in range(0,len(jobs),96):
        rr.extend(g.runs([dict(batch=jobs[j:j+96])])[0]['results'])
    for (n,v,t,frm,clock),q in zip(memo,rr,strict=True):
        en=n+str(v)
        if en in tag:continue
        need(q['ok']and not q['warnings']and q['frames'][-1]==frm and q['time']==clock,'transition changed')
        hero=q['player'];x,y=hero['Position']
        if q['room']!=n[0]or q['transitioning']or (x>=836 and y<=-440 if n[0]=='4'else x>=1118):
            tag[en]=t;continue
        if t==0:
            need(hero['Speed']==[0,-105]and hero['movementCounter']==[0,0] and
                 hero['forceMoveXTimer']==0 and hero['liftSpeedTimer']<=0 and hero['Dashes']==1 and
                 hero['dashCooldownTimer']==.2 and hero['StateMachine.State']==0,'upper state')
            need((hero['wallSpeedRetentionTimer']>0)==(n[1]=='W'),'wrong bank '+n)
        prev=groups[en]
        s=p.state(hero,t,prev[-1]if t else None)
        if t==5 and n[1]=='W':
            need(s[4]<=289 and s[5]<=289 and max(s[6],s[7])<=337 and s[8]==6 and
                s[9]==s[11]==s[12]==0 and s[3]in (1,36,38,40,42,44) and
                openings[int(n[0])][4]-12<=y<=openings[int(n[0])][4],('W projection',en,s))
        if en=='4W0' and t==5:
            need(s==[5,774,-389,42,117,0,0,0,6,0,584,0,0,0,0,0,0,0,0,901,100],'old lock canary')
        prev.append(s);count+=1
    return groups,dict(movie=sh(g.MOVIE),sim=sh(g.EXE),root=sh(g.START),observed=stamps,
           tested=count,used=tag,classes={k:[z[0],z[5],len(z)]for k,z in groups.items()})
def proof(folder,art):
    paths,z=physical();hits={}
    for k in (4,5):
        file=folder/(str(k)+'.txt');n=0
        with file.open('w',encoding='ascii')as f:
            for key,rows in paths.items():
                if int(key[0])!=k:continue
                n+=len(rows)-1
                for a in rows:print(*a,file=f)
        result=wsl(art[0],art[1],k,10,85,0,file)
        need(result.split()==['1','tested',str(n)],'short movement check')
        hits[str(k)]=[n,hashlib.sha256(file.read_bytes()).hexdigest()]
    z['steps']=hits
    return z
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=B)as d:
        a=build(Path(d));z=proof(Path(d),a);print(z['steps'],z['used'])
~~~~~~

<a id="src-sockets-py"></a>
## sockets.py

[回到本节](README.md)

~~~~~~python
"""Column/charge guards from the global original terrain, not a screen
crop. The negative tests use independent sets; no source map is edited."""
from throat import *
import socketcut,struct
def shell(r,at,F):
    old=cert('landmarks')
    rt=[]
    for n,pr in [(4,'3'),(5,'3b')]:
        a=r[str(n)];t=r[pr]['y'];x,y,l,b,f,*_=openings[n]
        need(not a['triggers'] and not at[str(n)]['space'] and at[str(n)]['windPattern']=='None',
             'impulse')
        need(old['firstFrontiers'][str(n)]==[dict(source=pr,dest=str(n),mode='U',
             floorX=[[l,b]],readyFloorY=[f,f],integerProvedBeforeThisFirstGate=True)],'arrival')
        prev=old['conditionedRoof'][pr]
        need(prev['survivingFootAtLeast']==t+3 and prev['rise']<=6
             and prev['upFloorXRanges']==[[l,b]],'old roof')
        need(all(e['y']>t+42 for e in r[pr]['entities']),'charged object on roof')
        # Previous coyote must have had a source in this band.
        prevcols=range(r[pr]['x']+4,r[pr]['x']+317)
        for j in range(t+3,t+36):
            legal=[i for i in prevcols if not box(i-4,j-6,8,6)&F]
            if j<=t+11:need(legal==list(range(l,b+1)),('missing lip',pr,j))
            need(not any(box(i-4,j-5,8,6)&F for i in legal),'grace above shoulder')
        # Heights in the first five checks, including board pre-motion.
        up=[]
        for u in range(1,6):
            # Upper displacement through H and V, respectively.
            step=lambda v:Q(v)*dt+Q(1,2**18)
            s=(u-1)*step(105)+u*step(40);e=s+step(105)
            aa=math.floor(s+Q(1,2));bb=math.floor(e+Q(1,2))
            need(bb<=12 and aa<=10,'early shaft release')
            up.append([aa,bb])
        need(-105+5*Q(15001,1000)<0,'too early to climb')
        for j in range(f-10,f+1):
            for h in (6,11):
                need(not box(l-4,j-h,b-l+8,h)&F and
                   all(box(v-4,j-h,8,h)&F for v in (l-1,b+1)),('shaft wall',n,j))
        need(not box(l-4,f-12-11,b-l+8,23)&F,'low in-shaft ceiling')
        # First crossing of the lower boundary into the previous room.
        low=a['y']+a['height'];below=0
        need(low==(y+180 if n==4 else y+176),'bottom')
        width=min(r[pr]['x']+320,1118)
        for i in range(x+4,width):
            for j in range(low+1,low+9):
                for h in (6,11):
                    if box(i-4,j-h,8,h)&F:continue
                    need(not box(i-4,j-h+4,8,h)&F and
                        t<=j-h/2+12<t+180 and r[pr]['x']<=i<r[pr]['x']+320,'lower bypass')
                    below+=1
        rt.append([n,pr,t,l,b,f,up,below])
    # 4 has a second, genuinely unsupported bottom. The wall at 744
    # is sufficient even if the outer 736 tile ends in the preceding map.
    need(box(744,-552,8,208)<=F and box(1048,-552,8,208)<=F,'open 4')
    need(box(1024,-912,8,128)<=F and box(1024,-760,8,40)<=F and
        box(704,-800,8,64)<=F and box(712,-800,8,64)<=F,'open 5')
    # Exact reachable side rows for 5. Grant both post-sweep directions.
    west=[j for j in range(-910,-727)if not box(1024,j-6,8,6)&F]
    need(west==list(range(-778,-759)) and r['5z']['x']==704 and r['5z']['y']==-1024
        and r['5z']['width']==320 and r['5z']['height']==288,'side clip')
    need(min(west)-5-11>=-1024 and max(west)+5<-736,'late high side')
    # The actual lower openings, stationary car probes and upper mouth.
    need((12*5+754<900) and [e['type'] for e in r['5']['entities']].count('dashBlock')==1,'crop risk')
    for n,edge,top,dest in [('4',836,-440,'3b'),('5',1118,-736,'6')]:
        seat=old['conditionedRoof'][n]
        need(seat['ok'] and seat['targets']==[dest]and seat['upFloorXRanges'][0][0]>=edge,'missed roof')
        car,=[k for k in r[n]['entities']if k['type']=='zipMover']
        need(edge-1+4+5<car['x'] and top+1-11-5>=car['y']+car['height'] if n=='4'else
             edge-1+4+5<car['x'],'premature influence')
    need(not box(840,-496,112,56)&F,'squish 4')
    need([e['y'] for e in r['4']['entities']if e['type']=='jumpThru']==[-392,-480],'plate extent')
    need([e['y'] for e in r['5']['entities']if e['type']=='jumpThru']==[-752,-752] and
        [e['y']for e in r['5']['entities']if e['type']=='spring']==[-896],'5 upper')
    return dict(fronts=rt,west=west)
def speeds():
    import socketcut as sc
    codes=sc.physics()
    need(codes['waits']==[4,6,10,12,15],'different phase count')
    # Signed displacement 4 px cannot be successful in the last three.
    need(240*dt-Q(1,2**18)>4 and 160*dt+Q(1,2**18)<3,'three-column screen')
    need(240*1201<=1000*289 and 280*1201<=1000*337,'marker credit')
    # Verify the actual unrounded Y component, not MoveVExact / dt.
    arc=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(P/'gateway/zipaudit.ps1')],
         capture_output=True,text=True,check=True,timeout=30).stdout)
    h=[Q(a['e']) for a in arc if a['s']==2]
    need(len(h)==31 and h[0]==0 and h[-1]==1,'stroke')
    dp=max(8*(v-u) for u,v in zip(h,h[1:]))
    need(dp+Q(1,128)<26*dt and
         186*dt+Q(1,2**18)<Q(6201,2000),'vertical lift cap')
    old=cert('baton')['rails']
    for gain in (8,80):
        hi=[math.floor(t*gain+Q(33,64)) for t in h]
        lo=[math.ceil(t*gain-Q(33,64)) for t in h]
        need(old['phases'][str(gain)]==[lo,hi]and all(lo[i]<=hi[i]<=lo[i+1]for i in range(30)),'phase samples')
    need(float(dp)>0.4 and old['limit4']==35 and old['limit5']==51,'reference')
    for name,hashval in old['files'].items():need(sh(KB/(name+'.cs'))==hashval,'native change')
    sc.order(KB/'Player.cs',['base.Update();','MoveH(Speed.X * Engine.DeltaTime, onCollideH);',
       'MoveV(Speed.Y * Engine.DeltaTime, onCollideV);','foreach (PlayerCollider component2',
       'public void SuperBounce(float fromY)','StateMachine.State = 0;', 'dashAttackTimer = 0f;',
       'varJumpSpeed = (Speed.Y = -185f);','beforeDashSpeed = Speed;', 'DashDir = Vector2.Zero;',
       'private int DashUpdate()', 'if (SuperWallJumpAngleCheck)','private IEnumerator DashCoroutine()'])
    sc.order(KB/'Actor.cs',['public override void Update()', 'base.Update();', 'LiftSpeed = Vector2.Zero;',
       'liftSpeedTimer -= Engine.DeltaTime;'])
    sc.order(KB/'Solid.cs',['Player GetPlayerRider()', 'entity.IsRiding(this)', 'bool HasPlayerRider()', 'return GetPlayerRider() != null;'])
    sc.order(KB/'Player.cs',['public override bool IsRiding(Solid solid)', 'if (climbTriggerDir != 0)',
        'return base.IsRiding(solid);'])
    core=KB.parent/'Monocle/EntityList.cs'
    sc.order(core,['internal void Update()', 'foreach (Entity entity in entities)', 'if (entity.Active)', 'entity.Update();'])
    sc.order(KB/'Platform.cs',['LiftSpeed.Y = moveV / Engine.DeltaTime;', 'MoveV(y - ExactPosition.Y);'])
    need(24+6<=30 and 290-6*14<=240,'tail calendar')
    return dict(guard=codes,platform=sh(KB/'Platform.cs'),entityList=sh(core),delta=str(dp),upper=str((dp+Q(1,128))/dt),
           sealed=old['phases'])
~~~~~~

<a id="src-throat-py"></a>
## throat.py

[回到本节](README.md)

~~~~~~python
"""A cut before either moving object can be read. Nothing here
reads a route to price the prefix. Reuse the audited Baton sampler."""
import sys,json,subprocess,itertools,math,tempfile
from pathlib import Path
B=Path(__file__).resolve().parent;P=B.parent;S=P/'sieve';T=P/'baton'
sys.path.insert(0,str(S))
from socketcut import ROOT,KB,dt,read,cert,need,atlas,box,sh,waits,Q
import terrain
wsl=terrain.wsl
# by represents a computational origin, not the upper clipping plane.
openings={4:(736,-552,764,788,-377,776,-392,836),5:(1024,-912,1052,1076,-741,1056,-752,1116)}
def grids(folder):
    _,r,_,F=atlas()
    lines=[]
    for n in (4,5):
        x,y,a,b,f,c,d,g=openings[n];s=r[str(n)]
        need([c,d]in s['spawns']and s['x']==x,'map source')
        lines.append(' '.join(map(str,(1,x,y,a-x,b-x,f-y,c-x,d-y,g-x,g-x))))
        boards=[[z['x']-x,z['y']-y,z['width'],5]for z in s['entities']if z['type']=='jumpThru']
        lines.append(str(len(boards))+' '+' '.join(str(e)for v in boards for e in v))
        lines.extend(['0']*3)
        for j in range(-3,30):
            lines.append(''.join('1' if (x//8+i,y//8+j)in F else '0'for i in range(-3,43)))
    path=folder/'early.grid';path.write_bytes(('\n'.join(lines)+'\n').encode('ascii'));return path
def header(folder):
    # Compile the original kernel up to the standalone CLI. Every
    # frontier and subfrontier write goes through Table.add.
    a=(T/'baton.cpp').read_text(encoding='utf-8')
    a=a[:a.index('int main(')]
    def once(s,t):
        nonlocal a
        need(a.count(s)==1,('patch',s));a=a.replace(s,t)
    once('struct Table{','struct Table{\n    int stage=0;')
    once('arc++;','''arc++;
        // Stage 0 is a completed read. 1 and 2 stop before vertical.
        if (hit(stage,key,p))return;''')
    once('struct Table{','static bool hit(int,int,A);\nstruct Table{')
    # No height prune: target is a column, not a roof.
    file=folder/'kernel.inc';file.write_bytes(a.encode());return sh(file)
def build(folder):
    h=header(folder);g=grids(folder);exe=folder/'front'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',folder,
       B/'front.cpp','-o',exe,capture=False)
    return exe,g,[h,sh(g)]
def front(art,room,kind,through,dense=0,sample=None):
    e,g,_=art
    a=wsl(e,g,room,kind,through,dense,*([sample] if sample else []),timeout=230)
    h=[list(map(int,z.split()))for z in a.splitlines()]
    need(h[0][:4]==[room,kind,through,dense],'CLI')
    return dict(head=h[0],rows=h[1:])
~~~~~~

<a id="src-walkway-py"></a>
## walkway.py

[回到本节](README.md)

~~~~~~python
"""Room 4: lift and plate timing after the south passage or upper
crossing. This model need not know whether either one is essential."""
from charts import *
def drift(h,snap):
    z=h
    if h>=461000:z=max(z,min(h+1000,481000))
    if h>=474000 and snap:z=max(z,min(h+6000,481000))
    return z
def fast(y,through=42,loose=False):
    # Earliest possible activation granted to every actor. Give
    # every opening at least all the lower plate height.
    k=0;b=max(y,394000)
    while b<445000:k+=1;b+=4001
    first=max(y,394000)
    # a = min(11, number of updates since the last F0).
    # All incoming phases are given independently of the prefix.
    d={(0,0,q):first for q in range(12)};log=[first];width=[12]
    for t in range(1,through+1):
        z={}
        for (j,w,f),a in d.items():
            for i in range(j,min(30,j+2,max(0,t-k-6))+1):
                m=1000*(d4[i]-d4[j]);top=1000*(472+d4[i])
                b=max(a,min(a+m,top+2000))+(m if w else 0)
                def emit(r,q,h):
                    tag=(i,r,q)
                    if z.get(tag,0)<h:z[tag]=h
                r=max(0,w-1);v=(3334 if loose else 3201) if i else 3000
                nextY=drift(b,True)
                if f==11:emit(r,0,drift(b,False))
                advancing=min(11,f+1)
                if loose or f<10:emit(r,advancing,nextY+4001)
                emit(r,advancing,nextY+v)
                emit(12,advancing,min(b,top+1000)+2001)
        d=z;log.append(max(d.values()));width.append(len(d))
        if log[-1]>=547000:break
    return dict(height=log,sizes=width,arm=k)
def fee(rows,loose=False):
    out=[]
    for t,post,pre,y,x in rows:
        if not y:continue
        a=fast(y,loose=loose)
        z=a['height']
        need(z[-1]>=547000,'room4 horizon')
        out.append([t,y,a['arm'],z[-2] if len(z)>1 else 0,z[-1],len(z)-1,t+len(z)-1])
    return out
~~~~~~
