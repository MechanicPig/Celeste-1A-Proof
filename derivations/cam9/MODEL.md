# cam9 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Cam.lean](Cam.lean)

- [alley.py](#src-alley-py)
- [archway.py](#src-archway-py)
- [assay9.py](#src-assay9-py)
- [bay.cpp](#src-bay-cpp)
- [bay.py](#src-bay-py)
- [bayq.py](#src-bayq-py)
- [brake.py](#src-brake-py)
- [cam.py](#src-cam-py)
- [chisel.py](#src-chisel-py)
- [clock.cpp](#src-clock-cpp)
- [clutch.py](#src-clutch-py)
- [cues.py](#src-cues-py)
- [drive.cpp](#src-drive-cpp)
- [flight.cpp](#src-flight-cpp)
- [gallery.py](#src-gallery-py)
- [ghost.py](#src-ghost-py)
- [index9.py](#src-index9-py)
- [invoice9.py](#src-invoice9-py)
- [jet.py](#src-jet-py)
- [latch.py](#src-latch-py)
- [Ledger.lean](#src-ledger-lean)
- [logic9.py](#src-logic9-py)
- [mechanic.py](#src-mechanic-py)
- [metered.py](#src-metered-py)
- [negative9.py](#src-negative9-py)
- [official9.py](#src-official9-py)
- [polarity9.py](#src-polarity9-py)
- [pricing.cpp](#src-pricing-cpp)
- [pricing.inc](#src-pricing-inc)
- [pulse.py](#src-pulse-py)
- [pursuit.py](#src-pursuit-py)
- [ratchet.py](#src-ratchet-py)
- [receiving.cpp](#src-receiving-cpp)
- [receiving.inc](#src-receiving-inc)
- [refine.py](#src-refine-py)
- [repaid.py](#src-repaid-py)
- [review9.py](#src-review9-py)
- [sector.py](#src-sector-py)
- [shadow.py](#src-shadow-py)
- [thermal.py](#src-thermal-py)
- [toll.py](#src-toll-py)
- [verify_cam.py](#src-verify-cam-py)
- [warrant9.py](#src-warrant9-py)
- [windlass.py](#src-windlass-py)

<a id="src-alley-py"></a>
## alley.py

[回到本节](README.md)

~~~~~~python
"""Static bars for optimistic 9b. Unverified experimental until audit."""
from cam import *
from functools import cache
BASE=3564;LAST=3876
@cache
def graphics():
    _,r,_,F=s.atlas()
    A=r['9b'];out=[]
    for x in range(BASE,LAST+1):
        S=[];C=[];W=[];L=[]
        for g in range(2040,2188):
            rock=lambda x,g,h:bool(s.box(x-4,-g-h,8,h)&F)
            if not rock(x,g,6):
                L.append(g)
                if s.box(x-4,-g,8,1)&F:S.append(g)
            if any(not rock(x,g,h)and rock(x,g+1,h)for h in [6,11]):C.append(g)
            if any(not rock(x,g,h)and(rock(x-5,g,h)or rock(x+5,g,h))for h in [6,11]):W.append(g)
        P=[]
        if x in [BASE,LAST]:
            L=list(range(2040,2188));W=L;C=L
        for a in A['entities']:
            if a['type'] not in ['crumbleBlock','jumpThru','zipMover']:continue
            k=a['type'];v=64 if k=='zipMover'else 0
            if a['x']-4<x<a['x']+a['width']+4+v:
                g=-a['y'];S.append(g)
                if k=='jumpThru':P.append(g)
                else:C.extend(g-a.get('height',8)-h for h in (6,11))
            if k!='jumpThru' and a['x']-10<=x<=a['x']+a['width']+10+v:
                W.extend(range(-a['y']-a.get('height',8)-11,-a['y']+2))
        out.extend(' '.join(map(str,[len(set(z))]+sorted(set(z))))for z in (L,S,C,W,P))
    return '\n'.join(out)+'\n'
def check(argv,source='flight.cpp',save=None):
    q='\n'.join(' '.join(map(str,z))for z in argv)+'\n'
    v=run(('',graphics()+q,txt(source)),[],verbose=True)
    if save:keep(D/(save+'.json'),v,True)
    return v['body']
def r0(h,k=-1,west=3564,east=3876,b=0,n=49):
    return [n,west,east,b]+[h if k==-1 or i==k else 0 for i in range(22)]
def smoke():
    return [r0(2063),r0(2058),r0(2054,11,3564,3575),r0(2058,11),r0(2063,11,3564,3610),r0(2063,-1,3564,3610),r0(2044,11,3564,3564)]
if __name__=='__main__':
    for r in check(smoke()):print(r[:14],r[-6:])
~~~~~~

<a id="src-archway-py"></a>
## archway.py

[回到本节](README.md)

~~~~~~python
"""Progressive aperture-clipped flight tests."""
from shadow import *
def strip(extra=0):
    s0=txt('flight.cpp')
    a=change(s0,'if(u[i]>=2076000)','if(i+L>=3572&&u[i]>=2077000)')
    a=change(a,'if(mx)for(int i=0;i<=3668-L;i++)','if(mx)for(int i=3572-L;i<=3668-L;i++)')
    # Strengthen the F0 stationary authority.
    a=change(a,'emit(z,i,v);','''if(i+L<=3587&&v<2088000)v=min(v,2059000);
                emit(z,i,v);''')
    # contact resource availability at the final board
    a=change(a,'if(cut==0){\n                side(stop,i,h+2001);','''if(cut==0){
                int mx=law(i,h+2001).wall;
                side(stop,i,max(h,min(h+2001,mx+2001)));''')
    # An actual active dash cancel has to jump. If speed otherwise
    # disappears into a ceiling a separate stopped branch exists.
    a=change(a,'int cut=d<=3?0:d-1;', '''int cut=d<=3?0:d-1;
            if(!ordinary)cut=(up(k)?8:(diag(k)&&r==10?6:(flat(k)&&r==10?0:4)));
            if(braked(k)&&r==10)cut=0;''')
    a=change(a,'if(cut>7)side','if(cut>7&&!up(k))side')
    a=change(a,'if(cut>4&&!ordinary)','if(cut>4&&!ordinary&&!up(k))')
    if extra&1:
        # Necessary continuity of a u-only pole: once its X is set, it
        # can shift only on obstruction, until a jump or natural end.
        a=change(a,'if(t<9)return;','if(t<26)return;')
    if extra&2:
        a=change(a,'Row regular=b;','''Row regular=b;
        if(up(k)||braked(k)){
            auto z=b;
            for(int x=0;x<X;x++)if(z[x]){
                int h=z[x];
                for(int j=max(0,x-8);j<=min(X-1,x+8);j++)
                    update(regular[j],clip(j,h));
            }
        }else''')
    return a
def quick(src,argv):
    q='\n'.join(' '.join(map(str,z))for z in argv)+'\n'
    v=run(('',graphics()+q,src),[],verbose=False)
    return v['body']
def grade(func):
    u=quick(func,smoke());return [v[-4]for v in u]
if __name__=='__main__':
    print(grade(strip()))
    print(grade(strip(3)))
~~~~~~

<a id="src-assay9-py"></a>
## assay9.py

[回到本节](README.md)

~~~~~~python
"""Door coverage and min-plus ledger. All fees in paid native ticks."""
from warrant9 import *
def geometry():
    _,r,a,F=s.atlas()
    t=banks.layout()
    need(t==cert('switch9')['terrain']and ar.room(F,t['slats'])==cert('alcove9')['terrain'],'atlas')
    def free(x,g,h=6):return not s.box(x-4,-g-h,8,h)&F
    # Upward corridor. The strip for the last 8b read is deliberately
    # thicker than needed; no JumpThru/ceiling correction on the transfer.
    layers=[1881,1950]
    for h in (6,11):
        for g in range(layers[0],layers[1]+1):
            need(all(free(x,g,h)==(3276<=x<=3300)for x in range(3275,3302)),'collar')
    need([r['8b'][x]for x in ('x','y','width','height')]==[3016,-1904,320,180]and
        [r['9'][x]for x in ('x','y','width','height')]==[3240,-2088,320,180],'rooms')
    need(all(e['x']==e['nodes'][0][0]and min(e['y'],e['nodes'][0][1])>=-1808
        for e in r['8b']['entities']if e['type']=='zipMover'),'old lift')
    need(1813+50+33+1<1899 and 1913+6*4+4<1950,'corridor height')
    need(2*6<24 and 6-4<4 and 3<4 and 105>6*15.001,'six reads')
    need([math.ceil(1201*n/1000)for n in [240,280]]==[289,337],'cap')
    # No alternative image of the moving spike roof in the receiving room.
    U=r['9b']['entities']
    need([(z['x'],z['y'],z['width'])for z in U if z['type']=='spikesUp']==[(3576,-2120,24)],'spikes')
    need(not s.box(3576,-2122,24,3)&F,'vacant attachment')
    need(not any(free(x,2120)and s.box(x-4,-2120,8,1)&F for x in range(3564,3877))and
         all(u[1]!=2120 for u in t['slats']),'no other 2120 support')
    pairs=[]
    for x in (3572,3604):
        win=[g for g in range(2078,2120)if free(x,g)]
        need(win and min(win)>=2088,'first ride')
        pairs.append([x,min(win),max(win)])
    # Test all strips outside the storage extension and all transition queries.
    wings=[]
    for x,d,lo,hi,n,after in [(3563,-1,2040,2058,'9',3557),(3877,1,2128,2138,'9c',3883)]:
        need([g for g in range(1991,2200)if free(x,g)]==list(range(lo,hi+1)),'strip')
        far=[]
        for g in range(lo,hi+1):
            i=x
            while free(i+d,g):
                i+=d;need(abs(i-x)<=200,'far')
            far.append(i)
        last=(min if d<0 else max)(far)
        z=r[n]
        need((after-x)*d>=5 and (last-x)*d>6,'final column')
        for i in range(x,last+6*d,d):
            for g in range(lo-8,hi+8):
                for h in (6,11):
                    need(2012<g and g+h<=2192 and z['x']<=i+8*d<z['x']+z['width'] and
                         z['y']<=-g-h/2<z['y']+z['height'],'map query '+n)
        wings.append([x,lo,hi,d,last])
    need(wings[0][-1]==3420 and wings[1][-1]==4036,'span')
    for y in range(2187,2199):
        need(all(not free(x,y)or x<=3612 or 3812<=x<=3828 for x in range(3564,3877)),'upper gate')
    for h in (6,11):
        need(all(free(x,g,h)==free(3564,g,h)for x in range(3557,3565)
                 for g in range(2026,2064)),'entry adjustment')
        # Among clear positions below the bottom border the branch that
        # checks for a down-transition cannot catch the body on a barrier.
        need(all(not free(x,g,h)or free(x,g-4,h)
                 for x in range(3564,3877)for g in range(1983,1991)),'bottom')
    # The sharp spans are checked before using this bound in another room;
    # the universal column 3868 follows from the 3869..3891 pillar.
    need([3869,3891,1986,2127]in t['rocks']and 3564<=3556+14+5<=3575,'throat')
    return dict(slot=layers,rider=pairs,wings=wings,high=[2187,3812,3828],inlets=[3564,3575,3868])
def masks_and_fees():
    a={k:bank(k)for k in CONFIG}
    v=handoff()
    b=[beam(read(bay(x)),x)for x in BAYS]
    charged=buys(v)
    need(max(p[-1]for p in v['respawn'])==3611<=3715,'respawn span')
    need(sum(k['count']for k in a.values())==198357 and len(v['offers'])==305,'origins')
    return dict(tickets=a,transfers=v,receivers=b,prices=charged)
def respawns():
    v=banks.layout()
    seats=v['respawns']
    def nearest(x,y):
        t=[(x-u)**2+(y-v)**2 for u,v in seats]
        need(t.count(min(t))==1,'tie')
        return seats[t.index(min(t))]
    counts=0
    for x in range(3564,3716):
        for h in range(2012,2064):
            need(nearest(x,-h)==[3608,-2040],'all early')
            counts+=1
    ch=[nearest(*t['nodes'][0])for t in v['changes']]
    need(ch==[[3872,-2128],[3608,-2040]],'assigned')
    t=v['changes'][0]
    need([t[k]for k in ['x','y','width','height']]==[3832,-2152,32,40],'first high trigger')
    need(2063+2*12<2152-40-11,'first two')
    # All early selected respawns. To change, visit the trigger first.
    a=ar.pocket.forward([2042]*22,17);b=ar.pocket.forward([2130]*22,13)
    need(a[0]==18 and a[1][-1]<2187000 and b[0]==14 and b[1][-1]<2187000,'cold')
    need(2162000+7*3000<2187000 and 2162000+6*4001<2187000 and
         2176-2063>2063-2040,'high')
    fees=[55+26+18,55+3+26+14,63+26+8,26+41+36-2,52+41+8]
    need(min(fees)==97,'rebuilt')
    return dict(locations=counts,initial=seats[0],changes=ch,bands=[a[1],b[1]],fees=fees)
def orders():
    a=cert('hem')['paths'];q=s.curve9.tally.paths(cert('bubblegate')['cut']['adj'])
    need(q['short']==a['routes']and len(a['routes'])==8 and a['retreat']==182 and a['reload']==187,'words')
    seq=[z for z in a['routes']if z[-1]=='10a']
    need(seq==[['9','8b','9','9b','10a'],['9','9b','10a'],['9','9b','9','9b','10a'],
               ['9','9b','9c','9b','10a']],'east')
    need(a['caps'][-1]==2166000 and len(a['caps'])==16,'wing')
    # A second visit from below does not use the 63-day chart.
    z=[1930+5*i+2 for i in range(21)]
    need(z[-2]<2048-16 and z[-1]<2040 and 2017+5<2032,'alternate rise')
    # A local reboot costs at least 26 irrespective of its new spawn.
    prices=[148+min(21,26)+min(16,26)-4,148+min(55,26+41)-2,185]
    need(prices==[181,201,185],'nontrunk')
    return dict(words=seq,retake=z,prices=prices)
def cost(m,reset,other,ordinary=353,late=400,early=582):
    q=cert('arc12a')['bill'];n=m['prices']
    need([q[k]for k in ['first9','segment','prices','ordinary','detour','westWays','west']]==
        [1371,[166,163],[179,178,174],353,368,[642,628],2162],'tail')
    need(q['prices11']==[102,110]and q['after12']==211 and
         102+40+211==ordinary and ar.before.loops()==cert('sluice12')['graph']and
         [ar.before.loops()[k]for k in ['late','before']]==[late,early],'future')
    direct=min(n['minimum'],n['late'],*reset['fees'])+80
    wider=min(other['prices'])
    e=min(direct,wider)
    to11=[direct+min(179,178,182,187),wider+min(174,182,187)]
    E=[min(to11)+ordinary+47,min(to11)+late,e+early]
    d=[min(E),q['segment'][1]+min(q['westWays'])]
    a=q['first9']+min(d)
    need([direct,wider,to11,E,d,a]==[177,181,[355,355],[755,755,759],[755,791],2126],'total')
    z=dict(q,segment=[e,163],through11=to11,fork=[1371+e,1371+163],east=E,after9=d,
           lower=a,ms=17*a,gap=q['upper']-a)
    g=s.old.security(z)
    f=P.parent/'fork1/race_resume/result.json'
    win=read(f)
    need(sh(f)==g['official']and all(win[k]for k in ('completed','valid','recorded_from_start'))and
        [win[k]for k in ('slot','map','side','paid_game_ticks','native_ticks_100ns')]==
          [14,'Celeste/1-ForsakenCity','A',2887,490790000]and not z['optimal'],'incumbent')
    return dict(bill=z,security=g)
def solve():
    a=masks_and_fees();b=respawns();c=orders()
    return dict(**a,reset=b,other=c,**cost(a,b,c))
if __name__=='__main__':
    print(geometry());print(solve()['bill'])
~~~~~~

<a id="src-bay-cpp"></a>
## bay.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Log {
 int tick=0,exit=0,west=0,before=0,readers=0,
     near=0,after=0,far=0,head=0,shaft=0,farDanger=0;
 int peak=0,bank=0,whole=0,high=0,free=0,n=0,goU=0,prior=0;
} g;
int stop=0;
static bool hit(int st,int key,A a){
    int x=key%W+3544,h=2192-key/W%Y;
    if(!g.tick)return false;
    if(st==2){
        if(x>=3883||x<=3557){
            g.farDanger=max(h,g.farDanger);
            if((x>=3883&&(h>2138||h<2128))||(x<=3557&&(h>2058||h<2040)))g.free++;
            return true;
        }
        return false;
    }
    if(st!=0)return false;
    g.whole=max(g.whole,h);g.readers++;
    if(x<3564||x>3876){
        if((x<3564&&(h>2065||h<2032))||(x>3876&&(h>2145||h<2120)))g.high++;
        return true;
    }
    if(x<=3612){
        if(h>=2187)g.west++;
        g.near=max(g.near,h);
    }
    if(x>=3613)g.after=max(g.after,h);
    if(x>=3676)g.far=max(g.far,h);
    if(x>=3805)g.head=max(g.head,h);
    if(x>=3812&&x<=3828){
        g.shaft=max(g.shaft,h);
        if(h>=2187){
            g.exit++;
            if(!stop)stop=g.tick;
            return true;
        }
    }
    g.peak=max(g.peak,int(a.r));g.bank=max(g.bank,int(a.sr));
    g.n=max(g.n,int(a.tow));
    return false;
}
static void eastern(int,int,int,int,A){}
static bool margin(int,int){return false;}
static void bump(int){g.before++;}
void readmap(Game& a,int t);
int main(int argc,char**argv){
    require(argc==7,"map budget x hi speed options");
    ifstream in(argv[1]);Map m;m.read(in);
    int n=atoi(argv[2]),xe=atoi(argv[3]),h=atoi(argv[4]),v=atoi(argv[5]),opt=atoi(argv[6]);
    require(m.by==-2192&&m.bx==3544&&n<=51,"room");
    auto obj=make_unique<Game>(m,n,32|8527940);
    auto &p=*obj;
    p.start.exact=p.prepared.exact=p.swept.exact=p.bridge.exact=true;
    p.prepared.stage=1;p.swept.stage=2;p.bridge.stage=3;p.first=1;p.pilot=opt;
    p.seed(in,xe,h,v);
    while(p.tick<n){
        g={};g.tick=p.tick+1;
        p.advance();
        cout<<g.tick<<' '<<g.exit<<' '<<g.west<<' '<<g.before<<' '<<g.readers<<' '
        <<g.near<<' '<<g.after<<' '<<g.far<<' '<<g.head<<' '<<g.shaft<<' '
        <<g.farDanger<<' '<<g.peak<<' '<<g.bank<<' '<<g.whole<<' '<<g.high<<' '<<g.free<<' '
        <<g.n<<' '<<p.start.list.size()<<' '<<p.rows<<'\n';
        if(stop&&(opt&1))break;
        require(!p.won,"ceiling");
    }
}
~~~~~~

<a id="src-bay-py"></a>
## bay.py

[回到本节](README.md)

~~~~~~python
"""Full 9b body closure from the one-sided movement & phase budget."""
from mechanic import *
from functools import cache
@cache
def room():
    _,r,a,F=s.atlas()
    front=[''.join('1' if (x,y)in F else '0' for x in range(440,491))for y in range(-277,-244)]
    need(len(front)==33 and len(front[0])==51,'screen')
    ledges=[[k['x']-3544,k['y']+2192,k['width'],5]for k in r['9b']['entities']if k['type']=='jumpThru']
    opt=[[3560-3544+16+i,72,24,32]for i in range(65)]+[[56,56,8,8]]
    def objects(v):return ' '.join(map(str,[len(v)]+[n for k in v for n in k]))
    lines=['1 3544 -2192 20 332 0 64 201 -1000 -1000',objects(ledges),'0','0',objects(opt)]+front
    return '\n'.join(lines)+'\n'
def pruner():
    m=cert('alcove9')['profile']['steady'];need(len(m)==33,'reverse distance')
    return [min(u)//1000 for u in m]
def rig():
    a,_,_=base()
    b=room()
    c=txt('bay.cpp')
    a=change(a,'    int first=0,','    int pilot=0;\n    int first=0,')
    a=change(a,'if(y==z.y&&z.hits(x,y+1,6))a.ground=true;',
             'if(y==z.y&&z.hits(x,y+1,6)){a.ground=true;if(y!=72)a.charge=true;}')
    a=change(a,'if(!start.testing && max(1929,2089-f)*1000 + 4001*max(0,horizon-tick-6)<2014000)return;',
             '''if(!start.testing){
            int t=horizon-tick,g=2192-f;
            static constexpr int need[33]={'''+','.join(map(str,pruner()))+'''};
            if(t<=32&&max(2041,min(x<=68?2126:2400,g+1))<need[t])return;
        }''')
    a=splice(a,'        if(!p.wake && ((x>=68','        // Even when the main','')
    a=splice(a,'        if((mode&64)&&f>=73','        int east=p.rx','')
    a=splice(a,'        int J=phase(p);','        int E=(1201','''        bool sample=(pilot&2)&&dist>0&&f>=71&&f<=116&&x>=24&&x<=62+dist;
        int L=(p.heat||sample)?250:0;
''')
    a=change(a,'f>=65&&f<=129&&x>=55&&x<=114+dist','f>=48&&f<=128&&x>=10&&x<=75+dist',3)
    a=splice(a,'                        if(first&&f>=74','                        plan(x,f,49+charge,h,false);','''                        if(first&&f>=72&&f<=82&&x>=26&&x<=62+dist)h.tow=13;
''')
    a=splice(a,'        int k0=phase(p);','        if(!in&&!p.tow)', '''        int towstep=dx;
        bool in=dx>0&&x>=24&&x<=64+dist&&f>=69&&f<=118;
''')
    a=change(a,'p.amp=max(int(p.amp),credit(k0));','p.amp=250;')
    a=change(a,'100+dist-x','60+dist-x')
    a=splice(a,'            int k=max(0,min(tick-first','            start.drain(','''            int k=clamp(tick-12,0,30);
            dist=min(64,(k*k*9+99)/100+2);
            if(k==0)dist=0;
            dx=k?min(8,2+k/2):0;
''')
    a=change(a,'    void probes(istream& in){','''    void seed(istream&,int xe,int h,int v){
        for(int q=1;q<=78;q++){
            if(q>=53&&q<59)continue;
            if(normal(q)&&!stock(q))continue;
            for(int i=20;i<=xe-3544;i++){
                if((up(q)||q==2||(stuck(q)&&q<69))&&i+3544>3575)continue;
                for(int g=2012;g<=h;g++){
                    int f=2192-g;
                    if(m.rock(i,f,6))continue;
                    A a{};a.clk=normal(q)?12:17+age(q);
                    a.down=a.rx=a.lx=a.cred=1000;a.fall=240;
                    a.r=a.l=v;a.saveR(v);a.saveL(v);a.lease=12;a.heat=12;a.amp=250;
                    a.attack=18;a.hot=a.late=18;
                    if(q==2||up(q)||stuck(q)||diag(q)||locked(q))a.fall=0;
                    if(flat(q)){
                       for(int leg=0;leg<=2;leg++){
                           a.leg=leg;a.fall=leg==2?240:leg==1?170:0;start.add(adr(i,f,q),a);
                       }
                    }else start.add(adr(i,f,q),a);
                }
            }
        }
    }
    void probes(istream& in){''')
    return a,b,c
def trial(p,args,write=True):
    out=run(p(),args)
    name='-'.join(map(str,args))
    if write:keep(D/(p.__name__+'-'+name+'.json'),out,True)
    z=out['body']
    print(max(q[2]for q in z),max(q[3]for q in z),max(q[14]for q in z),max(q[15]for q in z),max(q[17]for q in z),z[-1],flush=True)
    return out
if __name__=='__main__':trial(rig,[int(v)for v in sys.argv[1:]])
~~~~~~

<a id="src-bayq-py"></a>
## bayq.py

[回到本节](README.md)

~~~~~~python
"""9b powered: calendar cuts and apparent aperture. Only in-flight
search accounting; no live game calls."""
from bay import *
def full():
    a,b,c=rig()
    a=change(a,'((f>=72&&f<=76)&&j>=72)','((f>=72&&f<=76)&&j>=72)||((f>=56&&f<=60)&&j>=56)')
    a=change(a,'        if(!start.testing){\n            int t=horizon-tick,g=2192-f;', '''        if(!start.testing){
            int t=horizon-tick,g=2192-f;''')if False else a
    # Suppress speculative very high horizontal pressure after a wall cancellation.
    a=change(a,'                     if(tick<=145)return h;', '''                     if(!(pilot&4))return h;
                     v=v==170?520:920;''')
    # The ceiling test now has exact height. Possible removable and car
    # obstacles still allow truncation over their entire exposure range.
    a=change(a,'    Cell& at(int x,int f){', '''    bool halt(int x,int f){
        if(f<=m.foot+5||at(x,f).optional)return true;
        for(int body:{6,11})if(!m.rock(x,f,body)&&m.rock(x,f-1,body))return true;
        return false;
    }
    Cell& at(int x,int f){''')
    a=change(a,'(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)','halt(x,z)',2)
    a=change(a,'if(canL||canR||launch||align){','if(!up(source)&&(canL||canR||launch||align)){')

    # No reverse bank profitable after an opposite, unimpeded sweep at high power.
    a=change(a,'            if(e>=0&&a.mayR){','''            if((pilot&8)&&tick>=11&&e<0&&!a.mayL)
                for(auto u:{&v.sr,&v.sr2,&v.sr3,&v.sr4})*u=min<int>(*u,520);
            if(e>=0&&a.mayR){''')
    a=change(a,'a.heat=12;a.amp=250;','a.heat=pilot>>8;a.amp=250;')
    a=change(a,'a.down=a.rx=a.lx=a.cred=1000;a.fall=240;', '''a.down=a.rx=a.lx=a.cred=500;a.fall=240;''')
    a=change(a,'if(q>=53&&q<59)continue;', '''if(q>=53&&q<59)continue;
            if((pilot&16)&&!normal(q))continue;''')

    # The stock-consumption and X tests depend on incoming values, not
    # on invented room start positions. Doors after 9 only.

    # Skip the pre-sweep when even the untruncated rise is insufficient.
    a=change(a,'        auto &o=at(x,f);\n        if(q==2','''        auto &o=at(x,f);
        if(!start.testing&&pilot&32){
            static constexpr int low[33]={'''+','.join(map(str,pruner()))+'''};
            int t=horizon-tick,z=2193-f;
            int gain=q==2?0:up(q)?5:(flat(q)||stuck(q))?4:3;
            if(t<=32&&max(2041,z+gain)<low[t])return;
        }
        if(q==2''')
    # Entering climb can also pull down over a support at the new X.
    a=change(a,'            for(int i=1;i<=2;i++){\n                z.cred=', '''            for(int i=0;i<=2;i++){
                z.cred=''')
    a=change(a,'                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);',
       '''                    if(!at(u,f-i).inside){
                        for(int n=0;n<=int(at(u,f-i).snap?4:1);n++){
                            if(at(u,f-i+n).inside)break;
                            A w=z;if(n)w.cred=1000;
                            climb.emplace_back(adr(u,f-i+n,charge),w);
                        }
                    }''')
    return a,b,c
if __name__=='__main__':trial(full,list(map(int,sys.argv[1:])))
~~~~~~

<a id="src-brake-py"></a>
## brake.py

[回到本节](README.md)

~~~~~~python
from windlass import *
def slope():
    u=glide()
    u=change(u,'2*(52+11*12)','2*(52+11*13)')
    u=change(u,'52+12*i+d','52+13*i+d')
    u=change(u,'d<=3?0:d-1','(d<=3||d==12)?0:d-1')
    u=change(u,'d<=(normal(k)?11:0)','d<=(normal(k)?12:0)',2)
    u=change(u,'emit(stop,i,min(law(i,v).ceil,v));','emit(nxt[idx(base,w,12)],i,min(law(i,v).ceil,v));')
    u=change(u,'(d>=8?21:X)','(d>=8&&d<=11?21:X)')
    u=change(u,'int v=max({h+1751,reach+2001,strong+2668});',
             '''int v=max({h+1751,reach+2001,strong+2668});
             if(options&16){
                if(ordinary&&d!=12&&d<8&&(t>7&&t<=13))strong=wall[i];
             }''')
    return u
def invoice(m):
    for row in quick(m,smoke()):print(row[-4:],end=' ')
    print()
if __name__=='__main__':invoice(slope())
~~~~~~

<a id="src-cam-py"></a>
## cam.py

[回到本节](README.md)

~~~~~~python
"""Counterfactual tests and normalized Cart9: launch clock, not stage clock.
No output is executable input.  Rules are only used after the coverage tests.
"""
from pathlib import Path
import sys,json,math,tempfile,time,subprocess
D=Path(__file__).resolve().parent
P=D.parent
S=P/'switch9'
sys.path.insert(0,str(S))
import permit9 as s
from permit9 import need,sh,cert,change,read,wsl,build
def load(k):return (S/k).read_text(encoding='utf8')
def txt(k):return (D/k).read_text(encoding='utf8')
def keep(f,data,rebuild):
    if rebuild:f.write_bytes((json.dumps(data,separators=(',',':'))+'\n').encode())
    need(read(f)==data,f.name)
def base():
    src=(load('any.inc'),load('board.txt'),load('gate.cpp'))
    need([sh(S/k)for k in ['any.inc','board.txt','gate.cpp']]==read(S/'any54.json')['src'],'parent hash')
    return src
def run(prog,argv,verbose=1,timeout=540):
    begin=time.monotonic()
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        try:
            m,f,dig=build(Path(tmp),*prog)
            body=wsl(m,f,*[v if isinstance(v,Path)else str(v)for v in argv],timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as e:
            text=str(e)+'\n'+str(e.stdout)[-2000:]+'\n'+str(e.stderr)[:2000]
            (D/('log-'+str(time.time_ns())+'.txt')).write_text(text,encoding='utf8')
            raise
    if verbose:print(*argv,round(time.monotonic()-begin,2),flush=True)
    return dict(args=argv,src=dig,body=[list(map(int,k.split())) for k in body.splitlines()])
if __name__=='__main__':print(list(map(len,base())),s.policy)
~~~~~~

<a id="src-chisel-py"></a>
## chisel.py

[回到本节](README.md)

~~~~~~python
"""A signed bound on the record after an opposite free movement."""
from sector import *
def Signed(prog=sector):
    a,b,c=prog()
    a=change(a,'            if(e>=0&&a.mayR){','''            if((options&256)&&tick>=11&&e<0&&!a.mayL)
                for(auto u:{&v.sr,&v.sr2,&v.sr3,&v.sr4})*u=min<int>(*u,520);
            if(e>=0&&a.mayR){''')
    # Direct lift is available from contact; WallJump not ClimbJump
    # samples the present platform velocity when the player is empty.
    a=change(a,'int L=max(p.heat?int(p.amp):0,sample?credit(J):0);',
              '''int carried=p.heat?int(p.amp):0;
        int L=max(carried,sample?credit(J):0);''')
    a=change(a,'            if(heat)z.r=cap(z.r+E);','''            if(heat){
                z.r=cap(z.r+E);
            }''')
    # Efficient a posteriori roof check.

    return a,b,c
def barrel():
    a,b,c=Signed()
    # Don't propagate once done if this is only a first-exit diagnostic.
    c=change(c,'        swap(prev,now);from=dest;','''        swap(prev,now);from=dest;
        if((opt&512)&&o.door>0)break;''')
    return a,b,c
if __name__=='__main__':price(barrel)
~~~~~~

<a id="src-clock-cpp"></a>
## clock.cpp

[回到本节](README.md)

~~~~~~cpp
// Each activation ticket records the last completed player action. The
// actual first positive mover observation is on this or the following tick.
// Class key is the same as in the one-day body table.
#include "t.inc"
#include <map>
struct Card{int k; A a;};
using Deck=vector<Card>;
using Issues=map<int,Card>;
Issues slip;int tag;
int classes(int key,A a){
    int k=key/N,at=key%N;
    if(flat(k)&&a.leg>0)return at+N*(145+(a.leg-1)*10+k-25);
    if(normal(k)){
        int z=(a.grace>0)+2*int(a.hot>0||a.late>0);
        if(k<2&&a.fall)return at+N*(165+8*((a.fall-1)/40)+2*z+k);
        if(z)return at+N*(79+22*(z-1)+lane(k));
    }
    return key;
}
void trigger(int key,A a){
    auto &q=slip[classes(key,a)];q.k=key;q.a.grow(a);
}
void receipt(ostream& out,int n){
    out<<n<<' '<<slip.size()<<'\n';
    for(auto [raw,C]:slip){
        out<<C.k;
        for(auto v:bit_cast<array<uint16_t,24>>(C.a))out<<' '<<v;
        out<<'\n';
        require(classes(C.k,C.a)==raw,"ticket encoding");
    }
    slip.clear();
}
Deck intake(istream& in,int t){
    int day,n;in>>day>>n;require(in&&day==t&&n>=0&&n<=1000000,"ticket range");
    Deck d(n);
    for(auto &[key,a]:d){
        in>>key;
        array<uint16_t,24> raw;
        for(auto &u:raw)in>>u;
        a=bit_cast<A>(raw);
        require(in&&key>=0&&key<N*79&&a.clk,"ticket field");
    }
    return d;
}
struct Log{
    int t,anch,k,rc,nd,pos,roof,pre,west,cap,y,wide,speed,credit,hot,before,far;
    int high,current,bank,top,head,xhit,tow,above,noClock,floor,stuck,armW,armE,lowExit;
    array<array<int,5>,22> by;
    long long total;
} o;
bool cold;
int rc(A a){return max({int(a.r),int(a.l),int(a.sr),int(a.sl)});}
static bool hit(int st,int key,A a){
    if(!o.t)return false;
    int x=key%W+3240,h=2088-key/W%Y,q=key/N;
    if(!st){
        o.high=max(h,o.high);o.current=max(o.current,int(a.r));o.bank=max(o.bank,int(a.sr));
        if(x<3276||h>=2080)o.roof++;
        o.pos=max(o.pos,x);
        if(cold&&((x>=3308&&x<=3340&&h==2016)||
           ((x==3308||x==3340)&&h<=2015&&h>=1966&&a.ready&&normal(q)))){
            trigger(key,a);
            o.rc++;
            if(x==3308)o.armW=max(o.armW,h);
            if(x==3340)o.armE=max(o.armE,h);
            if(h==2016)o.top++;
        }
        if(a.tow)o.tow++;
        if(x>=3420)o.head=max(o.head,h);
        if(x>=3445&&h>=2048)o.xhit=max(o.xhit,x);
    }
    if(x<3557)return false;
    if(st==1||st==3){
        o.pre=max(o.pre,x);
        return false;
    }
    if(st==2&&x<3588)return false;
    if(st==2)o.far++;
    o.total++;
    int k=normal(q)?11:q==2?0:flat(q)?11+age(q):age(q);
    int hi=min(2063,h+(!st?0:normal(q)?3:up(q)?5:4));
    if(h<2026)o.lowExit++;
    int speed=rc(a);
    o.y=max(o.y,hi);o.wide=max(o.wide,x);
    o.speed=max(o.speed,speed);o.hot=max(o.hot,int(a.heat));
    auto &v=o.by[k];v[0]=max(v[0],hi);v[1]=max(v[1],x);v[2]=max(v[2],speed);v[3]=max(v[3],int(a.heat));v[4]++;
    return true;
}
static void eastern(int x,int f,int d,int end,A p){
    if(end>=317&&o.t>0){
        o.cap=max(o.cap,x+3240+d);
        o.credit=max(o.credit,rc(p));
        if(f>48)o.above++;
    }
}
static bool margin(int,int){return false;}
static void bump(int){o.roof++;}
void row(Game& a, int tickets){
    cout<<o.t<<' '<<o.anch<<' '<<o.k<<' '<<o.rc<<' '<<tickets<<' '<<o.pos<<' '<<o.roof<<' '
        <<o.pre<<' '<<o.cap<<' '<<o.y<<' '<<o.wide<<' '<<o.speed<<' '<<o.credit<<' '<<o.hot<<' '
        <<o.far<<' '<<o.high<<' '<<o.current<<' '<<o.bank<<' '<<o.top<<' '<<o.head<<' '
        <<o.xhit<<' '<<o.tow<<' '<<o.above<<' '<<o.armW<<' '<<o.armE<<' '<<o.lowExit<<' '
        <<o.total<<' '<<a.start.list.size()<<' '<<a.rows;
    for(auto &p:o.by)for(auto u:p)cout<<' '<<u;
    cout<<'\n';
}
int main(int argc,char**argv){
    require(argc==8,"map file lane budget p0 p1 options");
    ifstream file(argv[1]);Map m;m.read(file);
    char lane=argv[3][0];
    int n=atoi(argv[4]),lo=atoi(argv[5]),hi=atoi(argv[6]),opt=atoi(argv[7]);
    require(m.bx==3240&&m.by==-2088&&n<=72&&n>=12&&lo>=0&&lo<=hi&&hi<=n,"map");
    int foot=m.foot;m.foot=5;m.sy=195;m.gx=m.gy=-1000;
    auto obj=make_unique<Game>(m,n,32|8527940);Game&a=*obj;
    a.options=opt;a.first=1;a.start.exact=a.prepared.exact=a.swept.exact=a.bridge.exact=true;
    a.prepared.stage=1;a.swept.stage=2;a.bridge.stage=3;
    if(!lo){
        cold=true;a.frozen=true;
        A z{};z.clk=1;z.down=500;z.rx=z.lx=z.cred=500;z.lease=12;
        if(lane=='R'){
            z.clk=12;a.start.add(adr(m.sx,160,1),z);
        }else{
            require(lane=='I',"gate");
            z.attack=18;z.saveL(INF);z.saveR(INF);
            for(int i=m.left;i<=m.right;i++)a.start.add(adr(i,foot,36),z);
        }
        ofstream out(argv[2]);out<<n<<' '<<lane<<' '<<opt<<'\n';
        while(a.tick<n){
            o={};o.t=a.tick+1;o.k=-1;
            a.advance();row(a,int(slip.size()));receipt(out,a.tick);
        }
        require(bool(out),"write");
        return 0;
    }
    cold=false;ifstream in(argv[2]);int guard,mask;char code;
    in>>guard>>code>>mask;require(in&&n<=guard&&code==lane&&mask==opt,"manifest");
    array<Deck,2> prev,now;
    array<int,2> from={0,0};
    Deck atZero;
    for(int t=1;t<=hi;t++){
        Deck q=intake(in,t);
        if(lo-1<=t&&t<hi)prev[0].insert(prev[0].end(),q.begin(),q.end());
        if(lo<=t)atZero.insert(atZero.end(),q.begin(),q.end());
    }
    for(int step=0;step+lo<=n;step++){
        array<int,2> dest={clamp(step-8,0,30),clamp(step-7,0,30)};
        a.frozen=step==0;
        for(int k=0;k<1+(dest[1]!=dest[0]);k++){
            o={};o.t=step+lo;o.anch=lo;o.k=dest[k];
            a.shift(o.k);a.tick=o.t-1;
            for(int j=0;j<2;j++){
                a.oldAge=from[j];
                require(o.k>=from[j]&&o.k<=from[j]+2,"clock step");
                for(auto&z0:prev[j]){
                    int key=z0.k;
                    a.relay(key%W,key/W%Y,unpack(key/N),z0.a);
                }
            }
            a.advance();
            if(!step){
                o.t=0;
                for(auto &z0:atZero)a.start.add(z0.k,z0.a);
                o.t=lo;
            }
            now[k].clear();
            int count=step?int(prev[0].size()+prev[1].size()):int(atZero.size()+prev[0].size());
            for(int key:a.start.list)now[k].push_back({key,a.start.m[key]});
            row(a,count);
            a.start.drain([](int,int,int,A){});
        }
        if(dest[0]==dest[1])now[1].clear();
        swap(prev,now);from=dest;
    }
}
~~~~~~

<a id="src-clutch-py"></a>
## clutch.py

[回到本节](README.md)

~~~~~~python
"""Clock tests on the stationary mover and its relabelled descendants."""
from refine import *
def unit(program=constrained):
    a,b,c=program()
    # Only unlock a forced upward leg at a geometric ceiling. Optional
    # moving geometry has already been frozen at the current player read.
    a=change(a,'    Cell& at(int x,int f){','''    bool halt(int x,int f){
        if(f<=m.foot+5)return true;
        for(int body:{6,11})if(!m.rock(x,f,body)&&m.rock(x,f-1,body))return true;
        return false;
    }
    Cell& at(int x,int f){''')
    a=change(a,'(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)','halt(x,z)',2)
    # Before ignition the car is fixed. Side riders can be produced
    # either by entry/continuation of climb OR by the pre-gravity probe.
    a=change(a,'v.ready=normal(source)&&rate(source)<=3;', '''v.ready=normal(source)&&rate(source)<=3;
        if(frozen&&(options&8)){
            bool side=abs(x-68)<=2||abs(x-100)<=2;
            bool wall=!a.stand&&(m.rock(x-1,f,11)||m.rock(x+1,f,11));
            v.ready=v.ready&&((side&&(x<=68||x>=100))||wall);
        }''')
    # Keep an allowance for a deferred vX rewrite. A fresh upward attack
    # cannot also choose the ordinary directional ejection until stopped.
    a=change(a,'if(canL||canR||launch||align){','if(!up(source)&&(canL||canR||launch||align)){')
    # Closed ceiling streaks: first regular-velocity state after super
    # walljump cannot preserve its pre-WB velocity unless a new record
    # or another horizontal lift is present.
    a=change(a,'if(tick<=145)return h;','if(!frozen||!(options&16)||tick<=11)return h;')
    c=change(c,'h>=1966&&a.ready','h>=1966&&a.ready&&normal(q)')
    # Only 9 active days at most after the final static letter are
    # needed to consider all ignition dates not seen by a row of n.
    c=change(c,'while(a.tick<n){','while(a.tick<((opt&64)?hi:n)){')
    c=change(c,'require(cum>0,"empty");','if(cum==0)require(paid.empty(),"unseen seed");')
    # load per activation day by decreasing marginal resource.
    return a,b,c
if __name__=='__main__':price(unit)
~~~~~~

<a id="src-cues-py"></a>
## cues.py

[回到本节](README.md)

~~~~~~python
"""Analyze when an early motor claim becomes bogus. Not used to price dates."""
from refine import *
def targeted(day,opts=1):
    a,b,c=constrained()
    # End layer: record max y for each coarse vertical class and badge.
    # T-probe at the instant the fast control jumps from a coasting body.
    c=change(c,'while(a.tick<n){','while(a.tick<'+str(day)+'){')
    c=change(c,'a.advance();row();','''a.advance();
        int t=a.tick;
        int grid[79][8]{};
        for(auto key:a.start.list){
            int q0=unpack(key/N),h=2088-key/W%Y,x=3240+key%W;
            auto &s=a.start.m[key];
            auto j=grid[q0];
            j[0]=max(j[0],h);
            if(x>=3306)j[1]=max(j[1],h);
            if(x>=3309)j[2]=max(j[2],h);
            if(x>=3340)j[3]=max(j[3],h);
            if(s.ready&&x==3308)j[4]=max(j[4],h);
            if(h>=1960)j[5]=max(j[5],x);
            if(h>=1960&&x>=3305)j[6]=max(j[6],int(s.r));
            if(h>=1960&&x>=3305)j[7]=max(j[7],int(s.sr));
        }
        for(int q=0;q<79;q++)if(grid[q][0]){
            cout<<t<<' '<<q;
            for(auto u:grid[q])cout<<' '<<u;
            cout<<'\\n';
        }
        row();''')
    return run((a,b,c),['I',52,0,0,opts])
if __name__=='__main__':
    p=targeted(int(sys.argv[1]),int(sys.argv[2]))
    keep(D/('cues'+sys.argv[1]+'-'+sys.argv[2]+'.json'),p,True)
~~~~~~

<a id="src-drive-cpp"></a>
## drive.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
#include <limits>
#include <cstdio>
struct Card{int k; A a;int arrival;};
struct Row{
  int t, anchor, clock, phase, unroll;
  int peak,near,armY,armX,armX2,front,remote,shaft,far,before,end,overshoot;
  int high,record,live,highgate,recordgate,lowU,door,turn,peakU,roof;
  array<int,22> height;
  long long active,seeds;
};
Row o;
int cold=0;
vector<Card> paid;
vector<Row> archive;
static bool hit(int stage,int key,A a){
    if(o.t<=0)return false;
    int x=key%W+3240,h=2088-key/W%Y,q=key/N;
    if(!stage){
        o.peak=max(o.peak,h);
        o.active++;
        if(x>=3306&&x<=3342)o.near=max(o.near,h);
        if(x>=3340)o.front=max(o.front,h);
        if(x>=3400)o.remote=max(o.remote,h);
        if(x>=3420)o.shaft=max(o.shaft,h);
        if(x>=3445)o.far=max(o.far,h);
        o.high=max(o.high,int(a.r));o.record=max(o.record,int(a.sr));
        o.live=max(o.live,max(int(a.heat),int(a.tow)));
        if(x<3276||h>=2080)o.roof=1;
        o.turn=max(o.turn,x);
        if(cold && ((x>=3308&&x<=3340&&h==2016)||
          ((x==3308||x==3340)&&h<=2015&&h>=1966&&a.ready))){
            o.seeds++;
            o.armY=max(o.armY,h);
            (x<=3324?o.armX:o.armX2)=max((x<=3324?o.armX:o.armX2),h);
            if(o.t>=o.anchor-1&&o.t<=o.clock)paid.push_back({key,a,o.t});
        }
    }
    if(x>=3557){
        if(stage==1||stage==3){o.before=max(o.before,x);return false;}
        if(stage==2&&x<3588)return false;
        o.end=max(o.end,x);
        if(stage==2)o.overshoot++;
        int k=normal(q)?11:q==2?0:flat(q)?11+age(q):age(q);
        int cap=min(2063,h+(!stage?0:normal(q)?3:up(q)?5:4));
        o.height[k]=max(o.height[k],cap);
        o.door=max(o.door,cap);
        o.highgate=max(o.highgate,int(a.r));o.recordgate=max(o.recordgate,int(a.sr));
        return true;
    }
    return false;
}
static void eastern(int x,int f,int d,int end,A p){
    if(o.t>0 && end>=317 && f<=48){
        o.lowU=max(o.lowU,x+3240+d);
        o.peakU=max(o.peakU,max(int(p.r),int(p.sr)));
    }
}
static void bump(int){o.roof=1;}
static bool margin(int,int){return false;}
void row(){
    cout<<o.t<<' '<<o.anchor<<' '<<o.clock<<' '<<o.phase<<' '<<o.unroll
        <<' '<<o.peak<<' '<<o.near<<' '<<o.armY<<' '<<o.armX<<' '<<o.armX2<<' '<<o.front
        <<' '<<o.remote<<' '<<o.shaft<<' '<<o.far<<' '<<o.before<<' '<<o.end<<' '<<o.overshoot
        <<' '<<o.high<<' '<<o.record<<' '<<o.live<<' '<<o.highgate<<' '<<o.recordgate<<' '<<o.lowU
        <<' '<<o.door<<' '<<o.turn<<' '<<o.peakU<<' '<<o.roof<<' '<<o.active<<' '<<o.seeds;
    for(int z:o.height)cout<<' '<<z;
    cout<<'\n';
    archive.push_back(o);
}
struct Pos{int d,oldK,newK;};
int main(int argc,char**argv){
    require(argc==7,"map lane horizon start end options");
    Map m;ifstream in(argv[1]);m.read(in);
    char lane=argv[2][0];int n=atoi(argv[3]),lo=atoi(argv[4]),hi=atoi(argv[5]),opt=atoi(argv[6]);
    require(m.bx==3240&&m.by==-2088&&n<=85,"map");
    int foot=m.foot;m.foot=5;m.sy=195;m.gx=m.gy=-1000;
    auto obj=make_unique<Game>(m,n,32|8527940);
    Game&a=*obj;
    a.options=opt;
    a.first=1;
    a.start.exact=a.prepared.exact=a.swept.exact=a.bridge.exact=true;
    a.prepared.stage=1;a.swept.stage=2;a.bridge.stage=3;
    A z{};z.clk=1;z.down=500;z.rx=z.lx=z.cred=500;z.lease=12;
    if(lane=='R'){
        z.clk=12;a.start.add(adr(m.sx,160,1),z);
    }else{
        if(lane!='U')z.attack=18;
        if(lane!='A'){z.saveL(INF);z.saveR(INF);}
        for(int i=m.left;i<=m.right;i++)a.start.add(adr(i,foot,36),z);
    }
    cold=1;
    a.shift(0);a.frozen=true;
    while(a.tick<n){
        o={};o.t=a.tick+1;o.anchor=lo;o.clock=hi;o.phase=-1;o.unroll=-1;
        a.advance();row();
    }
    cold=0;
    // RELATIVE
    if(lo<=0)return 0;
    // n = absolute player index minus tick p of first detection by mover.
    // before t=p, seed previous poses; after t=p, also add p poses.
    o={};
    a.start.drain([](int,int,int,A){});
    using Deck=vector<Card>;
    array<Deck,2> prev,now;
    array<int,2> from={0,0};
    long long cum=0;
    a.frozen=false;
    for(auto &z0:paid)if(z0.arrival<hi)prev[0].push_back(z0);
    a.frozen=true;
    for(int step=0;step+lo<=n;step++){
        array<int,2> dest={clamp(step-8,0,30),clamp(step-7,0,30)};
        a.frozen=step==0;
        for(int k=0;k<1+(dest[1]!=dest[0]);k++){
            o={};o.t=step+lo;o.anchor=lo;o.clock=hi;o.phase=dest[k];o.unroll=step;
            a.shift(o.phase);
            a.tick=o.t-1;
            for(int j=0;j<2;j++){
                a.oldAge=from[j];
                require(o.phase>=from[j]&&o.phase<=from[j]+2,"phase");
                for(auto&z0:prev[j]){
                    int key=z0.k;
                    a.relay(key%W,key/W%Y,unpack(key/N),z0.a);
                }
            }
            a.advance();
            if(!step){
                o.t=0;
                for(auto &z0:paid)if(z0.arrival>=lo)a.start.add(z0.k,z0.a);
                o.t=lo;
            }
            now[k].clear();
            cum+=a.start.list.size();
            for(int key:a.start.list)now[k].push_back({key,a.start.m[key],0});
            a.start.drain([](int,int,int,A){});
            row();
        }
        if(dest[0]==dest[1])now[1].clear();
        swap(prev,now);from=dest;
    }
    require(cum>0,"empty");
    cout.flush();
}
~~~~~~

<a id="src-flight-cpp"></a>
## flight.cpp

[回到本节](README.md)

~~~~~~cpp
// 9b upward budgets in fixed local columns.
// Unverified pilot. Downward closure per X, stock and vertical code.
// Nonvertical horizontal sweeps are free but still must cross solid gaps.
#include <algorithm>
#include <array>
#include <cassert>
#include <vector>
#include <iostream>
#include <fstream>
using namespace std;
constexpr int L=3564,R=3876,X=R-L+1,F=2040,Y=148,H=2187000,U=2041000;
inline bool normal(int k){return k==11||(k>=22&&k<=31);}
inline int age(int k){return k<=11?k:(k-12)%10+1;}
inline bool up(int k){return k>=1&&k<=10;}
inline bool diag(int k){return k>=12&&k<=21;}
inline bool flat(int k){return k>=32&&k<=41;}
inline bool braked(int k){return k>=42;}
inline int idx(int k,int c,int d=0){
  int i=(k==11?0:k-21);
  return 2*(normal(k)?52+12*i+d:k)+c;
}
using Row=array<int,X>;
using Map=array<Row,2*(52+11*12)>;
struct Step{int clear,sup,ceil,wall,plate;};
Step cell[X][Y];
void init(istream& src){
    for(int i=0;i<X;i++){
        int next[5][Y]={};
        for(int a=0;a<5;a++){
            int n;src>>n;assert(src&&n>=0&&n<=200);
            while(n--){
                int v;src>>v;if(v<F)continue;
                assert(v<F+Y);next[a][v-F]=(a==4?v*1000:v*1000+1000);
            }
        }
        for(int j=0;j<Y;j++){
            if(j)for(int a=0;a<4;a++)next[a][j]=max(next[a][j],next[a][j-1]);
            int p=0;
            for(int g=j+1;g<=min(Y-1,j+15);g++)
                if(next[4][g]){assert(!p||next[4][g]==p);p=next[4][g];}
            cell[i][j]={max(U,next[0][j]),max(U,next[1][j]),max(U,next[2][j]),max(U,next[3][j]),p};
        }
    }
}
inline Step law(int i,int h){return cell[i][clamp(h/1000-F,0,Y-1)];}
inline int clip(int i,int h){return h?min(h,law(i,h).clear):0;}
inline int floorAt(int i,int h){return h?min(h,law(i,h).sup):0;}
inline int press(int i,int h){
    if(i+L<=3668&&h>=2118000)h=max(h,2121000);
    return h;
}
inline int drift(int i,int h,bool snap){
    if(!h)return h;
    int p=law(i,h).plate;
    if(!p)return h;
    return min(p+1000,h+((snap&&h>=p-6000)?7000:667));
}
int ledge(int h){
    for(int g:{2040,2048,2072,2088,2104,2112,2120,2128,2136,2144,2176}){
        if(h>=g*1000-4000&&h<g*1000+1000)return min(h+4001,g*1000+1000);
    }
    return h;
}
Map old,nxt;
int options,t;
inline void update(int&x,int y){if(x<y)x=y;}
void spread(Row& a){
    for(int x=1;x<X;x++)update(a[x],clip(x,a[x-1]));
    for(int x=X-2;x>=0;x--)update(a[x],clip(x,a[x+1]));
}
void fan(Row& u){
    // Permissive moving-car displacement before the player step.
    int mx=0;
    for(int i=0;i<=3668-L;i++)if(u[i]>=2076000)
        mx=max(mx,min(2126000,u[i]));
    if(mx)for(int i=0;i<=3668-L;i++)update(u[i],mx);
    for(int i=0;i<=3668-L;i++)u[i]=press(i,u[i]);
}
void follow(Row&u){
    if(t<9)return;
    for(int x=X-1;x>=0;x--){
        int h=u[x];
        if(!h)continue;
        for(int j=x+1;j<=min(X-1,x+8);j++){
            h=clip(j,h);update(u[j],h);
        }
    }
}
void side(Row& a,int x,int h){
    if(!h)return;
    for(int j=max(0,x-5);j<=min(X-1,x+5);j++)
        update(a[j],clip(j,h));
}
void emit(Row& a,int x,int h){
    update(a[x],clip(x,h));
}
int rise(int j){return min(2668,j*250+1);}
void propagate(int k,int c,int d,Row a){
    bool any=false;
    for(int h:a)if(h){any=true;break;}
    if(!any)return;
    int r=age(k);
    fan(a);
    for(int pay=0;pay<=int(!c&&r>=5&&d==0&&!up(k)&&!diag(k));pay++){
        int w=max(c,pay);
        Row b=a;
        if(pay)for(int i=0;i<X;i++)b[i]=floorAt(i,b[i]);
        follow(b);
        bool canSnap=k==0||flat(k);
        bool pure=k==0||up(k);
        bool more=k==0||(!normal(k)&&r<10);
        bool ordinary=normal(k);
        int base=r>=10?11:22+r;
        if(ordinary&&r==11&&w)for(int i=0;i<X;i++)if(b[i]){
            int f=drift(i,b[i],false);
            emit(nxt[idx(0,0)],i,f);
        }
        for(int i=0;i<X;i++)b[i]=drift(i,b[i],canSnap);
        if(pure&&more){
            int j=k+1;
            auto &z=nxt[idx(j,w)],&stop=nxt[idx(41+j,w)];
            for(int i=0;i<X;i++){
                int h=b[i];if(!h)continue;
                int v=h+4001;
                emit(z,i,v);
                int u=law(i,v).ceil;
                emit(stop,i,min(u,v));
                if(u>U)side(z,i,min(u+4001,v));
            }
        }
        if(braked(k)&&more){
            for(int i=0;i<X;i++)if(b[i])emit(nxt[idx(k+1,w)],i,b[i]);
        }
        if(more&&(k==0||diag(k)||flat(k))){
            auto z=b;spread(z);
            for(int i=0;i<X;i++){
                int h=z[i];if(!h)continue;
                if(!flat(k)){
                    int q=k==0?12:k+1;
                    int v=h+2830;
                    side(nxt[idx(q,w)],i,v);
                    emit(nxt[idx(q+20,w)],i,min(v,law(i,v).ceil));
                }
                if(!diag(k)){
                    int q=k==0?32:k+1;
                    side(nxt[idx(q,w)],i,ledge(h));
                }
            }
        }
        // Normal follow-up, or any dash exit. Allow instantaneous
        // choice of lower height in the same column at every stage.
        Row regular=b;
        spread(regular);
        for(int i=0;i<X;i++){
            int h=regular[i];if(!h)continue;
            int cut=d<=3?0:d-1;
            int v=h+2668;
            auto &stop=nxt[idx(base,w,0)];
            if(cut==0){
                side(stop,i,h+2001);
                if(flat(k)&&r==10)side(stop,i,ledge(h));
            }
            emit(stop,i,min(law(i,v).ceil,v));
            for(int j=max(1,cut);j<=11;j++)side(nxt[idx(base,w,j)],i,h+rise(j));
            if(cut>7)side(nxt[idx(base,w,7)],i,h+1751);
            if(cut>4&&!ordinary)side(nxt[idx(base,w,4)],i,h+876);
        }
    }
}
void trial(istream& src,int n,int left,int right){
    old={};
    for(int q=0;q<22;q++){
        int bound;src>>bound;
        if(!bound)continue;
        int g=max(U,bound*1000+500);
        for(int k=0;k<52;k++){
            if(q==0||q==11){if(k!=q)continue;}
            else if(age(k)!=age(q)||(!up(q)&&(up(k)||diag(k)||braked(k))))continue;
            for(int d=0;d<=(normal(k)?11:0);d++){
                auto& a=old[idx(k,1,d)];
                for(int x=left;x<=right;x++){
                    if((up(k)||!k||braked(k))&&x>3575)continue;
                    update(a[x-L],g);
                }
            }
        }
    }
    for(t=1;t<=n;t++){
        nxt={};
        for(int k=0;k<52;k++)for(int d=0;d<=(normal(k)?11:0);d++)for(int c=0;c<2;c++)
            propagate(k,c,d,old[idx(k,c,d)]);
        int m=0,best=-1,site=0,mm=0;
        for(int i=0;i<int(nxt.size());i++)for(int x=0;x<X;x++){
            int h=nxt[i][x];
            mm=max(mm,h);
            if(h>m&&3812<=x+L&&x+L<=3828){m=h;best=i;site=x+L;}
        }
        cout<<m<<' ';
        swap(nxt,old);
        if(m>=H||t==n){
            cout<<t<<' '<<best<<' '<<site<<' '<<mm<<'\n';
            break;
        }
    }
}
int main(int argc,char**argv){
    assert(argc==2);
    ifstream in(argv[1]);init(in);
    int n,a,b;
    while(in>>n>>a>>b>>options){
        assert(a>=L&&b<=R&&a<=b&&n>0&&n<=62);
        trial(in,n,a,b);
    }
}
~~~~~~

<a id="src-gallery-py"></a>
## gallery.py

[回到本节](README.md)

~~~~~~python
from chisel import *
def footage(model=barrel):
    a,b,c=model()
    c=change(c,'int cold=0,filterOpt=0;', '''int mono[9][9];
int cold=0,filterOpt=0;''')
    c=change(c,'        o.active++;','''        o.active++;
        int seg=x<3420?0:x<=3444?(h<2019?1:h<2026?2:h<2034?3:h<2041?4:h<2048?5:6):
              (h>=2048?7:8);
        if(x>=3410||seg==0){
            auto *p=mono[seg];p[0]=max(p[0],h);p[1]=max(p[1],int(a.r));p[2]=max(p[2],int(a.sr));
            p[3]=max(p[3],int(a.heat));if(a.heat)p[4]=max(p[4],int(a.amp));
            if(a.tow)p[5]=max(p[5],int(a.tow));
            if(stock(q)||a.clk>=16)p[6]=max(p[6],h);
            if(!up(q)&&!diag(q)&&!hot(q))p[7]=max(p[7],h);
            if(normal(q))p[8]=max(p[8],int(a.r));
        }''')
    c=change(c,'    archive.push_back(o);','''    archive.push_back(o);
    cout<<o.t<<' '<<o.phase;
    for(auto &seg:mono)for(int &k:seg){cout<<' '<<k;k=0;}
    cout<<'\\n';''')
    return a,b,c
def scoping(name,argv,prog=footage,write=True):
    v=run(prog(),argv)
    keep(D/(name+'.json'),v,write)
    w=v['body'][::2]
    show(dict(body=w))
    return v['body']
def bands(v,side=-1):
    for a,b in zip(v[::2],v[1::2],strict=True):
        if a[3]!=side and (side!=-2 or a[3]!=max(0,min(30,a[4]-7))):continue
        yield a,[b[2+i*9:2+i*9+9]for i in range(9)]
if __name__=='__main__':
    scoping(sys.argv[1],[sys.argv[2],*map(int,sys.argv[3:])])
~~~~~~

<a id="src-ghost-py"></a>
## ghost.py

[回到本节](README.md)

~~~~~~python
"""Shadow recording for the velocity-qualified version; traces are explanatory."""
from jet import *
def tracked(src):
    a=change(src,'if(i+L>=3572&&u[i]>=2077000)','if(u[i]>=2077000&&i+L>=3572)')
    if 'x+dx);j++)update(u[j],h);'in a:a=change(a,'x+dx);j++)update(u[j],h);','x+dx);j++)grow(u,j,h,x);')
    a=change(a,'    update(a[x],clip(x,h));\n    int u=','    pay(a,x,clip(x,h));\n    int u=')
    a=change(a,'Row regular=b,limited','Row regular=b;Row limited')
    a=change(a,'Row before=a;','Row before=a;auto local=tag;')
    a=change(a,'h=clip(i,h);update(a[i],h);','h=clip(i,h);if(a[i]<h){tag[i]=local[x];a[i]=h;}',2)
    a=change(a,'budget(regular,hop);budget(limited,min(hop,15));','''budget(regular,hop);auto full=tag;tag=before;budget(limited,min(hop,15));auto quick=tag;tag=before;''')
    a=change(a,'budget(wall,8);','budget(wall,8);auto wtags=tag;tag=full;')
    a=change(a,'if(line)side','''tag[i]=(j<=7?full[i]:(j==8?quick[i]:((options&4)&&d<8&&ordinary?wtags[i]:quick[i])));
                if(line)side''')
    a=change(a,'if(cut>7','tag[i]=full[i];if(cut>7')
    a=change(a,'            emit(stop,i,min(law(i,v).ceil,v));','''            tag[i]=v==h+1751?full[i]:(v==reach+2001?quick[i]:((options&4)&&d<8&&ordinary?wtags[i]:quick[i]));
            emit(stop,i,min(law(i,v).ceil,v));''')
    return track(a)
def ghosts(rows,src):
    a=run(('',graphics()+'\n'.join(' '.join(map(str,r)) for r in rows)+'\n',tracked(src)),[])['body']
    out=[]
    while a:
        n=a[0][-4];out.append(a[1:n+2][::-1]);a=a[n+2:]
    return out
if __name__=='__main__':
    p=ghosts([r0(2063,b=14),r0(2054,11,3564,3575,b=14)],jet())
    short(p[0]);short(p[1],False)
~~~~~~

<a id="src-index9-py"></a>
## index9.py

[回到本节](README.md)

~~~~~~python
"""Run physical all-source inspection at a cost horizon, then a family of
relative ignition day prisms. Raw ticket file is never fed to the game."""
from ratchet import *
import hashlib,gzip,os
def emit():
    a,b,c=movement()
    # The handoff does not use the provisional terminal brake or 3340 cap.
    return a,b,txt('clock.cpp')
def name9(k,n,mask):return f'pier-{k}{n}-{mask}'
def stem9(k,n,mask,lo,hi):return name9(k,n,mask)+(''if not lo else f'-{lo}_{hi}')
def report(a,u):
    z=u['rows']
    use=[r for r in z if r[9]]
    print(a,'armed',next((r[0]for r in z if r[3]),0),'top',next((r[0]for r in z if r[18]),0),
      'first',use[0][0]if use else '-',len(use),'diag',[max(r[i]for r in z)for i in [6,7,22,25]],
      [(r[0],r[8],r[9],r[13],max(r[11:13]))for r in use[:4]],'pv',z[-1][28],flush=True)
def grain(k,n,mask,pairs,write=False,program=emit,prefix=''):
    code=program()
    b0=name9(k,n,mask);new=prefix+b0
    root=D/(new+'.nodes.gz');arr=[]
    with tempfile.TemporaryDirectory(dir=D)as td:
        t=Path(td);g,q,dig=build(t,*code)
        knot=t/'tickets'
        if pairs[0][0]!=0:knot.write_bytes(gzip.decompress(root.read_bytes()))
        for lo,hi in pairs:
            tau=time.monotonic()
            args=[k,n,lo,hi,mask]
            try:z=wsl(g,q,knot,*map(str,args),timeout=532)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as err:
                text=str(err)+'\n'+str(err.stdout)[-2000:]+'\n'+str(err.stderr)[:2000]
                (D/('issue-'+str(time.time_ns())+'.txt')).write_text(text,encoding='utf8')
                raise
            if lo==0:
                if write:root.write_bytes(gzip.compress(knot.read_bytes(),4,mtime=0))
                need(gzip.decompress(root.read_bytes())==knot.read_bytes(),'stamps')
            rows=[list(map(int,r.split()))for r in z.splitlines()]
            u=dict(args=args,src=dig,tickets=sh(knot),rows=rows)
            stem=prefix+stem9(k,n,mask,lo,hi)
            print(round(time.monotonic()-tau,1),end=' ');report(stem,u)
            keep(D/(stem+'.json'),u,write);arr.append(u)
    return arr
def go(run):
    k,n,mask,*cases=sys.argv[1:]
    jobs=[list(map(int,s.split(':')))for s in cases if not s.startswith('--')]
    run(k,int(n),int(mask),jobs,'--write'in cases)
if __name__=='__main__':go(grain)
~~~~~~

<a id="src-invoice9-py"></a>
## invoice9.py

[回到本节](README.md)

~~~~~~python
"""Independent cover of all clock bins and local aperture offers.
A row is billed to the LOW end of its detection window, never to the day
giving the extra height or newest kick. Not an execution plan.
"""
from polarity9 import *
import bayq
from functools import cache
import copy
CONFIG={
    'I':(63,285,[(21,22),(23,25),(26,29),(30,34),(35,40),(41,55)]),
    'R':(40,284,[(13,19),(20,32)])
}
# T,xe,gMax,speed,options: inventory restored, fresh power 0..(mask>>8);
# only bit 16 restricts an inlet (ordinary movement). All roots integer.
BAYS=[
 [41,3564,2058,1140,53],
 [40,3576,2058,1565,53],
 [40,3578,2058,1324,37],
 [39,3582,2058,2005,293],
 [38,3604,2059,2300,293],
 [37,3620,2063,3000,549],
 [35,3868,2063,32767,3109]
]
def pier(k,lo=0,hi=0):
    n,mask,_=CONFIG[k]
    return D/('db-'+stem9(k,n,mask,lo,hi)+'.json')
def bay(k):return D/('full-'+'-'.join(map(str,k))+'.json')
def dig(p):return [hashlib.sha256(z.encode()).hexdigest()for z in p]
@cache
def masks():return dig(balanced9()),dig(bayq.full())
def bank(k):
    name=pier(k)
    p=name.with_suffix('.nodes.gz');z=read(name)
    word=gzip.decompress(p.read_bytes())
    need(hashlib.sha256(word).hexdigest()==z['tickets'],'ticket provenance')
    items=iter(word.splitlines());n,m,g=CONFIG[k]
    need(next(items).decode()==f'{n} {k} {m}','ticket identity')
    nt=0
    for t in range(1,n+1):
        tag,count=map(int,next(items).split())
        need(t==tag and count==z['rows'][t-1][4]and 0<=count<=z['rows'][t-1][3],'ticket extent')
        for i in range(count):
            p=list(map(int,next(items).split()))
            need(len(p)==33 and 0<=p[0]<79*216*360 and min(p[1:])>=0 and max(p[1:])<=65535,'ticket fields')
            need(all(p[j]<=p[25+a]for a,j in enumerate([3,4,9,10,11,12,13,14])),'raw/usable')
            x,h=p[0]%360+3240,2088-p[0]//360%216
            need(3308<=x<=3340 and(h==2016 or x in (3308,3340) and 1966<=h<2016),'ticket location')
        nt+=count
    need(next(items,None)is None,'extra tickets')
    return dict(count=nt,id=z['tickets'])
def extent(k,lo,hi,v):
    n,mask,_=CONFIG[k]
    need(v['args']==[k,n,lo,hi,mask]and v['src']==masks()[0],'motor program')
    need(v['tickets']==read(pier(k))['tickets'],'ticket match')
    dates=[]
    if not lo:dates=[[t,0,-1]for t in range(1,n+1)]
    else:
        for i in range(n+1-lo):
            for pos in sorted({max(0,min(30,i-u))for u in(7,8)}):
                dates.append([lo+i,lo,pos])
    rows=v['rows']
    need([r[:3]for r in rows]==dates and all(len(r)==139 for r in rows),'both orders')
    for r in rows:
        need(not any(r[i]for i in [6,22,25])and r[7]<3588 and r[15]<2080,'motion margins')
        need(r[3]>=r[4]>=0 if not lo else r[3]==0,'activation')
        need(not r[14]or r[8]>=3588 and 0<r[12]<=24000,'pre sweep')
        need(r[9]<=2063 and r[10]<=3596 and r[13]<=10 and r[28]>=1,'frontier')
        c=[r[i:i+5]for i in range(29,139,5)]
        need([max(q[i]for q in c)for i in range(4)]==r[9:12]+[r[13]]and
              sum(q[4]for q in c)==r[26],'census')
        need(all(u==[0]*5 or u[4]>0 and 2026<=u[0]<=2063 and 3557<=u[1]<=3596 for u in c),'lanes')
    need(rows[-1][28]>=1000,'work')
    return [k,lo,hi,len(rows),rows[-1][28],max(z[7]for z in rows),sum(z[26]for z in rows),
            next((r[0]for r in rows if r[9]),0)]
def beam(v,args):
    n,x,h,u,o=args
    need(v['args']==args and v['src']==masks()[1],'receiver program')
    need(x<=3868 and h<=2063 and (u<=24000 or u==32767)and o&255 in (53,37),'receiver settings')
    rows=v['body']
    need([a[0]for a in rows]==list(range(1,n+1))and n<=44 and all(len(a)==19 for a in rows),'all 9b days')
    for a in rows:
        need(not any(a[i]for i in(1,2,3,14,15))and a[9]<2187,'portal margin')
        need(a[13]<2188 and a[16]<=13,'upper truncation')
    need(rows[-1][-1]>=1000000,'traced cells')
    return [*args,max(a[9]for a in rows),max(a[10]for a in rows),max(a[17]for a in rows),rows[-1][-1]]
def handoff(schedules=None):
    c=CONFIG if schedules is None else schedules
    jobs=[];entries=[];origins={};arrival=[];spans=[]
    for k,(n,mask,windows) in c.items():
        start=read(pier(k));first=next(x[0]for x in start['rows']if x[3])
        p=[t for l,h in windows for t in range(l,h+1)]
        need(p==list(range(windows[0][0],n-8+1))and min(p)<=first and min(p)+67>n,'phase cover')
        origins[k]=[first,min(p),n-8]
        # Explicitly cover both observations, including the last date
        # whose first move could precede the final read.
        for r in start['rows']:
            if r[3]:
                for t in (r[0],r[0]+1):
                    need(t in p or t+8>n,'unpriced passenger')
        for lo,hi in [(0,0),*windows]:
            a=read(pier(k,lo,hi));jobs.append(extent(k,lo,hi,a))
            for r in a['rows']:
                if not r[9]:continue
                need(k=='I','first reboot')
                if r[0]<=62:
                    # An unrepresented oversized main move can only
                    # occur through the far quote. Add five for correction.
                    right=max(3564,r[10],r[8]+5 if r[14]else 0)
                    need(right<=3715,'high respawn')
                    spans.append([lo,hi,r[0],r[2],right])
                for i in range(22):
                    ht,x,u,w,ct=r[29+i*5:34+i*5]
                    if not ct:continue
                    if r[14]:
                        x=max(x,r[8]+5)
                        u=max(u,r[12])
                    tag=[lo,hi,r[0],r[2],i]
                    ent=[max(3564,x),ht,u+3,w,int(i==11)]
                    entries.append(tag+ent)
                    if r[0]<61:arrival.append(tag+ent)
    need(entries and min(r[2]for r in entries)==55 and max(CONFIG['I'][0],61)==63,'first gate')
    return dict(rows=jobs,heads=origins,offers=arrival,all=len(entries),respawn=spans)
def buys(v,receipts=BAYS):
    need(receipts[-1]==[35,3868,2063,32767,3109],'broad inlet')
    s=[]
    for r in v['offers']:
        l,h,t,k,i,x,z,u,w,ordinary=r
        yes=[m for m,(n,b,y,p,opt) in enumerate(receipts)
             if x<=b and z<=y and u<=p and w<=opt>>8 and (ordinary or not(opt&16))]
        need(bool(yes),'uncovered')
        j=max(yes,key=lambda m:receipts[m][0])
        cost=t+1+receipts[j][0]
        need(cost>=97,'handoff price')
        s.append([j,cost])
    minimum=min(r[1]for r in s)
    need(all(any(x[0]==j for x in s)for j in range(len(receipts)-1)),'useless receiver')
    n=61+receipts[-1][0]+1
    need(min(minimum,n)==97,'late')
    return dict(pairs=s,minimum=minimum,late=n)
if __name__=='__main__':
    for k in CONFIG:print(k,bank(k))
    z=handoff();print(z['rows'],len(z['offers']))
    q=buys(z);print('cover',q['minimum'])
    for a in BAYS:print(beam(read(bay(a)),a))
~~~~~~

<a id="src-jet-py"></a>
## jet.py

[回到本节](README.md)

~~~~~~python
"""Bound the X budget of actions where vertical rise encumbers X."""
from archway import *
def jet(extra=0):
    a=strip(extra&1)
    a=change(a,'void fan(Row& u){','''void budget(Row& a,int e){
    if(e>=X){spread(a);return;}
    Row before=a;
    for(int x=0;x<X;x++){
        int h=before[x];if(!h)continue;
        for(int i=x+1;i<=min(X-1,x+e);i++){h=clip(i,h);update(a[i],h);}
        h=before[x];
        for(int i=x-1;i>=max(0,x-e);i--){h=clip(i,h);update(a[i],h);}
    }
}
void fan(Row& u){''')
    a=change(a,'Row regular=b;\n        spread(regular);','''Row regular=b,limited=b,wall=b;
        int hop=up(k)||braked(k)?8:(d>=8?21:X);
        budget(regular,hop);budget(limited,min(hop,15));
        for(int i=0;i<X;i++)if(wall[i])wall[i]=min(wall[i],law(i,wall[i]).wall);
        budget(wall,8);''')
    a=change(a,'int v=h+2668;\n            auto &stop','''int reach=limited[i];
            int strong=reach;
            if((options&2)&&!up(k)&&!braked(k)&&!ordinary)strong=0;
            if((options&4)&&d<8&&ordinary)strong=wall[i];
            int v=max({h+1751,reach+2001,strong+2668});
            auto &stop''')
    a=change(a,'for(int j=max(1,cut);j<=11;j++)side(nxt[idx(base,w,j)],i,h+rise(j));',
    '''for(int j=max(1,cut);j<=11;j++){
                int line=j<=7?h:j==8?reach:strong;
                if(line)side(nxt[idx(base,w,j)],i,line+rise(j));
            }''')
    a=change(a,'if(!h)return;\n    for(int j=max(0,x-5);j<=min(X-1,x+5);j++)\n        update(a[j],clip(j,h));','''if(!h)return;
    update(a[x],clip(x,h));
    int u=min(h,law(x,h).wall+5001);
    if((options&8)&&x>3688-L&&x<3794-L)return;
    for(int j=max(0,x-5);j<=min(X-1,x+5);j++)update(a[j],clip(j,u));''')
    # ceiling turns allowed to affect downward slides at support edges too
    return a
if __name__=='__main__':
    z=smoke()[:3]
    for i in (0,2,6,14):print(i,flush=True)
    v=quick(jet(),[q[:3]+[i]+q[4:]for i in (0,2,6,14)for q in z])
    print([a[-4]for a in v])
~~~~~~

<a id="src-latch-py"></a>
## latch.py

[回到本节](README.md)

~~~~~~python
"""Remember whether Climb was entered, instead of resetting near every wall."""
from toll import *
def latch():
    a,b,c=unit()
    a=change(a,'if(tick==11&&(options&1)){','if(tick==6&&(options&1)){')
    a=change(a,'*w=min<int>(750,*w);','''*w=min<int>(337,*w);
                p.r=min<int>(289,p.r);p.l=min<int>(289,p.l);''')
    a=change(a,'if(v.wake)v.wake++;','v.wake=0;')
    a=change(a,'v.ready=normal(source)&&rate(source)<=3;',
               'v.ready=source<2||p.wake;')
    a=change(a,'if(!up(source)&&(canL||canR||launch||align)){','if(!up(source)&&(canL||canR||launch||align||p.wake)){')
    a=change(a,'k<=3&&(a.near||p.tow||(first&&f>=65&&f<=129&&x>=55&&x<=114+dist))',
               'k<=3&&p.wake',3)
    a=change(a,'                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);',
             '''                    if(p.wake&&k<=3&&(a.wall||p.tow))z.wake=1;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    z.wake=0;''')
    a=change(a,'            z.down=1000;\n            for(int i=1;i<=2;i++){',
             '''            z.down=1000;z.wake=1;
            for(int i=0;i<=2;i++){''')
    # horizontal entry with negative speed impossible, vertical may be
    # an unblocked drop from rest or up to 0.2*240 in the entry read.
    a=change(a,'                z.cred=i==1?1000:max(500,int(p.cred));',
             '''                if(m.rock(x,f-i,11))continue;
                z.cred=i==1?1000:max(500,int(p.cred));''')
    a=change(a,'                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);',
             '''                    if(!at(u,f-i).stand&&
                       (m.rock(u-1,f-i,11)||m.rock(u+1,f-i,11))){
                        climb.emplace_back(adr(u,f-i,charge),z);
                        if(!at(u,f-i+1).inside){
                            A w=z;w.cred=1000;w.fall=50;
                            climb.emplace_back(adr(u,f-i+1,charge),w);
                        }
                    }''')
    return a,b,c
if __name__=='__main__':trade(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),lambda:catalog(latch))
~~~~~~

<a id="src-ledger-lean"></a>
## Ledger.lean

[回到本节](README.md)

~~~~~~lean
-- No premise that equal abstract labels have equal optimal suffixes.
-- Each room checker must cover every PHYSICAL edge separately.
def clock (i : Nat) (pre : Bool) := min 30 (i - (if pre then 7 else 8))
theorem clocks (i : Nat) (a b : Bool) :
    clock i a ≤ clock (i+1) b ∧ clock (i+1) b ≤ clock i a + 2 := by
  cases a <;> cases b <;> simp only [clock, Bool.false_eq_true, ↓reduceIte] <;> omega
theorem invoice {lo p hi d stop : Nat}
    (l : lo ≤ p) (u : p ≤ hi) (e : p+d ≤ stop) :
    lo + d ≤ stop ∧ lo+d ≤ p+d ∧ p+d ≤ hi+d := by omega
theorem twoStarts {p t lo hi : Nat} (l : lo ≤ p) (h : p ≤ hi)
    (e : t = p ∨ t+1 = p) :
    (lo ≤ t ∧ t ≤ hi) ∨ (lo-1 ≤ t ∧ t < hi) := by omega
theorem staticCase {p stop : Nat} (f : 8 ≤ stop) (a : stop - 8 < p)
    {t : Nat} (v : t ≤ stop) (pre : Bool) :
    t < p + 8 ∧ clock (t - p) pre = 0 := by
  cases pre <;> simp only [clock, Bool.false_eq_true, ↓reduceIte] <;> omega
theorem forwardWindow {lo p i k : Nat} (l : lo ≤ p) (h : p+i ≤ k) (r : k < lo + 67) :
    i < 67 := by omega

-- A raw record and an eligible one. A cancellation lowers only the latter.
structure Bank where
  raw : Nat
  net : Nat
def high (a b : Bank) : Bank := ⟨max a.raw b.raw, max a.net b.net⟩
def bounds (b : Bank) (r v : Nat) : Prop := r ≤ b.raw ∧ v ≤ b.net
def ceiling (a : Bank) (c : Nat) : Bank := ⟨a.raw, min a.net c⟩
def shift (a : Bank) (save : Nat) : Bank := ⟨max a.net save, max a.net save⟩
theorem afterSign {a : Bank} {r v c : Nat} (k : bounds a r v) (e : v ≤ c) :
    bounds (ceiling a c) r v := by
  unfold bounds ceiling at *
  dsimp only; omega
theorem join {a b : Bank} {r v : Nat} (k : bounds a r v ∨ bounds b r v) :
    bounds (high a b) r v := by
  unfold bounds high at *
  dsimp only; omega
theorem advance {a : Bank} {r v z u w : Nat} (k : bounds a r v)
    (h : u ≤ v ∨ u ≤ z) (t : w ≤ u) :
    bounds (shift a z) u w := by
  unfold bounds shift at *
  dsimp only; omega
theorem camera {a : Bank} {r v w : Nat} (k : bounds a r v) (t : w ≤ r + 3) :
    w ≤ a.raw + 3 := by
  unfold bounds at k; omega
theorem cannotRewriteRaw : ¬bounds (ceiling ⟨623,623⟩ 520) 623 623 ∧
    bounds (ceiling ⟨623,623⟩ 520) 623 0 := by
  unfold bounds ceiling; dsimp only; omega
theorem impulseCheck : (170 + 250) * 1201 ≤ 520000 ∧
    (170 + 250 + 250) * 1201 ≤ 900000 ∧
    280 * 1201 ≤ 337000 ∧ 240 * 1201 ≤ 289000 := by decide

structure Offer where
  t : Nat
  x : Nat
  g : Nat
  u : Nat
  heat : Nat
  kind : Nat
structure Receiver where
  n : Nat
  x : Nat
  g : Nat
  u : Nat
  heat : Nat
  ground : Bool
def accepts (a : Offer) (b : Receiver) : Bool :=
  decide (a.x ≤ b.x ∧ a.g ≤ b.g ∧ a.u ≤ b.u ∧ a.heat ≤ b.heat ∧
          (b.ground = false ∨ a.kind = 11) ∧ 97 ≤ a.t + 1 + b.n)
def good (rs : List Receiver) (a : Offer) : Bool :=
  rs.any (accepts a)
theorem short {rs : List Receiver} {os : List Offer}
    (ok : os.all (good rs) = true)
    {a : Offer} (use : a ∈ os)
    {t n : Nat} (time : a.t ≤ t)
    (tails : ∀ b ∈ rs, accepts a b = true → b.n < n) :
    97 ≤ t + n := by
  have yes := (List.all_eq_true.mp ok) a use
  obtain ⟨b,h,k⟩ := List.any_eq_true.mp yes
  have lt := tails b h k
  unfold accepts at k
  have prices := of_decide_eq_true k
  omega
theorem long {t n : Nat} (t0 : 61 ≤ t) (h : 35 < n) : 97 ≤ t+n := by omega
theorem rebuild (t m n : Nat)
    (h : (55 ≤ t ∧ 18 ≤ n) ∨ (55 ≤ t ∧ 3 ≤ m ∧ 14 ≤ n) ∨
         (63 ≤ t ∧ 8 ≤ n)) : 97 ≤ t + m + 26 + n := by omega
theorem firstRebuild (t n : Nat)
    (h : (41 ≤ t ∧ 36 ≤ n) ∨ (41 ≤ t ∧ 26+8 ≤ n)) :
    97 ≤ 26 + t + n - 2 := by omega
theorem longer (cost : Nat)
    (h : 148+21+16-4 ≤ cost ∨ 148+55-2 ≤ cost ∨ 185 ≤ cost) : 181 ≤ cost := by omega
theorem beforeEleven {p x : Nat} (h : (97+80 ≤ p ∧ 178 ≤ x) ∨ (181 ≤ p ∧ 174 ≤ x)) :
    355 ≤ p+x := by omega
theorem chapter {pre u : Nat} (p : 1371 ≤ pre)
    (b : (355 + 353 + 47 ≤ u) ∨ (355 + 400 ≤ u) ∨
          (177 + 582 ≤ u) ∨ (163 + min 642 628 ≤ u)) :
    2126 ≤ pre + u := by omega
theorem deltaCheck : 2126*17 = 36142 ∧ 2887*17 = 49079 ∧ 2887-2126 = 761 ∧
    (1371+163+min 642 628)*17=36754 := by decide
~~~~~~

<a id="src-logic9-py"></a>
## logic9.py

[回到本节](README.md)

~~~~~~python
"""Lean checks conditional ledger, including every early receiver assignment."""
from assay9 import *
import re
def angle(xs):return '⟨'+','.join(map(str,xs))+'⟩'
def statement(z):
    out='import Init\nset_option maxRecDepth 16000\nset_option maxHeartbeats 60000000\nnamespace Cam\n'
    out+=txt('Ledger.lean')
    out+='def bays : List Receiver := [\n  '+',\n  '.join(angle([n,x,g,u,m>>8,str(bool(m&16)).lower()])for n,x,g,u,m in BAYS)+'\n]\n'
    tags=[]
    a=z['transfers']['offers']
    for first in range(0,len(a),32):
        name='batch'+str(first)
        part=a[first:first+32]
        out+='def '+name+' : List Offer := [\n  '+',\n  '.join(angle([t,x,g,u,w,i])for l,h,t,k,i,x,g,u,w,normal in part)+'\n]\n'
        out+=f'theorem {name}Check : {name}.length = {len(part)} ∧ {name}.all (good bays) = true := by decide\n'
        tags.append(name)
    names=re.findall(r'^theorem (\w+)',out,re.M)
    out+=''.join('#print axioms '+j+'\n'for j in names)+'end Cam\n'
    need(len(tags)==10,'batches')
    return out,names
def lean(z,write=False):
    out,names=statement(z);f=D/'Cam.lean'
    if write:f.write_bytes(out.encode())
    need(f.read_bytes()==out.encode(),'logic')
    proc=subprocess.run([P.parent/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-j3','-DwarningAsError=true',f],
        capture_output=True,encoding='utf8',timeout=240)
    report=proc.stdout.strip().splitlines()
    if proc.returncode or proc.stderr or len(report)!=len(names):
        log=D/('proof-'+str(time.time_ns())+'.log')
        log.write_text(proc.stdout+'\n'+proc.stderr,encoding='utf8')
        print(log.name,proc.stdout[:1450],proc.stderr[:200]);raise ValueError('Lean')
    for n,row in zip(names,report,strict=True):
        need(row.startswith("'Cam."+n+"' ")and 'sorryAx'not in row and 'ofReduceBool'not in row,n)
        if n.endswith('Check'):need('does not depend on any axioms'in row,n)
    return dict(count=len(names),report=report)
if __name__=='__main__':print(lean(solve(),'--write'in sys.argv)['count'])
~~~~~~

<a id="src-mechanic-py"></a>
## mechanic.py

[回到本节](README.md)

~~~~~~python
from cam import *
def splice(t,l,r,u):
    x=t.index(l);y=t.index(r,x+len(l));need(x<y,'splice')
    return t[:x]+u+t[y:]
def timetable():
    a,b,c=base()
    a=change(a,'int limit=136;','int car=0;')
    a=change(a,'if(limit<24&&Box{72+limit,72,24-limit,40}.hits(x,f,h))return true;',
          'if(Box{72+car,72,24,40}.hits(x,f,h))return true;')
    a=change(a,'int first=0,','''int oldAge=0,ageNow=0,options=0;
    bool frozen=false;
    void shift(int k){
        require(k>=0&&k<=30,"location"); ageNow=k;
        if(span(k)==m.car)return;
        m.car=span(k);dist=m.car;
        rebuild();
    }
    int first=0,''')
    a=splice(a,'        if(!p.wake && ((x>=68','        // Even when the main','')
    a=splice(a,'        if((mode&64)&&f>=73','        int east=p.rx','')
    a=splice(a,'        int J=phase(p);','        int E=(1201','''        int J=ageNow;
        bool sample=!frozen&&f>=71&&f<=123&&x>=64+m.car&&x<=104+m.car;
        int L=max(p.heat?int(p.amp):0,sample?credit(J):0);
''')
    a=splice(a,'        int k0=phase(p);','        if(!in&&!p.tow)', '''        int k0=ageNow;
        int dx=span(k0)-span(oldAge);
        int towstep=dx;
        bool in=dx>0&&(x>=64+span(oldAge)&&x<=104+span(k0)&&f>=69&&f<=124);
''')
    a=splice(a,'        if(first){\n            int k=max(0,min(tick-first','            start.drain(','''        if(first){
''')
    return a,b,txt('drive.cpp')
fields='t anchor clock phase unroll peak near armY armX armX2 front remote shaft far before end overshoot high record live highgate recordgate lowU door turn peakU roof active seeds'.split()
def show(v):
    z=v['body'];n=len(z);assert all(len(i)==51 for i in z)
    for j in (7,8,9,10,11,12,13,23):
        print(fields[j],next((row[0]for row in z if row[j]),0),end=' ')
    print('max',max(k[26]for k in z),max(k[14]for k in z))
def test(l,n,a=0,b=0,opt=0,write=None,mod=timetable):
    v=run(mod(),[l,n,a,b,opt]);show(v)
    if write:keep(D/(write+'.json'),v,True)
    return v
if __name__=='__main__':
    test(sys.argv[1],*map(int,sys.argv[2:6]),write='trial-'+sys.argv[1]+sys.argv[2])
~~~~~~

<a id="src-metered-py"></a>
## metered.py

[回到本节](README.md)

~~~~~~python
"""One-step player/vehicle inclusion witnesses. Canonical from raw
chapter start; variants are actual button prefixes in the same room.
No synthesis or alteration of player variables is sent to any engine."""
from official9 import *
import bayq
from touch11 import dk,film
from collections import Counter
def emit_player(p,t,old,left):
    q=dk.sl.extended(p,t,old[:26] if old else None)
    x0,y0=p['climbHopSolidPosition'];force=p['forceMoveXTimer']
    age=math.ceil(max(0,p['liftSpeedTimer'])*60)
    amp=math.ceil(min(250,max(0,p['lastLiftSpeed'][0],p['currentLiftSpeed'][0]))) if age else 0
    climb=int(left and p['StateMachine.State']==1)
    side=int(left and (climb or p['climbTriggerDir']!=0))
    tether=(3312<=x0<=3448 and y0==-2016 if left else 3576<=x0<=3640 and y0==-2120)
    tow=math.ceil(force*60)if p['forceMoveX']==0 and force>0 and tether else 0
    direction=0
    if left:
        v=p['Speed'][0]
        if p['wallBoostTimer']>0 and p['moveX']==p['wallBoostDir']:
            v=p['moveX']*130
        direction=(v>0)-(v<0)
    return [*q,tow,age,climb,side,amp,direction]
def words(n):
    T,base,digest=dk.sl.root()
    left=n=='9'
    p=film.D/(n+'.state');d=read(p)
    body=T[13 if left else 14]
    t0=1837 if left else 1968
    need(body==read(film.D/(n+'.plan'))['inputs'],'prefix')
    player=next(w for w in d['entities']if w['type']=='Celeste.Player')
    state=next(w['f']['state']for w in player['c']if w['type']=='Monocle.StateMachine')
    root={**player['f'],'StateMachine.State':state}
    off=d['frame']-read(film.START)['frame']
    need(base['times'][off-1]==170000*t0 and [d['frame'],'entered',n]in base['events'],'native')
    initial=emit_player(root,0,None,left)
    raw=film.sim.expand(body)
    keys=['','R','L','U','D','R,G','L,G','R,J,K','L,J,K','G,J,K','R,G,J,K','L,G,J,K',
       'D,R,X','U,R,Z','L,D,X,J','R,G,U,X','R,Z,J','U,X','L,U,X','L,G,U','R,G,U']
    def job(i,suffix):
        return dict(inputs=film.sim.compress(raw[:i]+suffix),time=True,track=['ZipMover'],player=True,rows='last',stop_on_room=False)
    groups=[]
    for i,word in enumerate(raw):
        if base['times'][off+i]==base['times'][off+i-1]:continue
        t=base['times'][off+i]//170000-t0
        for j,b in enumerate(dict.fromkeys([word]+keys)):
            groups.append((t,i,j,job(i,[b])))
    packs=[dict(batch=[a[-1]for a in groups[i:i+80]])for i in range(0,len(groups),80)]
    z=film.runs([dict(state=dk.LF.wslpath(p))]+packs)[1:]
    rows=[];past=[initial];wakes=[];trace=[];meters=[];adjust=Counter();contacts=[]
    pr=s.chart()[0]
    for (t,i,j,k),r in zip(groups,(v for pack in z for v in pack['results']),strict=True):
        need(r['ok']and not r.get('warnings'),'engine')
        if not j:need(base['frames'][off+i]==r['frames'][-1]and r['time']==170000*t,'paid path')
        if r['transitioning']or r['stop']=='death':
            adjust['room'if r['transitioning']else'death']+=1;continue
        need(r['stop']=='done'and r['time']==170000*t,'stamp')
        old=past[t-1];pl=r['player'];a=emit_player(pl,t,old,left)
        if left:
            m=next(iter(r['tracked'].values()))[-1][1]-3312
            need(m==pr[min(30,max(0,t-48))],'moving stone')
            x,y=pl['Position']
            if 3308<=x<=3340 and (y==-2016 or x in(3308,3340)and -2016<y<=-1966 and a[-3]):contacts.append(t)
        else:
            m=next(iter(r['tracked'].values()))[-1][1]-3576
            need(m==0,'9b stationary control')
        if not j:
            need(len(past)==t,'ruler')
            past.append(a);trace.append(m)
            if left and contacts and contacts[-1]==t:wakes.append(t)
            if a[-2]:meters.append([t,a[-2]])
        rows.append((tuple([0]+old[1:]),tuple(a)))
    need(len(trace)==(90 if left else 63)and(not left or wakes[0]==41 and meters[0][0]>=49),'recognized')
    rows=sorted(set(rows),key=lambda z:(z[1][0],z))
    return dict(key=n,t0=t0,digest=digest+[sh(p)],pairs=len(rows),sent=len(groups),labels=dict(adjust),zipped=trace,
                first=wakes[0] if left else 0,wallet=meters,start=initial),rows
if __name__=='__main__':
    for n in ('9','9b'):
        v,r=words(n)
        print(n,v['pairs'],v['sent'],v['labels'],v['first'],v['wallet'][:2],r[0][0][-7:])
~~~~~~

<a id="src-negative9-py"></a>
## negative9.py

[回到本节](README.md)

~~~~~~python
"""Remember failures instead of weakening the regression check."""
from assay9 import *
import repaid
import pulse
BAD=[40,3578,2058,1565,37]
def raw(write=False):
    rows=txt('diagnose.log').splitlines()
    need(len(rows)==10 and rows[0].endswith('after 99')and rows[5].endswith('after 94'),'first reports')
    out=[]
    for j,(name,opt,fn)in enumerate((('9',285,certified9),('9b',45,bayq.full))):
        _,v=pulse.words(name)
        sample=pulse.probe(name,v,opt,fn,expected='\n'.join(rows[5*j:5*j+5]))
        need(sample[2]==[99,94][j],'first failure')
        print(name,sample[2],flush=True)
        out.append(sample)
    keep(D/'counter.json',out,write)
    return out
def paid():
    c=read(D/'counter.json')
    need([x[:3]for x in c]==[['9',285,99],['9b',45,94]],'initial failure')
    a=read(D/'repayment.json')
    need([z['paid']for z in a['cases']]==[[1858,3298,-1958,-130,-105,209.70563,.0433333,0,-1,1],
         [1996,3834,-2095,-130,-105,622.3336,.0433333,0,-1,1]],'raw reversal')
    need(len(a['keys'])==21 and all(len(z['readings'])==21 and all(v[6]<=0 for v in z['readings'])for z in a['cases']),'next check')
    f=read(D/'film.json')
    need([v['pairs']for v in f]==[438,214]and all(v['pairs']==v['check']['rows']for v in f),'local tests')
    need([u['first'] for u in f]==[41,0]and f[0]['wallet'][0][0]>=49,'contact')
    return dict(pulse=f,raw=c,fromOrigin=a)
def stress(p):
    failures=[]
    def must(name,err,fn):
        try:fn()
        except ValueError as v:
            if str(v)!=err:raise
        else:raise ValueError('mutation survived '+name)
        failures.append([name,err])
    def clone(t,at,value):
        v=copy.deepcopy(t);k=v
        for i in at[:-1]:k=k[i]
        k[at[-1]]=value
        return v
    def split(w):return lambda:handoff(dict(CONFIG,I=(63,285,w)))
    windows=CONFIG['I'][2]
    for name,w in [('late',[(22,22),*windows[1:]]),('gap',windows[:3]+windows[4:]),('overlap',[(21,23),*windows[1:]]),('end',windows[:-1])]:
        must(name,'phase cover',split(w))
    k=read(pier('I',21,22))
    for j,(field,err,val)in enumerate([(0,'both orders',20),(2,'both orders',4),(6,'motion margins',1),
        (7,'motion margins',3588),(22,'motion margins',1),(25,'motion margins',1),(13,'frontier',11),(15,'motion margins',2080),
        (9,'frontier',2064),(11,'census',24)]):
        must('cart'+str(field),err,lambda:extent('I',21,22,clone(k,['rows',0,field],val)))
    t=p['transfers']
    for j in range(6):
        must('remove'+str(j),'handoff price',lambda:buys(t,BAYS[:j]+BAYS[j+1:]))
    must('all beyond','broad inlet',lambda:buys(t,clone(BAYS,[-1,3],24000)))
    must('first wave','handoff price',lambda:buys(t,clone(BAYS,[0,0],40)))
    must('lift duration','handoff price',lambda:buys(t,clone(BAYS,[3,4],37)))
    a=BAYS[0];r=read(bay(a))
    for j in (1,2,3,9,14,15):
        must('portal'+str(j),'portal margin',lambda:beam(clone(r,['body',-1,j],2187),a))
    must('phase loss','all 9b days',lambda:beam(clone(r,['body'],r['body'][:-1]),a))
    mix=read(bay(BAD))
    must('joint data','portal margin',lambda:beam(mix,BAD))
    need(mix['body'][-1][1]==136 and mix['body'][-1][9]==2187 and all(not z[1]for z in mix['body'][:-1]),'ablation')
    j=clone(p['reset'],['fees',2],96);m=clone(p['other'],['prices',0],180)
    must('reset','total',lambda:cost(p,j,p['other']))
    must('detour','total',lambda:cost(p,p['reset'],m))
    return dict(mutations=failures,mix=BAD,end=mix['body'][-1])
if __name__=='__main__':
    if '--raw'in sys.argv:raw('--write'in sys.argv)
    else:
        z=stress(solve());print(len(z['mutations']),z['end'])
~~~~~~

<a id="src-official9-py"></a>
## official9.py

[回到本节](README.md)

~~~~~~python
"""Clock-locked graph components. Inputs are coverage intervals, not game states."""
from index9 import *
def certified9():
    a,b,c=emit()
    # Remove the pilot terminal heuristic. The predecessor six-read slit
    # check is sufficient and applies before as well as after launch.
    a=splice(a,'            int H=2088-f,t=horizon-tick-1;',
             '        }\n        // Even when the main','')
    # The unshifted actor in a newly entered Climb is also covered;
    # an old horizontal attack can snap after the X alignment.
    a=splice(a,'                        climb.emplace_back(adr(u,f-i,charge),z);',
             '                    }\n            }\n        }\n        if(!active','''                        for(int j=0;j<=(at(u,f-i).snap?4:1);j++){
                            if(at(u,f-i+j).inside)break;
                            A w=z;w.fall=max<int>(w.fall,50);
                            if(j)w.cred=1000;
                            climb.emplace_back(adr(u,f-i+j,charge),w);
                        }
''')
    # The first grip can be a stationary alignment, persistent Climb
    # or slide. A slide has physically seen a wall BEFORE any jump.
    return a,b,c
def official(k,n,mask,pairs,write):
    return grain(k,n,mask,pairs,write,certified9,'cw-')
if __name__=='__main__':go(official)
~~~~~~

<a id="src-polarity9-py"></a>
## polarity9.py

[回到本节](README.md)

~~~~~~python
"""Cam9: split actual retention from the value eligible at NEXT sign check.
Neither is a state replacement. A door is quoted on raw records."""
from official9 import *
def separate(prog):
    a,b,c=prog()
    a=change(a,'    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;}','''    // sr..sl4: after-sign eligibility envelopes. ledger: the
    // corresponding raw records including those scheduled to fail.
    array<uint16_t,8> ledger;
    void remember(){ledger={sr,sl,sr2,sl2,sr3,sl3,sr4,sl4};}
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;remember();}''')
    a=change(a,'void saveR(uint16_t v){','''void saveR(uint16_t v){
        for(int i=0;i<8;i+=2)ledger[i]=max(ledger[i],v);
        ''')
    a=change(a,'void saveL(uint16_t v){','''void saveL(uint16_t v){
        for(int i=1;i<8;i+=2)ledger[i]=max(ledger[i],v);
        ''')
    a=change(a,'sl4=0;\n    }\n    // clk','''sl4=0;
        // The old sign check intervened. Only eligible residuals
        // can survive. A fresh deposit later writes to both banks.
        remember();
    }
    // clk''')
    a=change(a,'struct Pair{__m128i x,y,z;};','struct Pair{__m128i x,y,z,w;};')
    a=change(a,'        if(_mm_testz_si128(change,change))return false;', '''        auto w=_mm_max_epu16(a.w,b.w);
        change=_mm_or_si128(change,_mm_xor_si128(a.w,w));
        if(_mm_testz_si128(change,change))return false;''')
    a=change(a,'bit_cast<A>(Pair{d,e,f})','bit_cast<A>(Pair{d,e,f,w})')
    a=change(a,'sizeof(A)==48','sizeof(A)==64&&offsetof(A,ledger)==48')
    a=change(a,'p.r=min<int>(289,p.r);','''for(auto &u:p.ledger)u=min<int>(337,u);
                p.r=min<int>(289,p.r);''')
    a=change(a,'array<uint16_t,24>','array<uint16_t,32>')
    c=change(c,'array<uint16_t,24>','array<uint16_t,32>',2)
    c=change(c,'max({int(a.r),int(a.l),int(a.sr),int(a.sl)})','max({int(a.r),int(a.l),int(a.ledger[0]),int(a.ledger[1])})')
    return a,b,c
def balanced9():return separate(certified9)
def debit(k,n,mask,pairs,write):
    return grain(k,n,mask,pairs,write,balanced9,'db-')
if __name__=='__main__':go(debit)
~~~~~~

<a id="src-pricing-cpp"></a>
## pricing.cpp

[回到本节](README.md)

~~~~~~cpp
// Each activation ticket records the last completed player action. The
// actual first positive mover observation is on this or the following tick.
// Class key is the same as in the one-day body table.
#include "t.inc"
#include <map>
struct Card{int k; A a;};
using Deck=vector<Card>;
using Issues=map<int,Card>;
Issues slip;int tag;
int classes(int key,A a){
    int k=key/N,at=key%N;
    if(flat(k)&&a.leg>0)return at+N*(145+(a.leg-1)*10+k-25);
    if(normal(k)){
        int z=(a.grace>0)+2*int(a.hot>0||a.late>0);
        if(k<2&&a.fall)return at+N*(165+8*((a.fall-1)/40)+2*z+k);
        if(z)return at+N*(79+22*(z-1)+lane(k));
    }
    return key;
}
void trigger(int key,A a){
    auto &q=slip[classes(key,a)];q.k=key;q.a.grow(a);
}
void receipt(ostream& out,int n){
    out<<n<<' '<<slip.size()<<'\n';
    for(auto [raw,C]:slip){
        out<<C.k;
        for(auto v:bit_cast<array<uint16_t,32>>(C.a))out<<' '<<v;
        out<<'\n';
        require(classes(C.k,C.a)==raw,"ticket encoding");
    }
    slip.clear();
}
Deck intake(istream& in,int t){
    int day,n;in>>day>>n;require(in&&day==t&&n>=0&&n<=1000000,"ticket range");
    Deck d(n);
    for(auto &[key,a]:d){
        in>>key;
        array<uint16_t,32> raw;
        for(auto &u:raw)in>>u;
        a=bit_cast<A>(raw);
        require(in&&key>=0&&key<N*79&&a.clk,"ticket field");
    }
    return d;
}
struct Log{
    int t,anch,k,rc,nd,pos,roof,pre,west,cap,y,wide,speed,credit,hot,before,far;
    int high,current,bank,top,head,xhit,tow,above,noClock,floor,stuck,armW,armE,lowExit;
    array<array<int,5>,22> by;
    long long total;
} o;
bool cold;
int rc(A a){return max({int(a.r),int(a.l),int(a.ledger[0]),int(a.ledger[1])});}
static bool hit(int st,int key,A a){
    if(!o.t)return false;
    int x=key%W+3240,h=2088-key/W%Y,q=key/N;
    if(!st){
        o.high=max(h,o.high);o.current=max(o.current,int(a.r));o.bank=max(o.bank,int(a.sr));
        if(x<3276||h>=2080)o.roof++;
        o.pos=max(o.pos,x);
        if(cold&&((x>=3308&&x<=3340&&h==2016)||
           ((x==3308||x==3340)&&h<=2015&&h>=1966&&a.ready&&normal(q)))){
            trigger(key,a);
            o.rc++;
            if(x==3308)o.armW=max(o.armW,h);
            if(x==3340)o.armE=max(o.armE,h);
            if(h==2016)o.top++;
        }
        if(a.tow)o.tow++;
        if(x>=3420)o.head=max(o.head,h);
        if(x>=3445&&h>=2048)o.xhit=max(o.xhit,x);
    }
    if(x<3557)return false;
    if(st==1||st==3){
        o.pre=max(o.pre,x);
        return false;
    }
    if(st==2&&x<3588)return false;
    if(st==2)o.far++;
    o.total++;
    int k=normal(q)?11:q==2?0:flat(q)?11+age(q):age(q);
    int hi=min(2063,h+(!st?0:normal(q)?3:up(q)?5:4));
    if(h<2026)o.lowExit++;
    int speed=rc(a);
    o.y=max(o.y,hi);o.wide=max(o.wide,x);
    o.speed=max(o.speed,speed);o.hot=max(o.hot,int(a.heat));
    auto &v=o.by[k];v[0]=max(v[0],hi);v[1]=max(v[1],x);v[2]=max(v[2],speed);v[3]=max(v[3],int(a.heat));v[4]++;
    return true;
}
static void eastern(int x,int f,int d,int end,A p){
    if(end>=317&&o.t>0){
        o.cap=max(o.cap,x+3240+d);
        o.credit=max(o.credit,rc(p));
        if(f>48)o.above++;
    }
}
static bool margin(int,int){return false;}
static void bump(int){o.roof++;}
void row(Game& a, int tickets){
    cout<<o.t<<' '<<o.anch<<' '<<o.k<<' '<<o.rc<<' '<<tickets<<' '<<o.pos<<' '<<o.roof<<' '
        <<o.pre<<' '<<o.cap<<' '<<o.y<<' '<<o.wide<<' '<<o.speed<<' '<<o.credit<<' '<<o.hot<<' '
        <<o.far<<' '<<o.high<<' '<<o.current<<' '<<o.bank<<' '<<o.top<<' '<<o.head<<' '
        <<o.xhit<<' '<<o.tow<<' '<<o.above<<' '<<o.armW<<' '<<o.armE<<' '<<o.lowExit<<' '
        <<o.total<<' '<<a.start.list.size()<<' '<<a.rows;
    for(auto &p:o.by)for(auto u:p)cout<<' '<<u;
    cout<<'\n';
}
int main(int argc,char**argv){
    require(argc==8,"map file lane budget p0 p1 options");
    ifstream file(argv[1]);Map m;m.read(file);
    char lane=argv[3][0];
    int n=atoi(argv[4]),lo=atoi(argv[5]),hi=atoi(argv[6]),opt=atoi(argv[7]);
    require(m.bx==3240&&m.by==-2088&&n<=72&&n>=12&&lo>=0&&lo<=hi&&hi<=n,"map");
    int foot=m.foot;m.foot=5;m.sy=195;m.gx=m.gy=-1000;
    auto obj=make_unique<Game>(m,n,32|8527940);Game&a=*obj;
    a.options=opt;a.first=1;a.start.exact=a.prepared.exact=a.swept.exact=a.bridge.exact=true;
    a.prepared.stage=1;a.swept.stage=2;a.bridge.stage=3;
    if(!lo){
        cold=true;a.frozen=true;
        A z{};z.clk=1;z.down=500;z.rx=z.lx=z.cred=500;z.lease=12;
        if(lane=='R'){
            z.clk=12;a.start.add(adr(m.sx,160,1),z);
        }else{
            require(lane=='I',"gate");
            z.attack=18;z.saveL(INF);z.saveR(INF);
            for(int i=m.left;i<=m.right;i++)a.start.add(adr(i,foot,36),z);
        }
        ofstream out(argv[2]);out<<n<<' '<<lane<<' '<<opt<<'\n';
        while(a.tick<n){
            o={};o.t=a.tick+1;o.k=-1;
            a.advance();row(a,int(slip.size()));receipt(out,a.tick);
        }
        require(bool(out),"write");
        return 0;
    }
    cold=false;ifstream in(argv[2]);int guard,mask;char code;
    in>>guard>>code>>mask;require(in&&n<=guard&&code==lane&&mask==opt,"manifest");
    array<Deck,2> prev,now;
    array<int,2> from={0,0};
    Deck atZero;
    for(int t=1;t<=hi;t++){
        Deck q=intake(in,t);
        if(lo-1<=t&&t<hi)prev[0].insert(prev[0].end(),q.begin(),q.end());
        if(lo<=t)atZero.insert(atZero.end(),q.begin(),q.end());
    }
    for(int step=0;step+lo<=n;step++){
        array<int,2> dest={clamp(step-8,0,30),clamp(step-7,0,30)};
        a.frozen=step==0;
        for(int k=0;k<1+(dest[1]!=dest[0]);k++){
            o={};o.t=step+lo;o.anch=lo;o.k=dest[k];
            a.shift(o.k);a.tick=o.t-1;
            for(int j=0;j<2;j++){
                a.oldAge=from[j];
                require(o.k>=from[j]&&o.k<=from[j]+2,"clock step");
                for(auto&z0:prev[j]){
                    int key=z0.k;
                    a.relay(key%W,key/W%Y,unpack(key/N),z0.a);
                }
            }
            a.advance();
            if(!step){
                o.t=0;
                for(auto &z0:atZero)a.start.add(z0.k,z0.a);
                o.t=lo;
            }
            now[k].clear();
            int count=step?int(prev[0].size()+prev[1].size()):int(atZero.size()+prev[0].size());
            for(int key:a.start.list)now[k].push_back({key,a.start.m[key]});
            row(a,count);
            a.start.drain([](int,int,int,A){});
        }
        if(dest[0]==dest[1])now[1].clear();
        swap(prev,now);from=dest;
    }
}
~~~~~~

<a id="src-pricing-inc"></a>
## pricing.inc

[回到本节](README.md)

~~~~~~cpp
// Baton: permissive time-indexed controller, based on Stride.
// Every price is independent of witness inputs. The old branch that
// dropped a live varJumpSpeed on F0 is available as a negative control.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
#include <smmintrin.h>
using namespace std;

static void require(bool yes,const char* why){if(!yes){cerr<<why<<endl;exit(3);}}
constexpr int W=360, Y=216, LO=4, HI=356, N=Y*W, Q=213, INF=32767;
// q=0,1 normal incl Climb without/with stock; q=2 F0; q=3..12 U; q=13..22 diagonally up.
// 23/24 hot WB or spring; 25..34 other dashes. 35..48: launch/recent
// jump up to age 6; 49..56: launch/recent hyper up to age 3.
bool up(int q){return q>=3&&q<=12;}
bool diag(int q){return q>=13&&q<=22;}
bool flat(int q){return q>=25&&q<=34;}
bool hot(int q){return q==23||q==24||q==51||q==52;}
bool stuck(int q){return q>=59;}
bool normal(int q){return q<2||hot(q)||(q>=35&&q<59);}
bool locked(int q){return (q>=35&&q<59)||hot(q);}
bool stock(int q){return q==1||q==24||(q>=35&&q<59&&q%2==0);}
int rate(int q){return q>=49||hot(q)?7:q>=35?7-(q-35)/2:0;}
int tier(int k,bool full){return k==0?int(full):35+2*(7-k)+int(full);}
int age(int q){return stuck(q)?1+(q-59)%10:q==2?0:q>=25?q-24:(q-3)%10+1;}
int adr(int x,int f,int q=0){return (q*Y+f)*W+x;}
int cap(int u){return u>24000?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>24000?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    uint16_t fall,down,leg,tow,heat,wake,ready,amp;
    // sr..sl4: after-sign eligibility envelopes. ledger: the
    // corresponding raw records including those scheduled to fail.
    array<uint16_t,8> ledger;
    void remember(){ledger={sr,sl,sr2,sl2,sr3,sl3,sr4,sl4};}
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;remember();}
    void saveR(uint16_t v){
        for(int i=0;i<8;i+=2)ledger[i]=max(ledger[i],v);
        sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);}
    void saveL(uint16_t v){
        for(int i=1;i<8;i+=2)ledger[i]=max(ledger[i],v);
        sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?sr2:0;sr2=right?sr3:0;sr3=right?sr4:0;sr4=0;
        sl=left?sl2:0;sl2=left?sl3:0;sl3=left?sl4:0;sl4=0;
        // The old sign check intervened. Only eligible residuals
        // can survive. A fresh deposit later writes to both banks.
        remember();
    }
    // clk=1+min(11,age), plus 16 if a phase still in Dash has charge.
    bool grow(A t){
        struct Pair{__m128i x,y,z,w;};
        const auto a=bit_cast<Pair>(*this),b=bit_cast<Pair>(t);
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),176);
        auto e=_mm_max_epu16(a.y,b.y);
        auto f=_mm_max_epu16(a.z,b.z);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        change=_mm_or_si128(change,_mm_xor_si128(a.z,f));
        auto w=_mm_max_epu16(a.w,b.w);
        change=_mm_or_si128(change,_mm_xor_si128(a.w,w));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e,f,w});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==64&&offsetof(A,ledger)==48 && offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11);
A combine(A a,A b){a.grow(b);return a;}
static bool hit(int,int,A);
static void eastern(int x,int f,int distance,int right,A p);
static bool margin(int x,int f);
static void bump(int f);
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j<79)return j;if(j>=165)return (j-165)%2;if(j>=145)return 25+(j-145)%10;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
struct Table{
    int stage=0;
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        if(hit(stage,key,p))return;
        arc++;
        int k=key/N;require(k<53||k>=59,"reserved tier");
        if(flat(k)){
            require(p.leg<=2,"leg");
            if(p.leg)key=key%N+N*(145+(p.leg-1)*10+k-25);
        }else p.leg=0;
        if(normal(k)){
            int z=(p.grace>0)+2*int(p.hot>0||p.late>0);
            if(k<2&&p.fall)key=key%N+N*(165+8*((p.fall-1)/40)+2*z+k);
            else if(z)key=key%N+N*(79+22*(z-1)+lane(k));
        }
        auto &u=m[key];
        bool unseen=testing&&!u.clk;
        if(u.grow(p)){
            if(unseen)touched.push_back(key);
            revised++;
            if(!queued[key]){queued[key]=1;list.push_back(key);}
        }
    }
    void clear_test(){
        for(int k:touched){m[k]={};queued[k]=0;}
        touched.clear();list.clear();
    }
    void all(){
        list.clear();
        for(int i=0;i<int(m.size());++i)if(m[i].clk){
            list.push_back(i);queued[i]=1;
        }
    }
    template<class F> void drain(F op){
        for(int i:list){
            queued[i]=0;
            int x=i%W,f=(i/W)%Y,q=unpack(i/N);
            op(x,f,q,m[i]); if(exact)m[i]={};
        }
        list.clear();
    }
};
struct Box{int x,y,w,h;
    bool hits(int X,int F,int k) const{return x<X+4&&X-4<x+w&&y<F&&F-k<y+h;}
};
struct Map{
    int room,bx,by,left,right,foot,sx,sy,gx,gy;
    int car=0;
    vector<Box> plates,spikes,springs,crumble;
    array<string,33> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==51,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
        if(Box{72+car,72,24,40}.hits(x,f,h))return true;
        for(int y=(f-h+24)/8;y<=(f-1+24)/8;y++)
            for(int i=(x-4+24)/8;i<=(x+3+24)/8;i++)if(tiles[y][i]=='1')return true;
        return false;
    }
    bool plate(int x,int f,int h)const{
        for(auto &b:plates)if(b.hits(x,f,h))return true;
        return false;
    }
    bool onPlate(int x,int f)const{
        for(auto &b:plates)if(b.y==f&&b.hits(x,f+1,6))return true;
        return false;
    }
    bool bot(int x,int f)const{return rock(x,f+1,6)||onPlate(x,f);}
    bool spike(int x,int f)const{
        for(auto &b:spikes)if(b.hits(x,f,6))return true;
        return false;
    }
};
struct Cell{
    int xl=0,xr=0;
    bool barb=false;bool threeR=false,threeL=false,edge=false,inside=false,stand=false,ground=false,charge=false,
         wall=false,right=false,left=false,blockedR=false,blockedL=false,mayR=false,mayL=false,
         slip=false,optional=false,spring=false,snap=false,drift=false;
    int bar=0; bool lip=false,near=false;
    unsigned corner=0;
};
struct Game{
    Map m;
    vector<Cell> cells;
    Table start,prepared,swept,bridge;
    int oldAge=0,ageNow=0,options=0;
    bool frozen=false;
    void shift(int k){
        require(k>=0&&k<=30,"location"); ageNow=k;
        if(span(k)==m.car)return;
        m.car=span(k);dist=m.car;
        rebuild();
    }
    int first=0,dist=0,dx=0,L=250,E=301;
    int credit(int k)const{static constexpr int bound[31]={0,14,36,58,80,102,124,145,166,186,206,226,244,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250};return bound[k];}
    int range(int x,int k)const{
        while(k>0&&x<64+span(k))k--;
        return k;
    }
    int phase(A a)const{return clamp(int(a.wake)-7,0,30);}
    int span(int k)const{static constexpr int bound[31]={0,0,1,2,3,5,7,9,12,15,18,22,26,30,35,40,45,50,56,62,68,74,81,87,94,101,108,115,122,129,136};return bound[k];}
    int move(int k)const{static constexpr int bound[31]={0,0,1,2,2,3,4,4,5,6,6,7,8,8,9,10,10,10,11,12,12,12,13,13,13,14,14,14,14,14,14};return bound[k];}

    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){
        rebuild();
    }
    void rebuild(){
        fill(cells.begin(),cells.end(),Cell{});
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=(y!=72)&&a.ground;
            for(auto b:m.spikes)if(y==b.y+3&&b.hits(x,y,6)&&!(mode&512))a.barb=true;
            a.blockedR=m.rock(x+1,y,6);
            a.blockedL=m.rock(x-1,y,6);
            a.mayR=(!a.stand&&m.rock(x+1,y,11))||a.blockedR;
            a.mayL=(!a.stand&&m.rock(x-1,y,11))||a.blockedL;
            a.xl=a.blockedL||x==LO?x:at(x-1,y).xl;
            for(int s:{y-1,y})if(m.bot(x,s)||m.rock(x,s,11)){
                    for(int i=-4;i<=4;i++)if(!m.bot(x+i,s))a.slip=true;
                }
                // Corrections that finish here vertically can originate
            // in contact with a ceiling at this very height.
            for(int i=1;i<=5;i++){
                a.left|=m.rock(x-i,y,a.stand?6:11);
                a.right|=m.rock(x+i,y,a.stand?6:11);
            }
            a.wall=a.left||a.right;
            a.threeR=m.rock(x+3,y,a.stand?6:11);
            a.threeL=m.rock(x-3,y,a.stand?6:11);
            for(int h:{6,11})if(m.rock(x,y,h)&&!m.rock(x,y+1,h)){
                for(int d:{-1,1})for(int j=1;j<=5;j++)if(!m.rock(x+d*j,y,h)){
                    a.corner|=1u<<(d*j+5);break;
                }
            }
            for(int i=0;i<4;i++)a.snap|=m.bot(x,y+i);
            a.drift=m.plate(x,y,11);
            for(auto &z:m.plates)if(z.hits(x,y,11)&&y<=z.y+6)a.bar=max(a.bar,y-z.y);
            for(auto &z:m.springs)if(z.hits(x,y,11))a.spring=true;
            for(auto &z:m.crumble){
                a.threeR|=z.hits(x+3,y,11);
                a.threeL|=z.hits(x-3,y,11);
                for(int i=1;i<=5;i++){
                    a.left|=z.hits(x-i,y,11);
                    a.right|=z.hits(x+i,y,11);
                }
                a.wall=a.left||a.right;
                if(z.hits(x,y-1,11))a.optional=true;
                if(x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y-5&&y<=z.y+z.h+15)a.lip=true;
                if(y==z.y&&z.hits(x,y+1,6))a.ground=true;
                if(y<=z.y&&y>=z.y-3&&z.hits(x,z.y+1,6))a.snap=true;
                if((y==z.y||y==z.y+1)&&z.hits(x,z.y+1,6))a.slip=true;
                for(int h:{6,11}){
                    if(!z.hits(x,y,h)){
                        if(z.hits(x+1,y,h))a.mayR=a.lip=true;
                        if(z.hits(x-1,y,h))a.mayL=a.lip=true;
                    }
                    if(z.hits(x,y,h)&&!z.hits(x,y+1,h))a.corner=2047;
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+19)
                        a.corner=2047;
                }
            }
        }
        for(int y=0;y<Y;y++)for(int x=HI;x>=LO;x--){
            auto &a=at(x,y);
            if(y>3&&y<Y-4)for(int k=-3;k<=3;k++)
                for(int j=max(LO,x-5);j<=min(x+5,HI);j++)
                    if(at(j,y+k).wall)a.near=true;
            a.xr=a.blockedR||x==HI?x:at(x+1,y).xr;
        }
        // Ignore every possible slat/spring band when pricing the
        // remaining vertical distance to the socket. No x cost here.
        for(int f=5;f<Y;f++){
            int d=f-5;
            for(auto &s:m.plates)d-=clamp(f-(s.y-2),0,20);
            for(auto &s:m.springs)d-=clamp(f-(s.y-3),0,22);
            ceiling[f]=max(0,(d*1000-1000+4000)/4001);
        }
    }
    bool halt(int x,int f){
        if(f<=m.foot+5)return true;
        for(int body:{6,11})if(!m.rock(x,f,body)&&m.rock(x,f-1,body))return true;
        return false;
    }
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        if(margin(x,f))return;
        if(f>m.sy)return;
        if(!start.testing && max(1929,2089-f)*1000 + 4001*max(0,horizon-tick-6)<2014000)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        if(!start.testing){
            if(tick==6&&(options&1)){
                for(auto w:{&p.l,&p.r,&p.sr,&p.sr2,&p.sr3,&p.sr4,&p.sl,&p.sl2,&p.sl3,&p.sl4})
                    *w=min<int>(337,*w);
                for(auto &u:p.ledger)u=min<int>(337,u);
                p.r=min<int>(289,p.r);p.l=min<int>(289,p.l);
            }
        }
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&halt(x,z)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&halt(x,z)){
            start.add(adr(x,z,stock(q)),p);
            if(stock(q))start.add(adr(x,z,0),p);
        }
        start.add(adr(x,z,q),p);
        // A supporting column does not require nonnegative vy at
        // next read. Never force a refill: include the spent copy.
        if(stock(q))start.add(adr(x,z,q-1),p);
    }
    void rise(int x,int f,int q,A p){
        submit(x,f,q,p);
        auto &a=at(x,max(0,f));
        if(a.spring){
            A b=p;
            b.r=b.l=0;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    bool staticStep(int x,int f,int j){
        for(int y=f-4;y<=j;y++)for(int d:{-1,1})for(int h:{6,11})
            if(m.rock(x+d,y+1,h)&&!m.rock(x+d,y,h))return true;
        return false;
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2835:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        int u=gain+p.cred;
        int down=p.down+((q<2||flat(q))?((1000*p.fall+59)/60+2):0);
        if(mode&128)down=5002;
        int y0=f-u/1000,y1=f+down/1000;
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            v.down=min(1000,down+(f-y)*1000);
            if(a.stand||at(x,max(0,y-1)).stand||a.ground||a.slip||a.corner)v.down=1000;
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
            int riseMin=up(q)?4:diag(q)?2:hot(q)?1:locked(q)&&rate(q)>=5?1:0;
            if((riseMin>0||(mode&2097152))&&f-y<riseMin&&!at(x,max(0,y-1)).stand&&!a.optional&&!a.inside)continue;
            if(over){
                A c=v;c.cred=max(500,int(c.cred));
                for(auto b=a.corner;b;b&=b-1)rise(clamp(x+countr_zero(b)-5,LO,HI),y,q,c);
            }
            if(under){v.cred=max(500,int(v.cred));v.rx=v.lx=1000;}
            if(under)for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
            else if(!a.inside)rise(x,y,q,v);
        }
        if((flat(q)&&p.leg==0)||stuck(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
            corrected.down=1000;
            corrected.rx=corrected.lx=1000;
            if(b.mayR)corrected.r=max(p.r,p.sr);
            if(b.mayL)corrected.l=max(p.l,p.sl);
            if(b.lip&&(b.mayR||b.mayL))for(int i=x-1;i<=x+1;i++)for(int j=f-4;j<=f+4;j++)
                if(j>=f||((f>=72&&f<=76)&&j>=72)||staticStep(x,f,j))
                    rise(clamp(i,LO,HI),j,q,corrected);
            // Horizontal wall correction: dy<=4 instead of normal
            // vertical motion. Failed vertical prealignment permitted.
            for(int d:{-1,1})if(d<0?b.mayL:b.mayR)
                for(int h:{6,11})if(!m.rock(x,f,h)&&m.rock(x+d,f,h))
                    for(int v:{-1,1})for(int i=1;i<=4;i++){
                        int y=f+v*i;
                        if(m.rock(x+d,y,h)||!m.rock(x+d,y-v,h))continue;
                        int k=f;
                        while(k!=y&&!m.rock(x,k+v,h)&&!(v>0&&m.onPlate(x,k)))k+=v;
                        int z=m.rock(x+d,k,h)?x:clamp(x+d,LO,HI);
                        A t=corrected;t.clearWall();rise(z,k,q,t);
                    }
        }
    }
    void sweep(int x,int f,int q,A p){
        auto &o=at(x,f);
        if(q==2||up(q)||(stuck(q)&&q<69)){swept.add(adr(x,f,q),p);return;}
        int l=o.xl,r=o.xr;
        int east=p.rx+reach(p.r),west=p.lx+reach(p.l);
        if(!(mode&1)){l=max(l,x-west/1000);r=min(r,x+east/1000);}
        eastern(x,f,east/1000,r,p);
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            if(frozen&&tick>5&&((options&4)||!(mode&8388608))&&e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(frozen&&tick>5&&((options&4)||!(mode&8388608))&&e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            if(frozen&&tick>10&&((options&4)||!(mode&131072))){
                if(e<0&&!a.mayL){
                    v.sr=min<int>(205,v.sr);v.sr2=min<int>(205,v.sr2);v.sr3=min<int>(205,v.sr3);v.sr4=0;
                }
                if(e>0&&!a.mayR){
                    v.sl=min<int>(205,v.sl);v.sl2=min<int>(205,v.sl2);v.sl3=min<int>(205,v.sl3);v.sl4=0;
                }
            }
            if((options&256)&&tick>=11&&e<0&&!a.mayL)
                for(auto u:{&v.sr,&v.sr2,&v.sr3,&v.sr4})*u=min<int>(*u,520);
            if(e>=0&&a.mayR){
                v.saveR(p.r);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedR)v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.saveL(p.l);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedL)v.l=p.l;
            }
            swept.add(adr(i,f,q),v);
        }
    }
    void plan(int x,int f,int q,A p,bool air=true){
        auto &a=at(x,f);

        if(a.snap||a.drift||a.stand)p.down=1000;
        auto put=[&](int y,A u){prepared.add(adr(x,y,q),u);};
        if(a.ground&&(a.stand||a.optional||a.lip))p.rx=p.lx=1000;
        int before=p.cred;
        if(a.drift)p.cred=air?1000:min(1000,before+667);
        // If MoveVExact(3) hits the first pixel it may zero a positive
        // residue without changing the physical coordinate.
        if(a.ground)p.cred=max(500,int(p.cred));
        put(f,p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
            A v=p;v.cred=1000;put(f+i,v);
        }
        if(a.drift){
            int n=max(1,air?a.bar:0);
            for(int i=1;i<=n;i++){
                if(at(x,f-i).inside)break;
                if(!air&&before+667<1000)break;
                A v=p;v.cred=air?1000:before+667-1000;
                if(at(x,f-i).ground)v.cred=max(500,int(v.cred));
                put(f-i,v);
            }
        }
    }
    void begin(int x,int f,int source,A p){
        int ago=(p.clk&15)-1,t=min(11,ago+1);
        auto &a=at(x,f);
        bool active=!normal(source);
        bool floor=!a.barb&&a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if((mode&4096)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        v.wake=0;
        if(v.tow)v.tow--;
        v.ready=source<2||p.wake;
        if(frozen&&(options&8)){
            bool side=(abs(x-68)<=2||abs(x-100)<=2)&&f<=124;
            bool wall=!a.stand&&(m.rock(x-1,f,11)||m.rock(x+1,f,11));
            v.ready=v.ready&&((side&&(x<=68||x>=100))||wall);
        }
        int J=ageNow;
        bool sample=(options&1024)&&!frozen&&f>=71&&f<=123&&x>=64+m.car&&x<=104+m.car;
        int carried=p.heat?int(p.amp):0;
        int L=max(carried,sample?credit(J):0);
        int E=(1201*L+999)/1000;
        if(!a.blockedR)v.r=max(p.r,p.sr);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        if(v.hot)v.hot--;
        if(v.lease)v.lease--;
        if(v.late)v.late--;
        bool heat=p.heat;
        if(v.heat)v.heat--;
        if(sample&&L)v.heat=12;
        v.amp=L;
        heat=heat||v.heat;
        if(v.attack)v.attack--;
        v.grace=last;v.clk=t+1;
        v.fall=min(240,int(p.fall)+16);
        if(locked(source)||up(source)||diag(source)||stuck(source)||source==2)v.fall=16;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.fall=0;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            c.l=max(130,int(c.l));c.r=max(130,int(c.r));
            if(heat)c.r=cap(c.r+E);
            plan(x,f,2,c,false);
        }
        if(source==2){
            auto b=v;b.fall=0;b.clk=2+16*int(charge);
            b.r=max(170,int(v.r));b.l=max(170,int(v.l));
            plan(x,f,13,b);
            // F4: down-diagonal, straight down, horizontal including
            // a possible flattening of the diagonal at take-off.
            b.r=max(205,scale(v.r));b.l=max(205,scale(v.l));
            b.fall=170;b.leg=1;plan(x,f,25,b);
            b.l=b.r=0;b.fall=240;b.leg=2;plan(x,f,25,b);
            b.r=max(240,a.ground?scale(v.r):int(v.r));
            b.l=max(240,a.ground?scale(v.l):int(v.l));
            b.fall=0;b.leg=0;plan(x,f,25,b);
            b.r=b.l=0;b.clearWall();b.attack=17;
            plan(x,f,3,b);
        }else if(active&&age(source)<10){
            A b=v;
            if(flat(source)){b.fall=p.fall;}
            b.clk+=16*int(charge);
            plan(x,f,source+1,b,flat(source)&&!p.leg);
        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        if(heat&&!active&&rate(source)<=3)c.r=max(157+E,int(c.r));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                auto cut=[&](A h,int v){
                     if(!(options&16))return h;
                     if(!frozen)v=v==170?510:900;

                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };

                int k=rate(source);
                if(hot(source)){

                    // -160 ... -130 -> at least 105.007, or a new action.
                    A d=cut(z,source>=51?240:170);
                    if(!(mode&4194304))plan(x,f,49+charge,d,false);
                    plan(x,f,tier(7,charge),d,false);
                }else{
                    int lo=(k<=3&&p.wake)?0:max(0,k-1);
                    int hi=(k<=3&&p.wake)?3:k;
                    if(p.wake&&k<=3&&(a.wall||p.tow))z.wake=1;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    z.wake=0;
                    if(p.lease&&k<7)plan(x,f,tier(7,charge),z,false);
                    if(p.lease&&k<=3)plan(x,f,tier(4,charge),z,false);
                    if(k<=3&&p.wake){
                        A h=z;h.r=h.l=160;
                        if(heat)h.r=157+E;
                        if(first&&f>=74&&f<=77&&x>=68&&x<=100+dist){
                            static constexpr uint8_t allow[W]={
                                 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0};
                            if(allow[x]&&((x==68+m.car&&((m.car==0&&f==75)||(m.car==0&&f==76)||(m.car==1&&f==76)||(m.car==2&&f==76)||(m.car==3&&f==76)||(m.car==4&&f==76)||(m.car==5&&f==76)||(m.car==6&&f==76)||(m.car==7&&f==76)||(m.car==80&&f==75)||(m.car==80&&f==76)||(m.car==81&&f==76)||(m.car==82&&f==76)||(m.car==83&&f==76)||(m.car==84&&f==76)||(m.car==85&&f==76)||(m.car==86&&f==76)||(m.car==87&&f==76)||(m.car==88&&f==76)||(m.car==89&&f==76)||(m.car==90&&f==76)||(m.car==91&&f==76)||(m.car==92&&f==76)||(m.car==93&&f==76)||(m.car==94&&f==76)||(m.car==95&&f==76)||(m.car==96&&f==76)||(m.car==97&&f==76)||(m.car==98&&f==76)||(m.car==99&&f==76)||(m.car==100&&f==76)||(m.car==101&&f==76)||(m.car==102&&f==76)||(m.car==103&&f==76)||(m.car==136&&f==75)||(m.car==136&&f==76)))||(x==100+m.car&&((m.car==57&&f==76)||(m.car==58&&f==76)||(m.car==59&&f==76)||(m.car==60&&f==76)||(m.car==61&&f==76)||(m.car==62&&f==76)||(m.car==63&&f==76)||(m.car==64&&f==76)||(m.car==65&&f==76)||(m.car==66&&f==76)||(m.car==67&&f==76)||(m.car==68&&f==76)||(m.car==69&&f==76)||(m.car==70&&f==76)||(m.car==71&&f==76)||(m.car==72&&f==76)||(m.car==73&&f==76)||(m.car==74&&f==76)||(m.car==75&&f==76)||(m.car==76&&f==76)||(m.car==77&&f==76)||(m.car==78&&f==76)||(m.car==79&&f==76)||(m.car==80&&f==75)||(m.car==80&&f==76)||(m.car==113&&f==76)||(m.car==114&&f==76)||(m.car==115&&f==76)||(m.car==116&&f==76)||(m.car==117&&f==76)||(m.car==118&&f==76)||(m.car==119&&f==76)||(m.car==120&&f==76)||(m.car==121&&f==76)||(m.car==122&&f==76)||(m.car==123&&f==76)||(m.car==124&&f==76)||(m.car==125&&f==76)||(m.car==126&&f==76)||(m.car==127&&f==76)||(m.car==128&&f==76)||(m.car==129&&f==76)||(m.car==130&&f==76)||(m.car==131&&f==76)||(m.car==132&&f==76)||(m.car==133&&f==76)||(m.car==134&&f==76)||(m.car==135&&f==76)||(m.car==136&&f==76)))))h.tow=13;
                        }
                        plan(x,f,49+charge,h,false);
                        h.hot=h.late=h.attack=h.grace=0;h.lease=12;h.l=205;h.r=heat?205+E:205;
                        plan(x,f,tier(7,charge),h,false);
                    }
                }
                if(p.hot){
                    A h=cut(z,170);h.late=h.attack=h.lease=0;
                    plan(x,f,23+charge,h,false);
                }
                if(p.late){
                    A h=cut(z,240);h.late=min(6,int(h.late));h.hot=h.lease=0;
                    plan(x,f,51+charge,h,false);
                }
            }
        }
        if(p.attack&&a.wall){
            A z=c;z.fall=0;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left)z.r=0;
            if(!a.right)z.l=0;
            if(heat)z.r=170+L;
            plan(x,f,23+charge,z,false);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||(flat(source)&&!p.leg));
        if(!up(source)&&(canL||canR||launch||align||p.wake)){
            int fixed=(active&&launch?260:205);
            A z=c;z.fall=0;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));
            if(heat){
                z.r=cap(z.r+E);
            }
            plan(x,f,35+charge,z,align);
            if(active&&launch){
                z.l=325;z.r=heat?325+(5*L+3)/4:325;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            z.down=1000;z.wake=1;
            for(int i=0;i<=2;i++){
                if(m.rock(x,f-i,11))continue;
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).stand&&
                       (m.rock(u-1,f-i,11)||m.rock(u+1,f-i,11))){
                        for(int j=0;j<=(at(u,f-i).snap?4:1);j++){
                            if(at(u,f-i+j).inside)break;
                            A w=z;w.fall=max<int>(w.fall,50);
                            if(j)w.cred=1000;
                            climb.emplace_back(adr(u,f-i+j,charge),w);
                        }
                    }
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.l=205;z.r=heat?205+E:205;z.rx=z.lx=z.down=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void relay(int x,int f,int q,A p){
        // Position after the last player tick, before the next player's
        // tests. A rider can move even while in Dash. The later ClimbHop
        // read is after the ground test and before restoring wall speed.
        int k0=ageNow;
        int dx=span(k0)-span(oldAge);
        int towstep=dx;
        bool in=dx>0&&(x>=64+span(oldAge)&&x<=104+span(k0)&&f>=69&&f<=124);
        if(!in&&!p.tow){
            bridge.add(adr(x,f,q),p);
            return;
        }
        int s0=span(oldAge),s1=span(k0);
        bool borne=in&&(f<=72||(f<=123&&((x>=100+s0&&x<=100+s1)||
           ((options&2048)?(x>=68+s0&&x<=68+s1):(x==68+s0&&(p.ready||p.wake))))));
        if(borne){
            p.heat=10;
            p.amp=max(int(p.amp),credit(k0));
        }
        int direct=borne?dx:0;
        // At the top even offer the entire distance to the leading
        // edge, without needing IsRiding / pre-drop exclusivity.
        if(!(mode&8192)&&in&&f<=72)direct=max(direct,100+dist-x);
        int lo=(in&&f>=72&&f<=74)?72:f;
        int hi=f+((in&&f<=75)?14:0);
        // The MoveV(1) part requires overlap with the moved car
        // one pixel higher, including near its underside.
        if(in)hi=max(hi,f+4);
        p.rx=p.lx=1000;
        if(in)p.cred=1000;
        p.down=1000;
        for(int y=lo;y<=hi;y++){
            if(at(x,y).inside&&direct==0)continue;
            A a=p;
            if((mode&256)&&in&&y>=70&&y<=82)a.tow=1;
            int limit=min(HI,x+direct);
            bool ground=false;
            if(a.tow){
                for(int k=x;k<=limit;k++)if(at(k,y).ground)ground=true;
                if(ground){
                    a.grace=6;a.down=a.cred=1000;
                    if(y!=72&&(p.clk&15)>=6)a.clk=normal(q)?28:(a.clk|16);
                }
                limit=min(HI,at(limit,y).xr);
                limit=min(limit,x+direct+towstep);
            }
            for(int i=x;i<=limit;i++){
                if(at(i,y).inside)continue;
                bridge.add(adr(i,y,q),a);
            }
        }
    }

    void advance(){
        tick++;
        if(mode&16)start.all();
        if(first){
            start.drain([&](int x,int f,int q,A a){relay(x,f,q,a);});
            bridge.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});
        }else start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=bridge.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,32>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la>>a.fall>>a.down>>a.leg>>a.tow>>a.heat>>a.wake){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<=195,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                start.add(old,pre);advance();
                auto v=start.m[k];
                if((normal(q)||flat(q))&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&start.m[ix].leg==a.leg&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }
                if((y<=5?!tops[x]:!a.le(v)||v.leg!=a.leg)){
                    cerr<<"sample "<<m.room<<" t="<<t<<" prev "<<old%W<<" "<<old/W%Y<<" "<<old/N<<" now "<<x<<" "<<y<<" "<<q<<" after "<<checks<<endl;
                    print(pre);print(a);print(v);exit(5);
                }
                checks++;
                bridge.clear_test();start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
};
~~~~~~

<a id="src-pulse-py"></a>
## pulse.py

[回到本节](README.md)

~~~~~~python
"""Diagnostic instrumentation: no new movement rules; check the same
generated C++ transitions against the room-start C# simulation."""
from metered import *
from polarity9 import balanced9
def harness(n,prod=None,*,legacy=False):
    left=n=='9'
    a,b,c=(prod or (balanced9 if left else bayq.full))()
    a=change(a,'>>a.tow>>a.heat>>a.wake)', '>>a.tow>>a.heat>>a.wake>>a.ready>>a.amp)')
    debit='void remember()'in a
    if legacy:need(not debit,'legacy tables do not carry a raw ledger')
    if not legacy:a=change(a,'a.hot=h;a.attack=b;', '''a.hot=h;a.attack=b;
            int polarity;in>>polarity;
            '''+('''a.remember();
            if(polarity<0)a.sr=a.sr2=a.sr3=a.sr4=0;
            if(polarity>0)a.sl=a.sl2=a.sl3=a.sl4=0;'''if debit else '(void)polarity;'))
    if left:
        a=change(a,'                start.add(old,pre);advance();','''                auto phaseOf=[](int i){return clamp(i-48,0,30);};
                frozen=t<=41;oldAge=phaseOf(t-2);shift(phaseOf(t-1));
                start.add(old,pre);advance();
                oldAge=phaseOf(t-1);shift(phaseOf(t));
                bridge.clear_test();
                start.drain([&](int X,int F,int Q,A A0){relay(X,F,Q,A0);});''')
        a=change(a,'auto v=start.m[k];','auto v=bridge.m[k];')
        a=change(a,'for(int ix:start.touched)','for(int ix:bridge.touched)')
        a=change(a,'start.m[ix]','bridge.m[ix]',3)
    a=change(a,'if((normal(q)||flat(q))&&y>5&&!a.le(v))','if((normal(q)||flat(q))&&y>5&&(!a.le(v)||v.leg!=a.leg))')
    # Disable only terminal/side metering for isolated force-compatible samples.
    c=c[:c.index('int main(')]+'''int main(int argc,char**argv){
    require(argc==4,"program board pairs mask");
    Map m;ifstream in(argv[1]);m.read(in);
    '''+('m.foot=5;m.sy=195;m.gx=m.gy=-1000;'if left else '')+'''
    auto obj=make_unique<Game>(m,100,32|8527940);
    auto&v=*obj;
    v.first=1;v.prepared.stage=1;v.swept.stage=2;v.bridge.stage=3;
    v.'''+('options' if left else 'pilot')+'''=atoi(argv[3]);
    ifstream src(argv[2]);v.probes(src);require(src.eof(),"bad probes");
}'''
    return a,b,c
def probe(n,rows,opt,prod=None,*,expected=None):
    if expected is not None:
        # Old diagnostic has no sign column. Re-create the exact old
        # input record shape, distinctness and ordering BEFORE replay.
        rows=sorted({(a[:-1],b[:-1])for a,b in rows},key=lambda w:(w[1][0],w))
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        t=Path(tmp);m,f,sig=build(t,*harness(n,prod,legacy=expected is not None))
        z=t/'test';dk.sl.emit(z,[v for a in rows for v in a])
        try:r=wsl(m,f,z,str(opt),timeout=90)
        except subprocess.CalledProcessError as exc:
            log=exc.stderr
            if 'after 'in log:
                i=int(log.split('after ')[1].split()[0])
                log+=str(rows[i])+'\n'
            if expected is not None:
                if log.splitlines()!=expected.splitlines():
                    (D/('regression-'+n+'-'+str(time.time_ns())+'.txt')).write_bytes(log.encode())
                need(log.splitlines()==expected.splitlines(),'unrecognized first counterexample')
                return [n,opt,i,sig,sh(z)]
            print(log[:950])
            with (D/'diagnose.log').open('a',encoding='utf8')as a:a.write(log)
            raise
        need(expected is None,'expected an accounting fault')
        need(r.split()==['1','tested',str(len(rows))],'count')
        return dict(program=sig,rows=len(rows),sha=sh(z))
def proof(n=None,write=False):
    ret=[]
    for name in ([n]if n else ['9','9b']):
        v,u=words(name)
        v['check']=probe(name,u,285 if name=='9'else 37)
        ret.append(v);print(name,len(u),'ok',flush=True)
    if not n:keep(D/'film.json',ret,write)
    return ret
if __name__=='__main__':proof(sys.argv[1]if len(sys.argv)>1 and sys.argv[1][0]=='9'else None,'--write'in sys.argv)
~~~~~~

<a id="src-pursuit-py"></a>
## pursuit.py

[回到本节](README.md)

~~~~~~python
"""Find the premises that pay for an optimistic vertical quote."""
from cam import *
sys.path.insert(0,str(P/'alcove9'))
import arch9 as ar
def initials(q=None):
    if q is None:q=[2063]*22
    return {i:(a,[])for i,a in enumerate(ar.offers(q)) if a}
def solve(st,g=None,show=False,n=48,mode=0):
    g=g or ar.graph()
    for t in range(1,n+1):
        z={}
        for i,(h,pref)in st.items():
            for j,b,p in g[i]:
                v=ar.value(t if t<=2 else 0,i,h,j,b,p)
                if j in z and z[j][0]>=v:continue
                z[j]=(v,pref+[[i,j,b,p,h,v]])
        st=z
        v,pref=max(z.values())
        if v>=ar.GO:
            if show:
                print(t,v)
                print(''.join('  %d/%d %d%s-%d %.1f'%(ar.row(i)[0],ar.row(i)[2],p,'+' if b else '',ar.row(j)[2],v*.001) for i,j,b,p,h,v in pref))
            return t,pref
    return n+1,[]
if __name__=='__main__':
    for q in (None,[2058]*22,[2058 if i==11 else 0 for i in range(22)]):
        solve(initials(q),show=True)
~~~~~~

<a id="src-ratchet-py"></a>
## ratchet.py

[回到本节](README.md)

~~~~~~python
"""Exchange calendar with impulses charged to actual moving sides."""
from gallery import *
def movement():
    a,b,c=barrel()
    a=change(a,'        int J=ageNow;\n        bool sample=!frozen&&f>=71&&f<=123&&x>=64+m.car&&x<=104+m.car;',
        '''        int J=ageNow;
        bool sample=(options&1024)&&!frozen&&f>=71&&f<=123&&x>=64+m.car&&x<=104+m.car;''')
    a=change(a,'        if(in){\n            p.heat=12;',
        '''        int s0=span(oldAge),s1=span(k0);
        bool borne=in&&(f<=72||(f<=123&&((x>=100+s0&&x<=100+s1)||
           ((options&2048)?(x>=68+s0&&x<=68+s1):(x==68+s0&&(p.ready||p.wake))))));
        if(borne){
            p.heat=10;''')
    a=change(a,'        int direct=in?dx:0;','        int direct=borne?dx:0;')
    # Only when the correct side is present can a fresh hop pointer be installed.
    v=s.notchset()
    criteria=[]
    for face,edge in [(1,68),(-1,100)]:
        z=[row for row in v if row[1]==face]
        need(all(x==3240+edge+d for d,_,x,y,h in z),'pointer side')
        cuts='||'.join(f'(m.car=={d}&&f=={2088+y})' for d,_,x,y,h in z)
        criteria.append(f'(x=={edge}+m.car&&({cuts}))')
    a=change(a,'if(allow[x])h.tow=13;',f'if(allow[x]&&({"||".join(criteria)}))h.tow=13;')
    # The strong jump clock came from a real wallbounce which consumes
    # an upward attack. Its X cannot still be the incoming high bank.
    a=change(a,'if(!(options&16)||!frozen)return h;',
             '''if(!(options&16))return h;
                     if(!frozen)v=v==170?510:900;''')
    # A late release from a caught ceiling cannot create the high
    # clock; remaining thermal coupons are still retained.
    return a,b,c
def price2():
    scoping(sys.argv[1],[sys.argv[2],*map(int,sys.argv[3:])],lambda:footage(movement))
if __name__=='__main__':price2()
~~~~~~

<a id="src-receiving-cpp"></a>
## receiving.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Log {
 int tick=0,exit=0,west=0,before=0,readers=0,
     near=0,after=0,far=0,head=0,shaft=0,farDanger=0;
 int peak=0,bank=0,whole=0,high=0,free=0,n=0,goU=0,prior=0;
} g;
int stop=0;
static bool hit(int st,int key,A a){
    int x=key%W+3544,h=2192-key/W%Y;
    if(!g.tick)return false;
    if(st==2){
        if(x>=3883||x<=3557){
            g.farDanger=max(h,g.farDanger);
            if((x>=3883&&(h>2138||h<2128))||(x<=3557&&(h>2058||h<2040)))g.free++;
            return true;
        }
        return false;
    }
    if(st!=0)return false;
    g.whole=max(g.whole,h);g.readers++;
    if(x<3564||x>3876){
        if((x<3564&&(h>2065||h<2032))||(x>3876&&(h>2145||h<2120)))g.high++;
        return true;
    }
    if(x<=3612){
        if(h>=2187)g.west++;
        g.near=max(g.near,h);
    }
    if(x>=3613)g.after=max(g.after,h);
    if(x>=3676)g.far=max(g.far,h);
    if(x>=3805)g.head=max(g.head,h);
    if(x>=3812&&x<=3828){
        g.shaft=max(g.shaft,h);
        if(h>=2187){
            g.exit++;
            if(!stop)stop=g.tick;
            return true;
        }
    }
    g.peak=max(g.peak,int(a.r));g.bank=max(g.bank,int(a.sr));
    g.n=max(g.n,int(a.tow));
    return false;
}
static void eastern(int,int,int,int,A){}
static bool margin(int,int){return false;}
static void bump(int){g.before++;}
void readmap(Game& a,int t);
int main(int argc,char**argv){
    require(argc==7,"map budget x hi speed options");
    ifstream in(argv[1]);Map m;m.read(in);
    int n=atoi(argv[2]),xe=atoi(argv[3]),h=atoi(argv[4]),v=atoi(argv[5]),opt=atoi(argv[6]);
    require(m.by==-2192&&m.bx==3544&&n<=51,"room");
    auto obj=make_unique<Game>(m,n,32|8527940);
    auto &p=*obj;
    p.start.exact=p.prepared.exact=p.swept.exact=p.bridge.exact=true;
    p.prepared.stage=1;p.swept.stage=2;p.bridge.stage=3;p.first=1;p.pilot=opt;
    p.seed(in,xe,h,v);
    while(p.tick<n){
        g={};g.tick=p.tick+1;
        p.advance();
        cout<<g.tick<<' '<<g.exit<<' '<<g.west<<' '<<g.before<<' '<<g.readers<<' '
        <<g.near<<' '<<g.after<<' '<<g.far<<' '<<g.head<<' '<<g.shaft<<' '
        <<g.farDanger<<' '<<g.peak<<' '<<g.bank<<' '<<g.whole<<' '<<g.high<<' '<<g.free<<' '
        <<g.n<<' '<<p.start.list.size()<<' '<<p.rows<<'\n';
        if(stop&&(opt&1))break;
        require(!p.won,"ceiling");
    }
}
~~~~~~

<a id="src-receiving-inc"></a>
## receiving.inc

[回到本节](README.md)

~~~~~~cpp
// Baton: permissive time-indexed controller, based on Stride.
// Every price is independent of witness inputs. The old branch that
// dropped a live varJumpSpeed on F0 is available as a negative control.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
#include <smmintrin.h>
using namespace std;

static void require(bool yes,const char* why){if(!yes){cerr<<why<<endl;exit(3);}}
constexpr int W=360, Y=216, LO=4, HI=356, N=Y*W, Q=213, INF=32767;
// q=0,1 normal incl Climb without/with stock; q=2 F0; q=3..12 U; q=13..22 diagonally up.
// 23/24 hot WB or spring; 25..34 other dashes. 35..48: launch/recent
// jump up to age 6; 49..56: launch/recent hyper up to age 3.
bool up(int q){return q>=3&&q<=12;}
bool diag(int q){return q>=13&&q<=22;}
bool flat(int q){return q>=25&&q<=34;}
bool hot(int q){return q==23||q==24||q==51||q==52;}
bool stuck(int q){return q>=59;}
bool normal(int q){return q<2||hot(q)||(q>=35&&q<59);}
bool locked(int q){return (q>=35&&q<59)||hot(q);}
bool stock(int q){return q==1||q==24||(q>=35&&q<59&&q%2==0);}
int rate(int q){return q>=49||hot(q)?7:q>=35?7-(q-35)/2:0;}
int tier(int k,bool full){return k==0?int(full):35+2*(7-k)+int(full);}
int age(int q){return stuck(q)?1+(q-59)%10:q==2?0:q>=25?q-24:(q-3)%10+1;}
int adr(int x,int f,int q=0){return (q*Y+f)*W+x;}
int cap(int u){return u>24000?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>24000?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    uint16_t fall,down,leg,tow,heat,wake,ready,amp;
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?sr2:0;sr2=right?sr3:0;sr3=right?sr4:0;sr4=0;
        sl=left?sl2:0;sl2=left?sl3:0;sl3=left?sl4:0;sl4=0;
    }
    // clk=1+min(11,age), plus 16 if a phase still in Dash has charge.
    bool grow(A t){
        struct Pair{__m128i x,y,z;};
        const auto a=bit_cast<Pair>(*this),b=bit_cast<Pair>(t);
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),176);
        auto e=_mm_max_epu16(a.y,b.y);
        auto f=_mm_max_epu16(a.z,b.z);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        change=_mm_or_si128(change,_mm_xor_si128(a.z,f));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e,f});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==48 && offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11);
A combine(A a,A b){a.grow(b);return a;}
static bool hit(int,int,A);
static void eastern(int x,int f,int distance,int right,A p);
static bool margin(int x,int f);
static void bump(int f);
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j<79)return j;if(j>=165)return (j-165)%2;if(j>=145)return 25+(j-145)%10;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
struct Table{
    int stage=0;
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        if(hit(stage,key,p))return;
        arc++;
        int k=key/N;require(k<53||k>=59,"reserved tier");
        if(flat(k)){
            require(p.leg<=2,"leg");
            if(p.leg)key=key%N+N*(145+(p.leg-1)*10+k-25);
        }else p.leg=0;
        if(normal(k)){
            int z=(p.grace>0)+2*int(p.hot>0||p.late>0);
            if(k<2&&p.fall)key=key%N+N*(165+8*((p.fall-1)/40)+2*z+k);
            else if(z)key=key%N+N*(79+22*(z-1)+lane(k));
        }
        auto &u=m[key];
        bool unseen=testing&&!u.clk;
        if(u.grow(p)){
            if(unseen)touched.push_back(key);
            revised++;
            if(!queued[key]){queued[key]=1;list.push_back(key);}
        }
    }
    void clear_test(){
        for(int k:touched){m[k]={};queued[k]=0;}
        touched.clear();list.clear();
    }
    void all(){
        list.clear();
        for(int i=0;i<int(m.size());++i)if(m[i].clk){
            list.push_back(i);queued[i]=1;
        }
    }
    template<class F> void drain(F op){
        for(int i:list){
            queued[i]=0;
            int x=i%W,f=(i/W)%Y,q=unpack(i/N);
            op(x,f,q,m[i]); if(exact)m[i]={};
        }
        list.clear();
    }
};
struct Box{int x,y,w,h;
    bool hits(int X,int F,int k) const{return x<X+4&&X-4<x+w&&y<F&&F-k<y+h;}
};
struct Map{
    int room,bx,by,left,right,foot,sx,sy,gx,gy;
    int limit=136;
    vector<Box> plates,spikes,springs,crumble;
    array<string,33> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==51,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
        if(limit<24&&Box{72+limit,72,24-limit,40}.hits(x,f,h))return true;
        for(int y=(f-h+24)/8;y<=(f-1+24)/8;y++)
            for(int i=(x-4+24)/8;i<=(x+3+24)/8;i++)if(tiles[y][i]=='1')return true;
        return false;
    }
    bool plate(int x,int f,int h)const{
        for(auto &b:plates)if(b.hits(x,f,h))return true;
        return false;
    }
    bool onPlate(int x,int f)const{
        for(auto &b:plates)if(b.y==f&&b.hits(x,f+1,6))return true;
        return false;
    }
    bool bot(int x,int f)const{return rock(x,f+1,6)||onPlate(x,f);}
    bool spike(int x,int f)const{
        for(auto &b:spikes)if(b.hits(x,f,6))return true;
        return false;
    }
};
struct Cell{
    int xl=0,xr=0;
    bool barb=false;bool threeR=false,threeL=false,edge=false,inside=false,stand=false,ground=false,charge=false,
         wall=false,right=false,left=false,blockedR=false,blockedL=false,mayR=false,mayL=false,
         slip=false,optional=false,spring=false,snap=false,drift=false;
    int bar=0; bool lip=false,near=false;
    unsigned corner=0;
};
struct Game{
    Map m;
    vector<Cell> cells;
    Table start,prepared,swept,bridge;
    int pilot=0;
    int first=0,dist=0,dx=0,L=250,E=301;
    int credit(int k)const{static constexpr int bound[31]={0,14,36,58,80,102,124,145,166,186,206,226,244,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250};return bound[k];}
    int range(int x,int k)const{
        while(k>0&&x<64+span(k))k--;
        return k;
    }
    int phase(A a)const{return clamp(int(a.wake)-7,0,30);}
    int span(int k)const{static constexpr int bound[31]={0,0,1,2,3,5,7,9,12,15,18,22,26,30,35,40,45,50,56,62,68,74,81,87,94,101,108,115,122,129,136};return bound[k];}
    int move(int k)const{static constexpr int bound[31]={0,0,1,2,2,3,4,4,5,6,6,7,8,8,9,10,10,10,11,12,12,12,13,13,13,14,14,14,14,14,14};return bound[k];}

    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){
        rebuild();
    }
    void rebuild(){
        fill(cells.begin(),cells.end(),Cell{});
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=(y!=72)&&a.ground;
            for(auto b:m.spikes)if(y==b.y+3&&b.hits(x,y,6)&&!(mode&512))a.barb=true;
            a.blockedR=m.rock(x+1,y,6);
            a.blockedL=m.rock(x-1,y,6);
            a.mayR=(!a.stand&&m.rock(x+1,y,11))||a.blockedR;
            a.mayL=(!a.stand&&m.rock(x-1,y,11))||a.blockedL;
            a.xl=a.blockedL||x==LO?x:at(x-1,y).xl;
            for(int s:{y-1,y})if(m.bot(x,s)||m.rock(x,s,11)){
                    for(int i=-4;i<=4;i++)if(!m.bot(x+i,s))a.slip=true;
                }
                // Corrections that finish here vertically can originate
            // in contact with a ceiling at this very height.
            for(int i=1;i<=5;i++){
                a.left|=m.rock(x-i,y,a.stand?6:11);
                a.right|=m.rock(x+i,y,a.stand?6:11);
            }
            a.wall=a.left||a.right;
            a.threeR=m.rock(x+3,y,a.stand?6:11);
            a.threeL=m.rock(x-3,y,a.stand?6:11);
            for(int h:{6,11})if(m.rock(x,y,h)&&!m.rock(x,y+1,h)){
                for(int d:{-1,1})for(int j=1;j<=5;j++)if(!m.rock(x+d*j,y,h)){
                    a.corner|=1u<<(d*j+5);break;
                }
            }
            for(int i=0;i<4;i++)a.snap|=m.bot(x,y+i);
            a.drift=m.plate(x,y,11);
            for(auto &z:m.plates)if(z.hits(x,y,11)&&y<=z.y+6)a.bar=max(a.bar,y-z.y);
            for(auto &z:m.springs)if(z.hits(x,y,11))a.spring=true;
            for(auto &z:m.crumble){
                a.threeR|=z.hits(x+3,y,11);
                a.threeL|=z.hits(x-3,y,11);
                for(int i=1;i<=5;i++){
                    a.left|=z.hits(x-i,y,11);
                    a.right|=z.hits(x+i,y,11);
                }
                a.wall=a.left||a.right;
                if(z.hits(x,y-1,11))a.optional=true;
                if(x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y-5&&y<=z.y+z.h+15)a.lip=true;
                if(y==z.y&&z.hits(x,y+1,6)){a.ground=true;if(y!=72)a.charge=true;}
                if(y<=z.y&&y>=z.y-3&&z.hits(x,z.y+1,6))a.snap=true;
                if((y==z.y||y==z.y+1)&&z.hits(x,z.y+1,6))a.slip=true;
                for(int h:{6,11}){
                    if(!z.hits(x,y,h)){
                        if(z.hits(x+1,y,h))a.mayR=a.lip=true;
                        if(z.hits(x-1,y,h))a.mayL=a.lip=true;
                    }
                    if(z.hits(x,y,h)&&!z.hits(x,y+1,h))a.corner=2047;
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+19)
                        a.corner=2047;
                }
            }
        }
        for(int y=0;y<Y;y++)for(int x=HI;x>=LO;x--){
            auto &a=at(x,y);
            if(y>3&&y<Y-4)for(int k=-3;k<=3;k++)
                for(int j=max(LO,x-5);j<=min(x+5,HI);j++)
                    if(at(j,y+k).wall)a.near=true;
            a.xr=a.blockedR||x==HI?x:at(x+1,y).xr;
        }
        // Ignore every possible slat/spring band when pricing the
        // remaining vertical distance to the socket. No x cost here.
        for(int f=5;f<Y;f++){
            int d=f-5;
            for(auto &s:m.plates)d-=clamp(f-(s.y-2),0,20);
            for(auto &s:m.springs)d-=clamp(f-(s.y-3),0,22);
            ceiling[f]=max(0,(d*1000-1000+4000)/4001);
        }
    }
    bool halt(int x,int f){
        if(f<=m.foot+5||at(x,f).optional)return true;
        for(int body:{6,11})if(!m.rock(x,f,body)&&m.rock(x,f-1,body))return true;
        return false;
    }
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        if(margin(x,f))return;
        if(f>m.sy)return;
        if(!start.testing){
            int t=horizon-tick,g=2192-f;
            static constexpr int need[33]={2187,2182,2178,2174,2170,2166,2162,2154,2152,2147,2143,2139,2135,2131,2126,2121,2116,2112,2107,2103,2098,2098,2095,2091,2082,2081,2076,2072,2068,2066,2063,2059,2056};
            if(t<=32&&max(2041,min(x<=68?2126:2400,g+1))<need[t])return;
        }
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&halt(x,z)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&halt(x,z)){
            start.add(adr(x,z,stock(q)),p);
            if(stock(q))start.add(adr(x,z,0),p);
        }
        start.add(adr(x,z,q),p);
        // A supporting column does not require nonnegative vy at
        // next read. Never force a refill: include the spent copy.
        if(stock(q))start.add(adr(x,z,q-1),p);
    }
    void rise(int x,int f,int q,A p){
        submit(x,f,q,p);
        auto &a=at(x,max(0,f));
        if(a.spring){
            A b=p;
            b.r=b.l=0;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    bool staticStep(int x,int f,int j){
        for(int y=f-4;y<=j;y++)for(int d:{-1,1})for(int h:{6,11})
            if(m.rock(x+d,y+1,h)&&!m.rock(x+d,y,h))return true;
        return false;
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2835:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        int u=gain+p.cred;
        int down=p.down+((q<2||flat(q))?((1000*p.fall+59)/60+2):0);
        if(mode&128)down=5002;
        int y0=f-u/1000,y1=f+down/1000;
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            v.down=min(1000,down+(f-y)*1000);
            if(a.stand||at(x,max(0,y-1)).stand||a.ground||a.slip||a.corner)v.down=1000;
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
            int riseMin=up(q)?4:diag(q)?2:hot(q)?1:locked(q)&&rate(q)>=5?1:0;
            if((riseMin>0||(mode&2097152))&&f-y<riseMin&&!at(x,max(0,y-1)).stand&&!a.optional&&!a.inside)continue;
            if(over){
                A c=v;c.cred=max(500,int(c.cred));
                for(auto b=a.corner;b;b&=b-1)rise(clamp(x+countr_zero(b)-5,LO,HI),y,q,c);
            }
            if(under){v.cred=max(500,int(v.cred));v.rx=v.lx=1000;}
            if(under)for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
            else if(!a.inside)rise(x,y,q,v);
        }
        if((flat(q)&&p.leg==0)||stuck(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
            corrected.down=1000;
            corrected.rx=corrected.lx=1000;
            if(b.mayR)corrected.r=max(p.r,p.sr);
            if(b.mayL)corrected.l=max(p.l,p.sl);
            if(b.lip&&(b.mayR||b.mayL))for(int i=x-1;i<=x+1;i++)for(int j=f-4;j<=f+4;j++)
                if(j>=f||((f>=72&&f<=76)&&j>=72)||((f>=56&&f<=60)&&j>=56)||staticStep(x,f,j))
                    rise(clamp(i,LO,HI),j,q,corrected);
            // Horizontal wall correction: dy<=4 instead of normal
            // vertical motion. Failed vertical prealignment permitted.
            for(int d:{-1,1})if(d<0?b.mayL:b.mayR)
                for(int h:{6,11})if(!m.rock(x,f,h)&&m.rock(x+d,f,h))
                    for(int v:{-1,1})for(int i=1;i<=4;i++){
                        int y=f+v*i;
                        if(m.rock(x+d,y,h)||!m.rock(x+d,y-v,h))continue;
                        int k=f;
                        while(k!=y&&!m.rock(x,k+v,h)&&!(v>0&&m.onPlate(x,k)))k+=v;
                        int z=m.rock(x+d,k,h)?x:clamp(x+d,LO,HI);
                        A t=corrected;t.clearWall();rise(z,k,q,t);
                    }
        }
    }
    void sweep(int x,int f,int q,A p){
        auto &o=at(x,f);
        if(!start.testing&&pilot&32){
            static constexpr int low[33]={2187,2182,2178,2174,2170,2166,2162,2154,2152,2147,2143,2139,2135,2131,2126,2121,2116,2112,2107,2103,2098,2098,2095,2091,2082,2081,2076,2072,2068,2066,2063,2059,2056};
            int t=horizon-tick,z=2193-f;
            int gain=q==2?0:up(q)?5:(flat(q)||stuck(q))?4:3;
            if(t<=32&&max(2041,z+gain)<low[t])return;
        }
        if(q==2||up(q)||(stuck(q)&&q<69)){swept.add(adr(x,f,q),p);return;}
        int l=o.xl,r=o.xr;
        int east=p.rx+reach(p.r),west=p.lx+reach(p.l);
        if(!(mode&1)){l=max(l,x-west/1000);r=min(r,x+east/1000);}
        eastern(x,f,east/1000,r,p);
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            if(tick>5&&!(mode&8388608)&&e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(tick>5&&!(mode&8388608)&&e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            if(tick>10&&!(mode&131072)){
                if(e<0&&!a.mayL){
                    v.sr=min<int>(205,v.sr);v.sr2=min<int>(205,v.sr2);v.sr3=min<int>(205,v.sr3);v.sr4=0;
                }
                if(e>0&&!a.mayR){
                    v.sl=min<int>(205,v.sl);v.sl2=min<int>(205,v.sl2);v.sl3=min<int>(205,v.sl3);v.sl4=0;
                }
            }
            if((pilot&8)&&tick>=11&&e<0&&!a.mayL)
                for(auto u:{&v.sr,&v.sr2,&v.sr3,&v.sr4})*u=min<int>(*u,520);
            if(e>=0&&a.mayR){
                v.saveR(p.r);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedR)v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.saveL(p.l);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedL)v.l=p.l;
            }
            swept.add(adr(i,f,q),v);
        }
    }
    void plan(int x,int f,int q,A p,bool air=true){
        auto &a=at(x,f);

        if(a.snap||a.drift||a.stand)p.down=1000;
        auto put=[&](int y,A u){prepared.add(adr(x,y,q),u);};
        if(a.ground&&(a.stand||a.optional||a.lip))p.rx=p.lx=1000;
        int before=p.cred;
        if(a.drift)p.cred=air?1000:min(1000,before+667);
        // If MoveVExact(3) hits the first pixel it may zero a positive
        // residue without changing the physical coordinate.
        if(a.ground)p.cred=max(500,int(p.cred));
        put(f,p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
            A v=p;v.cred=1000;put(f+i,v);
        }
        if(a.drift){
            int n=max(1,air?a.bar:0);
            for(int i=1;i<=n;i++){
                if(at(x,f-i).inside)break;
                if(!air&&before+667<1000)break;
                A v=p;v.cred=air?1000:before+667-1000;
                if(at(x,f-i).ground)v.cred=max(500,int(v.cred));
                put(f-i,v);
            }
        }
    }
    void begin(int x,int f,int source,A p){
        int ago=(p.clk&15)-1,t=min(11,ago+1);
        auto &a=at(x,f);
        bool active=!normal(source);
        bool floor=!a.barb&&a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if((mode&4096)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(v.wake)v.wake++;
        if(v.tow)v.tow--;
        v.ready=normal(source)&&rate(source)<=3;
        bool sample=(pilot&2)&&dist>0&&f>=71&&f<=116&&x>=24&&x<=62+dist;
        int L=(p.heat||sample)?250:0;
        int E=(1201*L+999)/1000;
        if(!a.blockedR)v.r=max(p.r,p.sr);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        if(v.hot)v.hot--;
        if(v.lease)v.lease--;
        if(v.late)v.late--;
        bool heat=p.heat;
        if(v.heat)v.heat--;
        if(sample&&L)v.heat=12;
        v.amp=L;
        heat=heat||v.heat;
        if(v.attack)v.attack--;
        v.grace=last;v.clk=t+1;
        v.fall=min(240,int(p.fall)+16);
        if(locked(source)||up(source)||diag(source)||stuck(source)||source==2)v.fall=16;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.fall=0;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            c.l=max(130,int(c.l));c.r=max(130,int(c.r));
            if(heat)c.r=cap(c.r+E);
            plan(x,f,2,c,false);
        }
        if(source==2){
            auto b=v;b.fall=0;b.clk=2+16*int(charge);
            b.r=max(170,int(v.r));b.l=max(170,int(v.l));
            plan(x,f,13,b);
            // F4: down-diagonal, straight down, horizontal including
            // a possible flattening of the diagonal at take-off.
            b.r=max(205,scale(v.r));b.l=max(205,scale(v.l));
            b.fall=170;b.leg=1;plan(x,f,25,b);
            b.l=b.r=0;b.fall=240;b.leg=2;plan(x,f,25,b);
            b.r=max(240,a.ground?scale(v.r):int(v.r));
            b.l=max(240,a.ground?scale(v.l):int(v.l));
            b.fall=0;b.leg=0;plan(x,f,25,b);
            b.r=b.l=0;b.clearWall();b.attack=17;
            plan(x,f,3,b);
        }else if(active&&age(source)<10){
            A b=v;
            if(flat(source)){b.fall=p.fall;}
            b.clk+=16*int(charge);
            plan(x,f,source+1,b,flat(source)&&!p.leg);
        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        if(heat&&!active&&rate(source)<=3)c.r=max(157+E,int(c.r));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                auto cut=[&](A h,int v){
                     if(!(pilot&4))return h;
                     v=v==170?520:920;

                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };

                int k=rate(source);
                if(hot(source)){

                    // -160 ... -130 -> at least 105.007, or a new action.
                    A d=cut(z,source>=51?240:170);
                    if(!(mode&4194304))plan(x,f,49+charge,d,false);
                    plan(x,f,tier(7,charge),d,false);
                }else{
                    int lo=(k<=3&&(a.near||p.tow||(first&&f>=48&&f<=128&&x>=10&&x<=75+dist)))?0:max(0,k-1);
                    int hi=(k<=3&&(a.near||p.tow||(first&&f>=48&&f<=128&&x>=10&&x<=75+dist)))?3:k;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    if(p.lease&&k<7)plan(x,f,tier(7,charge),z,false);
                    if(p.lease&&k<=3)plan(x,f,tier(4,charge),z,false);
                    if(k<=3&&(a.near||p.tow||(first&&f>=48&&f<=128&&x>=10&&x<=75+dist))){
                        A h=z;h.r=h.l=160;
                        if(heat)h.r=157+E;
                        if(first&&f>=72&&f<=82&&x>=26&&x<=62+dist)h.tow=13;
                        plan(x,f,49+charge,h,false);
                        h.hot=h.late=h.attack=h.grace=0;h.lease=12;h.l=205;h.r=heat?205+E:205;
                        plan(x,f,tier(7,charge),h,false);
                    }
                }
                if(p.hot){
                    A h=cut(z,170);h.late=h.attack=h.lease=0;
                    plan(x,f,23+charge,h,false);
                }
                if(p.late){
                    A h=cut(z,240);h.late=min(6,int(h.late));h.hot=h.lease=0;
                    plan(x,f,51+charge,h,false);
                }
            }
        }
        if(p.attack&&a.wall){
            A z=c;z.fall=0;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left)z.r=0;
            if(!a.right)z.l=0;
            if(heat)z.r=170+L;
            plan(x,f,23+charge,z,false);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||(flat(source)&&!p.leg));
        if(!up(source)&&(canL||canR||launch||align)){
            int fixed=(active&&launch?260:205);
            A z=c;z.fall=0;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));
            if(heat)z.r=cap(z.r+E);
            plan(x,f,35+charge,z,align);
            if(active&&launch){
                z.l=325;z.r=heat?325+(5*L+3)/4:325;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            z.down=1000;
            for(int i=0;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside){
                        for(int n=0;n<=int(at(u,f-i).snap?4:1);n++){
                            if(at(u,f-i+n).inside)break;
                            A w=z;if(n)w.cred=1000;
                            climb.emplace_back(adr(u,f-i+n,charge),w);
                        }
                    }
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.l=205;z.r=heat?205+E:205;z.rx=z.lx=z.down=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void relay(int x,int f,int q,A p){
        // Position after the last player tick, before the next player's
        // tests. A rider can move even while in Dash. The later ClimbHop
        // read is after the ground test and before restoring wall speed.
        int towstep=dx;
        bool in=dx>0&&x>=24&&x<=64+dist&&f>=69&&f<=118;
        if(!in&&!p.tow){
            bridge.add(adr(x,f,q),p);
            return;
        }
        if(in){
            p.heat=12;
            p.amp=250;
        }
        int direct=in?dx:0;
        // At the top even offer the entire distance to the leading
        // edge, without needing IsRiding / pre-drop exclusivity.
        if(!(mode&8192)&&in&&f<=72)direct=max(direct,60+dist-x);
        int lo=(in&&f>=72&&f<=74)?72:f;
        int hi=f+((in&&f<=75)?14:0);
        // The MoveV(1) part requires overlap with the moved car
        // one pixel higher, including near its underside.
        if(in)hi=max(hi,f+4);
        p.rx=p.lx=1000;
        if(in)p.cred=1000;
        p.down=1000;
        for(int y=lo;y<=hi;y++){
            if(at(x,y).inside&&direct==0)continue;
            A a=p;
            if((mode&256)&&in&&y>=70&&y<=82)a.tow=1;
            int limit=min(HI,x+direct);
            bool ground=false;
            if(a.tow){
                for(int k=x;k<=limit;k++)if(at(k,y).ground)ground=true;
                if(ground){
                    a.grace=6;a.down=a.cred=1000;
                    if(y!=72&&(p.clk&15)>=6)a.clk=normal(q)?28:(a.clk|16);
                }
                limit=min(HI,at(limit,y).xr);
                limit=min(limit,x+direct+towstep);
            }
            for(int i=x;i<=limit;i++){
                if(at(i,y).inside)continue;
                bridge.add(adr(i,y,q),a);
            }
        }
    }

    void advance(){
        tick++;
        if(mode&16)start.all();
        if(first){
            int k=clamp(tick-12,0,30);
            dist=min(64,(k*k*9+99)/100+2);
            if(k==0)dist=0;
            dx=k?min(8,2+k/2):0;
            start.drain([&](int x,int f,int q,A a){relay(x,f,q,a);});
            bridge.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});
        }else start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void seed(istream&,int xe,int h,int v){
        for(int q=1;q<=78;q++){
            if(q>=53&&q<59)continue;
            if((pilot&16)&&!normal(q))continue;
            if(normal(q)&&!stock(q))continue;
            for(int i=20;i<=xe-3544;i++){
                if((up(q)||q==2||(stuck(q)&&q<69))&&i+3544>3575)continue;
                for(int g=2012;g<=h;g++){
                    int f=2192-g;
                    if(m.rock(i,f,6))continue;
                    A a{};a.clk=normal(q)?12:17+age(q);
                    a.down=a.rx=a.lx=a.cred=500;a.fall=240;
                    a.r=a.l=v;a.saveR(v);a.saveL(v);a.lease=12;a.heat=pilot>>8;a.amp=250;
                    a.attack=18;a.hot=a.late=18;
                    if(q==2||up(q)||stuck(q)||diag(q)||locked(q))a.fall=0;
                    if(flat(q)){
                       for(int leg=0;leg<=2;leg++){
                           a.leg=leg;a.fall=leg==2?240:leg==1?170:0;start.add(adr(i,f,q),a);
                       }
                    }else start.add(adr(i,f,q),a);
                }
            }
        }
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=bridge.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,24>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la>>a.fall>>a.down>>a.leg>>a.tow>>a.heat>>a.wake){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<=195,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                start.add(old,pre);advance();
                auto v=start.m[k];
                if((normal(q)||flat(q))&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&start.m[ix].leg==a.leg&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }
                if((y<=5?!tops[x]:!a.le(v)||v.leg!=a.leg)){
                    cerr<<"sample "<<m.room<<" t="<<t<<" prev "<<old%W<<" "<<old/W%Y<<" "<<old/N<<" now "<<x<<" "<<y<<" "<<q<<" after "<<checks<<endl;
                    print(pre);print(a);print(v);exit(5);
                }
                checks++;
                bridge.clear_test();start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
};
~~~~~~

<a id="src-refine-py"></a>
## refine.py

[回到本节](README.md)

~~~~~~python
"""Pilot contracts in the sealed shaft: no run used as a premise."""
from mechanic import *
def constrained():
    a,b,c=timetable()
    a=change(a,'        int z=f;\n        if(at(x,z).inside)return;', '''        int z=f;
        if(at(x,z).inside)return;
        if(!start.testing){
            if(tick==11&&(options&1)){
                for(auto w:{&p.l,&p.r,&p.sr,&p.sr2,&p.sr3,&p.sr4,&p.sl,&p.sl2,&p.sl3,&p.sl4})
                    *w=min<int>(750,*w);
            }
            int H=2088-f,t=horizon-tick-1;
            if((options&2)&&x<317&&H<2029&&t>=0){
                if(max(1929,H+1)*1000+4001*t+2000<2029000)return;
                if(H>1960&&t<17+(min(H,2014)-1960+7)/8){
                    int fast=normal(q)?0:max(0,10-age(q));
                    if(stock(q)||p.clk>=16)fast+=10;
                    int gain=2668*t+1333*min(t,fast);
                    if((H+1)*1000+gain+2000<2029000)return;
                }
            }
        }''')
    a=change(a,'if(tick>5&&!(mode&8388608)','if(tick>5&&((options&4)||!(mode&8388608))',2)
    a=change(a,'if(tick>10&&!(mode&131072))','if(tick>10&&((options&4)||!(mode&131072)))')
    return a,b,c
def price(prog=constrained):
    l,n,a,b,opt=sys.argv[1:6]
    v=test(l,int(n),int(a),int(b),int(opt),mod=prog,write='-'.join(sys.argv[1:6]))
    for clock,rows in [(cold,[q for q in v['body']if(q[3]<0)==cold])for cold in (True,False)]:
        if rows:print('cold',clock,'from',rows[0][0],'gate',[(r[0],r[23],r[22],max(r[20],r[21],r[25]))for r in rows if r[23]][:9],max(q[12]for q in rows),flush=True)
if __name__=='__main__':price()
~~~~~~

<a id="src-repaid-py"></a>
## repaid.py

[回到本节](README.md)

~~~~~~python
"""Scoped falsification and next-check controls from chapter origin."""
from pulse import *
def loans():
    T,y,digest=dk.sl.root()
    cases=[];allmoves=[];meta=[]
    keys=['','R','L','G','U','D','R,G','L,G','R,J,K','L,J,K','G,J,K','R,G,J,K','L,G,J,K',
           'D,R,X','U,R,Z','L,D,X,J','R,G,U,X','R,Z,J','U,X','L,U,X','L,G,U']
    for n,target,event in [('9',21,1837),('9b',28,1968)]:
        u=13 if n=='9'else 14
        offset=read(film.D/(n+'.state'))['frame']-read(film.START)['frame']
        raw=film.sim.expand(T[u]);i=next(i for i in range(len(raw))if y['times'][offset+i]==(event+target)*170000)
        prefix=film.sim.compress(raw[:i])
        # Inputs start at the ORIGINAL real chapter beginning, not at
        # the common projection that the test will compare against.
        original=film.join(T)
        bare=film.sim.compress(film.sim.expand(original)[:offset+i])
        need(film.sim.expand(bare)[offset:]==raw[:i],'origin word')
        suffixes=[['L,J,K'],*([ 'L,J,K',x]for x in keys)]
        allmoves.extend(dict(inputs=bare+film.sim.compress(w),time=True,rows='last',stop_on_room=False,player=True)for w in suffixes)
        meta.append([n,target,event,prefix,offset,i,len(suffixes)])
    out,=film.runs([dict(batch=allmoves)])
    pos=0
    for n,target,event,prefix,offset,i,count in meta:
        rows=out['results'][pos:pos+count];pos+=count
        def readout(r):
            p=r['player']
            return [r['time']//170000,*p['Position'],*p['Speed'],p['wallSpeedRetained'],p['wallSpeedRetentionTimer'],p['wallBoostTimer'],p['moveX'],p['wallBoostDir']]
        a=readout(rows[0]);later=[readout(v)for v in rows[1:]]
        need(all(v['ok']and not v.get('warnings')and v['stop']=='done' for v in rows),'origin check')
        need(a[0]==event+target and a[1:5]==([3298,-1958,-130,-105]if n=='9'else[3834,-2095,-130,-105]),'reversal')
        need(a[6]>0 and a[7]<=0 and math.ceil(a[5])==(210 if n=='9'else 623),'unpaid')
        need(all(t[0]==a[0]+1 and t[6]<=0 for t in later),'erased')
        cases.append(dict(n=n,stem=prefix,offset=offset,tap=i,paid=a,readings=later))
    return dict(files=digest,keys=keys,tap='L,J,K',cases=cases)
if __name__=='__main__':
    q=loans();print([a['paid']for a in q['cases']]);keep(D/'repayment.json',q,'--write'in sys.argv)
~~~~~~

<a id="src-review9-py"></a>
## review9.py

[回到本节](README.md)

~~~~~~python
"""Price-only sensitivity. Delta means hypothetically raising a certified
floor; it is NOT a measured improvement of the physical movement bound."""
from assay9 import *
from itertools import combinations
G=('plain9','reset9','long9','trunk10','return10','exit11','late11','early11','west','head','middle')
def ledger(S,k=1):
    r=lambda tag:k*int(tag in S)
    first=663+r('head')+708+r('middle')
    direct=80+min(97+r('plain9'),97+r('reset9'))
    wide=181+r('long9')
    to11=min(direct+178+r('trunk10'),wide+174+r('return10'))
    after=min(353+47+r('exit11'),400+r('late11'))
    e=min(to11+after,min(direct,wide)+582+r('early11'))
    return first+min(e,791+r('west'))
def examine():
    # Covers of affected floor groups. Costs within a group still need
    # simultaneous repairs. There is no assumption they cost equal CPU.
    need(sh(D/'certificate.json')=='2e95f7d237d4336be221d9448889d21639cd8edcfe2b9bab5518ee0484a2c271'and
         read(D/'certificate.json')['bill']==solve()['bill']and ledger([])==2126,'input')
    m={}
    for d in [1,4,5,11,36,37]:
        ok=[]
        for e in range(10):
            for v in combinations(G[:9],e):
                if any(set(w).issubset(v)for w in ok):continue
                if ledger(v,d)>=2126+d:ok.append(v)
        m[str(d)]=[list(v) for v in ok]
    need(sorted(m['1'])==sorted([['exit11','late11'],['trunk10','return10'],
        ['plain9','reset9','long9'],['plain9','reset9','return10'],['long9','trunk10']]),'minimal cuts')
    need(all(ledger([v],1)==2126 for v in G[:9])and all(ledger([v],1)==2127 for v in G[9:]),'single')
    return dict(units='hypothetical group-price delta, not physical costs',labels=G,firstGain=[ledger([x])-2126 for x in G],
        effects=[[k,*[ledger(v,k)-2126 for v in (G[:1],G[:3],G[3:5],G[5:7],G[:8],G[:9],G[10:])]]for k in [1,4,5,11,36,37,100]],
        minimal=m)
if __name__=='__main__':
    z=examine();keep(D/'review.json',json.loads(json.dumps(z)),'--write'in sys.argv)
    print(z['firstGain'],z['minimal']['1'],z['effects'])
~~~~~~

<a id="src-sector-py"></a>
## sector.py

[回到本节](README.md)

~~~~~~python
"""Testing ingress sensitivity and dynamic order. Masks are options, not conclusions."""
from latch import *
def sector():
    a,b,c=latch()
    # Force new mouth preconditions before vertical shoulder grab.
    a=change(a,'bool side=abs(x-68)<=2||abs(x-100)<=2;','bool side=(abs(x-68)<=2||abs(x-100)<=2)&&f<=124;')
    # The x in every signature below is relative inside the kernel.
    a=change(a,'if(tick>5&&((options&4)','if(frozen&&tick>5&&((options&4)',2)
    a=change(a,'if(tick>10&&((options&4)','if(frozen&&tick>10&&((options&4)')
    # First powers: ordinary launches cannot create velocity or climb
    # until near a wall. No H correction through empty air.
    a=change(a,'if(!frozen||!(options&16)||tick<=11)return h;',
             '''if(!(options&16)||!frozen)return h;''')
    # Trigger on 3308..3340 after both movements, normal sideline.
    c=change(c,'int cold=0;','int cold=0,filterOpt=0;')
    c=change(c,'    a.options=opt;','    a.options=opt; filterOpt=opt;')
    c=change(c,'if(o.t>=o.anchor-1&&o.t<=o.clock)paid.push_back({key,a,o.t});','''if(o.t>=o.anchor-1&&o.t<=o.clock){
                if((filterOpt&128)&&x==3340&&h<2016){a.r=min<int>(a.r,73);a.sr=a.sr2=a.sr3=a.sr4=0;}
                paid.push_back({key,a,o.t});
            }''')
    # Permit skipping the cold rows after the last activation ticket.
    return a,b,c
if __name__=='__main__':price(sector)
~~~~~~

<a id="src-shadow-py"></a>
## shadow.py

[回到本节](README.md)

~~~~~~python
"""Track one optimistic control path to diagnose the next shelf."""
from alley import *
def track(s):
    s=change(s,'int options,t;','''int options,t;
static int witness[62][2*(52+11*12)*X];
static array<int,X> tag;
static int which=0,root=0;
void pay(Row& a,int i,int h){
    if(a[i]>=h)return;
    auto key=int(&a-&nxt[0])*X+i;
    witness[t][key]=root*X+tag[which];a[i]=h;
}
void grow(Row&a,int i,int h,int src){
    if(a[i]>=h)return;
    tag[i]=tag[src];a[i]=h;
}''')
    s=change(s,'update(a[x],clip(x,a[x-1]));','grow(a,x,clip(x,a[x-1]),x-1);')
    s=change(s,'update(a[x],clip(x,a[x+1]));','grow(a,x,clip(x,a[x+1]),x+1);')
    s=change(s,'int mx=0;','int mx=0,xi=0;')
    s=change(s,'mx=max(mx,min(2126000,u[i]));','if(mx<min(2126000,u[i])){mx=min(2126000,u[i]);xi=i;}')
    s=change(s,'update(u[i],mx);','grow(u,i,mx,xi);')
    s=change(s,'h=clip(j,h);update(u[j],h);','h=clip(j,h);grow(u,j,h,x);')
    if 'update(a[j],clip(j,u));'in s:s=change(s,'update(a[j],clip(j,u));','pay(a,j,clip(j,u));')
    else:s=change(s,'update(a[j],clip(j,h));','pay(a,j,clip(j,h));')
    s=change(s,'update(a[x],clip(x,h));','pay(a,x,clip(x,h));')
    s=change(s,'    fan(a);','''    root=idx(k,c,d);for(int i=0;i<X;i++)tag[i]=i;
    fan(a);auto saved=tag;''')
    s=change(s,'        Row b=a;','        Row b=a;tag=saved;')
    s=change(s,'        for(int i=0;i<X;i++)b[i]=drift','        auto before=tag;\\n        for(int i=0;i<X;i++)b[i]=drift'.replace('\\n','\n'))
    s=change(s,'        Row regular=b;','        tag=before;Row regular=b;')
    s=change(s,'int f=drift(i,b[i],false);','which=i;int f=drift(i,b[i],false);')
    s=change(s,'int h=b[i];if(!h)continue;','which=i;int h=b[i];if(!h)continue;')
    s=change(s,'if(b[i])emit(nxt','if((which=i,b[i]))emit(nxt')
    s=change(s,'int h=z[i];if(!h)continue;','which=i;int h=z[i];if(!h)continue;')
    s=change(s,'int h=regular[i];if(!h)continue;','which=i;int h=regular[i];if(!h)continue;')
    s=change(s,'        swap(nxt,old);','''        static Map seen[62];
        if(t==1)seen[0]=old;
        swap(nxt,old);seen[t]=old;''')
    s=change(s,'            break;','''            int p=best*X+site-L;
            for(int j=t;j>=0&&p>=0;j--){
                int k=p/X,z=k/2;assert(z<184);
                cout<<j<<' '<<p%X+L<<' '<<seen[j][k][p%X]<<' '<<(z<52?z:z<64?11:22+(z-64)/12)<<' '<<k%2<<' '<<(z<52?0:(z-52)%12)<<'\\\\n';
                p=witness[j][p];
            }
            break;'''.replace('\\\\n','\\n'))
    return s
def get(rows,src=None):
    a=run(('',graphics()+'\n'.join(' '.join(map(str,r))for r in rows)+'\n',track(src or txt('flight.cpp'))),[])['body']
    out=[]
    while a:
        n=a[0][-4]
        p=a[1:n+2][::-1];need([k[0]for k in p]==list(range(n+1)),'chain')
        out.append(p);a=a[n+2:]
    return out
def short(p,full=True):
    last=0
    for t,x,h,k,c,d in p:
        if full or abs(last-x)>6 or k==0 or t==len(p)-1:print(t,x,h,k,c,d)
        last=x
if __name__=='__main__':
    a=get(smoke()[:3])
    short(a[0]);short(a[-1],False)
~~~~~~

<a id="src-thermal-py"></a>
## thermal.py

[回到本节](README.md)

~~~~~~python
"""9b: separate the ability to brake from the upper bound on vertical rise.
Pilot; not a price unless supported by a transition cover and control tests.
"""
from pursuit import *
from functools import lru_cache as c
from bisect import bisect_right
GO=2187000
LOW=2041000
def layout():
    _,r,at,F=s.atlas()
    # Include the car at any reachable position and the removable block.
    other=[]
    for i in r['9b']['entities']:
        if i['type']not in ('zipMover','crumbleBlock'):continue
        dx=64 if i['type']=='zipMover' else 0
        other.append((i['x'],i['x']+i['width']+dx,-i['y']-i.get('height',8)))
    # Partition position by class BEFORE the high slat is taken.
    def top(x,g,m):
        if s.box(x-4,-g-m,8,m)&F:return False
        return bool(s.box(x-4,-g-m-1,8,1)&F)or any(l<x+4 and x-4<r and g+m==b for l,r,b in other)
    sets=[]
    for lo,hi in ((3500,3804),(3837,3895),(3676,3836)):
        cells={}
        for g in range(2040,2188):
            a={x for x in range(lo,hi+1)for m in (6,11)if top(x,g,m)}
            if a:cells[g]=[min(a),max(a)]
        sets.append(cells)
    return sets
def up(j):return 1<=j<=10
def ang(j):return 12<=j<=21
def stale(j):return 22<=j<=31
def flat(j):return j>=32
def norm(j):return stale(j)or j==11
@c(None)
def head(q):
    need(len(q)==22 and any(q),'empty/bad 22-entry offer')
    picks={}
    for k,(v,h) in enumerate(zip(range(22),q)):
        if h:
            for u in ar.pocket.targets(k):
                for z in range(3):
                    for d in range(12 if norm(u)else 1):
                        i=(u,1,z,d)
                        picks[i]=max(picks.get(i,0),max(LOW,h*1000+500))
    return tuple(picks.items())
@c(None)
def recharge(y,z):
    return max([LOW]+[min(y,s*1000+1000)for s in ar.PAYG[z] if s*1000<=y])
@c(None)
def board(y,z,align):
    a=y
    for s in ar.BDS[z]:
        p=s*1000
        if y>=p-15000:a=max(a,min(p+1000,y+667))
        if align and y>=p-6000:a=max(a,min(p+1000,y+7000))
    return a
def press(y,z):return max(y,2121000)if z==0 and y>=2118000 else y
def arrows(i):
    k,c0,z,d=i
    for a,b,charge,p in ar.arrows(k,c0):
        if charge and (d>0 or up(k)or ang(k)):continue
        yield0=(a,b,charge,p)
        yield yield0
@c(None)
def links(i):return tuple(arrows(i))
def climb(h,i,e,dry):
    k,c0,z,d=i
    a,b,charge,p=e
    y=press(h,z)
    if charge:y=press(recharge(y,z),z)
    v=board(y,z,p in (2,4,5))
    if p==5:
        m=ar.corner(v)
    elif p==1:m=v
    elif up(a):m=v+4001
    elif ang(a):m=v+2830
    else:m=v
    return v,m
def gain(d):return min(2668,250*d+1)
def engine(q,n=48,clip=False,verbose=True,layout0=None):
    st={i:(h,())for i,h in head(tuple(q))}
    if layout0 is None:layout0=layout()
    ceilings=[sorted(v*1000 for v in z)for z in layout0]
    for t in range(1,n+1):
        A={}
        def put(i,v,desc):
            if i not in A or A[i][0]<v:
                A[i]=(v,pref+(desc,))
        for i,(h,pref)in st.items():
            k,c0,z,d=i
            for e in links(i):
                a,b,charge,p=e;v,m=climb(h,i,e,False)
                for w in range(3):
                    if p in(2,3)and(z==0)!=(w==0):continue
                    def emit(y,j):
                        if (z==1)!=(w==1) and y<2128000:y=min(y,2088000)
                        if clip and ar.capstone(t,p):y=min(y,2059000)
                        return put((a,b,w,j),press(y,w),(k,z,d,p,charge,a,w,j,press(y,w)))
                    if norm(a)and p!=5:
                        lo=d-1 if d>=4 else 0
                        # For ordinary / canceled, permit any upward speed
                        # and a new wall contact on every available read.
                        for j in range(lo,12):
                            y=m+gain(j)
                            if j==0:y=max(y,m+2001) # overprice grab after any available bill
                            emit(y,j)
                        if lo:
                            u=bisect_right(ceilings[w],m+2668)
                            if u:emit(ceilings[w][u-1]+1000,0)
                    else:emit(m,0)
        st=A
        v,tr=max(st.values())
        if v>=GO:
            if verbose:
                print(t,v)
                print(' '.join('%d/%d.%d%s:%.2f'%(k,z,d,'+'if ch else '',y/1000)for k,z,d,p,ch,*_,y in tr))
            return t,tr
    return n+1,[]
if __name__=='__main__':
    u=layout();print(u)
    for q in [[2063]*22,[2058]*22,[2058 if i==11 else 0 for i in range(22)],[2054 if i==11 else 0 for i in range(22)]]:
        engine(q,clip=True,layout0=u)
~~~~~~

<a id="src-toll-py"></a>
## toll.py

[回到本节](README.md)

~~~~~~python
"""Time-normalized physical front. Derive pricing obstructions before queuing a sweep."""
from clutch import *
def catalog(model=unit):
    a,b,c=model()
    c=change(c,'o.seeds++;','''o.seeds++;
            int g=x<=3308?0:x>=3340?1:2;
            int h1=int(stock(q)||a.clk>=16),h2=int(a.hot||a.late||a.attack);
            int *v=hist[g*4+h1*2+h2];
            v[0]++;v[1]=max(v[1],h);v[2]=max(v[2],int(a.r));v[3]=max(v[3],int(a.sr));
            v[4]=max(v[4],int(a.tow));v[5]=max(v[5],int(a.lease));
            v[6]=max(v[6],int(a.attack));v[7]=max(v[7],int(a.hot));
            v[8]=max(v[8],int(a.late));v[9]=max(v[9],int(a.clk));''')
    c=change(c,'int cold=0;', 'int hist[12][10];int cold=0;')
    c=change(c,'a.advance();row();','''fill_n((int*)hist,120,0);
        a.advance();
        for(int i=0;i<12;i++)if(hist[i][0]){
            cout<<o.t<<' '<<i;for(int k:hist[i])cout<<' '<<k;cout<<'\\n';
        }
        row();''')
    return a,b,c
def trade(a,b,c,model=catalog):
    v=run(model(),[a,65,0,b,c])
    keep(D/('sides'+a+str(b)+'-'+str(c)+'.json'),v,True)
    return v
if __name__=='__main__':trade(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
~~~~~~

<a id="src-verify-cam-py"></a>
## verify_cam.py

[回到本节](README.md)

~~~~~~python
"""Verify completed ledgers; optional longer, read-only, kernel replays."""
from negative9 import *
import argparse,logic9
def source_files(write=False):
    files={}
    for prefix,src in [('pricing',balanced9()),('receiving',bayq.full())]:
        for ext,a in zip(('inc','map','cpp'),src,strict=True):
            f=D/(prefix+'.'+ext)
            if write:f.write_bytes(a.encode())
            need(f.read_bytes()==a.encode(),'generated '+f.name)
            files[f.name]=sh(f)
    mods=('cam mechanic refine clutch toll latch sector chisel gallery ratchet index9 '
          'official9 polarity9 bay bayq invoice9 warrant9 assay9 metered pulse repaid negative9 logic9').split()
    need(all(Path(sys.modules[m].__file__).resolve()==D/(m+'.py')for m in mods),'module names')
    add=['Cam.lean','Ledger.lean','verify_cam.py','diagnose.log','film.json','repayment.json',
         'counter.json','clock.cpp','bay.cpp','drive.cpp']
    for name in [*(k+'.py'for k in mods),*add]:files[name]=sh(D/name)
    for k in CONFIG:
        for f in [pier(k),pier(k).with_suffix('.nodes.gz'),*(pier(k,l,h)for l,h in CONFIG[k][2])]:
            files[f.name]=sh(f)
    for m in BAYS+[BAD]:files[bay(m).name]=sh(bay(m))
    return files
def group(z):
    offers=z['transfers']['offers'];pairs=z['prices']['pairs']
    a=[]
    for j in range(len(BAYS)-1):
        g=[u for u,v in zip(offers,pairs,strict=True)if v[0]==j]
        base=BAYS[j]
        need(all(u[2]+base[0]+1>=97 and int(u[4]==11)==u[9]for u in g),'by date')
        a.append([len(g),min(x[2]for x in g),max(x[2]for x in g),*[max(x[i]for x in g)for i in range(5,9)]])
    need(sum(x[0]for x in a)==305,'assignment')
    z1,z2=[sum(x[4]for x in z['transfers']['rows']),sum(x[-1]for x in z['receivers'])]
    need([z1,z2]==[354914656,58528874],'totals')
    return dict(vertical=[z1,z2],buckets=a)
def check(write=False):
    need(__debug__,'ordinary run')
    par=pins();symbols=sources();bounds=geometry();t=timing();cut=barrier()
    z=solve();account=group(z);tests=stress(z);controls=paid()
    logic=logic9.lean(z,write)
    need(len(tests['mutations'])==33 and logic['count']==29,'scope')
    files=source_files(write)
    obj=dict(parents=par,files=files,sources=symbols,geometry=bounds,timing=t,barrier=cut,
             **z,account=account,negative=tests,controls=controls,proof=logic,liveGameAdvanced=False)
    f=D/'certificate.json';buf=(json.dumps(obj,indent=1,ensure_ascii=False)+'\n').encode()
    if write:f.write_bytes(buf)
    need(f.read_bytes()==buf,'receipt')
    print('Cam9:',account['vertical'],len(z['transfers']['offers']),z['bill']['lower'],z['bill']['ms'],
          'west',z['bill']['west'],'gap',z['bill']['gap'],'sha256',sh(f),flush=True)
    return obj
def redo(task):
    idx=['start','middle','last','receiver','films','parent'].index(task)
    if idx<3:
        windows=CONFIG['I'][2]
        debit('I',63,285,[[(0,0),*windows[:2]],windows[2:4],windows[4:]][idx],False)
        if idx==2:debit('R',40,284,[(0,0),*CONFIG['R'][2]],False)
    if idx==3:
        for m in BAYS+[BAD]:
            u=bayq.trial(bayq.full,m,False)
            need(u==read(bay(m)),'full repeat '+str(m))
    if idx==4:
        raw();pulse.proof();need(repaid.loans()==read(D/'repayment.json'),'reversal')
    if idx==5:
        subprocess.run([sys.executable,A0/'verify_arc.py'],check=True,timeout=410)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    m=p.add_mutually_exclusive_group()
    m.add_argument('--redo',choices=['start','middle','last','receiver','films','parent'])
    m.add_argument('--write',action='store_true')
    opts=p.parse_args()
    if opts.redo:redo(opts.redo)
    check(opts.write)
~~~~~~

<a id="src-warrant9-py"></a>
## warrant9.py

[回到本节](README.md)

~~~~~~python
"""Physical checks for Cam9. Discrete graphs do not prove their own
relation to Player.cs. See MOTOR.md for the forward simulation obligation."""
from invoice9 import *
from fractions import Fraction as Q
sys.path.insert(0,str(P/'alcove9'))
import portal as ar
import banks
A0=P/'arc12a'
A_SHA='81d44d766a2e5a54811b13cca8fcedee71340f90893290ee9f39ad25e2721ace'
K=s.curve9.timing.rails.KB
def pins():
    need(Path(ar.__file__).resolve()==P/'alcove9/portal.py'and
         Path(banks.__file__).resolve()==P/'switch9/banks.py','import')
    need(sh(A0/'certificate.json')==A_SHA,'Arc12a')
    a=cert('arc12a')
    chain=dict(**a['parents'],arc12a=A_SHA)
    for n,x in chain.items():need(sh(P/n/'certificate.json')==x,'chain '+n)
    for n in ['arc12a','alcove9','switch9','hem','gantry','lock12','keystone12','sluice12']:
        for f,x in cert(n)['files'].items():need(sh(P/n/f)==x,n+' '+f)
    need(a['bill']['lower']==2115 and not a['liveGameAdvanced'],'parent')
    return chain
def sources():
    need(banks.sources()==cert('switch9')['sources']and ar.anchors()==cert('alcove9')['sources'],'citations')
    out=[]
    def src(obj,*terms):
        z=K/(obj+'.cs')
        data=z.read_text(encoding='utf-8-sig')
        idx=s.old.parent.hem.terms3.pl.order(data,terms)
        out.append([obj,sh(z),idx])
        return data
    zm=src('ZipMover','class ZipMover : Solid','public override void Update()', 'base.Update();',
           'private IEnumerator Sequence()', 'if (!HasPlayerRider())', 'yield return 0.1f;',
           'while (at < 1f)','yield return null;', 'at = Calc.Approach(at, 1f, 2f * Engine.DeltaTime)',
           'Ease.SineIn(at);','MoveTo(vector);','yield return 0.5f;', 'yield return null;','MoveTo(position);')
    need('Speed =' not in zm and 'Speed.' not in zm,'no autonomous speed')
    src('Platform','public override void Update()', 'base.Update();','LiftSpeed = Vector2.Zero;',
        'LiftSpeed.X = moveH / Engine.DeltaTime;', 'int num = (int)Math.Round(movementCounter.X);','if (num != 0)')
    src('Solid','public override void Update()', 'base.Update();','MoveH(Speed.X * Engine.DeltaTime);',
        'MoveV(Speed.Y * Engine.DeltaTime);','public override void MoveHExact','GetRiders();', 'player.MoveV(1f);',
        'X += move;', 'MoveStaticMovers', 'entity.MoveHExact(moveH, entity.SquishCallback, this);',
        'entity.LiftSpeed = LiftSpeed;', 'else if (riders.Contains(entity))','entity.LiftSpeed = LiftSpeed;')
    src('Actor','public float LiftSpeedGraceTime = 0.16f;', 'currentLiftSpeed = value;', 'lastLiftSpeed = value;',
        'liftSpeedTimer = LiftSpeedGraceTime;', 'public virtual bool IsRiding(Solid solid)',
        'return CollideCheck(solid, Position + Vector2.UnitY);','LiftSpeed = Vector2.Zero;',
        'liftSpeedTimer -= Engine.DeltaTime;', 'lastLiftSpeed = Vector2.Zero;')
    src('Player','climbTriggerDir = 0;', 'if (wallBoostTimer > 0f)', 'if (moveX == wallBoostDir)',
        'Speed.X = 130f * (float)moveX;', 'moveX = Input.MoveX.Value;', 'climbHopSolid = null;',
        'MoveHExact((int)vector.X);', 'if (wallSpeedRetentionTimer > 0f)',
        'if (Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained))','Speed.X = wallSpeedRetained;',
        'if (hopWaitX != 0)', 'if (Math.Sign(Speed.X) == -hopWaitX', 'Speed.X = hopWaitXSpeed;',
        'MoveH(Speed.X * Engine.DeltaTime, onCollideH);', 'MoveV(Speed.Y * Engine.DeltaTime, onCollideV);')
    src('Player','public void OnTransition()', 'forceMoveXTimer = 0f;','RefillDash();','public bool TransitionTo',
        'ZeroRemainderX();','ZeroRemainderY();','Speed.X = (int)Math.Round(Speed.X);','public void BeforeSideTransition()',
        'public void BeforeUpTransition()', 'private void WallJump(int dir)','if (LiftSpeed == Vector2.Zero)',
        'LiftSpeed = solid.LiftSpeed;', 'private void SuperWallJump(int dir)','varJumpTimer = 0.25f;',
        'wallBoostTimer = 0f;','Speed.X = 170f * (float)dir;','Speed += LiftBoost;', 'private void ClimbJump()',
        'if (moveX == 0)','wallBoostTimer = 0.2f;')
    src('Player','public override bool IsRiding(Solid solid)', 'if (climbTriggerDir != 0)',
        'return base.IsRiding(solid);','private void OnCollideH(','if (wallSpeedRetentionTimer <= 0f)',
        'wallSpeedRetained = Speed.X;', 'wallSpeedRetentionTimer = 0.06f;', 'Speed.X = 0f;', 'dashAttackTimer = 0f;',
        'private void NormalEnd()', 'wallBoostTimer = 0f;', 'wallSpeedRetentionTimer = 0f;','hopWaitX = 0;',
        'public bool ClimbBoundsCheck', 'return Right + (float)(dir * 2) < (float)level.Bounds.Right;',
        'if (Speed.Y >= 0f && Math.Sign(Speed.X)', 'ClimbTrigger(wallSlideDir);', 'private void ClimbBegin()',
        'Speed.X = 0f;', 'wallBoostTimer = 0f;', 'private void ClimbEnd()', 'wallSpeedRetentionTimer = 0f;',
        'private void ClimbHop()', 'climbHopSolid = CollideFirst<Solid>', 'hopWaitX = (int)Facing;')
    src('Level','public void EnforceBounds','player.Left < (float)bounds.Left', 'player.Center + Vector2.UnitX * -8f',
        'player.Right > (float)bounds.Right','player.Center + Vector2.UnitX * 8f','player.CenterY < (float)bounds.Top',
        'player.Center - Vector2.UnitY * 12f','player.Bottom > (float)bounds.Bottom',
        'player.Top > (float)(bounds.Bottom + 4)')
    src('Level','public override void Update()', 'else if (!Transitioning)','base.Update();',
        'foreach (Entity item4 in base[Tags.TransitionUpdate])','transition.Update();')
    src('../Monocle/Coroutine','if (waitTimer > 0f)','waitTimer -=','else','enumerator.MoveNext()')
    return out
def barrier():
    a=cert('alcove9')
    g=ar.graph()
    need(json.loads(json.dumps(g))==a['graph'],'edges')
    u=[[ar.GO]*ar.WIDTH];checked=0
    for _ in range(32):
        q=ar.before_row(g,u[-1],0)
        checked+=ar.checkrow(g,q,u[-1],0)
        u.append(q)
    need(u==a['profile']['steady']and bayq.pruner()==[min(r)//1000 for r in u],'inverse')
    return dict(checked=checked,need=bayq.pruner(),width=ar.WIDTH)
def timing():
    a=banks.motion9()
    need(a==cert('switch9')['calendar']and len(a['placements'])==85,'bins')
    lines=s.chart()
    need(all(','.join(map(str,row))in balanced9()[0]for row in (lines[0],lines[2])),'9 curve')
    # Regenerate the 64-pixel curve using the same single-precision
    # abscissa as the 136-pixel curve. Bound both sides of the round.
    f=P/'gateway/zipaudit.ps1'
    data=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(f)],capture_output=True,text=True,timeout=25,check=True).stdout)
    v=[Q(x['e'])*64 for x in data if x['s']==2];eps=Q(1,64)
    lb=[math.ceil(x-eps-Q(1,2))for x in v];ub=[math.floor(x+eps+Q(1,2))for x in v]
    need(len(v)==31 and v[0]==0 and v[-1]==64 and cert('spindle')['timing']['waits']==[6,9,10,12,30],'coroutine')
    motion=[]
    for j in range(31):
        lim=min(64,(j*j*9+99)//100+2)if j else 0
        inc=min(8,2+j//2) if j else 0
        d=ub[j]-lb[max(0,j-2)]
        need(ub[j]<=lim and d<=inc and (not j or v[j]-v[j-1]>2*eps and ub[j-1]<=lb[j]),'bounds')
        motion.append([j,lb[j],ub[j],lim,d,inc])
    # Only the right face from g>=2088, or the top, can activate
    # the unshifted 9b car. No early movement, no reverse.
    first=ar.pocket.forward([2063]*22,5)[1]
    need(first[-1]==2085005<2088000 and 6+8>12 and 6+8+29+30>51,'9b clock')
    need(21+8+29+30>63 and 13+8+29+30>40,'9 clock')
    return dict(motion=motion,first=first,clock=[6,8,30,30],contacts=len(a['placements']))
if __name__=='__main__':
    print(len(pins()),len(sources()));print(barrier());print(timing()['motion'][-3:])
~~~~~~

<a id="src-windlass-py"></a>
## windlass.py

[回到本节](README.md)

~~~~~~python
from ghost import *
def glide():
    s0=jet()
    a=change(s0,'    int mx=0;\n    for(int i=0;', '''    if(t<15)return;
    int dx=t<20?4:8;
    int xmax=min(3668,3604+dx*(t-14));
    for(int x=xmax-L;x>=3572-L;x--){
        if(u[x]<2077000)continue;
        int h=press(x,min(2126000,u[x]));
        for(int j=x;j<=min(xmax-L,x+dx);j++)update(u[j],h);
    }
    return;
    int mx=0;
    for(int i=0;''')
    a=change(a,'if(t<9)return;', 'if(t<15)return;')
    a=change(a,'    for(int x=X-1;x>=0;x--){','''    int dx=t<20?4:8;
    for(int x=X-1;x>=0;x--){''')
    a=change(a,'min(X-1,x+8);j++)','min(X-1,x+dx);j++)')
    a=change(a,'int hop=up(k)||braked(k)?8:(d>=8?21:X);','''int hop=up(k)||braked(k)?(t>=11&&t<14?3:8):(d>=8?21:X);''')
    return a
if __name__=='__main__':print(grade(glide()))
~~~~~~
