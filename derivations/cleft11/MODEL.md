# cleft11 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Cleft.lean](Cleft.lean)

- [amber.py](#src-amber-py)
- [clasp.py](#src-clasp-py)
- [cost11.py](#src-cost11-py)
- [frozen.cpp](#src-frozen-cpp)
- [frozen.inc](#src-frozen-inc)
- [glaze11.py](#src-glaze11-py)
- [grant11.py](#src-grant11-py)
- [heated.cpp](#src-heated-cpp)
- [heated.inc](#src-heated-inc)
- [hill.cpp](#src-hill-cpp)
- [hot.cpp](#src-hot-cpp)
- [launch11.py](#src-launch11-py)
- [law11.py](#src-law11-py)
- [ledge11.py](#src-ledge11-py)
- [LiftProof.lean](#src-liftproof-lean)
- [pass11.py](#src-pass11-py)
- [ribbon.py](#src-ribbon-py)
- [sample11.py](#src-sample11-py)
- [seats11.py](#src-seats11-py)
- [swing11.py](#src-swing11-py)
- [touch11.py](#src-touch11-py)
- [verify_cleft.py](#src-verify-cleft-py)
- [warmer.py](#src-warmer-py)
- [window11.py](#src-window11-py)

<a id="src-amber-py"></a>
## amber.py

[回到本节](README.md)

~~~~~~python
"""Keep super-wall-bounce thermal history distinct. A right-facing
contact may provide the lift, not an arbitrary later left-wall jump."""
from clasp import *
def amber():
    s=clasp()
    s=change(s,'Q=213','Q=296')
    # Two copies of the normal bins. Offsets above 144 skip 20 diving codes.
    s=change(s,'int ix=79+p.clk-1+12*marker;','int ix=79+p.clk-1+12*marker+96*int(p.pad[1]>0);')
    s=change(s,'if(normal(q))gain=4850;','if(normal(q))gain=p.pad[1]?4850:3930;')
    s=change(s,'v.hot=v.late=0;if(v.pad[0])--v.pad[0];','''v.hot=v.late=0;if(v.pad[0])--v.pad[0];
        if(v.pad[2])--v.pad[2];
        if(x>=312)v.pad[2]=12;''')
    s=change(s,'A z=c;z.pad[0]=6;', 'A z=c;z.pad[0]=6;z.pad[1]=(x>=312||p.pad[2])?1:0;')
    s=change(s,'z.pad[0]=6;plan(x,f,35+charge,z,align);','z.pad[0]=6;z.pad[1]=0;plan(x,f,35+charge,z,align);')
    return s
def color():
    return change(horizon(),'z.r=INF;z.l=v;', 'z.r=INF;z.l=v;z.pad[2]=12;')
def drive(k,write=False):
    c=series(k,97 if k=='wide'else 72)
    return execute('amber-'+k,amber(),color(),c,32,write)
if __name__=='__main__':report(drive(sys.argv[1],'--write'in sys.argv))
~~~~~~

<a id="src-clasp-py"></a>
## clasp.py

[回到本节](README.md)

~~~~~~python
"""Short upward lock following a regular jump; preserve free clocks
for all other actions. Airtime is cleared near any possible ceiling."""
from swing11 import *
def clasp():
    s=safe()
    # 24 ordinary bins + 6*12 jumping bins = 96, excluding 145..164.
    s=change(s,'if(j>=79&&j<145)return 1;', 'if(j>=79&&(j<145||j>=165))return 1;')
    s=change(s,'key=key%N+N*(79+p.clk-1+12*int(p.grace>0));','''int marker=p.pad[0]?1+p.pad[0]:int(p.grace>0);
            int ix=79+p.clk-1+12*marker;
            if(ix>=145)ix+=20;
            require(ix<Q&&p.pad[0]<=6&&p.clk>=1,"jump lock");
            key=key%N+N*ix;''')
    s=change(s,'if(normal(q))gain=5000;', 'if(normal(q))gain=4850;')
    s=change(s,'if(normal(q))down=5002;', 'if(normal(q))down=p.pad[0]?0:5002;')
    s=change(s,'if(normal(q))riseMin=0;', 'if(normal(q))riseMin=p.pad[0]>=4?1:0;')
    s=change(s,'p.fall=240;\n        }\n        start.add(','p.fall=240;\n            if(at(x,z-1).stand||at(x,z).optional)p.pad[0]=0;\n        }\n        start.add(')
    s=change(s,'b.r=b.l=0;b.hot=22;', 'b.r=b.l=0;b.pad[0]=0;b.hot=22;')
    s=change(s,'bool floor=!a.barb','bool floor=!p.pad[0]&&!a.barb')
    s=change(s,'v.hot=v.late=0;', 'v.hot=v.late=0;if(v.pad[0])--v.pad[0];')
    s=change(s,'A c=v;c.fall=0;c.clk=1;','A c=v;c.pad[0]=0;c.fall=0;c.clk=1;')
    s=change(s,'A z=c;z.fall=0;z.hot=18;', 'A z=c;z.pad[0]=6;z.fall=0;z.hot=18;')
    s=change(s,'plan(x,f,35+charge,z,align);','z.pad[0]=6;plan(x,f,35+charge,z,align);')
    s=change(s,'z.r=z.l=325;', 'z.r=z.l=325;z.pad[0]=0;')
    s=change(s,'A z=v;z.r=z.l=0;z.clearWall();','A z=v;z.pad[0]=0;z.r=z.l=0;z.clearWall();')
    return s
def horizon():
    s=shell()
    return s
def main():
    k=sys.argv[1]
    c=series(k,97 if k=='wide'else 72)
    report(execute('lock-'+k,clasp(),horizon(),c,32,'--write'in sys.argv))
if __name__=='__main__':main()
~~~~~~

<a id="src-cost11-py"></a>
## cost11.py

[回到本节](README.md)

~~~~~~python
"""All-route account after the 11-eastening proof."""
from glaze11 import *
from arc_receipts import old
def short_words(g,origin,exit,cap,ban=(),deny=()):
    stack=[(origin,())];seen=set(stack);out=[]
    for u,trail in stack:
        for v in g[u]:
            if v in ban or (u,v)in deny:continue
            p=trail if v=='1'else trail+(v,)
            if len(p)>cap:continue
            if v==exit:out.append(list(p))
            elif (v,p)not in seen:
                seen.add((v,p));stack.append((v,p))
    return sorted(out,key=lambda p:(len(p),p))
def orbit():
    g=cert('bubblegate')['cut']['adj']
    src=lambda k:sorted(n for n,u in g.items()if k in u)
    x={k:src(k)for k in ['10','11:E','11:W','11z','12','12z','12a']}
    need(x['11:E']==['10a','12','12z']and x['12z']==['12']and
         x['12a']==['12','end'] and src('end')==['12a'],'first 12')
    early=short_words(g,'10a','11z',5,['11:E'],[('10a','10')])
    late=short_words(g,'11z','11:E',4)
    back=short_words(g,'11:E','11:E',3,['11z','12'])
    need([t for t in early if len(t)<=4]==[['9b','10','11:W','11z']],'early film')
    need(late and len(late[0])==4,'late detour')
    need([t for t in back if len(t)<=2]==[['10a','11:E']],'two step')
    k=cert('lock12');r=cert('ridge')
    need(k['westWall']['price']==32 and k['bill']['tape']==135 and
         cert('thimble')['bill']['westWall']['body']==[23,12]and r['bill']['throughEnd']==225,'tape branch')
    price=min(2*37+23+32+80,5*37)+4*37+225
    need(price==558,'route price')
    return dict(incoming=x,before=early,through=late,back=back,cassette=price)
def newBill(C,M):
    g=orbit()
    a=cert('arcade6')['bill'].copy()
    need(a['first9']==1344 and a['through11']==[336,336]and a['segment']==[158,159] and
         a['lower']==2019 and a['west']==2131 and a['after9']==[675,787],'incoming')
    t=cert('lock12')
    need(t['bill']['seams']==[103,126,108,109]and t['bill']['retreat']==293 and
         t['back']['body']==31 and cert('spout')['bill']['direct']==279,'retreat')
    # The last ordinary passage from 11:E, including re-entry and
    # a rebuilt room, must still cross the low arch before rising.
    carry=11
    need(2619+10*5<2674 and carry-1>=10,'wash')
    common=min(min(t['bill']['seams'])+80,186,185)
    gated=min(C,M)+40+common
    bypass=min(6+80,3*37)+31+40+common
    via=min(gated,bypass)
    east=[336+via+47,336+370,158+g['cassette']]
    # Retain the pre-existing looser west charges; no inference that
    # a post-cassette player is an integer arrival at 11-east.
    west=[121+min(174+via+47,174+370,521),135+148+345]
    need(west[0]>=634 and west[1]==628,'first west')
    through=[min(east),159+min(west)]
    E,W=[a['first9']+p for p in through]
    a.update(prices11=[C,M],ordinary=gated,detour=bypass,after12=common,east=east,westWays=west,
           after9=through,lower=min(E,W),west=W,ms=17*min(E,W),westMs=17*W,gap=2887-min(E,W))
    return dict(graph=g,bill=a,security=old.security(a))
if __name__=='__main__':
    o=orbit();print(o)
~~~~~~

<a id="src-frozen-cpp"></a>
## frozen.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
int here[5],wall[5],fresh,top; // cumulative west allowance
#include <map>
ofstream payload;
map<int,A> packet;
struct Data {
    int d=0,last=0,arm=0,rock=0,gate=0,ridge=0,cap=0,done=0;
    int height=0,left=4000,summit=4000,peak=0,bottom=4000,sweep=0;
    bool probing=false;
    void note(int& x){if(!x)x=d;}
    bool touch(int x,int g,int stage,int q,A p){
        if(!d||probing)return false;
        if(x<3428||x>3748)note(cap);
        if(g>=2674){note(done);return true;}
        if(x>=3732&&g>=2518&&!stage)note(arm);
        if(x<=3571&&g>=2616)note(ridge);
        if(x<=3452&&g>=2600)note(gate);
        if(g>=2507&&x==3660)note(rock);
        if(stage)return false;
        if(x>=3720&&g>=2507){
            require(x<=3748&&g<=2666,"upper aperture");
            if(max(p.l,p.sl)>205&&d>=44){
                int family=normal(q)?1:q;
                int ix=(((x-3720)*160+(g-2507))*80+family)*3+(flat(q)?p.leg:0);
                packet[ix].grow(p);
            }
            int j=(x-3720)/6;
            here[j]=max(here[j],int(p.l));wall[j]=max(wall[j],int(p.sl));
            int z=(q==2?scale(p.l):max(int(p.l),int(p.sl)));
            fresh=max(fresh,z);top=max(top,g);
        }
        bottom=min(bottom,g);
        if(g>=2520){
            left=min(left,x);
            if(g>=2616)summit=min(summit,x);
        }
        int h=g*1000+max(0,2*int(p.cred)-1000);
        height=max(height,h);
        if(g>=2507&&g<=2519&&x==3660)peak=max(peak,int(p.l));
        if(x<=3571) sweep=max(sweep,int(p.l));
        // No upward lift on the still branch. Include spring + slat.
        return max(2464000,(g+1)*1000)+4001*(last-d)<2507000;
    }
}o;
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.cap);}
static bool hit(int stage,int key,A p){
    return o.touch(3408+key%W,2704-key/W%Y,stage,key/N,p);
}
int main(int argc,char**argv){
    require(argc==5,"map horizon mode [pairs]");
    ifstream in(argv[1]);Map m;m.read(in);int n=atoi(argv[2]);
    string k(argv[3]);o.last=n;
    auto e=make_unique<Game>(m,n,32);auto&g=*e;
    g.prepared.stage=1;g.swept.stage=2;
    payload.open(argv[4],ios::binary);
    require(bool(payload),"payload");
    g.start.exact=g.prepared.exact=g.swept.exact=true;
    A v{};v.rx=v.lx=v.cred=v.down=500;v.lease=12;v.clk=1;
    if(k=="respawn"){v.clk=12;g.start.add(adr(312,272,1),v);}
    else{
        require(k=="wide"||k=="wall"||k=="armed","root");
        if(k!="wall")v.attack=18;
        if(k!="armed"){v.saveR(INF);v.saveL(INF);}
        for(int x=300;x<=316;x++)g.start.add(adr(x,283,36),v);
    }
    for(int i=1;i<=n;i++){
        packet.clear();o.d=i;g.advance();
        int cnt=packet.size();
        payload.write((char*)&cnt,4);
        for(auto const&[j,v]:packet){
            auto put=[&](int a){uint16_t w=uint16_t(a);payload.write((char*)&w,2);};
            payload.write((char*)&j,4);
            put(v.l);put(v.sl);put(min(12,int(v.clk)));put(v.grace);put(v.attack);
        }
        require(bool(payload),"write");
        cout<<i<<' '<<o.arm<<' '<<o.rock<<' '<<o.ridge<<' '<<o.gate<<' '<<o.done<<' '<<o.cap<<' '
            <<o.height<<' '<<o.left<<' '<<o.summit<<' '<<o.bottom<<' '<<o.peak<<' '<<o.sweep<<' '
            <<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc;
        for(int j:here)cout<<' '<<j;
        for(int j:wall)cout<<' '<<j;
        cout<<' '<<fresh<<' '<<top<<' '<<cnt<<endl;
    }
}
~~~~~~

<a id="src-frozen-inc"></a>
## frozen.inc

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
constexpr int W=360, Y=328, LO=4, HI=356, N=Y*W, Q=213, INF=32767;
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
int cap(int u){return u>2400?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>2400?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    uint16_t fall,down,leg,pad[5];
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
static void eastern(int x,int f,int distance,int right);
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
    vector<Box> plates,spikes,springs,crumble;
    array<string,47> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==51,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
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
    Table start,prepared,swept;
    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=a.ground;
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
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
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
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        if(margin(x,f))return;
        if(f>m.sy)return;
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
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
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
        eastern(x,f,east/1000,r);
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
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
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
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.sr);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        if(v.hot)v.hot--;
        if(v.lease)v.lease--;
        if(v.late)v.late--;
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
            if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}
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
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                auto cut=[&](A h,int v){
                     if(tick<=145)return h;

                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };
                if(tick<=12)plan(x,f,49+charge,z,false);
                int k=rate(source);
                if(hot(source)){
                    if(tick<=145)plan(x,f,23+charge,z,false);
                    // -160 ... -130 -> at least 105.007, or a new action.
                    A d=cut(z,source>=51?240:170);
                    if(!(mode&4194304))plan(x,f,49+charge,d,false);
                    plan(x,f,tier(7,charge),d,false);
                }else{
                    int lo=(k<=3&&a.near)?0:max(0,k-1);
                    int hi=(k<=3&&a.near)?3:k;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    if(p.lease&&k<7)plan(x,f,tier(7,charge),z,false);
                    if(p.lease&&k<=3)plan(x,f,tier(4,charge),z,false);
                    if(k<=3&&a.near){
                        A h=z;h.r=h.l=160;plan(x,f,49+charge,h,false);
                        h.hot=h.late=h.attack=h.grace=0;h.lease=12;h.r=h.l=205;
                        plan(x,f,tier(7,charge),h,false);
                    }
                }
                if(p.hot){
                    A h=cut(z,170);h.late=h.attack=h.lease=0;
                    plan(x,f,23+charge,h,false);
                }
                if(p.late){
                    A h=cut(z,240);h.late=max(1,int(h.late));h.hot=h.lease=0;
                    plan(x,f,51+charge,h,false);
                }
            }
        }
        if((p.attack&&a.wall)||(mode&8)){
            A z=c;z.fall=0;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,false);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||(flat(source)&&!p.leg));
        if(canL||canR||launch||align){
            int fixed=(active&&launch?260:205);
            A z=c;z.fall=0;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));
            plan(x,f,35+charge,z,align);
            if(active&&launch){
                z.r=z.l=325;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            z.down=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=z.down=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void advance(){
        tick++;
        if(mode&16)start.all();
        start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,24>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la>>a.fall>>a.down>>a.leg){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<316,"sample outside lattice");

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
                start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
};
~~~~~~

<a id="src-glaze11-py"></a>
## glaze11.py

[回到本节](README.md)

~~~~~~python
"""Carry the high western impulses by actual X, height, control and day."""
from seats11 import *
def icing():
    s=color()
    s=change(s,'int main(int argc,char**argv){','''int hiLaunch=0;
static int issue(Game& g,ifstream& stream,bool apply,int ceiling){
    int count=0;stream.read((char*)&count,4);
    require(bool(stream)&&count>=0&&count<1000000,"packet size");
    for(int j=0;j<count;j++){
        int key;stream.read((char*)&key,4);
        uint16_t a[5];stream.read((char*)a,10);
        require(bool(stream),"row");
        if(!apply)continue;
        int u=key/3/80,x=u/160+3720,y=u%160+2507,q=key/3%80,leg=key%3;
        if(y>ceiling)continue;
        int i=x-3408,f=2704-y;
        require(x<=3748&&y<=2666&&!g.at(i,f).inside&&q>=1&&q<=78,"column");
        A v{};v.r=INF;v.l=a[0];
        v.saveL(a[1]);v.saveR(INF);
        v.clk=q==1?a[2]:17+age(q);
        v.grace=a[3];v.attack=a[4];v.leg=leg;
        if(leg)v.fall=leg==1?170:240;
        v.rx=v.lx=v.cred=v.down=1000;v.pad[2]=12;
        g.start.add(adr(i,f,q),v);++hiLaunch;
    }
    return count;
}
int main(int argc,char**argv){''')
    s=change(s,'require(argc==4||argc==5,','require(argc==5,')
    i=s.index('    if(argc==5)');j=s.index('    g.prepared.stage',i)
    s=s[:i]+'''    ifstream slips(argv[4],ios::binary);
    int at=0;
'''+s[j:]
    s=change(s,'        o.d=0;','''        o.d=0;
        while(at<n-1){
            at++;
            issue(g,slips,at==n-1,h);
        }''')
    s=change(s,'<<g.start.arc<<endl;',"<<g.start.arc<<' '<<hiLaunch<<endl;")
    return s
def dates(k):
    d=read(D/f'seats-{k}.json')['rows'][-1][1]
    need(39<=d<=42,'onset')
    # Activation observation is at end of d. Pay for an affected
    # read as early as d+8 (independent of scene update order).
    h=ledger(d+8,94 if k=='wide'else 72)
    return [[n,t+13,205,sky//1000]for n,t,s,u,sky in h]
def heat(k,write=False,src=None,name='ice'):
    with tempfile.TemporaryDirectory(dir=D)as t:
        p=Path(t);a=time.monotonic();q=dates(k)
        b,r,s=build(p,pressure11()if src is None else src,corridor(),icing())
        f=p/'calendar'
        f.write_bytes(('\n'.join(' '.join(map(str,x))for x in q)+'\n').encode())
        d=D/('seats-'+k+'.bin')
        try:z=wsl(b,r,f,'32',d,timeout=540)
        except subprocess.CalledProcessError as e:print(e.stderr[:440]);raise
        v=[list(map(int,x.split()))for x in z.splitlines()]
        print(name,k,round(time.monotonic()-a),v[-1],flush=True)
        out=dict(kernel=s,payload=sh(d),dates=sh(f),mode=32,calendar=q,rows=v)
        dest=D/(name+'-'+k+'.json')
        if write or dest.exists():record(dest,out,write)
        return out
if __name__=='__main__':report(heat(sys.argv[1],'--write'in sys.argv))
~~~~~~

<a id="src-grant11-py"></a>
## grant11.py

[回到本节](README.md)

~~~~~~python
from pass11 import *
def seen(rows,col,date,label):
    need([x[col]for x in rows]==[0 if x[0]<date else date for x in rows],label)
def allowed(k,c,r,q,raw,F):
    z=scans(k,c,raw)
    stage=c['rows']
    expected=[41,26,68,81,97]if k=='wide'else [41,25,67,0,0]
    for i,x in enumerate(expected,1):seen(stage,i,x,'initial '+str(i))
    need(r['kernel']==[sha(t)for t in (pressure11(),corridor(),icing())] and
         r['payload']==c['payload']and r['mode']==32,'hot program')
    start=stage[-1][1]+8
    hi=q[0]
    cap=0;bands=[];cal=[]
    stopBound=94 if k=='wide'else 72
    for d in range(start,stopBound+1):
        i=min(d-start+1,30)
        gift=(2561 if i==1 else 2565+hi[i])*1000
        rate=4001 if i<=8 else 5000
        cap=max(cap,gift)+rate
        cal.append([d,2573+hi[i],205,cap//1000])
        bands.append([i,gift,rate,cap])
    tickets=('\n'.join(' '.join(map(str,x)) for x in cal)+'\n').encode()
    need(r['calendar']==cal and r['dates']==digest(tickets),'daily launch')
    h=r['rows']
    need([u[0]for u in h]==list(range(49,87 if k=='wide'else 73)) and
         all(len(u)==16 and u[4]==0 and min(u[12:])>0 for u in h),'hot domain')
    seen(h,1,67,'ridge')
    seen(h,2,74 if k=='wide' else 0,'lip')
    seen(h,3,86 if k=='wide' else 0,'target')
    seen(h,5,57,'returns')
    # Second parser: sum all high records of the preceding day which
    # obey the contact height. Check that even the last application,
    # after the previous layer was drained, really reached the table.
    offset=0;allHi=0;allLow=0;invoices=[];skips=0
    for d0,*rest in stage:
        n=int.from_bytes(raw[offset:offset+4],'little');offset+=4
        d=d0+1
        need(n==rest[-1],'input length')
        if start<=d<=h[-1][0]:
            a,y,v,roof=cal[d-start]
            row=h[d-start]
            need(row[0]==a==d and v==205 and row[8]<=roof and row[9]<=row[8],'ceiling charge')
            yes=sum(1 for (code,)in struct.iter_unpack('<I10x',memoryview(raw)[offset:offset+14*n])
                    if (code//240)%160+2507<=y)
            slots=sum(not (box(i-4,-j-6,8,6)&F)for j in range(2507,y+1) for i in range(3720,3749))
            allHi+=yes;allLow+=74*slots
            need(allHi==row[-1]and allLow==row[11],'deposit')
            skips+=n-yes
            invoices.append([d0,n,y,yes,slots,roof,row[8],row[3]])
        offset+=14*n
    need(offset==len(raw)and skips>0 and len(invoices)==len(h),'extent')
    price=min(stage[-1][5]or len(stage)+1,h[-1][3]or h[-1][0]+1)
    return dict(scans=z,first=h[0],last=h[-1],hi=allHi,low=allLow,dropped=skips,bands=bands,
                paid=invoices,price=price)
def accounts():
    s=clock11.calendar()
    q=pulse(s)
    _,r,_,F=atlas()
    geo=sceneAudit(r,F)
    receipts={k:allowed(k,*stored(k),q,packets(k),F)for k in ('wide','respawn')}
    x=receipts['wide']['price'];y=receipts['respawn']['price']+28-2
    return dict(receipts=receipts,environment=geo,phases=q,**newBill(x,y))
if __name__=='__main__':
    t=accounts()
    print(t['bill']);print([(k,v['hi'],v['low'],v['dropped']) for k,v in t['receipts'].items()])
~~~~~~

<a id="src-heated-cpp"></a>
## heated.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Meter {
    int sky=0,d=0,end=0,lid=0,ridge=0,west=0,gate=0,low=0,step=0;
    int front=4000,summit=4000,high=0,apex=0,speed=0;
    long long load=0;
    bool test=false;
    void note(int& x){if(!x)x=d;}
    bool charge(int x,int h,int stage,A p){
        if(!d||test)return false;
        if(x<3428||x>3748)note(lid);
        if(x<=3571&&h>=2616)note(ridge);
        if(x<=3452&&h>=2600)note(west);
        if(!stage&&h>sky)return true;
        if(h>=2674){note(gate);return true;}
        if(stage)return false;
        if(h>=2520)front=min(front,x);
        if(x<=3452)apex=max(apex,h);
        if(h>=2616)summit=min(summit,x);
        high=max(high,h);
        speed=max(speed,int(p.l));
        if(h<2507&&d>0)note(low);
        return false;
    }
}o;
static bool margin(int,int){return false;}
static bool hit(int stage,int k,A p){
    return o.charge(k%W+3408,2704-k/W%Y,stage,p);
}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.lid);}
static void offer(Game& g,int x,int h,int v){
    int i=x-3408,f=2704-h;
    if(g.at(i,f).inside)return;
    for(int q=1;q<=78;q++){
        if(35<=q&&q<=58)continue;
        A z{};
        z.r=INF;z.l=v;z.pad[2]=12;z.grace=5;z.attack=18;z.saveL(v);z.saveR(INF);
        z.rx=z.lx=z.cred=z.down=1000;
        z.clk=q==1?12:17+age(q);
        if(q==1)z.fall=240;
        auto put=[&](){g.start.add(adr(i,f,q),z);o.load++;};
        put();
        if(flat(q)){
            z.leg=1;z.fall=170;put();z.leg=2;z.fall=240;put();
        }
    }
}
int hiLaunch=0;
static int issue(Game& g,ifstream& stream,bool apply,int ceiling){
    int count=0;stream.read((char*)&count,4);
    require(bool(stream)&&count>=0&&count<1000000,"packet size");
    for(int j=0;j<count;j++){
        int key;stream.read((char*)&key,4);
        uint16_t a[5];stream.read((char*)a,10);
        require(bool(stream),"row");
        if(!apply)continue;
        int u=key/3/80,x=u/160+3720,y=u%160+2507,q=key/3%80,leg=key%3;
        if(y>ceiling)continue;
        int i=x-3408,f=2704-y;
        require(x<=3748&&y<=2666&&!g.at(i,f).inside&&q>=1&&q<=78,"column");
        A v{};v.r=INF;v.l=a[0];
        v.saveL(a[1]);v.saveR(INF);
        v.clk=q==1?a[2]:17+age(q);
        v.grace=a[3];v.attack=a[4];v.leg=leg;
        if(leg)v.fall=leg==1?170:240;
        v.rx=v.lx=v.cred=v.down=1000;v.pad[2]=12;
        g.start.add(adr(i,f,q),v);++hiLaunch;
    }
    return count;
}
int main(int argc,char**argv){
    require(argc==5,"map dates mode [probe]");
    ifstream s(argv[1]);Map m;m.read(s);
    auto p=make_unique<Game>(m,126,atoi(argv[3]));auto&g=*p;
    ifstream slips(argv[4],ios::binary);
    int at=0;
    g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.swept.exact=g.prepared.exact=true;
    ifstream a(argv[2]);int n,h,v;
    while(a>>n>>h>>v>>o.sky){
        o.d=0;
        while(at<n-1){
            at++;
            issue(g,slips,at==n-1,h);
        }
        if(v>0)for(int x=3720;x<=3748;x++)for(int y=2507;y<=h;y++)offer(g,x,y,v);
        o.d=n;g.advance();
        cout<<n<<' '<<o.ridge<<' '<<o.west<<' '<<o.gate<<' '<<o.lid<<' '<<o.low<<' '<<o.front<<' '<<o.summit<<' '
            <<o.high<<' '<<o.apex<<' '<<o.speed<<' '<<o.load<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<' '<<hiLaunch<<endl;
        if(o.gate)break;
    }
}
~~~~~~

<a id="src-heated-inc"></a>
## heated.inc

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
constexpr int W=360, Y=328, LO=4, HI=356, N=Y*W, Q=296, INF=32767;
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
int cap(int u){return u>2400?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>2400?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    uint16_t fall,down,leg,pad[5];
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
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static void bump(int f);
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j>=79&&(j<145||j>=165))return 1;if(j<79)return j;if(j>=165)return (j-165)%2;if(j>=145)return 25+(j-145)%10;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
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
            p.clk=min(12,int(p.clk));p.fall=240;
            int marker=p.pad[0]?1+p.pad[0]:int(p.grace>0);
            int ix=79+p.clk-1+12*marker+96*int(p.pad[1]>0);
            if(ix>=145)ix+=20;
            require(ix<Q&&p.pad[0]<=6&&p.clk>=1,"jump lock");
            key=key%N+N*ix;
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
    vector<Box> plates,spikes,springs,crumble;
    array<string,47> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==51,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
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
    Table start,prepared,swept;
    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=a.ground;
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
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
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
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        if(margin(x,f))return;
        if(f>m.sy)return;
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
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(normal(q)){
            p.clk=min(12,int(p.clk));p.cred=p.down=1000;
            p.fall=240;
            if(at(x,z-1).stand||at(x,z).optional)p.pad[0]=0;
        }
        start.add(adr(x,z,q),p);
    }
    void rise(int x,int f,int q,A p){
        submit(x,f,q,p);
        auto &a=at(x,max(0,f));
        if(a.spring){
            A b=p;
            b.r=b.l=0;b.pad[0]=0;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2835:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        if(normal(q))gain=p.pad[1]?4850:3930;
        int u=gain+p.cred;
        int down=p.down+((q<2||flat(q))?((1000*p.fall+59)/60+2):0);
        if(normal(q))down=p.pad[0]?0:5002;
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
            if(normal(q))riseMin=p.pad[0]>=4?1:0;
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
        eastern(x,f,east/1000,r);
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
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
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
        bool floor=!p.pad[0]&&!a.barb&&a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
        charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.sr);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        v.hot=v.late=0;if(v.pad[0])--v.pad[0];
        if(v.pad[2])--v.pad[2];
        if(x>=312)v.pad[2]=12;
        if(v.lease)v.lease--;
        if(v.late)v.late--;
        if(v.attack)v.attack--;
        v.grace=last;v.clk=t+1;
        v.fall=min(240,int(p.fall)+16);
        if(locked(source)||up(source)||diag(source)||stuck(source)||source==2)v.fall=16;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.pad[0]=0;c.fall=0;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}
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
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                plan(x,f,1,z,false);
            }
        }
        if((p.attack&&a.wall)||(mode&8)){
            A z=c;z.pad[0]=6;z.pad[1]=(x>=312||p.pad[2])?1:0;z.fall=0;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,false);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||(flat(source)&&!p.leg));
        if(canL||canR||launch||align){
            int fixed=(active&&launch?260:205);
            A z=c;z.fall=0;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));
            z.pad[0]=6;z.pad[1]=0;plan(x,f,35+charge,z,align);
            if(active&&launch){
                z.r=z.l=325;z.pad[0]=0;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.pad[0]=0;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            z.down=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=z.down=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void advance(){
        tick++;
        if(mode&16)start.all();
        start.drain([&](int x,int f,int q,A a){
            begin(x,f,q,a);
            if(x>=324&&f>=80&&f<=191)
                for(int j=1;j<=4;j++)if(!at(x,f-j).inside){
                    A v=a;v.cred=v.down=1000;
                    begin(x,f-j,q,v);
                }
        });
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,24>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la>>a.fall>>a.down>>a.leg){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<316,"sample outside lattice");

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
                start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
};
~~~~~~

<a id="src-hill-cpp"></a>
## hill.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Data {
    int d=0,last=0,arm=0,rock=0,gate=0,ridge=0,cap=0,done=0;
    int height=0,left=4000,summit=4000,peak=0,bottom=4000,sweep=0;
    bool probing=false;
    void note(int& x){if(!x)x=d;}
    bool touch(int x,int g,int stage,A p){
        if(!d||probing)return false;
        if(x<3428||x>3748)note(cap);
        if(g>=2674){note(done);return true;}
        if(x>=3732&&g>=2518&&!stage)note(arm);
        if(x<=3571&&g>=2616)note(ridge);
        if(x<=3452&&g>=2600)note(gate);
        if(g>=2507&&x==3660)note(rock);
        if(stage)return false;
        bottom=min(bottom,g);
        if(g>=2520){
            left=min(left,x);
            if(g>=2616)summit=min(summit,x);
        }
        int h=g*1000+max(0,2*int(p.cred)-1000);
        height=max(height,h);
        if(g>=2507&&g<=2519&&x==3660)peak=max(peak,int(p.l));
        if(x<=3571) sweep=max(sweep,int(p.l));
        // No upward lift on the still branch. Include spring + slat.
        return max(2464000,(g+1)*1000)+4001*(last-d)<2674000;
    }
}o;
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.cap);}
static bool hit(int stage,int key,A p){
    return o.touch(3408+key%W,2704-key/W%Y,stage,p);
}
int main(int argc,char**argv){
    require(argc==4||argc==5,"map horizon mode [pairs]");
    ifstream in(argv[1]);Map m;m.read(in);int n=atoi(argv[2]);
    string k(argv[3]);o.last=n;
    auto e=make_unique<Game>(m,n,32);auto&g=*e;
    g.prepared.stage=1;g.swept.stage=2;
    if(argc==5){
        o.probing=true;ifstream a(argv[4]);g.probes(a);require(a.eof(),"partial");return 0;
    }
    g.start.exact=g.prepared.exact=g.swept.exact=true;
    A v{};v.rx=v.lx=v.cred=v.down=500;v.lease=12;v.clk=1;
    if(k=="respawn"){v.clk=12;g.start.add(adr(312,272,1),v);}
    else{
        require(k=="wide"||k=="wall"||k=="armed","root");
        if(k!="wall")v.attack=18;
        if(k!="armed"){v.saveR(INF);v.saveL(INF);}
        for(int x=300;x<=316;x++)g.start.add(adr(x,283,36),v);
    }
    for(int i=1;i<=n&&!o.done;i++){
        o.d=i;g.advance();
        cout<<i<<' '<<o.arm<<' '<<o.rock<<' '<<o.ridge<<' '<<o.gate<<' '<<o.done<<' '<<o.cap<<' '
            <<o.height<<' '<<o.left<<' '<<o.summit<<' '<<o.bottom<<' '<<o.peak<<' '<<o.sweep<<' '
            <<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<endl;
    }
}
~~~~~~

<a id="src-hot-cpp"></a>
## hot.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Meter {
    int d=0,end=0,lid=0,ridge=0,west=0,gate=0,low=0,step=0;
    int front=4000,summit=4000,high=0,apex=0,speed=0;
    long long load=0;
    bool test=false;
    void note(int& x){if(!x)x=d;}
    bool charge(int x,int h,int stage,A p){
        if(!d||test)return false;
        if(x<3428||x>3748)note(lid);
        if(x<=3571&&h>=2616)note(ridge);
        if(x<=3452&&h>=2600)note(west);
        if(h>=2674){note(gate);return true;}
        if(stage)return false;
        if(h>=2520)front=min(front,x);
        if(x<=3452)apex=max(apex,h);
        if(h>=2616)summit=min(summit,x);
        high=max(high,h);
        speed=max(speed,int(p.l));
        if(h<2507&&d>0)note(low);
        return false;
    }
}o;
static bool margin(int,int){return false;}
static bool hit(int stage,int k,A p){
    return o.charge(k%W+3408,2704-k/W%Y,stage,p);
}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.lid);}
static void offer(Game& g,int x,int h,int v){
    int i=x-3408,f=2704-h;
    if(g.at(i,f).inside)return;
    for(int q=1;q<=78;q++){
        if(35<=q&&q<=58)continue;
        A z{};
        z.r=INF;z.l=v;z.grace=5;z.attack=18;z.saveL(v);z.saveR(INF);
        z.rx=z.lx=z.cred=z.down=1000;
        z.clk=q==1?12:17+age(q);
        if(q==1)z.fall=240;
        auto put=[&](){g.start.add(adr(i,f,q),z);o.load++;};
        put();
        if(flat(q)){
            z.leg=1;z.fall=170;put();z.leg=2;z.fall=240;put();
        }
    }
}
int main(int argc,char**argv){
    require(argc==4||argc==5,"map dates mode [probe]");
    ifstream s(argv[1]);Map m;m.read(s);
    auto p=make_unique<Game>(m,126,atoi(argv[3]));auto&g=*p;
    if(argc==5){
        o.test=true;ifstream z(argv[4]);g.probes(z);return 0;
    }
    g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.swept.exact=g.prepared.exact=true;
    ifstream a(argv[2]);int n,h,v;
    while(a>>n>>h>>v){
        o.d=n;
        if(v>0)for(int x=3720;x<=3748;x++)for(int y=2507;y<=h;y++)offer(g,x,y,v);
        g.advance();
        cout<<n<<' '<<o.ridge<<' '<<o.west<<' '<<o.gate<<' '<<o.lid<<' '<<o.low<<' '<<o.front<<' '<<o.summit<<' '
            <<o.high<<' '<<o.apex<<' '<<o.speed<<' '<<o.load<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<endl;
        if(o.gate)break;
    }
}
~~~~~~

<a id="src-launch11-py"></a>
## launch11.py

[回到本节](README.md)

~~~~~~python
"""Upper west speed, computed before the first change in the room."""
from window11 import *
def reachsrc():
    s=local('hill.cpp')
    s=change(s,'int g,int stage,A p','int g,int stage,int q,A p')
    s=change(s,'2704-key/W%Y,stage,p','2704-key/W%Y,stage,key/N,p')
    s=change(s,'struct Data {','''int here[5],wall[5],fresh,top; // cumulative west allowance
struct Data {''')
    s=change(s,'        if(stage)return false;','''        if(stage)return false;
        if(x>=3720&&g>=2507){
            int j=(x-3720)/6;
            here[j]=max(here[j],int(p.l));wall[j]=max(wall[j],int(p.sl));
            int z=(q==2?scale(p.l):max(int(p.l),int(p.sl)));
            fresh=max(fresh,z);top=max(top,g);
        }''')
    s=change(s,'return max(2464000,(g+1)*1000)+4001*(last-d)<2674000;', '''return max(2464000,(g+1)*1000)+4001*(last-d)<2512000;''')
    s=change(s,'i<=n&&!o.done','i<=n')
    s=change(s,'<<g.start.arc<<endl;','''<<g.start.arc;
        for(int j:here)cout<<' '<<j;
        for(int j:wall)cout<<' '<<j;
        cout<<' '<<fresh<<' '<<top<<endl;''')
    return s
def cold(start='wide',n=74,write=False):
    with tempfile.TemporaryDirectory(dir=D)as t:
        b,r,s=build(Path(t),template(),scene(True),reachsrc())
        a=time.monotonic()
        v=wsl(b,r,str(n),start,timeout=550)
        u=[list(map(int,x.split()))for x in v.splitlines()]
        out=dict(head=s,key=start,rows=u)
        print('elapsed',round(time.monotonic()-a),u[-1],flush=True)
        dest=D/f'launch-{start}-{n}.json'
        if dest.exists() or write:record(dest,out,write)
        return out
if __name__=='__main__':
    h=cold(sys.argv[1],int(sys.argv[2]),'--write'in sys.argv)
    print([(x[0],x[16:])for x in h['rows'] if x[0]%5==0 and x[0]>=35])
~~~~~~

<a id="src-law11-py"></a>
## law11.py

[回到本节](README.md)

~~~~~~python
from grant11 import *
import re
def lean(c,write=False):
    b=c['receipts']['wide']['bands']
    r=c['receipts']['respawn']['bands']
    need(b[:len(r)]==r,'two calendars')
    table=[(s,d,h)for _,s,d,h in b]
    wet=[]
    for key in ['wide','respawn']:
        wet+=[(n,h*1000,t)for n,_,_,_,_,t,h,_ in c['receipts'][key]['paid']]
    a=[local('LiftProof.lean'),f'def layers : List Day := {table}',
       'theorem layerCheck : correct 0 layers = true := by decide',
       'theorem motor {x : List Nat} (p : Run 0 layers x) : Below layers x := bound p (Nat.le_refl 0) layerCheck',
       f'def bills : List (Nat × Nat × Nat) := {wet}',
       'theorem peakCheck : (bills.all fun v => decide (48 ≤ v.1 ∧ v.2.1 ≤ 1000*v.2.2)) = true := by decide',
       'def speeds : List Nat := '+str(c['phases'][2][:9]),
       'theorem speedCheck : (speeds.all fun s => decide (s ≤ 79)) = true := by decide']
    names=re.findall(r'^theorem (\w+)','\n'.join(a),re.M)
    a.extend(['#print axioms '+n for n in names]+['end Cleft',''])
    f=D/'Cleft.lean'
    data='\n'.join(a).encode()
    if write:f.write_bytes(data)
    need(f.read_bytes()==data,'logic source')
    t=subprocess.run([ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-DwarningAsError=true',f],
        capture_output=True,text=True,encoding='utf8',timeout=75)
    u=t.stdout.splitlines()
    if t.returncode or t.stderr:print(t.stdout[:950],t.stderr[:450])
    need(not t.returncode and not t.stderr and len(u)==len(names)and
        all(l.startswith("'Cleft."+n+"'")for n,l in zip(names,u,strict=True))and
        'sorryAx'not in t.stdout and 'ofReduceBool'not in t.stdout,'logic')
    need(all('does not depend on any axioms'in u[i]for i,t in enumerate(names)if t.endswith('Check')),'axioms')
    return dict(log=u,count=len(u),ceilings=len(wet))
if __name__=='__main__':
    v=lean(accounts(),'--write'in sys.argv);print(v['count'],v['ceilings'])
~~~~~~

<a id="src-ledge11-py"></a>
## ledge11.py

[回到本节](README.md)

~~~~~~python
"""Restore the three-column probe at any optional surface in 11.
The uncorrected pilot generator is preserved to exercise the negative control."""
from ribbon import *
def repair(s):
    text='''for(auto &z:m.crumble){
                a.threeR|=z.hits(x+3,y,11);
                a.threeL|=z.hits(x-3,y,11);'''
    return change(s,'for(auto &z:m.crumble){',text)
def static11():return repair(template())
def pressure11():return repair(amber())
~~~~~~

<a id="src-liftproof-lean"></a>
## LiftProof.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxRecDepth 8192
set_option maxHeartbeats 50000000
namespace Cleft

-- Integer throat, independently of the preceding horizontal speed.
theorem throat {g h : Nat} (lo : g ≤ 2506) (hi : 2507 ≤ h)
    (gain : h ≤ g+5) : 2507 ≤ h ∧ h ≤ 2511 := by omega
theorem gateDays {n : Nat} (leg : 2520 ≤ 2506+5*n) : 3 ≤ n := by omega
theorem lip {n : Nat} (leg : 2674 ≤ 2619+5*n) : 11 ≤ n ∧ 10 ≤ n-1 := by omega
theorem precision {x y : Nat} (a : x ≤ 3719) (b : 3732 ≤ y)
    (main : Nat) (pre : y ≤ x+2+main) : 6 < main := by omega
theorem lastLanding {x : Nat} (prev : 3732 ≤ x + 5) : 3720 ≤ x := by omega
theorem offer {h u t : Nat} (relative : h ≤ t+5) (drop : u ≤ h+8) : u ≤ t+13 := by omega

-- C++ normal-address assignment. Low 79 keys and the 20
-- falling dash keys retain their own allocations.
def index (n heat flags : Nat) :=
    let j := 79 + n - 1 + 12*flags + 96*heat
    if 145 ≤ j then j+20 else j

theorem keys {n t m : Nat} (l : 1 ≤ n) (a : n ≤ 12) (h : t ≤ 1) (b : m ≤ 7) :
    79 ≤ index n t m ∧ index n t m < 296 ∧
    (index n t m < 145 ∨ 165 ≤ index n t m) := by
  unfold index
  dsimp only
  split <;> omega

theorem recover {n t m n' t' m' : Nat} (l : 1 ≤ n) (a : n ≤ 12) (b : m ≤ 7)
    (r : 1 ≤ n') (c : n' ≤ 12) (d : m' ≤ 7)
    (eq : index n t m = index n' t' m') :
    n = n' ∧ t = t' ∧ m = m' := by
  unfold index at eq
  dsimp only at eq
  split at eq <;> split at eq <;> omega

-- H may restart at the current bound as soon as an actor can matter.
abbrev Day := Nat × Nat × Nat
def price (p : Day) (b : Nat) := max b p.1 + p.2.1
def correct (h : Nat) : List Day → Bool
 | [] => true
 | q::t => decide (price q h ≤ q.2.2) && correct q.2.2 t
inductive Run : Nat → List Day → List Nat → Prop where
 | stop (h) : Run h [] []
 | next {b v : Nat} {q : Day} {qs vs} :
     v ≤ price q b → Run v qs vs → Run b (q::qs) (v::vs)
inductive Below : List Day → List Nat → Prop where
 | stop : Below [] []
 | next {v : Nat} {q : Day} {qs vs} :
     v ≤ q.2.2 → Below qs vs → Below (q::qs) (v::vs)

theorem bound {b c : Nat} {qs vs} (trace : Run b qs vs)
    (start : b ≤ c) (cert : correct c qs = true) : Below qs vs := by
  induction trace generalizing c with
  | stop => exact Below.stop
  | @next b v q qs vs act _ ih =>
    have test := (Bool.and_eq_true _ _).mp cert
    have high := of_decide_eq_true test.1
    unfold price at high act
    have cap : v ≤ q.2.2 := by omega
    exact Below.next cap (ih cap test.2)

theorem heatLimit {speed : Nat} (a : speed ≤ 130) :
    105+speed ≤ 235 ∧ 160+speed ≤ 290 := by omega
theorem firstEight {speed : Nat} (a : speed ≤ 79) : 160+speed < 240 := by omega

-- Logical meaning of a dated over-approximation. The coverage
-- premises are the controller obligations checked in the notes and code.
theorem switch {P : Nat → Prop} {cold : Nat → Prop} {warm : Nat → Nat → Prop}
    (cover : ∀ n, P n → cold n ∨ ∃ j, 49 ≤ j ∧ j ≤ n ∧ warm j n)
    {a b n : Nat} (base : ∀ d, cold d → a ≤ d)
    (hot : ∀ i d, 49 ≤ i → i ≤ d → d < b → ¬warm i d)
    (real : P n) : min a b ≤ n := by
  rcases cover n real with h|⟨i,lo,hi,t⟩
  · have := base n h
    omega
  · by_cases e : n < b
    · exact False.elim (hot i n lo hi e t)
    · omega

theorem room11 {d : Nat} (b : 97 ≤ d ∨ 86 ≤ d ∨ 28-2+75 ≤ d ∨ 28-2+73 ≤ d) :
    86 ≤ d := by omega

theorem lateArrival {d : Nat}
    (t : 6+80+31+40+183 ≤ d ∨ 3*37+31+40+183 ≤ d) : 340 ≤ d := by omega
theorem toEnd {n d : Nat} (low : 86 ≤ d)
    (way : d+40+183 ≤ n ∨ 340 ≤ n) : 309 ≤ n := by omega
theorem firstTape {d : Nat}
    (a : 2*37+23+32+80+4*37+225 ≤ d ∨ 5*37+4*37+225 ≤ d) : 558 ≤ d := by omega
theorem east {g : Nat} (body : 336+309+47 ≤ g ∨ 336+370 ≤ g ∨ 158+558 ≤ g) :
    692 ≤ g := by omega
theorem west {g : Nat} (body : 159+121+521 ≤ g ∨ 159+135+148+345 ≤ g) :
    787 ≤ g := by omega
theorem allPaths {g : Nat} (parts : 1344+692 ≤ g ∨ 1344+787 ≤ g) :
    2036 ≤ g := by omega
theorem remaining {x : Nat} (h : 2036 ≤ x) (u : x ≤ 2887) :
    x*17 ≥ 34612 ∧ 2887-x ≤ 851 := by omega
~~~~~~

<a id="src-pass11-py"></a>
## pass11.py

[回到本节](README.md)

~~~~~~python
"""Check receipt identity, geometry, layer clocks, logical payload and transfer."""
from cost11 import *
from arc_receipts import previous,checksets,files,walls,physical
import tolls
import struct,hashlib
sys.path.insert(0,str(P/'lock12'))
import notch,clock11,well11
arc=P/'arcade6'
def prior():
    a=cert('arcade6')
    need(sh(arc/'certificate.json')=='72450db6b49281cc96c627a004314c08b88669770fe138366e78203830d6da4f','parent pin')
    parents=previous()
    need(parents==a['parents'],'ancestry')
    for key,v in a['files'].items():need(sh(arc/key)==v,'Arcade '+key)
    for k in ('lock12','spout','ridge','hem','beam3','thimble'):
        need(sh(P/k/'certificate.json')==parents[k],'parent '+k)
    _,r,_,F=atlas()
    z=files()
    need(checksets(z)==a['evidence']and walls(r,F)==a['geometry']and physical()==a['physical'],'previous premises')
    for k,v in tolls.result(z).items():need(v==a[k],'prior '+k)
    alt=well11.kernel()
    need('if(a.wall||grace||(active&&a.bar))'in alt and
         'a.left|=z.hits(x-i,y,11);'in alt,'Spout optional surface')
    need(not any(v['type']=='crumbleBlock'for k in ('6','6a','6b','10a')for v in r[k]['entities']),'reused maps')
    src=(P/'beam3/girder.py').read_text(encoding='utf-8')
    need('a.threeR|=z.hits(x+3,y,11);'in src and 'a.threeL|=z.hits(x-3,y,11);'in src,'3b case')
    return dict(**parents,arcade6=sh(arc/'certificate.json'))
def sceneAudit(r,F):
    free=lambda x,h,k=6:not box(x-4,-h-k,8,k)&F
    z=r['11']
    need([z[x]for x in ('x','y','width','height')]==[3352,-2680,408,264] and
        z['spawns']==[[3400,-2432],[3720,-2432],[3568,-2432]],'entry')
    for x in range(3708,3725):
        for y in range(-2421,-2410):
            dist=[(x-p)**2+(y-q)**2 for p,q in z['spawns']]
            need(min(dist)==dist[1]<min(dist[0],dist[2]),'reload')
    keep=('jumpThru','zipMover','spring','crumbleBlock')
    mech=sorted([v['type'],v['x'],-v['y'],v.get('width'),v.get('height'),v.get('nodes')]for v in z['entities']
         if v['type']in keep and v['x']>=3424)
    need(mech==[['crumbleBlock',3656,2616,40,None,None],['jumpThru',3704,2432,24,None,None],
        ['spring',3672,2456,None,None,None],['zipMover',3736,2560,16,32,[[3736,-2624]]]],'source layout')
    # Real body across all integer phases and both shapes.
    need(sum(e['type']=='spikesUp' and e['x']==3736 and e['y']==-2560 and e['width']==16 for e in z['entities'])==1
         and not box(3736,-2562,16,3)&F,'roof spikes')
    for e in z['entities']:
        if e['type'] not in ('jumpThru','zipMover','crumbleBlock')or e['x']==3736:continue
        need(e['x']+e['width']<=3736 or e['x']>=3752,'other support')
    t=notch.plates()
    cases=[notch.corners(F,3736,-2560-i,16,32)for i in range(65)]
    need(not any(e for n,b,e in cases)and sum(n for n,b,_ in cases)==5135 and
         sum(b for _,b,_ in cases)==455,'follow check')
    # Full screen, not a column inferred from a trajectory.
    need(all(not free(x,h)for x in range(3629,3652)for h in range(2396,2584)),'lower wall')
    for h in range(2507,2520):
        need([x for x in range(3652,3749)if free(x,h)]==
             list(range(3660,3669))+(list(range(3732,3749))if h>=2512 else []),'throat')
    need(all(not free(x,g) for x in range(3725,3749) for g in range(2401,2512)),'no blind spot')
    need(all(not free(x,g)for x in range(3749,3757)for g in range(2401,2675)),'outer right')
    need(all(not free(x,g) for x in range(3453,3468)for g in range(2619,2686)),'last lip')
    need([x for x in range(3424,3757) if free(x,2674)]==list(range(3436,3453)),'mouth')
    need(all(free(x,g,11)for x in range(3732,3749)for g in range(2560,2625)),'lift clearance')
    need([x for x in range(3424,3757)if free(x,2421)]==list(range(3580,3597))+list(range(3708,3725))
         and cert('landmarks')['conditionedRoof']['10a']['upFloorXRanges']==[[3708,3724]],'start')
    need([e for e in cert('ridge')['terrain']['sealed'] if e[0]==3453 and e[1]==3467]==[[3453,3467,-2685,-2619]],'previous lip')
    return dict(real=mech,throat=[3660,3668,2507,2519],phase=[list(t[:2])for t in cases],
                source=t,late=[3453,3467,2618],westmost=cert('lock12')['chamber']['westmost'])
def pulse(s):
    need(s==cert('spout')['motors'],'curve samples')
    r=s['64']
    need(max(r['speed'][:9])<=80 and r['speed'][9]==89 and r['high'][:3]==[0,0,0],'hottest')
    need(max(u-l for u,l in zip(r['high'][1:],r['low']))<=4,'vertical step')
    return [r['high'],r['low'],r['speed']]
def packets(k):
    return (D/('seats-'+k+'.bin')).read_bytes()
def stored(k):
    return [read(D/(label+'-'+k+'.json')) for label in ('seats','ice')]
def digest(b):return hashlib.sha256(b).hexdigest()
def scans(k,c,raw):
    need(c['src']==[sha(z)for z in (static11(),scene(True),kiosk())] and c['key']==k,'cold source')
    rows=c['rows']
    need([r[0]for r in rows]==list(range(1,duration(k)+1)) and all(len(r)==29 for r in rows),'cold dates')
    need(all(r[6]==0 and r[10]>=2401 for r in rows),'clip')
    for col in [7,11,12,14,15]+list(range(16,28)):
        t=[x[col]for x in rows];need(t==sorted(t),'cumulative')
    need(c['size']==len(raw)==4*len(rows)+14*sum(x[-1]for x in rows),'stride')
    header=struct.Struct('<I')
    ix=0;num=0;peaks=[];mom=[]
    for r in rows:
        t=r[0];n,=header.unpack_from(raw,ix);ix+=4
        need(n==r[-1]and (t>=44 or not n),'daily count')
        old=-1;hi=0;mx=0
        for key,v,b,clk,gr,attack in struct.iter_unpack('<IHHHHH',memoryview(raw)[ix:ix+14*n]):
            col,sub=divmod(key,240);x,y=divmod(col,160);code,leg=divmod(sub,3)
            if not (old<key and x<29 and y<=151 and (1<=code<=34 or 59<=code<=78)
                  and (not leg or 25<=code<=34) and max(v,b)>205 and 1<=clk<=12 and gr<=5 and attack<=18):
                raise ValueError('bad packet')
            if not (v<=r[16+x//6]and b<=r[21+x//6] and y+2507<=r[27]):raise ValueError('unpaid packet')
            old=key;hi=max(hi,y+2507);mx=max(mx,v,b)
        ix+=14*n;num+=n
        peaks.append([n,mx,hi])
        mom.append(num)
    need(ix==len(raw) and digest(raw)==c['payload'],'binary')
    need([x[1]for x in rows]==[0]*40+[41]*(len(rows)-40),'onset')
    return dict(first=rows[40][:11],last=rows[-1],count=num,curve=peaks)
if __name__=='__main__':
    _,r,_,F=atlas()
    print(sceneAudit(r,F)['throat'])
    print([max(x)for x in pulse(clock11.calendar())])
    for k in ['wide','respawn']:
        print(k,scans(k,read(D/f'seats-{k}.json'),packets(k))['count'])
~~~~~~

<a id="src-ribbon-py"></a>
## ribbon.py

[回到本节](README.md)

~~~~~~python
"""Split the lateral arrival from a pose already in range.
No correlation between hidden clock or posture and old motion is assumed."""
from amber import *
def ribbons():
    w=color()
    w=change(w,'int x,int h,int v){','int x,int h,int v,int bank){')
    w=change(w,'z.saveL(v);','z.saveL(bank);')
    w=change(w,'o.d=0;','o.d=0;int r[10];for(int&k:r)a>>k;require(bool(a),"rates");')
    w=change(w,'offer(g,x,y,v);','''{
            int i=(x-3720)/6;
            offer(g,x,y,max(205,r[i]),max(205,r[i+5]));
        }''')
    return w
def extended(k,n):
    q=series(k,n)
    size=88 if k=='wide'else 64
    a=read(D/f'launch-{k}-{size}.json')['rows']
    return [p+(a[d-2][16:26] if d<=size+1 else [32767]*10)for p in q for d in [p[0]]]
def runR(k='wide',write=False):
    return execute('ribbon-'+k,amber(),ribbons(),extended(k,94 if k=='wide'else 68),32,write)
if __name__=='__main__':report(runR(sys.argv[1],'--write'in sys.argv))
~~~~~~

<a id="src-sample11-py"></a>
## sample11.py

[回到本节](README.md)

~~~~~~python
from touch11 import *
from ledge11 import static11,pressure11
def probe(work,hot,rows):
    n='heated'if hot else'still'
    trace=work/n
    dk.sl.emit(trace,[z for a in rows for z in a])
    ks=pressure11() if hot else static11()
    if hot:
        # The pressure path includes an optional single car step
        # before the main update. No edit to the measured endpoints.
        src=color()
        src=change(src,'o.test=true;','o.test=true;g.start.exact=g.prepared.exact=g.swept.exact=true;')
    else:
        src=change(local('hill.cpp'),'o.probing=true;','o.probing=true;g.start.exact=g.prepared.exact=g.swept.exact=true;')
    b,r,s=build(work,ks,corridor()if hot else scene(True),src)
    try:x=wsl(b,r,'103','32'if hot else'wide',trace,timeout=70)
    except subprocess.CalledProcessError as e:
        print(n,e.stderr[:405],flush=True)
        if 'after 'in e.stderr:
            i=int(e.stderr.split('after ')[1].split()[0]);print('pair',rows[i],flush=True)
        raise
    need(x.split()==['2','tested',str(len(rows))],n+' count')
    print(n,x.strip(),flush=True)
    return dict(hash=sh(trace),witness=x.strip(),impl=s)
def first_failure(work,rows):
    trace=work/'all'
    dk.sl.emit(trace,[z for a in rows for z in a])
    src=change(local('hill.cpp'),'o.probing=true;','o.probing=true;g.start.exact=g.prepared.exact=g.swept.exact=true;')
    b,r,s=build(work,template(),scene(True),src)
    try:wsl(b,r,'103','wide',trace,timeout=70)
    except subprocess.CalledProcessError as e:
        err=e.stderr.strip().splitlines()
        need(e.returncode==5 and err[0]=='sample 2 t=67 prev 292 104 49 now 293 102 35 after 66','old miss')
        a,b=rows[66]
        need(a[1:6]==[3700,-2600,49,51,0]and b[:6]==[67,3701,-2602,35,40,0]and b[21]==12,'actual jump')
        return dict(program=s,witness=err,pair=[a,b],trace=sh(trace))
    raise ValueError('unreproduced miss')
def sample():
    p,c,w=pairs()
    with tempfile.TemporaryDirectory(dir=D)as t:
        p['firstMiss']=first_failure(Path(t),c)
        p['frozen']=probe(Path(t),False,c)
        p['moving']=probe(Path(t),True,w)
        need(p['firstMiss']['trace']==p['frozen']['hash'],'test changed')
    return p
if __name__=='__main__':sample()
~~~~~~

<a id="src-seats11-py"></a>
## seats11.py

[回到本节](README.md)

~~~~~~python
"""Optional-face repair + first-interaction frontier, one payload per day.
Keep all states through the cold horizon. Emit only high western credits;
the rest all go through a free rounding class."""
from ledge11 import *
import launch11
def kiosk():
    s=launch11.reachsrc()
    s=change(s,'struct Data {','''#include <map>
ofstream payload;
map<int,A> packet;
struct Data {''')
    s=change(s,'if(x>=3720&&g>=2507){','''if(x>=3720&&g>=2507){
            require(x<=3748&&g<=2666,"upper aperture");
            if(max(p.l,p.sl)>205&&d>=44){
                int family=normal(q)?1:q;
                int ix=(((x-3720)*160+(g-2507))*80+family)*3+(flat(q)?p.leg:0);
                packet[ix].grow(p);
            }''')
    s=change(s,'<2512000;', '<2507000;')
    s=change(s,'require(argc==4||argc==5,','require(argc==5,')
    i=s.index('    if(argc==5)');j=s.index('    g.start.exact',i)
    s=s[:i]+'''    payload.open(argv[4],ios::binary);
    require(bool(payload),"payload");
'''+s[j:]
    s=change(s,'        o.d=i;g.advance();','''        packet.clear();o.d=i;g.advance();
        int cnt=packet.size();
        payload.write((char*)&cnt,4);
        for(auto const&[j,v]:packet){
            auto put=[&](int a){uint16_t w=uint16_t(a);payload.write((char*)&w,2);};
            payload.write((char*)&j,4);
            put(v.l);put(v.sl);put(min(12,int(v.clk)));put(v.grace);put(v.attack);
        }
        require(bool(payload),"write");''')
    s=change(s,"<<top<<endl;", "<<top<<' '<<cnt<<endl;")
    return s
def duration(k):
    need(k in ('wide','respawn'),'initial')
    return 97 if k=='wide'else 74
def seats(k,write=False):
    with tempfile.TemporaryDirectory(dir=D)as t:
        p=Path(t)
        b,r,s=build(p,static11(),scene(True),kiosk())
        f=p/'receipt'
        a=time.monotonic()
        try:z=wsl(b,r,str(duration(k)),k,f,timeout=553)
        except subprocess.CalledProcessError as e:print(e.stderr[:490]);raise
        u=[list(map(int,x.split()))for x in z.splitlines()]
        print('elapsed',round(time.monotonic()-a),f.stat().st_size,u[-1],flush=True)
        dest=D/('seats-'+k+'.bin')
        v=dict(src=s,key=k,rows=u,payload=sh(f),size=f.stat().st_size)
        need(f.stat().st_size==4*len(u)+14*sum(x[-1]for x in u),'width')
        if write:dest.write_bytes(f.read_bytes())
        need(sh(f)==sh(dest),'payload mismatch')
        record(dest.with_suffix('.json'),v,write)
        return v
if __name__=='__main__':
    for k in sys.argv[1:]:
        if k=='--write':continue
        v=seats(k,'--write'in sys.argv)
        print([(q[0],q[1:7],q[-1])for q in v['rows']if q[0]in q[1:7]or q[0]%25==0])
~~~~~~

<a id="src-swing11-py"></a>
## swing11.py

[回到本节](README.md)

~~~~~~python
"""Renew the universal right-hand rise envelope on the whole day,
then meter each western handoff separately. No claim that an accepted
point is attainable."""
from warmer import *
def ledger(slot,last):
    h=cert('spout')['motors']['64']
    z=0;out=[]
    for d in range(slot,last+1):
        i=min(30,d-slot+1)
        top=2560+h['high'][i]
        v=4001 if i<=8 else 5000
        paid=((top+5)*1000 if i>1 else 2561000)
        z=max(paid,z)+v
        out.append([d,top,v,paid,z])
    return out
def series(k='wide',limit=97):
    size=88 if k=='wide'else 64
    old=read(D/f'launch-{k}-{size}.json')['rows']
    a=old[-1][1]
    pairs=ledger(a+8,limit)
    out=[]
    for d,t,v,h,z in pairs:
        v0=old[d-2][-2]if d<=size+1 else 32767
        out.append([d,min(2666,t+13),max(v0,325),z//1000])
    return out
def safe():
    s=draft()
    s=change(s,'if(normal(q))gain=5000;', '''if(normal(q))gain=5000;''')
    # In the right-hand region promote duration even if there was a
    # new lift assignment. Only vertical translation is possible.
    s=change(s,'if(x>=324&&f>=80&&f<=188)','if(x>=324&&f>=80&&f<=191)')
    return s
def shell():
    s=local('hot.cpp')
    s=change(s,'int d=0,end=0,','int sky=0,d=0,end=0,')
    s=change(s,'if(h>=2674){','if(!stage&&h>sky)return true;\n        if(h>=2674){')
    s=change(s,'while(a>>n>>h>>v)','while(a>>n>>h>>v>>o.sky)')
    # Delivery is the entire pre-read position set; do not apply its
    # post-read ceiling to it as well.
    s=change(s,'o.d=n;', 'o.d=0;')
    s=change(s,'        g.advance();','        o.d=n;g.advance();')
    return s
def execute(label,src,main,c,mode=32,write=False):
    with tempfile.TemporaryDirectory(dir=D)as t:
        p=Path(t);a=time.monotonic()
        b,r,s=build(p,src,corridor(),main)
        f=p/'dates'
        f.write_bytes(('\n'.join(' '.join(map(str,x))for x in c)+'\n').encode())
        try:z=wsl(b,r,f,str(mode),timeout=549)
        except subprocess.CalledProcessError as e:print(e.stderr[:510]);raise
        v=[list(map(int,x.split()))for x in z.splitlines()]
        print('active',label,round(time.monotonic()-a),v[-1],flush=True)
        out=dict(kernel=s,radix=sh(f),mode=mode,calendar=c,rows=v)
        dest=D/('hot-'+label+'.json')
        if write or dest.exists():record(dest,out,write)
        return out
def report(v):
    print([r[:11] for r in v['rows'] if r[0]%5==0 or r[0]in r[1:6]])
if __name__=='__main__':
    report(execute('beta',safe(),shell(),series(),'32','--write'in sys.argv))
~~~~~~

<a id="src-touch11-py"></a>
## touch11.py

[回到本节](README.md)

~~~~~~python
"""Tests with our original 1A chapter inputs. No predicates for the
proof are learned from these samples; opening widths are geometric."""
from ribbon import *
from arc_test import dk
film=dk.film
def root():
    T,y,hashes=dk.sl.root()
    path=film.D/'11.state'
    start=read(path)
    body=T[16];raw=film.sim.expand(body)
    m=cert('ridge')['controls']['eastGrab']
    need(read(film.D/'11.plan')['inputs']==body and m==body[:6]+['9,R,J','27,R','80,R,G'],'input')
    init=start['frame'];off=init-read(film.START)['frame']
    need(init==3389 and y['times'][off-1]==2298*170000 and [init,'entered','11']in y['events'],'prefix')
    p=next(e for e in start['entities']if e['type']=='Celeste.Player')
    idle,=[b['f']['state']for b in p['c']if b['type']=='Monocle.StateMachine']
    p0={**p['f'],'StateMachine.State':idle}
    moves=[body,m]
    for j in (1,10,17,23,26,31,36,41,47,54,58,65,73,87,100,119,124,130,138,145):
        moves.extend(film.sim.compress(raw[:j]+film.sim.expand(pulse))for pulse in dk.sl.pulses)
    # Full original prefixes up to the alternative turn to the right.
    for delta in [2,3,4,5,6,7,8,9,10]:
        moves.append(body[:6]+[str(delta)+',R,J','100,R,G,U'])
    idx={};films=[]
    for w in moves:
        tape=film.sim.expand(w)
        films.append([idx.setdefault(tuple(film.sim.compress(tape[:j+1])),len(idx))for j in range(len(tape))])
    req=[dict(inputs=list(t),player=True,time=True,rows='last',track=['ZipMover'])for t in idx]
    groups=[dict(batch=req[i:i+64])for i in range(0,len(req),64)]
    ans=film.runs([dict(state=dk.LF.wslpath(path))]+groups)[1:]
    reps=[v for group in ans for v in group['results']]
    need(len(reps)==len(idx)and all(v['ok']and not v.get('warnings')for v in reps),'runs')
    return hashes+[sh(path)],y,off,init,p0,films,reps
def pairs():
    stamps,y,off,init,p0,films,reps=root()
    cold={};warm={};cycles=[];opener=[];bad=[];arms=[]
    for ii,js in enumerate(films):
        prior=dk.sl.extended(p0,0,None);post0=p0;count=0;moved=False;contact=0;arm=0;last=0
        for n,j in enumerate(js):
            r=reps[j];t=r['time']//170000
            if ii==0:
                need(y['frames'][off+n]==r['frames'][-1]and y['times'][off+n]==(2298+t)*170000,'prefix match')
            if r['stop']!='done':
                if ii==0:need(r['stop']=='room'and t==146,'end of 11')
                break
            if t==count:continue
            need(t==count+1 and t*170000==r['time'],'unit')
            car,=[z[-1][2]for z in r['tracked'].values() if z and z[-1][1]==3736]
            b=r['player'];row=dk.sl.extended(b,t,prior)
            if car!=-2560 and not moved:
                moved=True;arm=t;last=n+1
                if ii==1:need(init+last==3491,'activation')
            if row[1]==3732 and row[2]<=-2517 and not contact:contact=t
            # The activation and displacement are different clocks.
            if ii==0 and row[1]<=3571 and not opener:opener=[t,row[1],row[2]]
            if ii==1 and moved and len(cycles)<28:cycles.append(-2560-car)
            before=[0]+prior[1:];after=row.copy()
            if t>10 and (row[4]and row[7]>205 or row[5]and row[6]>205):
                v=b['Speed'][0];w=b['wallSpeedRetained']
                need(v*w<0 and (b['wallBoostTimer']<=0 or b['wallBoostDir']!=b['moveX'] or
                                b['wallBoostDir']*w<0),'refund')
                bad.append([ii,n,t,v,w])
                for i in [6,7,13,14,15,16,17,18]:after[i]=0
            if not moved and t<=(contact+7 if contact else 300) and ii<302:
                cold[tuple(before+after)]=(before,after)
            if ii==1 or ii>=302:
                if contact and t>=contact+5:
                    # Charged-normal quotient doesn't charge hidden
                    # jump-timer matching; only compare retained resources.
                    def project(u):
                        w=u.copy();q=w[3]
                        if q<2 or 23<=q<=24 or 35<=q<=58:
                            w[3]=1;w[8]=min(12,w[8]);w[23]=0
                        for i in [11,21,22]:w[i]=0
                        return w
                    u,v=project(before),project(after)
                    warm[tuple(u+v)]=(u,v)
            count=t;post0=b;prior=row
        if ii==1 or ii>=302:arms.append([ii,contact,arm,last,count])
    need(cycles==cert('ridge')['controls']['firstArm'][1][3:],'motor timing')
    return dict(stamps=stamps,films=len(films),inputs=len(reps),door=opener,motor=cycles,tests=arms,
        cold=len(cold),warm=len(warm),lost=bad),list(cold.values()),list(warm.values())
if __name__=='__main__':
    p,c,w=pairs();print(str(p)[:875]);print(len(c),len(w))
~~~~~~

<a id="src-verify-cleft-py"></a>
## verify_cleft.py

[回到本节](README.md)

~~~~~~python
"""Cleft 11. Offline unsigned receipt check and C# test case.
For expensive raw replay use seats11.py and glaze11.py as specified."""
from law11 import *
import copy,sample11
def examples():
    e=sample11.sample()
    need([e[k]for k in ('films','inputs','warm','cold')]==[311,6025,523,3060]and
         len(e['lost'])==9 and e['door']==[107,3569,-2626],'real cases')
    need(sum(t[2]>0 for t in e['tests'])==9 and e['moving']['witness']=='2 tested 523'and
         e['frozen']['witness']=='2 tested 3060','real transfer')
    return e
def tests(t):
    c,r=stored('respawn');q=t['phases']
    raw=packets('respawn')
    _,rec,_,F=atlas()
    out={}
    def no(label,where,fun):
        try:fun()
        except ValueError as e:
            need(where in str(e),('wrong error',label,str(e)))
            out[label]=str(e);return
        raise ValueError('broken test '+label)
    def event(ix,col,v,where):
        a=copy.deepcopy(c);a['rows'][ix][col]=v
        no('cold '+str([ix,col]),where,lambda:scans('respawn',a,raw))
    event(40,1,40,'onset')
    event(12,6,1,'clip')
    event(4,10,2399,'clip')
    event(44,-1,0,'stride')
    a=copy.deepcopy(c);a['src'][0]=sha(template())
    no('old wall','cold source',lambda:scans('respawn',a,raw))
    a=copy.deepcopy(c);a['rows'].pop(20)
    no('missing day','cold dates',lambda:scans('respawn',a,raw))
    a=bytearray(raw)
    i=next(j for j,v in enumerate(c['rows'])if v[-1])
    a[(i+1)*4:(i+2)*4]=(99999999).to_bytes(4,'little')
    no('bad column','bad packet',lambda:scans('respawn',c,a))
    no('partial binary','stride',lambda:scans('respawn',c,raw[:-1]))
    def changeHot(tag,loc,reason,v):
        z=copy.deepcopy(r);z[tag][loc[0]][loc[1]]=v
        no(tag+str(loc)+'='+str(v),reason,lambda:allowed('respawn',c,z,q,raw,F))
    changeHot('calendar',(0,1), 'daily launch',2637)
    changeHot('calendar',(3,3), 'daily launch',2657)
    changeHot('rows',(0,11),'deposit',1)
    changeHot('rows',(5,15),'hot domain',0)
    changeHot('rows',(5,15),'deposit',r['rows'][5][15]-1)
    changeHot('rows',(-1,3),'target',72)
    changeHot('rows',(0,8),'ceiling charge',2571)
    changeHot('rows',(4,4),'hot domain',53)
    a=copy.deepcopy(r);a['kernel'][0]=sha(amber())
    no('unfixed heated','hot program',lambda:allowed('respawn',c,a,q,raw,F))
    def hole(label,x,y,msg):
        tt=box(x,y,8,8);need(tt<=F and len(tt)==1,'tile '+label)
        no(label,msg,lambda:sceneAudit(rec,F-tt))
    hole('arch',3456,-2632,'last lip')
    hole('lower',3640,-2568,'lower wall')
    hole('passage',3672,-2520,'throat')
    z=copy.deepcopy(rec);z['11']['entities']=[e for e in z['11']['entities']if not(e['type']=='spikesUp'and e['x']==3736)]
    no('unblocked carriage','roof spikes',lambda:sceneAudit(z,F))
    no('past signed limit','scope',lambda:old.security(dict(t['bill'],west=2193)))
    return out
def audit(write):
    parents=prior()
    w=accounts()
    b=w['bill']
    need([b[k] for k in ('first9','ordinary','detour','after12','lower','west','ms','westMs','gap')]==
        [1344,309,340,183,2036,2131,34612,36227,851],'bill')
    need(b['prices11']==[86,99]and b['east']==[692,706,716]and b['westWays']==[642,628]and
         b['upper']==2887 and not b['optimal'],'alternatives')
    a=ROOT/'fork1/race_resume/result.json'
    u=read(a)
    need(sh(a)==w['security']['official']and u['valid']and u['recorded_from_start']and u['completed']and
         u['native_ticks_100ns']==2887*170000 and u['side']=='A'and u['slot']==14,'official')
    _,r,attr,F=atlas()
    need(attr['11']['windPattern']=='None'and not attr['11']['space']and
         [x['type']for x in r['11']['triggers']]==['cameraTargetTrigger'],'effects')
    print('segments',b['prices11'],b['east'],b['westWays'],flush=True)
    z=tests(w);l=lean(w,write)
    need(len(z)==22 and l['count']==24 and l['ceilings']==62,'assertions')
    print('Lean',l['count'],'negative',len(z),flush=True)
    v=examples()
    keep=['window11','launch11','warmer','swing11','clasp','amber','ribbon','ledge11','seats11','glaze11',
          'cost11','pass11','touch11','sample11','law11','grant11']
    need(all(Path(sys.modules[n].__file__).resolve().parent==D for n in keep),'locals')
    fn=[k+'.py'for k in keep]+['verify_cleft.py','LiftProof.lean','Cleft.lean','hot.cpp','hill.cpp']
    fn+=[f'{t}-{k}.{s}'for k in ('wide','respawn')for t,s in [('ice','json'),('seats','bin'),('seats','json')]]
    for n,body in [('frozen.inc',static11()),('frozen.cpp',kiosk()),('frozen.txt',scene(True)),
                   ('heated.inc',pressure11()),('heated.cpp',icing()),('heated.txt',corridor())]:
        f=D/n
        if write:f.write_bytes(body.encode())
        need(f.read_bytes()==body.encode(),'exposure '+n);fn.append(n)
    return dict(parents=parents,files={k:sh(D/k)for k in fn},**w,controls=v,negative=z,logic=l,liveGameAdvanced=False)
if __name__=='__main__':
    write='--write'in sys.argv
    a=audit(write)
    d=D/'certificate.json'
    v=(json.dumps(a,indent=1,ensure_ascii=False)+'\n').encode()
    if write:d.write_bytes(v)
    need(v==d.read_bytes(),'Cleft certificate')
    print('verified',a['bill']['ms'],a['bill']['westMs'],len(a['negative']),a['logic']['count'],a['controls']['cold'],a['controls']['warm'],sh(d))
~~~~~~

<a id="src-warmer-py"></a>
## warmer.py

[回到本节](README.md)

~~~~~~python
"""Second controller. Widen every normal vertical step through final exit.
Give in-flight actors any of the 65 supporting motor positions."""
from window11 import *
def corridor():
    a=scene(False).splitlines()
    a[4]='66 248 88 40 8 '+ ' '.join('328 %d 16 32'%f for f in range(80,145))
    return '\n'.join(a)+'\n'
def draft():
    s=template()
    # Normal bins: all grades are now absorbed into one vertical relation.
    # Split by time to next receipt, and distinguish remaining grace.
    s=change(s,'int unpack(int j){','int unpack(int j){if(j>=79&&j<145)return 1;')
    i=s.index('        if(normal(k)){');j=s.index('        auto &u=m[key]',i)
    s=s[:i]+'''        if(normal(k)){
            p.clk=min(12,int(p.clk));p.fall=240;
            key=key%N+N*(79+p.clk-1+12*int(p.grace>0));
        }
'''+s[j:]
    # Reuse normal controller with universal up and down velocities.
    s=change(s,'int u=gain+p.cred;', '''if(normal(q))gain=5000;
        int u=gain+p.cred;''')
    s=change(s,'if(mode&128)down=5002;','if(normal(q))down=5002;')
    s=change(s,'if((riseMin>0', 'if(normal(q))riseMin=0;\n            if((riseMin>0')
    # The classifier does not know whether a Normal state actually grazed
    # a spring; it permits the reset and continuing, at identical X.
    i=s.index('        if((up(q)||diag(q))&&(f<=m.foot')
    j=s.index('    }\n    void rise(',i)
    s=s[:i]+'''        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(normal(q)){
            p.clk=min(12,int(p.clk));p.cred=p.down=1000;
            p.fall=240;
        }
        start.add(adr(x,z,q),p);
'''+s[j:]
    s=change(s,'        bool grace=floor||p.grace;', '''        charge=true;
        bool grace=floor||p.grace;''')
    # Extra freedom: renew at the wall or at the end of charge, preserve
    # old west credit. All vertical side effects may be lost deliberately.
    s=change(s,'if(v.hot)v.hot--;','v.hot=v.late=0;')
    i=s.index('                auto cut=[&]');j=s.index('        if((p.attack&&a.wall)',i)
    s=s[:i]+'''                plan(x,f,1,z,false);
            }
        }
'''+s[j:]
    s=change(s,'if(a.spring){','if(a.spring){')
    # Frame boundary = immediately after main character update.
    # At most one vertical motor step between such updates. No x motion.
    s=change(s,'start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});','''start.drain([&](int x,int f,int q,A a){
            begin(x,f,q,a);
            if(x>=324&&f>=80&&f<=188)
                for(int j=1;j<=4;j++)if(!at(x,f-j).inside){
                    A v=a;v.cred=v.down=1000;
                    begin(x,f-j,q,v);
                }
        });''')
    # At a possible actor face keep dormant high reserves.
    s=change(s,'if(tick>5&&!(mode&8388608)','if(tick>5&&!(mode&8388608)',2)
    return s
def schedule(start,horizon,key='wide',extra=13):
    a=read(D/('launch-wide-73.json'if key=='wide'else'launch-respawn-51.json'))['rows']
    s=cert('spout')['motors']
    out=[]
    for d in range(start,horizon+1):
        y=min(2666,2560+s['64']['high'][min(30,d-start+1)]+extra)
        v=a[d-2][-2]if d-2<len(a)else 32767
        out.append([d,y,max(v,325)])
    return out
def shoot(label,c,mode=32,write=False):
    with tempfile.TemporaryDirectory(dir=D)as t:
        p=Path(t)
        a=time.monotonic()
        b,r,s=build(p,draft(),corridor(),local('hot.cpp'))
        f=p/'dates'
        f.write_bytes(('\n'.join(' '.join(map(str,x))for x in c)+'\n').encode())
        try:z=wsl(b,r,f,str(mode),timeout=534)
        except subprocess.CalledProcessError as e:print(e.stderr[:510]);raise
        v=[list(map(int,x.split()))for x in z.splitlines()]
        print('heated',label,round(time.monotonic()-a),v[-1],flush=True)
        out=dict(kernel=s,radix=sh(f),mode=mode,calendar=c,rows=v)
        dest=D/('hot-'+label+'.json')
        if write or dest.exists():record(dest,out,write)
        return out
if __name__=='__main__':
    c=schedule(49,105)
    a=shoot('alpha',c,write='--write'in sys.argv)
    print([r[:11]for r in a['rows']if r[0]%5==0 or r[0]in r[1:6]])
~~~~~~

<a id="src-window11-py"></a>
## window11.py

[回到本节](README.md)

~~~~~~python
"""First east chamber: all visible and hidden entrance resources.
Reuse the arcade/tidelock three-stage controller with separate plunge axes."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'arcade6'))
from canopy import *
C11=Path(__file__).resolve().parent
assert C11.name=='cleft11'
D=C11
def local(f):return (D/f).read_text(encoding='utf8')
def scene(solid):
    _,r,_,F=atlas()
    if solid:F=F|box(3736,-2560,16,32)
    h=['2 3408 -2704 300 316 8 312 303 -1000 -1000',
       '1 296 272 24 5','0','1 256 242 16 6','1 248 88 40 8']
    for j in range(-3,44):
        h.append(''.join('1' if (426+i,-338+j)in F else'0'for i in range(-3,48)))
    return '\n'.join(h)+'\n'
def template():
    s=code()
    for a,b in [('W=400','W=360'),('Y=248','Y=328'),('HI=396','HI=356'),
        ('s.size()==56','s.size()==51'),('array<string,37>','array<string,47>'),('y<240','y<316'),
        ('diag(q)?(m.room==7?2835:2830):','diag(q)?2835:'),
        ('if(m.room==7&&tick<=10)','if(tick<=12)'),
        ('h.late=min(6,int(h.late));','h.late=max(1,int(h.late));'),
        ('auto cut=[&](A h,int v){','auto cut=[&](A h,int v){\n                     if(tick<=145)return h;'),
        ('if(hot(source)){','if(hot(source)){\n                    if(tick<=145)plan(x,f,23+charge,z,false);')]:
        s=change(s,a,b)
    return s
def run(spec,write=False):
    with tempfile.TemporaryDirectory(dir=D)as t:
        b,r,s=build(Path(t),template(),scene(True),local('hill.cpp'))
        for k in spec:
            a=time.monotonic()
            try:z=wsl(b,r,*k.split(','),timeout=561)
            except subprocess.CalledProcessError as exc:print(exc.stderr[:350]);raise
            q=[list(map(int,x.split()))for x in z.splitlines()]
            o=dict(src=s,kind=k,rows=q)
            dest=D/('hill-'+k.replace(',','-')+'.json')
            if write or dest.exists():record(dest,o,write)
            print('elapsed',round(time.monotonic()-a),k,q[-1],flush=True)
            yield o
if __name__=='__main__':
    for v in run([z for z in sys.argv[1:]if z!='--write'],'--write'in sys.argv):
        print([x[:10]for x in v['rows'] if x[0] in x[1:7] or x[0]%20==0])
~~~~~~
