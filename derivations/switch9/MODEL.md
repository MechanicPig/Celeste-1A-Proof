# switch9 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[SwitchNine.lean](SwitchNine.lean)

- [any.inc](#src-any-inc)
- [banks.py](#src-banks-py)
- [ferry9.py](#src-ferry9-py)
- [gate.cpp](#src-gate-cpp)
- [Ledger.lean](#src-ledger-lean)
- [loose9.py](#src-loose9-py)
- [oar9.py](#src-oar9-py)
- [ordered.inc](#src-ordered-inc)
- [permit9.py](#src-permit9-py)
- [pocket.py](#src-pocket-py)
- [proof9.py](#src-proof9-py)
- [reach9.py](#src-reach9-py)
- [sample9.py](#src-sample9-py)
- [sampleB.py](#src-sampleb-py)
- [scout9.py](#src-scout9-py)
- [strand.py](#src-strand-py)
- [toll9.py](#src-toll9-py)
- [tow9.py](#src-tow9-py)
- [track9.py](#src-track9-py)
- [verify_switch.py](#src-verify-switch-py)

<a id="src-any-inc"></a>
## any.inc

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
        if(!p.wake && ((x>=68&&x<=100&&f==72)||
            ((x==68||x==100)&&f>=73&&f<=122&&p.ready)))p.wake=1;
        if(first&&f>=73&&f<=117){
            int k=clamp(int(p.wake)-8,0,30);
            if(x>68+span(k)){
                if(x<100)return;
                if(x<236){
                    while(k>0&&100+span(k)>x)k--;
                    (void)k;
                }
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
        if((mode&64)&&f>=73&&f<=117&&x<100){
            int limit=68+span(clamp(int(p.wake)-8,0,30));
            if(limit<x)return;
            r=min(r,limit);
        }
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
        int J=phase(p);
        bool sample=first&&f>=71&&f<=123&&x>=64&&x<=104+span(J);
        int L=max(p.heat?int(p.amp):0,sample?credit(range(x,J)):0);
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
                     if(tick<=145)return h;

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
                    int lo=(k<=3&&(a.near||p.tow||(first&&f>=65&&f<=129&&x>=55&&x<=114+dist)))?0:max(0,k-1);
                    int hi=(k<=3&&(a.near||p.tow||(first&&f>=65&&f<=129&&x>=55&&x<=114+dist)))?3:k;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    if(p.lease&&k<7)plan(x,f,tier(7,charge),z,false);
                    if(p.lease&&k<=3)plan(x,f,tier(4,charge),z,false);
                    if(k<=3&&(a.near||p.tow||(first&&f>=65&&f<=129&&x>=55&&x<=114+dist))){
                        A h=z;h.r=h.l=160;
                        if(heat)h.r=157+E;
                        if(first&&f>=74&&f<=77&&x>=68&&x<=100+dist){
                            static constexpr uint8_t allow[W]={
                                 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0};
                            if(allow[x])h.tow=13;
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
        if(canL||canR||launch||align){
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
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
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
        int k0=phase(p);
        int dist=(mode&64)?span(k0):this->dist;
        int dx=(mode&64)?move(k0):this->dx;
        int towstep=dx;
        bool in=dx>0&&(x>=64&&x<=104+dist&&f>=69&&f<=124);
        if(!in&&!p.tow){
            bridge.add(adr(x,f,q),p);
            return;
        }
        if(in){
            p.heat=12;
            p.amp=max(int(p.amp),credit(k0));
        }
        int direct=in?dx:0;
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
            int k=max(0,min(tick-first+1,30));
            dist=min(136,(187*k*k+999)/1000+1);
            dx=min(16,min(dist,(750*k+999)/1000+1));
            if(mode&2)dist=136,dx=16;
            if(mode&8){L=min(250,23*k+2);E=(1201*L+999)/1000;}
            if((mode&4)&&m.limit!=dist){
                m.limit=dist;
                m.crumble.clear();
                for(int i=0;i<=dist;i++)m.crumble.push_back(Box{72+i,72,24,40});
                rebuild();
            }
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

<a id="src-banks-py"></a>
## banks.py

[回到本节](README.md)

~~~~~~python
"""Geometric and timer obligations; source order citations and original assets."""
from permit9 import *
import bill12 as before
import pocket
import struct
def parents():
    a=cert('sluice12')
    pin=sh(Z12/'certificate.json')
    need(pin=='56ec4c2ab98f231627e3fc2f5882d2fb364d13591d2a691ed646cb742994807d','Sluice pin')
    need(before.ancestral()==a['parents'] and all(sh(Z12/k)==m for k,m in a['files'].items()),'Sluice provenance')
    for k,v in before.all12().items():need(a[k]==v,'Sluice '+k)
    need(a['bill']['lower']==2046 and a['bill']['segment']==[158,159] and
         a['bill']['after9']==[702,787]and before.physical12()==a['sources'],'basis')
    for name in ('hem','gantry','lock12','beam3'):
        for k,m in cert(name)['files'].items():need(sh(P/name/k)==m,name+' '+k)
    return dict(**a['parents'],sluice12=pin)
def sources():
    kb=old.parent.hem.terms3.aq.spill.portals.rails.KB
    req=[
        ('../Monocle/Scene',['public virtual void BeforeUpdate()','Entities.UpdateLists();',
           'public virtual void Update()', 'if (!Paused)', 'Entities.Update();']),
        ('../Monocle/EntityList',['CompareDepth', 'Math.Sign(b.actualDepth - a.actualDepth)',
             'entities.Sort(CompareDepth);','internal void Update()','foreach (Entity entity in entities)','entity.Update();']),
        ('../Monocle/Scene',['internal void SetActualDepth','9.999999974752427E-07','entity.actualDepth = (double)entity.depth - value;']),
        ('ZipMover',['Depth = -9999;', 'private IEnumerator Sequence()', 'if (!HasPlayerRider())',
           'yield return 0.1f;', 'while (at < 1f)','yield return null;', 'MoveTo(vector);']),
        ('Player',['Depth = 0;', 'Tag = Tags.Persistent;', 'climbTriggerDir = 0;', 'Platform platform = CollideFirst<Solid>',
             'dashRefillCooldownTimer -= Engine.DeltaTime;', '!CollideCheck<Spikes>(Position)', 'RefillDash();']),
        ('Player',['public override bool IsRiding(Solid solid)', 'climbTriggerDir != 0','return base.IsRiding(solid);']),
        ('Player',['private void DashBegin()', 'dashCooldownTimer = 0.2f;',
             'dashRefillCooldownTimer = 0.1f;', 'Speed = Vector2.Zero;','private int DashUpdate()', 'Math.Abs(DashDir.Y) < 0.1f',
             'MoveVExact((int)(entity.Top - Bottom))']),
        ('Player',['Vector2 speed = value * 240f;', 'speed.X = beforeDashSpeed.X;', 'Speed = speed;', 'DashDir.Y = 0f;']),
        ('Level',['public void EnforceBounds', 'player.Left < (float)bounds.Left','player.Left = bounds.Left;',
             'player.Right > (float)bounds.Right','player.Right = bounds.Right;', 'player.CenterY < (float)bounds.Top']),
        ('Actor',['public bool MoveV(float moveV','movementCounter.Y += moveV;', 'Math.Round(movementCounter.Y']),
        ('JumpThru',['Collider = new Hitbox(width, 5f);']),
        ('Player',['if (forceMoveXTimer > 0f)','forceMoveXTimer -= Engine.DeltaTime;', 'moveX = forceMoveX;',
            'climbHopSolid = null;', 'climbHopSolid.Position != climbHopSolidPosition','MoveHExact((int)vector.X);',
            'if (wallSpeedRetentionTimer > 0f)']),
        ('Player',['private void WallJump(int dir)', 'else if (moveX != 0)', 'forceMoveXTimer = 0.16f;',
            'private void ClimbHop()', 'climbHopSolid = CollideFirst<Solid>', 'forceMoveX = 0;', 'forceMoveXTimer = 0.2f;']),
        ('Solid',['public override void MoveHExact','GetRiders();','MoveStaticMovers','entity.LiftSpeed = LiftSpeed;'])]
    out=[]
    for name,words in req:
        f=kb/(name+'.cs');s=f.read_text(encoding='utf-8-sig')
        out.append([name,sh(f),old.parent.hem.terms3.pl.order(s,words)])
    for name in ('Checkpoint','ChangeRespawnTrigger'):
        f=kb/(name+'.cs');s=f.read_text(encoding='utf-8-sig')
        need('RefillDash'not in s and '.Dashes ='not in s,'free charge')
        out.append([name,sh(f)])
    return out
def motion9():
    v=curve9.timing.physical.shape()
    need(v==cert('gantry')['physical'],'pusher')
    t=chart()
    need(t[0]==[r[2]for r in v['timing']['samples']] and max(t[1])==7,'spacing')
    a=notchset();u=admissible()
    missed=[x for x in a if not ((68<=x[2]-3240<=75)or (148<=x[2]-3240<=180)or x[2]-3240 in(204,236))]
    need(len(missed)==23 and [x[0]for x in missed]==list(range(113,136)) and
        len(a)==85 and sum(u)==66 and all(u[x[2]-3240]and 74<=x[3]+2088<=77 for x in a),'damaged manual mask')
    need(2017000+5*4001+2*1000<2040000 and 2017000+3*4001<2032000 and 2017000+4*4001<2042000,
         'six high steps')
    # A late first arrival could overshoot the threshold *after* the
    # first main movement, without ever using a car. Account for that.
    late=[2014000]
    for t0 in range(6):
        h=late[-1]
        if h>=2014000 and t0:h=max(h,2017000)
        need(h<2042000,'last snap')
        late.append(max(2017000,h+4001+1000*(h>=2032000)))
    need(late==[2014000,2018001,2022002,2026003,2030004,2034005,2039006],'late overshoot')
    # The low slot 1928 and the upper 2048 slat cannot yield a
    # second high reward before their eligibility thresholds.
    p9=[[u['x'],u['y'],u['width']] for u in atlas()[1]['9']['entities']if u['type']=='jumpThru']
    need(v['ceiling']['pre']==2014000 and v['ceiling']['post']==2017000 and
         p9==[[3272,-1928,32],[3424,-2048,24]] and v['jam']['pairs']==11972,'throttle')
    return dict(placements=a,earlierOmissions=missed,active=[i for i,b in enumerate(u)if b],
             distance=t[0],increment=t[1],lift=t[2],wide=curve9.curve()['jump'],tail=late)
def grid(F):
    ok=lambda x,g:not box(x-4,-g-6,8,6)&F
    seals=[(3837,3851,2075,2127),(3613,3619,2123,2207),(3869,3891,1986,2127),
           (3869,3891,2139,2199),(4045,4059,2091,2143),(3554,3571,2059,2196)]
    counts=[]
    for a,b,c,d in seals:
        num=sum(ok(x,h)for x in range(a,b+1)for h in range(c,d+1))
        need(not num,('partition',a,num));counts.append((b-a+1)*(d-c+1))
    need(all(not ok(x,2016)or not box(x-4,-2016,8,1)&F for x in range(3244,3597)),'spike roof')
    need(all(not ok(x,g)for x in range(3541,3572) for g in range(1893,2084)if not (2040<=g<=2058)),'east portal')
    need(all(not ok(x,g)for x in range(3564,3588)for g in range(2059,2088)),'receiver')
    need(all(box(x-4,-g-h,8,h)&F or not box(x-4,-g-h+4,8,h)&F
             for h in (6,11)for g in range(1883,1893)for x in range(3244,3557)),'below floor')
    levels={}
    for x in range(3564,3877):
        for g in range(2041,2187):
            if ok(x,g) and box(x-4,-g,8,1)&F:
                levels.setdefault(g,[]).append(x)
    need(set(levels)=={2088,2112,2128,2136,2176} and max(levels[2136]+levels[2176])<=3612,'standing heights')
    need(pocket.PAY==(2040,2088,2104,2112,2120,2126,2128,2160) and
         [g*1000 for g in pocket.SHELF if g!=2120]==cert('gantry')['physical']['surfaces'],'rates')
    return dict(rocks=[list(k)for k in seals],entries=counts,standing=[[k,min(a),max(a),len(a)]for k,a in sorted(levels.items())])
def layout():
    _,r,a,F=atlas()
    for name in ('9','9b'):
        need(a[name]['windPattern']=='None' and not a[name].get('space',False),'weather')
        need(all(v['type']in ('jumpThru','zipMover','spikesUp','strawberry','crumbleBlock','checkpoint','spikesLeft')for v in r[name]['entities']),'objects')
    need(not r['9']['triggers'] and r['9']['spawns']==[[3280,-1928],[3552,-2040]]and
         all(min(r['9']['spawns'],key=lambda c:(c[0]-x)**2+(c[1]+1913)**2)==[3280,-1928]for x in range(3276,3301)),'west spawn')
    z=r['9b'];l=r['9c']
    need([l[k]for k in ('x','y','width','height')]==[3880,-2192,320,180]and
        [z[k]for k in ('x','y','width','height')]==[3560,-2192,320,180],'location')
    e=z['entities']
    seats=sorted([u['x'],-u['y'],u['width']]for u in e if u['type']=='jumpThru')
    need(seats==cert('hem')['split9b']['geometry']['boards'],'plates')
    need(pocket.BOARDS==((2040,2088,2104,2160),(2088,2128)) and
         all(s in pocket.BOARDS[int(x>=3837)] or (x>=3837 and s==2104 and 2075<=s-16<=s<=2127)
             for l,s,w in seats for x in range(l-3,l+w+4)),'which bank')
    need([q['type']for q in z['triggers']]==['changeRespawnTrigger']*2,'triggers')
    need([(u['x'],-u['y'],u['width'])for u in e if u['type']=='crumbleBlock']==[(3600,2136,8)],'crumble')
    need([tuple(u[i]for i in ('x','y','width','height','nodes'))for u in e if u['type']=='zipMover']==[(3576,-2120,24,32,[[3640,-2120]])],'car')
    need(z['spawns']==[[3608,-2040],[3608,-2176],[3824,-2160],[3872,-2128]],'9b spawns')
    need(abs(2176-2063)>abs(2040-2063)and
          all(t['nodes'][0][1]>=-2136 for t in z['triggers']),'reload')
    for t in z['triggers']:
        x,y=t['nodes'][0]
        need(min(z['spawns'],key=lambda c:(c[0]-x)**2+(c[1]-y)**2)[1]>=-2160,'changed respawn')
    return dict(**grid(F),slats=seats,respawns=z['spawns'],changes=z['triggers'])
if __name__=='__main__':
    print(layout()['standing'],len(sources()),len(motion9()['placements']))
~~~~~~

<a id="src-ferry9-py"></a>
## ferry9.py

[回到本节](README.md)

~~~~~~python
"""A per-key carriage calendar with separate downward clocks and 3-column jumps."""
from track9 import *
def splice(s,x,y,text):
    i=s.index(x);j=s.index(y,i+1)
    return s[:i]+text+s[j:]
def section(s,x,y):return s[s.index(x):s.index(y,s.index(x)+1)]
def kernel():
    a=curve9.kernel9()
    s=static11()
    def q(x,y,n=1):
        nonlocal s
        s=change(s,x,y,n)
    q('W=360, Y=328, LO=4, HI=356','W=320, Y=216, LO=4, HI=317')
    q('array<string,47>','array<string,33>')
    q('s.size()==51','s.size()==46')
    q('y<316','y<=195')
    q('>2400?','>24000?',2)
    q('leg,pad[5]','leg,tow,heat,wake,ready,pad[1]')
    q('    vector<Box> plates','    int limit=136;\n    vector<Box> plates')
    q('bool rock(int x,int f,int h)const{','''bool rock(int x,int f,int h)const{
        if(limit<24&&Box{72+limit,72,24-limit,40}.hits(x,f,h))return true;''')
    q('        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){','''        rebuild();
    }
    void rebuild(){
        fill(cells.begin(),cells.end(),Cell{});
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){''')
    q('    Table start,prepared,swept;',section(a,'    Table start,prepared,swept,bridge;','    vector<pair<int,A>> climb;'))
    q('    void vertical(',section(a,'    bool staticStep(','    void vertical(')+'    void vertical(')
    q('rise(clamp(i,LO,HI),j,q,corrected);','''if(j>=f||((f>=72&&f<=76)&&j>=72)||staticStep(x,f,j))
                    rise(clamp(i,LO,HI),j,q,corrected);''')
    q('if(a.ground&&(a.stand||a.optional))','if(a.ground&&(a.stand||a.optional||a.lip))')
    q('        int east=p.rx+reach(p.r)',section(a,'        if((mode&64)&&f>=73','        int east=p.rx')+'        int east=p.rx+reach(p.r)')
    # Wake at the initial block. First hidden #timer: sides require an
    # action beginning at normal non-rise or in climb.
    q('        if(at(x,z).inside)return;','''        if(at(x,z).inside)return;
        if(!p.wake && ((x>=68&&x<=100&&f==72)||
            ((x==68||x==100)&&f>=73&&f<=122&&p.ready)))p.wake=1;''')
    q('        if(!a.blockedR)v.r=',section(a,'        if(v.wake)v.wake++;','        if(!a.blockedR)v.r=')+'        if(!a.blockedR)v.r=')
    q('        if(v.attack)v.attack--;',section(a,'        bool heat=p.heat;', '        if(v.attack)v.attack--;')+'        if(v.attack)v.attack--;')
    q('            plan(x,f,2,c,false);','            if(heat)c.r=cap(c.r+E);\n            plan(x,f,2,c,false);')
    q('        bool coast=!active', '        if(heat&&!active&&rate(source)<=3)c.r=max(157+E,int(c.r));\n        bool coast=!active')
    q('            plan(x,f,23+charge,z,false);','            if(heat)z.r=170+L;\n            plan(x,f,23+charge,z,false);')
    q('            plan(x,f,35+charge,z,align);','            if(heat)z.r=cap(z.r+E);\n            plan(x,f,35+charge,z,align);')
    q('                z.r=z.l=325;','                z.l=325;z.r=heat?325+(5*L+3)/4:325;')
    q('k<=3&&a.near','k<=3&&(a.near||p.tow||(first&&f>=65&&f<=129&&x>=55&&x<=114+dist))',3)
    q('A h=z;h.r=h.l=160;plan(x,f,49+charge,h,false);','''A h=z;h.r=h.l=160;
                        if(heat)h.r=157+E;
                        if(first&&f>=70&&f<=82&&x>=64&&x<=104+dist)h.tow=32;
                        plan(x,f,49+charge,h,false);''')
    q('h.lease=12;h.r=h.l=205;', 'h.lease=12;h.l=205;h.r=heat?205+E:205;')
    q('A z=v;z.r=z.l=205;z.rx=z.lx=z.down=1000;z.lease=12;', 'A z=v;z.l=205;z.r=heat?205+E:205;z.rx=z.lx=z.down=1000;z.lease=12;')
    q('if(tick<=12)plan(x,f,49+charge,z,false);','')
    q('if(tick<=145)plan(x,f,23+charge,z,false);','')
    q('h.late=max(1,int(h.late));','h.late=min(6,int(h.late));')
    q('if(f>m.foot+90){z.r=z.l=160;}','')
    q('if((mode&2)||(abs(x-m.gx)','if((mode&4096)||(abs(x-m.gx)')
    # Movement can undo a support's reset of the downward residue.
    rel=section(a,'    void relay(','        for(auto [key,a]:climb)')
    rel=change(rel,'if(in)p.cred=1000;', 'if(in)p.cred=1000;\n        p.down=1000;')
    s=splice(s,'    void advance(){','        for(auto [key,a]:climb)',rel)
    q('        start.testing=prepared.testing=swept.testing=true;','        start.testing=prepared.testing=swept.testing=bridge.testing=true;')
    q('>>a.down>>a.leg)','>>a.down>>a.leg>>a.tow>>a.heat>>a.wake)')
    q('start.clear_test();prepared.clear_test();','bridge.clear_test();start.clear_test();prepared.clear_test();')
    return s
def driver():
    s=kickoff()
    for x,y in [
        ('z.clk=1;z.rx','z.clk=1;z.down=500;z.rx'),
        ('z.clk=6;z.rx','z.clk=6;z.down=1000;z.rx'),
        ('    if(argc==7){','    int foot=m.foot;m.foot=5;m.sy=195;m.gx=m.gy=-1000;\n    if(argc==7){'),
        ('adr(m.sx,m.sy,1)','adr(m.sx,160,1)'),
        ('int f=m.foot-12;f<=m.foot','int f=foot-12;f<=foot'),
        ('adr(i,m.foot,36)','adr(i,foot,36)'),
        ('while(ptr->tick<n)','while(ptr->tick<n&&!g.goal)'),
        ('require(!a.won,"roof");','require(!a.won,"roof");')]:
        s=change(s,x,y)
    return s+'''
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){clip=1;}
'''
mode=8531532
def launch(k,n,write=False):
    start=21 if k=='R' else 26
    return execute(f'{k}-{n}-{mode}-{start}',kernel(),driver(),'car',write)
if __name__=='__main__':
    for name in sys.argv[1:]:
        if name!='--write':launch(name[0],int(name[1:]),'--write'in sys.argv)
~~~~~~

<a id="src-gate-cpp"></a>
## gate.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Meter{
    int t=0,touch=0,front=0,top=0,sill=0,gap=0,stair=0,goal=0;
    int north=0,east=0,pre=0,post=0,far=0,tow=0;
    int mode=0,beforeH=0;
    array<int,22> bound{};
    long long count=0;
} g;
int extreme=0,creditX=0,over=0,cross=0,wakeFoot=0,oldZip=0,marginHit=0;
int prim=0,leading=0,slot=0,limit=0,hero=0,clip=0;
static bool hit(int r,int key,A a){
    if(!g.t)return false;
    int x=key%W+3240,h=2088-key/W%Y,q=key/N;
    g.east=max(g.east,x);
    if(!r){
        g.north=max(g.north,h);
        if(!a.wake&&h>=1966&&x>=3306&&x<=3342)wakeFoot=max(wakeFoot,h);
        if(a.tow)oldZip=max(oldZip,x);
        if(a.wake&&!prim)prim=g.t;
        if(a.wake&&x>=3340&&!leading)leading=g.t;
        if(x>=3410)limit=max(limit,int(a.r));
        if(x>=3420&&x<=3444&&h>=2018&&!slot)slot=g.t;
        if(x>=3400&&h>=2016)hero=max(hero,h);
        if(x<3276||h>=2080)clip=1;
        if(x<=3308)g.pre=max(g.pre,h);
        if(x>=3340)g.post=max(g.post,h);
        if(x>=3420)g.far=max(g.far,h);
        if(x>=3308&&x<=3340&&h>=1966&&h<=2016){
            if(!g.touch)g.touch=g.t;
            if(x==3340&&!g.front)g.front=g.t;
            if(h==2016&&!g.top)g.top=g.t;
        }
        if(a.tow&&!g.tow)g.tow=g.t;
    }
    if(x>=3301&&!g.sill)g.sill=g.t;
    if(x>=3420&&!g.gap)g.gap=g.t;
    if(x>=3445&&h>=2048&&!g.stair)g.stair=g.t;
    if(x>=3557){
        if(r==1||r==3){g.beforeH++;if(x>=3588)marginHit=1;return false;}
        if(r==2&&x<3588)return false;
        g.count++;cross=max(cross,x);
        if(r==2)over++;
        if(!g.goal)g.goal=g.t;
        int k=normal(q)?11:q==2?0:flat(q)?11+age(q):age(q);
        int cap=min(2063,h+(!r?0:normal(q)?3:up(q)?5:4));
        g.bound[k]=max(g.bound[k],cap);
        return true;
    }
    return false;
}
unique_ptr<Game> setup(Map m,int n,int mode,int first){
    if(first){
        for(int i=0;i<=136;i++)m.crumble.push_back(Box{72+i,72,24,40});
    }else{
        for(int j=9;j<14;j++)for(int i=9;i<12;i++)m.tiles[j+3][i+3]='1';
    }
    auto a=make_unique<Game>(m,n,32|mode);
    a->first=first;
    a->start.exact=a->prepared.exact=a->swept.exact=a->bridge.exact=true;
    a->prepared.stage=1;a->swept.stage=2;a->bridge.stage=3;
    return a;
}
int main(int argc,char**argv){
    require(argc==6||argc==7,"grid lane updates mode first [probe]");ifstream src(argv[1]);Map m;m.read(src);
    int n=atoi(argv[3]),mode=atoi(argv[4]),first=atoi(argv[5]);char lane=argv[2][0];
    require(m.bx==3240&&m.by==-2088&&n<=103,"map");
    int foot=m.foot;m.foot=5;m.sy=195;m.gx=m.gy=-1000;
    if(argc==7){
        auto prog=setup(m,n,mode,first);
        ifstream in(argv[6]);require(bool(in),"probe");
        prog->start.exact=prog->bridge.exact=prog->prepared.exact=prog->swept.exact=false;
        prog->probes(in);
        require(in.eof(),"bad points");return 0;
    }
    auto ptr=setup(m,n,mode,0);
    A z{};z.clk=1;z.down=500;z.rx=z.lx=z.cred=500;z.lease=12;
    if(lane=='S'){
        ptr->tick=5;
        z.clk=6;z.down=1000;z.rx=z.lx=z.cred=1000;z.r=z.l=289;z.saveR(337);z.saveL(337);
        for(int i=m.left;i<=m.right;i++)for(int f=foot-12;f<=foot;f++)
            for(int q:{1,36,38,40,42,44})ptr->start.add(adr(i,f,q),z);
    }else if(lane=='R'){
        z.clk=12;ptr->start.add(adr(m.sx,160,1),z);
    }else{
        if(lane!='U')z.attack=18;
        if(lane!='A'){z.saveL(INF);z.saveR(INF);}
        for(int i=m.left;i<=m.right;i++)ptr->start.add(adr(i,foot,36),z);
    }
    vector<array<int,51>> out;long long v=0;
    while(ptr->tick<n){
        if(ptr->tick+1==first){
            auto a=setup(m,n,mode,first);
            g.t=0;
            v=ptr->rows;
            ptr->start.drain([&](int i,int f,int q,A z){a->start.add(adr(i,f,q),z);});
            a->tick=ptr->tick;ptr=move(a);
        }
        auto &a=*ptr;
        g.t=a.tick+1;
        g.bound.fill(0);
        g.beforeH=0;limit=hero=extreme=creditX=over=cross=wakeFoot=oldZip=0;
        a.advance();require(!a.won,"roof");
        array<int,51> row{g.t,g.touch,g.front,g.top,g.sill,g.gap,g.stair,g.goal,g.north,g.east,g.pre,g.post,g.far,int(a.start.list.size()),g.tow};
        copy(g.bound.begin(),g.bound.end(),row.begin()+15);
        row[37]=g.beforeH;
        row[38]=prim;row[39]=leading;row[40]=slot;row[41]=limit;row[42]=hero;row[43]=clip;
        row[44]=extreme;row[45]=creditX;row[46]=over;row[47]=cross;row[48]=wakeFoot;row[49]=oldZip;row[50]=marginHit;
        out.push_back(row);
    }
    cout<<int(lane)<<" "<<n<<" "<<mode<<" "<<first<<" "<<ptr->rows+v<<" "<<g.count<<endl;
    for(auto &row:out){for(int k:row)cout<<k<<' ';cout<<endl;}
}

static bool margin(int,int){return false;}
static void eastern(int x,int f,int d,int end,A p){
    if(g.t>0 && end>=317 && f<=48){
        extreme=max(extreme,x+3240+d);
        creditX=max(creditX,max(int(p.r),int(p.sr)));
    }
}
static void bump(int){clip=1;}
~~~~~~

<a id="src-ledger-lean"></a>
## Ledger.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 160000000
set_option maxRecDepth 8192
namespace SwitchNine
abbrev Rows := List (List Nat)
abbrev Link := Nat × Nat × Nat
def cell (r : Rows) (t k : Nat) := (r.getD t []).getD k 0
def gift (h m v : Nat) := if m ≤ h then v else 0
def push (h : Nat) := max h (gift h 2118000 2121000)
def pay (h : Nat) : List Nat → Nat
 | [] => 2041000
 | s::ss => max (gift h s (min h (s+1000))) (pay h ss)
def fund (b h : Nat) :=
  if b = 0 then h else pay (push h) [2040000,2088000,2104000,2112000,2120000,2126000,2128000,2160000]
def slat (h : Nat) (y : Bool) : List Nat → Nat
 | [] => h
 | s::ss =>
   let d := gift h (s-16000) (min (s+1000) (h+1000))
   let a := if y then gift h (s-6000) (min (s+1000) (h+7000)) else 0
   max (max d a) (slat h y ss)
def bank (z h : Nat) := if z=0 then push h else h
def signal (p : Nat) := p == 2 || p == 4 || p == 5
def pre (z p h : Nat) :=
  slat (bank z h) (signal p)
    (if z=0 then [2040000,2088000,2104000,2160000] else [2088000,2128000])
def shelf (h : Nat) : List Nat → Nat
 | [] => h
 | s::ss => max (gift h (s-4000) (min (s+1000) (h+4001))) (shelf h ss)
def rise (p h : Nat) :=
  if p = 5 then shelf h [2040000,2048000,2072000,2088000,2104000,2112000,2120000,
    2128000,2136000,2144000,2176000]
  else h + (if p = 1 then 0 else if p = 2 ∨ p = 3 then 4001 else 3000)
def pillar (z w h : Nat) :=
  if z=w ∨ 2125000 ≤ h then h else min h 2088000
def bound (i : Nat) (e : Link) (h : Nat) :=
  let z := i%2
  let w := e.1%2
  let p := e.2.2
  bank w (pillar z w (rise p (pre z p (fund e.2.1 h))))
theorem both {a b c d : Nat} (u : a ≤ b) (v : c ≤ d) : max a c ≤ max b d := by omega
theorem gifts {a b c d : Nat} (m : Nat) (u : a ≤ b) (v : c ≤ d) :
    gift a m c ≤ gift b m d := by
  unfold gift; split <;> split <;> omega
theorem pushes {x y : Nat} (a : x ≤ y) : push x ≤ push y :=
  both a (gifts _ a (Nat.le_refl _))
theorem fees {x y : Nat} (a : x ≤ y) (l : List Nat) : pay x l ≤ pay y l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons h hs ih => rw [pay,pay]; exact both (gifts _ a (by omega)) ih
theorem funds {x y : Nat} (a : x ≤ y) (b : Nat) : fund b x ≤ fund b y := by
  unfold fund; split
  · exact a
  · exact fees (pushes a) _
theorem slats {x y : Nat} (a : x ≤ y) (b : Bool) (l : List Nat) :
    slat x b l ≤ slat y b l := by
  induction l with
  | nil => exact a
  | cons s ss ih =>
    rw [slat,slat]
    apply both _ ih
    apply both (gifts _ a (by omega))
    split
    · exact gifts _ a (by omega)
    · exact Nat.le_refl _
theorem banks {x y : Nat} (a : x ≤ y) (z : Nat) : bank z x ≤ bank z y := by
  unfold bank; split
  · exact pushes a
  · exact a
theorem shelves {x y : Nat} (a : x ≤ y) (l : List Nat) : shelf x l ≤ shelf y l := by
  induction l with
  | nil => exact a
  | cons s ss ih => rw [shelf,shelf]; exact both (gifts _ a (by omega)) ih
theorem rises {x y : Nat} (a : x ≤ y) (p : Nat) : rise p x ≤ rise p y := by
  unfold rise; split
  · exact shelves a _
  · exact Nat.add_le_add_right a _
theorem pillars {x y : Nat} (a : x ≤ y) (z w : Nat) : pillar z w x ≤ pillar z w y := by
  unfold pillar; repeat' first | split | omega
theorem mono {x y : Nat} (a : x ≤ y) (i : Nat) (e : Link) : bound i e x ≤ bound i e y := by
  unfold bound pre
  exact banks (pillars (rises (slats (banks (funds a _) _) _ _) _) _ _) _

def links (n : Nat) (l : List (List Link)) := l.getD n []
inductive Can (l : List (List Link)) : Nat → Nat → Nat → Prop where
 | done {k h} : 2187000 ≤ h → Can l 0 k h
 | act {n i h b u} {j : Link} : j ∈ links i l → u ≤ bound i j h → b = j.1 →
     Can l n b u → Can l (n+1) i h
def check (r : Rows) (l : List (List Link)) (t : Nat) : Bool :=
  (List.range 168).all fun i =>
    decide (cell r t i ≤ 2187000) &&
    (if t=0 then true else (links i l).all fun j =>
      decide (j.1 < 168 ∧ bound i j (cell r t i - 1) < cell r (t-1) j.1))
theorem demand {r : Rows} {l : List (List Link)} {a n i h : Nat}
    (ok : ∀ j, j ≤ 33 → check r l j = true) (p : Can l n i h)
    (valid : i < 168) (d : n ≤ a) (s : a ≤ 33) : cell r a i ≤ h := by
  have row (b k : Nat) (t : b ≤ 33) (v : k < 168) :=
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp (ok b t) k (List.mem_range.mpr v))
  induction p generalizing a with
  | done f => exact Nat.le_trans (of_decide_eq_true (row a _ s valid).1) f
  | @act n i h b u j mem vb eq _ ih =>
    subst b
    have pass := (row a i s valid).2
    rw [if_neg (by omega)] at pass
    have v := of_decide_eq_true (List.all_eq_true.mp pass j mem)
    have next := ih (a:=a-1) v.1 (by omega) (by omega)
    apply Nat.le_of_not_lt
    intro bad
    have hp : h ≤ cell r a i - 1 := by omega
    exact Nat.not_le_of_lt v.2 (Nat.le_trans next (Nat.le_trans vb (mono hp i j)))
def excludes (r : Rows) (n : Nat) (credit : List Nat) : Bool :=
  (List.range 168).all fun i => decide (credit.getD i 0 < cell r n i)

theorem restore {steps : Nat} (claim : 2187000 ≤ 2162000+steps*3000 ∨
      1 ≤ steps ∧ 2187000 ≤ 2162000+(steps-1)*4001) : 8 ≤ steps := by omega
theorem restarts : min (52+26+8) (min (26+35+29-2) (2*26+35+8)) = 86 := by decide
theorem lefts : min (4*37+10+16-2) (min (4*37+26) (5*37)) = 172 := by decide
theorem fullEast : min (166+178) (172+174) = 344 := by decide
theorem head : 1344 + min (344 + 319 + 47) (min (344+400) (166+582)) = 2054 := by decide
theorem west : 1344 + (84+80) + min 642 628 = 2136 := by decide
theorem anyFirst : min (51+26+8) (min (26+35+29-2) (2*26+35+8)) = 85 := by decide
theorem anyEast : min (164+178) (172+174) = 342 := by decide
theorem anyHead : 1344 + min (342+319+47) (min (342+400) (164+582)) = 2052 := by decide
theorem anyWest : 1344 + (83+80) + min 642 628 = 2135 := by decide
~~~~~~

<a id="src-loose9-py"></a>
## loose9.py

[回到本节](README.md)

~~~~~~python
"""Alternative accepting a swap in player/platform ordering. More than
one response is therefore allowed between two active player frames."""
from reach9 import *
def swap(front):
    s=river()
    v=curve9.curve()
    s=change(s,'int(a.wake)-8','int(a.wake)-7')
    s=change(s,'int(p.wake)-9','int(p.wake)-8',2)
    s=change(s,','.join(map(str,chart()[1])),','.join(map(str,v['jump'])))
    if not front:s=change(s,'p.wake=min(int(p.wake),9+k);','(void)k;')
    return s
def run_swap(t,start=26,save=False,front=False,lane='I'):
    tag=f'{lane}-{t}-{policy}-{start}'
    date=time.monotonic()
    with tempfile.TemporaryDirectory(dir=B9)as path:
        b,r,s=build(Path(path),swap(front),board(),gate())
        try:v=wsl(b,r,*tag.split('-'),timeout=510)
        except subprocess.CalledProcessError as e:print(e.stderr[:300]);raise
    a=[list(map(int,i.split()))for i in v.splitlines()]
    out=dict(tag=tag,src=s,head=a[0],rows=a[1:])
    f=B9/('alt-'+('cap'if front else'open')+lane+str(t)+'.json')
    if save or f.exists():record(f,out,save)
    print(f.name,a[0],a[-1][:15],a[-1][38:44],round(time.monotonic()-date,1),flush=True)
    for row in a[1:]:
        if row[7]:print(row[0],row[15:37],row[37],flush=True)
    return out
if __name__=='__main__':run_swap(int(sys.argv[1]),save='--write'in sys.argv,front='--cap'in sys.argv)
~~~~~~

<a id="src-oar9-py"></a>
## oar9.py

[回到本节](README.md)

~~~~~~python
"""Carry the body beyond the eastern lip until the last actual axis."""
from tow9 import *
def board():
    _,r,_,F=atlas()
    z=nine().splitlines()
    for j in range(-3,30):
        s=''.join('1'if(405+i,j-261)in F else'0'for i in range(-3,48))
        need(s.startswith(z[8+j]),'extension')
        z[8+j]=s
    return '\n'.join(z)+'\n'
def oar():
    s=tow()
    for x,y in [('W=320','W=360'),('HI=317','HI=356'),('s.size()==46','s.size()==51'),
        ('static void eastern(int x,int f,int distance,int right);','static void eastern(int x,int f,int distance,int right,A p);'),
        ('eastern(x,f,east/1000,r);','eastern(x,f,east/1000,r,p);')]:
        s=change(s,x,y)
    return s
def gate():
    s=driver()
    s=change(s,'int prim=0','int extreme=0,creditX=0,over=0,cross=0,wakeFoot=0,oldZip=0,marginHit=0;\nint prim=0')
    s=splice(s,'    if(x>=3557){','    return false;\n}', '''    if(x>=3557){
        if(r==1||r==3){g.beforeH++;if(x>=3588)marginHit=1;return false;}
        if(r==2&&x<3588)return false;
        g.count++;cross=max(cross,x);
        if(r==2)over++;
        if(!g.goal)g.goal=g.t;
        int k=normal(q)?11:q==2?0:flat(q)?11+age(q):age(q);
        int cap=min(2063,h+(!r?0:normal(q)?3:up(q)?5:4));
        g.bound[k]=max(g.bound[k],cap);
        return true;
    }
''')
    s=change(s,'if(a.wake&&!prim)','if(!a.wake&&h>=1966&&x>=3306&&x<=3342)wakeFoot=max(wakeFoot,h);\n        if(a.tow)oldZip=max(oldZip,x);\n        if(a.wake&&!prim)')
    s=change(s,'static void eastern(int,int,int,int){}','''static void eastern(int x,int f,int d,int end,A p){
    if(g.t>0 && end>=317 && f<=48){
        extreme=max(extreme,x+3240+d);
        creditX=max(creditX,max(int(p.r),int(p.sr)));
    }
}''')
    s=change(s,'array<int,44>', 'array<int,51>',2)
    s=change(s,'while(ptr->tick<n&&!g.goal)','while(ptr->tick<n)')
    s=change(s,'g.beforeH=0;limit=hero=0;', 'g.beforeH=0;limit=hero=extreme=creditX=over=cross=wakeFoot=oldZip=0;')
    s=change(s,'out.push_back(row);','''row[44]=extreme;row[45]=creditX;row[46]=over;row[47]=cross;row[48]=wakeFoot;row[49]=oldZip;row[50]=marginHit;
        out.push_back(row);''')
    return s
def cover(k,n,w=False):
    start=21 if k=='R'else 26
    tag=f'{k}-{n}-{mode}-{start}'
    date=time.monotonic()
    with tempfile.TemporaryDirectory(dir=B9)as t:
        b,r,s=build(Path(t),oar(),board(),gate())
        try:v=wsl(b,r,*tag.split('-'),timeout=537)
        except subprocess.CalledProcessError as e:print(e.stderr[:380]);raise
    a=[list(map(int,i.split()))for i in v.splitlines()]
    out=dict(tag=tag,head=a[0],src=s,rows=a[1:])
    path=B9/f'oar-{k}{n}.json'
    if w or path.exists():record(path,out,w)
    print(k,n,a[0],a[-1][:15],a[-1][38:44],round(time.monotonic()-date,2),flush=True)
    for row in a[1:]:
        if row[7]:print(row[0],row[15:37],row[37],row[44:],flush=True)
    return out
if __name__=='__main__':
    for name in sys.argv[1:]:
        if name!='--write':cover(name[0],int(name[1:]),'--write'in sys.argv)
~~~~~~

<a id="src-ordered-inc"></a>
## ordered.inc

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
    int first=0,dist=0,dx=0,L=250,E=301;
    int credit(int k)const{static constexpr int bound[31]={0,14,36,58,80,102,124,145,166,186,206,226,244,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250};return bound[k];}
    int range(int x,int k)const{
        while(k>0&&x<64+span(k))k--;
        return k;
    }
    int phase(A a)const{return clamp(int(a.wake)-8,0,30);}
    int span(int k)const{static constexpr int bound[31]={0,0,1,2,3,5,7,9,12,15,18,22,26,30,35,40,45,50,56,62,68,74,81,87,94,101,108,115,122,129,136};return bound[k];}
    int move(int k)const{static constexpr int bound[31]={0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7,7,7,7,7,7};return bound[k];}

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
        if(!p.wake && ((x>=68&&x<=100&&f==72)||
            ((x==68||x==100)&&f>=73&&f<=122&&p.ready)))p.wake=1;
        if(first&&f>=73&&f<=117){
            int k=clamp(int(p.wake)-9,0,30);
            if(x>68+span(k)){
                if(x<100)return;
                if(x<236){
                    while(k>0&&100+span(k)>x)k--;
                    p.wake=min(int(p.wake),9+k);
                }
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
        if((mode&64)&&f>=73&&f<=117&&x<100){
            int limit=68+span(clamp(int(p.wake)-9,0,30));
            if(limit<x)return;
            r=min(r,limit);
        }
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
        int J=phase(p);
        bool sample=first&&f>=71&&f<=123&&x>=64&&x<=104+span(J);
        int L=max(p.heat?int(p.amp):0,sample?credit(range(x,J)):0);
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
                     if(tick<=145)return h;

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
                    int lo=(k<=3&&(a.near||p.tow||(first&&f>=65&&f<=129&&x>=55&&x<=114+dist)))?0:max(0,k-1);
                    int hi=(k<=3&&(a.near||p.tow||(first&&f>=65&&f<=129&&x>=55&&x<=114+dist)))?3:k;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    if(p.lease&&k<7)plan(x,f,tier(7,charge),z,false);
                    if(p.lease&&k<=3)plan(x,f,tier(4,charge),z,false);
                    if(k<=3&&(a.near||p.tow||(first&&f>=65&&f<=129&&x>=55&&x<=114+dist))){
                        A h=z;h.r=h.l=160;
                        if(heat)h.r=157+E;
                        if(first&&f>=74&&f<=77&&x>=68&&x<=100+dist){
                            static constexpr uint8_t allow[W]={
                                 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0};
                            if(allow[x])h.tow=13;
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
        if(canL||canR||launch||align){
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
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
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
        int k0=phase(p);
        int dist=(mode&64)?span(k0):this->dist;
        int dx=(mode&64)?move(k0):this->dx;
        int towstep=dx;
        bool in=dx>0&&(x>=64&&x<=104+dist&&f>=69&&f<=124);
        if(!in&&!p.tow){
            bridge.add(adr(x,f,q),p);
            return;
        }
        if(in){
            p.heat=12;
            p.amp=max(int(p.amp),credit(k0));
        }
        int direct=in?dx:0;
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
            int k=max(0,min(tick-first+1,30));
            dist=min(136,(187*k*k+999)/1000+1);
            dx=min(16,min(dist,(750*k+999)/1000+1));
            if(mode&2)dist=136,dx=16;
            if(mode&8){L=min(250,23*k+2);E=(1201*L+999)/1000;}
            if((mode&4)&&m.limit!=dist){
                m.limit=dist;
                m.crumble.clear();
                for(int i=0;i<=dist;i++)m.crumble.push_back(Box{72+i,72,24,40});
                rebuild();
            }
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

<a id="src-permit9-py"></a>
## permit9.py

[回到本节](README.md)

~~~~~~python
"""Generate the full allowed mask from the corrected two-point blocker
inspection. Do not hand transcribe exceptional positions."""
from loose9 import *
def notchset():
    a=curve9.inspect()
    need(a==cert('lock12')['replacement']['notches'],'two probes')
    q=a['now']['placements']
    need(len(q)==85 and all(68<=x-3240<=236 and 74<=y+2088<=77 and h==11
         for _,d,x,y,h in q),'contacts')
    return q
def admissible():
    q=notchset()
    return [int(any(u[2]==i+3240 for u in q))for i in range(360)]
def repair(s):
    a=admissible()
    text='''                            static constexpr uint8_t allow[W]={\n                                 '''+','.join(map(str,a))+'''};
                            if(allow[x])h.tow=13;'''
    s=change(s,'''                            if((x>=68&&x<=75)||(x>=148&&x<=171)||(x>=157&&x<=180)||
                               x==204||x==236)h.tow=13;''',text)
    return s
def motion(case):
    need(case in ('ordered','any'),'clock type')
    return repair(river() if case=='ordered' else swap(False))
def title(case,t):
    return B9/(case+str(t)+'.json')
def final9(case,n,save=False):
    tag=f'I-{n}-{policy}-26';t0=time.monotonic()
    with tempfile.TemporaryDirectory(dir=B9)as p:
        b,r,sign=build(Path(p),motion(case),board(),gate())
        try:txt=wsl(b,r,*tag.split('-'),timeout=537)
        except subprocess.CalledProcessError as e:print(e.stderr[:355]);raise
    v=[list(map(int,q.split()))for q in txt.splitlines()]
    out=dict(tag=tag,head=v[0],src=sign,rows=v[1:])
    path=title(case,n)
    if save or path.exists():record(path,out,save)
    print(case,n,v[0],v[-1][:15],v[-1][38:44],round(time.monotonic()-t0,1),flush=True)
    for q in v[1:]:
        if q[7]:print(q[0],q[15:37],q[37],flush=True)
    return out
if __name__=='__main__':
    final9(sys.argv[1],int(sys.argv[2]),'--write'in sys.argv)
~~~~~~

<a id="src-pocket-py"></a>
## pocket.py

[回到本节](README.md)

~~~~~~python
"""A 9b partial-order quotient. A table cell gives an upper bound on
projected height for that zone, dash phase, and current inventory. No
equation between true optimal input suffixes is inferred from equality."""
from reach9 import *
from functools import lru_cache
GO=2187000
PAY=(2040,2088,2104,2112,2120,2126,2128,2160)
SHELF=(2040,2048,2072,2088,2104,2112,2120,2128,2136,2144,2176)
BOARDS=((2040,2088,2104,2160),(2088,2128))
# Bank 0: x<=3836, projecting the segment x<=3612 to min(H,2126).
# Bank 1: x>=3837. We target E. Even some bogus starts in R are allowed.
def push(h):return max(h,2121000) if h>=2118000 else h
def pay(h):
    return max([2041000]+[min(h,s*1000+1000)for s in PAY if h>=s*1000])
def corner(h):
    return max([h]+[min(h+4001,s*1000+1000)for s in SHELF if h+4000>=s*1000])
def face(z,h,snap):
    if not z:h=push(h)
    b=h
    for s in BOARDS[z]:
        p=s*1000
        if h+16000>=p:b=max(b,min(p+1000,h+1000))
        if snap and h+6000>=p:b=max(b,min(p+1000,h+7000))
    return b
def age(k):return k if k<=11 else (k-12)%10+1
# 0 requested; 1..10 pure up; 11 ordinary free;
# 12..21 angle; 22..31 canceled; 32..41 flat, blocked or down.
# Motion codes 0..5 normal, request, launch up, up, jump from snap,
# and (horizontal) corner instead of a main rise.
@lru_cache(None)
def arrows(k,c):
    a=age(k);rows=[]
    for paynow in range(2 if not c and a>=5 else 1):
        have=max(c,paynow)
        def add(n,p,d=have):rows.append((n,d,paynow,p))
        if k==11:
            add(11,0)
            if have:add(0,1,0)
        elif not k:
            add(1,2);add(12,4);add(22,4);add(32,5)
        else:
            add(11 if a==10 else a+22,4 if k>=32 else 0)
            if a==10:
                if k>=32:add(11,5)
            elif k<=10:
                if not paynow:add(k+1,3)
            elif k<=21:
                add(k+1,0);add(k+21,5)
            elif k>=32:add(k+1,5)
    return rows
@lru_cache(None)
def edge(z,target,bill,p,h):
    a=face(z,pay(push(h))if bill else h,p in (2,4,5))
    y=corner(a)if p==5 else a+(3000,0,4001,4001,3000)[p]
    if target!=z and y<2125000:y=min(y,2088000)
    if not target:y=push(y)
    return y
def targets(k):
    if k==0 or k==11:return [k]
    return ([k,k+11,k+21,k+31]if k<11 else [k,k+10,k+20])
def start(credits):
    r={}
    for i,h in enumerate(credits):
        if h>0:
            for k in targets(i):
                for b in range(2):r[k,1,b]=max(r.get((k,1,b),0),max(2041,h)*1000)
    return r
def forward(credits,n=37):
    states=start(credits)
    hist=[max(states.values())]
    for t in range(1,n+1):
        nxt={}
        for (k,c,z),h in states.items():
            for a,b,j,p in arrows(k,c):
                for w in range(2):
                    key=a,b,w
                    nxt[key]=max(nxt.get(key,0),edge(z,w,j,p,h))
        states=nxt
        hist.append(max(states.values()))
        if hist[-1]>=GO:break
    return (len(hist)-1 if hist[-1]>=GO else n+1),hist
def idx(k,c,z):return (k*2+c)*2+z
def graph():
    return [[(idx(b,stock,target),bill,p)for b,stock,bill,p in arrows(k,c)for target in range(2)]
            for k in range(42)for c in range(2)for z in range(2)]
@lru_cache(None)
def rev(z,w,j,p,y):
    lo,hi=2041000,GO
    while lo<hi:
        m=(lo+hi)//2
        if edge(z,w,j,p,m)>=y:hi=m
        else:lo=m+1
    return lo
def reverse(n):
    g=graph();a=[[GO]*168];count=0
    for t in range(n):
        v=[]
        for i,row in enumerate(g):
            h=min([GO]+[rev(i%2,j%2,b,p,a[-1][j])for j,b,p in row])
            if h>2041000:
                need(all(edge(i%2,j%2,b,p,h-1)<a[-1][j]for j,b,p in row),'inverse floor')
                count+=len(row)
            v.append(h)
        a.append(v)
    return a,count
def invert(a,credit):
    return next((t for t,l in enumerate(a)if any(l[idx(*key)]<=h for key,h in start(credit).items())),len(a))
def profile():
    a,n=reverse(33)
    return dict(depth=a,edges=n,root=forward([2063]*22),columns=len(a[0]))
if __name__=='__main__':
    v=profile();print('broad',v['edges'],v['root'][0])
    for t in ('A62','S62','U57','I57'):
        f=B9/f'river-{t}.json'
        if not f.exists():continue
        print(t,[(r[0],forward(r[15:37])[0],invert(v['depth'],r[15:37]))for r in read(f)['rows']if r[7]and r[0]<=57])
~~~~~~

<a id="src-proof9-py"></a>
## proof9.py

[回到本节](README.md)

~~~~~~python
"""No evaluation oracle. The Lean kernel checks each predecessor inequality."""
from pocket import *
import re
def rows9(kind='ordered'):return read(B9/f'{kind}54.json')['rows']
def text9():
    rates,count=reverse(33)
    g=graph();q=rows9()
    credits=[q[i-1][15:37]for i in range(52,55)]+[[2063]*22]
    out=[doc('Ledger.lean'),
       'def edges : List (List Link) := [\n'+',\n'.join(map(str,g))+']']
    for j,line in enumerate(rates):out.append(f'def layer{j} : List Nat := '+str(line))
    out.append('def rows : Rows := ['+', '.join('layer'+str(j)for j in range(len(rates)))+']')
    for i in range(34):
        out.append(f'theorem day{i}Check : check rows edges {i} = true := by decide')
    s='theorem allDays (j : Nat) (h : j ≤ 33) : check rows edges j = true := by\n'
    s+='  have u : '+' ∨ '.join(f'j={i}'for i in range(34))+' := by omega\n'
    s+='  rcases u with '+' | '.join('rfl'for i in range(34))+'\n'
    s+='\n'.join(f'  · exact day{i}Check'for i in range(34))
    out.append(s)
    for t,x in enumerate(credits,52):
        a=[0]*168
        for u,h in start(x).items():a[idx(*u)]=h
        out.extend([f'def o{t} : List Nat := {a}',f'theorem exit{t}Check : excludes rows {85-t} o{t} = true := by decide'])
    out.append('''theorem early {n h k t : Nat} {o : List Nat}
    (seen : Can edges n k h) (id : k < 168) (v : h ≤ o.getD k 0)
    (d : t ≤ 33) (checklist : excludes rows t o = true) : t < n := by
  have left := of_decide_eq_true (List.all_eq_true.mp checklist k (List.mem_range.mpr id))
  by_cases a : n ≤ t
  · exact False.elim (Nat.not_le_of_lt left (Nat.le_trans (demand allDays seen id a d) v))
  · omega
theorem twoRoom {n h k t : Nat} (seen : Can edges n k h) (id : k < 168) (first : 52 ≤ t)
    (a : t = 52 → h ≤ o52.getD k 0)
    (b : t = 53 → h ≤ o53.getD k 0)
    (c : t = 54 → h ≤ o54.getD k 0)
    (d : 55 ≤ t → h ≤ o55.getD k 0) : 86 ≤ t+n := by
  by_cases x : t=52
  · have := early seen id (a x) (by decide) exit52Check; omega
  by_cases y : t=53
  · have := early seen id (b y) (by decide) exit53Check; omega
  by_cases z : t=54
  · have := early seen id (c z) (by decide) exit54Check; omega
  have := early seen id (d (by omega)) (by decide) exit55Check
  omega''')
    q=rows9('any')
    for t in (51,52):
        a=[0]*168
        for u,h in start(q[t-1][15:37]).items():a[idx(*u)]=h
        out.extend([f'def u{t} : List Nat := {a}',f'theorem wide{t}Check : excludes rows {83-t} u{t} = true := by decide'])
    out.append('''theorem twoAny {n h k t : Nat} (seen : Can edges n k h) (id : k < 168) (first : 51 ≤ t)
    (a : t = 51 → h ≤ u51.getD k 0)
    (b : t = 52 → h ≤ u52.getD k 0)
    (c : 53 ≤ t → h ≤ o55.getD k 0) : 84 ≤ t+n := by
  by_cases x : t=51
  · have := early seen id (a x) (by decide) wide51Check; omega
  by_cases y : t=52
  · have := early seen id (b y) (by decide) wide52Check; omega
  have := early seen id (c (by omega)) (by decide) exit55Check
  omega''')
    names=re.findall(r'^theorem (\w+)','\n'.join(out),re.M)
    out+=['#print axioms '+n for n in names]+['end SwitchNine','']
    return '\n'.join(out),names
def verify(save=False):
    txt,names=text9()
    f=B9/'SwitchNine.lean'
    if save:f.write_bytes(txt.encode())
    need(f.read_bytes()==txt.encode(),'Lean payload')
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    a=subprocess.run([exe,'-DwarningAsError=true','-j3',f],capture_output=True,text=True,encoding='utf-8',timeout=480)
    u=a.stdout.strip().splitlines()
    if a.returncode or a.stderr:print(a.stdout[:1420],a.stderr[:350],flush=True)
    need(a.returncode==0 and not a.stderr and len(u)==len(names) and
         all(x.startswith("'SwitchNine."+n+"'")for n,x in zip(names,u,strict=True))and
         'sorryAx'not in a.stdout and 'ofReduceBool'not in a.stdout,'logic')
    need(all('does not depend on any axioms'in x for n,x in zip(names,u)if n.endswith('Check')),'kernel')
    return dict(log=u,n=len(u),bin=sh(exe),checks=sum(n.endswith('Check')for n in names))
if __name__=='__main__':
    a=verify('--write'in sys.argv);print(a['n'],a['checks'])
~~~~~~

<a id="src-reach9-py"></a>
## reach9.py

[回到本节](README.md)

~~~~~~python
"""Production pass: select footprint clock mode independently of jump probes."""
from oar9 import *
policy=4|64|8192|131072|8388608
def river():
    s=oar()
    s=change(s,'if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}',
               'c.l=max(130,int(c.l));c.r=max(130,int(c.r));')
    s=change(s,'if((p.attack&&a.wall)||(mode&8)){','if(p.attack&&a.wall){')
    s=change(s,'if(!a.left&&!(mode&8))z.r=0;','if(!a.left)z.r=0;')
    s=change(s,'if(!a.right&&!(mode&8))z.l=0;','if(!a.right)z.l=0;')
    return s
def run9(k,n,write=False):
    tag=f'{k}-{n}-{policy}-{21 if k=="R"else 26}'
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=B9)as t:
        b,r,s=build(Path(t),river(),board(),gate())
        try:v=wsl(b,r,*tag.split('-'),timeout=540)
        except subprocess.CalledProcessError as e:print(e.stderr[:450]);raise
    a=[list(map(int,i.split()))for i in v.splitlines()]
    out=dict(tag=tag,src=s,head=a[0],rows=a[1:])
    path=B9/f'river-{k}{n}.json'
    if write or path.exists():record(path,out,write)
    print(k,n,a[0],a[-1][:15],a[-1][38:44],round(time.monotonic()-start,2),flush=True)
    for row in a[1:]:
        if row[7]:print(row[0],row[15:37],row[37],row[44:],flush=True)
    return out
if __name__=='__main__':
    for name in sys.argv[1:]:
        if name!='--write':run9(name[0],int(name[1:]),'--write'in sys.argv)
~~~~~~

<a id="src-sample9-py"></a>
## sample9.py

[回到本节](README.md)

~~~~~~python
"""Native snapshots straddle the car update. Match through the passive
stage of the NEXT turn before comparing the post-car snapshot."""
from permit9 import *
from touch11 import dk,film
import math
def probes(case):
    s=motion(case)
    s=change(s,'>>a.tow>>a.heat>>a.wake)','>>a.tow>>a.heat>>a.wake>>a.amp)')
    # Test one update including the optional PRE-motion, then grant
    # the POST-motion. This changes only the observation point: the
    # solver never takes two car steps between adjacent player reads.
    s=change(s,'                auto v=start.m[k];','''                bridge.clear_test();
                start.drain([&](int X,int F,int Q,A A0){
                    if(first)relay(X,F,Q,A0);else bridge.add(adr(X,F,Q),A0);
                });
                auto v=bridge.m[k];''')
    s=change(s,'for(int ix:start.touched)','for(int ix:bridge.touched)')
    s=change(s,'start.m[ix]','bridge.m[ix]',3)
    return s
def paired():
    T,y,hs=dk.sl.root();f=film.D/'9.state';body=T[13]
    need(body==read(film.D/'9.plan')['inputs'],'words')
    snap=read(f);initial=snap['frame'];p=next(a for a in snap['entities']if a['type']=='Celeste.Player')
    idle,=[b['f']['state']for b in p['c']if b['type']=='Monocle.StateMachine']
    p0={**p['f'],'StateMachine.State':idle}
    off=initial-read(film.START)['frame']
    need(initial==2895 and y['times'][off-1]==1837*170000 and [initial,'entered','9']in y['events'],'tag')
    raw=film.sim.expand(body);req=[];slots=[]
    branches=['','R','L','U','D','R,G','L,G','R,J,K','L,J,K','G,J,K','R,G,J,K','L,G,J,K',
           'D,R,X','U,R,Z','L,D,X,J','R,G,U,X','R,Z,J','U,X','L,U,X','L,G,U','R,G,U']
    for i,pulse in enumerate(raw):
        if y['times'][off+i]==y['times'][off+i-1]:continue
        t=y['times'][off+i]//170000-1837
        for j,b in enumerate(dict.fromkeys([pulse]+branches)):
            req.append(dict(inputs=film.sim.compress(raw[:i]+[b]),time=True,track=['ZipMover'],player=True,rows='last',stop_on_room=False))
            slots.append([i,j,t])
    blocks=[dict(batch=req[i:i+80])for i in range(0,len(req),80)]
    out=film.runs([dict(state=dk.LF.wslpath(f))]+blocks)[1:]
    sets=[[],[]];car=[];past=[dk.sl.extended(p0,0,None)+[0]*4];end=[];live=[];powered=[]
    for (i,j,t),v in zip(slots,(k for block in out for k in block['results']),strict=True):
        need(v['ok']and not v.get('warnings'),'trace')
        if not j:need(y['frames'][off+i]==v['frames'][-1]and t*170000==v['time'],'same chapter')
        if v['transitioning']:
            if not j:end.append(t)
            continue
        if v['stop']=='death':continue
        need(v['stop']=='done'and t*170000==v['time'],'tapes')
        old=past[t-1];pl=v['player']
        a=dk.sl.extended(pl,t,old[:26])
        X,Y=pl['Position']
        # The first actual activation is after the t=41 update on this
        # particular origin. Use the measured trigger, not a hull contact.
        before=old[-2]
        hit=3308<=X<=3340 and (Y==-2016 or -2016<Y<=-1966 and X in (3308,3340)
                  and (pl['climbTriggerDir'] or pl['StateMachine.State']==1))
        w=before+1 if before else int(bool(hit))
        timer=math.ceil(max(0,pl['liftSpeedTimer'])*60)
        amp=math.ceil(min(250,max(0,pl['lastLiftSpeed'][0],pl['currentLiftSpeed'][0]))) if timer else 0
        xh,yh=pl['climbHopSolidPosition']
        tow=int(3312<=xh<=3448 and yh==-2016 and pl['forceMoveXTimer']>0)
        a+=[tow,timer,w,amp]
        if not j:
            need(len(past)==t,'ruler');past.append(a)
            if w:live.append(t)
            if amp:powered.append([t,amp])
            car.append(next(iter(v['tracked'].values()))[-1][1]-3312)
        sets[int(t>=26)].extend([[0]+old[1:],a])
    D,J,L=chart()
    need(end==[91] and live[0]==41,'control')
    need(all(d==D[min(30,max(0,t-48))]for t,d in enumerate(car,1)),'physical phase')
    return dict(files=hs+[sh(f)],count=len(req),first=live[0],reach=end,active=powered,positions=car,
          unique=len({tuple(k[i]+k[i+1])for k in sets for i in range(0,len(k),2)})),sets
def trial(case,sets):
    data={}
    with tempfile.TemporaryDirectory(dir=B9)as t:
        p=Path(t)
        b,r,s=build(p,probes(case),board(),gate())
        data['probes']=s;data['ledgers']=[]
        for i,rows in enumerate(sets):
            file=p/f'trace{i}';dk.sl.emit(file,rows)
            try:out=wsl(b,r,'I','91',str(policy),str(26*i),file,timeout=75)
            except subprocess.CalledProcessError as e:
                print(e.stderr[:450])
                if 'after 'in e.stderr:
                    j=int(e.stderr.split('after ')[1].split()[0])
                    print(rows[2*j:2*j+2])
                raise
            need(out.split()==['1','tested',str(len(rows)//2)],'film count')
            data['ledgers'].append([sh(file),out.strip()])
    return data
def sample():
    data,sets=paired()
    for k in ('ordered','any'):data[k]=trial(k,sets)
    return data
if __name__=='__main__':
    d=sample();print(d['count'],d['unique'],d['first'],d['active'][:3],d['ordered']['ledgers'],d['any']['ledgers'])
~~~~~~

<a id="src-sampleb-py"></a>
## sampleB.py

[回到本节](README.md)

~~~~~~python
"""Local motion sanity check of the 168 columns. Not used for pruning."""
from pocket import *
from touch11 import dk,film
import math
def cell(p):
    x,y=p['Position'];fx,fy=p['movementCounter'];dy=p['DashDir']
    a=min(11,max(0,round(12-60*p['dashCooldownTimer'])))
    if a in (0,11):q=a
    elif p['StateMachine.State']!=2:q=21+a
    elif dy[1]<0:q=a if dy[0]==0 else 11+a
    else:q=31+a
    h=-y*1000+math.ceil(2000*max(0,-fy))
    return (q,p['Dashes'],int(x>=3837)),max(2041000,min(2126000,h)if x<=3612 else h)
def trials():
    T,y,hs=dk.sl.root();f=film.D/'9b.state';body=T[14]
    snap=read(f);frame=snap['frame'];off=frame-read(film.START)['frame']
    need(frame==3032 and [frame,'entered','9b']in y['events'] and y['times'][off-1]==1968*170000,'9b origin')
    p=next(a for a in snap['entities']if a['type']=='Celeste.Player')
    idle,=[b['f']['state']for b in p['c']if b['type']=='Monocle.StateMachine']
    b0=cell({**p['f'],'StateMachine.State':idle})
    need(b0==((11,1,0),2044000)and read(film.D/'9b.plan')['inputs']==body,'entry')
    raw=film.sim.expand(body);moves=[body]
    for j in (1,3,5,9,12,16,21,24,27,29,31,33,35,38,40,45,49,51,55,56,61,65,69):
        for k in dk.sl.pulses:moves.append(film.sim.compress(raw[:j]+film.sim.expand(k)))
    index={};films=[]
    for m in moves:
        w=film.sim.expand(m)
        films.append([index.setdefault(tuple(film.sim.compress(w[:i+1])),len(index))for i in range(len(w))])
    req=[dict(inputs=list(t),time=True,player=True,rows='last')for t in index]
    out=film.runs([dict(state=dk.LF.wslpath(f))]+[dict(batch=req[i:i+80])for i in range(0,len(req),80)])[1:]
    rows=[v for a in out for v in a['results']]
    need(len(rows)==len(req)and all(v['ok']and not v.get('warnings') for v in rows),'prefixes')
    cases=set();total=0;door=[];regs=set();events=[]
    for ii,tape in enumerate(films):
        k=b0;last=0
        for j,i in enumerate(tape):
            u=rows[i];d=u['time']//170000
            if ii==0:need(u['frames'][-1]==y['frames'][off+j] and u['time']+1968*170000==y['times'][off+j],'full')
            if u['stop']!='done':
                if ii==0:door=[u['stop'],d,u['events'][-1][2]]
                break
            if d==last:continue
            need(d==last+1 and d*170000==u['time'],'turn')
            b=cell(u['player']);(q,c,z),h=k;(r,w,e),l=b
            signals=[(edge(z,e,p,j,h),p,j)for a,m,p,j in arrows(q,c) if (r,w)==(a,m)]
            need(signals and max(signals)[0]>=l,('uncovered',ii,i,d,k,b,signals,u['player']['Position']))
            cases.add((k,b));regs.add(idx(q,c,z))
            if not ii and (c!=w or z!=e):events.append([d,list(k[0]),list(b[0]),h,l])
            k=b;last=d;total+=1
    return dict(files=hs+[sh(f)],orig=b0[1],cases=len(cases),count=total,cells=len(regs),films=len(moves),
                input=len(rows),door=door,events=events,digest=sha(str(sorted(cases))))
if __name__=='__main__':
    p=trials();print(p['cases'],p['cells'],p['door'],p['input'],p['events'][:6])
~~~~~~

<a id="src-scout9-py"></a>
## scout9.py

[回到本节](README.md)

~~~~~~python
"""Inspect the projection at the low shoulder, by orientation and launch class."""
from ferry9 import *
def sight():
    s=driver()
    s=change(s,'static bool hit','int sight[33];\nstatic bool hit')
    s=change(s,'if(!r){\n        g.north','''if(!r){
        auto price=[&](int i,int v){sight[i]=max(sight[i],v);};
        int u=max(int(a.r),int(a.sr));
        if(h>=1956&&x<=3300){price(0,a.r);price(1,a.sr);}
        if(x>3300&&h>=1960){
            price(2,u);price(3,h);price(4,x);
            if(!locked(q)&&normal(q)){price(5,u);price(6,h);}
            if(locked(q)){price(7,u);price(8,h);price(9,x);}
            if(diag(q)){price(10,u);price(11,h);price(12,x);}
            if(flat(q)){price(13,u);price(14,h);price(15,x);}
            if(stock(q)||a.clk>=16){price(16,u);price(17,h);price(18,x);}
            if(a.wake){price(19,u);price(20,h);price(21,x);}
        }
        if(h>=1966&&x>=3306&&x<=3342){
            price(22,u);price(23,h);price(24,x);
            if(x==3308){price(25,u);price(26,h);}
            if(x==3340){price(27,u);price(28,h);}
        }
        if(x==3300&&h<1960){price(29,a.r);price(30,a.sr);}
        if(h>=1956){price(31,a.wake);price(32,stock(q)||a.clk>=16);}
        g.north''')
    s=change(s,'g.beforeH=0;limit=hero=0;','g.beforeH=0;limit=hero=0;fill(sight,sight+33,0);')
    s=change(s,'array<int,44>','array<int,77>',2)
    return change(s,'out.push_back(row);','copy(sight,sight+33,row.begin()+44);out.push_back(row);')
if __name__=='__main__':
    a=execute('A-32-8531532-26',kernel(),sight(),'scout',True)
    for r in a['rows'][13:26]:print(r[0],*r[44:])
~~~~~~

<a id="src-strand-py"></a>
## strand.py

[回到本节](README.md)

~~~~~~python
"""Side-lip tariff. Max at fixed date, type, available dash and zone.
Heights are thousandths of the integer-foot potential g-2min(rY,0)."""
from functools import lru_cache
from itertools import product
from reach9 import *
# Underbar (pillar centred on x3844) and right pocket.
# Eligibility marks 0: unrestricted 1: western car+2088 2: eastern pair.
WEST=(2088,2104,2160)
EAST=(2088,2128)
CHARGE=(2040,2048,2072,2088,2104,2112,2120,2128,2136,2144,2160,2176)
PULSE=(2040,2048,2072,2088,2104,2112,2120,2128,2136,2144,2176)
GO=2187000
def push(y):return max(y,2121000) if y>=2118000 else y
def shelf(m):
    return max([m]+[min(m+4001,t*1000+1000)for t in PULSE if m+4000>=t*1000])
def pay(y):
    return max([2041000]+[min(y,p*1000+1000)for p in CHARGE if p*1000<=y])
@lru_cache(None)
def grant(zone,mask,snap,h):
    if zone==1:plates=EAST
    elif mask==1:plates=WEST[:1]
    elif mask==2:plates=WEST[1:]
    else:plates=WEST
    y=push(h)if not zone and mask!=2 else h
    b=y
    for s in plates:
        e=s*1000
        if y>=e-16000:b=max(b,min(e+1000,y+1000))
        if snap and y>=e-6000:b=max(b,min(e+1000,y+7000))
    return b
# Q: 0=F0; 1..10 ongoing pure up, 11=free (incl. ready normal);
# 12..21 mixed active, 22..31 ordinary, 32..41 active horizontal.
@lru_cache(None)
def branch(q,c,m):
    if q==11:
        yielders=[(11,c,0,False,3000,False)]
        if c:yielders+=[(0,0,0,False,0,False)]
    elif q==0:
        yielders=[(1,c,w,True,4001,False) for w in (1,2)]
        yielders+=[(12,c,0,True,3000,False),(22,c,0,True,3000,False),(32,c,0,True,0,True)]
    else:
        a=q if q<11 else (q-12)%10+1
        flat=q>=32
        yielders=[(11 if a==10 else a+22,c,0,flat,3000,False)]
        if a<10:
            if q<11:yielders+=[(q+1,c,m,False,4001,False)]
            elif q<=21:yielders+=[(q+1,c,0,False,3000,False),(q+21,c,0,False,0,True)]
            elif flat:yielders+=[(q+1,c,0,True,0,True)]
        elif flat:yielders+=[(11,c,0,True,0,True)]
    return yielders
def arrivals(k,pure=False):
    if k==0:return [0]
    if k==11:return [11]
    if k>11:return [k,k+20]
    return ([k]if pure else [])+[k+11,k+31]
def solve(arr,n=38,pure=False,trace=False):
    states={}
    for k,h in enumerate(arr):
        if h:
            for q in arrivals(k,pure):
                for z in (0,1):
                    for m in ((1,2)if 1<=q<=10 else(0,)):
                        key=(q,1,z,m);states[key]=max(states.get(key,0),h*1000)
    hist=[];parents=[]
    for t in range(1,n+1):
        nxt={};pi={}
        for cur,h in states.items():
            q,c,z,m=cur
            for paid in range(2 if not c and(q==11 or q>=16 or 5<=q<=10) else 1):
                src=pay(push(h)) if paid else h
                for j,w,i,align,rate,flat in branch(q,max(c,paid),m):
                    if paid and 1<=q<=10 and 1<=j<=10:continue
                    if m and i and m!=i:continue
                    # Each maximal run of ongoing pure-up reads reserves
                    # one of the two pickup masks; switching sides at the
                    # pillar is possible, but not a second allowance.
                    l=grant(z,i,align,src)
                    y=shelf(l)if flat else l+rate
                    for target in (z,1-z):
                        v=y if target==z or y>=2128000 else min(y,2088000)
                        if not target and i!=2:v=push(v)
                        dest=(j,w,target,i)
                        if nxt.get(dest,-1)<v:
                            nxt[dest]=v
                            if trace:pi[dest]=[cur,paid,l,v]
        states=nxt
        hist.append(max(states.values()))
        if trace:parents.append(pi)
        if hist[-1]>=GO:
            if trace:
                k=max(states,key=states.get);moves=[]
                while parents:
                    old,paid,l,v=parents.pop()[k]
                    moves.append((k,paid,l,v))
                    k=old
                print(k, *moves[::-1],sep='\n')
            return t,hist
    return n+1,hist
def allrows(tag,n=6):
    a=read(B9/f'river-{tag}62.json')['rows']
    return [i for i in a if i[7]][:n]
if __name__=='__main__':
    for s in ('A','S'):
        for r in allrows(s):
            print(s,r[0],[solve(r[15:37],pure=p)[0]for p in (False,True)])
    print('broad',solve([2063]*22,pure=True)[0])
~~~~~~

<a id="src-toll9-py"></a>
## toll9.py

[回到本节](README.md)

~~~~~~python
"""Price the early handoff signatures and then all continuations.
Use the TWO-step (uncertain order) version as the default certificate."""
from banks import *
import proof9
def intake(tag):
    return read(title(tag,54))
def verify_layer(tag,d):
    aware=tag=='ordered'
    need(d['tag']==f'I-54-{policy}-26'and d['head'][:4]==[73,54,8527940,26],'grid setup')
    s=motion(tag)
    need(d['src']==[sha(s),sha(board()),sha(gate())],'motion hash')
    z=d['rows']
    need([v[0] for v in z]==list(range(1,55))and all(len(v)==51 for v in z),'calendar')
    need(all(not r[43]and not r[50]and r[8]<=2074 and 3276<=r[9]<=3596 and
             0<r[13] and r[41]<=32767 and max(r[15:37])<=2063 for r in z),'geometry or lid')
    # 22-column earliest days, regardless of how many loose witnesses
    # and regardless of the first phase in which the x probe succeeded.
    dates=[19,21,33,17,20,48+aware,51+aware,33,20,22,38+aware]
    for i,t in zip((1,2,3,4,5,6,7,14,38,39,40),dates,strict=True):
        need(all(r[i]==(t if r[0]>=t else 0)for r in z),'activation or crossing')
    need(z[24][8]<2006 and max(q[14]for q in z[:25])==0 and z[18][0]+8>25,'phase change')
    need(all(bool(r[7])==bool(max(r[15:37])) for r in z),'blank charge')
    need(all(not r[37]for r in z if r[0]<=dates[6])and
         all(not r[46] for r in z if r[0]<dates[6]) and z[-1][37]>0 and z[-1][46]>0,'overreach')
    need(0<sum(u[46]for u in z)<=d['head'][-1]and d['head'][4]>30000000,'counts')
    return dict(fields=dates,expanded=d['head'][4],visits=d['head'][-1],
          barrier=[r[37]for r in z[-4:]],overshoot=[r[46]for r in z[-4:]],
          arms=[[r[0],r[15:37]]for r in z if r[7]])
def costs(cells,g):
    w=cert('gantry')['calendars'][1]
    need(w['west'] and w==curve9.stepbill.labels(True) and min(w['peak'])==30,'west gate')
    tariff=cells['depth'];v=[]
    for t,x in g['arms']+[[55,[2063]*22]]:
        n,hist=pocket.forward(x)
        y=pocket.invert(tariff,x)
        need(n==y and len(hist)==n+1 and hist[-2]<pocket.GO<=hist[-1],'vertical fee')
        j=next((i for i,row in enumerate(w['need']) if any(y>=1 and y*1000>=row[u]for u,y in enumerate(x))),34)
        v.append([t,n,j,t+n,t+j,hist[-2],hist[-1]])
    first=v[0][0]
    return dict(first=first,v=v,minima=[min(u[i]for u in v)for i in (3,4)])
def bound9(credit):
    t=credit['first']
    # The reset in 9b starts below the target with no active burst.
    # The end-of-transition active-update discount has already been
    # included, independently of whether the player chose to respawn.
    need(2162000+7*3000<2187000 and 2162000+6*4001<2187000,'eight')
    reset=[t+26+8,26+35+29-2,2*26+35+8]
    a=cert('hem')['paths'];g=cert('bubblegate')['cut']['adj']
    r=curve9.tally.paths(g)
    need(a['routes']==r['short']and a['nontrunk']==162 and a['retreat']==182 and a['reload']==187,'alternate orders')
    need(a['caps'][-1]==2166000<2187000,'reentry')
    need(1930000+10*5000<2014000 and 1930000+7*5000<1966000 and 8+7>10,'second pass')
    # At least ten updates on the second pass in room 9 after a
    # trip to 8b. Allow all initial authority. Even a single rebuild
    # already costs more than the extra charge.
    other=[4*37+10+16-2,4*37+26,5*37]
    e,w=[min(k,*reset)+80 for k in credit['minima']]
    otherFee=min(other)
    need(80+102==182 and min(reset)>=e-80 and otherFee>e,'first price')
    b=cert('sluice12')['bill'].copy()
    need(b['prices']==[179,178,174] and b['through11']==[336,336] and b['first9']==1344,'cutover')
    E,W=min(e,otherFee),min(w,otherFee)
    u=e+min(179,178,182,187)
    v=otherFee+min(174,182,187)
    bill=min(u,v)
    # Retain the looser west detour account. It includes branches
    # where opportunities that look like a shortcut are not cold.
    after=b['ordinary'];ret=b['detour'];terms=before.loops()
    need((after,ret,terms['late'],terms['before'])==(319,350,400,582)and
            b['westWays']==[642,628] and b['segment']==[158,159],'tail')
    eastern=[bill+after+47,bill+terms['late'],E+terms['before']]
    left=[min(eastern),W+min(b['westWays'])]
    low=b['first9']+min(left);west=b['first9']+left[1]
    b.update(segment=[E,W],fork=[1344+E,1344+W],through11=[u,v],east=eastern,after9=left,
        lower=low,ms=low*17,west=west,westMs=west*17,gap=2887-low)
    return dict(resets=reset,nontrunk=other,bill=b,security=old.security(b))
def price(t):
    a=verify_layer(t,intake(t))
    b=costs(pocket.profile(),a)
    return dict(motion=a,direct=b,**bound9(b))
if __name__=='__main__':
    for k in ('any','ordered'):
        x=price(k);print(k,x['bill'],x['direct']['v'])
~~~~~~

<a id="src-tow9-py"></a>
## tow9.py

[回到本节](README.md)

~~~~~~python
"""Fixed-order single-step carriage. The limit depends on the actual contact
location, not the largest phase a different state could have reached."""
from ferry9 import *
def chart():
    z=cert('gantry')['physical']['timing']['samples']
    need(all(r[0]==j and r[1]==r[2]for j,r in enumerate(z)),'phase spacing')
    D=[r[1]for r in z]
    L=[max(s[6]for s in z[:k+1])for k in range(31)]
    step=[0]+[b-a for a,b in zip(D,D[1:])]
    J=[max(step[:i+1])for i in range(31)]
    need(max(J)<=8 and D==sorted(D),'car')
    return D,J,L
def tow():
    s=kernel()
    def q(a,b,n=1):
        nonlocal s
        s=change(s,a,b,n)
    D,J,L=chart()
    q('leg,tow,heat,wake,ready,pad[1]', 'leg,tow,heat,wake,ready,amp')
    q('int(a.wake)-7','int(a.wake)-8')
    q('int(p.wake)-8','int(p.wake)-9')
    q(','.join(map(str,curve9.curve()['jump'])),','.join(map(str,J)))
    q('    int phase(A a)', '''    int range(int x,int k)const{
        while(k>0&&x<64+span(k))k--;
        return k;
    }
    int phase(A a)''')
    q('        if(v.tow)v.tow++;','        if(v.tow)v.tow--;')
    q('        int L=(mode&64)?credit(phase(p)):this->L;','''        int J=phase(p);
        bool sample=first&&f>=71&&f<=123&&x>=64&&x<=104+span(J);
        int L=max(p.heat?int(p.amp):0,sample?credit(range(x,J)):0);''')
    q('        if(first&&f>=71&&f<=123&&x>=64&&x<=104+((mode&64)?span(phase(p)):dist))v.heat=12;', '''        if(sample&&L)v.heat=12;
        v.amp=L;''')
    q('        if(in)p.heat=12;', '''        if(in){
            p.heat=12;
            p.amp=max(int(p.amp),credit(k0));
        }''')
    q('if(first&&f>=70&&f<=82&&x>=64&&x<=104+dist)h.tow=32;',
      '''if(first&&f>=74&&f<=77&&x>=68&&x<=100+dist){
                            if((x>=68&&x<=75)||(x>=148&&x<=171)||(x>=157&&x<=180)||
                               x==204||x==236)h.tow=13;
                        }''')
    # A body in front of, or behind the moving block. Its phase caps
    # the unrounded lift history and the future integer position.
    q('        // Even when the main V move','''        if(first&&f>=73&&f<=117){
            int k=clamp(int(p.wake)-9,0,30);
            if(x>68+span(k)){
                if(x<100)return;
                if(x<236){
                    while(k>0&&100+span(k)>x)k--;
                    p.wake=min(int(p.wake),9+k);
                }
            }
        }
        // Even when the main V move''')
    # Car roof cannot recharge; no other support has its height.
    q('            a.charge=a.ground;','            a.charge=(y!=72)&&a.ground;')
    q('a.ground=a.charge=true;', 'a.ground=true;')
    # During passive stepping any real ground under the tow may grant
    # grace. At f=72 even pre-credit may not give a new dash.
    q('if((p.clk&15)>=6)a.clk=', 'if(y!=72&&(p.clk&15)>=6)a.clk=')
    # A branch that may receive gravity before the tow may still
    # be granted the old platform's floor logic at the final x.
    q('a.grace=6;', 'a.grace=6;a.down=a.cred=1000;')
    q('        if(f>m.sy)return;','''        if(f>m.sy)return;
        if(!start.testing && max(1929,2089-f)*1000 + 4001*max(0,horizon-tick-6)<2014000)return;''')
    return s
def roll(k,n,w=False):
    return execute(f'{k}-{n}-{mode}-{21 if k=="R"else 26}',tow(),driver(),'tow',w)
if __name__=='__main__':
    for j in sys.argv[1:]:
        if j!='--write':roll(j[0],int(j[1:]),'--write'in sys.argv)
~~~~~~

<a id="src-track9-py"></a>
## track9.py

[回到本节](README.md)

~~~~~~python
"""Room 9; separate initial authority from the motor phase."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sluice12'))
from base12 import *
from pass11 import clock11,old
import curve9
B9=Path(__file__).resolve().parent
G9=P/'gantry'
def doc(k):return (B9/k).read_text(encoding='utf8')
def oldcode():
    s=curve9.kernel9()
    for x,y in [
        ('if(at(x,z).inside)return;','if(at(x,z).inside)return;\n        if(at(x,z).ground)p.cred=max(500,int(p.cred));'),
        ('if(first)return h;','if(tick<=120)return h;'),
        ('diag(q)?2830:','diag(q)?2835:'),
        ('h.late=min(6,int(h.late));','h.late=max(1,int(h.late));')]:
        s=change(s,x,y)
    return s
def nine():
    with tempfile.TemporaryDirectory(dir=B9)as t:return curve9.haul.nine(Path(t)).read_text(encoding='ascii')
def kickoff():
    s=(G9/'haul.cpp').read_text(encoding='utf8')
    s=change(s,'#include "haul.inc"','#include "t.inc"')
    s=change(s,"if(lane=='R'){","""if(lane=='S'){
        ptr->tick=5;
        z.clk=6;z.rx=z.lx=z.cred=1000;z.r=z.l=289;z.saveR(337);z.saveL(337);
        for(int i=m.left;i<=m.right;i++)for(int f=m.foot-12;f<=m.foot;f++)
            for(int q:{1,36,38,40,42,44})ptr->start.add(adr(i,f,q),z);
    }else if(lane=='R'){""")
    s=change(s,'g.north=max(g.north,h);','''g.north=max(g.north,h);
        if(a.wake&&!prim)prim=g.t;
        if(a.wake&&x>=3340&&!leading)leading=g.t;
        if(x>=3410)limit=max(limit,int(a.r));
        if(x>=3420&&x<=3444&&h>=2018&&!slot)slot=g.t;
        if(x>=3400&&h>=2016)hero=max(hero,h);
        if(x<3276||h>=2080)clip=1;''')
    s=change(s,'static bool hit','int prim=0,leading=0,slot=0,limit=0,hero=0,clip=0;\nstatic bool hit')
    s=change(s,'g.beforeH=0;','g.beforeH=0;limit=hero=0;')
    s=change(s,'array<int,38>','array<int,44>',2)
    return change(s,'row[37]=g.beforeH;',"""row[37]=g.beforeH;
        row[38]=prim;row[39]=leading;row[40]=slot;row[41]=limit;row[42]=hero;row[43]=clip;""")
def execute(tag,src,driver,name,write):
    args=tag.split('-');date=time.monotonic()
    with tempfile.TemporaryDirectory(dir=B9)as t:
        b,r,v=build(Path(t),src,nine(),driver)
        try:txt=wsl(b,r,*args,timeout=489)
        except subprocess.CalledProcessError as e:print(e.stderr[:360],flush=True);raise
    a=[list(map(int,s.split()))for s in txt.splitlines()]
    out=dict(tag=tag,src=v,head=a[0],rows=a[1:])
    f=B9/(name+'-'+tag+'.json')
    if write or f.exists():record(f,out,write)
    print(name,tag,a[0],a[-1][:15],a[-1][37:],round(time.monotonic()-date,1),flush=True)
    return out
if __name__=='__main__':
    for j in sys.argv[1:]:
        if j!='--write':execute(j,oldcode(),kickoff(),'pilot','--write'in sys.argv)
~~~~~~

<a id="src-verify-switch-py"></a>
## verify_switch.py

[回到本节](README.md)

~~~~~~python
"""Rebuild geometry, vertical transfer, ledgers, controls, hashes.
Raw C++ table production (permit9.py) is separate. Default: read-only.
Use --lean to also recompute the Lean receipt instead of checking its seal."""
import copy, json
from toll9 import *
import sample9, sampleB

def logic(live=False):
    s,names=proof9.text9()
    ref=B9/'SwitchNine.lean'
    t=B9/'logic.json'
    need(ref.read_bytes()==s.encode(),'logic source')
    need(sh(t)=='1107852c147376deb0a9fdfbd70e49b0379d5ed7b9c70810471b474225aede4b','logic receipt')
    h=read(t)
    need(h['src']==sh(ref)and h['n']==len(h['log'])==len(names)==66 and h['checks']==40,'logic counts')
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    need(h['bin']==sh(exe),'executable')
    for n,r in zip(names,h['log'],strict=True):
        need(r.startswith("'SwitchNine."+n+"'") and 'sorryAx' not in r and 'ofReduceBool' not in r,'axiom')
        if n.endswith('Check'):need('does not depend on any axioms'in r,'kernel')
    if live:need(h==dict(src=sh(ref),**proof9.verify(False)),'rebuild logic')
    return dict(names=names,checks=40,receipt=sh(t),liveReplay='--lean')

def columncheck(a,graph):
    need(len(a)==34 and all(len(u)==168 for u in a)and len(graph)==168,'width')
    need(a[0]==[2187000]*168 and all(2041000<v<=2187000 for u in a for v in u),'floors')
    count=0
    for r,s in zip(a[:-1],a[1:],strict=True):
        need(all(x>=y for x,y in zip(r,s)),'budget')
        for i,edges in enumerate(graph):
            ok=False
            for j,b,p in edges:
                need(0<=j<168 and b in (0,1) and p in range(6),'edge code')
                def push(x):return pocket.edge(i%2,j%2,b,p,x)
                need(push(s[i]-1)<r[j],'optimistic predecessor')
                ok|=push(s[i])>=r[j]
                count+=1
            need(ok or s[i]==2187000,'unearned threshold')
    return count

def negative(data,graph):
    out={}
    def no(k,err,fn):
        try:fn()
        except ValueError as e:
            need(err in str(e),(k,'unexpected',str(e)))
            out[k]=str(e);return
        raise ValueError('not detected '+k)
    def tryrow(t,j,v,m):
        d=intake('any')
        d['rows'][t-1][j]=v
        no(str([t,j]),m,lambda:verify_layer('any',d))
    d=intake('ordered');d['src'][0]=sha(river())
    no('no repair','motion hash',lambda:verify_layer('ordered',d))
    no('mixed clocks','motion hash',lambda:verify_layer('ordered',intake('any')))
    d=intake('any');d['head'][2]|=8
    no('free wall','grid setup',lambda:verify_layer('any',d))
    d=intake('any');d['head'][-1]=0
    no('empty meter','counts',lambda:verify_layer('any',d))
    for t,j in [(19,1),(20,38),(33,14),(51,7)]:
        tryrow(t,j,0,'activation or crossing')
    tryrow(9,0,8,'calendar')
    tryrow(25,8,2006,'phase change')
    tryrow(51,26,0,'blank charge')
    tryrow(51,37,1,'overreach')
    tryrow(50,46,1,'overreach')
    for j,v in [(43,1),(50,1),(15,2064),(8,2075)]:
        tryrow(54,j,v,'geometry or lid')
    F=atlas()[3]
    for x,y in ((3840,2104),(3608,2136),(3872,2064)):
        pos=x//8,-y//8
        need(pos in F,'missing original')
        no('tile '+str(x),'partition',lambda:grid(F-{pos}))
    a=copy.deepcopy(data['depth']);a[33][0]+=1
    no('increase threshold','optimistic predecessor',lambda:columncheck(a,graph))
    g=copy.deepcopy(graph);g[0][0]=(168,0,0)
    no('bad successor','edge code',lambda:columncheck(data['depth'],g))
    # Positive sensitivity. Preserve the doorway date but lose its
    # correlated class. Do not report the relaxed fee as a witness.
    x=intake('any')['rows'][50][15:37]
    y=[2063]*22
    z=copy.copy(x);z[11]=0;z[1]=2054
    day=[pocket.invert(data['depth'],k)for k in (x,z,y)]
    need(day==[34,33,31] and pocket.pay(2159999)==2129000,'phase sensitivity')
    return dict(rejected=out,day51=day)

def verify(write=False,live=False):
    p=parents()
    raw=motion9();v=layout();src=sources()
    need(len(raw['earlierOmissions'])==23 and len(raw['placements'])==85 and max(raw['wide'])==14,'car')
    w=price('any');o=price('ordered');b=w['bill'];c=o['bill']
    f=ROOT/'fork1/race_resume/result.json';u=read(f)
    need(sh(f)==w['security']['official']and u['valid']and u['recorded_from_start']and u['completed']and
         u['side']=='A'and u['slot']==14 and u['native_ticks_100ns']==2887*170000,'native')
    need(b['lower']==2052 and b['west']==2135 and b['ms']==34884 and b['gap']==835 and
         b['upper']==2887 and not b['optimal']and b['east']==[708,742,746] and b['after9']==[708,791],'main')
    need(c['lower']==2054 and c['west']==2136 and c['ms']==34918 and c['after9']==[710,792] and
         c['upper']==2887 and not c['optimal'],'fixed order')
    for j,q in enumerate([w,o]):
        need(q['direct']['minima']==[84+j*2,83+j] and q['resets']==[85+j,88,95] and
             q['nontrunk']==[172,174,185],'alternative')
        need(q['motion']['expanded']==[34776862,32795372][j] and
             q['motion']['visits']==[1326702,517089][j],'expansions')
    print('prices',b['segment'],c['segment'],flush=True)
    h=logic(live)
    r=pocket.profile();g=pocket.graph()
    need(r['edges']==columncheck(r['depth'],g)==27324 and r['columns']==168,'links')
    n=negative(r,g)
    print('checks',h['checks'],r['edges'],len(n['rejected']),flush=True)
    a=sample9.sample();d=sampleB.trials()
    need([a['count'],a['unique'],a['first']]==[1961,437,41] and a['active'][:3]==[[50,34],[51,56],[52,78]]
         and a['ordered']['ledgers']==a['any']['ledgers']and
         [z[1]for z in a['any']['ledgers']]==['1 tested 540','1 tested 1412'],'first control')
    need(d['cases']==1329 and d['cells']==54 and d['input']==5653 and d['door']==['room',64,'10a'],'second control')
    names=['track9.py','ferry9.py','tow9.py','oar9.py','reach9.py','loose9.py','permit9.py','banks.py','pocket.py',
           'toll9.py','proof9.py','Ledger.lean','SwitchNine.lean','logic.json','sample9.py','sampleB.py',
           'any54.json','ordered54.json','verify_switch.py']
    for name,s in [('board.txt',board()),('gate.cpp',gate()),('any.inc',motion('any')),('ordered.inc',motion('ordered'))]:
        t=B9/name
        if write:t.write_bytes(s.encode())
        need(t.read_bytes()==s.encode(),'display '+name)
        names.append(name)
    return dict(parents=p,files={k:sh(B9/k)for k in names},sources=src,terrain=v,calendar=raw,**w,
            ordered=o,profile=r,graph=g,logic=h,negative=n,controls=[a,d],liveGameAdvanced=False)
if __name__=='__main__':
    w='--write'in sys.argv
    z=verify(w,'--lean'in sys.argv)
    f=B9/'certificate.json';raw=(json.dumps(z,indent=1,ensure_ascii=False)+'\n').encode()
    if w:f.write_bytes(raw)
    need(f.read_bytes()==raw,'sealed Switch9')
    print('verified',z['bill']['ms'],z['bill']['westMs'],z['ordered']['bill']['ms'],len(z['negative']['rejected']),sh(f))
~~~~~~
