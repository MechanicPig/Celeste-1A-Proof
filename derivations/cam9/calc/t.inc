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
