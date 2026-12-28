#include <omp.h>
// Iris, intrinsic array width is *not* the engine's discretisation.
// Controller operates on OUTER bounds. Columns are actual body positions.
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <smmintrin.h>
#include <memory>
#include <vector>
using namespace std;
void req(bool v,const char*m){if(!v){cerr<<m<<'\n';exit(4);}}
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=432, H=244, EV=5;
enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};
constexpr bool dash(int q){return q>=F;}
constexpr bool upward(int q){return q==U||q==B;}
constexpr bool belted(int q){return q==U||q==T;}
constexpr bool scuff(int q){return q==T||q==L;}
struct alignas(16) Sky{
    int16_t r,l,u,d,ax,bx,ay,by;
    int16_t wr[4],wl[4];
    uint8_t clk,grace,mark,attack,jump,half,high,refund,hop,ground,charged,leg,kick,extra,i1,i2;
    uint8_t source,lease,ext[14];
    void vx(int n){r=n;l=-n;}
    void vy(int n){u=n;d=-n;}
    void zap(){for(int i=0;i<4;i++)wr[i]=wl[i]=0;}
    void nojump(){jump=half=high=lease=0;}
    void ageJump(){if(jump)jump--;if(half)half--;if(high)high--;}
    void tall(){leg=1;i1=0;}
    void shortOnly(){leg=0;i1=1;}
    void either(){leg=i1=1;}
    bool allows(int h)const{return h?leg:i1;}
    void choose(int h){if(h)tall();else shortOnly();}
    void fresh(int n){r=l=n;}
    void reverse(int n){r=max(int(r),n);l=max(int(l),n);}
    void freeX(){ax=bx=Q;}
    void freeY(){ay=by=Q;}
    void zeroX(){ax=bx=Q/2;}
    void zeroY(){ay=by=Q/2;}
    void save(int sign){
        int v=sign>0?r:l;
        auto a=sign>0?wr:wl;
        for(int i=0;i<4;i++)a[i]=max(v,int(a[i]));
    }
    void drop(int s){auto a=s>0?wr:wl;for(int i=0;i<4;i++)a[i]=0;}
    void join(const Sky&p){
        auto x=bit_cast<array<int16_t,32>>(*this),y=bit_cast<array<int16_t,32>>(p);
        for(int i=0;i<16;i++)x[i]=max(x[i],y[i]);
        auto a=bit_cast<array<uint8_t,64>>(x),b=bit_cast<array<uint8_t,64>>(p);
        for(int i=32;i<64;i++)a[i]=max(a[i],b[i]);
        *this=bit_cast<Sky>(a);
    }
    bool covers(const Sky &b)const{
        auto v=*this;v.join(b);
        return bit_cast<array<uint64_t,8>>(v)==bit_cast<array<uint64_t,8>>(*this);
    }
};
static_assert(sizeof(Sky)==64&&offsetof(Sky,clk)==32&&offsetof(Sky,wr)==16);
using K=uint64_t;
int mode,stopAt,day;
struct alignas(64) Subtotals{
    uint64_t cleared=0,red=0,inf=0,terminalCount=0;
    int g[10]={};long long moves[5]={};
};
Subtotals laneStat[LANES];
thread_local Subtotals *mine=laneStat;
#define probed mine->cleared
#define trans mine->moves
#define redEdges mine->red
#define infected mine->inf
#define exits mine->terminalCount
#define gauge mine->g

int cap(int n){return clamp(n,-HI+1,HI);}
struct XSlope{int16_t air,floor,quiet,plus,minus,ultra;};
XSlope xslope[2*HI+1];
static_assert(numeric_limits<float>::is_iec559&&numeric_limits<float>::digits==24);
void xcurve(){
    constexpr float dt=0.0166667f;
    static_assert(dt*268435456.0f==4473933.0f);
    auto c=[](float x){return int16_t(cap(int(ceil(double(x)*XS))));};
    for(int i=-HI;i<HI;i++){
        float v=float(i)/XS;
        if(double(v)*XS>i)v=nextafterf(v,-INFINITY);
        req(double(v)*XS<=i&&double(nextafterf(v,INFINITY))*XS>i,"grid");
        auto go=[&](float m){
            float up=(1000.f*m)*dt,brake=(400.f*m)*dt;
            return c(v>90?max(90.f,v-brake):min(90.f,v+up));
        };
        float u=(1000.f*.65f)*dt;
        xslope[i+HI]={go(.65f),go(1.f),c(v>0?max(0.f,v-u):min(0.f,v+u)),c(v+40.f),c(v-40.f),c(v*1.2f)};
    }
    xslope[2*HI]={HI,HI,HI,HI,HI,HI};
}
int add(int a,int b){return b>0?xslope[HI+a].plus:xslope[HI+a].minus;}
int mul(int n){return xslope[HI+n].ultra;}
int delta(int n){return n>=HI?W*Q+Q*2:10*n+1;}
int horiz(int v,int n){return cap(min(v,360*(n+1)+1));}
int digit(int n){return !!n;}
int cl(int n,int m){return min(n,m);}
const int NPH=0;
thread_local int inlet=0;
// i2: upper bound on remaining activation of a horizontal/vertical lift.
// kick: upper bound on remaining externally followed car increments.
// Motor distances are integer positions, not endpoint velocities.
struct Phase {int x,y,vx,up;};
constexpr Phase route[2][31]={{{152, 176, 0, 0}, {152, 176, 0, 5}, {152, 176, 0, 13}, {152, 175, 0, 21}, {152, 175, 0, 28}, {152, 174, 0, 36}, {152, 174, 0, 44}, {152, 173, 0, 51}, {152, 172, 0, 59}, {152, 171, 0, 66}, {152, 170, 0, 73}, {152, 168, 0, 80}, {152, 167, 0, 86}, {152, 165, 0, 93}, {152, 164, 0, 99}, {152, 162, 0, 105}, {152, 160, 0, 110}, {152, 158, 0, 116}, {152, 156, 0, 120}, {152, 154, 0, 125}, {152, 152, 0, 129}, {152, 150, 0, 130}, {152, 148, 0, 130}, {152, 145, 0, 130}, {152, 143, 0, 130}, {152, 140, 0, 130}, {152, 138, 0, 130}, {152, 136, 0, 130}, {152, 133, 0, 130}, {152, 131, 0, 130}, {152, 128, 0, 130}}, {{240, 184, 0, 0}, {240, 184, 0, 5}, {240, 184, 0, 15}, {240, 183, 0, 24}, {240, 183, 0, 33}, {240, 182, 0, 42}, {240, 181, 0, 51}, {240, 180, 0, 60}, {240, 179, 0, 68}, {240, 178, 0, 77}, {240, 176, 0, 85}, {240, 175, 0, 93}, {240, 173, 0, 100}, {240, 172, 0, 108}, {240, 170, 0, 115}, {240, 168, 0, 122}, {240, 165, 0, 128}, {240, 163, 0, 130}, {240, 161, 0, 130}, {240, 158, 0, 130}, {240, 156, 0, 130}, {240, 153, 0, 130}, {240, 151, 0, 130}, {240, 148, 0, 130}, {240, 145, 0, 130}, {240, 142, 0, 130}, {240, 140, 0, 130}, {240, 137, 0, 130}, {240, 134, 0, 130}, {240, 131, 0, 130}, {240, 128, 0, 130}}};

// Physical clocks: west activation at relative 0, east stored as elapsed+1,
// except 0 = unactivated. Read-start scene uses the new phases already.
int motor,phaseLimit,phaseFloor;
thread_local int bAge,bPhase;
int build=-1;
constexpr int agePhase(int a){return clamp(a-9,0,30);}
void lightB(int a){
    req(a>=0&&a<64,"east");
    bAge=a;bPhase=agePhase(a);
}
inline int left(int k){return !k?152:240;}
inline int right(int k){return !k?184:288;}
inline int indexM(int k){return k?bPhase:motor;}
inline int topM(int k,int phase){return route[k][phase].y;}
inline int riseM(int k,int phase){return route[k][phase].up;}
inline bool blocks(int k,int i,int x,int y,int h){
    int p=topM(k,i);
    return x+4>left(k)&&x-4<right(k)&&y>p&&y-(h?11:6)<p+16;
}
inline bool atCar(int x,int y,int h){
    int k=x>211;
    if(build>=0&&k!=(build>=31))return false;
    return blocks(k,indexM(k),x,y,h);
}
int boostX(const Sky&){return 0;}
int boostU(const Sky&a){return a.i2?a.source*YS:0;}
void warmed(Sky&a,int k,int i){
    if(!i)return;
    a.source=max(int(a.source),riseM(k,i));a.i2=10;
}
void impulse(Sky&a,bool hyper=false,bool jump=true){
    if(jump)a.lease=a.i2?a.source:0;
    int c=boostU(a);
    if(c)a.u+=(hyper?(c+1)/2:c)+1;
}
void allowLift(int x,int y,Sky&a){
    int k=x>211;
    int i=indexM(k),p=topM(k,i);
    if(i&&(k?bAge<=39:day<=38)&&x>=left(k)-7&&x<=right(k)+7&&y>=p&&y<p+27)warmed(a,k,i);
}
// A raster cell distinguishes motion phase. Any optional omitted
// distinction is a convex hull or union of abilities, not a prune.
K address(int x,int y,int q,Sky a,int ph){
    K key=x+(K(y)<<9)+(K(q)<<17)+(K(a.charged)<<21);
    if(dash(q))key|=K(a.clk)<<22;
    else {
        key|=K(a.u>0?(a.u+959)/960:0)<<22;
        key|=K(bool(a.high))<<26;
    }
    key|=K(bool(a.mark))<<27;
    if(ph==1)key|=K(bool(a.ground))<<28;
    key|=K(bAge)<<44;
    key|=K(a.ext[2])<<50;
    key|=K(a.u>15360)<<38;
    // Distinguish a real lock from a spent or imaginary one.
    if(ph==1)key|=K(a.ext[1])<<51;
    key|=K(a.refund==12)<<57;
    key|=K(a.grace)<<34;
    key|=K(bool(a.attack))<<37;
    key|=K(a.kick&15)<<40;
    key|=K(bool(a.i2))<<39;
    if(x>=260&&y<=152){
        key|=K(a.leg+2*a.i1)<<52;
        key|=K(a.high)<<29;
        key|=K((a.lease/12)&7)<<54;
        key|=K(a.lease>=96)<<58;
    }
    if(x>=260&&y<=149&&ph==2){
        key|=K(a.r>0)<<62;
        key|=K(a.l>0)<<33;
    }
    int band=max(int(a.r),int(a.wr[0]));
    (void)band;

    if(q==C)key=(key&~(K(7)<<59))|(K(a.kick>>4)<<59);
    key|=K(a.ext[0])<<63;return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
int when(K k){return k>>44&63;}
void tally(unsigned red){
    req(red<=1,"indicator");
    probed++;
    redEdges+=red;
}
struct Spot{K id;uint32_t prev;int score;Sky a;};
static_assert(sizeof(Spot)==80);
struct Strip{
    vector<Spot> z;

    vector<uint32_t> head;
    int mask=0;
    Strip(){init(128);}
    static uint64_t mix(K x){
        x^=x>>33;x*=0xff51afd7ed558ccdULL;
        x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;return x^(x>>33);
    }
    void init(int n){
        req(n<=1<<26,"storage bound");
        head.assign(n,0);mask=n-1;
        for(size_t j=0;j<z.size();j++){
            int i=mix(z[j].id)&mask;
            while(head[i])i=(i+1)&mask;
            head[i]=j+1;
        }
    }
    void wipe(){fill(head.begin(),head.end(),0);z.clear();
    }
    void put(K key,const Sky &a,unsigned prev){
        req(a.r>=-HI&&a.l>=-HI&&a.r<=HI&&a.l<=HI&&a.u>=-14400&&a.u<=17401&&a.d<=14400&&a.d>=-a.u,"enclosure width");
        req(a.ax>=0&&a.bx>=0&&a.ay>=0&&a.by>=0&&a.ax<=Q&&a.bx<=Q&&a.ay<=Q&&a.by<=Q,"credit");
        req(a.i1+a.leg>0,"posture");
        if(z.size()*3>head.size()*2)init(head.size()*2);
        int i=mix(key)&mask;
        for(;head[i];i=(i+1)&mask){
            auto &b=z[head[i]-1];
            if(b.id==key){
                req(b.a.ext[2]==a.ext[2]&&(b.a.kick&15)==(a.kick&15)&&b.a.mark==a.mark&&(!dash(phase(key))||b.a.clk==a.clk),"projection");
                req(b.a.grace==a.grace&&(b.a.refund==12)==(a.refund==12)
                    &&b.a.charged==a.charged&&b.a.ext[0]==a.ext[0]
                    &&(phase(key)!=C||b.a.kick==a.kick),"required fields");
                b.prev|=prev;b.a.join(a);tally(prev);return;
            }
        }
        tally(prev);
        z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});
        head[i]=z.size();
    }
};

// Per macro-cell inboxes. A scatter phase processes each source cell
// exactly once. Local writes stay with their unique owner. All other
// writes go to the sender's box; barrier before the separate gather.
constexpr int TW=16,TH=16,BX=32,BY=16,BN=BX*BY;
int tileOf(K id){return X(id)/TW+BX*(Y(id)/TH);}
thread_local int sending=-1,who=0;
struct alignas(64) Box{vector<Spot> mail;};
struct alignas(64) Segment{
    Strip strip;
    array<Box,LANES> box;
    omp_lock_t commit;
    Segment(){omp_init_lock(&commit);}
    ~Segment(){omp_destroy_lock(&commit);}
    Segment(const Segment&)=delete;
    Segment& operator=(const Segment&)=delete;
    void flush(int w){
        auto &v=box[w].mail;
        for(auto &p:v){strip.put(p.id,p.a,p.prev);}
        v.clear();
    }
    void fold(){
        for(int w=0;w<LANES;w++)flush(w);
    }
    void batch(Spot p){
        auto &v=box[who].mail;
        v.push_back(p);
        if(v.size()==128){
            omp_set_lock(&commit);
            flush(who);
            omp_unset_lock(&commit);
        }
    }
};
struct Tank{
    vector<Segment> g;
    Tank():g(BN){}
    long long retired=-1;
    void drain(){
        retired=size();
        for(auto &s:g)if(s.strip.z.capacity()>1024) s.strip=Strip();
        else s.strip.wipe();
    }
    void wipe(){retired=-1;for(auto &s:g)s.strip.wipe();}
    void put(K key,const Sky &a,unsigned prev){
        int i=tileOf(key);
        auto &to=g[i];
        if(sending<0)to.strip.put(key,a,prev);
        else to.batch({key,prev,0,a});
    }
    size_t size(){if(retired>=0)return retired;size_t u=0;for(auto &p:g)u+=p.strip.z.size();return u;}
    template<class F>void each(F call){
        for(auto &s:g)for(auto &v:s.strip.z)call(v);
    }
};
template<class F>void act(Tank &from,Tank &to,F call){
    req(&from!=&to,"buffer alias");
    #pragma omp parallel num_threads(LANES)
    {
        who=omp_get_thread_num();mine=laneStat+who;
        #pragma omp for schedule(dynamic,1)
        for(int i=0;i<BN;i++){
            sending=i;
            auto &v=from.g[i].strip.z;
            for(size_t k=v.size();k-->0;)call(v[k]);
        }
        sending=-1;
        #pragma omp for schedule(dynamic,1)
        for(int i=0;i<BN;i++)to.g[i].fold();
    }
    from.drain();
}
void daystart(){
    for(auto &r:laneStat)fill(begin(r.g),end(r.g),0);
}
void report(Tank&src,Tank&first,Tank&last,Tank&dst){
    cout<<day<<' '<<src.size()<<' '<<first.size()<<' '<<last.size()<<' '<<dst.size()<<' ';
    for(int i=0;i<10;i++){int x=0;for(auto &r:laneStat)x=max(x,r.g[i]);cout<<x<<' ';}
    for(int i=0;i<5;i++){long long x=0;for(auto &r:laneStat)x+=r.moves[i];cout<<x<<' ';}
    cout<<endl;
}
void closeBooks(){
    for(int i=1;i<LANES;i++){
        auto &r=laneStat[i];
        probed+=r.cleared;redEdges+=r.red;infected+=r.inf;exits+=r.terminalCount;
    }
}

constexpr int levelId=5,exitWest=0,zone=0;
inline int boardAt(int x){return (void(x),280);}
inline bool lip(int x,int y){return boardAt(x)==y;}
inline bool overlay(int x,int y,int tall){int py=boardAt(x);return y>py&&y<py+5+(tall?11:6);}
inline bool bouncing(int,int){return false;}
struct Meta{
    bool in[2],floor,poison,can1[2],can3[2],can5[2];
    int snap,edge[2][2],side[2][2],nudge[2][2],drop[2];
    bool leap[2];
};
Meta board[62][H+4][W];
bool solid[39][62];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
inline Meta &at(int x,int y){return board[build>=0?build:x>211?31+bPhase:motor][y][x];}
bool rock(int x,int y,int h=0){
    if(atCar(x,y,h))return true;
    int h0=h?11:6;
    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
        for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}
void make_board(ifstream &f){
    xcurve();
    int n;f>>n;spikes.resize(n);
    for(auto &p:spikes)f>>p.x>>p.y>>p.w>>p.h;
    for(auto &r:solid){string s;f>>s;req(s.size()==62,"row");for(int i=0;i<62;i++)r[i]=s[i]=='1';}
    for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        Meta &a=at(x,y);
        a.floor=rock(x,y+1)||lip(x,y);
        for(auto b:spikes)if(x+4>b.x&&x-4<b.x+b.w&&y==b.y+3)a.poison=true;
        for(int h=0;h<2;h++){
            a.in[h]=rock(x,y,h);
            for(int k:{0,1}){
                int d=k?1:-1;
                for(int u=1;u<=5;u++){
                    if(!a.in[h]&&rock(x+d*u,y,h)){
                        if(u==1)a.can1[k]=true;
                        if(u<=3)a.can3[k]=true;
                        bool clipped=(k==0&&x-5>=261&&x-5<=270&&y>=73&&y<=133)
                         ||(k==1&&x+5>=290&&x+5<=299&&y>=81&&y<=133);
                    if(h&&y>=134&&y<=138&&((k==0&&x-5>=261&&x-5<=270)||(k==1&&x+5>=290&&x+5<=299)))clipped=true;
                    if(u<=3||!clipped)a.can5[k]=true;
                    }
                    if(!a.in[h]&&rock(x,y-1,h)&&!a.nudge[h][k]&&!rock(x+d*u,y-1,h))a.nudge[h][k]=d*u;
                }
                int j=x;
                while(!rock(j+d,y,h)&&j+d>=4&&j+d<=W-4)j+=d;
                a.edge[h][k]=j;
                // Horizontal corner: only first adjacent legal height in an axis direction.
                if(!a.in[h]&&j==x)for(int i=1;i<=4&&!a.side[h][k];i++){
                    for(int v:{1,-1}){
                        if(!rock(x+d,y+v*i,h)&&rock(x+d,y+v*(i-1),h)){
                            a.side[h][k]=v*i;
                            break;
                        }
                    }
                }
                if(!a.in[h]&&a.floor){
                    for(int i=1;i<=4;i++)if(!rock(x+i*d,y+1))a.drop[k]=i;
                }
            }
        }
        for(int i=1;i<=3;i++)if(!a.snap&&(rock(x,y+i)||lip(x,y+i-1)))a.snap=1;
    }
}
void print(K id,Sky a){
    cout<<X(id)<<' '<<Y(id)<<' '<<phase(id)<<' '<<int(a.charged)<<' '
        <<int(a.clk)<<' '<<a.r<<' '<<a.l<<' '<<a.u<<' '<<a.d<<' '
        <<a.wr[0]<<' '<<a.wl[0]<<' '<<int(a.grace)<<' '<<int(a.attack)<<' '
        <<a.ax<<' '<<a.ay<<' '<<int(a.mark)<<' '<<int(a.jump)<<' '<<int(a.half);
}

Tank *src,*dst,firstTab,lastTab;
thread_local unsigned parent;
int firstDay;
void census(int k,int v){gauge[k]=max(gauge[k],v);}
// Last paid source j for which there is still enough activity to get out.
// c==0 permits any future pointer departure; c==1 excludes pre-existing
// pointers and must first enter Climb; the two calendar indices stay coupled.
int gate[68][65][2][2];
void allowance(){
    for(int t=0;t<=stopAt;t++)for(int age=0;age<=t+1;age++){
        for(int b=(age?t+1-age:t+1);b<=(age?t+1-age:stopAt+1);b++){
            auto level=[&](int k,int j){return 1936-topM(k,clamp(j-(k?b:0)-8,0,30));};
            for(int j=t+1;j<=stopAt;j++)for(int k=0;k<=1;k++){
                int r=stopAt-j+1,top=level(k,j);
                int w=top+1+(top>1797?5:0)+5*r;
                for(int c=0;c<=1;c++){
                    int credit=0;
                    for(int e=0;e<=1;e++){
                        int lag=k==e?0:3;
                        if(c&&j<t+7+lag)continue;
                        credit=max(credit,level(e,min(stopAt,j+12-lag))-level(e,j-1));
                    }
                    if(w+credit>=1899)gate[t][age][c][k]=max(gate[t][age][c][k],j-t);
                }
            }
        }
    }
}
inline bool buy(int x,int lo,int hi,int n,const Sky&a){
    if(!n)return false;
    if((x>=lo&&x<=hi)||n>12)return true;
    int dist=max(lo-x,x-hi);
    if(dist<=n*11)return true;
    int v=max<int>(1950,x<lo?max(a.r,a.wr[0]):max(a.l,a.wl[0]));
    if(v>=HI)return true;
    return (dist-11*n)*72000LL<=150LL*n*(2*v+246*(n+1));
}
bool offer(int x,int y,int q,Sky a){
    int c=q!=C&&!(a.kick&15);
    auto& g=gate[day][bAge][c];
    if(buy(x,144,192,g[0],a)||buy(x,232,296,g[1],a))return true;
    int r=stopAt-day,i=a.ext[2],j=indexM(i);
    int n=min<int>(r,a.kick&15);
    int bonus=n?topM(i,j)-topM(i,min(30,j+n)):0;
    if(i&&!bAge&&n)bonus=3*n;
    int v=max({a.i2?a.source:0,(a.jump||a.high||a.half)?a.lease:0,0});
    int upper=max(160*YS+v*YS+1,int(a.u));
    int tick=max(4001,min(5000,(upper*2000+3599)/3600-3998));
    if((1937-y+bonus)*1000+tick*r<1899000)return false;
    if(x<268){
        int leave=r+1-((96-bonus)*1000+tick-1)/tick;
        if(leave<=0||!buy(x,268,332,leave,a))return false;
    }
    return true;
}
void early(int,int,int,Sky){exits++;trans[3]++;}
void purchase(int x,int y,int q,Sky a){
    if(!offer(x,y,q,a)){trans[4]++;return;}
    dst->put(address(x,y,q,a,0),a,parent);trans[2]++;
}
void settle(int x,int y,int q,Sky a){
    if(y>227||x<20)return;
    req(x<=332&&y>=24,"sealed");
    auto &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    if(y>=134&&y<=138){
        if((x>=261&&x<=270&&a.r<=0)||(x>=290&&x<=299&&a.l<=0)){
            a.leg=0;if(!a.i1)return;
        }
    }
    if(x>=261&&x<=270&&y>=75&&y<=133){
        if(a.r<=0)return;
        a.l=cl(a.l,0);
    }
    if(x>=290&&x<=299&&y>=83&&y<=133){
        if(a.l<=0)return;
        a.r=cl(a.r,0);
    }
    if(y<=37){early(x,y,q,a);return;}
    census(0,x);census(1,227-y);
    if(!bAge&&day>=23&&day<=60&&x>=236&&x<=292&&y>=184&&y<=210){
        census(2,x);
        lightB(1);purchase(x,y,q,a);lightB(0);
    }
    if(bAge)census(3,bAge);
    if(x>=268)census(4,227-y);
    if(x>=268&&a.charged)census(5,227-y);
    if(x>=148)census(6,227-y);
    if(x>=236)census(7,227-y);
    if(x>=236)census(8,max(int(a.r),int(a.wr[0])));
    census(9,a.u);
    purchase(x,y,q,a);
}
void emit(int x,int y,int q,Sky a){
    req(x<400&&y>17,"gate");
    settle(x,y,q,a);
}
int down(int v){return v>=0?v/Q:-((-v+Q-1)/Q);}
void land(int x,int f,int q,Sky p,int n,int h){
    auto &a=at(x,f);
    Sky s=p;
    s.choose(h);
    s.zeroY();
    if(n>0){
        // The next pixel was blocked. Only the first opening per sign is eligible.
        for(int k:{0,1})if(int d=a.nudge[h][k]){
            if(s.u<=0||(abs(d)==5&&(s.r<-1||s.l<-1)))continue;

            if((k?s.r:s.l)<-1)continue;
            emit(x+d,f-1,q,s);
        }
        s.attack=s.extra=0;
        if(q==U)q=T;
        if(q==B)q=L;
    }else{
        if(dash(q)&&q!=F){
            for(int k:{0,1})if(a.drop[k]){
                if((k?s.r:s.l)<-1)continue;
                Sky m=s;m.freeX();
                for(int j=1;j<=a.drop[k];j++){
                    int z=x+(k?j:-j);
                    if(at(z,f).in[h])break;
                    if(!at(z,f+1).in[h]&&!lip(z,f))emit(z,f+1,q,m);
                    else emit(z,f,q,m);
                }
            }
        }
        if(s.mark){
            s.r=mul(s.r);s.l=mul(s.l);s.mark=0;s.shortOnly();
            if(q==S)q=R;
        }
        s.attack=s.extra=0;
    }
    s.vy(0);
    emit(x,f,q,s);
}
void vertical(int x,int f,int q,Sky a){
    if(x<14)return;

    int up=a.ay+a.u+1,dn=a.by+a.d+1;
    int lo=-down(dn),hi=down(up);
    int z0=f,z1=f;
    int small=!a.i1;
    while(f-z0<hi&&!at(x,z0-1).in[small])z0--;
    while(f-z1>lo&&!at(x,z1+1).in[small]&&!lip(x,z1))z1++;
    for(int n=max(lo,f-z1);n<=min(hi,f-z0);n++){
        Sky w=a;
        w.ay=cl(up-Q*n,Q);w.by=cl(dn+Q*n,Q);
        w.u=cl(w.u,Q*(n+1)+1);w.d=cl(w.d,Q*(1-n)+1);
        w.u=cl(w.u,Q*n+a.by+1);w.d=cl(w.d,-Q*n+a.ay+1);
        if(n<0)w.u=cl(w.u,0);
        if(n>0)w.d=cl(w.d,0);
        emit(x,f-n,q,w);
    }
    for(int h=small;h<=int(a.leg);h++){
        if(hi>0){
            int i=f;
            while(f-i<hi&&!at(x,i-1).in[h])i--;
            if(f-i<hi)land(x,i,q,a,1,h);
        }
        if(lo<0){
            int i=f;
            while(f-i>lo&&!at(x,i+1).in[h]&&!lip(x,i))i++;
            if(f-i>lo)land(x,i,q,a,-1,h);
        }
    }
}
void swept(int x,int y,int q,Sky a){
    if(x<14)return;
    req(x<400&&y>17,"gate");
    trans[1]++;
    if(min(y,zone)>EV+17+4*(stopAt-day+1))return;
    lastTab.put(address(x,y,q,a,2),a,parent);
}
void side(int x,int y,int q,int s,Sky a){
    a.zeroX();auto&t=at(x,y);
    // A real obstruction can make the returned deposit; exact free steps cannot.
    if(a.leg&&!t.in[1]&&rock(x+s,y,1)&&!rock(x+s,y)&&dash(q)&&a.ground){
        Sky w=a;w.shortOnly();swept(x,y,q,w);
    }
    if(dash(q)&&q!=F&&a.u>=0&&a.d>=0){
        for(int h=0;h<=1;h++)if(a.allows(h)&&!t.in[h]&&rock(x+s,y,h)){
            for(int v:{1,-1})for(int j=1;j<=4;j++){
                int b=y+j*v;
                if(rock(x+s,b,h)||!rock(x+s,b-v,h))continue;
                int i=y;
                while(i!=b&&!at(x,i+v).in[h]&&!(v>0&&lip(x,i)))i+=v;
                Sky w=a;w.zap();w.vy(0);w.choose(h);
                if(i!=b)w.zeroY();
                int xp=at(x+s,i).in[h]?x:x+s;
                swept(xp,i,q,w);
            }
        }
    }
    a.save(s);a.vx(0);a.attack=a.extra=0;
    swept(x,y,q,a);
}
void horizontal(int x,int y,int q,Sky a){

    Meta p=at(x,y);
    if(x<=211){
        for(int h=0;h<2;h++)if(p.edge[h][1]>236&&blocks(1,bPhase,237,y,h))p.edge[h][1]=236;
    }else{
        for(int h=0;h<2;h++)if(p.edge[h][0]<188&&blocks(0,motor,187,y,h))p.edge[h][0]=188;
    }
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    int h0=!a.i1;
    if(x+hi>=400&&p.edge[h0][1]>=400)req(false,"east cap");
    for(int j=max(x+lo,p.edge[h0][0]);j<=min({399,x+hi,p.edge[h0][1]});j++){
        int d=j-x;
        Sky b=a;
        if(j<p.edge[1][0]||j>p.edge[1][1])b.leg=0;
        b.ax=cl(pos-d*Q,Q);b.bx=cl(neg+d*Q,Q);
        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        b.r=cap(cl(b.r,(Q*d+a.bx+5)/10));b.l=cap(cl(b.l,(-Q*d+a.ax+5)/10));
        if(d<0)b.r=cl(b.r,0);
        if(d>0)b.l=cl(b.l,0);
        // Free move, exact sign nonzero even if the interval end
        // rounds to zero. Do not offer opposite big loans for use.
        if((mode&8192)&&d&&!a.refund){
            b.drop(d<0?1:-1);
        }else if((mode&64)&&d&&day>4&&(levelId!=2||j<104||j>136)){
            auto ww=d<0?b.wr:b.wl;
            for(int k=0;k<4;k++)ww[k]=cl(ww[k],abs(d)>6?0:170*XS);
        }
        swept(j,y,q,b);
    }
    for(int k:{0,1}){
        for(int h=h0;h<=int(a.leg);h++){
            int b=p.edge[h][k];
            if(h&&a.i1&&b==p.edge[0][k])continue;
            if(k?b>=x+hi:b<=x+lo)continue;
            if(b<12)continue;
            req(b<400,"east obstacle");
            Sky v=a;
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
thread_local bool graceNow;
void pose(int x,int f,int q,Sky a){
    if(min(f,zone)>EV+17+4*(stopAt-day+1)||at(x,f).in[0])return;
    if(at(x,f).in[1])a.leg=0;
    else if(a.d>0&&!a.ground){
        a.leg=1;
        if(a.u<0&&!graceNow)a.tall();
    }
    if(!a.i1&&!a.leg)return;
    req(x<400&&f>17,"hero");
    firstTab.put(address(x,f,q,a,1),a,parent);
}
void settleSnap(int x,int f,int q,Sky a){
    trans[0]++;
    pose(x,f,q,a);
    if((q==F||a.extra||q==R)&&!a.ground&&at(x,f).snap){
        for(int h=0;h<=int(!at(x,f).in[1]);h++)if(a.allows(h)){
            int y=f;
            while(y<f+3&&!at(x,y+1).in[h]&&!lip(x,y))y++;
            Sky b=a;b.choose(h);
            if(y!=f+3)b.zeroY();
            pose(x,y,q,b);
        }
    }
}

void prepare(int x,int f,int q,Sky a){
    if(q!=C)a.kick&=15;

    if(a.ground||a.u<0||!overlay(x,f,1)){
        settleSnap(x,f,q,a);return;
    }
    // If climbing up is not certain, explicitly allow a frame without drift.
    if(q==C)settleSnap(x,f,q,a);
    for(int h=0;h<=1;h++)if(a.allows(h)){
        Sky m=a;m.choose(h);
        if(!overlay(x,f,h)){
            settleSnap(x,f,q,m);continue;
        }
        if(a.d>0){
            Sky r=m;r.u=min(int(a.u),0);settleSnap(x,f,q,r);
        }
        m.d=min(0,int(a.d));
        for(int rise:{0,1}){
            int up=m.ay+2401-Q*rise,dn=m.by-2399+Q*rise;
            if(up<0||dn<0)continue;
            Sky s=m;s.ay=cl(up,Q);s.by=cl(dn,Q);
            if(rise&&rock(x,f-1,h)){
                s.zeroY();settleSnap(x,f,q,s);
            }else settleSnap(x,f-rise,q,s);
        }
    }
}

// Unknown directional input is an interval; chronology and surface predicates
// are applied before joining alternatives.
int friction(int v,bool floor){
    return floor?xslope[HI+v].floor:xslope[HI+v].air;
}
void after(int x,int y,Sky p,int i,bool fromGrip=false){
    p.attack=p.extra=p.grace=0;p.refund=fromGrip?12:0;p.nojump();
    if(i==0){p.jump=11;p.vy(105*YS);}
    if(i==1){p.half=11;p.vy(3150);p.tall();}
    if(i==2){p.high=14;p.vy(160*YS);p.tall();}
    impulse(p,i==1);
    prepare(x,y,N,p);
}
void airborne(int x,int y,Sky p){
    // Include the largest possible old lift in an active variable jump.
    Sky b=p;b.nojump();
    if(!b.ground){
        // Approach, including weak gravity on a held apex and optional wall slide.
        const auto&m=at(x,y);
        const int v=m.can1[0]||m.can1[1]?20:160;
        b.u=max(min(-v*YS+1,int(p.u)+901),int(p.u)-899);
        if(p.u>=-2401&&p.d>=-2401)b.u=max(int(b.u),min(2401,int(p.u))-449);
        b.d=min(240*YS,int(p.d)+901);
    }
    if(p.jump||p.high||p.half){
        for(int n:{105*YS,160*YS,3150}){
            int count=n==105*YS?p.jump:n==160*YS?p.high:p.half;
            if(!count)continue;
            Sky c=b;c.lease=p.lease;c.u=max(int(b.u),n+(n==3150?30:60)*p.lease+int(p.lease>0));c.d=min(int(b.d),-n);
            (n==105*YS?c.jump:n==160*YS?c.high:c.half)=count-1;
            prepare(x,y,N,c);
        }
    }
    prepare(x,y,N,b);
}
void groundedClimb(int x,int y,Sky v){
    Sky s=v;s.vx(0);s.zap();s.ageJump();
    unsigned age=s.kick>>4;
    bool locked=age&&age<=5;
    s.kick=(s.kick&15)|((age?min(age+1,6u):0u)<<4);
    s.u=locked?0:45*YS+2;s.d=80*YS+1;
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    Sky leave=s;impulse(leave,false,false);prepare(x,y,N,leave);
    if(locked)return;
    int who=x>211;auto p=route[who][indexM(who)];
    // Non-car hops overwrite an older pointer.
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;
    s.kick=0;s.ext[2]=0;
    prepare(x,y,N,s);
    if(indexM(who)<30&&y<=p.y+8&&(atCar(x-1,y,1)||atCar(x+1,y,1))){
        s.vx(0);s.kick=12;s.ext[2]=who;
        prepare(x,y,N,s);
    }
}
void normal(int x,int y,Sky a,int q,bool grace){
    auto &cell=at(x,y);
    if(a.charged&&a.clk==12){
        Sky w=a;w.attack=0;w.extra=18;w.clk=w.charged=w.refund=w.hop=w.mark=0;
        w.ageJump();w.either();
        w.vy(0);w.zap();if(boostX(w))w.r=cap(int(w.r)+boostX(w)+1);prepare(x,y,F,w);
    }
    // Release and climb. If Climb has lost its wall then a no-grab jump
    // can still fire; a full rider cannot accelerate in this chamber.
    if(q==C){
        groundedClimb(x,y,a);
        a.fresh(130*XS);a.zap();a.leg=1;
        allowLift(x,y,a);after(x,y,a,0,true);
        return;
    }
    if(a.d>=0&&a.leg){
        for(int i=0;i<=2;i++){
            if(rock(x,y-i,1))break;
            for(int k:{0,1}){
                int d=k?1:-1;
                if(!rock(x+d*2,y-i,1))continue;
                int pos=x;while(pos!=x+2*d&&!rock(pos+d,y-i,1))pos+=d;
                if(rock(pos,y-i,1))continue;
                Sky w=a;w.vx(0);w.u=0;w.d=min(48*YS+1,(a.d+4)/5+int(a.d>0));
                w.tall();w.ageJump();w.zap();w.refund=w.hop=0;

                w.kick=(w.kick&15)|16;
                prepare(pos,y-i,C,w);
            }
        }
    }
    Sky b=a;
    b.l=friction(a.l,a.ground);b.r=friction(a.r,a.ground);
    if(a.ext[1]&&!a.ground){b.l=xslope[HI+a.l].quiet;b.r=xslope[HI+a.r].quiet;}
    if(a.ground){
        b.i1=1;
        if(!cell.in[1])b.leg=1;
        else if(a.r>=0&&a.l>=0)b.freeX();
    }else if(a.d>=0&&(cell.can1[0]||cell.can1[1])&&!cell.in[1])b.leg=1;
    airborne(x,y,b);
    if(grace){
        Sky z=b;
        if(!a.ext[1]){z.l=add(b.l,240);z.r=add(b.r,240);}
        after(x,y,z,0);
    }
    if(!cell.in[1]&&!grace)for(int k:{0,1}){
        int sign=k?-1:1;
        bool acc=a.attack&&cell.can5[k];
        bool shortWall=b.i1&&(rock(x-3*sign,y)||(acc&&rock(x-5*sign,y)));
        if(!b.leg&&!shortWall)continue;
        if(acc){
            Sky z=a;z.vx(sign*170*XS);z.zap();
            after(x,y,z,2);
        }
        if(!cell.can3[k]&&!acc)continue;
        Sky z=b;
        z.vx(sign*130*XS);z.tall();allowLift(x,y,z);after(x,y,z,0);
        // A neutral CJ creates a possible refund, but consumes no +40.
        z=b;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=0;z.nojump();
        z.r=xslope[HI+a.r].quiet;z.l=xslope[HI+a.l].quiet;
        z.vy(105*YS);z.jump=11;impulse(z);
        prepare(x,y,N,z);
        if(a.ext[1])continue;
        z=b;z.i1=shortWall;
        if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
        else {z.l=add(z.l,240);z.r=add(z.r,-240);}
        after(x,y,z,0);
    }
    if(a.ground&&cell.in[1]&&a.r>=0&&a.l>=0){
        for(int d:{-1,1}){
            bool clear=false;
            for(int i=1;i<=4;i++)clear|=!rock(x+i*d,y,1);
            if(clear&&!rock(x+d,y)){
                Sky w=a;w.freeX();w.fresh(170*XS);w.either();
                airborne(x+d,y,w);after(x+d,y,w,0);
            }
        }
    }
}
void inDash(int x,int y,Sky a,int q,bool grace){
    auto &t=at(x,y);
    // DashUpdate precedes this tick's coroutine; a request can be
    // cancelled even prior to receiving its first full velocity.
    Sky active=a;
    if(q==F)active.vx(0);
    if(!t.in[1]){
        if((q==F||q==R)&&grace){
            Sky z=active;z.tall();
            for(int s:{1,-1}){
                if(active.leg){z.vx(s*260*XS);after(x,y,z,0);}
                if(active.i1){z.vx(s*325*XS);after(x,y,z,1);}
            }
        }
        for(int k:{0,1}){
            if(grace&&(q==F||q==R))break;
            int sign=k?-1:1;
            if(belted(q)){
                if(t.can5[k]&&(active.leg||rock(x-sign*5,y))){
                    Sky z=a;z.zap();z.vx(sign*170*XS);
                    after(x,y,z,2);
                }
                continue;
            }
            bool shortWall=active.i1&&rock(x-sign*3,y);
            if(!t.can3[k]||(!active.leg&&!shortWall))continue;
            Sky z=active;z.tall();z.vx(sign*130*XS);allowLift(x,y,z);
            after(x,y,z,0);
            z=active;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=0;z.nojump();
            z.vy(105*YS);z.jump=11;impulse(z);
            prepare(x,y,N,z);
            if(a.ext[1])continue;
            z=active;z.i1=shortWall;
            if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
            else {z.l=add(z.l,240);z.r=add(z.r,-240);}
            after(x,y,z,0);
        }
    }
    a.ageJump();
    if(q==F){
        // Direction is freely selectable. No holdable or dream actions.
        Sky z=a;z.vx(0);z.vy(240*YS);z.attack=17;z.extra=0;
        prepare(x,y,U,z);
        z.vy(-240*YS);z.attack=0;prepare(x,y,D,z);
        for(int sign:{1,-1}){
            int mx=sign>0?a.r:a.l;
            auto speed=[&](Sky& h,int upper,int lower){
                if(sign>0){h.r=upper;h.l=-lower;}
                else {h.l=upper;h.r=-lower;}
            };
            Sky v=a;v.extra=v.attack=0;
            speed(v,max(1019,mx),1018);
            v.u=10183;v.d=-10182;prepare(x,y,B,v);
            v.u=-10182;v.d=10183;v.mark=1;
            if(!v.ground)prepare(x,y,S,v);
            v.vy(0);v.mark=0;v.extra=17;
            if(v.ground){
                speed(v,mul(max(1019,mx)),1221);
                Sky g=v;g.shortOnly();prepare(x,y,R,g);
            }
            speed(v,max(1440,mx),1440);
            prepare(x,y,R,v);
        }
        return;
    }
    if(a.clk<11){
        prepare(x,y,q,a);
        return;
    }
    if(belted(q)){a.vx(0);a.vy(120*YS);}
    if(q==B||q==L){
        a.r=679;a.l=-678;a.u=5092;a.d=-5091;
        prepare(x,y,N,a);swap(a.r,a.l);
    }
    if(q==R){
        a.vx(160*XS);a.vy(0);prepare(x,y,N,a);a.vx(-160*XS);
    }
    prepare(x,y,N,a);
}
uint8_t dec(int n){return n?uint8_t(n-1):0;}
// Trigger-dependent push. We over-allow all integer displacements between
// zero and the travel, preserving any possible heat until it times out.
void resolveG(int x,int y,int q,Sky b,bool grace){
    auto &t=at(x,y);
    if(t.in[0])return;
    if(t.in[1])b.leg=0;
    if(!b.leg&&!b.i1)return;
    for(int s:{-1,1}){
        int16_t& val=s==1?b.r:b.l;
        int16_t *w=s==1?b.wr:b.wl;
        if(val<0){b.drop(s);continue;}
        if(w[0]&&!rock(x+s,y,!b.i1)){
            val=max(val,w[0]);
            int16_t& opp=s==1?b.l:b.r;
            opp=max<int>(0,opp);
        }
        if(t.can1[s==1]&&(b.leg||rock(x+s,y))){
            for(int k=0;k<3;k++)w[k]=w[k+1];
            w[3]=0;
        }else b.drop(s);
    }
    if(b.hop){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }
    graceNow=grace;
    if(dash(q)){
        int py=boardAt(x);
        if((q==F||q==R)&&y>py&&y<=py+6)inDash(x,py,b,q,grace);
        else inDash(x,y,b,q,grace);
    }else {
        if(q==N&&!b.ground&&b.i2&&b.d>=0)b.u=max<int>(b.u,boostU(b));
        normal(x,y,b,q,grace);
    }
}
void groundedG(int x,int y,int q,Sky b,int dx,int up){
    auto&t=at(x,y);
    if(t.in[0])return;
    if(t.in[1])b.leg=0;
    if(!b.i1&&!b.leg)return;
    if(b.refund&&b.refund!=12&&!(b.kick&15))b.reverse(130*XS);
    b.refund=dec(b.refund);
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);
    b.ext[1]=(b.kick&15)!=0;
    if(!(b.kick&15))dx=up=0;
    if(b.kick&15)--b.kick;
    if(indexM(b.ext[2])==30)b.kick&=240;
    if(!(b.kick&15))b.ext[2]=0;
    for(int gr=0;gr<=1;gr++){
        Sky a=b;
        if(gr){
            if(!t.floor||a.d<0||t.poison)continue;
            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;
            if(b.clk>=7)a.charged=1;
        }else{
            if(t.floor&&a.u<=0)continue;
            a.ground=0;a.grace=dec(b.grace);
        }
        bool grace=gr||b.grace;graceNow=grace;
        if(!dx&&!up){resolveG(x,y,q,a,grace);continue;}
        for(int h=0;h<=1;h++)if(a.allows(h)){
            Sky p=a;p.choose(h);
            int x1=x,y1=y;
            while(x1<x+dx&&!rock(x1+1,y,h))++x1;
            if(x1<x+dx)p.zeroX();
            while(y1>y-up&&!rock(x1,y1-1,h))--y1;
            if(y1>y-up)p.zeroY();
            resolveG(x1,y1,q,p,grace);
        }
        // The calendar and held age are both exact; every represented ride is compulsory.
    }
}
// Cached arrays use the NEW footprint as soon as the body is handed
// to groundedG. The direct push alone temporarily disables that footprint.
inline bool earth(int x,int y,int h){
    int h0=h?11:6;
    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
      for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}

// The displacement tested here is the next one after the recorded
// post-player position. The two actor chambers are disjoint even after
// expanding for the widest wiggle, so a second press cannot be missed.
template<class G> void toss(int k,int id,int x,int y,int h,Sky w,const G& give){
    int p=topM(k,id-1),v=topM(k,id),d=p-v;
    bool push=x>left(k)-4&&x<right(k)+4&&y<=p&&y>v;
    if(!push){
        give(x,y,w);
        if(!(x==left(k)-4||x==right(k)+4)||y<=p||y>=p+16+(h?11:6))return;
    }
    int z=push?v:y-d;
    int j=y;
    while(j>z&&!earth(x,j-1,h))--j;
    warmed(w,k,id);
    if(j==z)give(x,j,w);
    else{
        w.zeroY();
        if(!push)give(x,j,w);
        else{
            w.either();
            for(int u=j+5;u>=z-5;--u)
                for(int i=x-3;i<=x+3;i++)give(i,u,w);
        }
    }
}
void bank(int x,int y,int q,Sky b,int lastAge){
    b.i2=dec(b.i2);if(!b.i2)b.source=0;

    lightB(lastAge?lastAge+1:0);
    int old[2]={clamp(day-9,0,30),agePhase(lastAge)};
    int pin=b.ext[2];
    int credit=topM(pin,old[pin])-topM(pin,indexM(pin));
    int k=x>211,id=indexM(k);
    if(id==old[k]||x<left(k)-4||x>right(k)+4||topM(k,id)==topM(k,old[k])||
          y<=topM(k,id)||y>=topM(k,old[k])+27){
        groundedG(x,y,q,b,0,credit);return;
    }
    req(id==old[k]+1,"phase adjacency");
    for(int h=0;h<2;h++)if(b.allows(h)){
        Sky w=b;w.choose(h);
        toss(k,id,x,y,h,w,[&](int px,int py,Sky a){groundedG(px,py,q,a,0,credit);});
    }
}
// At this date P(0) is still the original footprint for all source words.
struct EntryG {int t,x,y,q;array<unsigned char,48> a;
    Sky packet()const{
        array<uint8_t,64> v{};copy(a.begin(),a.end(),v.begin());
        return bit_cast<Sky>(v);
    }
};
static_assert(sizeof(EntryG)==64);
void drive(){
    daystart();firstTab.wipe();lastTab.wipe();dst->wipe();
    act(*src,firstTab,[](Spot &z){
        auto k=z.id;parent=0;inlet=k>>63;
        bank(X(k),Y(k),phase(k),z.a,when(k));
    });
    act(firstTab,lastTab,[](Spot &z){
        auto k=z.id;parent=0;inlet=k>>63;lightB(when(k));
        horizontal(X(k),Y(k),phase(k),z.a);
    });
    act(lastTab,*dst,[](Spot &z){
        auto k=z.id;parent=0;inlet=k>>63;lightB(when(k));
        vertical(X(k),Y(k),phase(k),z.a);
    });
}
bool outcome(){
    report(*src,firstTab,lastTab,*dst);
    uint64_t cost=0,count=0;
    for(auto &r:laneStat){cost+=r.cleared;count+=r.terminalCount;}
    cout<<"F "<<day<<" "<<cost<<" "<<count<<endl;
    return count||dst->size()==0;
}
int main(int argc,char**argv){
    req(argc==10,"arg");
    firstDay=atoi(argv[4]);int end=atoi(argv[5]);stopAt=atoi(argv[6])-firstDay;
    mode=0;
    int aisle=atoi(argv[8]),batch=atoi(argv[9]);
    req(firstDay<=end&&end<=48&&stopAt<=101&&firstDay>=1,"range");
    req(aisle>=0&&aisle<batch,"batch");
    for(build=0;build<=61;build++){
        motor=bPhase=build%31;
        ifstream f(argv[1]);make_board(f);
    }
    build=-1;lightB(0);
    req(stopAt<=60,"length");allowance();
    ifstream in(argv[3],ios::binary);req(in.good(),"tickets");
    Tank u,v;src=&u;dst=&v;
    EntryG row{};long long input=0,chosen=0,hot=0,selected=0;
    day=0;motor=0;
    while(in.read((char*)&row,sizeof(row))){
        const auto&p=row;
        if(p.t>=firstDay&&p.t<=end){
            chosen++;
            if(int(input%batch)==aisle){
                selected++;
                Sky w=p.packet();
                req(p.y>=176&&p.y<=202&&p.x>=148&&p.x<=188&&!w.kick&&p.q>=0&&p.q<=9,"intake8");
                w.i2=0;w.hop=unsigned(w.hop!=0);
                src->put(address(p.x,p.y,p.q,w,0),w,0);hot++;
            }
        }
        input++;
    }
    req(in.eof()&&!in.gcount(),"tail");
    req(src->size()>0,"empty");
    while(day<stopAt){
        ++day;
        motor=phaseLimit=clamp(day-8,0,30);phaseFloor=phaseLimit;
        drive();
        if(outcome())break;
        swap(src,dst);
    }
    closeBooks();
    cout<<"OK "<<input<<" "<<chosen<<" "<<selected<<" "<<hot<<" "<<probed<<" "<<exits<<endl;
}
