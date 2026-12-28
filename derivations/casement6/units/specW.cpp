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
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=432, H=236, EV=5;
enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};
constexpr bool dash(int q){return q>=F;}
constexpr bool upward(int q){return q==U||q==B;}
constexpr bool belted(int q){return q==U||q==T;}
constexpr bool scuff(int q){return q==T||q==L;}
struct alignas(16) Sky{
    int16_t r,l,u,d,ax,bx,ay,by;
    int16_t wr[4],wl[4];
    uint8_t clk,grace,mark,attack,jump,half,high,refund,hop,ground,charged,leg,kick,extra,i1,i2;
    void vx(int n){r=n;l=-n;}
    void vy(int n){u=n;d=-n;}
    void zap(){for(int i=0;i<4;i++)wr[i]=wl[i]=0;}
    void nojump(){jump=half=high=0;kick&=128;}
    void ageJump(){if(jump)jump--;if(half)half--;if(high)high--;if(kick&127)kick--;}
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
        using I=array<int16_t,48/2>;using U=array<uint8_t,48>;
        auto a=bit_cast<I>(*this),b=bit_cast<I>(p);
        for(unsigned j=0;j!=16;++j)a[j]=max(a[j],b[j]);
        auto x=bit_cast<U>(a),y=bit_cast<U>(p);
        for(unsigned j=32;j!=x.size();++j)x[j]=max(x[j],y[j]);
        *this=bit_cast<Sky>(x);
    }
    bool covers(const Sky &b)const{
        auto v=*this;v.join(b);
        return bit_cast<array<uint64_t,6>>(v)==bit_cast<array<uint64_t,6>>(*this);
    }
};
static_assert(sizeof(Sky)==48&&offsetof(Sky,clk)==32&&offsetof(Sky,wr)==16);
using K=uint64_t;
int mode,stopAt,day;
long long trans[5];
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
int inlet=0;
K address(int x,int y,int q,Sky a,int ph){
    K key=x+(K(y)<<9)+(K(q)<<17)+(K(a.charged)<<21);
    if(dash(q))key+=K(a.clk)<<22;
    else{
        key+=(K(a.u>0?(a.u+899)/900:0)<<22);
        key+=K(bool(a.grace))<<26;
        key+=K(bool(a.high))<<27;
    }
    key|=K(bool(a.mark))<<28;
    if(ph==1)key|=K(bool((a.ground&1)))<<29;
    if(ph==1&&x>=139&&x<=241&&y>=132&&y<=210)key|=K(a.i1)<<54;
    int flags=mode;int channel=max(int(a.r),int(a.wr[0]));

    flags|=256;
    if(x<100){
        if(y<=146)flags|=1+2;
        if(channel>=840){
            flags|=32+8;
            if(channel>=1150)flags|=16+4;
        }
    }else if(x<263){
        flags|=1+2;
        if(y<=122||channel>780)flags|=8+128;
        if(channel>=920){
            flags|=4+32+16;
            key|=K(min(127,(channel-920)/38+1))<<49;
            key|=K(a.r>=a.wr[0])<<57;
            key|=K(bool(a.jump))<<58;
        }
    }else{
        flags|=2;
        if(channel>=965)flags|=32+4;
        if(channel>=1240){
            flags|=16+8;
            key|=K(min(63,(channel-1240)/76+1))<<49;
        }
    }
    if(y<=130&&x>=146&&channel>1320){
        flags|=128+16;
        key|=K(int(a.ay)/901)<<59;
        key|=K(bool(a.grace))<<61;
    }
    if(x>=121&&channel>=900){
        if(x<=187)flags|=4096;
        key|=K(bool(a.attack))<<61;
        key|=K(a.clk==12)<<58;
        key|=K(bool(a.jump||a.half))<<56;
    }
    if((flags&1)||ph==1)key|=K(a.r<0?2:a.l<0?1:0)<<30;
    if(flags&2)key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<32;
    if(flags&4)key|=K(a.d<=0?0:min(7,(a.d-1)/1800+1))<<34;
    if(flags&8)key|=K(bool(a.jump||a.half))<<37;
    if(flags&16)key|=K(min(11,int(a.clk)))<<38;
    if(flags&32)key|=K(min(31,max(0,int(a.r)+149)/150))<<42;
    if(flags&128)key|=K(a.d>=0&&a.u>0)<<47;
    if(flags&256)key|=K(bool(a.attack))<<48;
    if(flags&512)key|=K(min(6,(a.clk+1)/2))<<49;
    if(flags&1024)key|=K(bool(a.refund))<<52;
    if(flags&2048)key|=K((a.r>=0&&a.wr[0]>0)+(a.l>=0&&a.wl[0]>0)*2)<<53;
    if(flags&4096)key|=K(a.i1+2*a.leg)<<55;
    if(day<=6||ph)key|=K(inlet)<<63;
    key|=K(a.kick>=128)<<62;

    if(x>=262){
        K k=a.clk;
        k=k*3+(a.u<=0)+(a.d>=0);
        k=k*4+bool(a.wr[0])+2*bool(a.wl[0]);
        k=k*3+(a.r<0)+2*(a.l<0);
        k=k*3+(a.leg+2*a.i1-1);
        k=k*21+clamp(1+(a.d-600)/720,0,20);
        k=k*31+clamp(1+(a.r-600)/62,0,30);
        k=k*4+((a.ground>>1)/5);
        k=k*4+a.ay/901;
        k=k*3+bool(a.jump)+2*bool(a.half);
        k=k*4+a.ax/901;
        key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|(K(uint32_t(k^(k>>21)))<<30);
    }
    if(x>=92&&x<262&&y<=129){
        K k=a.clk;
        k=k*4+bool(a.wr[0])+2*bool(a.wl[0]);
        k=k*3+(a.r<0)+2*(a.l<0);
        k=k*3+(a.d>=0)+(a.u<=0);
        k=k*12+clamp((int(a.d)+900)/1350,0,11);
        k=k*3+bool(a.half)+2*bool(a.jump);
        k=k*2+bool(a.attack);
        k=k*42+clamp((a.r-620)/42,0,41);
        k=k*4+a.ax/901;
        k=k*4+a.ay/901;
        k=k*2+bool(a.high);
        key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|(K(uint32_t(k^(k>>21)))<<30);
    }
    key&=~(K(7)<<59);
    key|=K(a.grace)<<59;
    key&=~(K(3)<<56);
    key|=K(a.refund>>4)<<56;
    if(x>=95){
        int v=max(int(a.wr[0]),int(a.r));
        bool hot=v>=1540;
        K k=hot;
        k=k*1024+clamp((v-780)/(hot?12:96)+1,0,1023);
        k=k*4+(a.r<0)+2*(a.l<0);
        k=k*4+bool(a.wl[0])+2*bool(a.wr[0]);
        k=k*3+(a.d>=0)+(a.u<=0);
        k=k*3+bool(a.jump)+2*bool(a.half);
        if(hot){
            k=k*69+clamp((int(a.d)+9600)/720,0,68);
            if(a.d>0)k=k*5+(a.ground>>1)/4;
            k=k*3+a.ay/1201;
            k=k*3+a.ax/1201;
            if(a.wr[0])k=k*4+(a.wr[3]?3:a.wr[2]?2:a.wr[1]?1:0);
        }else k=k*12+clamp((int(a.d)+1200)/1200,0,11);
        k=k*4+a.i1+2*a.leg;
        k=k*13+a.clk;
        k*=0x9e3779b97f4a7c15ULL;
        key=(key&(((K(1)<<30)-1)|(~K(0)<<56)))|((k>>38)<<30);
    }
    if(day<=69&&x<95&&y<=131){
        const int h=16;
        int v=max(int(a.r),int(a.wr[0]));
        K k=clamp((v-990)/((v>=1520)?h:75)+1,0,1023);
        k=k*4+bool(a.wr[0])+2*bool(a.wl[0]);
        k=k*4+(a.r<0)+2*(a.l<0);
        k=k*13+a.clk;
        k=k*3+(a.d>=0)+(a.u<=0);
        k=k*3+bool(a.jump)+2*bool(a.half);
        k=k*4+a.i1+2*a.leg;
        k=k*2+bool(a.attack);
        if(v>1470){
            k=k*4+a.ay/901;
            k=k*3+a.ax/1201;
            k=k*4+(a.wr[3]?3:a.wr[2]?2:a.wr[1]?1:0);
        }
        k*=0x9e3779b97f4a7c15ULL;
        key=(key&(((K(1)<<30)-1)|(~K(0)<<56)))|((k>>38)<<30);
    }
    return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
constexpr int floorSize=1<<24; // x 9, y 8, observed movement tag 7
unsigned stamp(int x,int y,int q,Sky a){
    req(q<=L&&x>=4&&x<=413&&y>=6&&y<=227,"stamp fields");
    if(q==F)req(a.clk==0,"initial charge");
    if(q>F)req(a.clk>=1&&a.clk<=10,"clock");
    int k=q<=F?q:3+(q-U)*10+a.clk-1;
    if(q<=C&&a.mark)k+=73;
    return x+(y<<9)+(k<<17);
}
vector<unsigned> liveMask;
bool permitted(int x,int y,int q,Sky a){
    return liveMask.empty()||liveMask[stamp(x,y,q,a)]==unsigned(day);
}
ofstream storeLens;ifstream readLens;
void selectDay(){
    if(liveMask.empty())return;
    unsigned n;readLens.read((char*)&n,4);
    req(n<8000000&&readLens.good(),"field");
    vector<unsigned> k(n);readLens.read((char*)k.data(),4*n);
    req(readLens.good(),"mask");
    for(unsigned u:k)liveMask.at(u)=day;
}
ifstream net;
vector<uint8_t> support;
vector<uint8_t> bid;
uint64_t paid=0,absent=0;
uint64_t probed=0,redEdges=0,infected=0,claimed=0,exits=0;
void masks(){
    selectDay();
    if(support.empty()||day<=43)return;
    uint32_t n=0;
    net.read((char*)&n,4);
    req(n<8000000&&net.good(),"missing table");
    vector<uint32_t> v(n);net.read((char*)v.data(),4*n);req(net.good(),"truncated cut");
    for(auto z:v){
        auto j=z&0xffffff, value=z>>24;
        req(value>=unsigned(day)&&value<=unsigned(stopAt),"due");
        bid[j]=value;
        req(j<support.size()&&support[j]!=day,"stamp repeated");
        support[j]=day;
    }
    claimed+=n;
}
void tally(unsigned red){
    req(red>=1&&red<=unsigned(stopAt+1),"indicator");
    probed++;
    redEdges+=red;
}
struct Spot{K id;uint32_t prev;int score;Sky a;};
static_assert(sizeof(Spot)==64);
struct Tank{
    vector<Spot> z;
    vector<uint32_t> order;
    vector<uint32_t> head;
    int mask=0;
    Tank(){init(1<<13);}
    static uint64_t mix(K x){
        x^=x>>33;x*=0xff51afd7ed558ccdULL;
        x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;return x^(x>>33);
    }
    void init(int n){
        req(n<=1<<26,"storage bound");
        head.assign(n,0);mask=n-1;order.clear();
        for(size_t j=0;j<z.size();j++){
            int i=mix(z[j].id)&mask;
            while(head[i])i=(i+1)&mask;
            head[i]=j+1;order.push_back(i);
        }
    }
    void wipe(){
        if(order.size()*24>head.size())fill(head.begin(),head.end(),0);
        else for(unsigned i:order)head[i]=0;
        order.clear();z.clear();
    }
    void put(K key,const Sky &a,unsigned prev){
        req(a.r>=-HI&&a.l>=-HI&&a.r<=HI&&a.l<=HI&&a.u>=-14400&&a.u<=14400&&a.d<=14400&&a.d>=-14400,"enclosure width");
        req(a.ax>=0&&a.bx>=0&&a.ay>=0&&a.by>=0&&a.ax<=Q&&a.bx<=Q&&a.ay<=Q&&a.by<=Q,"credit");
        req(a.i1+a.leg>0,"posture");
        if(z.size()*3>head.size()*2)init(head.size()*2);
        int i=mix(key)&mask;
        for(;head[i];i=(i+1)&mask){
            auto &b=z[head[i]-1];
            if(b.id==key){
                req(b.a.grace==a.grace&&a.grace<=5,"grace");
                req((b.a.refund>>4)==(a.refund>>4)&&a.refund%16<=12,"sign");
                req(b.a.mark==a.mark&&(!dash(phase(key))||b.a.clk==a.clk),"projection");
                b.prev=max(prev,b.prev);b.a.join(a);tally(prev);return;
            }
        }
        tally(prev);
        z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});
        head[i]=z.size();order.push_back(i);
    }
};

constexpr int levelId=6,exitWest=0,zone=0;
inline int boardAt(int x,int y){
   if(x>=357&&x<=387)return 112;
   if(x>=21&&x<=51)return 200;
   if(x>=277&&x<=315)return 120;
   if(x>=229&&x<=251&&y<=154)return 128;
   if(x>=221&&x<=267)return 168;
   return 310;
}
inline bool lip(int x,int y){return boardAt(x,y)==y;}
inline bool overlay(int x,int y,int tall){int py=boardAt(x,y);return y>py&&y<py+5+(tall?11:6);}
inline bool bouncing(int,int){return false;}
struct Meta{
    bool in[2],floor,poison,can1[2],can3[2],can5[2];
    int snap,edge[2][2],side[2][2],nudge[2][2],drop[2];
    bool leap[2];
};
Meta rooms[2][H+4][W];
bool blank;
inline void use(Sky a){blank=a.kick>=128;}
bool solid[35][62];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
inline Meta &at(int x,int y){return rooms[blank][y][x];}
bool rock(int x,int y,int h=0){
    int h0=h?11:6;
    if(!blank&&x>260&&x<284&&y>144&&y-h0<168)return true;
    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
        for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}
void make_board(ifstream &f){
    xcurve();
    int n;f>>n;spikes.resize(n);
    for(auto &p:spikes)f>>p.x>>p.y>>p.w>>p.h;
    for(auto &r:solid){string s;f>>s;req(s.size()==62,"row");for(int i=0;i<62;i++)r[i]=s[i]=='1';}
    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        blank=b;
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
                        a.can5[k]=true;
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
                    for(int i=1;i<=4;i++)if(!rock(x+i*d,y+1)&&!lip(x+i*d,y)){a.drop[k]=i;break;}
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
unsigned parent;int victory=-1;K finalKey;Sky finalA;
bool history=false;
vector<vector<uint64_t>> story;
int gauge[10];
void terminal(){
    tally(parent);exits++;
    if(!parent||parent>unsigned(day)){
        cerr<<"failed clearance "<<day<<' '<<parent<<' '<<exits<<'\n';
        exit(5);
    }
}
void early(int x,int y,int q,Sky a){
    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}

void census(int key,int x){gauge[key]=max(gauge[key],x);}
void settle(int x,int y,int q,Sky a){
    if(inlet){
        if(y>=117||x<317||x>=413){early(x,y,q,a);return;}
        if(y<20){if(stopAt-day>=18)early(x,y,q,a);return;}
        if(x<340){
            x=340;a.freeX();a.r=max(int(a.r),0);a.l=max(int(a.l),0);
        }
    }else if(x>=333){
        // Side exit is tested before the top clamp. If too high, let
        // the old room continue after hitting its right boundary.
        if(day<=6||x>=353||y>112){early(x,y,q,a);return;}
        if(y<43){
            Sky b=a;b.r=max(int(a.r),0);b.l=max(int(a.l),0);b.freeX();
            settle(332,y,q,b);
            if(y<38)return;
        }
        // Hand-off. A possible tab order can round both ways; allow both.
        x=max(340,x);a.zeroX();a.zeroY();a.charged=1;a.grace=0;
        a.r=cap(a.r+3);a.l=cap(a.l+3);
        a.d=cl(14400,a.d+30);a.u=cl(14400,a.u+30);
    }
    if(y>=228||x<20)return;
    req(y>=6,"vertical margin");
    if(x<28&&y>212)return;
    if(x>=149&&x<=171&&y>=99&&y<=(a.leg?122:117))a.charged=1;
    if(y<19){
        auto stopped=[&](int f,int h){
            Sky w=a;w.choose(h);w.vy(0);
            settle(x,f,q==U?T:q==B?L:q,w);
        };
        if(a.leg)stopped(19,1);
        if(!a.i1)return;
        a.shortOnly();
        if(y<14){stopped(14,0);return;}
    }
    Meta &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    K key=address(x,y,q,a,0);
    if(false){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }
    int n=stopAt-day;
    if(x>=340){
        if(n<=18&&y+5*n<117)return;
    }else if(n<=18){
        int u=max(325*XS,int(a.r));
        for(auto z:a.wr)u=max(u,int(z));
        int k=n<=12?148:179;
        if(u<HI&&(333-x-6*n)*72000LL>1LL*k*n*(2*u+246*(n+1)))return;
    }
    if(!permitted(x,y,q,a))return;
    census(0,x);
    if(x>=93)census(1,x);
    if(x>=164)census(2,x);
    if(x>=246)census(3,x);
    if(x>=300)census(4,x);
    if(x>=340){
        census(5,y);census(6,x);census(7,a.d);census(8,a.r);
        if(x>=384)census(9,y);
    }
    trans[2]++;
    dst->put(key,a,parent);
}
// Maximal integer step from each one-sided interval, credits already enclose 1/2.
void emit(int x,int y,int q,Sky a){
    if(bouncing(x,y)&&a.d>=0){
        // Optional when testing by the larger collision body.  On a real
        // spring, Speed.X is 0, but unspent dash markers and retention
        // can survive.  Do not propagate a dash label after SuperBounce.
        Sky b=a;b.vx(0);b.vy(185*YS);b.nojump();b.kick=11;
        b.grace=b.attack=b.extra=b.i2=b.refund=0;b.charged=1;b.freeY();b.either();
        for(int t=137;t<=139;t++)settle(x,t,N,b);
    }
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
            if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;
            if((k?s.r:s.l)<-1)continue;
            emit(x+d,f-1,q,s);
        }
        s.attack=s.extra=s.i2=0;
        // Corrected ceilings returned by emit() already; only the
        // ordinary failed ceiling branch is subject to this cancellation.
        if(s.jump<9)s.jump=0;
        if(s.high<9)s.high=0;
        if(s.half<9)s.half=0;
        if((s.kick&127)<9)s.kick&=128;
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
        s.attack=s.extra=s.i2=0;
    }
    s.vy(0);
    emit(x,f,q,s);
}
void vertical(int x,int f,int q,Sky a){
    use(a);
    int up=a.ay+a.u+1,dn=a.by+a.d+1;
    int lo=-down(dn),hi=down(up);
    if(a.d<=0)lo=max(lo,0);
    if(a.u<=0)hi=min(hi,0);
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
    trans[1]++;
    if((inlet?(x>=413||x<323):x>=349)){early(x,y,q,a);return;}
    if(x<14)return;
    lastTab.put(address(x,y,q,a,2),a,parent);
}
void side(int x,int y,int q,int s,Sky a){
    a.zeroX();auto&t=at(x,y);
    if(!blank&&((x==260&&s==1)||(x==284&&s==-1))&&y>144&&y<=178){
        Sky b=a;b.vx(-s*120*XS);b.vy(120*YS);b.nojump();
        b.attack=b.i2=b.extra=b.refund=0;b.kick=128+9;
        swept(x,y,N,b);
    }
    // A real obstruction can make the returned deposit; exact free steps cannot.
    if(a.leg&&!t.in[1]&&rock(x+s,y,1)&&!rock(x+s,y)&&dash(q)&&(a.ground&1)){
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
    a.save(s);a.vx(0);a.attack=a.extra=a.i2=0;
    swept(x,y,q,a);
}
void horizontal(int x,int y,int q,Sky a){
    use(a);
    auto& p=at(x,y);
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    if(a.l<=0)lo=max(lo,0);
    if(a.r<=0)hi=min(hi,0);
    int h0=!a.i1;
    int limit=inlet?413:349;
    if(x+hi>=limit&&p.edge[h0][1]>=limit)early(limit,y,q,a);
    if(inlet&&x+lo<323&&p.edge[h0][0]<323)early(322,y,q,a);
    for(int j=max(x+lo,p.edge[h0][0]);j<=min({limit-1,x+hi,p.edge[h0][1]});j++){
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
            if(b>=limit||(inlet&&b<323)){early(b,y,q,a);continue;}
            Sky v=a;
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
bool mightHaveGrace;
void pose(int x,int f,int q,Sky a){
    if(min(f,zone)>EV+1+4*(stopAt-day+1)||at(x,f).in[0])return;
    if(at(x,f).in[1])a.leg=0;
    else if(a.d>0&&!(a.ground&1)){
        if(!mightHaveGrace&&a.i1){
            Sky b=a;b.tall();
            firstTab.put(address(x,f,q,b,1),b,parent);
            if(a.u<0)return;
            a.d=0;
        }
        a.leg=1;
    }
    if(!a.i1&&!a.leg)return;
    firstTab.put(address(x,f,q,a,1),a,parent);
}
void settleSnap(int x,int f,int q,Sky a){
    if((inlet?(x>=413||x<323):x>=349)){early(x,f,q,a);return;}
    trans[0]++;
    // On the way from the shelf to the first tower there is
    // no reachable LedgeBlocker where F would snap to the solid.
    if(q==F&&x>=20&&x<=67&&f>=118&&f<=120&&!(a.ground&1)){
        req(rock(x,f+3)&&at(x,f).snap,"shelf");
    }else pose(x,f,q,a);
    if((q==F||a.extra||q==R)&&!(a.ground&1)&&at(x,f).snap){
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
    if((a.ground&1)||a.u<0||!overlay(x,f,1)){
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
    p.attack=p.extra=p.i2=p.grace=0;p.refund=fromGrip?12:0;p.nojump();
    if(i==0){p.jump=11;p.vy(105*YS);}
    if(i==1){p.half=11;p.vy(3150);p.tall();}
    if(i==2){p.high=14;p.vy(160*YS);p.tall();}
    prepare(x,y,N,p);
}
void airborne(int x,int y,Sky p){
    // This room has no wind, water, or vertical LiftBoost.
    Sky b=p;b.nojump();
    if(!(b.ground&1)){
        // Approach, including weak gravity on a held apex and optional wall slide.
        auto &face=at(x,y);
        bool canSlide=face.in[1]||face.can1[0]||face.can1[1];
        b.u=max(min(-(canSlide?20:160)*YS+1,int(p.u)+901),int(p.u)-899);
        if(p.u>=-2401&&p.d>=-2401)b.u=max(int(b.u),min(2401,int(p.u))-449);
        // Even if p.d is ABOVE today's target, Approach need not clamp!
        // The least guaranteed brake then is 899, since the speed is high.
        int target=160*YS+300*(p.ground>>1)+1;
        b.d=min({240*YS,int(p.d)+901,max(int(p.d)-899,target)});
    }
    if(p.jump||p.high||p.half||(p.kick&127)){
        for(int n:{105*YS,160*YS,3150,120*YS}){
            int count=n==105*YS?p.jump:n==160*YS?p.high:n==3150?p.half:(p.kick&127);
            if(!count)continue;
            Sky c=b;c.u=max(int(b.u),n);c.d=min(int(b.d),-n);
            (n==105*YS?c.jump:n==160*YS?c.high:n==3150?c.half:c.kick)=count-1;
            c.kick|=p.kick&128;
            prepare(x,y,N,c);
        }
    }
    prepare(x,y,N,b);
}
void groundedClimb(int x,int y,Sky v){
    Sky s=v;s.vx(0);s.zap();s.ageJump();
    s.u=45*YS+2;s.d=80*YS+1;
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    prepare(x,y,N,s);
    // A hop does not erase a stronger previous vertical lease.
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;
    prepare(x,y,N,s);
}
void normal(int x,int y,Sky a,int q,bool grace){
    auto &cell=at(x,y);
    if(a.charged&&a.clk==12){
        Sky w=a;w.attack=w.i2=0;w.extra=18;w.clk=w.charged=w.refund=w.hop=w.mark=0;
        w.ageJump();w.either();
        w.vy(0);w.zap();prepare(x,y,F,w);
    }
    // Release and climb. If Climb has lost its wall then a no-grab jump
    // can still fire; a full rider cannot accelerate in this chamber.
    if(q==C){
        groundedClimb(x,y,a);
        a.fresh(130*XS);a.zap();a.leg=1;
        after(x,y,a,0,true);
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
                prepare(pos,y-i,C,w);
            }
        }
    }
    Sky b=a;
    b.l=friction(a.l,(a.ground&1));b.r=friction(a.r,(a.ground&1));
    if((a.ground&1)){
        b.i1=1;
        if(!cell.in[1])b.leg=1;
        else if(a.r>=0&&a.l>=0)b.freeX();
    }else if(a.d>=0&&(cell.can1[0]||cell.can1[1])&&!cell.in[1])b.leg=1;
    airborne(x,y,b);
    if(grace){
        Sky z=b;
        z.l=add(b.l,240);z.r=add(b.r,240);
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
        z.vx(sign*130*XS);z.tall();after(x,y,z,0);
        // A neutral CJ creates a possible refund, but consumes no +40.
        z=b;z.i1=shortWall;z.refund=12+(k?16:32);z.grace=z.attack=z.extra=z.i2=0;z.nojump();
        z.r=xslope[HI+a.r].quiet;z.l=xslope[HI+a.l].quiet;
        z.vy(105*YS);z.jump=11;
        prepare(x,y,N,z);
        z=b;z.i1=shortWall;
        if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
        else {z.l=add(z.l,240);z.r=add(z.r,-240);}
        after(x,y,z,0);
    }
    if((a.ground&1)&&cell.in[1]&&a.r>=0&&a.l>=0){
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
            int sign=k?-1:1;
            if(grace&&(q==F||q==R))break;
            if(belted(q)){
                if(t.can5[k]&&(active.leg||rock(x-sign*5,y))){
                    Sky z=a;z.zap();z.vx(sign*170*XS);
                    after(x,y,z,2);
                }
                continue;
            }
            bool shortWall=active.i1&&rock(x-sign*3,y);
            if(!t.can3[k]||(!active.leg&&!shortWall))continue;
            Sky z=active;z.tall();z.vx(sign*130*XS);
            after(x,y,z,0);
            z=active;z.i1=shortWall;z.refund=12+(k?16:32);z.grace=z.attack=z.extra=z.i2=0;z.nojump();
            z.vy(105*YS);z.jump=11;
            prepare(x,y,N,z);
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
        z.vy(-240*YS);z.attack=0;z.i2=17;prepare(x,y,D,z);
        for(int sign:{1,-1}){
            int mx=sign>0?a.r:a.l;
            int lower=max(0,-int(sign>0?a.l:a.r));
            auto speed=[&](Sky& h,int upper,int lower){
                if(sign>0){h.r=upper;h.l=-lower;}
                else {h.l=upper;h.r=-lower;}
            };
            Sky v=a;v.extra=v.attack=0;v.i2=17;
            speed(v,max(1019,mx),max(1018,lower));
            v.u=10183;v.d=-10182;prepare(x,y,B,v);
            v.u=-10182;v.d=10183;v.mark=1;
            if(!(v.ground&1))prepare(x,y,S,v);
            v.vy(0);v.mark=v.i2=0;v.extra=17;
            if((v.ground&1)){
                speed(v,mul(max(1019,mx)),max(1221,-mul(-lower)));
                Sky g=v;g.shortOnly();prepare(x,y,R,g);
            }
            speed(v,max(1440,mx),max(1440,lower));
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
void turnCA(int,int,int,Sky);
void bank(int x,int y,int q,Sky b){
    int f=int(b.ground)>>1;
    if(q!=N)f=0;
    else if(b.d>=160*YS)f=min(16,f+1);
    else f=max(0,f-1);
    b.ground=f<<1;
    use(b);
    if(b.refund){
        Sky m=b;m.refund=0;
        if(b.refund<16)m.fresh(130*XS);
        else m.vx((b.refund<32?-130:130)*XS);
        turnCA(x,y,q,m);
        b.refund=(b.refund&15)==1?0:b.refund-1;
    }
    turnCA(x,y,q,b);
}
void turnCA(int x,int y,int q,Sky b){
    auto &t=at(x,y);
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
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);b.i2=dec(b.i2);
    for(int gr=0;gr<=1;gr++){
        Sky a=b;
        if(gr){
            if(!t.floor||a.d<0||t.poison)continue;
            a.u=min<int>(a.u,0);a.ground|=1;a.grace=5;
            if(!t.poison&&b.clk>=6)a.charged=1;
        }else{
            if(t.floor&&a.u<=0)continue;
            a.ground&=254;a.grace=dec(b.grace);
        }
        bool grace=gr||b.grace;mightHaveGrace=grace;
        if(dash(q)){
            // DashUpdate aligns BEFORE checking super/wall taps or changing angle.
            int py=boardAt(x,y);
            if((q==F||q==R)&&y>py&&y<=py+6){
                inDash(x,py,a,q,grace);
            }else inDash(x,y,a,q,grace);
        }else normal(x,y,a,q,grace);
    }
}

void drive(){
    fill(begin(gauge),end(gauge),0);
    firstTab.wipe();lastTab.wipe();dst->wipe();
    masks();
    for(size_t i=src->z.size();i-- >0;){
        auto &z=src->z[i];K k=z.id;
        parent=z.prev;
        if(day>43){
            unsigned slot=stamp(X(k),Y(k),phase(k),z.a);
            bool seen=support.at(slot)==day;
            absent+=!seen; paid++;
            parent=max(parent,seen?unsigned(bid[slot]):unsigned(stopAt+1));
        }
        infected+=parent;inlet=k>>63;inlet=X(k)>=340;bank(X(k),Y(k),phase(k),z.a);
    }
    for(size_t i=firstTab.z.size();i-- >0;){auto &z=firstTab.z[i];
        K k=z.id;parent=z.prev;inlet=k>>63;
        horizontal(X(k),Y(k),phase(k),z.a);
    }
    for(size_t i=lastTab.z.size();i-- >0;){auto &z=lastTab.z[i];
        K k=z.id;parent=z.prev;inlet=k>>63;
        vertical(X(k),Y(k),phase(k),z.a);
    }
}
constexpr char entryType='W';
void launch(){

    for(int x=28;x<=44;x++)for(int y=207;y<=207;y++){
        Sky a{};a.ground=32;a.either();a.charged=1;a.zeroX();a.zeroY();a.vy(105*YS);a.jump=11;
        if(entryType!='W'){
            auto c=a;c.attack=18;inlet=0;
            src->put(address(x,y,N,c,0),c,0);
        }
        if(entryType!='A'){
            a.refund=12;a.hop=1;a.extra=18;a.i2=18;inlet=1;
            for(int j=0;j<4;j++){
                if(x>=41)a.wr[j]=30000;
                if(x<=31)a.wl[j]=30000;
            }
            for(int h:{0,1}){
                a.mark=h;src->put(address(x,y,N,a,0),a,0);
            }
        }
    }
}
#ifndef PROFILE
int main(int argc,char **argv){
    req(argc>=4,"arg");ifstream f(argv[1]);make_board(f);
    stopAt=atoi(argv[2]);mode=atoi(argv[3]);history=argc>4&&atoi(argv[4]);
    req(stopAt>1&&stopAt<=200,"time");
    req(argc==11,"staging");Tank u,v;src=&u;dst=&v;
    req(atoi(argv[7])>1,"boundary");
    if(argc>5&&string(argv[5])!="-"){
        net.open(argv[5],ios::binary);req(net.good(),"support file");support.resize(floorSize);
    }
    if(argc>6&&string(argv[6])!="-"){
        readLens.open(argv[6],ios::binary);req(readLens.good(),"input lens");
        liveMask.resize(floorSize);
    }
    int open=atoi(argv[7]),close=atoi(argv[8]);
    req(open>=1&&open<=close&&close<=stopAt,"span");
    static_assert(sizeof(Spot)==64 && has_unique_object_representations_v<Spot>);
    if(open!=1){
        ifstream restore(argv[9],ios::binary);
        uint32_t start[2];restore.read((char*)start,8);
        req(restore.good()&&start[0]+1==unsigned(open)&&start[1]<32000000,"intake");
        src->wipe();src->z.resize(start[1]);
        restore.read((char*)src->z.data(),sizeof(Spot)*start[1]);req(restore.good()&&restore.peek()==EOF,"checkpoint");
    }
    req(open==43&&close==stopAt&&!support.empty(),"period");
    bid.resize(floorSize);
    for(auto &z:src->z){
        int j=net.get();
        req(z.prev==0&&j>=open&&j<=stopAt+1,"payment");
        z.prev=j;
    }
    for(day=1;day<open;day++)masks();
    claimed=0;
    for(day=open;day<=close;day++){
        req(!history,"no history");
        drive();
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size()<<' ';
        for(auto j:gauge)cout<<j<<' ';
        for(auto j:trans)cout<<j<<' ';
        cout<<endl;
        swap(src,dst);
    }
    if(close!=stopAt){
        ofstream f(argv[10],ios::binary);
        uint32_t dest[2]={unsigned(close),unsigned(src->z.size())};
        f.write((char*)dest,8);f.write((char*)src->z.data(),sizeof(Spot)*dest[1]);f.close();
        req(f.good(),"checkpoint write");
    }
    if(close==stopAt&&!support.empty()){
        req(net.peek()==EOF,"support end");
    }
    cout<<"Price "<<paid<<" absent "<<absent<<endl;
    cout<<"Cleared "<<probed<<" red "<<redEdges<<" tainted "<<infected<<" support "<<claimed<<" terminal "<<exits<<endl;
}
#endif
