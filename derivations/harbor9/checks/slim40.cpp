#include <unordered_map>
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
    uint8_t heat,fuel,peg,moved,grip,stub[11];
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
        using I=array<int16_t,64/2>;using U=array<uint8_t,64>;
        auto a=bit_cast<I>(*this),b=bit_cast<I>(p);
        for(unsigned j=0;j!=16;++j)a[j]=max(a[j],b[j]);
        auto x=bit_cast<U>(a),y=bit_cast<U>(p);
        for(unsigned j=32;j!=x.size();++j)x[j]=max(x[j],y[j]);
        *this=bit_cast<Sky>(x);
    }
    bool covers(const Sky &b)const{
        auto v=*this;v.join(b);
        return bit_cast<array<uint64_t,8>>(v)==bit_cast<array<uint64_t,8>>(*this);
    }
};
static_assert(sizeof(Sky)==64&&offsetof(Sky,clk)==32&&offsetof(Sky,wr)==16);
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
        key+=(K(a.u>0?min(15,(a.u+899)/900):0)<<22);
        key+=K(bool(a.grace))<<26;
        key+=K(bool(a.high))<<27;
    }
    key|=K(bool(a.mark))<<28;
    if(ph==1)key|=K(bool(a.ground))<<29;
    if(ph==1&&x>=139&&x<=241&&y>=132&&y<=210)key|=K(a.i1)<<54;
    if((mode&1)||ph==1)key|=K(a.r<0?2:a.l<0?1:0)<<30;
    if(mode&2)key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<32;
    if(mode&4)key|=K(a.d<=0?0:min(7,(a.d-1)/1800+1))<<34;
    if(mode&8)key|=K(bool(a.jump||a.half))<<37;
    if(mode&16)key|=K(min(11,int(a.clk)))<<38;
    if(mode&32)key|=K(min(31,max(0,int(a.r)+149)/150))<<42;
    if(mode&128)key|=K(a.d>=0&&a.u>0)<<47;
    if(mode&256)key|=K(bool(a.attack))<<48;
    if(mode&512)key|=K(min(6,(a.clk+1)/2))<<49;
    if(mode&1024)key|=K(bool(a.refund))<<52;
    if(mode&2048)key|=K((a.r>=0&&a.wr[0]>0)+(a.l>=0&&a.wl[0]>0)*2)<<53;
    if(mode&4096)key|=K(a.i1+2*a.leg)<<55;
    if(ph==1&&day<=28)key|=K(bool(a.wr[0]||a.wl[0]))<<57;
    if(y<=69&&x>=196){
        key|=K(a.heat>0)<<58;
        key|=K(a.peg>0)<<59;
        key|=K(bool(a.jump||a.half))<<60;
        key|=K(bool(a.refund))<<61;
    }
    if(day<=6)key|=K(inlet)<<63;
    if(2>=1&&y<=90){
        key|=K(a.d>=0)<<47;
        key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<32;
        key|=K(a.r<0?2:a.l<0?1:0)<<30;
    }
    if(2>=2 && q<=C){
        key|=K(min(10,int(a.clk))/3)<<38;
        key|=K(min(22,max(0,int(a.r)+209)/210))<<42;
    }
    if(x>=195&&y<=74){
        key|=K(min(11,int(a.clk)))<<38;
        key|=K(min(31,max(0,int(a.r)+149)/150))<<42;
        key|=K(a.i1+2*a.leg)<<55;
    }
    key|=K(a.kick>=128)<<62;
    if(x>=140&&y>=40&&y<=116){
        key|=K(bool(a.heat))<<58;
        key|=K(bool(a.peg))<<59;
        key|=K(a.d>=0)<<47;
        key|=K(bool(a.wr[0]))<<32;
    }
    return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
constexpr int floorSize=1<<24; // x 9, y 8, observed movement tag 7
unsigned stamp(int x,int y,int q,Sky a){
    req(q<=L&&x>=4&&x<=404&&y>=6&&y<=239,"stamp fields");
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
uint64_t probed=0,redEdges=0,infected=0,claimed=0,exits=0;
void masks(){
    selectDay();
    if(support.empty()||day<=1)return;
    uint32_t n=0;
    net.read((char*)&n,4);
    req(n<8000000&&net.good(),"missing table");
    vector<uint32_t> v(n);net.read((char*)v.data(),4*n);req(net.good(),"truncated cut");
    for(auto j:v){
        req(j<support.size()&&support[j]!=day,"stamp repeated");
        support[j]=day;
    }
    claimed+=n;
}
void tally(unsigned red){
    req(red<=1,"indicator");
    probed++;
    redEdges+=red;
}
struct Spot{K id;uint32_t prev;int score;Sky a;};
static_assert(sizeof(Spot)==80);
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
                req(b.a.mark==a.mark&&(!dash(phase(key))||b.a.clk==a.clk),"projection");
                b.prev|=prev;b.a.join(a);tally(prev);return;
            }
        }
        tally(prev);
        z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});
        head[i]=z.size();order.push_back(i);
    }
};

constexpr int levelId=6,exitWest=0,zone=0;
inline int boardAt(int x,int){
    if(x>=45&&x<=83)return 160;
    if(x>=197&&x<=227)return 40;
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
bool blank;int motor=88,former=88,press=0;
constexpr int origin=40,latest=46,pathB[]={0,0,1,2,3,5,7,9,12,15,18,22,26,30,35,40,45,50,56,62,68,74,81,87,94,101,108,115,122,129,136},ratesB[]={0,14,36,58,80,102,124,145,166,186,206,226,244,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250};
inline void use(Sky a){blank=a.kick>=128;}
bool solid[39][62];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
inline Meta &at(int x,int y){return rooms[blank][y][x];}
bool rock(int x,int y,int h=0){
    int h0=h?11:6;
    if(x>motor-4&&x<motor+28&&y>72&&y<112+h0)return true;

    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
        for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}
void make_board(ifstream &f){
    xcurve();
    int n;f>>n;spikes.resize(n);
    for(auto &p:spikes)f>>p.x>>p.y>>p.w>>p.h;
    for(auto &r:solid){string s;f>>s;req(s.size()==62,"row");for(int i=0;i<62;i++)r[i]=s[i]=='1';}
}
void updateRail(int d){
    req(d<=64,"no return trip");
    int age=clamp(d-8,0,30);
    former=motor; motor=88+pathB[age];
    press=d>38?0:ratesB[age];
    if(d>0&&motor==former)return;
    for(bool b:{false,true})for(int y=(d?64:0);y<=(d?131:H);y++)for(int x=4;x<W-3;x++){
        blank=b;
        Meta &a=at(x,y);a=Meta{};
        a.floor=rock(x,y+1)||lip(x,y);
        if(x>motor-4&&x<motor+28&&y==72)a.poison=true;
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
unsigned parent;int victory=-1;K finalKey;Sky finalA;
bool history=false;
vector<vector<uint64_t>> story;
int gauge[10];
void terminal(){
    tally(parent);exits++;
    if(support.empty()||parent){
        cerr<<"failed clearance "<<day<<' '<<parent<<' '<<exits<<'\n';
        exit(5);
    }
}
void early(int x,int y,int q,Sky a){
    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}

void census(int key,int x){gauge[key]=max(gauge[key],x);}
inline bool sensor(int x,int y,int q,Sky a){
    bool side=q==C||(q==N&&(a.kick&128));
    return (side&&(x==84||x==116)&&y>72&&y<=122)||(y==72&&x>84&&x<116);
}
struct Item{int first;Sky cap;};
unordered_map<K,Item> sold;
void offers(string path){
    ofstream file(path,ios::binary);req(file.good(),"before cut");
    for(auto &p:sold){
        auto &z=p.second;
        file.write((char*)&z.first,4);
        file.write((char*)&p.first,8);
        file.write((char*)&z.cap,48);
    }
    req(file.good(),"offers");
}
void emit9(int x,int y,int q,Sky a){
    int t=max(69,day+40);
    req(x>=333,"range");
    census(0,x);census(1,2088-y);census(2,max(int(a.r),int(a.wr[0])));
    if(a.heat)census(3,a.heat);
    if(a.wr[0]||a.wl[0])census(4,1);
    if(y<27||y>48||x>370)return; // separate universal cover
    x=max(36,x-304);y+=136;
    a.r=cap(a.r+3);a.l=cap(a.l+3);
    a.u=min<int>(14400,a.u+30);a.d=min<int>(14400,a.d+30);
    a.zeroX();a.zeroY();a.either();a.zap();
    a.kick&=127;a.charged=1;a.grace=0;
    K k=x+(K(y)<<9)+(K(q)<<17)+(K(a.clk)<<21)+(K(a.mark)<<25)+(K(t)<<26)
        +(K(a.high)<<33)+(K(a.attack>0)<<37)+(K(bool(a.jump))<<38);
    auto [it,newest]=sold.emplace(k,Item{t,a});
    if(!newest){
        auto &z=it->second.cap;
        req(it->second.first==t&&z.mark==a.mark&&z.clk==a.clk,"time projection");
        z.join(a);
    }
}
void settle(int x,int y,int q,Sky a){
    if(x>=405){early(x,y,q,a);return;}
    if(y>196&&x>=164)return;
    if(y>=230)return;
    req(y>=6,"vertical margin");
    int g=2088-y;
    Meta &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    if(false&&day==6){
        a.r=min<int>(a.r,240*XS+1);a.l=min<int>(a.l,240*XS+1);
        for(int j=0;j<4;j++){
            a.wr[j]=min<int>(a.wr[j],280*XS+2);
            a.wl[j]=min<int>(a.wl[j],280*XS+2);
        }
    }
    K key=address(x,y,q,a,0);
    if(x>=333){
        int j=day+40-73;
        constexpr int capR[]={740,780,820,880,930,1020};
        int speed=max(int(a.r),int(a.wr[0]));
        if(j<0||speed>6*capR[j])emit9(x,y,q,a);
        return;
    }
    if(!permitted(x,y,q,a))return;
    int n=stopAt-day;
    if(x<221){
        // first ascent to a supported band. Overhead up to 6 for
        // headroom and secondary motion.
        int ceiling=max(g,1930);
        if(ceiling<2009 && n<6)return;
        if(ceiling+10+5*n<2040)return;
    }
    if(g+7+6*n<2040)return;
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
            if(s.u<=0)continue;
            if(abs(d)==5&&(s.r<-1||s.l<-1))continue;
            if((k?s.r:s.l)<-1)continue;
            emit(x+d,f-1,q,s);
        }
        s.attack=s.extra=s.i2=0;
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
    if(x>=405){early(x,y,q,a);return;}
    req(x>=10,"west sweep");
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
    req(x+lo>=9||p.edge[h0][0]>=9,"west frame");
    if(x+hi>=405&&p.edge[h0][1]>=405)early(405,y,q,a);
    for(int j=max(x+lo,p.edge[h0][0]);j<=min({404,x+hi,p.edge[h0][1]});j++){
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
        }else if((mode&64)&&d&&day>500&&(levelId!=2||j<104||j>136)){
            auto ww=d<0?b.wr:b.wl;
            for(int k=0;k<4;k++)ww[k]=cl(ww[k],abs(d)>6?0:170*XS);
        }
        if(d<0&&!rock(j-1,y,!(!b.leg))){
            for(auto &z:b.wr)z=min<int>(z,520*XS);
        }
        swept(j,y,q,b);
    }
    for(int k:{0,1}){
        for(int h=h0;h<=int(a.leg);h++){
            int b=p.edge[h][k];
            if(h&&a.i1&&b==p.edge[0][k])continue;
            if(k?b>=x+hi:b<=x+lo)continue;
            req(b>=10,"west collision");
            if(b>=405){early(405,y,q,a);continue;}
            Sky v=a;
            if(day>500&&abs(b-x)>6)v.drop(k?-1:1);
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
    else if(a.d>0&&!a.ground){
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
    if(x>=405){early(x,f,q,a);return;}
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
inline void thrust(Sky &a,bool hyper=false){
    if(a.heat)a.r=cap(a.r+(a.heat*XS*(hyper?5:4)+3)/4+1);
}
void after(int x,int y,Sky p,int i,bool fromGrip=false){
    thrust(p,i==1);
    p.attack=p.extra=p.i2=p.grace=0;p.refund=fromGrip?12:0;p.nojump();
    if(i==0){p.jump=11;p.vy(105*YS);}
    if(i==1){p.half=11;p.vy(3150);p.tall();}
    if(i==2){p.high=14;p.vy(160*YS);p.tall();}
    prepare(x,y,N,p);
}
void airborne(int x,int y,Sky p){
    // This room has no wind, water, or vertical LiftBoost.
    Sky b=p;b.nojump();
    if(!b.ground){
        // Approach, including weak gravity on a held apex and optional wall slide.
        b.u=max(min(-20*YS+1,int(p.u)+901),int(p.u)-899);
        if(p.u>=-2401&&p.d>=-2401)b.u=max(int(b.u),min(2401,int(p.u))-449);
        b.d=min(240*YS,int(p.d)+901);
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
    s.grip=min(6,int(s.grip)+1);
    int accel=901;
    s.u=min(45*YS+2,max(0,int(v.u))+accel);
    s.d=min(80*YS+1,max(0,int(v.d))+accel);
    if(s.grip<6){
        s.u=min<int>(s.u,max(0,int(v.u)));
        // SlipCheck can still request +30 before the delay expires.
        s.d=min<int>(s.d,max(30*YS+1,int(v.d)));
    }
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    thrust(s);
    prepare(x,y,N,s);
    // A hop does not erase a stronger previous vertical lease.
    s.u=120*YS;s.d=-120*YS;s.fresh(100*XS);s.hop=1;
    if((x==motor-4||x==motor+28)&&((motor==88&&((x==84&&y==75)||(x==84&&y==76)))||(motor==88&&((x==84&&y==75)||(x==84&&y==76)))||(motor==89&&((x==85&&y==76)))||(motor==90&&((x==86&&y==76)))||(motor==91&&((x==87&&y==76)))||(motor==93&&((x==89&&y==76)))||(motor==95&&((x==91&&y==76)))||(motor==150&&((x==178&&y==76)))||(motor==156&&((x==184&&y==76)))||(motor==162&&((x==190&&y==76)))||(motor==169&&((x==165&&y==76)))||(motor==175&&((x==171&&y==76)))||(motor==182&&((x==178&&y==76)))||(motor==189&&((x==185&&y==76)))||(motor==203&&((x==231&&y==76)))||(motor==210&&((x==238&&y==76)))||(motor==217&&((x==245&&y==76)))||(motor==224&&((x==220&&y==75)||(x==220&&y==76)||(x==252&&y==76)))))s.peg=13;
    prepare(x,y,N,s);
}
void normal(int x,int y,Sky a,int q,bool grace){
    auto &cell=at(x,y);
    if(a.charged&&a.clk==12){
        Sky w=a;w.attack=w.i2=0;w.extra=18;w.clk=w.charged=w.refund=w.hop=w.mark=0;
        w.ageJump();w.either();
        w.vy(0);w.zap();thrust(w);prepare(x,y,F,w);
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
                w.grip=0;prepare(pos,y-i,C,w);
            }
        }
    }
    Sky b=a;
    b.l=friction(a.l,a.ground);b.r=friction(a.r,a.ground);
    if(a.ground){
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
    if(!cell.in[1]&&!a.ground)for(int k:{0,1}){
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
        z=b;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=z.i2=0;z.nojump();
        z.r=xslope[HI+a.r].quiet;z.l=xslope[HI+a.l].quiet;
        z.vy(105*YS);z.jump=11;thrust(z);
        prepare(x,y,N,z);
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
            Sky z=active;z.tall();z.vx(sign*130*XS);
            after(x,y,z,0);
            z=active;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=z.i2=0;z.nojump();
            z.vy(105*YS);z.jump=11;thrust(z);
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
            auto speed=[&](Sky& h,int upper,int lower){
                if(sign>0){h.r=upper;h.l=-lower;}
                else {h.l=upper;h.r=-lower;}
            };
            Sky v=a;v.extra=v.attack=0;v.i2=17;
            speed(v,max(1019,mx),1018);
            v.u=10183;v.d=-10182;prepare(x,y,B,v);
            v.u=-10182;v.d=10183;v.mark=1;
            if(!v.ground)prepare(x,y,S,v);
            v.vy(0);v.mark=v.i2=0;v.extra=17;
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
void bank(int x,int y,int q,Sky b){
    use(b);
    auto &t=at(x,y);
    b.kick&=127;
    if((t.can1[0]||t.can1[1])&&b.d>=0&&!t.in[1]&&q==N)b.kick|=128;
    if(b.refund)b.reverse(130*XS);
    b.refund=dec(b.refund);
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
            if((!t.floor&&!(a.moved&2))||a.d<0)continue;
            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;
            if((!t.poison||(a.moved&4))&&b.clk>=6)a.charged=1;
        }else{
            if(t.floor&&a.u<=0&&!a.moved)continue;
            a.ground=0;a.grace=dec(b.grace);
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

void service(int x,int y,int q,Sky p){
    use(p);
    if(!p.fuel)p.heat=0;else p.fuel--;
    bool tow=p.peg;p.peg=dec(p.peg);p.moved=0;
    int dx=motor-former;
    bool slide=q==C||(p.kick&128);
    bool hit=dx>0&&y>=72&&y<=122&&(
        (x>=former+28&&x<=motor+28)||
        (y==72&&x>former-4&&x<former+28)||
        (x==former-4&&slide));
    bool poke=dx>0&&x>motor-4&&x<motor+28&&y>=72&&y<=122;
    if(y>74){
        if(x==motor+28)hit=false;
        if(x==former-4&&q!=C&&q!=N)hit=false;
        if(y>=118&&!p.leg)hit=false;
    }
    if(!hit&&!poke&&!(tow&&dx)){
        if(rock(x,y))return;
        if(rock(x,y,1))p.leg=0;
        if(p.i1||p.leg)bank(x,y,q,p);
        return;
    }
    if(hit){p.heat=max<int>(p.heat,press);p.fuel=9;}
    int direct=hit?dx:0;
    if(y>74&&x>=former+28&&hit)direct=motor+28-x;
    int lo=(hit&&y<=74)?72:y;
    int hi=y+(poke?2:0)+(hit&&y<=74?2:0);
    bool down=poke&&p.r>0&&q!=F;
    if((hit&&y<=74)||down)p.freeY();
    if(!down&&(!hit||y>74))hi=y;
    if(hit||tow){
        p.ax=max<int>(p.ax,Q/2);p.bx=max<int>(p.bx,Q/2);
    }
    if(hit&&y<=74)p.i1=1;
    for(int t=lo;t<=hi;t++)for(int j=x;j<=x+direct+(tow?dx:0);j++){
        if(rock(j,t))continue;
        Sky a=p;
        if(rock(j,t,1))a.leg=0;
        if(!a.leg&&!a.i1)continue;
        if(tow&&dx&&j>x){
            a.moved=1;
            for(int t0=x;t0<=min(j,x+direct);t0++){
                if(!at(t0,t).floor)continue;
                a.moved|=2;
                if(!at(t0,t).poison)a.moved|=4;
            }
        }
        bank(j,t,q,a);
    }
}
void drive(){
    fill(begin(gauge),end(gauge),0);
    firstTab.wipe();lastTab.wipe();dst->wipe();
    masks();
    for(size_t i=src->z.size();i-- >0;){
        auto &z=src->z[i];K k=z.id;
        parent=z.prev;
        if(!support.empty()&&day>=2&&support[stamp(X(k),Y(k),phase(k),z.a)]!=day)parent=1;
        infected+=parent;inlet=k>>63;service(X(k),Y(k),phase(k),z.a);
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
void launch(string path){
    ifstream f(path,ios::binary);req(f.good(),"priming");
    unsigned count=0;
    int t;K key;Sky z{};
    while(f.read((char*)&t,4)){
        f.read((char*)&key,8);f.read((char*)&z,48);req(f.good(),"wire");
        if(t<origin||t>latest)continue;
        int x=X(key),y=Y(key),q=phase(key);
        req(sensor(x,y,q,z),"pressure");
        use(z);req(!rock(x,y),"pose");
        inlet=0;z.peg=0;z.grip=(q==C&&y>=86)?0:6;
        src->put(address(x,y,q,z,0),z,0);count++;
    }
    req(f.eof()&&count,"nonempty arm");
    cout<<"Seeds "<<count<<" "<<src->z.size()<<endl;
}
#ifndef PROFILE
int main(int argc,char **argv){
    req(argc>=4,"arg");ifstream f(argv[1]);make_board(f);
    stopAt=atoi(argv[2]);mode=atoi(argv[3]);history=argc>4&&atoi(argv[4]);
    req(stopAt>1&&stopAt<=200,"time");
    updateRail(0);Tank u,v;src=&u;dst=&v;
    req(argc==11,"stage bounds");
    if(atoi(argv[7])==1)launch(string(argv[1])+".arm");
    else cout<<"Seeds 0 0"<<endl;
    if(argc>5&&string(argv[5])!="-"){
        net.open(argv[5],ios::binary);req(net.good(),"support file");support.resize(floorSize);
    }
    if(argc>6&&string(argv[6])!="-"){
        readLens.open(argv[6],ios::binary);req(readLens.good(),"input lens");
        liveMask.resize(floorSize);
    }
    req(argc==11,"argc");
    int open=atoi(argv[7]),close=atoi(argv[8]);
    req(open>=1&&open<=close&&close<=stopAt,"stage");
    static_assert(has_unique_object_representations_v<Spot>);
    if(open!=1){
        ifstream restore(argv[9],ios::binary);
        uint32_t start[2];restore.read((char*)start,8);req(restore.good()&&start[0]+1==unsigned(open)&&start[1]<32000000,"intake");
        src->wipe();src->z.resize(start[1]);
        restore.read((char*)src->z.data(),sizeof(Spot)*start[1]);req(restore.good()&&restore.peek()==EOF,"checkpoint");
    }
    for(day=1;day<open;day++){updateRail(day);selectDay();}
    for(day=open;day<=close;day++){
        req(!history,"no history");
        updateRail(day);drive();
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size()<<' ';
        for(auto j:gauge)cout<<j<<' ';
        for(auto j:trans)cout<<j<<' ';
        cout<<endl;
        swap(src,dst);
    }
    offers(string(argv[1])+".sold");
    if(close!=stopAt){
        ofstream f(argv[10],ios::binary);
        uint32_t dest[2]={unsigned(close),unsigned(src->z.size())};
        f.write((char*)dest,8);f.write((char*)src->z.data(),sizeof(Spot)*dest[1]);f.close();
        req(f.good(),"checkpoint write");
    }
    if(!support.empty()){
        uint32_t tail=0;net.read((char*)&tail,4);req(net.good()&&tail==0&&net.peek()==EOF,"support end");
    }
    cout<<"Cleared "<<probed<<" red "<<redEdges<<" tainted "<<infected<<" support "<<claimed<<" terminal "<<exits<<endl;
}
#endif
