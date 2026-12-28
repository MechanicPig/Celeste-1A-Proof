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
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=320, H=208, EV=5;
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
// i2: upper bound on remaining activation of a horizontal/vertical lift.
// kick: upper bound on remaining externally followed car increments.
// Motor distances are integer positions, not endpoint velocities.
struct Phase {int x,y,vx,up;};
constexpr Phase trip[]={{112,80,0,0},{112,80,7,1},{112,80,18,3},{113,80,30,4},{114,80,42,5},{114,80,53,7},{116,80,65,8},{117,79,76,9},{118,79,87,10},{120,79,98,11},{122,79,109,13},{124,79,119,14},{126,78,129,15},{128,78,138,16},{130,78,148,17},{133,78,156,18},{136,77,165,19},{139,77,173,20},{142,77,180,21},{145,76,187,21},{148,76,194,22},{151,76,199,23},{155,75,205,23},{158,75,210,24},{162,74,214,24},{165,74,218,25},{169,74,221,25},{173,73,223,25},{176,73,225,26},{180,72,226,26},{184,72,227,26}};
static_assert(size(trip)==31);
int motor=0; // player body and geometry use this phase until the next read
int phaseLimit=0,phaseFloor=0;
int boostX(const Sky&a){return a.i2?trip[a.source].vx*XS:0;}
int boostU(const Sky&a){return a.i2?trip[a.source].up*YS:0;}
void warmed(Sky&a,int id){
    if(id){a.source=id;a.i2=11;}
}
void impulse(Sky&a,bool hyper=false,bool jump=true){
    if(jump)a.lease=a.i2?a.source:0;
    int b=boostX(a);
    if(hyper)b=(5*b+3)/4;
    if(b)a.r=cap(int(a.r)+b+1);
    int c=boostU(a);
    if(c)a.u+= (hyper?(c+1)/2:c)+1;
}
bool atCar(int x,int y,int h){
    auto p=trip[motor];
    return x+4>p.x&&x-4<p.x+24&&y>p.y&&y-(h?11:6)<p.y+16;
}
void allowLift(int x,int y,Sky &a){
    auto p=trip[motor];
    if(motor>0&&x>=p.x-7&&x<=p.x+31&&y>=p.y&&y<p.y+27)warmed(a,motor);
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
    key|=K((a.kick&15)?motor:30)<<29;
    key|=K(a.grace)<<34;
    key|=K(bool(a.attack))<<37;
    key|=K(bool(a.kick&15))<<38;
    key|=K(bool(a.i2))<<39;
    int band=max(int(a.r),int(a.wr[0]));
    (void)band;

    key&=(K(1)<<40)-1;
    // High jump timer and Y bin; a positive loan/burst needs actual clearance.
    if(false){
        unsigned h=0;
        auto fold=[&](int t){h=h*109U+unsigned(t);};
        fold(a.half+12*int(a.jump));fold(a.high);
        fold(a.attack);fold(a.hop);fold(a.refund);
        fold(a.l<0?1:a.r<0?2:0);
        fold((a.d+24000)/500);fold((a.u+24000)/230);
        fold((a.r+31000)/86);fold(a.wr[0]/97);
        fold(a.ay/300);fold(a.by/436);
        fold(a.i2);fold(a.kick&15);fold(a.source/3);
        fold(a.wr[1]>0);fold(a.wr[2]>0);fold(a.wr[3]>0);
        h^=h>>15;h*=4277164709U;
        key|=K(h>>9)<<40;
    }else{
        key|=K(a.r<0?2:a.l<0?1:0)<<40;
        key|=K(a.d<=0?0:1)<<42;
        key|=K(bool(a.wr[0]))<<43;
        key|=K(bool(a.half)+2*bool(a.jump))<<44;
        key|=K(bool(a.refund))<<46;
        key|=K(bool(a.hop))<<47;
        key|=K(min(63,max(0,(band-602)/102)))<<48;
        key|=K(a.i2)<<54;
        if(q!=C)key|=K(a.high)<<59;
    }
    key=(key&~(K(63)<<53))|(K(a.ext[1])<<53);
    if(q==C)key=(key&~(K(7)<<59))|(K(a.kick>>4)<<59);
    key|=K(a.ext[0])<<63;return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
int when(K k){return k>>29&31;}
long long writes,unchangedHits;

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
                if(a.r+a.wr[0]/2+a.ay/10+a.u/10>b.score){
                    b.prev=prev;b.score=a.r+a.wr[0]/2+a.ay/10+a.u/10;
                }
                b.a.join(a);writes++;return;
            }
        }
        ++writes;
        z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});
        head[i]=z.size();order.push_back(i);
    }
};

constexpr int levelId=4,exitWest=80,zone=69;
inline int boardAt(int x){
   return x>=21&&x<=59?160:x>=77&&x<=99?72:280;
}
inline bool lip(int x,int y){return boardAt(x)==y;}
inline bool overlay(int x,int y,int tall){int py=boardAt(x);return y>py&&y<py+5+(tall?11:6);}
inline bool bouncing(int,int){return false;}
struct Meta{
    bool in[2],floor,poison,can1[2],can3[2],can5[2];
    int snap,edge[2][2],side[2][2],nudge[2][2],drop[2];
    bool leap[2];
};
Meta board[31][H+4][W];
bool solid[33][46];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
inline Meta &at(int x,int y){return board[motor][y][x];}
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
    for(auto &r:solid){string s;f>>s;req(s.size()==46,"row");for(int i=0;i<46;i++)r[i]=s[i]=='1';}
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
// Rows of the independently verified reverse-height screen.
int reachG[49][31][13][144];
bool possibleG(int left,int f,int q,const Sky& a){
    if(left>48)return true;
    int k=q<=C?11:q==F?0:a.clk;
    if(q==B||q==U)k+=12;
    if(q<=C&&!a.attack&&!a.high&&a.u<=131*YS)k=23;
    int code=6*k+3*a.charged+(a.d>=0?2:1);
    req(code<144&&(a.kick&15)<=12&&motor<31,"indices");
    int h=max(409000,1000*(552-f)+(max(0,2*int(a.ay)-Q)*1000+Q-1)/Q);
    return h>=reachG[left][motor][a.kick&15][code];
}
int gauge[10];
struct WriterV {
    int tag=0,v=0,f=0,dy=0,fy=0,h=0,heat=0,ptr=0,q=0,lease=0,ay=0;
    void visit(int x,int y,int phase,const Sky&a,int offset){
        (void)x;
        int rise=max(int(a.u),YS*131);
        if(a.high)rise=max(rise,(160+trip[a.lease].up)*YS);
        if(a.i2||a.kick&15)rise=YS*240;
        int available=Q;
        if(!(a.kick&15)&&!a.i2){
            available=a.ay;
        }
        int credit=available+a.u+1+offset*(rise+1);
        if(a.kick&15)credit+=Q*offset;
        if(credit<(y-5)*Q)return;
        int creditX=a.r;
        if(a.ext[1]&&phase==N&&!a.i2){
            int n=(a.ext[1]&31)-1;
            bool finish=a.ext[1]&32;
            // n full free motions plus the impact and up to 3 more.
            int riseCap=finish?2001:3201;
            if(518010+3201*n+(1+offset)*riseCap<547000)
                creditX=min(creditX,finish?1260:1020);
            if(n>0){
                int maxv=9001/n-12*(n+1)+(finish?240:0);
                creditX=min(creditX,max(finish?1260:1020,maxv));
            }
        }
        // The printed maximizer must be independent of enumeration order.
        array<int,10> score={creditX,y,a.u,rise,a.high,a.i2,a.kick&15,phase,a.lease,a.ext[1]};
        array<int,10> held={v,f,dy,fy,h,heat,ptr,q,lease,tag};
        if(creditX>0&&score>held){
            v=creditX;tag=a.ext[1];f=y;dy=a.u;fy=rise;h=a.high;heat=a.i2;ptr=a.kick&15;q=phase;lease=a.lease;ay=available;
        }
    }
    void row(int d,int step)const{
        if(v)cout<<"loan "<<d<<' '<<step<<' '<<v<<' '<<f<<' '<<dy<<' '<<fy<<' '<<h<<' '<<heat<<' '<<ptr<<' '<<q<<' '<<lease<<' '<<tag<<"\n";
    }
} earningsV[81][4];
constexpr int strideV=15;
struct EmitV {
    long long n=0;
    int top[strideV]{};
    void see(const Sky&a){
        n++;
        int v[]={a.wr[0],a.wr[1],a.wr[2],a.wr[3],a.wl[0],a.wl[1],a.wl[2],a.wl[3],
              a.mark,a.attack,a.extra,a.hop,a.refund,a.i2,a.kick&15};
        for(int i=0;i<strideV;i++)top[i]=max(top[i],v[i]);
    }
    void report(int t,int mark,int x)const{
        if(!n)return;
        cout<<"door "<<t<<" "<<mark<<" "<<x<<" "<<n;
        for(int v:top)cout<<" "<<v;
        cout<<"\n";
    }
} invoiceV[2][25];

void census(int key,int x){gauge[key]=max(gauge[key],x);}
void settle(int x,int y,int q,Sky a){
    if(y>45||x<172||x>220)return;
    if(a.ext[1]&32)a.ext[1]=0;
    req(a.ext[1]<29&&(!a.ext[1]||q==N),"air lane");
    if(y>=196||(y>180&&x<exitWest))return;
    if(x<4||x>316||y<0){cerr<<"at "<<x<<" "<<y<<endl;req(false,"margin");}
    if(min(y,zone)>EV+17+4*(stopAt-day))return;
    Meta&m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    if((x>=66&&x<=75&&y>=99&&y<=133)||
       (x>=218&&x<=227&&y>=35&&y<=69)){
        if(a.l<=0)return;
        a.r=cl(a.r,0);
    }
    if(x>=13&&x<=22&&y>=115&&y<=149){
        if(a.r<=0)return;
        a.l=cl(a.l,0);
    }
    K key=address(x,y,q,a,0);
    if(y<=EV){
        req(x>=172&&x<=196&&a.ext[0]<=1,"door outside");
        invoiceV[a.ext[0]][x-172].see(a);
        return;
    }
    if(!possibleG(stopAt-day,y,q,a)){trans[4]++;return;}
    if(y<=72)census(0,x);
    if(y<=61)census(1,x);
    if(y<=40)census(2,x);
    if(x>=172)census(3,196-y);
    if(x>=150)census(4,196-y);
    if(x>=109)census(5,196-y);
    if(x>=140&&a.charged)census(6,196-y);
    if(x>=172&&a.charged)census(7,196-y);
    if(a.charged||m.floor)census(8,x);
    census(9,int(a.r));
    trans[2]++;
    dst->put(key,a,parent);
}
void emit(int x,int y,int q,Sky a){settle(x,y,q,a);}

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
        int n0=a.nudge[h][0],n1=a.nudge[h][1];
        if((n0&&abs(n0)<=4&&s.r<=0)||(n1&&abs(n1)<=4&&s.l<=0))return;
        if(n0&&n1&&abs(n0)<=4&&abs(n1)<=4)return;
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
    if(s==1&&a.r>0&&y<=25){
        for(int h=0;h<=3&&day+h<=stopAt;h++)earningsV[day+h][h].visit(x,y,q,a,h);
    }
    a.ext[1]=0;a.save(s);a.vx(0);a.attack=a.extra=0;
    swept(x,y,q,a);
}
void horizontal(int x,int y,int q,Sky a){

    auto& p=at(x,y);
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    int h0=!a.i1;
    for(int j=max(x+lo,p.edge[h0][0]);j<=min(x+hi,p.edge[h0][1]);j++){
        int d=j-x;
        Sky b=a;
        if(j<p.edge[1][0]||j>p.edge[1][1])b.leg=0;
        b.ax=cl(pos-d*Q,Q);b.bx=cl(neg+d*Q,Q);
        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        b.r=cl(b.r,(Q*d+a.bx+5)/10);b.l=cl(b.l,(-Q*d+a.ax+5)/10);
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
            req(b>4&&b<316,"unbounded");
            Sky v=a;
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
bool graceNow;
void pose(int x,int f,int q,Sky a){
    if(min(f,zone)>EV+17+4*(stopAt-day+1)||at(x,f).in[0])return;
    if(at(x,f).in[1])a.leg=0;
    else if(a.d>0&&!a.ground){
        a.leg=1;
        if(a.u<0&&!graceNow)a.tall();
    }
    if(!a.i1&&!a.leg)return;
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
    p.ext[1]=i==2&&p.r>0&&p.i2?1:0;
    impulse(p,i==1);
    prepare(x,y,N,p);
}
void airborne(int x,int y,Sky p){
    if(p.ext[1])++p.ext[1];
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
            Sky c=b;c.lease=p.lease;c.u=max(int(b.u),n+(n==3150?30:60)*trip[p.lease].up);c.d=min(int(b.d),-n);
            (n==105*YS?c.jump:n==160*YS?c.high:c.half)=count-1;
            prepare(x,y,N,c);
        }
    }
    prepare(x,y,N,b);
}
void groundedClimb(int x,int y,Sky v){
    Sky s=v;s.ext[1]=0;s.vx(0);s.zap();s.ageJump();
    unsigned age=s.kick>>4;
    bool locked=age&&age<=5;
    s.kick=(s.kick&15)|((age?min(age+1,6u):0u)<<4);
    s.u=locked?0:45*YS+2;s.d=80*YS+1;
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    Sky leave=s;impulse(leave,false,false);prepare(x,y,N,leave);
    if(locked)return;
    auto p=trip[motor];
    if(atCar(x-1,y,1)||atCar(x+1,y,1)){
        // To actually latch this car, the vertical lip checks cannot be
        // backed by its body on the attached side.
        if(y<=p.y+8)s.kick=12;
    }
    // A hop does not erase a stronger previous vertical lease.
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;
    prepare(x,y,N,s);
}
void normal(int x,int y,Sky a,int q,bool grace){
    auto &cell=at(x,y);
    if(a.charged&&a.clk==12){
        Sky w=a;w.ext[1]=0;w.attack=0;w.extra=18;w.clk=w.charged=w.refund=w.hop=w.mark=0;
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
                w.ext[1]=0;w.tall();w.ageJump();w.zap();w.refund=w.hop=0;

                w.kick=(w.kick&15)|16;
                prepare(pos,y-i,C,w);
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
        z=b;z.i1=shortWall;
        if(z.ext[1])z.ext[1]+=33;
        z.refund=12;z.grace=z.attack=z.extra=0;z.nojump();
        z.r=xslope[HI+a.r].quiet;z.l=xslope[HI+a.l].quiet;
        z.vy(105*YS);z.jump=11;impulse(z);
        prepare(x,y,N,z);
        z=b;z.i1=shortWall;
        if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
        else {z.l=add(z.l,240);z.r=add(z.r,-240);}
        if(z.ext[1])z.ext[1]+=33;
        if(z.ext[1]){z.attack=z.extra=z.grace=0;z.refund=0;z.nojump();z.jump=11;z.vy(105*YS);impulse(z);prepare(x,y,N,z);}
        else after(x,y,z,0);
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
    if(b.i2){
        while(b.i2 && 1000*(552-y)>482000+(10-b.i2)*4001)--b.i2;
        if(!b.i2)b.source=0;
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
    if(y<=22 && x<196)b.drop(1);
    if(b.refund)b.reverse(130*XS);
    b.refund=dec(b.refund);
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);
    if(!(b.kick&15))dx=up=0;
    if(b.kick&15)--b.kick;
    for(int gr=0;gr<=1;gr++){
        Sky a=b;
        if(gr){
            if(!t.floor||a.d<0||t.poison)continue;
            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;
            if(b.clk>=6)a.charged=1;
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
        // Actual timer may already have expired.
        resolveG(x,y,q,a,grace);
    }
}
// All relevant directly transported poses fit inside the static clearance
// rectangle. No pushes into another solid and hence no Squish callback.
bool overlapsG(const Phase&z,int x,int y,int tall){
    return x>z.x-4&&x<z.x+28&&y>z.y&&y<z.y+16+(tall?11:6);
}
bool canRideG(const Phase&z,int x,int y,int tall){
    return (y==z.y&&x>z.x-4&&x<z.x+28)||
           ((x==z.x-4||x==z.x+28)&&y>z.y&&y<z.y+16+(tall?11:6));
}
template<class FN> void singleG(int id,int x,int y,int h,Sky b,const FN& give){
    Phase p=trip[id-1],v=trip[id];
    const int dx=v.x-p.x,up=p.y-v.y;
    if((!dx&&!up)||x<p.x-4||x>v.x+28||y<v.y||y>=p.y+16+(h?11:6)){
        give(x,y,b);return;
    }
    auto rise=[&](int a,int f,Sky c){
        if(!up){give(a,f,c);return;}
        if(overlapsG(v,a,f,h)){
            warmed(c,id);
            give(a,v.y,c);
        }else{
            give(a,f,c);
            Phase side=v;side.y=p.y;
            if(canRideG(side,a,f,h)){
                warmed(c,id);
                give(a,f-up,c);
            }
        }
    };
    if(!dx){rise(x,y,b);return;}
    Phase across=v;across.y=p.y;
    Phase adjusted=across;adjusted.y--;
    int extra=b.r>0&&overlapsG(adjusted,x,y,h)?2:0;
    auto c=b;
    if(extra)c.freeY();
    for(int n=0;n<=extra;n++){
        if(n&&overlapsG(p,x,y+n,h))break;
        int y1=y+n;
        if(overlapsG(across,x,y1,h)){
            Sky a=c;warmed(a,id);
            rise(v.x+28,y1,a);
        }else{
            rise(x,y1,c);
            if(!n&&canRideG(p,x,y,h)){
                Sky a=c;warmed(a,id);
                rise(x+dx,y,a);
            }
        }
    }
}
void bank(int x,int y,int q,Sky b,int old){
    b.i2=dec(b.i2);if(!b.i2)b.source=0;
    auto prev=trip[old];
    for(motor=min(old+2,phaseLimit);motor>=max(old,phaseFloor);--motor){
        const auto z=trip[motor];
        int dx=z.x-prev.x,up=prev.y-z.y;
        bool spent=(motor>0);
        if(y<=80&&motor<=2)spent=false;
        if(z.y-y>=9)spent=false;
        if(q==N&&b.d<-900&&z.y-y>=3)spent=false;
        if(q==C&&b.d<-900&&z.y-y>=4)spent=false;
        if((q==U||q==B)&&z.y>y)spent=false;
        const bool unchanged=!spent;
        auto final=[&](int px,int py,Sky a){
            if(!unchanged||(b.kick&15))a.ext[0]=1;
            groundedG(px,py,q,a,dx,up);
        };
        if((!dx&&!up)||x<prev.x-4||x>z.x+28||y<z.y||y>=prev.y+27){
            final(x,y,b);continue;
        }
        for(int h=0;h<2;h++)if(b.allows(h)){
            Sky w=b;w.choose(h);
            if(old+1==motor)singleG(motor,x,y,h,w,final);
            else singleG(old+1,x,y,h,w,[&](int x1,int y1,Sky a){
                singleG(motor,x1,y1,h,a,final);
            });
        }
    }
}

// Read a deterministic stream of t=(activation+6) input enclosures.
// At this date P(0) is still the original footprint for all source words.
struct EntryG {int t,x,y,q;array<unsigned char,48> a;
    Sky packet()const{
        array<uint8_t,64> v{};copy(a.begin(),a.end(),v.begin());
        return bit_cast<Sky>(v);
    }
};
static_assert(sizeof(EntryG)==64);
struct LogG {K k; unsigned prev; Sky a;};
vector<LogG> ledger[124];
void showG(K k,const Sky&a){
    cout<<" @"<<when(k)<<' ';
    print(k,a);cout<<' '<<int(a.high)<<' '<<int(a.kick)<<' '<<int(a.i2)<<' '<<int(a.source)<<' '<<int(a.lease)<<' '<<int(a.ext[0])<<'\n';
}
void viewG(int t){
    cout<<"Goal "<<t;showG(finalKey,finalA);
    if(!history)return;
    unsigned pos=victory;
    while(pos!=~0u&&t>=1){
        auto &s=ledger[--t].at(pos);
        cout<<"state "<<t;showG(s.k,s.a);
        pos=s.prev;
    }
}
void drive(){
    fill(begin(gauge),end(gauge),0);
    firstTab.wipe();lastTab.wipe();dst->wipe();
    for(unsigned j=src->z.size();j--;){
        auto& z=src->z[j];
        parent=j;auto k=z.id;
        bank(X(k),Y(k),phase(k),z.a,when(k));
    }
    for(unsigned j=firstTab.z.size();j--;){auto& z=firstTab.z[j];
        parent=z.prev;auto k=z.id;motor=when(k);
        horizontal(X(k),Y(k),phase(k),z.a);
    }
    for(unsigned j=lastTab.z.size();j--;){auto& z=lastTab.z[j];
        parent=z.prev;auto k=z.id;motor=when(k);
        vertical(X(k),Y(k),phase(k),z.a);
    }
}
struct CutV {uint64_t t,k;Sky a;};
static_assert(sizeof(CutV)==80);
int main(int argc,char**argv){
    req(argc==10,"arguments");mode=0;history=false;
    int start=atoi(argv[4]),end=atoi(argv[5]);stopAt=atoi(argv[6]);
    req(start>=32&&start<=end&&end<=stopAt&&stopAt<=80,"range");
    for(motor=0;motor<=30;motor++){
        ifstream f(argv[1]);make_board(f);
    }
    ifstream fee(argv[2],ios::binary);
    req(fee.read((char*)reachG,sizeof reachG).good()&&fee.peek()==EOF,"tariff");
    ifstream f(argv[3],ios::binary);req(f.good(),"missing");
    unsigned long long given=0,bought=0,put=0;
    Tank u,v;src=&u;dst=&v;
    CutV z{};
    auto next=[&](){return bool(f.read((char*)&z,sizeof(z)));};
    bool seen=next();
    phaseFloor=0;phaseLimit=30;
    for(day=start;day<stopAt;){
        while(seen&&z.t<=(unsigned)day){
            int x=X(z.k),y=Y(z.k),q=phase(z.k);
            req(x>=172&&x<=220&&39<=y&&y<=45&&when(z.k)<=30,"crop");
            given++;
            if(z.t>=(unsigned)start&&z.t<=(unsigned)end){
                req(z.t==(unsigned)day,"time order");
                Sky a=z.a;
                motor=when(z.k);
                bought++;
                // Tighten physical time from the actual supply: at most
                // ten uses, counting the first (initial delay 0.16).
                if(a.i2)--a.i2;
                if(!a.i2)a.source=0;
                if(possibleG(stopAt-day,y,q,a)){
                    src->put(address(x,y,q,a,0),a,~0u);put++;
                }
            }
            seen=next();
        }
        if(history)for(auto &a:src->z)ledger[day].push_back({a.id,a.prev,a.a});
        ++day;
        drive();
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size();
        for(int i:gauge)cout<<' '<<i;
        cout<<' '<<put<<' '<<writes<<' '<<trans[4]<<endl;
        req(victory<0,"pilot");
        for(int g=0;g<2;g++)for(int j=0;j<25;j++){
            auto &u=invoiceV[g][j];
            u.report(day,g,j+172);
            u=EmitV{};
        }
        swap(src,dst);
    }
    for(int d=1;d<=stopAt;d++)for(int h=0;h<=3;h++)earningsV[d][h].row(d,h);
    req(!seen&&f.eof()&&f.gcount()==0,"tail");
    cout<<"OK "<<given<<" "<<bought<<" "<<put<<" "<<writes<<endl;
}
