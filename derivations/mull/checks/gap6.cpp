// A forward reachability proof followed by reverse deadline masks.
// All coordinates below are physical bottom center with relative y.
// Each entry contains sets, NOT a representative character.
#include <bits/stdc++.h>
using namespace std;
using K=uint64_t; using Byte=uint8_t;
constexpr int Q=1<<22,R=Q/2,LO=3844,GO=4077,MAXT=65,DEEP=90;
constexpr float dt=.0166667f;
enum {AUTO,NORM,MARK,CL,CLM,F0,HORIZ,VERT,ANGLE,PLUNGE,DIVE};
static_assert(numeric_limits<float>::is_iec559 && numeric_limits<float>::digits==24);
constexpr float dLo=169.70560f,dHi=169.70566f;
int hard[4100],east[4100],west[4100];
int col(int x){
 return x<3856?-8:x<3888?0:x<3912?DEEP:x<3960?0:x<3968?-8:x<3976?-16:
        x<4024?-32:x<4048?-24:x<4064?-16:-8;
}
int roof(int x){return min(hard[x],0);}
int wall(int x,int d,int dist){return hard[x+d*dist]<hard[x]?hard[x+d*dist]:DEEP;}
void init(){
 for(int x=3834;x<4092;++x){
    hard[x]=DEEP;
    for(int j=x-4;j<x+4;j++)hard[x]=min(hard[x],col(j));
 }
 for(int x=LO;x<GO;++x){
    east[x]=x;while(east[x]<GO&&hard[east[x]+1]>=hard[x])east[x]++;
    west[x]=x;while(west[x]>LO&&hard[west[x]-1]>=hard[x])west[x]--;
 }
}
struct I{
 int l,h;
 bool clip(int a,int b){l=max(l,a);h=min(h,b);return l<=h;}
 bool good()const{return l<=h;}
 void add(int z){l+=z;h+=z;}
 void join(I z){l=min(l,z.l);h=max(h,z.h);}
};
struct V {
 float l,h;
 bool clip(float a,float b){l=max(l,a);h=min(h,b);return l<=h;}
 void join(V z){l=min(l,z.l);h=max(h,z.h);}
 void add(float a){l+=a;h+=a;}
 void sale(){l*=1.2f;h*=1.2f;}
 V neg()const{return {-h,-l};}
};
I shifted(I p,V v,int err=1){
 // product rounded by the same binary32 operation as the game.
 // extra: rounding relative to the actor residue, NOT world position.
 p.l+=int(floorf((v.l*dt)*Q))-err;
 p.h+=int(ceilf((v.h*dt)*Q))+err;
 return p;
}
struct State{
 I xx,yy; V u,v;
 V save{}; // signed bank amount
 float jumpLo=0,jumpHi=0;
 int x,m,cd,q,lock=0,gr=0,bank=0;
 int hold=0,wb=0,flat=0;
 int be=0,bw=0,hop=0,standing=0;
 void unite(const State& a){
    xx.join(a.xx);yy.join(a.yy);u.join(a.u);v.join(a.v);save.join(a.save);
    hold=max(hold,a.hold);jumpLo=min(jumpLo,a.jumpLo);jumpHi=max(jumpHi,a.jumpHi);
    wb=max(wb,a.wb);flat=max(flat,a.flat);
    be=max(be,a.be);bw=max(bw,a.bw);hop|=a.hop;standing&=a.standing;
 }
 void drop(){bank=0;save={};}
 void relax(){hold=0;jumpLo=jumpHi=0;}
 void setU(float a){u={a,a};}
 void setV(float a){v={a,a};}
 void center(int j){x=j;xx={(x-LO)*Q,(x-LO)*Q};}
};
void show(const State& a){
 cerr<<a.x<<" "<<setprecision(9)<<a.xx.l/double(Q)+LO<<".."<<a.xx.h/double(Q)+LO<<" y "<<a.yy.l/double(Q)<<".."<<a.yy.h/double(Q)
 <<" u "<<a.u.l<<".."<<a.u.h<<" v "<<a.v.l<<".."<<a.v.h<<" m"<<a.m<<" c"<<a.cd<<" q"<<a.q
 <<" g"<<a.gr<<" j"<<a.hold<<" l"<<a.lock<<" b"<<a.bank<<" "<<a.save.l<<".."<<a.save.h<<" wb"<<a.wb<<" e"<<a.be<<" w"<<a.bw<<endl;
}
K mix(K k){k^=k>>29;k*=0x9e3779b97f4a7c15ULL;k^=k>>29;return k;}
struct Map{
 vector<unsigned> slots;vector<State> a;vector<K> keys;
 void reset(){slots.clear();a.clear();keys.clear();}
 void resize(size_t n){
    slots.assign(n,0);
    for(size_t j=0;j<keys.size();j++){
        size_t t=mix(keys[j])&(n-1);
        while(slots[t])t=(t+1)&(n-1);
        slots[t]=j+1;
    }
 }
 void add(K k,const State& s){
    if(a.size()*10>=slots.size()*7)resize(max<size_t>(1024,slots.size()*2));
    size_t bit=slots.size()-1,i=mix(k)&bit;
    while(unsigned j=slots[i]){
        if(keys[j-1]==k){a[j-1].unite(s);return;}
        i=(i+1)&bit;
    }
    a.push_back(s);keys.push_back(k);slots[i]=a.size();
 }
};
struct Set{
 vector<K> a;
 size_t mask=0;
 void create(int n){
    mask=1;while(mask<size_t(n)*2) mask*=2;
    a.assign(mask,0);mask--;
 }
 void add(K k){
    size_t j=mix(k)&mask;
    while(a[j]&&a[j]!=k)j=(j+1)&mask;
    a[j]=k;
 }
 bool has(K k)const{
    if(a.empty())return false;
    size_t j=mix(k)&mask;
    while(a[j]){if(a[j]==k)return true;j=(j+1)&mask;}
    return false;
 }
};
constexpr int yOrg=200*Q+R;
struct Partition{
 // x cuts per column, y bands in units of Q, v-speed, u-speed
 // power of two refinement, except for the first unbounded split
 int x,y,v,u;
};
struct Grid{
 Partition p;
 Set live[MAXT];
 static int base(const State& a){
    // 234 * 11 modes * 12 cooldown * 2 stock * 8 lock * 6 grace * 9 bank
    return ((((((a.x-LO+1)*11+a.m)*12+a.cd)*2+a.q)*8+a.lock)*6+a.gr)*9+a.bank+4;
 }
 static K key(int b,int x,int y,int v,int u){
    // 25 bits b, 7 x, 13 y, 9 v, 10 u
    return (K(b)<<39)|(K(x)<<32)|(K(y)<<19)|(K(v)<<10)|K(u);
 }
};
int dec(int a){return a? a-1:0;}
struct Root{int x,atk,boost,move,wsr,life,st;int t0=0;};
struct Obs {
 int x,y,m,c,q,life,gr,h,be,bw,wb,flat,hop;
 float rx,ry,u,v,w,j;
 void read(istream& in){
   in>>x>>y>>rx>>ry>>u>>v>>m>>c>>q>>w>>life>>gr>>h>>j>>be>>bw>>wb>>flat>>hop;
   assert(in);
 }
 bool match(State& a)const{
   double X=((x-LO)+double(rx))*Q,Y=(y+double(ry))*Q;
   if(a.x!=x||!(a.m==m||(a.m==AUTO&&m==NORM))||a.q!=q||a.cd!=c)return false;
   if(a.xx.l>X||a.xx.h<X||a.yy.l>Y||a.yy.h<Y||a.u.l>u||a.u.h<u||a.v.l>v||a.v.h<v)return false;
   if(a.gr!=gr||a.bank!=life||(life&&(a.save.l>w||a.save.h<w)))return false;
   if(a.hold<h||(h&&(a.jumpLo>j||a.jumpHi<j))||a.be<be||a.bw<bw||a.wb<wb||a.flat<flat)return false;
   if(hop>=0&&(a.hop&hop)!=hop)return false;
   a.xx={int(floor(X)),int(ceil(X))};a.yy={int(floor(Y)),int(ceil(Y))};
   a.setU(u);a.setV(v);
   if(life)a.save={w,w};
   a.hold=h;if(h)a.jumpLo=a.jumpHi=j;
   a.be=be;a.bw=bw;a.wb=wb;a.flat=flat;if(hop>=0)a.hop=hop;
   return true;
 }
};
struct Search {
 Grid *filter=nullptr, *work=nullptr, *required=nullptr;
 int witnessTime=0;
 vector<Map> layers;
 int time=0,lim=0,level=0,kind=0;
 bool reverse=false,live=false,debug=false,testing=false,trace=false;
 uint64_t calls=0,merged=0,trials=0;
 vector<K> path;
 K want=0,found=0;
 int last=0;
 void succeed(int code,const State& a){
    live=true;kind=code;
    if(!last){last=time; if(debug){cerr<<"reached "<<code<<" t="<<time<<" ";show(a);}}
    if(trace&&want==0&&time==last){found=1;}
 }
 static int group(float v,int size,int bias){return size?int(floorf(v/size))+bias:0;}
 inline void store(State a){
    if(reverse&&live)return;
    calls++;
    if(!a.xx.good()||!a.yy.good()||a.u.l>a.u.h||a.v.l>a.v.h)return;
    if(!testing&&time>0&&time<=6){
        if(a.x<3892||a.x>3908)return;
        int cap=time==1?390:time==2?240:180;
        if(!a.u.clip(-cap,cap))return;
        if(time==6){
            if(!a.v.clip(-105,-29))return;
            if(!a.yy.clip(R-1024,9*Q))return;
            if(a.bank&&!a.save.clip(-280,280))return;
            if((a.bank>0&&a.x<3905)||(a.bank<0&&a.x>3895))return;
        }
    }
    if(a.x>=GO){succeed(1,a);return;}
    if(a.yy.l< -169*Q || a.u.h>1500||a.u.l< -1500){succeed(2,a);return;}
    if(a.yy.l>21*Q)return;
    a.yy.h=min(a.yy.h,21*Q);
    assert(a.x>=LO&&a.m>=0&&a.m<=10&&a.gr<=5&&a.lock<=7&&a.cd>=0&&a.cd<=11);
    if(!testing&&time==lim)return;
    const auto &p=work->p;
    int y0=(a.yy.l+yOrg)/p.y,y1=(a.yy.h+yOrg)/p.y;
    int sub=Q/p.x,origin=(a.x-LO)*Q-R;
    int x0=min(p.x-1,(a.xx.l-origin)/sub),x1=min(p.x-1,(a.xx.h-origin)/sub);
    int v0=group(a.v.l,p.v,256),v1=group(a.v.h,p.v,256);
    int u0=group(a.u.l,p.u,512),u1=group(a.u.h,p.u,512);
    assert(x0>=0&&x1<p.x&&y1<8192&&v0>=0&&v1<512&&u0>=0&&u1<1024);
    int base=Grid::base(a);
    for(int i=x0;i<=x1;i++)for(int j=y0;j<=y1;j++)
    for(int k=v0;k<=v1;k++)for(int l=u0;l<=u1;l++){
        K key=Grid::key(base,i,j,k,l);
        if(reverse){
            if(work->live[time].has(key)){
                if(!trace||key==want){live=true;found=key;return;}
            }
            continue;
        }
        if(required&&!required->live[witnessTime].has(key))continue;
        if(filter){
           const auto &c=filter->p;
           int x=i*c.x/p.x,y=j*p.y/c.y;
           int v=c.v?k*p.v/c.v-256*p.v/c.v+256:0;
           int u=c.u?l*p.u/c.u-512*p.u/c.u+512:0;
           const K before=Grid::key(base,x,y,v,u);
           if(!filter->live[time].has(before))continue;
        }
        State z=a;
        if(x1>x0)z.xx.clip(origin+i*sub,origin+(i+1)*sub);
        if(y1>y0)z.yy.clip(j*p.y-yOrg,(j+1)*p.y-yOrg);
        if(v1>v0)z.v.clip((k-256)*p.v,(k+1-256)*p.v);
        if(u1>u0)z.u.clip((l-512)*p.u,(l+1-512)*p.u);
        merged++;layers[time].add(key,z);
    }
 }

 // primary V after the complete horizontal pass
 void vertical(State a){
    if(reverse&&live)return;
    if(a.x>=GO){succeed(1,a);return;}
    if(a.v.l==0&&a.v.h==0){store(a);return;}
    int x=a.x,h=roof(x)*Q;
    // In the open slot a downward sweep can start below the one-way.
    if(hard[x]==DEEP&&a.yy.h>=R){
        State z=a;z.yy.l=max(z.yy.l,R);z.yy=shifted(z.yy,z.v);
        store(z);a.yy.h=min(a.yy.h,R);if(!a.yy.good())return;
    }
    a.yy=shifted(a.yy,a.v);
    if(a.yy.h>=h+R && a.v.h>0){
       if(a.m==DIVE||a.m==PLUNGE){
          for(int d:{-1,1}){
            bool ok=false;
            for(int i=1;i<=4;i++)if(roof(x+d*i)*Q>h){ok=true;break;}
            if(!ok)continue;
            for(int i=0;i<=4;i++){
                State b=a;b.x=clamp(x+i*d,LO,GO);b.xx.add((b.x-x)*Q);
                b.xx.join({(b.x-LO)*Q,(b.x-LO)*Q});
                b.yy={h,h};if(roof(b.x)*Q>h)b.yy.h+=Q;
                store(b);
            }
          }
       }
       State b=a;b.yy={h,h};b.setV(0);b.flat=b.wb=0;
       if(a.m==DIVE||a.m==MARK||a.m==CLM){
           b.u.sale();b.m=a.m==DIVE?HORIZ:a.m==CLM?CL:NORM;b.standing=0;
       }
       store(b);
    }
    a.yy.h=min(a.yy.h,h+R);
    store(a);
 }
 // Main H can be cut short by a higher step in either direction.
 // Window after a hit: X residual clears, y sweep is still pending.
 int openSide=0;
 void horizontal(State a){
    if(reverse&&live)return;
    if(a.u.h>1500||a.u.l< -1500){succeed(2,a);return;}
    int x=a.x;
    if(a.m==F0||(a.u.l==0&&a.u.h==0)){vertical(a);return;}
    I dest=shifted(a.xx,a.u,8);
    int l=(dest.l+R-1<0?LO:max(LO,LO+(dest.l+R-1)/Q));
    int r=(dest.h+R<0?LO:min(GO,LO+(dest.h+R)/Q));
    if(dest.l<=-R){State z=a;z.center(LO);z.xx={-R,R};z.setU(0);vertical(z);}
    auto go=[&](int i,int limit){
       int X=(i-LO)*Q;
       State z=a;z.x=i;z.xx=dest;
       if(!z.xx.clip(X-R,X+R))return;
       z.yy.h=min(z.yy.h,limit*Q+R);if(!z.yy.good())return;
       // Include float rounding in both product and accumulator.
       if(!z.u.clip((z.xx.l-a.xx.h)/float(Q)/dt-.001f,(z.xx.h-a.xx.l)/float(Q)/dt+.001f))return;
       // With zero or reversed velocity a half-pixel tie rounds to
       // zero; it cannot move a column in the other direction.
       if(i!=x&&!z.u.clip(i>x?numeric_limits<float>::denorm_min():-2000.f,i<x?-numeric_limits<float>::denorm_min():2000.f))return;
       vertical(z);
    };
    if(x>=l&&x<=r)go(x,hard[x]);
    for(int d:{1,-1}){
        int h0=hard[x];
        int last=d>0?r:l;
        for(int i=x+d;(i-last)*d<=0;i+=d){
            int h=hard[i];
            if(h<h0){
                if(a.yy.h>=h*Q+R&&!(i==x+d&&d==openSide)){
                    State z=a;z.center(i-d);z.yy.clip(h*Q+R,h0*Q+R);
                    z.u.clip(d>0?0:-2000,d>0?2000:0);
                    if(z.xx.good()&&z.u.l<=z.u.h&&z.yy.good()){
                        if(a.m==HORIZ&&a.yy.l<=(h+4)*Q+R){
                            State b=z;b.center(i);b.yy={h*Q-R,h*Q+R};vertical(b);
                        }
                        // No overhangs and no door flush with a step.
                        if(!z.bank){z.bank=4*d;z.save=z.u;}
                        z.setU(0);z.flat=z.wb=0;vertical(z);
                    }
                }
                h0=h;
                if(a.yy.l>h0*Q+R)break;
            }
            if(i==GO){
                if(a.yy.l<=h0*Q+R){State z=a;z.x=GO;z.xx=dest;succeed(1,z);}
            }else if(i>=l&&i<=r)go(i,h0);
        }
    }
 }
 // Snap on attack and drift on the sole static pass-through slab.
 void snap(State b,bool ground,bool flat){
    if(ground||!flat){horizontal(b);return;}
    // On the first paid freeze request DashDir=0 and the attack is
    // definitely active. Afterwards flat is an upper bound only.
    if(b.m!=F0&&b.yy.l<=roof(b.x)*Q+R&&b.yy.h>=roof(b.x)*Q-2*Q-R)horizontal(b);
    int h=roof(b.x)*Q;
    // Only feet in h-2 .. h can snap. In the slot feet already
    // below the platform can't use it as a *new* support.
    if(b.yy.l<=(h+R)&&b.yy.h>=h-2*Q-R){
        State z=b;z.yy={h,h};horizontal(z);
        if(b.yy.l>h-2*Q-R&&b.yy.h<h+R)return;
        if(hard[b.x]!=DEEP || b.yy.h<h+R)b.yy.h=min(b.yy.h,h-2*Q-R);
    }
    horizontal(b);
 }
 void pre(State b,bool ground,bool flat){
    if(reverse&&live)return;
    if(!ground&&hard[b.x]==DEEP&&b.v.l<=0&&b.yy.l<=15*Q+R&&b.yy.h>=R){
       State z=b;z.yy.clip(R,15*Q+R);z.v.h=min(0.f,z.v.h);
       z.yy=shifted(z.yy,{-40,-40});
       snap(z,ground,flat);
       if(b.v.h<=0&&b.yy.l>R&&b.yy.h<(b.standing?15:10)*Q+R&&b.m!=CL&&b.m!=CLM)return;
    }
    snap(b,ground,flat);
 }
 static float steer(float v,int d,bool ground,bool high){
    float target=d*90.f;
    float rate=(v>90&&d==1)||(v< -90&&d==-1)?400.f:1000.f;
    float friction=ground?1.f:.65f;
    // Include both roundings of rate * friction * dt.  In particular
    // 650f*dt rounds UP relative to (1000f*dt)*.65f.  A degenerate
    // interval around only one of the results loses the other.
    float amount=rate*friction*dt;
#ifndef OLD_STEER
    if(!ground && rate==1000.f){
       float smaller=float(double(rate)*double(friction)*double(dt));
       if((v>target)==high)amount=smaller;
    }
#else
    (void)high;
#endif
    return v>target?max(target,v-amount):min(target,v+amount);
 }
 V walk(V a,bool ground,int d=2){
    V z{steer(a.l,d==2?-1:d,ground,false),steer(a.h,d==2?1:d,ground,true)};
    if(ground){
       float amount=500.f*dt;
       auto duck=[=](float v){return v>0?max(v-amount,0.f):min(v+amount,0.f);};
       z.join({duck(a.l),duck(a.h)});
    }
    return z;
 }
 void launchJ(State b,V u,float jump,bool ground,int refund){
    b.setV(jump); b.u=u;b.lock=jump==-52.5f?4:7;
    b.hold=jump==-160?15:12;b.jumpLo=b.jumpHi=jump;
    b.gr=b.wb=b.flat=0;b.be=refund==1?12:0;b.bw=refund==-1?12:0;
    pre(b,ground,false);
 }
 void kicks(State b,bool ground,bool steering,bool fromClimb,bool fromUp){
    for(int d:{1,-1}){
        if(openSide==d&&wall(b.x,d,1)!=DEEP)continue;
        int h=wall(b.x,d,fromClimb?1:b.wb?5:3);
        if(h==DEEP||(!fromClimb&&b.yy.h<h*Q+R))continue;
        State z=b;
        if(!fromClimb)z.yy.l=max(z.yy.l,h*Q+R);
        z.m=(b.m==MARK||b.m==CLM||b.m==DIVE)?MARK:NORM;
        if(fromClimb)z.drop();
        if(z.wb){State c=z;c.standing=1;launchJ(c,{-170.f*d,-170.f*d},-160,ground,0);}
        if(!fromUp){
            State c=z;c.standing=1;
            launchJ(c,{-130.f*d,-130.f*d},-105,ground,0);
            V v=steering?walk(z.u,ground,d):z.u;
            v.add(40.f*d);
            launchJ(z,v,-105,ground,0);
            launchJ(z,steering?walk(z.u,ground,0):z.u,-105,ground,-d);
        }
    }
 }
 void gravity(State z,bool ground){
    if(ground){
       if(z.hold){
          State k=z;k.v={min(k.v.l,z.jumpLo),min(k.v.h,z.jumpHi)};
          pre(k,true,k.flat);
       }
       pre(z,true,z.flat);return;
    }
    float l=z.v.l,h=z.v.h;
    bool slide=wall(z.x,1,1)!=DEEP||wall(z.x,-1,1)!=DEEP;
    auto fall=[&](float v,bool hi){
       float inc=900.f*dt;
       if(v>=0){
          if(hi)return min(240.f,v+inc);
          float cap=slide?20.f:160.f;
          if(v>=cap)return max(cap,v-inc);
          return min(cap,v+(v<40?450.f*dt:inc));
       }
       return v+((!hi&&v> -40)?450.f*dt:inc);
    };
    auto finish=[&](V v){
       State a=z;a.v=v;
       if(a.hold){
          State k=a;
          k.v={min(k.v.l,a.jumpLo),min(k.v.h,a.jumpHi)};
          pre(k,false,k.flat);
          a.relax();
       }
       pre(a,false,a.flat);
    };
    if(level>=4&&l> -40&&h<40&&(!slide||h<4)){
       V v=z.v;v.add(450.f*dt);finish(v);
       v=z.v;v.add(900.f*dt);finish(v);return;
    }
    V v={fall(l,false),fall(h,true)};
    if(l<=-40&&h> -40)v.l=min(v.l,-40.f+450.f*dt);
    finish(v);
 }

 void wallhold(State s,bool ground){
    bool marked=s.m==CLM;
    kicks(s,ground,false,true,false);
    State a=s;
    a.m=marked?MARK:NORM;
    a.setU(0);a.drop();
    // Let go. Charge, attack and any previous jump survive.
    pre(a,ground,a.flat);
    for(int d:{1,-1}){
       int h=wall(a.x,d,1);
       if(h==DEEP)continue;
       State b=a;b.setV(-120);b.setU(d*100);
       pre(b,ground,b.flat);
       b.setU(0);b.hop|=d>0?1:2;
       pre(b,ground,b.flat);
       State c=s;c.setU(0);
       c.yy.l=max(c.yy.l,h*Q+R);
       if(c.yy.good()){
          c.v={-45,80};pre(c,ground,c.flat);
          // Stamina can expire AFTER vertical steering in ClimbUpdate.
          c.m=marked?MARK:NORM;c.drop();pre(c,ground,c.flat);
       }
    }
 }
 void dashing(State b,bool ground){
    if((b.m==F0||b.m==HORIZ)&&hard[b.x]==DEEP&&b.yy.h>=R&&b.yy.l<=6*Q+R){
        // Alignment (preserves remainder) before F4 or wall/ground cancel.
        b.yy.l=min(b.yy.l,-R);
    }
    bool head=b.m==F0;
    State s=b;
    if(head)s.setU(0);
    if((head||b.m==HORIZ)&&canJump){
       s.m=NORM;s.standing=1;
       for(int d:{-1,1}){
          launchJ(s,{d*325.f,d*325.f},-52.5f,ground,0);
          launchJ(s,{d*260.f,d*260.f},-105,ground,0);
       }
    }else kicks(s,ground,false,false,b.m==VERT);
    if(head){
       b.flat=0;b.standing=0;
       for(int d:{1,-1}){
          State a=b;a.m=HORIZ;a.flat=17;
          V u=d==1?b.u:b.u.neg();
          a.u={max(240.f,u.l),max(240.f,u.h)};
          if(d<0)a.u=a.u.neg();
          pre(a,ground,true);
          V diagV{max(dLo,u.l),max(dHi,u.h)};
          a.u=d==1?diagV:diagV.neg();
          if(ground){
             a.u.sale();pre(a,ground,true);
          }else{
             a.m=DIVE;a.flat=0;a.v={dLo,dHi};pre(a,false,false);
          }
          a.m=ANGLE;a.flat=0;a.standing=0;a.u=d==1?diagV:diagV.neg();a.v={-dHi,-dLo};
          pre(a,ground,false);
       }
       b.setU(0);b.m=PLUNGE;b.setV(240);
       pre(b,ground,false);
       b.m=VERT;b.setV(-240);b.wb=17;pre(b,ground,false);
    }else{
       if(b.cd==0){
           if(b.m==HORIZ){b.u={-160,160};b.setV(0);}
           if(b.m==VERT){b.setU(0);b.setV(-120);}
           if(b.m==ANGLE){b.u={-113.138f,113.138f};b.v={-84.854f,-84.851f};}
           b.m=b.m==DIVE?MARK:NORM;
       }
       pre(b,ground,b.flat>0);
    }
 }
 bool canJump=false;
 void think(State a,bool ground){
    if(reverse&&live)return;
    if(ground&&a.cd<=5)a.q=1;
    bool can=!a.cd&&a.q;
    canJump=ground||a.gr>0;
    a.cd=dec(a.cd);a.gr=ground?5:dec(a.gr);a.lock=dec(a.lock);
    a.be=dec(a.be);a.bw=dec(a.bw);a.flat=dec(a.flat);a.wb=dec(a.wb);
    if(!(a.hold=dec(a.hold)))a.relax();
    if(a.m>=F0){dashing(a,ground);return;}
    if(can){
       State s=a;s.m=F0;s.q=0;s.cd=11;s.lock=0;s.setV(0);s.drop();
       s.wb=s.flat=s.standing=s.be=s.bw=s.hop=0;
       pre(s,ground,true);
    }
    if(a.m==CL||a.m==CLM){wallhold(a,ground);return;}
    bool automatic=a.m==AUTO;
    if(automatic&&a.cd==0)a.m=NORM;
    if(!canJump)kicks(a,ground,true,false,false);
    if(a.v.h>=0)for(int d:{1,-1}){
       int h=wall(a.x,d,2);
       if(h==DEEP||a.yy.h<h*Q+R)continue;
       for(int i=0;i<=2;i++){
           int j=a.x+i*d;
           if(j<LO||j>=GO||wall(j,d,1)==DEEP)continue;
           State c=a;c.m=c.m==MARK?CLM:CL;c.drop();c.x=j;c.xx.add(i*d*Q);c.setU(0);
           c.v={0,a.v.h*.2f};c.yy.l=max(c.yy.l-2*Q,h*Q+R);c.yy.h=min(c.yy.h,hard[j]*Q+R);
           c.be=c.bw=c.hop=0;c.standing=1;
           if(c.yy.good())pre(c,ground,c.flat);
       }
    }
    if(canJump){
       State j=a;if(j.m==AUTO)j.m=NORM;if(ground)j.standing=0;
       if(level>=4){
          for(int d:{-1,0,1}){
             V u=walk(a.u,ground,d);u.add(40.f*d);
             launchJ(j,u,-105,ground,0);
          }
       }else{
          V u=walk(a.u,ground);u.l-=40;u.h+=40;
          launchJ(j,u,-105,ground,0);
       }
    }
    auto coast=[&](int d){
       State z=a;z.u=walk(a.u,ground,d);if(ground)z.standing=0;
       if(automatic){z.setV(-105);pre(z,ground,z.flat);}
       else gravity(z,ground);
    };
    if(level>=4){for(int d:{-1,0,1})coast(d);}
    else coast(2);
 }
 void floorCase(State a){
    const int y=roof(a.x)*Q;
    if(a.v.h<0||a.lock||a.yy.l>y+R||a.yy.h<y-R){think(a,false);return;}
    State b=a;b.yy.clip(y-R,y+R);b.v.l=max(0.f,b.v.l);
    think(b,true);
    if(a.v.l<0){b=a;b.v.h=0;think(b,false);}
    if(a.yy.l<=y-R){b=a;b.yy.h=y-R;think(b,false);}
    if(hard[a.x]==DEEP&&a.yy.h>=R){b=a;b.yy.l=R;think(b,false);}
 }
 void from(State a){
    openSide=0;
    refundCase(a);
    // A real refund resets rather than adding to a continuous speed.
    // Allow it independently, but spend both alternate directions.
    if(a.be){State c=a;c.be=c.bw=0;c.setU(130);refundCase(c);}
    if(a.bw){a.be=a.bw=0;a.setU(-130);refundCase(a);}
 }
 void refundCase(State a){
    auto go=[&](State b){
        floorCase(b);
        if((b.hop&1)&&(wall(b.x,1,1)==DEEP||b.yy.l<=wall(b.x,1,1)*Q+R)){State c=b;c.hop=0;c.setU(100);floorCase(c);}
        if((b.hop&2)&&(wall(b.x,-1,1)==DEEP||b.yy.l<=wall(b.x,-1,1)*Q+R)){b.hop=0;b.setU(-100);floorCase(b);}
    };
    if(!a.bank){go(a);return;}
    int d=a.bank>0?1:-1;
    int h=wall(a.x,d,1)*Q+R;
    State b=a;b.drop();
    // opposite sign cancels; the other sign can collect only if clear
    if(d>0?a.u.l<0:a.u.h>0){
        if(d>0)b.u.h=min(b.u.h,0.f);else b.u.l=max(b.u.l,0.f);
        go(b);
    }
    if(d>0?a.u.h>=0:a.u.l<=0){
        if(a.yy.l<=h){b=a;b.drop();b.u=a.save;b.yy.h=min(b.yy.h,h);openSide=d;go(b);openSide=0;}
        if(a.yy.h>=h){
           b=a;b.bank-=d;if(!b.bank)b.drop();b.yy.l=max(b.yy.l,h);
           if(d>0)b.u.l=max(b.u.l,0.f);else b.u.h=min(b.u.h,0.f);
           go(b);
        }
    }
 }
 State seed(Root p){
    State a{};a.center(p.x);a.yy={15*Q,15*Q};a.setV(-105);a.m=AUTO;a.cd=11;a.q=1;
    a.hold=12;a.jumpLo=a.jumpHi=-105;a.wb=p.atk;a.standing=p.st;
    if(p.boost>0)a.be=12;
    if(p.boost<0)a.bw=12;

    if(p.boost>=10){
        int code=p.boost-10;
        a.be=(code&1)?12:0;
        a.bw=(code&2)?12:0;
        a.hop=(code&4)?3:0;
        a.flat=(code&8)?18:0;
        if(code&16)a.m=MARK;
    }
    if(p.life&&p.wsr){
       a.bank=p.life*(p.wsr>0?1:-1);a.save={float(min(p.wsr,0)),float(max(p.wsr,0))};
    }
    return a;
 }
 // No old U: the first 6 horizontal sweeps are inside the tube.
 // At read 6 the credit for unspent diagonal sale is still separate.
 void inject(Root p){
    if(p.x==-1){
        assert(time==6);
        for(int x=3892;x<=3908;x++)for(int b=-4;b<=4;b++)for(int m:{NORM,MARK}){
            State z{};z.x=x;z.xx={(x-LO)*Q-R,(x-LO)*Q+R};z.yy={-R,15*Q+R};
            z.u={-240,240};z.v={-105,-14};
            z.be=z.bw=z.hold=12;z.hop=3;z.jumpLo=-105;z.jumpHi=0;
            z.q=1;z.cd=5;z.m=m;z.flat=m==MARK?0:18;
            z.bank=b;z.save={b<0?-280.f:0,b>0?280.f:0};
            store(z);
        }
    }else if(p.x==-2){
        assert(!time);
        for(int x=3892;x<=3908;x++){
            State z=seed({x,18,0,0,0,0,0});
            z.be=z.bw=12;z.hop=3;
            store(z);
        }
    }else store(seed(p));
 }

 void audit(int who,int n,Root r,Partition p,Grid* required0=nullptr,istream& in=cin){
    Grid temp;
    testing=true;work=&temp;work->p=p;filter=nullptr;
    reverse=live=false;time=1;lim=2;layers.resize(3);
    required=required0;
    vector<State> src,dst;
    auto& m=layers[1];
    m.reset();witnessTime=r.t0;store(seed(r));src=m.a;
    assert(!src.empty());
    for(int i=1;i<=n;i++){
        Obs v;v.read(in);witnessTime=i+r.t0;
        m.reset();live=false;
        for(auto b:src)from(b);
        dst.clear();
        if(v.x>=GO&&live&&i==n&&kind==1)return;
        for(State a:m.a)if(v.match(a))dst.push_back(a);
        if(dst.empty()){
            cerr<<"case "<<who<<" step "<<i<<" branches "<<m.a.size()<<endl;
            for(auto s:src)show(s);
            cerr<<"need "<<v.x<<" "<<v.y<<" r "<<setprecision(10)<<v.rx<<" "<<v.ry<<" vel "<<v.u<<" "<<v.v<<" m"<<v.m
               <<" c"<<v.c<<" q"<<v.q<<" g"<<v.gr<<" j"<<v.h<<" js"<<v.j<<" b"<<v.life<<" bank "<<v.w<<" wb"<<v.wb<<" e"<<v.be<<" w"<<v.bw<<" flat"<<v.flat<<endl;
            int z=0;for(auto a:m.a)if(a.x==v.x&&z++<10)show(a);
            exit(12);
        }
        src.swap(dst);
    }
    assert(!required0);
 }
 struct Tape{
    K digest=0;size_t alive=0,total=0,peak=0;
 };
 Tape compute(vector<Root> roots,Partition p,int lim0,Grid* prev,Grid* self){
    filter=prev;work=self;work->p=p;
    layers.clear();layers.resize(lim0+1);
    lim=lim0;reverse=false;time=0;live=false;last=0;
    for(auto r:roots)if(!r.t0)inject(r);
    Tape tally{};
    auto now=[](){return chrono::steady_clock::now();};
    auto start=now();
    for(time=1;time<=lim;time++){
       auto &s=layers[time-1];s.slots={};s.slots.shrink_to_fit();
       for(auto& b:s.a)from(b);
       for(auto r:roots)if(r.t0==time)inject(r);
       tally.total+=s.a.size();
       tally.peak=max(tally.peak,s.a.size());
       if(debug&&(time%5==0||time+2>lim||time==last)){
          cerr<<"P"<<level<<" t"<<time<<" "<<s.a.size()<<" sum "<<tally.total<<" last "<<last
          <<" sec "<<chrono::duration<double>(now()-start).count()<<endl;
       }
       if(tally.total>48000000||s.a.size()>6000000){cerr<<"space guard"<<endl;exit(8);}
       if(last&&trace)break;
    }
    if(!last)return tally;
    reverse=true;
    for(time=trace?last:lim;time>=1;--time){
       auto &s=layers[time-1];
       vector<K> keep;
       int xl=9000,xh=0;
       float best=-1e9;int pathNode=-1;
       for(size_t i=0;i<s.a.size();i++){
           live=false;from(s.a[i]);
           if(live){
              keep.push_back(s.keys[i]);xl=min(xl,s.a[i].x);xh=max(xh,s.a[i].x);
              auto &v=s.a[i];float rate=v.x+max(v.u.h,v.save.h)*.2f;
              if(trace&&rate>best){best=rate;pathNode=int(i);}
           }
       }
       if(trace){
           assert(pathNode>=0);want=s.keys[pathNode];
           cerr<<time-1<<" ";show(s.a[pathNode]);
       }
       work->live[time-1].create(keep.size());
       for(K k:keep){work->live[time-1].add(k);tally.digest=(tally.digest^k)*1099511628211ull;}
       tally.alive+=keep.size();
       if(debug&&(time%5==0||time+2>lim))cerr<<" b"<<time-1<<" "<<keep.size()<<"/"<<s.a.size()<<" x"<<xl<<".."<<xh<<endl;
       s=Map();
    }
    return tally;
 }
};
int main(int argc,char**argv){
    init();
    int h=argc>1?atoi(argv[1]):52;
    int n=argc>2?atoi(argv[2]):1;
    Root r={3896,0,0,-1,0,0,1};
    if(argc>3)r.x=atoi(argv[3]);
    if(argc>4)r.atk=atoi(argv[4]);
    vector<Partition> ladder={
      {1,8*Q,0,0},{1,4*Q,64,0},{1,2*Q,32,128},{1,Q,16,64},
      {2,Q,8,32},{4,Q/2,4,16},{8,Q/4,2,8},{16,Q/8,1,4},
      {32,Q/16,1,4},{64,Q/32,1,4}
    };
    if(!h){
       Search solver;solver.level=n;
       int who=0,m,total=0;
       while(cin>>m>>r.x>>r.atk>>r.boost>>r.move>>r.wsr>>r.life>>r.st){
           solver.audit(who++,m,r,ladder.at(n));total+=m;
       }
       cout<<"pass "<<who<<" "<<total<<"\n";return 0;
    }
    assert(h>0&&h<MAXT);
    vector<Root> roots;string challenge;
    if(r.x==0){
        int size;cin>>size;
        while(size-->0){cin>>r.t0>>r.x>>r.atk>>r.boost>>r.move>>r.wsr>>r.life>>r.st;assert(cin);roots.push_back(r);}
        challenge=string(istreambuf_iterator<char>(cin),istreambuf_iterator<char>());
    }else if(r.x==-3){
        roots.push_back({-2,0,0,0,0,0,0});
        roots.push_back({-1,0,0,0,0,0,0,6});
    }else{if(r.x==-1)r.t0=6;roots.push_back(r);}
    assert(!roots.empty());
    auto g=make_unique<Grid>();
    Search s;s.debug=true;
    for(int i=argc>5?atoi(argv[5]):0;i<n;i++){
       s.level=i;
       auto next=make_unique<Grid>();
       s.calls=s.merged=0;
       s.trace=argc>6&&i+1==n;
       auto q=s.compute(roots,ladder.at(i),h,g->p.x?g.get():nullptr,next.get());
       g=move(next);
       istringstream stream(challenge);
       int test_count=0,m;
       while(stream>>r.t0>>m>>r.x>>r.atk>>r.boost>>r.move>>r.wsr>>r.life>>r.st){
           assert(s.last&&m+r.t0<=h);
           Search test;test.level=i;test.audit(test_count++,m,r,ladder.at(i),g.get(),stream);
       }
       cout<<i<<" first "<<s.last<<" cells "<<q.total<<" peak "<<q.peak<<" keep "<<q.alive<<" visits "<<s.calls<<" accepted "<<s.merged<<" digest "<<q.digest<<" traced "<<test_count<<endl;
       if(!s.last)break;
    }
}
