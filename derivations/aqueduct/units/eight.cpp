#include "kernel.inc"
struct Trace{
    int t=0,sense=0,hop=0,gate=0,far=0,north=0,high=0,rise=0,handoff=0,free=0;
    int64_t events=0;
    int highClimb=0,face=0,base=0,ever=0,near=0,warm=0;
    int spring=0,cold=0,hanging=0;
} g;
static bool hit(int stage,int key,A p){
    if(!g.t)return false;
    int x=2696+key%W,h=1856-key/W%Y,q=key/N;
    if(!stage){
        if(h>=1794&&x>=2804&&x<=2828&&!g.hanging)g.hanging=g.t;
        if(x>=2933&&x<=2955&&h>=1670&&h<=1683){
            if(!g.spring)g.spring=g.t;
            if(!locked(q)&&!up(q)&&!diag(q)&&!g.cold)g.cold=g.t;
        }
        if(h>=1732&&normal(q)&&rate(q)<=3&&!g.highClimb)g.highClimb=g.t;
        if(h>=1732&&normal(q)&&rate(q)<=3&&x>=2802&&x<=2830&&!g.face)g.face=g.t;
        if(h>=1732&&normal(q)&&!locked(q)&&!g.ever)g.ever=g.t;
        if(h>=1732&&normal(q)&&!locked(q)&&x>=2802&&x<=2830&&!g.near)g.near=g.t;
        if(h>=1734&&normal(q)&&rate(q)<=3&&(x==2804||x==2828)&&!g.warm)g.warm=g.t;
        if(h==1800&&x>=2805&&x<=2827&&!g.base)g.base=g.t;
        if(x>=2804&&x<=2828&&h>=1734&&!g.sense)g.sense=g.t;
        if((x==2804||x==2828)&&h>=1794&&h<1800&&normal(q)&&rate(q)<=3&&!g.hop)g.hop=g.t;
        if(h>=1808&&x>=2892&&!g.rise)g.rise=g.t;
        if(h>=1808&&x>=2892)g.free=max(g.free,x);
        g.north=max(g.north,h);
    }
    if(x>=2892){
        if(!g.gate)g.gate=g.t;
        g.high=max(g.high,h);
    }
    g.far=max(g.far,x);
    if(x>=3013){
        g.events++;
        if(!g.handoff)g.handoff=g.t;
        return true;
    }
    (void)p;
    return false;
}
int main(int argc,char**argv){
    require(argc==7,"grid grid lane steps flags date");Map m;ifstream f(argv[1]);m.read(f);
    int n=atoi(argv[4]),mode=atoi(argv[5]),first=atoi(argv[6]);
    char lane=argv[3][0];
    auto start=[&](int index){
        Map v;ifstream a(argv[index]);v.read(a);
        auto e=make_unique<Game>(v,n,mode);e->prepared.stage=1;e->swept.stage=2;
        e->start.exact=e->prepared.exact=e->swept.exact=(mode&262144);
        return e;
    };
    auto e=start(first==1?2:1);
    A z{};z.rx=z.lx=z.cred=500;z.clk=1;z.lease=12;
    if(lane=='D'||lane=='N'||lane=='F'){
        z.clk=12;z.hot=18;z.attack=18;z.late=6;z.grace=5;
        z.rx=z.lx=z.cred=1000;z.r=z.l=INF;z.saveR(INF);z.saveL(INF);
        for(int x=2877-2696;x<=3004-2696;x++)for(int f=1856-1754;f<=195;f++){
            if(e->at(x,f).inside)continue;
            for(int k=0;k<Q;k++){
                if(k>=53&&k<=58)continue;
                A a=z;if(!normal(k))a.clk=17+age(k);
                if(lane=='D'&&(up(k)||k==2||(k>=59&&k<69))&&x+2696>2894)continue;
                if(lane!='F'&&(up(k)||(k>=59&&k<69))){a.r=a.l=0;a.clearWall();}
                if(lane!='F'&&hot(k)){a.r=a.l=240;a.clearWall();a.saveL(240);a.saveR(240);}
                a.late=18;
                e->swept.add(adr(x,f,k),a);
            }
        }
    }else if(lane=='E'){
        z.clk=12;z.hot=18;z.attack=18;z.late=6;z.grace=5;
        z.rx=z.lx=z.cred=1000;z.r=z.l=INF;z.saveR(INF);z.saveL(INF);
        for(int x=2892-2696;x<=3004-2696;x++)for(int f=1856-1759;f<=195;f++){
            if(e->at(x,f).inside)continue;
            for(int k=0;k<Q;k++){
                if(k>=53&&k<=58)continue;
                A a=z;if(!normal(k))a.clk=17+age(k);
                e->start.add(adr(x,f,k),a);
            }
        }
    }else if(lane=='R'){
        z.clk=12;e->start.add(adr(m.sx,m.sy,1),z);
    }else if(lane=='W'){
        z.r=z.l=289;z.rx=z.lx=z.cred=1000;z.clk=6;
        z.saveR(337);z.saveL(337);e->tick=5;
        for(int i=m.left;i<=m.right;i++)
            for(int y=m.foot-12;y<=m.foot;y++)
                for(int q:{1,36,38,40,42,44})e->start.add(adr(i,y,q),z);
    }else{
        if(lane!='U')z.attack=18;
        if(lane!='A'){z.saveL(INF);z.saveR(INF);}
        for(int i=m.left;i<=m.right;i++)e->start.add(adr(i,m.foot,36),z);
    }
    vector<array<int,14>> out;
    while(e->tick<n&&!g.handoff&&!e->won){
        if(first>1&&e->tick==first-1){
            auto b=start(2);swap(e->cells,b->cells);swap(e->m,b->m);
            e->start.all();e->prepared.all();e->swept.all();
        }
        g.t=e->tick+1;
        e->advance();
        out.push_back({g.t,g.sense,g.hop,g.gate,g.far,g.north,g.high,g.rise,g.free,g.handoff,int(e->won),g.spring,g.hanging,g.cold});
    }
    cout<<int(lane)<<" "<<n<<" "<<mode<<" "<<first<<" "<<e->rows<<" "<<g.events<<" "<<g.highClimb<<" "<<g.face<<" "<<g.base<<" "<<g.ever<<" "<<g.near<<" "<<g.warm<<" "<<g.spring<<" "<<g.cold<<endl;
    for(auto &v:out){for(int k:v)cout<<k<<" ";cout<<endl;}
}
