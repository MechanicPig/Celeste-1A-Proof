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
