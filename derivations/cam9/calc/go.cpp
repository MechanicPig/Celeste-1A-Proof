#include "t.inc"
struct Log {
 int tick=0,exit=0,west=0,before=0,readers=0,
     near=0,after=0,far=0,head=0,shaft=0,farDanger=0;
 int peak=0,bank=0,whole=0,high=0,free=0,n=0,goU=0,prior=0;
} g;
int stop=0;
static bool hit(int st,int key,A a){
    int x=key%W+3544,h=2192-key/W%Y;
    if(!g.tick)return false;
    if(st==2){
        if(x>=3883||x<=3557){
            g.farDanger=max(h,g.farDanger);
            if((x>=3883&&(h>2138||h<2128))||(x<=3557&&(h>2058||h<2040)))g.free++;
            return true;
        }
        return false;
    }
    if(st!=0)return false;
    g.whole=max(g.whole,h);g.readers++;
    if(x<3564||x>3876){
        if((x<3564&&(h>2065||h<2032))||(x>3876&&(h>2145||h<2120)))g.high++;
        return true;
    }
    if(x<=3612){
        if(h>=2187)g.west++;
        g.near=max(g.near,h);
    }
    if(x>=3613)g.after=max(g.after,h);
    if(x>=3676)g.far=max(g.far,h);
    if(x>=3805)g.head=max(g.head,h);
    if(x>=3812&&x<=3828){
        g.shaft=max(g.shaft,h);
        if(h>=2187){
            g.exit++;
            if(!stop)stop=g.tick;
            return true;
        }
    }
    g.peak=max(g.peak,int(a.r));g.bank=max(g.bank,int(a.sr));
    g.n=max(g.n,int(a.tow));
    return false;
}
static void eastern(int,int,int,int,A){}
static bool margin(int,int){return false;}
static void bump(int){g.before++;}
void readmap(Game& a,int t);
int main(int argc,char**argv){
    require(argc==7,"map budget x hi speed options");
    ifstream in(argv[1]);Map m;m.read(in);
    int n=atoi(argv[2]),xe=atoi(argv[3]),h=atoi(argv[4]),v=atoi(argv[5]),opt=atoi(argv[6]);
    require(m.by==-2192&&m.bx==3544&&n<=51,"room");
    auto obj=make_unique<Game>(m,n,32|8527940);
    auto &p=*obj;
    p.start.exact=p.prepared.exact=p.swept.exact=p.bridge.exact=true;
    p.prepared.stage=1;p.swept.stage=2;p.bridge.stage=3;p.first=1;p.pilot=opt;
    p.seed(in,xe,h,v);
    while(p.tick<n){
        g={};g.tick=p.tick+1;
        p.advance();
        cout<<g.tick<<' '<<g.exit<<' '<<g.west<<' '<<g.before<<' '<<g.readers<<' '
        <<g.near<<' '<<g.after<<' '<<g.far<<' '<<g.head<<' '<<g.shaft<<' '
        <<g.farDanger<<' '<<g.peak<<' '<<g.bank<<' '<<g.whole<<' '<<g.high<<' '<<g.free<<' '
        <<g.n<<' '<<p.start.list.size()<<' '<<p.rows<<'\n';
        if(stop&&(opt&1))break;
        require(!p.won,"ceiling");
    }
}
