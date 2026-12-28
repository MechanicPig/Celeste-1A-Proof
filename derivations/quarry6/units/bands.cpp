#include "t.inc"
#include <map>
struct Log {
    int read=0,bx=1616,by=-1248,total=0,cut=0,raw=0,mx=0,top=0,dull=0,pre=0,east=0;
    int low=0,late=0,first=0;
    size_t seeds=0; bool six=false;
    map<int,A> writes;
    void start(int t){read=t;writes.clear();cut=mx=top=dull=raw=pre=east=low=late=0;}
}o;
static bool margin(int x,int f){return x+o.bx<1699&&f+o.by<=-1124;}
static void bump(int){}
static void eastern(int x,int,int distance,int r){
    if(r==HI)o.east=max(o.east,x+distance);
}
static bool hit(int stage,int key,A){
    if(!o.read)return false;
    int x=key%W+o.bx,y=key/W%Y+o.by;
    if(!stage&&x>=1699&&!o.first)o.first=o.read;
    if(stage==1&&x>=2005)o.pre++;
    if(y<=-1243)o.late++;
    return false;
}
struct Cut{int x,v,s;};
Cut caps[84];
static bool send(int x,int f,int q,A p){
    if(x+o.bx<2005)return false;
    o.raw++;
    require(x+o.bx<=2035,"width on delivery");
    int h=-o.by-f;
    if(h>=1206)o.cut++;
    if(h<=1210){
        // Keep even vertically impossible proposals for the geometric guard.
        int a=max(2012,x+o.bx);
        o.mx=max(o.mx,a);o.top=max(o.top,h);o.low=max(o.low,2000-h);
        o.dull=max(o.dull,(int)max({p.r,p.l,p.sr,p.sl}));
        // The player receives full stock on crossing. Zero remainder,
        // round vx/vy on the receiving side. Delay the stock conversion
        // and direction-ambiguous ground/cap variants until then.
        if(normal(q)&&!stock(q))q++;
        int slot=(q*3+(flat(q)?p.leg:0));
        int key=(a-2012)*300*256+(h-1000)*256+slot;
        require(h>=1000&&h<1300&&slot>=0&&slot<256,"coordinate range");
        o.writes[key].grow(p);
        require(h>=1128,"bottom");
        auto &u=caps[h-1128];
        u.x=max(u.x,a);u.v=max({u.v,int(p.r),int(p.l)});
        u.s=max({u.s,int(p.sr),int(p.sl)});
    }
    return true;
}

static void fill(Game& g,char k){
    Map& m=g.m;
    auto send=[&](int x,int y,int q,A a){
        int i=x-m.bx,f=y-m.by;
        require(i>=LO&&i<=HI&&f>=m.foot&&f<=m.sy,"source bounds");
        if(g.at(i,f).inside)return;
        g.start.add(adr(i,f,q),a);o.seeds++;
    };
    A p{};p.down=p.cred=p.rx=p.lx=500;
    if(o.six){
        if(k=='R'||k=='H'||k=='L'){
            p.clk=12;
            if(k!='H')send(1312,-1040,1,p);
            if(k!='L')send(1304,-1120,1,p);
        }else{
            require(k=='A'||k=='W'||k=='I',"normal entry");
            p.clk=1;p.lease=12;
            if(k!='W')p.attack=18;
            if(k!='A'){p.saveR(INF);p.saveL(INF);}
            for(int x=1308;x<=1324;x++)for(int y=-1036;y<=-1033;y++)send(x,y,36,p);
        }
    }else{
        if(k=='r'){p.clk=12;send(1624,-1128,1,p);return;}
        require(k=='d'||k=='f'||k=='g',"drop");
        p.down=p.cred=p.rx=p.lx=1000;
        p.r=p.l=INF;p.saveR(INF);p.saveL(INF);
        p.attack=p.hot=p.late=18;p.lease=12;p.grace=5;
        for(int x=1620;x<=1698;x++)for(int y=-1123;y<=(k=='d'?-1116:-1119);y++){
            p.clk=12;
            for(int q=0;q<79;q++){
                if(q>=53&&q<59)continue;
                A a=p;
                if(k=='g'&&y>-1123&&q!=1&&!flat(q))continue;
                if(normal(q)){
                    if(!stock(q))continue;
                    if(q==1)a.fall=240;
                    send(x,y,q,a);
                }else{
                    a.clk=17+age(q);
                    if(q==2||up(q)||(stuck(q)&&q<69))a.clearWall();
                    if(up(q)||(stuck(q)&&q<69))a.r=a.l=0;
                    send(x,y,q,a);
                    if(flat(q)){
                        a.leg=1;a.fall=170;send(x,y,q,a);
                        a.leg=2;a.fall=240;a.r=a.l=0;a.clearWall();send(x,y,q,a);
                    }
                }
            }
        }
    }
}

int main(int argc,char**argv){
    require(argc==4,"map horizon payload");
    ifstream in(argv[1]); Map m;m.read(in);
    int n=atoi(argv[2]);require(1<=n&&n<=140,"days");
    ofstream out(argv[3],ios::binary);
    auto ptr=make_unique<Game>(m,n,32);
    Game&g=*ptr;g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.prepared.exact=g.swept.exact=false;
    fill(g,'f');
    cout<<n<<' '<<o.seeds<<' '<<g.start.list.size()<<endl;
    while(g.tick<n){
        o.read=g.tick+1;g.advance();
        require(!o.east&&!o.pre&&!o.late,"incomplete cap");
        int k=o.writes.size();
        cout<<o.read<<' '<<k<<' '<<o.cut<<' '<<o.raw<<' '<<o.first<<' '<<o.mx<<' '
            <<o.top<<' '<<o.low<<' '<<o.dull<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<endl;
        if(o.read>=123)for(int j=0;j<=82;j++){
            auto &u=caps[j];
            cout<<"c "<<o.read<<' '<<1128+j<<' '<<u.x<<' '<<u.v<<' '<<u.s<<'\n';
        }
    }
}
