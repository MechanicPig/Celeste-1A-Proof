#include "warp.inc"
struct Observer{
    int t=0,first=0,high=0,crown=0,xmin=9988,xmax=0,north=0,top=0,shaft=0,gate=0,limit=0;
    int stock=0,cast=0,maxVy=0,upper=0;
    long long keys=0;
} m0;
static bool hit(int stage,int key,A p){
    if(stage||!m0.t)return false;
    int x=key%W+3672,y=key/W%Y-2416,q=key/N;
    m0.xmax=max(x,m0.xmax);
    m0.north=max(-y,m0.north);
    if(y<=-2343&&!m0.high)m0.high=m0.t;
    if(y<=-2339&&x<=3828&&!m0.crown)m0.crown=m0.t;
    if(m0.crown&&y>-2296)m0.xmin=min(m0.xmin,x);
    if(x>3744&&m0.limit>0&&m0.t>m0.limit-46)return true;
    if(x<=3744){
        m0.shaft=max(-y,m0.shaft);
        if(y<=-2320&&!m0.gate)m0.gate=m0.t;
        if(m0.first&&m0.t>m0.first)return false;
        if(!m0.first)m0.first=m0.t;
        m0.top=max(m0.top,-y);
        m0.upper=max(m0.upper,-y*1000+int(p.cred)-500);
        if(stock(q)||p.clk>=16)m0.stock=max(m0.stock,-y);
        if(up(q)||q==2)m0.cast++;
        m0.keys++;
        return !m0.limit;
    }
    return false;
}
int main(int argc,char**argv){
    require(argc==5||argc==6,"grid lane mode through [file]");
    ifstream src(argv[1]);Map m;m.read(src);
    int through=atoi(argv[4]),mode=atoi(argv[3]);char k=argv[2][0];
    require(through>0&&through<=150&&m.bx==3672&&m.by==-2416&&mode>=0&&mode<=9,"grid");
    if(mode>=5)m0.limit=(mode==9||mode==6?-1:through);
    require(k=='I'||k=='R'||k=='A'||k=='U',"source");
    auto ptr=make_unique<Game>(m,through,32+(mode==1?16:0)+(k=='R'?0:256)+(mode==3?128:0)+(mode==4?512:0));
    Game& g=*ptr;
    if(mode==7||mode==8)g.mode|=131072|8388608;
    g.prepared.stage=1;g.swept.stage=2;
    if(argc==6){
        g.mode|=(mode==1?2097152:0);
        if(mode==4)g.mode=(32|256|131072|8388608|4096);
        ifstream test(argv[5]);require(bool(test),"specimens");g.probes(test);
        require(test.eof(),"partial probes");return 0;
    }
    g.start.exact=g.prepared.exact=g.swept.exact=(mode>=2&&mode!=6&&mode!=8);
    A a{};a.rx=a.lx=a.cred=a.down=500;a.clk=1;a.lease=12;
    if(k=='R'){
        a.clk=12;g.start.add(adr(m.sx,m.sy,1),a);
    }else{
        if(k!='U')a.attack=18;
        if(k!='A'){a.saveR(INF);a.saveL(INF);}
        for(int x=m.left;x<=m.right;x++)g.start.add(adr(x,m.foot,36),a);
    }
    vector<array<int,15>> out;
    while(g.tick<through&&!g.won&&(!m0.first||m0.limit)){
        m0.t=g.tick+1;
        g.advance();require(!g.won||m0.limit,"reached directly");
        out.push_back({g.tick,m0.xmax,m0.north,m0.high,m0.crown,m0.xmin,m0.first,m0.top,m0.upper,m0.stock,m0.cast,int(g.start.list.size()),m0.shaft,m0.gate,int(g.won)});
    }
    cout<<int(k)<<" "<<mode<<" "<<through<<" "<<g.rows<<" "<<m0.keys<<endl;
    for(auto &v:out){for(int x:v)cout<<x<<' ';cout<<endl;}
}
