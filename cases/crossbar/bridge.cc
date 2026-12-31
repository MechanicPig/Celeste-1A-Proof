// P = original dated controller (one query); R = short live shadow.
// Each post is AFTER the body step. No date is inferred from a coordinate.
using namespace R;
struct Port { int t,x,y,q; Sky a; };
static_assert(sizeof(Port)==64 && offsetof(Port,a)==16);
static_assert(std::endian::native==std::endian::little);
static_assert(sizeof(P::Sky)==sizeof(Sky));

static constexpr int WIDE=206, LOW=80, TOP=240;
int codeK(int x,int y,int q,Sky a){
    req(20<=x&&x<WIDE&&LOW<=y&&y<TOP&&q>=N&&q<=L,"area");
    req(a.mark<=1&&a.clk<=12&&a.grace<=5&&a.refund<=12,"clock");
    int k=q*32+(dash(q)?a.clk:0)+16*a.mark;
    return x+WIDE*(y-LOW+(TOP-LOW)*k);
}
bool same(Sky a,Sky b){
    if(CB_TRIPLE){
        if(a.grace!=b.grace)return false;
        if(a.refund==12&&b.refund&&b.refund!=12)return false;
    }
    return a.covers(b);
}

struct Options {
    vector<int> head,touched,link;
    vector<Sky> all;
    Options():head(WIDE*(TOP-LOW)*320,-1){}
    void enter(int x,int y,int q,Sky a){
        a.ground=0;  // P overwrites it before use, irrespective of maxFall.
        int i=codeK(x,y,q,a);
        int j=head[i];
        if(j<0)touched.push_back(i);
        for(;j>=0;j=link[j])if(same(all[j],a))return;
        link.push_back(head[i]);
        head[i]=int(all.size());
        all.push_back(a);
    }
    void read(P::Tank& t){
        for(int k:touched)head[k]=-1;
        touched.clear();all.clear();link.clear();
        for(auto &z:t.z){
            int x=P::X(z.id),y=P::Y(z.id);
            if(x>=WIDE||y<LOW)continue;
            Sky a=bit_cast<Sky>(z.a);
            if(a.kick&128)continue;
            enter(x,y,P::phase(z.id),a);
        }
    }
    // The only coordinate we allow to be covered by a union of intervals
    // is horizontal velocity. Every other field must cover the whole box.
    // Equality at a common endpoint is allowed. A one-unit gap is NOT.
    int ok(int x,int y,int q,Sky a)const{
        int i=codeK(x,y,q,a);
        a.ground=0;
        if(CB_TRIPLE)a.hop=a.hop?2:(a.refund?1:0);
        for(int j=head[i];j>=0;j=link[j])if(same(all[j],a))return 1;
        int covered=-a.l;
        for(;;){
            int last=covered;
            for(int j=head[i];j>=0;j=link[j]){
                auto b=all[j];
                if(-b.l>covered||b.r<=covered)continue;
                b.r=a.r;b.l=a.l;
                if(same(b,a))covered=all[j].r;
            }
            if(last==covered)return 0;
            if(covered>=a.r)return 2;
        }
    }
};

// The data are NOT restricted to equality in the old Casement bound.
// All earlier alarm records, including the A records at 121, are read.
constexpr int SCALE=5;
void intro(vector<Port>& inputs,string file,int first,bool root){
    ifstream f(file,ios::binary);req(f.good(),"head");
    Port z;
    while(f.read((char*)&z,sizeof z)){
        if(root){
            req(first<=z.t&&z.t<first+SCALE,"unexpected first date");
            z.t-=first+SCALE;
            req(z.x>=364&&z.x<=412&&117<=z.y&&z.y<=121,"unexpected K");
            z.x-=320;z.y+=8;
            req(!z.a.refund&&!z.a.hop&&!z.a.kick,"initial clocks");
        }else{
            req(z.t>=0&&z.t<64&&z.t>=first,"date");
            first=z.t;
        }
        inputs.push_back(z);
    }
    req(f.eof()&&!f.gcount(),"truncated");
}

void control(){
    Options b;
    Sky p{};p.r=20;p.l=30;p.leg=1;p.by=3552;
    auto l=p,r=p; l.r=4;r.l=-5;
    b.enter(66,129,N,l);b.enter(66,129,N,r);
    req(!b.ok(66,129,N,p),"gap");
    l.r=5;l.by=2;b.enter(66,129,N,l);
    req(!b.ok(66,129,N,p),"credit");
    l.by=p.by;b.enter(66,129,N,l);
    req(b.ok(66,129,N,p)==2,"closed interval");
    auto v=p;v.mark=1;
    req(!b.ok(66,129,N,v),"delayed multiplier");
    v=p;v.wl[3]=1;
    req(!b.ok(66,129,N,v),"old speed");
    v=p;v.i1=1;
    req(!b.ok(66,129,N,v),"short body");
    v=p;v.clk=6;
    b.enter(66,129,S,v);v.clk=5;
    req(!b.ok(66,129,S,v),"dash age");
    if(CB_TRIPLE){
        auto w=p;w.hop=1;w.refund=12;
        b.enter(71,129,N,w);
        w.refund=11;w.hop=0;
        req(!b.ok(71,129,N,w),"older refund");
        w.refund=12;
        req(b.ok(71,129,N,w)==1,"just opened");
        w.hop=1;req(!b.ok(71,129,N,w),"pending hop");
        w=p;w.grace=5;b.enter(71,128,N,w);
        req(!b.ok(71,128,N,p),"lost grace");
    }
}

int main(int argc,char**argv){
    req(argc==5,"args");
    int end=atoi(argv[2]);
    req(end>0&&end<=48&&end<CB_WINDOW,"window");
    control();
    bool root=string(argv[4])=="first";
    vector<Port> inputs;
    if(root){intro(inputs,"SilkA",121,true);intro(inputs,"SilkW",125,true);}
    else intro(inputs,argv[4],0,false);
    req(!inputs.empty(),"supply");
    stable_sort(inputs.begin(),inputs.end(),[](auto&a,auto&b){return a.t<b.t;});
    ofstream fo("catches",ios::binary);req(fo.good(),"out");

    ifstream f(argv[1]);make_board(f);
    stopAt=160;mode=64;history=false;day=0;inlet=0;
    Tank rt,rn;src=&rt;dst=&rn;
    P::day=0;P::inlet=0;P::stopAt=CB_WINDOW;P::mode=64;P::history=false;
    ifstream fp("cells");P::make_board(fp);
    P::Tank pt,pn;
    P::src=&pt;P::dst=&pn;P::launch();
    Options book;book.read(*P::src);
#if CB_PAGES
    P::inL.init(argv[3]);
#else
    if(string(argv[3])!="-"){
        P::readLens.open(argv[3],ios::binary);req(P::readLens.good(),"guide");
        P::liveMask.resize(P::floorSize);
    }
#endif
    size_t paid=0,added=0,skipped=0;
    for(int i=root?-SCALE:0;i<=end;i++){
        if(i>0){
            P::day=i;
#if CB_STRAKE
            P::restrictL(*P::src);
#endif
            P::drive();req(P::victory<0,"old early escape");
            swap(P::src,P::dst);
#if CB_REGISTER
            // This ONE static query permits a strictly earlier comparison.
            book.read(P::spent[0].cache);
#else
            book.read(*P::src);
#endif
        }
        day=i;
        while(paid<inputs.size()&&inputs[paid].t==i){
            auto &a=inputs[paid++];
            src->put(address(a.x,a.y,a.q,a.a,0),a.a,0);
        }
        size_t total=src->z.size(),num=0,miss=0,direct=0,split=0,loose=0;
        int east=0;
        for(auto &z:src->z){
            int x=X(z.id),y=Y(z.id),q=phase(z.id);
            req(20<=x&&x<WIDE&&LOW<=y&&y<TOP&&!(z.a.kick&128),"missed seam");
            if(y==129&&z.a.by>2)++loose;
            // R only asks for a necessary label. Never copy or charge
            // individual caps from a rich prior onto an unmatched R.
#if CB_PAGES
            if(i>0&&P::screen(i)&&!P::inL.allowed(x,y,q,bit_cast<P::Sky>(z.a))){miss++;continue;}
#else
            if(i>0&&!P::permitted(x,y,q,bit_cast<P::Sky>(z.a))){miss++;continue;}
#endif
            int kind=i<0?0:book.ok(x,y,q,z.a);
            if(kind){
                Port send{i,x,y,q,z.a};
                fo.write((char*)&send,sizeof(send));req(fo.good(),"catch");
                (kind==1?direct:split)++;added++;
                continue;
            }
            east=max(x,east);
            src->z[num++]=z;
        }
        src->z.resize(num);
        skipped+=miss;
        req(num+miss+direct+split==total,"account");
        cout<<i<<" "<<P::src->z.size()<<" "<<paid<<" "<<total<<" "<<num<<" "<<miss
            <<" "<<added<<" "<<east<<" "<<direct<<" "<<split<<" "<<loose<<endl;
        if(!num&&paid==inputs.size()){
            fo.close();req(fo.good(),"outcome");
            cout<<"Caught "<<paid<<" "<<added<<" "<<skipped<<" "<<i<<endl;
            return 0;
        }
        if(!num){src->wipe();continue;}
        if(i==end)break;
        day=i+1;drive();req(victory<0,"virtual overflow");swap(src,dst);
    }
    cerr<<"uncaught"<<endl;
    return 3;
}
