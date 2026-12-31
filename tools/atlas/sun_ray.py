"""Independent continuation from the two sets left on read 53.

The proposed even-page restriction is data. Neither the search for it nor
its compression has to be trusted: mark *any* unsupported ancestor and
refuse a single marked crossing, even one the tariff would have rejected.
"""
from . import crossbar as cb, crosskern as ck, sun_pair, weir
from .pier import replace
from .store import raw, require


def buckets(net,fine):
    k = "sea" if fine else "north"
    src = raw(net["strake6a"]["jobs"][k]["programs"]["source"]["kernel"]).decode("ascii")
    a = src[src.index("K address("):src.index("int X(K k)")]
    a = replace(a,"K(bool(a.ground))","K(bool(a.ground&1))")
    if not fine:
        return replace(a,"    return key;",'''    if(channel>1150&&x>150&&y<190){
        key|=K((a.r+30000)/140%31)<<42;
    }
    return key;''')
    a = replace(a,'if((x>=192&&y<=127&&channel>=1190)||(x>=250&&channel>=1430))',
                 'if((x>=142&&y<=154&&channel>=890)||(x>=240&&channel>=1180))')
    return replace(a,"    key|=K(inlet)<<63;",'''    if(day>=55 && x>=96 && (channel>=600||(x<=195&&y<=145&&channel>=580))){
        K v=0;
        auto mix=[&](int val){v=v*0x9e3779b97f4a7c15ULL+K(val);};
        mix(a.leg*2+a.i1);mix(a.jump);mix(a.half);mix(a.high);mix(a.clk);
        mix(a.ax/410);mix(a.ay/410);mix(a.r/30);mix(a.l/64);
        mix(a.wr[0]/100);mix(a.wr[2]/100);mix(a.u/500);mix(a.d/500);
        mix(a.attack);mix(a.hop);mix(a.refund);mix(a.extra/5);
        v*=0xb47693179b418d69ULL;
        key=(key&(((K(1)<<30)-1)|(~K(0)<<57)))|((v>>37)<<30);
    }
    key|=K(inlet)<<63;''')


HIT = r'''long long exits=0,tainted=0;
void early(int x,int y,int q,Sky a){
    (void)q;(void)a;
    if(FINE||parent){
        cerr<<"unexpected transfer "<<day<<" "<<x<<" "<<y<<endl;
        exit(7);
    }
    ++exits;
}

'''


BODY = r'''
struct Packet{int t,x,y,q;Sky a;};
static_assert(sizeof(Packet)==80&&offsetof(Packet,a)==16);
int main(int argc,char**argv){
    req(argc==5,"args");
    ifstream f(argv[1]);make_board(f);
    mode=64;history=false;day=53;inlet=0;stopAt=160;
    Tank t1,t2;src=&t1;dst=&t2;
    ifstream in(argv[2],ios::binary);
    Packet a;
    int count=0;
    while(in.read((char*)&a,sizeof(a))){
        req(a.t==53&&a.x>=20&&a.x<240&&!a.a.kick,"residual");
        src->put(address(a.x,a.y,a.q,a.a,0),a.a,0);
        ++count;
    }
    req(in.eof()&&!in.gcount()&&count==434,"not both residuals");
    inL.init(argv[3]);warrant.init(argv[4]);
    for(day=54;day<=110;day++){
        if(day<=63)inL.load();
        if(FINE?day<110:day>54)warrant.load();
        size_t n=src->z.size();
        drive();swap(src,dst);
        int high=0,cap=0,hl=0,pass=0,lost=0;
        for(auto &z:src->z){
            auto x=X(z.id),y=Y(z.id),q=phase(z.id);
            if((day<=63&&day%3==0&&!inL.limit(x,y,q,z.a))||
               (FINE&&day<110&&day%2==0&&!warrant.limit(x,y,q,z.a))){
                z.a.leg=z.a.i1=0;lost++;continue;
            }
            high=max(high,x);
            if(y<=120)hl=max(hl,x);
            if(z.a.charged)cap=max(cap,x);
            pass++;
        }
        cout<<day<<" "<<n<<" "<<pass<<" "<<lost<<" "<<high<<" "<<hl<<" "<<cap
            <<" "<<gauge[9]<<" "<<tainted<<" "<<exits<<endl;
    }
    req(warrant.input.peek()==EOF&&inL.input.peek()==EOF,"unused pages");
    req(FINE?(!tainted&&!exits):(tainted&&exits),"power");
    cout<<"Accepted "<<count<<" "<<tainted<<" "<<exits<<endl;
}
'''


def build(net,fine):
    # R beyond both cutoffs is a separate sweep. No P post, previous
    # terminal answer, compressed predecessor graph or static comparison.
    code = sun_pair.build(net,"north").decode("ascii")
    s = code.split("namespace R{")[1]
    s = s[:s.index("\nvoid launch()")]
    s = weir.splice(s,"K address(","int X(K k)",buckets(net,fine))
    s = weir.splice(s,"void early(","void census(",HIT)
    s = weir.splice(s,'    req(!inlet,"early refill");','    if(x>=405){','')
    s = weir.splice(s,'    req(20<=x&&x<240,"shadow range");','    if(y>=240)return;',
                    '    req(x>=20,"western escape");\n')
    s = replace(s,'int n=stopAt-day+56;', 'int n=110-day;')
    # day 54 is not a communication boundary for this traversal.
    s = weir.splice(s,'    if(day==stopAt){','    if(x>=99)census(0,x);','''    if(day<=63&&day%3==0&&!inL.allowed(x,y,q,a))return;
    if(FINE&&day<110&&day%2==0&&!warrant.allowed(x,y,q,a))return;
''')
    s = weir.splice(s,'                if(a.r+a.wr[0]/2+a.ay/10+a.u/10>b.score){',
                    '                req(b.a.grace==a.grace','                b.prev|=prev;\n')
    s = replace(s,'        parent=i;inlet=k>>63;bank(','''        parent=z.prev;
        if(!FINE&&day>54&&(day-1)%2==0&&
           !warrant.includes(stamp(X(k),Y(k),phase(k),z.a),z.a))parent=1;
        tainted+=parent;
        inlet=k>>63;bank(''')
    require(s.count('K k=z.id;parent=z.prev;inlet=k>>63;')==2,"residual propagation")
    require("if(!z.a.i1&&!z.a.leg)continue;" in s and
            "v.d" in s and "stopAt=160" in BODY,"inconsistent tail")
    # Keep the old motion and collision code, including the true inlet
    # flag after refill. The unused arc recorder is never turned on.
    return ("#include <bits/stdc++.h>\n#include <smmintrin.h>\n#define FINE "+
            str(int(fine))+"\n"+s+BODY).encode("ascii")
