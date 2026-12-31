"""Longer first-crossing windows. See the existing sources in crosskern."""
from . import crosskern as ck, network, weir
from .pier import replace
from .store import raw, require, manifests

PRESS = ("initial","wave","landward")
PRESSURE = dict(zip(PRESS,("tind","waved","sead")))
ABOVE = ("west","low","again")


def book():
    return manifests()["linchpin6"]["tasks"]


def copy(k):
    return raw(book()[k]["kernel"]).decode("ascii")


def west(k):
    # Same narrow 34 roots, including both marker values and all old rights.
    return replace(copy(k),"constexpr char entryType='D';","constexpr char entryType='W';")


def entry(k):
    if k=="low":
        return copy("tinl")
    if k=="west":
        s = west("west")
        require(s.count("day<38")==3,"west alarms changed")
        s = s.replace("day<38","day<42")
        return replace(s,'void settle(int x,int y,int q,Sky a){','''void settle(int x,int y,int q,Sky a){
    if(37<=x&&x<=99&&y<=130&&y>=73&&day<28)early(x,y,q,a);
''')
    require(k=="again","new visit")
    s = ck.kernel(network.networks(),"rise5")
    s = weir.splice(s,'void launch(){','#ifndef PROFILE','''void launch(){
    Sky a{};a.either();a.charged=1;a.clk=12;a.zeroX();a.zeroY();
    src->put(address(24,120,N,a,0),a,0);
}
''')
    s = replace(s,'if(x<99&&y<=124)return;', 'if(y>=125||x>=44)early(x,y,q,a);')
    return replace(s,'for(day=1;day<=stopAt;day++){','for(day=1;day<=3;day++){')


# Remove only bitwise duplicates. Preserve every nonidentical contributing
# state and all four integer fields, including its original crossing date.
BASE=r'''struct Inbox{
    int t,x,y,q; Sky a;
    bool operator<(const Inbox &b)const{
        return bit_cast<array<K,8>>(*this)<bit_cast<array<K,8>>(b);
    }
    bool operator==(const Inbox &b)const{
        return bit_cast<array<K,8>>(*this)==bit_cast<array<K,8>>(b);
    }
};
static_assert(sizeof(Inbox)==64);
ofstream ports("port",ios::binary);
vector<Inbox> pending;
void markPort(int x,int y,int q,Sky a){
    pending.push_back({day,x,y,q,a});
}
size_t sent=0;
void settleInbox(){
    if(!pending.size())return;
    auto n=pending.size();
    sort(pending.begin(),pending.end());
    pending.erase(unique(pending.begin(),pending.end()),pending.end());
    size_t h=pending.size();sent+=h;
    cout<<"alarm "<<day<<" "<<n<<" "<<h<<endl;
    ports.write((char*)pending.data(),64*h);req(ports.good(),"port write");
    pending.clear();
}
'''

def later(net,k):
    s = ck.seed(net,k)
    s = replace(s,ck.WRITE,BASE)
    s = replace(s,'        drive();','        drive();settleInbox();')
    s = replace(s,'    cout<<"Cleared "',
                '    ports.close();req(ports.good(),"flush");cout<<"Unique "<<sent<<endl;\n    cout<<"Cleared "')
    first = str({"A":126,"W":130}[k])
    return replace(s,'    markPort(x,y,q,a);','''    req(x>=364&&x<=412&&y>=117&&y<=121,"non-K alarm");
    if(day>='''+first+''')markPort(x,y,q,a);''')


def source(net,k):
    if k in ABOVE:
        return entry(k).encode("ascii")
    if k in PRESS:
        return west(PRESSURE[k]).encode("ascii")
    return later(net,k).encode("ascii")
