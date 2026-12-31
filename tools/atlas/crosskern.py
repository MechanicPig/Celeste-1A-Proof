"""Crossbar source assembly. The P controller is left intact up to its main."""
from __future__ import annotations

from . import weir
from .pier import replace
from .store import ROOT, raw, require

HERE = ROOT / "cases" / "crossbar"
RICH = ("bar", "dive", "north", "k7")
TRI = (*RICH, "union90")
BANK = tuple("bcdefg")
RISE = tuple(f"rise{i}" for i in range(6))
EARLY = tuple(f"early{i}" for i in range(6))
PORT = (*EARLY,"late")
STR = ("year", "union90", "panel6b", *RICH)
STEPS = BANK + RISE + PORT + STR
BASE = {"A":"awake", "W":"night"}
EDGE = {k:prev for path in (BANK+RISE, ("d",)+EARLY, ("b","late"), ("panel6b",)+RICH)
        for prev,k in zip(path, path[1:])}
TAIL = ("bands","total")


def group(k):
    require(k in STEPS or k in BASE or k in TAIL, "unknown Crossbar query")
    return ("casement6" if k in BASE else "quarry6" if k in TAIL else
            "ridge6c" if k in BANK else "portico6" if k in PORT else
            "vault6" if k in RISE else "strake6a")


def node(net,k):
    return net[group(k)]["jobs"]["spec"+k if k in BASE else k]


def kernel(net,k):
    return raw(node(net,k)["programs"]["source"]["kernel"]).decode("ascii")


def layout(s):
    # Serial interface: four int32s followed by 48 bytes. The last 16
    # bytes are semantic fields, NOT interchangeable between all queries.
    for a in ("enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};",
              "constexpr int Q=3600, XS=6, YS=60, HI=30000,",
              "int16_t r,l,u,d,ax,bx,ay,by;",
              "int16_t wr[4],wl[4];",
              "uint8_t clk,grace,mark,attack,jump,half,high,refund,hop,ground,charged,leg,kick,extra,i1,i2;"):
        require(s.count(a)==1, "Crossbar layout: "+a)


WRITE = """ofstream ports("port6",ios::binary);
void markPort(int x,int y,int q,Sky a){
    int code[4]={day,x,y,q};
    ports.write((char*)code,16);ports.write((char*)&a,48);
    req(ports.good(),"port");
}
"""


def seed(net,k):
    """Run spec from all the roots; only the LONG basic projection is used."""
    s = kernel(net,k)
    layout(s)
    s = weir.splice(s,"        if(day>43){","        infected+=","")
    s = weir.splice(s,"    if(argc>5","    if(argc>6","")
    s = weir.splice(s,"    req(open==43","    for(day=1;",'''    req(open==1&&close==stopAt&&support.empty()&&!liveMask.empty(),"period");
    for(auto &z:src->z){req(z.prev==1,"red origin");z.prev=open;}
''')
    s = replace(s,'req(atoi(argv[7])>1,"boundary");','req(atoi(argv[7])==1,"root");launch();')
    for f in ("c","a"):
        begin = "src->put(address(x,y,N,"+f+",0),"+f+","
        s = replace(s,begin+"0);",begin+"1);")
    s = replace(s,"    return key;",weir.GROUP+"    return key;")
    mark = 'void early(int x,int y,int q,Sky a){'
    return replace(s,mark,WRITE+mark+'\n    markPort(x,y,q,a);')


def late(net,k):
    # Quarry's accumulators are in the real (untranslated) clock.
    job = node(net,k)
    s = replace(kernel(net,k),'#include "t.inc"',raw(job["inputs"]["t.inc"]).decode("ascii"))
    old,new = (140,150) if k=="bands" else (224,238)
    s = replace(s,f'n<={old},"days"',f'n<={new},"days"')
    return s


def enclosure(s,name):
    require(s.count('#ifndef PROFILE')==1 and s.count('int main(')==1,"controller wrapper")
    s = s.split('#ifndef PROFILE')[0]
    heads, body = [],[]
    for row in s.splitlines():
        (heads if row.startswith("#include") else body).append(row+"\n")
    return ''.join(heads)+'\nnamespace '+name+'{\n'+''.join(body)+'\n}\n'


# Preserve the discrete key. Collisions in the optional subdivision merely
# coarsen a componentwise join. At every phase grace and fresh are separate.
BUCKET = """    if(x<150){
        K k=1;auto f=[&](int v){k=k*137+K(v);};
        f(a.r/120);f(a.l/130);f(a.wr[0]/150);f(a.d/901);f(a.ground>>3);
        f(a.u/901);f(a.clk/4);f(a.attack);f(a.i2);f(a.leg);f(a.i1);
        k*=0x9e3779b97f4a7c15ULL;
        key=(key&((1ULL<<30)-1))|((k>>44)<<30)|(K(a.kick>=128)<<62);
    }
    key=(key&~(K(31)<<55))|(K(a.grace)<<55)|(K(a.refund==12)<<58);
"""

CLOCK = """void bank(int x,int y,int q,Sky b){
    int f=int(b.ground)>>1;
    if(q!=N)f=0;
    else if(b.d>=160*YS)f=min(16,f+1);
    else f=max(0,f-1);
    b.ground=f<<1;"""


def shadow(net):
    s = kernel(net,"rise5")
    layout(s)
    # The maxFall credit is initially Casement's, never a fresh charge
    # invented at the cut. Only bit zero records the ground predicate.
    for v in "abv":
        s = s.replace(v+'.ground','('+v+'.ground&1)')
    s = replace(s,'(a.ground&1)=1;','a.ground|=1;')
    s = replace(s,'(a.ground&1)=0;','a.ground&=254;')
    s = replace(s,'        b.d=min(240*YS,int(p.d)+901);','''        int target=160*YS+300*(p.ground>>1)+1;
        b.d=min({240*YS,int(p.d)+901,max(int(p.d)-899,target)});''')
    s = replace(s,'void bank(int x,int y,int q,Sky b){',CLOCK)
    s = replace(s,'int mx=sign>0?a.r:a.l;',
                'int mx=sign>0?a.r:a.l;int low=max(0,-int(sign>0?a.l:a.r));')
    for old,new in [('max(1019,mx),1018','max(1019,mx),max(1018,low)'),
                    ('mul(max(1019,mx)),1221','mul(max(1019,mx)),max(1221,-mul(-low))'),
                    ('max(1440,mx),1440','max(1440,mx),max(1440,low)')]:
        s = replace(s,'speed(v,'+old+');','speed(v,'+new+');')
    s = replace(s,'    return key;',BUCKET+'    return key;')
    check = '                b.prev|=prev;b.a.join(a);'
    s = replace(s,check,'''                req(b.a.grace==a.grace&&(b.a.refund==12)==(a.refund==12),"colour");
'''+check)
    s = replace(s,'    int lo=-down(neg),hi=down(pos);','''    int lo=-down(neg),hi=down(pos);
    if(a.l<=0)lo=max(0,lo);
    if(a.r<=0)hi=min(hi,0);''')
    s = replace(s,'        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);',
                '''        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        b.r=cap(cl(b.r,(Q*d+a.bx+5)/10));b.l=cap(cl(b.l,(-Q*d+a.ax+5)/10));''')
    # Before date zero a return to high ground is NOT ruled out.
    s = replace(s,'if(x<99&&y<=124)return;', 'if(x<99&&y<=124&&day>=0)return;')
    s = replace(s,'if(y>=240||x<20)return;', 'req(y<240&&x>=20,"shadow range");')
    s = replace(s,'if(x<14)return;', 'req(x>=14,"shadow sweep");')
    s = replace(s,'if(b<12)continue;', 'req(b>=12,"shadow wall");')
    return s


def build(net,k):
    if k in BASE:
        return seed(net,k).encode("ascii")
    if k in TAIL:
        return late(net,k).encode("ascii")
    p = kernel(net,k)
    layout(p)
    n = int(node(net,k)["programs"]["source"]["args"][1])
    flags = dict(WINDOW=n, REGISTER=int(k=="year"), TRIPLE=int(k in TRI),
                 PAGES=int(k in RICH), STRAKE=int(k in STR and k!="year"))
    require(('b.hop==2' in p)==(k in TRI), "Crossbar tri-state")
    # Both original controllers are independent, with separate boards,
    # work tables, counters and clock globals. Share only the explicit ABI.
    code = "#include <bits/stdc++.h>\n" + enclosure(p,'P') + enclosure(shadow(net),'R')
    code += "".join("#define CB_"+s+" "+str(v)+"\n" for s,v in flags.items())
    tail = (HERE/"bridge.cc").read_bytes().decode("ascii")
    deep = k in ("north","k7")
    require(("uint16_t m[8];" in p)==deep, "unrecognised moment constraints")
    if deep:
        require(n==54 and k in TRI and k in RICH,"moment calendars")
        return deep_pair(net,k,p,tail).encode("ascii")
    return (code+tail).encode("ascii")


# north and k7 have eight additional joint inequalities. Do not drop them.
# The first transition to 64-byte Sky receives a binary hop flag; afterwards
# a retained 1 is NOT a pending climb hop. The wire includes the full m array.
LIFT = """ Port z{};
 static_assert(sizeof(Port)==80&&offsetof(Sky,m)==48);
 req(!root,"expected parent");
 while(f.read((char*)&z,LENGTH)){
    req(z.t>=0&&z.t<64&&z.t>=first,"date"); first=z.t;
    if(LENGTH==64){
        req(z.a.hop<=1&&z.a.refund<=12,"old binary");
        z.a.hop=z.a.hop?2:(z.a.refund?1:0);
        z.a.unitX(z.a.r);
    }
    inputs.push_back(z);
 }
"""


def deep_pair(net,k,old,head):
    r = kernel(net,"north")
    r = replace(r,'void settle(int x,int y,int q,Sky a){','''void settle(int x,int y,int q,Sky a){
    req(x<157&&!inlet,"early refill");''')
    r = replace(r,'if(y>=240||x<20)return;', 'req(y<240&&x>=20,"shadow range");')
    r = replace(r,'if(x<14)return;', 'req(x>=14,"shadow sweep");')
    r = replace(r,'if(b<12)continue;', 'req(b>=12,"shadow wall");')
    r = replace(r,'    return key;',BUCKET+'    return key;')
    r = replace(r,'                b.a.join(a);hit(head[i]-1);return;', '''                req(b.a.grace==a.grace&&(b.a.refund==12)==(a.refund==12),"colour");
                b.a.join(a);hit(head[i]-1);return;''')
    # Keep the byte in the unused stamp decoder untouched.
    r = replace(r,'b.ground=b.extra=b.i2=b.mark=255;', 'b.MOBILE=b.extra=b.i2=b.mark=255;')
    for v in "abv":
        r = r.replace(v+'.ground','('+v+'.ground&1)')
    r = replace(r,'b.MOBILE','b.ground')
    r = replace(r,'(a.ground&1)=1;','a.ground|=1;')
    r = replace(r,'(a.ground&1)=0;','a.ground&=254;')
    r = replace(r,'        b.d=min(240*YS,int(p.d)+901);','''        int target=160*YS+300*(p.ground>>1)+1;
        b.d=min({240*YS,int(p.d)+901,max(int(p.d)-899,target)});''')
    r = replace(r,'void bank(int x,int y,int q,Sky b){',CLOCK)
    head = replace(head,'sizeof(Port)==64','sizeof(Port)==80')
    head = replace(head,'if(x>=WIDE||y<LOW)continue;','if(x>=157||(z.id>>63)||y<LOW)continue;')
    head = replace(head,'if(CB_TRIPLE)a.hop=a.hop?2:(a.refund?1:0);','')
    head = replace(head,'w.refund=11;w.hop=0;','w.refund=11;w.hop=1;')
    head = replace(head,'w.hop=1;req(!b.ok','w.hop=2;req(!b.ok')
    head = weir.splice(head,'    Port z;','    req(f.eof()',LIFT.replace('LENGTH',str(64 if k=='north' else 80)))
    return "#include <bits/stdc++.h>\n"+enclosure(old,"P")+enclosure(r,"R")+'''
#define CB_WINDOW 54
#define CB_REGISTER 0
#define CB_TRIPLE 1
#define CB_PAGES 1
#define CB_STRAKE 1
'''+head
