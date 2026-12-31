"""Cantor: build the scalar inclusion checks, not the machines that proposed cuts."""
from __future__ import annotations

from . import dove
from .network import networks
from .pier import replace
from .store import raw, require


def reference(k):
    return networks()["dovetail5"]["jobs"][k]


def kernel(k, mode="source"):
    return raw(reference(k)["programs"][mode]["kernel"]).decode("ascii")


def board(k):
    return raw(reference(k)["inputs"]["cells"])


def schedule(n):
    grade = dove.fees().decode("ascii").split()
    require(0 <= n < len(grade), "Cantor grade")
    return "due[]={" + ",".join(grade[:n+1][::-1]) + "};"


def price(k, n):
    s = kernel(k,"audit")
    s = replace(s, schedule({"guard":116,"rebuild":90}[k]), schedule(n))
    if k=="guard":
        s = replace(s,"if(min(d,first)>=78)return;",
                    f"if(min(d,first)>={n-38})return;")
    return s


def audit(s, fields="", start=0):
    # Neither supporting nor applying cuts requires full-box inclusion.
    # Here both files consist of positive-time, whole-movement observations.
    s = replace(s, "    selectDay();if(day>1){warrant.load();claimed+=warrant.raw.size();}",
                """    selectDay();
    if(day>1&&!support.empty()){
        uint32_t n=0;warrant.input.read((char*)&n,4);
        req(n<8000000&&warrant.input.good(),"count");
        claimed+=n;vector<unsigned> a(n);
        if(n)warrant.input.read((char*)a.data(),4*n);
        req(warrant.input.good(),"witness");
        for(unsigned u:a){
            req(u<floorSize&&support[u]!=day,"label");support[u]=day;
        }
    }""")
    s = replace(s, "warrant.active&&day>=2&&!warrant.includes(stamp(X(k),Y(k),phase(k),z.a),z.a)",
                "!support.empty()&&day>=2&&support[stamp(X(k),Y(k),phase(k),z.a)]!=day")
    s = replace(s, "warrant.init(argv[5]);support.resize(1);",
                'warrant.input.open(argv[5],ios::binary);support.resize(floorSize);')
    s = replace(s, 'req(argc>=4,"arg")','req(argc==7,"arg")')
    s = replace(s, """    if(warrant.active){
        warrant.load();
        req(warrant.raw.empty()&&warrant.input.peek()==EOF,"support end");
    }""", """    if(!support.empty()){
        uint32_t n=1;warrant.input.read((char*)&n,4);
        req(warrant.input.good()&&!n&&warrant.input.peek()==EOF,"support end");
    }
    if(!liveMask.empty())req(readLens.peek()==EOF,"prior end");""")
    if start:
        anchor = "    return key;\n}\nint X"
        s = replace(s, anchor, """    if(day>=%d){
        K group=0;auto f=[&](int k){group=group*137+K(k);};
        %s
        key|=(group&262143)<<30;
        key|=((group>>18)&255)<<49;
    }
""" % (start,"".join("f(a."+x+");" for x in fields.split())) + anchor)
    return s


def cold(k, n, start=0):
    return audit(price(k,n),"r/130 l/300 ay/1200 attack clk jump high half",start)


def motion(k):
    s = kernel(k)
    return replace(s, "    if(x<=260&&(rem<24||(day>=55&&rem<32)))return;",
                   "    if(x<=260&&(rem<24||(day>=55&&rem<32)||(day>=65&&rem<36)))return;")

FIRST = ("",
         "r l wr[0] jump half high refund attack clk i1 leg ax/300 ay/300",
         "r l wr[0] u d jump half high refund attack clk i1 leg ax bx ay by",
         "r l u d wr[0] wr[2] wl[0] jump high half refund hop attack clk i1 leg ax ay bx by")


def contact(i):
    """Stop on possible first contact. Extra facts only in the last audit."""
    s = kernel("launchD","audit")
    s = replace(s, 'req(argc>=9,"arg");outC.open(argv[8],ios::binary);req(outC.good(),"output");',
                'req(argc>=4,"arg");')
    s = replace(s, 'NoteC item{day,x,y,q,a};outC.write((char*)&item,sizeof(item));'
                'req(bool(outC),"rider receipt");++membersC;', "terminal();return;")
    s = replace(s, 'req(victory<0,"escape");cout<<"riders "<<membersC<<endl;',
                'req(victory<0,"escape");')
    s = audit(s, FIRST[i], int(i>0))
    if i!=3:
        return s
    s = replace(s, 'if(x>=65)a.wr[i]=x==65?170*XS:HI;',
                'if(x>=65)a.wr[i]=x==65?150*XS:HI;')
    s = replace(s, 'if((mode&8192)&&d&&!a.refund){',
                '''if(day<=5&&d<0){
            for(int k=0;k<4;k++)b.wr[k]=cl(b.wr[k],150*XS);
        }
        if((mode&8192)&&d&&!a.refund){''')
    s = replace(s, '    if(b.refund&&(day==1||b.refund!=12)){',
                '''    if(day<=6&&x>=60&&b.refund&&(day==1||b.refund!=12)){
        Sky e=b;e.refund=0;
        if(b.i2>=128){
            e.vx(130*XS);
            if(day==2&&x==66)e.bx=cl(e.bx,1800);
            bank(x,y,q,e);
        }
        e.vx(-130*XS);bank(x,y,q,e);
    }else if(b.refund&&(day==1||b.refund!=12)){''')
    return s

def aisle():
    """Repartition the eastern well after the last possible vertical ride."""
    s = motion("wall")
    anchor = "    key|=K(a.ext[0])<<63;return key;"
    fields = "u/900 d/900 ay/720 clk high jump ext[2] r/490"
    return replace(s,anchor,"""    if(day>=59){
        K group=0;auto join=[&](int v){group=group*137+K(v);};
        %s
        key=(key&~(K(8191)<<44))|((group&8191)<<44);
    }
""" % "".join("join(a."+v+");" for v in fields.split()) + anchor)

def threshold(day, speed):
    """Above cap: audit every incoming arc. Below: still run to the end."""
    s = motion("wall")
    s = replace(s,"void hitDV(int x,int y,int q,Sky a){",
                """bool highGate=false;
void hitDV(int x,int y,int q,Sky a){
    req(highGate&&day==%d,"outside checkpoint");""" % day)
    anchor = "    dst->put(address(x,y,q,a,0),a,parent);trans[2]++;"
    return replace(s,anchor,"""    if(day==%d){
        constexpr int fee=%d*XS;
        if(max(a.r,a.wr[0])>fee){highGate=true;hitDV(x,y,q,a);highGate=false;}
        a.r=min<int>(a.r,fee);
        if(a.r+a.l<0)return;
        for(int i=0;i<4;i++)a.wr[i]=min<int>(a.wr[i],fee);
    }
""" % (day,speed) + anchor)


def router(kind,*args):
    if kind=="threshold":
        return threshold(*map(int,args))
    if kind=="pillars":
        return pillars(*map(int,args))
    if kind=="car":
        return replace(pillars(*map(int,args)), "for(int u=j+5;u>=z-5;--u)",
                       "for(int u=j+5;u>=z;--u)")
    if kind=="final":
        return final(args[0],int(args[1]))
    raise KeyError(kind)

def joint(s):
    """Must have exceeded BOTH earlier disjunctions on the actual path."""
    anchor = "    dst->put(address(x,y,q,a,0),a,parent);trans[2]++;"
    return replace(s,anchor,"""    if(day==35||day==41){
       int minV=XS*(day==35?395:430);
       if(a.wr[0]<=minV){
            if(a.r<=minV)return;
            a.l=cl(a.l,-minV);
       }
    }
""" + anchor)


def corridor(s, first, last, cut, width, fields):
    anchor = "void horizontal(int x,int y,int q,Sky a){"
    block = s[s.index(anchor):s.index("bool graceNow;",s.index(anchor))]
    s = replace(s,block,block.replace("void horizontal(","void splitH(")+anchor+"""
    if(day>=%d&&day<=%d&&a.r>%d&&(a.l+a.r)>0){
        for(int boundary=%d;boundary<a.r;boundary+=%d){
            if(a.l+boundary<0)continue;
            Sky w=a;w.r=boundary;splitH(x,y,q,w);
            a.l=-boundary;
        }
    }
    splitH(x,y,q,a);
}
""" % (first,last,cut,cut,width))
    anchor = "    key|=K(a.ext[0])<<63;return key;"
    return replace(s,anchor,"""    if(day>=%d&&day<=%d&&band>%d){
       K group=0;auto join=[&](int v){group=group*137+K(v);};
       int age=0;for(int j=0;j<4;j++)if(a.wr[j]>%d)age=j+1;
       %s
       key=(key&~(K(8191)<<44))|((group&8191)<<44);
    }
""" % (first,last,cut,cut,"".join("join("+x+");" for x in fields.split())) + anchor)


def west(s, first, fields):
    anchor = "    key|=K(a.ext[0])<<63;return key;"
    return replace(s,anchor,"""    if(day>=%d){
        K group=0;auto join=[&](int v){group=group*137+K(v);};
        %s
        key=(key&~(K(8191)<<44))|((group&8191)<<44);
    }
""" % (first,"".join("join(a."+v+");" for v in fields.split()))+anchor)


def pillars(discount=5):
    s = corridor(motion("wall"),34,57,1800,55,
                 "a.r/55 a.wr[0]/110 age a.clk/3 a.d/2100 a.jump/4 a.i2/3")
    s = west(s,58,"u/900 d/900 ay/720 clk high jump ext[2] r/490")
    return replace(joint(s),"constexpr int discount=4;",
                   f"constexpr int discount={discount};")

def credit(s):
    """Disentangle a long loan from a short-lived one at the rising lip."""
    p = "    key|=K(a.ext[0])<<63;return key;"
    bins = (600,1500,1900,2100,2200,2300,2340,2370,2400,2440,2480,2500,2520,2550,2700)
    return replace(s,p,"""    if(day>=26&&day<=35&&band>=1600){
        int loan=0;for(int i=0;i<4;i++)if(a.wr[i]>2100)loan=i+1;
        K group=(K(loan)<<10)|(K(a.d>0)<<9)|(K(a.d<0)<<8)|(K(a.clk)<<4)|K(%s);
        key=(key&~(K(8191)<<44))|((group&8191)<<44);
    }
""" % "+".join(f"(band>{d})" for d in bins) + p)


def final(part, fee):
    s = router("car",fee)
    anchor = "    dst->put(address(x,y,q,a,0),a,parent);trans[2]++;"
    if part=="low":
        return replace(s,anchor,"""    if(day==35){
        a.ay=cl(a.ay,2960);
        if(a.ay+a.by<Q)return;
    }
""" + anchor)
    if part=="slow":
        return replace(s,anchor,"""    if(day==36){
       a.r=cl(a.r,2688);
       if(a.r+a.l<0)return;
       for(int i=0;i<4;i++)a.wr[i]=cl(a.wr[i],2688);
    }
""" + anchor)
    require(part=="needle", "Cantor intersection")
    s = credit(s)
    s = replace(s,"void hitDV(int x,int y,int q,Sky a){",
                """bool highGate=false;
void hitDV(int x,int y,int q,Sky a){
    req(highGate&&day==36,"non-gate exit");""")
    return replace(s,anchor,"""    if(day==35){
        if(a.ay<=2960)return;
        a.by=cl(a.by,Q-2960);
    }
    if(day==36){
        if(max(a.r,a.wr[0])>2688){highGate=true;hitDV(x,y,q,a);highGate=false;}
        return;
    }
""" + anchor)
