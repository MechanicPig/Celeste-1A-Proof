"""A guess of intermediate rectangles is not evidence by itself.

The outside test changes no join key or physical transition. A single
excluded ancestor poisons every successor, including mixed buckets. Only
if no affordable terminal is poisoned may the inside test filter positions.
"""
from .pier import replace
from .store import require

# Row t filters the position AFTER update t, BEFORE t+1. The waiting
# inlet at x=10 remains unconditional, even when the rectangle is empty.
CUT = ((0,0,0,0),)*22 + (
    (296,324,152,196), (292,324,148,191), (288,324,144,186), (285,324,140,181),
    (281,324,136,176), (277,324,132,171), (273,324,128,166), (270,322,123,161),
    (265,317,119,156), (261,316,114,151), (257,310,110,146), (253,304,107,141),
    (250,298,103,136), (246,292,99,131), (242,286,95,126), (239,280,91,121),
    (236,274,87,116), (232,268,83,111), (229,263,78,106), (225,258,74,101),
    (222,252,69,96), (220,249,64,91), (220,246,60,86), (220,243,59,81),
    (220,243,56,76), (216,238,52,72), (213,234,51,68), (209,228,51,63),
    (205,222,54,62), (201,216,54,56), (197,210,54,56), (191,204,55,56),
    (186,198,55,57), (181,192,54,58), (175,186,54,59), (169,180,54,60),
    (164,174,54,62), (158,168,54,60), (153,162,54,58), (148,156,54,57),
    (144,150,54,56), (140,140,53,56), (134,136,51,54), (128,132,49,52),
    (124,128,48,50), (120,124,46,48), (115,119,44,46), (110,114,42,44),
    (105,108,41,42), (100,102,39,40), (95,96,37,38), (95,96,37,38),
    (95,96,33,34), (95,96,29,30), (95,96,25,26),
)
GUARD = r'''
struct Screen {int l,r,u,d;};
Screen limits[112];
void readCut(ifstream &f){
    for(int t=0;t<stopAt;t++){
        auto &b=limits[t];f>>b.l>>b.r>>b.u>>b.d;
        req(f.good()&&0<=b.l&&b.l<=b.r&&b.r<512&&0<=b.u&&b.u<=b.d&&b.d<256,"cut");
    }
}
inline bool seenCell(int x,int y){
    req(day>=1&&day<=stopAt,"cut index");auto b=limits[day-1];
    return x==10||(b.l<=x&&x<=b.r&&b.u<=y&&y<=b.d);
}
'''
RATE = "day+(h?(x>=104?50:x>=98?49:x==95||x==96?47:48):50)<stopAt+48"
FINE = "r/80 l/80 d/600 u/700 jump half high clk grace refund attack i1 leg ax/600 ay/600"


def data(cut=CUT):
    require(len(cut)==77 and all(0<=l<=r<512 and 0<=u<=d<256 for l,r,u,d in cut),
            "Ogee screen dimensions")
    return b"\n"+("".join("%d %d %d %d\n"%row for row in cut)).encode("ascii")


def screen(s, outside):
    key = "void service(int x,int y,int q,Sky z){"
    s = replace(s,key,GUARD+key)
    s = replace(s,"calendar(0);Tank u,v;","readCut(f);calendar(0);Tank u,v;")
    head = "infected+=parent;inlet=k>>63;"
    op = "parent=1;" if outside else "continue;"
    s = replace(s,head,"if(!seenCell(X(k),Y(k)))"+op+"\n        "+head)
    old = "   front[day][x-92][h]++;"
    if outside:
        # Check before coalescing by column or advancing any posture.
        require("b.prev|=prev;b.a.join(a);tally(prev);return;" in s and
                "z.push_back({key,prev," in s and s.count("parent=z.prev;")==3 and
                "int h=(q==U||q==T||a.attack);" in s and
                s.count("put(key,a,parent);")==1, "Ogee flag path")
        return replace(s,old,'   if('+RATE+')req(!parent,"uncut risk");\n'+old)
    fields = "".join("f(a."+v+");" for v in FINE.split())
    spot = "    if(y<=115&&x<=195){"
    s = replace(s,spot, """    if(day>=51){
        K group=0;auto f=[&](int k){group=group*137+K(k);};
        %s
        key|=(group&16383)<<34;
        key|=((group>>14)&31)<<49;
    }else """%fields+spot.strip())
    return replace(s,old,"   \n"+old)


def negative():
    """Force the leak monitor to reject a guess omitting the whole throat."""
    from pathlib import Path
    import subprocess
    import tempfile
    from . import ogee
    code,raw,args = ogee.prepare("outside")
    wrong = CUT[:63]+((0,0,0,0),)+CUT[64:]
    require(raw.endswith(data()) and CUT[63]==(140,140,53,56), "Ogee screen canary")
    text = raw[:-len(data())]+data(wrong)
    report,_ = ogee.read("outside",ogee.index()["outside"])
    prefix = b"".join(report.splitlines(keepends=True)[:76])
    with tempfile.TemporaryDirectory(prefix="ogee-negative-") as temp:
        p = Path(temp).resolve()
        exe = str(p/"check")
        subprocess.run(["g++",*ogee.diadem.FLAGS,"-x","c++","-","-o",exe],
                       cwd=p,input=code,check=True,timeout=240)
        (p/"g").write_bytes(text)
        trial = subprocess.run(["prlimit","--as=4900000000","--fsize=20000000","--",exe,*args],
                               cwd=p,capture_output=True,timeout=1200)
        require(trial.returncode==4 and trial.stderr==b"uncut risk\n" and
                trial.stdout==prefix and not (p/"fin").exists(), "Ogee broken negative")
    return ogee.sha(text),ogee.sha(prefix)


if __name__=="__main__":
    print("Expected uncut risk at update 77:",negative())
