"""A movable seam below the entrance board in 6a. See book/weir.md."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from . import network, quotes
from .physical import process
from .pier import replace
from .store import ROOT, raw, require, sha

FOLDER = ROOT/"cases"/"weir"
DATES = {"A": 122, "W": 126}
FLAGS = ["-ffp-contract=off", "-march=x86-64-v3"]

# This is a subdivision, not a predicate. Every collision still joins.
GROUP = """    if(x>=340){
        K k=1;
        k=k*2+bool(a.half);
        k=k*2+bool(a.jump);
        k=k*5+(a.i1+2*a.leg);
        k=k*13+a.clk;
        k=k*1500+(a.d+14400)/30;
        k=k*4+a.ay/901;
        k=k*1024+clamp((int(a.r)+150)/18,0,1023);
        k*=0x9e3779b97f4a7c15ULL;
        key=(key&(((K(1)<<30)-1)|(~K(0)<<56)))|((k>>38)<<30);
    }
"""

SIGN = """
unsigned former,ordinary,diagonal,plunge,cross;
int slackN=90000,slackS=90000;
void classify(int x,int y,int q,Sky a){
    req(inlet && x>=385 && x<=406 && y>=117 && y<=119,"not at weir");
    if(day<stopAt){
        req(day+1==stopAt,"outside old band");
        former++;return;
    }
    for(int j=0;j<4;j++)req(!a.wr[j]&&!a.wl[j],"deposit");
    req(!a.hop&&!a.refund&&!a.kick&&!a.high&&!a.attack&&!a.extra,"other stock");
    if(q==N){
        req(x>=388 && !a.i2 && !a.jump && !a.half && !a.mark &&
            a.u<=-3599 && a.r<=1690 && a.l<=-939 && (!a.grace||y<=118),"normal");
        int left=3600*(122-y)-a.by-min(14400,int(a.d)+901)-1;
        slackN=min(slackN,left);
        req(left>0,"normal fall");
        ordinary++;
    }else if(q==S){
        req(x<=400 && a.clk>=1 && a.clk<=6 && a.mark && !a.charged &&
            a.d<=10183 && a.u<=-10182 && a.r<=1971 && a.l<=1019,"diagonal");
        int left=3600*(122-y)-a.by-a.d-1;
        slackS=min(slackS,left);
        req(left>0,"diagonal fall");
        diagonal++;
    }else{
        req(q==D && x>=388 && x<=396 && a.clk>=1 && a.clk<=2 &&
            a.d==14400 && a.u==-14400 && a.r==0 && a.l==0 && !a.charged &&
            a.jump<=8 && a.half<=7 && a.grace<=4,"vertical");
        plunge++;
        if(a.by+a.d+1>=3600*(122-y))cross++;
    }
}
"""


def splice(s, start, stop, text):
    require(s.count(start)==s.count(stop)==1, "Weir edit")
    i = s.index(start)
    return s[:i]+text+s[s.index(stop,i):]


def build(net, key, control=False):
    require(key in DATES, "Weir key")
    old = net["casement6"]["jobs"]["spec"+key]["programs"]["source"]
    s = raw(old["kernel"]).decode("ascii")
    s = replace(s,"    return key;",GROUP+"    return key;")
    # No bid for this walk. Accept every entry in the day-42 image.
    s = splice(s,"        if(day>43){","        infected+=","")
    s = splice(s,"    if(argc>5","    if(argc>6","")
    s = splice(s,"    req(open==43","    for(day=1;",'''    req(open==43&&close==stopAt&&support.empty()&&!liveMask.empty(),"period");
    for(auto &z:src->z){req(z.prev==0,"red origin");z.prev=open;}
''')
    # No way to pass a different earlier exit off as a low point.
    at = "if(y>=117||x<317||x>=413){early(x,y,q,a);return;}"
    s = replace(s,at,at.replace("early(","classify(x,y,q,a);early("))
    s = replace(s,"void settle(int x,",SIGN+"void settle(int x,")
    at = '    cout<<"Price "'
    cut = '''    req(former+ordinary+diagonal+plunge==exits,"other terminal");
    cout<<"Weir "<<former<<" "<<ordinary<<" "<<diagonal<<" "<<plunge<<" "<<cross<<" "<<slackN<<" "<<slackS<<endl;
'''
    if control:
        cut += '''    if(cross){cerr<<"uncovered down "<<cross<<endl;exit(6);}
'''
    s = replace(s,at,cut+at)
    n = str(DATES[key])
    return s.encode("ascii"), ["cells",n,"320","0","-","prior","43",n,"origin","-"]


def canopy(key, recipe, lens, cost, cut51):
    """Intersect the rate certificate on the matching dates only."""
    n = DATES[key]
    size = sum(c for _,c in recipe["rates"])
    require(recipe["k"]=="rate"+key and recipe["t"]==51 and recipe["n"]==n+1
            and sha(cost)==recipe["costs"], "rate window")
    slots = quotes.read_mask(lens)
    estate = slots[:n]+[()]
    require(len(estate)==n+1, "missing old date")
    fees, rows = quotes.book(cost,size,n+1,51)
    estate[51] = quotes.select(fees,quotes.body(cut51,51,slots[51]),n)
    for t in range(52,n):
        estate[t] = quotes.filtered(rows[t],n)
    return quotes.encode(estate)


def prepare(net,key,cache,work):
    tab = quotes.rule("rate"+key)["quotes"]
    j = net["casement6"]["jobs"]["spec"+key]
    recipe = tab["rate"+key]
    lens = raw(j["inputs"]["projection"])
    (work/"cells").write_bytes(raw(j["inputs"]["cells"]))
    for k in ("rate","51","42"):
        network.load_frontier(cache,j["parents"][k],work/k)
    prior = canopy(key,recipe,lens,(work/"rate").read_bytes(),(work/"51").read_bytes())
    (work/"prior").write_bytes(prior)
    slots = quotes.read_mask(lens)
    start = bytearray(8)
    for _,b,_,_ in quotes.body((work/"42").read_bytes(),42,slots[42]):
        start += b
    count = (len(start)-8)//64
    quotes.PAIR.pack_into(start,0,42,count)
    require(sha(start)==tab["spec"+key]["origin"],"day 42 bodies")
    (work/"origin").write_bytes(start)
    return dict(grid=sha((work/"cells").read_bytes()),prior=sha(prior),origin=sha(start),
                n=count,lens=sha(lens),rates=recipe["costs"])


def execute(net,key,cache,control=False,confirm=None):
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        metadata = prepare(net,key,cache,work)
        code,args = build(net,key,control)
        metadata.update(code=sha(code),args=args)
        if confirm is not None:
            ref = {**confirm,"code":sha(build(net,key,control)[0])}
            require(metadata==ref,"Weir reconstructed inputs")
        exe = work/"measure"
        src = work/"weir.cpp"
        src.write_bytes(code)
        subprocess.run(["g++","-std=c++20","-O3",*FLAGS,"-Wall","-Wextra","-Werror",
                        str(src),"-o",str(exe)],cwd=work,check=True,timeout=150)
        if not control:
            result = process(exe,work,args,limit=1800)
        else:
            cp = subprocess.run(["prlimit","--as=14800000000","--",str(exe),*args],
                                cwd=work,capture_output=True,timeout=1800)
            require(cp.returncode==6,"Weir control status")
            require(cp.stderr==f"uncovered down {SCORES[key][4]}\n".encode(),"Weir control count")
            result = cp.stdout
        return metadata,result


SCORES = {"A":[30,1881,827,157,100,2190,48], "W":[30,1964,1057,162,102,2190,48]}


def tube(cell,plate):
    """Check every pixel in the swept band in x=X-1280, y=1240-g."""
    data = cell.decode("ascii").splitlines()
    require(data[:2]==["1","64 165 32 3"],"6a spike")
    grid = data[2:]
    require(len(grid)==39 and all(len(line)==62 and not set(line)-set("01")
                                   for line in grid),"6a tile dimensions")
    require(plate["boards"]==[[1640,24,1128],[1664,32,1080],[1816,40,1136]]
            and [1664,-1080,"spikesUp"] in plate["hazards"],"platform identity")
    # Include the head of a standing player, probe distance five on each side
    # of the initial centres, later jump and the plate itself.
    def stone(x,y):
        return grid[(y+8+24)//8][(x-320+24)//8]=="1"
    for y in range(102,161):
        require(not any(stone(x,y) for x in range(376,416)), "blocked passage")
        require(stone(416,y),"open right edge")
    for x in range(385,400):
        require(x+4>384 and x-4<416,"plate support")
        for top in (6,11):
            require(160-2>157 and 160-top<160 and 160-2<=160,"spike contact")
    return 59*41


def fall():
    """Only the two measured vertical ages are used."""
    from fractions import Fraction as F
    dt = F(4473933,2**28)
    # Integrated positions in [-1,5], two rounded operations;
    # use 2^-20 pixel including a possible rounding at the 0.5 threshold.
    err = F(1,2**20)
    require(240*dt-err>4 and 240*(dt-F(1,60))+err<F(1,3600)
            and dt*900<F(15001,1000),"drop grid")
    require(dt*1000<F(17) and 51*dt+err<1 and 194*dt-err>3,"air acceleration")
    require(329*dt+err<6 and 170*dt+err<3 and 90*dt-err>1,
            "no extra horizontal step")
    checks = []
    for age in (1,2):
        coast = 11-age
        require(coast>max(8,7,4),"live held jump")
        for y in range(117,120):
            need = (160-y-4*coast+2)//3
            require(1<=need<=3 and 388-need>=385 and 396+need<=399,"missed spike")
            checks.append(need)
    return checks


def receipt(key,meta,data):
    from .layers import parse
    lines = data.splitlines()
    require(lines[-2]==b"Price 0 absent 0" and lines[-3].split()[0]==b"Weir",
            "Weir measurement")
    counts = list(map(int,lines[-3].split()[1:]))
    require(counts==SCORES[key],"Weir bands")
    rows,total = parse(b"\n".join([*lines[:-3],lines[-1]]),DATES[key]-42,first=43)
    require(rows[0][1]==meta["n"] and rows[-1][4]==0 and
            total["terminal"]==sum(counts[:4]) and total["support"]==0 and
            total["red"]==43*total["Cleared"] and total["tainted"]==43*sum(z[1] for z in rows)
            and sum(sum(z[2:5]) for z in rows)<=total["Cleared"]-total["terminal"]
            <=2*rows[-1][15]+sum(rows[-1][16:18]),
            "Weir measure totals")
    return total["Cleared"]


INDEX = "9d7d20c6b902e9ef56929bd9ca07689e03ac280dc2fc7a9e933b764099660238"


def index():
    s = (FOLDER/"index.json").read_bytes()
    require(sha(s)==INDEX,"Weir index")
    a = json.loads(s)
    require(a.keys()==DATES.keys(),"Weir class coverage")
    return a


def check():
    net = network.networks()
    group = net["casement6"]
    width = tube(raw(net["ridge6c"]["jobs"]["b"]["inputs"]["cells"]),group["logic"]["6a"])
    counts = {}
    valid = {}
    for k,z in index().items():
        j = group["jobs"]["spec"+k]
        table = quotes.rule("rate"+k)["quotes"]
        home = table["spec"+k]
        code,args = build(net,k)
        m = z["meta"]
        require(m["code"]==sha(code) and m["args"]==args and
                z["control"]==sha(build(net,k,True)[0]),"Weir programs")
        require(m["grid"]==j["inputs"]["cells"]["id"] and
                m["lens"]==j["inputs"]["projection"]["id"] and
                m["rates"]==j["parents"]["rate"]["id"]==table["rate"+k]["costs"] and
                m["origin"]==home["origin"] and m["n"]==sum(c for _,c in home["rates"]),
                "Weir antecedents")
        require(table["rate"+k]["n"]==DATES[k]+1==home["n"]+2,
                "Weir horizons")
        data = (FOLDER/(k+".out")).read_bytes()
        require(sha(data)==z["receipt"],"Weir ledger")
        counts[k] = receipt(k,m,data)
        valid[k] = home["n"]+1
    return dict(tested=counts,steps=fall(),pixels=width,seams=price(valid))


def price(first):
    require(first==DATES,"old first opening")
    return [157+40+first["A"]+1,153+40+first["W"]+1,153+170]


def bill(parent=None, amounts=None):
    from . import fret
    z = fret.bill() if parent is None else parent
    require(z["upper"]==2887 and z["ordinary"]==308 and z["firstK"]-z["first5"]==319
            and z["first9"]-z["firstK"]==775 and z["lower"]-z["first9"]==953
            and z["west"]-z["first9"]==1008,"Weir old split")
    if amounts is None:
        amounts = price(DATES)
    require(amounts==[320,320,323],"Weir cost")
    new = dict(z)
    new["oldK"] = new["firstK"]
    for k in ("firstK","first9","lower","west"):
        new[k] += min(amounts)-319
    new.update(ms=17*new["lower"],westMs=17*new["west"],gap=new["upper"]-new["lower"])
    return new


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache",type=Path,help="directory from flow.py casement6 --all; run C++")
    p.add_argument("--control",action="store_true",help="with --cache: test missing vertical arm")
    p.add_argument("--export",type=Path,help="write both C++ kernels to a new directory")
    p.add_argument("keys",nargs="*",help="A and/or W; default both")
    a = p.parse_args()
    require(not a.control or a.cache,"control requires --cache")
    todo = a.keys or list(DATES)
    require(len(set(todo))==len(todo) and set(todo)<=DATES.keys(),"Weir selection")
    answer = check()
    print("Weir:",answer,flush=True)
    net = network.networks()
    if a.export:
        a.export.mkdir()
    for k in todo:
        if a.export:
            (a.export/(k+".cpp")).write_bytes(build(net,k,a.control)[0])
        if a.cache:
            print("Running",k,flush=True)
            _,result = execute(net,k,a.cache.resolve(),a.control,index()[k]["meta"])
            expected = (FOLDER/(k+".out")).read_bytes()
            if a.control:
                expected = expected.split(b"Price ",1)[0]
            require(result==expected,"Weir result "+k)
            print("Verified",k,sha(result),flush=True)
    print("Conditional:",bill(amounts=answer["seams"]))


if __name__ == "__main__":
    main()
