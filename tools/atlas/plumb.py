"""Time-indexed 10a certificates."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from .store import ROOT, raw, require, sha, manifests
from .layers import parse
from .physical import process
from . import crystal10
from .pier import replace

# The generator can be replaced by any proposer that passes the forward audit.
CACHE = r"""
#include <cstdio>
using Word = uint32_t;
vector<Word> tape;
FILE *disk;
vector<long long> sizes;
void deposit(){
    size_t size=tape.size();
    req(fwrite(tape.data(),4,size,disk)==size,"Spool");
    auto next=ftello(disk);
    req(next>=0,"Offset");
    sizes.push_back(next);tape.clear();
}
void invert(const char* file,size_t last,size_t roots){
    vector<uint8_t> cur(last+1,stopAt+1),pr;
    vector<vector<Word>> rows(stopAt+1);
    uint64_t nlive=0;
    for(int d=stopAt;d>0;--d)for(int kind=2;kind>=0;--kind){
        auto e=sizes.back();sizes.pop_back();
        auto b=sizes.back();
        req(e>=b&&((e-b)%4)==0,"Span");
        tape.resize((e-b)/4);
        req(fseeko(disk,b,SEEK_SET)==0,"Seek");
        req(fread(tape.data(),4,tape.size(),disk)==tape.size(),"Page");
        pr.clear();pr.push_back(stopAt+1);
        cur.at(0)=d;
        uint8_t u=stopAt+1;
        auto &w=rows[d-1];
        for(size_t j=tape.size();j-- >0;){
            Word k=tape[j];
            if(k&0x80000000){
                pr.push_back(u);
                if(!kind&&d>=2&&u<=stopAt)
                    w.push_back((k&0xffffff)|(Word(u)<<24));
                u=stopAt+1;
            }else u=min(u,cur.at(k));
        }
        if(!kind&&d>=2){
            sort(w.begin(),w.end(),[](Word x,Word y){
                Word i=x&0xffffff,j=y&0xffffff;
                return i!=j?i<j:x<y;
            });
            w.erase(unique(w.begin(),w.end(),[](Word x,Word y){
                return ((x^y)&0xffffff)==0;
            }),w.end());
            nlive+=w.size();
        }
        cur.swap(pr);
    }
    req(sizes.size()==1&&cur.size()==roots+1,"Sources");
    req(!fclose(disk),"Release");
    cout<<"First "<<int(*min_element(cur.begin()+1,cur.end()))<<" Live "<<nlive<<endl;
    ofstream writer(file,ios::binary);
    for(int i=1;i<=stopAt;++i){
        Word n=rows[i].size();
        writer.write((char*)&n,4);
        if(n)writer.write((char*)rows[i].data(),4*n);
    }
    writer.close();req(writer.good(),"Save");
}
"""

SET_DAY = r"""    for(auto word:k){
        unsigned u=word&0xffffff,due=word>>24;
        req(due>unsigned(day),"old age");
        if(due<=unsigned(stopAt))liveMask.at(u)=day;
    }"""

AUDIT = r"""    uint32_t last=0;
    for(auto word:v){
        unsigned u=word&0xffffff,due=word>>24;
        req(u+1>last&&due>=unsigned(day)&&due<=unsigned(stopAt),"offer");
        last=u+1;
        support.at(u)=day;
        bid.at(u)=due;
    }"""
MARK = r"""        if(!support.empty()&&day>=2){
            unsigned u=stamp(X(k),Y(k),phase(k),z.a);
            parent=max(parent,support.at(u)==day?unsigned(bid.at(u)):unsigned(stopAt+1));
        }"""


def block(s, l, r, new):
    require(s.count(l)==s.count(r)==1, "Plumb anchor")
    return s[:s.index(l)] + new + s[s.index(r,s.index(l)):]


def kernel(cases, profile, reset=False):
    b = raw(cases["dew"]["kernel"]).decode("ascii")
    h = raw(cases[profile]["kernel"]).decode("ascii")
    front = "K address("
    back = "int X(K k)"
    s = block(b,front,back,h[h.index(front):h.index(back)])
    if reset:
        # No six-step narrowing of the natural 9b shaft for the respawn.
        z = raw(cases["startR"]["kernel"]).decode("ascii")
        s = block(s,"    if(day<=6){\n        if(x<148","    req(x>=44","")
        s = block(s,"void launch(){","#ifndef PROFILE",z[z.index("void launch(){"):z.index("#ifndef PROFILE")])
    return replace(s,"    for(unsigned u:k)liveMask.at(u)=day;",SET_DAY)


def survey(s):
    s = replace(s,"struct Tank{",CACHE+"\nstruct Tank{")
    s = replace(s,"b.prev|=prev;","tape.push_back(head[i]);b.prev|=prev;")
    s = replace(s,"head[i]=z.size();order.push_back(i);",
                "head[i]=z.size();order.push_back(i);tape.push_back(z.size());")
    s = replace(s,"    tally(parent);exits++;","    tape.push_back(0);tally(parent);exits++;")
    s = replace(s,"if(support.empty()||parent){","if(parent){")
    s = replace(s,"        parent=z.prev;",r"""        tape.push_back(0x80000000|stamp(X(k),Y(k),phase(k),z.a));
        parent=z.prev;""")
    for which in ("firstTab","lastTab"):
        at = "for(size_t i="+which+".z.size();i-- >0;){auto &z="+which+".z[i];"
        s = replace(s,at,"deposit(); "+at+"tape.push_back(0x80000000);")
    s = block(s,"    if(argc>5","    if(argc>6",r"""    req(string(argv[5])!="-","File");
    tape.clear();disk=fopen("edges.tmp","w+bx");req(disk,"Space");
    req(!std::remove("edges.tmp"),"Anonymous spool");
    sizes.push_back(0);size_t first=src->z.size();
""")
    s = replace(s,"        drive();","        drive();deposit();")
    at = '    cout<<"Cleared "'
    return replace(s,at,"    invert(argv[5],src->z.size(),first);\n"+at)


def audit(s):
    s = replace(s,"vector<uint8_t> support;","vector<uint8_t> support,bid;")
    s = replace(s,"support.resize(floorSize);","support.resize(floorSize);bid.resize(floorSize);")
    s = block(s,"    for(auto j:v){","    claimed+=n;",AUDIT+"\n")
    s = replace(s,"req(red<=1,", "req(red<=unsigned(stopAt+1),")
    s = replace(s,"b.prev|=prev;","b.prev=max(b.prev,prev);")
    s = replace(s,"if(support.empty()||parent){","if(support.empty()||parent>unsigned(day)){")
    return replace(s,"        if(!support.empty()&&day>=2&&support[stamp(X(k),Y(k),phase(k),z.a)]!=day)parent=1;",MARK)


# The two cleanups after the unrestricted set of 9,375 roots.
SPLIT = {
    "mouth": r"""    if(x<=68){
        K k=0;auto z=[&](int n){k=k*137+K(n);};
        z(a.clk/3);z(bool(a.attack));z(a.high/3);z(bool(a.jump));z(a.ay/601);
        z(a.d>=0);z((a.r<0)+2*(a.l<0));
        key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|((k&0xffffffff)<<30);
    }
""",
    "steeple": r"""    if(x<=68){
        K k=0;
        auto z=[&](int n){k=k*131+K(n);};
        z(a.clk);z(a.attack!=0);z(a.high);z(a.jump>0);z(a.r<0);z(a.l<0);
        z(a.ay/220);z(a.d>=0);z(a.u/430);
        key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|((k&0xffffffff)<<30);
    }
"""
}
ENTRY = r"""        if(y>=155)for(int k=0;k<2;k++){
            a.mark=k;
            Sky c=a;c.charged=0;
            src->put(address(x,y,N,c,0),c,0);
            src->put(address(x,y,C,c,0),c,0);
            c.charged=1;c.high=11;c.attack=0;c.u=170*YS;
            src->put(address(x,y,N,c,0),c,0);
            src->put(address(x,y,C,c,0),c,0);
        }
        a.vy(0);a.mark=0;a.clk=0;a.charged=0;
        for(int r=1;r<=10;r++){
            auto b=a;b.clk=r;
            b.u=170*YS;b.d=0;
            src->put(address(x,y,B,b,0),b,0);
            b.vx(0);b.zap();b.vy(240*YS);src->put(address(x,y,U,b,0),b,0);
        }
    }
}
"""


def shaft(cases,label):
    s = kernel(cases,"mistb")
    old = raw(cases["low"]["kernel"]).decode("ascii")
    for l,r in (("void settle(int x,int y,","// Maximal integer step"),
                ("void launch(){","#ifndef PROFILE")):
        s = block(s,l,r,old[old.index(l):old.index(r)])
    if label != "wide":
        s = block(s,"        for(int k=0;k<2;k++){\n            a.mark=k;",
                  "#ifndef PROFILE",ENTRY)
        s = replace(s,"    return key;",SPLIT[label]+"    return key;")
    return s


def lift(s, h):
    require(h in (46,49),"shaft floor")
    for src,dst in (("&&n<=46)",f"&&n<={h})"),("if(n<46)",f"if(n<{h})"),
                    ("wet[g-2192]+45",f"wet[g-2192]+{h-1}"),
                    ("one[q1][g-2192]+60",f"one[q1][g-2192]+{h+14}"),
                    ("int k=n-45;",f"int k=n-{h-1};")):
        s = replace(s,src,dst)
    return s


# Group, horizon, lower bound below the west shaft, role.
# No loose fallback to the biggest observed mode when the date is missing.
SERIES = {
    "shaft": [
        ("wide",51,0,"pair"),
        ("mouth",49,0,"pair"),
        ("steeple",48,0,"closed"),
    ],
    "reset": [
        ("mistb",152,46,"pair"),
        ("velvetb",152,46,"pair"),
        ("ribb",152,46,"closed"),
    ],
}
ROOTS = {"wide":9375, "mouth":3100, "steeple":3100}
OPTIONS = ["-O3","-march=x86-64-v3","-ffp-contract=off","-Wall","-Wextra","-Werror"]
FOLDER = ROOT/"cases"/"plumb"


def build(cases, group, row):
    name, horizon, h, role = row
    if group=="shaft":
        require(h==0 and name in ROOTS,"Plumb shaft")
        s = shaft(cases,name)
    else:
        s = lift(kernel(cases,name,group=="reset"),h)
    if role=="pair":
        return {"offer":survey(s).encode("ascii"), "check":audit(s).encode("ascii")}
    require(role=="closed","Plumb role")
    return {"close":s.encode("ascii")}


def cmd(horizon, code, have_parent):
    return ["g",str(horizon),"64","0","-" if code=="close" else "bid",
            "prev" if have_parent else "-","1",str(horizon),"a","b"]


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def measure(data, role, end, population):
    """One daily census plus counters. Only a terminal-free direct leaf rejects."""
    lines = data.splitlines()
    n = 0
    if role=="offer":
        require(len(lines)==end+2,"Plumb offer size")
        tag = lines.pop(-2).split()
        require(tag[::2]==[b"First",b"Live"] and len(tag)==4,"Plumb tags")
        first,n = int(tag[1]),int(tag[3])
        require(1<=first<=end and n>0,"missing live mask")
    days,total = parse(b"\n".join(lines),end)
    mass = total["Cleared"]
    require(days[0][1]==population and all(min(d)>=0 for d in days)
            and sum(sum(d[2:5]) for d in days)+population<=mass
            and mass<=population+2*days[-1][15]+sum(days[-1][16:18])+total["terminal"],
            "Plumb stage accounting")
    if role!="check":
        require(total["support"]==total["tainted"]==total["red"]==0,"Plumb unmarked")
    else:
        n = total["support"]
        require(n>0 and total["red"]<=mass*(end+1) and
                total["tainted"]<=sum(d[1] for d in days)*(end+1),"Plumb price counts")
    require((total["terminal"]==0)==(role=="close"),"Plumb closure")
    return days, mass, total["terminal"], n


def pair(a,b):
    require(a==b,"different proposal and audit")


def identify(cases,group,row,dirname):
    """For reproducibility, neither a user-supplied command nor a saved executable."""
    name,horizon,h,role = row
    z = {}
    for k,body in build(cases,group,row).items():
        z[k] = [sha(body),digest(dirname/f"{group}-{name}-{k}.out")]
    return z


def engine(code,work):
    path = work/"run.cpp"
    out = work/"walk"
    path.write_bytes(code)
    subprocess.run(["g++","-std=c++20",*OPTIONS,str(path),"-o",str(out)],
                   cwd=work,check=True,timeout=240)
    return out


def run_group(cases,group,rows,ref,folder,controls=False):
    require(rows and rows[-1][3]=="closed","no closure")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root/"g").write_bytes(raw(cases["low"]["inputs"]["g"]))
        for i,row in enumerate(rows):
            name,n,h,role = row
            meta = ref[name]
            print("Run",group,name,n,flush=True)
            for key,src in build(cases,group,row).items():
                require(sha(src)==meta[key][0],"Plumb compilation unit")
                args = cmd(n,key,i>0)
                app = engine(src,root)
                expected = (folder/f"{group}-{name}-{key}.out").read_bytes()
                out = process(app,root,args,limit=3600)
                require(out==expected,"Plumb output "+name+" "+key)
                print("Verified",key,sha(out),flush=True)
                if key=="offer":
                    require(digest(root/"bid")==meta["mask"],"Plumb regenerated price")
                if controls and key=="check":
                    counter(root,app,group,name,args,ref[name])
            if role=="pair":
                # TemporaryDirectory belongs to this run only.
                (root/"bid").replace(root/"prev")


def counter(root, app, group, name, args, stage):
    """Try a syntactically valid but deliberately too expensive first day."""
    n = int(args[1])
    first = stage["first"]
    need = f"failed clearance {first} {n} 1"
    require(1<first<n and group in SERIES, "Plumb control window")
    old = root/"bid"
    with old.open("r+b") as f:
        size = int.from_bytes(f.read(4),"little")
        v = f.read(4*size)
        require(0<size<8_000_000 and len(v)==4*size,"Plumb first page")
        u = bytearray(v)
        u[3::4] = bytes([n])*size
        require(u!=v,"no earlier bid")
        f.seek(4)
        f.write(u)
    try:
        trial = subprocess.run(["prlimit","--as=14800000000","--",str(app),*args],
                               cwd=root,capture_output=True,timeout=3600,
                               env={**os.environ,"MALLOC_ARENA_MAX":"6"})
        require(trial.returncode==5 and trial.stderr==need.encode()+b"\n","wrong counter "+name)
        print("Counter",name,need,flush=True)
    finally:
        with old.open("r+b") as f:
            f.seek(4)
            f.write(v)
        require(digest(old)==stage["mask"],"Plumb control restore")


INDEX = "34bbba2133abdcd21ad154103c9a5d3de6ceead79cc6d3abe870ee2af65341dc"
FLOORS = {80,88,96,104,128,184,200,208,216,224}


def index():
    blob = (FOLDER/"index.json").read_bytes()
    require(sha(blob)==INDEX,"Plumb index")
    return json.loads(blob)


def inspect_group(cases, group, rows, ref, root):
    require(len(rows)==len(ref) and {z[0] for z in rows}==ref.keys(),"Plumb coverage")
    prev = 200
    count = Counter()
    for i,row in enumerate(rows):
        name,n,h,role = row
        require(1<n<=prev and (i==len(rows)-1)==(role=="closed"),"Plumb horizon")
        prev = n
        info = ref[name]
        code = build(cases,group,row)
        population = ROOTS[name] if group=="shaft" else 1 if group=="reset" else 68
        want = set(code)
        if role=="pair":
            want.update(["first","mask"])
        require(set(info)==want and name.isalnum(),"Plumb record")
        count["stages"] += 1
        for k,s in code.items():
            data = (root/f"{group}-{name}-{k}.out").read_bytes()
            require([sha(s),sha(data)]==info[k],"Plumb stage hash")
            stat = measure(data,k,n,population)
            if k=="offer":
                expect = stat
                require(int(data.splitlines()[-2].split()[1])==info["first"]
                        and re.fullmatch("[0-9a-f]{64}",info["mask"]),"Plumb generator")
                continue
            if k=="check":
                pair(stat,expect)
                count["proposals"] += 1
            count["transfers"] += stat[1]
            count["terms"] += stat[2]
            count["slots"] += stat[3]
    return dict(count)


def cut(tiles):
    """Both postures, with and without the three jump-through supports."""
    require(len(tiles)==39 and all(len(row)==62 and not set(row)-set("01") for row in tiles),
            "Plumb tiles")
    def box(x,y,h):
        # Horizontal body [x-4,x+4), vertical [y-h,y).
        for j in range((y-h+24)//8,(y-1+24)//8+1):
            for i in range((x-4+24)//8,(x+3+24)//8+1):
                if tiles[j][i]=="1":
                    return True
        return False
    for h in (6,11):
        for y in range(152,158):
            require(all(not box(x,y,h) for x in range(44,69)) and box(43,y,h)
                    and all(box(x,y,h) for x in range(69,84)), "west threshold")
        require(all(box(43,y,h) for y in range(147,168)),"west dash correction")
    # Enumerate solid tops; the board heights below are checked in stock().
    all_floors = set()
    for y in range(8,233,8):
        if any(not box(x,y,6) and box(x,y+1,6) for x in range(44,317)):
            all_floors.add(y)
    all_floors.update({104,208,88})
    require(all_floors==FLOORS,"Plumb floor set")
    return sorted(all_floors)


def stock():
    cells = raw(manifests()["archway10"]["tasks"]["dew"]["kernel"]).decode("ascii")
    boards = """inline int boardAt(int x,int){
    if(x>=53&&x<=75)return 104;
    if(x>=149&&x<=171)return 208;
    if(x>=293&&x<=315)return 88;
    return 310;
}"""
    require(boards in cells, "Plumb single boards")
    c = crystal10
    heights = cut(c.spool10.terrain()[0])
    timers = [len(c.elapsed(t))-1 for t in (.3,.25,.1,2.5)]
    require(timers==[18,15,6,150],"Plumb clocks")
    require(all(h%8 for h in [6,11]) and all(y%8==0 for y in heights),"head vs floor")
    dt = c.DT
    require(170*dt < 2.84 and 240*dt < 4.001 and 90*dt < 1.51 and 325*dt < 5.42,
            "Plumb step bound")
    require(120-7*15.001>0 and timers[0]*7+3*15<253-68,"old vertical pulse")
    gap = min(abs(y-h) for h in heights for y in range(155,158))
    require(gap==27 and gap>3*8 and 155-122>3*8 and timers[1]-1-3==11,
            "Plumb fresh leap")
    # The latest receipt is before any second crystal in an uninterrupted visit.
    require(178-47<timers[-1],"crystal window")
    return gap


def detours(adj,boxes):
    # Return to the start counts as a free edge. No continuation of at most
    # three paid steps can then meet 10a, even on the enlarged graph.
    after={"1"}
    for _ in range(3):
        after |= {v for k in after for v in adj[k] if v!="11:E"}
    require("10a" not in after,"early through start")
    paths={("10a",)}
    hits=[]
    for _ in range(3):
        paths={p+(v,) for p in paths for v in adj[p[-1]] if v not in {"11:E","1"}}
        hits.append({p for p in paths if p[-1]=="10a"})
    require(hits==[set(),{("10a","9b","10a")},
                   {("10a","10","9b","10a"),("10a","9c","9b","10a")}],"short reentry")
    require(boxes["10a"]==[3672,-2416,320,224] and
            boxes["10"][0]+boxes["10"][2]==3672 and boxes["9c"][0]==3880 and
            3812-8>=3672 and 3828+8<3880,"first six exit probes")
    require(crystal10.wide()==102,"wide last visit")
    return [2*40+178,3*37+6+102,4*37+102]


def check():
    from ..doors import graphs
    cases = manifests()["archway10"]["tasks"]
    base = index()
    require(set(SERIES)==base.keys(),"Plumb sections")
    a,b = SERIES["shaft"],SERIES["reset"]
    require([z[1] for z in a]==[51,49,48] and [z[1:] for z in b]==
            [(152,46,"pair"),(152,46,"pair"),(152,46,"closed")],"Plumb terms")
    stats = [inspect_group(cases,g,SERIES[g],base[g],FOLDER) for g in ("shaft","reset")]
    rise = a[-1][1]+1
    respawn = 26+b[-1][1]+1+40
    arms = detours(graphs()["chambers"],crystal10.doc("data/port-slices.json")["boxes"])
    return dict(stats=stats,gap=stock(),rise=rise,reset=respawn,former=169-1-rise,arms=arms)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run",action="store_true",help="regenerate both passes and the closure")
    p.add_argument("--control",action="store_true",help="also try the overbids")
    p.add_argument("groups",nargs="*",help="shaft or reset (default both)")
    args = p.parse_args()
    require(args.run or not args.control,"use --run with --control")
    groups = args.groups or list(SERIES)
    require(len(groups)==len(set(groups)) and set(groups)<=SERIES.keys(),"Plumb group selection")
    print("Plumb:",check(),flush=True)
    if args.run:
        cases = manifests()["archway10"]["tasks"]
        for key in groups:
            run_group(cases,key,SERIES[key],index()[key],FOLDER,args.control)


if __name__=="__main__":
    main()
