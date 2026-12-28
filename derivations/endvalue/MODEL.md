# endvalue · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[EntryBand.lean](EntryBand.lean)

- [check.py](#src-check-py)
- [relax.cpp](#src-relax-cpp)
- [value.py](#src-value-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Independently rebuild the motion DP and the finite arithmetic certificates."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from fractions import Fraction as F
here=Path(__file__).resolve().parent
root=here.parents[1]
sys.path.insert(0,str(root/"optimality/end52"))
from landmark import need
def lean(args,env):
    tool=root/"host_port/toolchain/lean-4.24.0-windows/bin/lean.exe"
    r=subprocess.run([str(tool),"-DwarningAsError=true",*map(str,args)],capture_output=True,
                     encoding="utf-8",cwd=root,env=env,timeout=120)
    need(r.returncode==0 and all(a not in r.stdout+r.stderr for a in ("sorryAx","Lean.ofReduceBool")),
         r.stdout+r.stderr)
    return r.stdout

if __name__=="__main__":
    env=dict(os.environ,PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1")
    subprocess.run([sys.executable,str(here/"value.py")],env=env,check=True,timeout=240)
    import struct
    f32=lambda x:struct.unpack("<f",struct.pack("<f",x))[0]
    dt=F.from_float(f32(.0166667))
    for n in range(1,19):
        vy=-F(105)+F(15001,1000)*max(0,n-11)
        need(vy*dt+F(1,2**17) < F(-1749+251*max(0,n-11),1000),
             "vertical enclosure")
    with tempfile.TemporaryDirectory(dir=here) as t:
        env["LEAN_PATH"]=t
        lean(["-o",Path(t)/"End52.olean",root/"optimality/end52/End52.lean"],env)
        print(lean([here/"EntryBand.lean"],env),end="")
~~~~~~

<a id="src-relax-cpp"></a>
## relax.cpp

[回到本节](README.md)

~~~~~~cpp
// End-room optimistic shortest-path abstraction. Not a Celeste simulator.
// Every update allows all integer displacements in a conservative interval.
// V is an absolute speed/retention envelope, not necessarily the current vx.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
static constexpr int WEST=3844, GOAL=4077, W=GOAL-WEST;
// grace=updates during which an ORDINARY +40 is forbidden, unless a wall
// supplies a climbjump or a new dash already cleared the restriction.
static constexpr int G=8, C=12, M=3;
// M: 0=before first local dash; 1=old marker spent; 2=one multiply available.
static constexpr int S=6, SZ=W*G*C*M*S;
struct Mark { int x,b,cd,m,g; };
int id(int x,int cd,int m,int g,int s){return ((((x-WEST)*C+cd)*M+m)*G+g)*S+s;}
array<bool,W> face{},eastFace{},westFace{},lip{};
void terrain() {
    // Ordinary terrain rises on the east of these x, or on their west.
    // Include both limits generously, plus both exterior sides. Floor at
    // -3048 over [3888,3912) is ONE WAY, not a side-grabbable solid.
    for (int x=WEST;x<GOAL;++x) {
        for (int e : {3840,3912,3960,3968,3976})
            if (x>=e-9 && x<=e-3) face[x-WEST]=eastFace[x-WEST]=true;
        for (int e : {3856,3888,4024,4048,4064,4160})
            if (x>=e+3 && x<=e+9) face[x-WEST]=westFace[x-WEST]=true;
        for (int e : {3840,3856,3888,3912,3960,3968,3976,4024,4048,4064,4160})
            if(abs(x-e)<=9) lip[x-WEST]=true;
    }
}
struct Solver {
    vector<int> cur,nxt,curW,nxtW,active,used;
    Solver():cur(SZ,-1),nxt(SZ,-1),curW(SZ,-1),nxtW(SZ,-1){}
    // Only the relaxation uses this dominance: at identical discrete keys
    // more speed potential allows ALL smaller-speed displacements/actions.
    inline void put(int x,int b,int w,int c,int m,int g,int stamina){
        int k=id(max(WEST,x),c,m,g,stamina);
        if(nxt[k]<0) used.push_back(k);
        nxt[k]=max(nxt[k],b);
        nxtW[k]=max(nxtW[k],w);
    }
    int run(Mark a,int refinement,int H,int clean){
        fill(cur.begin(),cur.end(),-1);fill(nxt.begin(),nxt.end(),-1);
        fill(curW.begin(),curW.end(),-1);fill(nxtW.begin(),nxtW.end(),-1);
        // Independent prefix refinement for an up-entry at rest with no
        // active latent horizontal bonus. Before the first impulse, coast
        // acceleration <= 10.834/update and autojump keeps rising. Include
        // every possible first wall action with either launch sign.
        vector<vector<Mark>> seeds(12);
        if(refinement>=4 && clean){
            int spread=0,center=a.x;
            // Types 3..5: active signed wall refund, no retained speed,
            // X=3898..3903. The old sampled moveX is read before new
            // steering; matching dir forces the FIRST two-pixel motion.
            bool boost=clean>=3;
            if(boost)assert(center>=3898&&center<=3903);
            for(int t=1;t<=11;t++){
                const int reach=clean==2?5:3;
                const int v=clean==2||boost?170:130, d=1+v*16667/1000000;
                if(t<=9)for(int x=max(3892,center-spread);x<=min(3908,center+spread);x++){
                    if(x>=3892+reach && x<=3908-reach)continue;
                    for(int z=x-d;z<=x+d;z++)seeds[t].push_back({z,v,11-t,0,7});
                }
                int cap=boost?130:min(90,(10834*t+999)/1000);
                if(t==1&&boost)center+= clean==3?-2:clean==4?2:0;
                else spread+=t==1?0:1+(16667*cap)/1000000;
            }
            for(int x=center-spread;x<=center+spread;x++)seeds[11].push_back({x,boost?130:90,0,0,7});
        }else seeds[0].push_back(a);
        active.clear();
        for(int t=1;t<=H;t++){
            if(t<=12)for(auto h:seeds[t-1]){
                int key=id(h.x,h.cd,h.m,h.g,5);
                if(cur[key]<0)active.push_back(key);
                cur[key]=max(cur[key],h.b);curW[key]=max(curW[key],h.b);
            }
            used.clear();
            for(int k:active){
                int z=k,st=z%S;z/=S;int g=z%G;z/=G;int m=z%M;z/=M;int cd=z%C;int x=WEST+z/C;
                int b=cur[k],w=curW[k],nc=max(0,cd-1),ng=max(0,g-1);
                bool wall=face[x-WEST]||!refinement;
                // Incoming or newly refunded wallboost is <=130; WJ/WB
                // can plant 170 near a real face. Carry the peak forever.
                b=max(b,wall?170:130);
                w=max(w,wall?170:130);
                if(cd==0) put(x,max(b,325),max(w,325),11,2,0,5); // F0 paid, zero movement
                for(int jumped=0;jumped<=1;jumped++){
                    if(jumped && g && !wall) continue;
                    int s=(!g || refinement<2)?5:st;
                    if(refinement>=2 && jumped && g && !s)continue;
                    if(refinement>=2 && jumped && g)--s;
                    // At most one additive Jump/ClimbJump per ordinary
                    // actor update. No extra wall impulse is required.
                    // In Normal/Dash the current directional input sets
                    // Facing before a directional climbjump; in Climb,
                    // pressing away gives a bounded walljump instead.
                    int v=b+40*(jumped&&(!g||m||refinement<3||eastFace[x-WEST]));
                    int vw=w+40*(jumped&&(!g||m||refinement<3||westFace[x-WEST]));
                    int jg=jumped?7:ng;
                    for(int cash=0;cash<=(m==2);cash++){
                        int u=cash?(1201*v+999)/1000:v;
                        int uw=cash?(1201*vw+999)/1000:vw;
                        assert(max(u,uw)<10000); // single precision margin of 1.201
                        int nm=cash?1:m;
                        // Strict overbound of binary32(u*dt); taking floor
                        // +1 permits either rounding tie at half residue.
                        int d=1+(16667*u)/1000000;
                        int left=max(WEST,x-1-(16667*uw)/1000000),right=x+d;
                        if(right>=GOAL)return t;
                        if(m){ // downward dash edge slip: relax lifetime
                            int l=left,r=right;
                            for(int p=left;p<=min(right,left+3);p++)if(lip[p-WEST])l=min(l,p-4);
                            for(int p=right;p>=max(left,right-3);p--)if(lip[p-WEST])r=max(r,p+4);
                            left=max(l,WEST);right=r;
                            if(right>=GOAL)return t;
                        }
                        for(int p=left;p<=right;p++)put(p,u,uw,nc,nm,jg,s);
                    }
                }
            }
            for(int k:active)cur[k]=curW[k]=-1;
            active.swap(used);cur.swap(nxt);curW.swap(nxtW);
        }
        return H+1; // no optimistic hit by H
    }
};
int main(){
    terrain();Solver s;Mark a;int r,H,clean;
    while(cin>>a.x>>a.b>>a.cd>>a.m>>a.g>>r>>H>>clean){
        assert(a.x>=WEST&&a.x<GOAL&&a.b>=0&&a.cd>=0&&a.cd<C&&a.m>=0&&a.m<M&&a.g>=0&&a.g<G&&H<=34);
        cout<<s.run(a,r,H,clean)<<'\n';
    }
}
~~~~~~

<a id="src-value-py"></a>
## value.py

[回到本节](README.md)

~~~~~~python
"""Entry-to-end *brackets*. Lower is the cost of a motion relaxation, upper
is a literal, independently replayed whole word. Never combine different
entry labels to claim a witness. See README.md for the simulation relation.
"""
import argparse
from collections import Counter
import gzip, hashlib, json, math, os
from pathlib import Path
import struct, subprocess, sys, tempfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path[:0]=[str(ROOT/"optimality/upseam"),str(ROOT/"host_port")]
from upseam import EXE, START, compact, final, need, read, req, runs, wslpath
from oracle import join, rows_from_receipt, sha
from corridor_lib import decode

def words():
    d=ROOT/"host_port/finish"
    m=read(d/"terminal-market.json")
    b=gzip.decompress((d/"terminal-dictionary.bin.gz").read_bytes())
    need(hashlib.sha256(b).hexdigest()==m["dictionarySHA"],"word bank")
    p=0;ws=[]
    while p<len(b):
        n,=struct.unpack_from("<I",b,p);p+=4
        ws.append(decode(b[p:p+2*n])+["12,R"]);p+=2*n
    need(p==len(b) and len(ws)==m["suffixes"],"word dictionary length")
    return {a:(q,ws[q["cheapestColumn"]]) for q in m["originsTable"] for a in q["aliases"]}

def validate_geometry():
    m=read(ROOT/"game/map/Celeste_1-ForsakenCity_A.json")
    r=next(r for r in m["rooms"] if r["name"]=="end")
    need((r["x"],r["y"],r["width"],r["height"])==(3840,-3208,320,180),"room bounds")
    native=read(ROOT/"fork1/race_resume/end.state")["solids"]
    need(native["cellWidth"]==native["cellHeight"]==8,"cell size")
    caps=[]
    for c in range(40):
        ys=[]
        for j,row in enumerate(r["solids"]):
            x,y=r["x"]+8*c,r["y"]+8*j
            a=row[c]!="."
            n=native["rows"][(y-native["origin"][1])//8][(x-native["origin"][0])//8]=="1"
            need(a==n,"native room grid mismatch")
            if a:ys.append(y)
        if ys:need(ys==list(range(ys[0],r["y"]+8*len(r["solids"]),8)),"overhang")
        caps.append(ys[0] if ys else 99999)
    rising=[3840+8*i for i in range(1,40) if caps[i]<caps[i-1]]
    falling=[3840+8*i for i in range(1,40) if caps[i]>caps[i-1]]
    need(rising==[3912,3960,3968,3976] and falling==[3856,3888,4024,4048,4064],"wrong face chart")
    need(min(caps)==-3080 and r["spawns"]==[[3896,-3048]],"highest roof/spawn")
    return [rising,falling]

def run_lower(params,exe):
    params=sorted(set(params));stdin="".join(" ".join(map(str,z))+"\n" for z in params)
    r=subprocess.run(["wsl.exe","--exec",wslpath(exe)],input=stdin,text=True,check=True,
                     capture_output=True,timeout=160)
    counts=list(map(int,r.stdout.split()));need(len(counts)==len(params),"DP invoice lost")
    return dict(zip(params,counts))

def make():
    f=validate_geometry()
    heads=sorted((ROOT/"fork1/kemap").glob("*.head"));lookup=words();requests=[];meta=[]
    for h in heads:
        rows=rows_from_receipt(h);need(len(rows)==19,"room count")
        pref=join(rows,enter_after_last=True)
        price,tail=lookup[h.stem]
        meta.append((h,price));requests.extend([req(pref),req(pref+tail)])
    allr=iter(runs(requests)); starts=[]; labels=[]
    def param(x,b,cd,mode,g,r,clean=0):return x,b,cd,mode,g,r,34,clean
    spawn=[param(3896,0,0,0,0,r) for r in range(6)]
    for h,price in meta:
        start,end=next(allr),next(allr);p=start["player"];x,y=p["Position"]
        need(start["stop"]=="done" and start["room"]=="end" and not start["transitioning"] and
             any(e==[final(start)[0],"entered","end"] for e in start["events"]),"not at cut")
        need(end["stop"]=="cutscene" and end["detail"]=="end_city","not a feasible finish")
        need(start["time"]%170000==end["time"]%170000==0,"fractional tick")
        g=start["time"]//170000; u=(end["time"]-start["time"])//170000
        need((g,u)==(price["fee"],price["achieved"]),"archive vs new reference")
        need(p["Speed"]==[0,-105] and p["movementCounter"]==[0,0] and y==-3033 and
             p["StateMachine.State"]==0 and p["Stamina"]==110 and p["Dashes"]==1 and
             p["currentLiftSpeed"]==[0,0] and p["liftSpeedTimer"]<=0 and p["hopWaitX"]==0 and
             p["forceMoveXTimer"]==p["jumpGraceTimer"]==0 and p["AutoJump"] and
             p["varJumpTimer"]==p["dashCooldownTimer"]==0.2 and p["DashDir"][1]<0,
             "outside value enclosure")
        b=math.ceil(abs(p["wallSpeedRetained"])) if p["wallSpeedRetentionTimer"]>0 else 0
        clean=0
        if p["wallBoostTimer"]<=0 and p["wallSpeedRetentionTimer"]<=0:
            clean=2 if p["DashDir"]==[0,-1] and p["dashAttackTimer"]>0 else 1
        target=clean
        if (3898<=x<=3903 and p["wallBoostTimer"]>0 and p["dashAttackTimer"]<=0 and
                p["wallSpeedRetentionTimer"]<=0 and p["wallBoostDir"] in (-1,1)):
            target=(3 if p["wallBoostDir"]==-1 else 4) if p["wallBoostDir"]==p["moveX"] else 5
        par=[param(x,b,11,0,7,r,target if r==5 else clean if r==4 else 0) for r in range(6)]
        starts.extend(par)
        labels.append((par,dict(head=h.stem,headSHA256=sha(h),x=x,g=g,U=u,
                      column=price["cheapestColumn"],attack=p["dashAttackTimer"],
                      initialRetainedAbsCap=b,firstEventClass=target,tailEndsAt=final(end)[0])))
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        exe=Path(tmp)/"relax"
        subprocess.run(["wsl.exe","--exec","g++","-O3","-std=c++17",wslpath(HERE/"relax.cpp"),"-o",wslpath(exe)],
                       check=True,timeout=45)
        low=run_lower(starts+spawn,exe)
    finished=[]
    for par,row in labels:
        # In this table the reported bounds are all BELOW 30. Grant even
        # an instant finish at save+continue after its unavoidable wipe:
        # no unproven convention about the resumed first actor tick needed.
        raw=[min(low[a],30) for a in par]
        levels=[max(raw[:i+1]) for i in range(len(raw))]
        need(levels==sorted(levels) and levels[-1]<=row["U"],"positive control / nesting")
        row.update(L=levels[-1],levels=levels);finished.append(row)
    return dict(model="endvalue-relax/v1",sha256=sha(HERE/"relax.cpp"),CSharp=sha(EXE),
              startSHA256=sha(START),terrain=f,cleanSpawnL=[low[sp] for sp in spawn],entries=finished,
              minimumRelaxedWholeWithinHeads=[min(e["g"]+e["levels"][i] for e in finished) for i in range(6)],
              feasibleWholeWithinHeads=min(e["g"]+e["U"] for e in finished),
              equalBounds=sum(e["L"]==e["U"] for e in finished))
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--write",action="store_true");args=ap.parse_args()
    d=make();out=HERE/"entry-values.json"
    if args.write:out.write_text(json.dumps(d,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    need(read(out)==d,"changed version or labels")
    print(len(d["entries"]),"paid labels; relaxed whole",d["minimumRelaxedWholeWithinHeads"],
          "feasible",d["feasibleWholeWithinHeads"],"exact",d["equalBounds"])
    for x in ("3896_0_0_0","3895_1_0_0","3896_1_0_0","3900_0_-1_0"):
        e=next(e for e in d["entries"] if e["head"]==x);print(x,e["g"],e["levels"],e["U"])
~~~~~~
