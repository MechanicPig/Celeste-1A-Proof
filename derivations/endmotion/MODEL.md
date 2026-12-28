# endmotion · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Bank.lean](Bank.lean)

- [backward.py](#src-backward-py)
- [check.py](#src-check-py)
- [motion.cpp](#src-motion-cpp)
- [probes.py](#src-probes-py)
- [r5trace.py](#src-r5trace-py)
- [release_front.py](#src-release-front-py)
- [testmotion.py](#src-testmotion-py)
- [wallfront.py](#src-wallfront-py)

<a id="src-backward-py"></a>
## backward.py

[回到本节](README.md)

~~~~~~python
"""Price all suffix checkpoints on the original feasible words, not only
the final committed direction. U comes from that checkpoint's own future.
If even the permissive kinetic Bellman program cannot arrive in U-1 paid
updates, the checkpoint value is exact. No conclusion about other states
with the same X, or about routes avoiding these checkpoints, follows.
"""
import argparse,gzip,json,math,tempfile
from pathlib import Path
from testmotion import HERE,FPATH,read,sha,need,compile_bin,launch,stringify
def priced(k,max_tail,write):
    d=json.loads(gzip.decompress(FPATH.read_bytes()));cand={}
    for a in d["cases"]:
        for i,s in enumerate(a["steps"],1):
            u=len(a["steps"])-i
            if not 0<u<=max_tail:continue
            x,rem,mode,cd,vp,vn,rt,ttl=s[:8]
            sub=min(k-1,max(0,math.floor((rem+.5)*k)))
            key=(x,sub,mode,cd,vp,vn,rt,ttl,u)
            cand.setdefault(key,[]).append([a["head"],i,a["raw"][i-1],a["g"]+i])
    ks=sorted(cand);lines=[]
    for p in ks:lines.extend([[p[0],0,0,0,0,0,6,p[-1]-1],list(p[:-1])])
    modelsha=sha(HERE/"motion.cpp")
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        vals=launch(compile_bin(Path(tmp),k),stringify(lines),timeout=240)
    need(len(vals)==len(ks),"short backward table")
    entries=[]
    for key,lo in zip(ks,vals):
        row=dict(cell=list(key[:-1]),L=lo,U=key[-1],labels=cand[key])
        entries.append(row)
    exact=[a for a in entries if a["L"]==a["U"]]
    need(sha(HERE/"motion.cpp")==modelsha,"model changed during solve")
    report=dict(method="local terminal brackets",sub=k,modelSHA=modelsha,
                refSHA=sha(FPATH),maxTail=max_tail,uniqueQueries=len(ks),
                checkedLabels=sum(map(len,cand.values())),exactCells=len(exact),
                exactLabels=sum(len(e["labels"]) for e in exact),
                longestClosed=max(a["U"] for a in exact),entries=entries)
    target=HERE/f"backward-K{k}.json.gz"
    if write:target.write_bytes(gzip.compress(json.dumps(report,separators=(",",":")).encode(),mtime=0))
    need(report==json.loads(gzip.decompress(target.read_bytes())),"checkpoint labels changed")
    print({k:v for k,v in report.items() if k not in ("entries","refSHA","modelSHA")})
    for tag in ("3896_0_0_0","3895_1_0_0"):
        w=sorted((a["L"],L[3],L[1])for a in exact for L in a["labels"] if L[0]==tag)
        print(tag, "longest exact (remaining, paid anchor, local anchor):",w[-1])
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--sub",type=int,default=4);a.add_argument("--tail",type=int,default=20)
    a.add_argument("--write",action="store_true");v=a.parse_args();priced(v.sub,v.tail,v.write)
~~~~~~

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Read-only proof checks. --full also regenerates each physical lower table,
the alternative-input checks and each cut without replacing published data."""
import argparse, gzip, json, math, os, subprocess, sys, tempfile
from fractions import Fraction as F
from pathlib import Path
from testmotion import HERE, ROOT, FPATH, START, EXE, f32, read, sha, need, validate_geometry
from importlib.util import module_from_spec, spec_from_file_location

def solids():
    validate_geometry()
    m=read(ROOT/'game/map/Celeste_1-ForsakenCity_A.json')
    rooms={r['name']:r for r in m['rooms']}
    need((rooms['12a']['y'],rooms['end']['y']+rooms['end']['height'])==(-3024,-3028),"upward seam")
    for name in ('12a','end'):
        g=read(ROOT/'fork1/race_resume'/f'{name}.state')['solids']
        ox,oy=g['origin']
        need(g['cellWidth']==g['cellHeight']==8,"grid scale")
        def tile(x,y):
            i=(x-ox)//8;j=(y-oy)//8
            need(0<=i<g['cellsX'] and 0<=j<g['cellsY'],"unobserved tile")
            return g['rows'][j][i]=='1'
        for y in range(-3048,-3016,8):
            for x in range(3840,4144,8):
                need(tile(x,y)==(not 3888<=x<3912),"hole in aperture")
        for h in (6,11):
            for foot in range(-3033,-3016):
                # A shared in-body row suffices to require this aperture.
                ry=max(-3048,foot-h)
                need(ry<min(-3016,foot),"unconstrained body")
                ok=[x for x in range(3840,4144) if not any(tile(xx,ry) for xx in range(x-4,x+4))]
                need(ok==list(range(3892,3909)),"unexpected X at seam")

def arithmetic():
    dt=F.from_float(f32(.0166667)); eps=F(1,2**15)
    for k in (2,4):
        for v in range(4096):
            need(math.ceil(k*(v*dt+eps))<=1+k*16667*v//1000000,"forward rounding")
            real=math.ceil(f32(v*f32(1.2)))
            cap=(1201*v+999)//1000
            need(real<=cap,"down conversion")
        for d in range(-1,k*(4077-3844)+1):
            # For a FREE step both endpoints in this room imply that its
            # displacement and rounding intermediates are less than 235.
            # Include both of their binary32 rounding errors and allow
            # either representation of a half-pixel tie.
            iv=1+((d+1)*6001+100*k-1)//(100*k)
            need(math.ceil((F(d+1,k)+eps)/dt)<=iv,"inverse rounding")
        need(k*eps<1,"no wrong-sign bin beyond one unit")
    need(dt*160 < F(2667,1000) and dt*40<F(667,1000) and dt*105<F(1751,1000),
         "opening strip ascent")
    need(f32(f32(900)*float(dt))<15.001 and f32(f32(1000*f32(.65))*float(dt))<10.834,
         "early acceleration")
    for j in range(6):
        vmax=F(-59998,1000)+F(15001,1000)*(j+1)
        need(vmax*dt+eps <= F(-748+251*j,1000),"terminal pre-contact enclosure")

def compare_receipts():
    model=sha(HERE/'motion.cpp')
    cap=json.loads(gzip.decompress(FPATH.read_bytes()))
    need(cap['start']==sha(START) and cap['sim']==sha(EXE),"capture basis")
    for k in (2,4):
        z=read(HERE/f'values-K{k}.json')
        need(z['modelSHA']==model and z['captureSHA']==sha(FPATH) and len(z['cases'])==56,"value basis")
        need(all(30+16-2>=a['L'] and a['L']<=a['U'] for a in z['cases']),"save-and-quit cut")
        need(all(a['L']<=30+16-2 for a in z['families']),"family save-and-quit cut")
        need((min(a['g']+a['L'] for a in z['cases']),min(a['g']+a['U'] for a in z['cases']))==
             (z['labelWholeL'],z['labelWholeU'])==(2867,2887),"unpaired prefix fee")
    b=json.loads(gzip.decompress((HERE/'backward-K4.json.gz').read_bytes()))
    need(b['modelSHA']==model and b['refSHA']==sha(FPATH) and b['exactLabels']==506,"backward basis")
    a=read(HERE/'release-front.json')
    need(a['motionSHA']==model and a['rootSHA']==cap['start'] and a['simSHA']==cap['sim'] and
         a['paidLower']==a['paidWitness']==17 and sum(c['words'] for c in a['cells'])==64,"release cut")
    for d in (1,2,3):
        w=read(HERE/f'wallfront-{d}.json')
        need(w['modelSHA']==model and w['headSHA']==a['headSHA'] and w['simSHA']==cap['sim'] and
             w['branches']==sum(w['counts'].values())==24**d and w['L']==w['U']==17+d and
             w['bareL']+9>=w['U'] and not w['unresolvedRepresentatives'],"wall cut")

def lean(env):
    sp=spec_from_file_location('old_endvalue_checker',ROOT/'optimality/endvalue/check.py')
    mod=module_from_spec(sp);sp.loader.exec_module(mod)
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        e=dict(env,LEAN_PATH=tmp)
        mod.lean(['-o',Path(tmp)/'End52.olean',ROOT/'optimality/end52/End52.lean'],e)
        print(mod.lean([HERE/'Bank.lean'],e),end='')

if __name__=='__main__':
    arg=argparse.ArgumentParser();arg.add_argument('--full',action='store_true');args=arg.parse_args()
    env=dict(os.environ,PYTHONUTF8='1',PYTHONDONTWRITEBYTECODE='1')
    solids();arithmetic();compare_receipts();lean(env)
    print('native seam grids, kinetic rounding, scope/fingerprints, Lean: OK',flush=True)
    if args.full:
        def call(s):
            script,*opts=s.split()
            subprocess.run([sys.executable,str(HERE/script),*opts],check=True,env=env,timeout=540)
        for s in ('testmotion.py --sub 2 --mutants','testmotion.py --sub 4','probes.py --sub 4',
                  'backward.py --sub 4 --tail 20','release_front.py',
                  'wallfront.py --depth 1','wallfront.py --depth 2','wallfront.py --depth 3'):
            call(s)
~~~~~~

<a id="src-motion-cpp"></a>
## motion.cpp

[回到本节](README.md)

~~~~~~cpp
// End-room optimistic Bellman program. No engine or simulator internals.
// Cost is active actor updates. Paid nonmoving updates may be skipped.
// X is (integer actor center, interval for its rounding remainder).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
#ifndef SUB
#define SUB 2
#endif
constexpr int K=SUB, WEST=3844, GOAL=4077, W=GOAL-WEST;
// This is a SYMBOL, not a numerical speed bound. Any real magnitude above
// the finite threshold is represented by infinity; dpix then covers the
// whole in-room horizontal domain. Free-motion inverse and impact stamps
// remain distinct even when an incoming receipt is arbitrarily large.
constexpr int INF=4096;
static_assert(K>=2&&K%2==0);
enum Mode{ENTRY, NORMAL, DELAYED, CAST, ACTIVE, DOWN, AIRCAST, AIR, AIRLOCK, MODES};
constexpr int SZ=W*K*12*MODES*8;
struct Record{
    // signed upper envelopes after horizontal motion. CAST uses these two
    // fields for beforeDashSpeed ONLY, not for free movement on F0.
    short p=-1,n=0;
    // maximum eligible right/left receipt with >=j+1 opportunities.
    array<short,8> r{};
    // Ghost field for a still-positive engine timer whose next operation
    // must be cancellation. It is observable in C# diagnostics, but is
    // NOT a spendable speed. Used only for one-step differential checking.
    array<short,8> dead{};
};
struct In {int x,attack,boost,oldMove,ret,retTicks,spawn;};
inline int cell(int x,int sub){return (x-WEST)*K+sub;}
inline int cx(int p){return WEST+p/K;}
inline int addr(int p,int c,int m,int g){return ((p*12+c)*MODES+m)*8+g;}
int dpix(int v){return v>=INF?(W+4)*K:1+(K*16667*v)/1000000;}
int inv(int bins){ // upper positive speed compatible with this subcell displacement
    return bins < -1 ? 0 : 1+((bins+1)*6001+100*K-1)/(100*K);
}
int mul(int x){return min(INF,(1201*x+999)/1000);}
using A8=array<short,8>;
constexpr int er[]={3912,3960,3968,3976};
constexpr int el[]={3856,3888,4024,4048,4064};
struct Geo{
    bool nearE=false,nearW=false,shortE=false,shortW=false;
    bool flushE=false,flushW=false;
    bool slipE=false,slipW=false;
};
array<Geo,W> geo;
void buildgeo(){
    for(int x=WEST;x<GOAL;x++){
        auto& a=geo[x-WEST];
        for(int e:er){int gap=e-x-4;
            a.nearE|=gap>=0&&gap<5;a.shortE|=gap>=0&&gap<3;
            a.flushE|=gap==0;}
        for(int e:el){int gap=x-4-e;
            a.nearW|=gap>=0&&gap<5;a.shortW|=gap>=0&&gap<3;
            a.flushW|=gap==0;}
        for(int e:{3840,3856,3888,3912,3960,3968,3976,4024,4048,4064,4160}){
            a.slipE|=x>=e && x<e+4;
            a.slipW|=x<=e && x>e-4;
        }
    }
}
struct Solver{
    vector<Record> cur,buf;
    vector<int> active,used;
    In in{};
    int hit=0,t=0,fromX=0;bool auditing=false;
    A8 ghost{};
    bool sealed()const{
        // Horizontal motion is before the primary vertical move. In the
        // first five updates even a first-frame WB+bridge cannot clear
        // the side at -3048 before H. Without a live up attack grant 6.
        return in.spawn!=1 && in.spawn!=6 && t<=(in.attack?5:6);
    }
    bool family()const{return in.spawn>=2&&in.spawn<=4;}
    // audit can report the union of states at a paid layer, not a
    // differential claim that a particular witness generated that cell.
    Solver():cur(SZ),buf(SZ){}
    inline void put(int p,int cd,int mode,int g,int vp,int vn,const A8& r){
        if(p>=W*K){hit=1;return;}
        p=max(0,p);
        int i=addr(p,cd,mode,g);
        auto& b=buf[i];
        if(b.p<0)used.push_back(i);
        b.p=max<int>(b.p,min(INF,vp));b.n=max<int>(b.n,min(INF,vn));
        for(int j=0;j<8;j++)b.r[j]=max(b.r[j],r[j]);
#ifndef OMIT_GHOST
        if(auditing&&sealed()&&cx(p)!=fromX)
            for(int j=0;j<8;j++)b.dead[j]=max(b.dead[j],ghost[j]);
#endif
    }
    // Optional vertical landing after the primary MoveH. Conversion
    // on landing is AFTER the move. A downward overslip returns before
    // conversion, and only the dash state can take it.
    inline void land(int p,int c,int m,int g,int vp,int vn,const A8& r,bool slip,bool cash){
        if(p>=W*K){hit=1;return;}
        p=max(0,p);
        put(p,c,m,g,vp,vn,r);
        if(cash&&(m==DOWN||m==DELAYED))
            put(p,c,m==DOWN?ACTIVE:NORMAL,0,mul(vp),mul(vn),r);
        if(!slip)return;
        auto a=geo[p/K];
        for(int s:{-1,1})if(s>0?a.slipE:a.slipW){
            for(int j=1;j<=4;j++){
                int q=p+s*j*K;
                put(q,c,m,g,vp,vn,r); // partial or full MoveHExact
                // The correction itself can hit a side, zeroing remainder,
                // not velocity, since it uses no collision callback.
                int xi=cx(p)+s*(j-1);
                if(xi>=WEST&&xi<GOAL&&(s>0?geo[xi-WEST].flushE:geo[xi-WEST].flushW))
                    put(cell(xi,K/2),c,m,g,vp,vn,r);
            }
        }
    }
    // One requested velocity interval for the primary horizontal move.
    // All colliding paths, including dash corner correction, get their
    // own outcome. Do not apply the free-flight inverse estimate to them.
    inline void move(int p,int c,int m,int g,int vp,int vn,const A8& r,
                     bool dashAtMove,bool slip,bool cash,int redeemed,int forced=0){
        vp=min(vp,INF);vn=min(vn,INF);
        int x=cx(p),left=p-dpix(vn),right=p+dpix(vp);
        int lfree=left,rfree=right;
        // Fixed WJ speed, not 'anything up to 170'. With no incoming
        // lift, either ordinary or super WJ moves at LEAST 130 away.
        const int lower=K*130*16666/1000000;
        if(forced>0)lfree=max(lfree,p+lower);
        if(forced<0)rfree=min(rfree,p-lower);
        if(sealed()){
            lfree=max(lfree,cell(3892,0));rfree=min(rfree,cell(3908,K-1));
        }
        // At update six only a preceding WB could have raised the foot
        // over the bridge early. A real earlier WB sets +/-170 and clears
        // wallBoost. In the narrow cage it moves away from its only wall:
        // an old blocked opposite receipt cancels before another physical
        // motion, and an unblocked receipt was already returned. With no
        // local dash, 5*40 additional speed is an overestimate. Use 512.
        bool earlyWB=in.spawn!=1 && in.spawn!=6 && t==6 && in.attack;
        if(earlyWB){lfree=max(lfree,p-dpix(512));rfree=min(rfree,p+dpix(512));}
        // Do not impose the 512 bound on physical moves WITHIN the slot.
        if(earlyWB){lfree=min(lfree,max(left,cell(3892,0)));
                   rfree=max(rfree,min(right,cell(3908,K-1)));}
        if(rfree>=W*K){hit=1;if(!auditing)return;rfree=W*K-1;}
        for(int q=max(0,lfree);q<=rfree;q++){
            int a=min(vp,inv(q-p)),b=min(vn,inv(p-q));
            // In the guaranteed low shaft, carrying the OLD receipt away
            // from its flush requires velocity pointing away. On the next
            // update that receipt is cancelled before it can launch (see
            // low-shaft proof, including a queued neutral wall refund).
            // Applies to a zero incoming hopWaitX; new ClimbHop is not
            // available during these rising updates.
            land(q,c,m,g,a,b,sealed()&&cx(q)!=x?A8{}:r,slip,cash);
            if(hit&&!auditing)return;
        }
        for(int sign:{-1,1}){
            int v=sign>0?vp:vn;if(!v)continue;
            auto contact=[&](int e){
                int xf=e-sign*4;
                if((xf-x)*sign<0 || xf<WEST || xf>=GOAL)return;
                if(sealed()&&(sign>0?xf!=3908:xf!=3892))return;
                // At least one extra pixel must be requested beyond flush.
                // Use a conservative bin/rounding window for the request.
                int far=sign>0?right:left;
                if(sign>0 ? far<(xf-WEST)*K : far>(xf-WEST+1)*K-1)return;
                // A RELEASE can only occur when the one-pixel probe in
                // the saved direction is clear. At the exact same flush
                // it cannot be a fresh impact into the very same face.
                if(xf==x && redeemed==sign)return;
                A8 add=sealed()&&xf!=x?A8{}:r;for(int j=(sign<0?4:0);j<(sign<0?8:4);j++)
#ifdef OMIT_STAMP
                    static_cast<void>(j);
#else
                    add[j]=max<int>(add[j],v);
#endif
                land(cell(xf,K/2),c,m,g,0,0,add,slip,cash);
                if(dashAtMove)
                    land(cell(xf+sign,K/2),c,m,g,sign>0?v:0,sign<0?v:0,r,slip,cash);
            };
            if(sign>0){for(int e:er)contact(e);}
            else {for(int e:el)contact(e);}
        }
        // Western level clamp zeros Speed.X; keep latent receipts and
        // allow the reset to exact integer as well as boundary residue.
        if(left<0)for(int z=0;z<K;z++)land(cell(WEST,z),c,m,g,0,0,r,slip,cash);
    }
    void route(int p,int cd,int m,int g,int pos,int neg,const A8& aged,int redeemed){
        int x=cx(p),nc=max(0,cd-1),ng=max(0,g-1);
        auto a=geo[x-WEST];
        bool central=x>=3865&&x<=3951;
        if(m==AIR && !central)m=ACTIVE;
        if(m==AIRLOCK && !central)m=NORMAL;
        bool entry=(m==ENTRY),normal=entry||m==NORMAL||m==DELAYED||m==AIRLOCK;
        bool ne=a.nearE,nw=a.nearW;
        if(entry&&!in.attack){ne=a.shortE;nw=a.shortW;}
        // During natural upward entry through the first eleven updates,
        // autojump precludes grabbing/ordinary landing. Old wall speed
        // and an actually eligible old wallBoost are still allowed.
        if(entry){
            if(in.boost>0||family())pos=max(pos,130);
            if(in.boost<0||family())neg=max(neg,130);
            pos=min(max(90,pos),pos+11);neg=min(max(90,neg),neg+11);
            // All no-impulse/no-local-cast sources at these three dates
            // are already above the central bridge. Keep remote walls if
            // high inherited speed could have brought the body that far.
            if(cd<=2&&x>=3865&&x<=3951){ne=nw=false;}
        }else{
            // Includes old/renewed neutral wallboost, ClimbHop and running.
            pos=max(pos,130);neg=max(neg,130);
        }
        bool exactE=a.flushE&&redeemed==1,exactW=a.flushW&&redeemed==-1;
        auto toward=[&](int bp,int bn,int nextmode){
            // Normal/Climb directional +40 on a right-hand wall points
            // right. The buffered dash sampler is more forgiving: grant
            // either sign there. A no-direction CJ can keep either speed.
            bool se=ne&&!exactE,sw=nw&&!exactW;
            bool ground=normal&&!entry&&!g;
            if(ground||se||sw){
                int upper=bp+(ground||se||(!normal&&sw)?40:0);
                int lower=bn+(ground||sw||(!normal&&se)?40:0);
                move(p,nc,nextmode,7,upper,lower,aged,false,false,false,redeemed);
            }
            if(ne||nw){ // WJ/WB, away from the wall
                int peak=entry&&!in.attack?130:170;
                if(nw)move(p,nc,nextmode,7,peak,0,aged,false,false,false,redeemed,1);
                if(ne)move(p,nc,nextmode,7,0,peak,aged,false,false,false,redeemed,-1);
            }
        };
        if(normal){
            int out=entry?(cd==1?NORMAL:ENTRY):m==AIRLOCK?NORMAL:m;
            int lock=entry?(cd==1?7:0):ng;
            move(p,nc,out,lock,pos,neg,aged,false,false,!entry&&g<=1,redeemed);
            if(hit&&!auditing)return;
            // Ended a flat/up dash still off the flat floor, with no
            // coyote or charge. Standard controls resume after this one
            // conservative free-motion update.
            if(m==AIRLOCK)return;
            toward(pos,neg,m==DELAYED?DELAYED:NORMAL);
            if(!entry&&!g && (ne||nw)){
                // ClimbBegin sets vx=0; it may pull two whole pixels.
                for(int j=-2;j<=2;j++) put(p+K*j,nc,m,0,0,0,aged);
            }
            if(!entry&&cd==0)
                put(p,11,(in.spawn==5&&t<=14&&central)?AIRCAST:CAST,0,pos,neg,A8{});
            return;
        }
        bool launch=m==CAST||m==AIRCAST;
        bool air=m==AIRCAST||m==AIR;
        if(launch||m==ACTIVE||m==AIR){
            int bp=launch?max(pos,240):pos,bn=launch?max(neg,240):neg;
            // A committed flat/up dash either continues without impulses,
            // cancels at a wall, or becomes a single fixed super/hyper.
            int oc=cd==1?(air?AIRLOCK:NORMAL):(air?AIR:ACTIVE);
            move(p,nc,oc,0,cd==1?160:bp,cd==1?160:bn,aged,cd!=1,false,false,redeemed);
            if(hit&&!auditing)return;
            if(!air){
                move(p,nc,NORMAL,4,325,325,aged,false,false,false,redeemed);
                toward(bp,bn,NORMAL);
            }
        }
        if(launch||m==DOWN){
            int bp=launch?max(pos,170):pos,bn=launch?max(neg,170):neg;
            int oc=cd==1?DELAYED:DOWN;
            move(p,nc,oc,0,bp,bn,aged,cd!=1,cd!=1,true,redeemed);
            if(hit&&!auditing)return;
            // First onGround down-diagonal conversion is BEFORE moving.
            if(launch&&!air)
                move(p,nc,ACTIVE,0,mul(bp),mul(bn),aged,true,false,false,redeemed);
            if(!air)toward(bp,bn,DELAYED);
        }
    }
    void init(Record& r,const In& a){
        r=Record{};r.p=0;
        for(int j=0;j<a.retTicks;j++)r.r[j+(a.ret<0?4:0)]=abs(a.ret);
    }
    struct Sample{int x,sub,mode,cd,vp,vn,rt,ttl;};
    // Every observation is after one *paid* active update. Restrict to the
    // same literal prefix after EACH step; inject only its actual current
    // velocity and actual receipt (outward integral speed enclosure).
    void expand(int k){
        int z=k,g=z%8;z/=8;int m=z%MODES;z/=MODES;int cd=z%12,p=z/12;
        auto& s=cur[k];A8 old=s.r,aged={old[1],old[2],old[3],0,old[5],old[6],old[7],0};
        auto side=geo[p/K];
        // If the one-pixel probe cannot hit a side, the old voucher has
        // to be returned or cancelled NOW, even if the speed is small.
        if(!side.flushE)for(int j=0;j<4;j++)aged[j]=0;
        if(!side.flushW)for(int j=4;j<8;j++)aged[j]=0;
        fromX=cx(p);ghost=aged;
        // Before clearance a blocked old receipt may not migrate through
        // the wall as actual current speed. After clearance allow release.
        route(p,cd,m,g,s.p,s.n,aged,0);
        ghost=A8{};
#ifndef OMIT_RETURN
        int rp=old[0],rn=old[4];
        if(in.spawn!=1&&in.spawn!=6&&t==6){if(side.flushE)rp=min(rp,512);if(side.flushW)rn=min(rn,512);}
        if((!hit||auditing) && rp>s.p && !(sealed()&&side.flushE))
            route(p,cd,m,g,rp,s.n,A8{},1);
        if((!hit||auditing) && rn>s.n && !(sealed()&&side.flushW))
            route(p,cd,m,g,s.p,rn,A8{},-1);
#endif
    }
    int audit(In a,const vector<Sample>& tr){
        in=a;auditing=true;fill(cur.begin(),cur.end(),Record{});fill(buf.begin(),buf.end(),Record{});
        int start=addr(cell(a.x,K/2),a.spawn==1?0:11,a.spawn==1?NORMAL:ENTRY,0);
        init(cur[start],a);active={start};
        for(t=1;t<=(int)tr.size();t++){
            used.clear();hit=0;
            for(int k:active)expand(k);
            for(int k:active)cur[k]=Record{};
            active.clear();auto h=tr[t-1];
            if(h.x>=GOAL)return hit&&t==(int)tr.size()?0:t;
            for(int k:used){
                int z=k/8,m=z%MODES;z/=MODES;int cd=z%12,p=z/12;
                auto& s=buf[k];
                if(p==cell(h.x,h.sub) && cd==h.cd &&
                   (m==h.mode || ((m==ENTRY||m==AIRLOCK||m==DELAYED)&&h.mode==NORMAL) ||
                    (m==AIRCAST&&h.mode==CAST)||(m==AIR&&h.mode==ACTIVE)) &&
                   s.p>=h.vp && s.n>=h.vn &&
                   (!h.ttl||max(s.r[(h.rt<0?4:0)+h.ttl-1],s.dead[(h.rt<0?4:0)+h.ttl-1])>=abs(h.rt))){
                    auto& n=cur[k];n=Record{};n.p=h.vp;n.n=h.vn;
                    int o=h.rt<0?4:0;
                    for(int j=0;j<h.ttl;j++){
                        if(s.r[o+h.ttl-1]>=abs(h.rt))n.r[o+j]=abs(h.rt);
                        if(s.dead[o+h.ttl-1]>=abs(h.rt))n.dead[o+j]=abs(h.rt);
                    }
                    active.push_back(k);
                }
                s=Record{};
            }
            if(active.empty())return t;
        }
        return 0;
    }
    int run(In a,int H,const Sample* saved=nullptr){
        auditing=false;in=a;fill(cur.begin(),cur.end(),Record{});fill(buf.begin(),buf.end(),Record{});
        active.clear();
        int lo=family()?3892:a.x,hi=family()?3908:a.x;
        for(int x=lo;x<=hi&&!saved;x++){
            int start=addr(cell(x,K/2),a.spawn==1?0:11,a.spawn==1?NORMAL:ENTRY,0);
            init(cur[start],a);active.push_back(start);
            if(family()) {
                // Whole boxes, no archive fee. 2: either signed retention
                // at every X. 3: an active one must point into a wall at
                // distance <=3. 4: an active one must point at its flush.
                cur[start].r.fill(0);int near=a.spawn==2?16:a.spawn==3?3:0;
                for(int i=0;i<4;i++){
                    if(3908-x<=near)cur[start].r[i]=min(INF,abs(a.ret));
                    if(x-3892<=near)cur[start].r[i+4]=min(INF,abs(a.ret));
                }
            }
        }
        if(saved){
            auto h=*saved;
            int start=addr(cell(h.x,h.sub),h.cd,h.mode,0); // grant full ground grace
            auto& b=cur[start];b.p=h.vp;b.n=h.vn;
            for(int j=0;j<h.ttl;j++)b.r[(h.rt<0?4:0)+j]=abs(h.rt);
            active.push_back(start);
        }
        hit=0;
        for(t=1;t<=H;t++){
            used.clear();
            for(int k:active){
                expand(k);
                if(hit)return t;
            }
            for(int k:active)cur[k]=Record{};
            cur.swap(buf);active.swap(used);
        }
        return H+1;
    }
};
int main(){
    buildgeo();Solver s;In a;int H;
    while(cin>>a.x>>a.attack>>a.boost>>a.oldMove>>a.ret>>a.retTicks>>a.spawn>>H){
        assert(a.x>=WEST&&a.x<GOAL&&a.retTicks>=0&&a.retTicks<=4&&H<=44&&H>=-80);
        if(H>=0&&a.spawn==6){Solver::Sample f;cin>>f.x>>f.sub>>f.mode>>f.cd>>f.vp>>f.vn>>f.rt>>f.ttl;
                             cout<<s.run(a,H,&f)<<"\n";}
        else if(H>=0)cout<<s.run(a,H)<<"\n";
        else{vector<Solver::Sample> w(-H);for(auto& f:w)cin>>f.x>>f.sub>>f.mode>>f.cd>>f.vp>>f.vn>>f.rt>>f.ttl;
             cout<<s.audit(a,w)<<"\n";}
    }
}
~~~~~~

<a id="src-probes-py"></a>
## probes.py

[回到本节](README.md)

~~~~~~python
"""Independent, off-incumbent holds/presses at the aperture and first cast.
Check consecutive true C# states, not just the cheapest feasible tails.
"""
import argparse,gzip,json,sys,tempfile
from pathlib import Path
from testmotion import (HERE,ROOT,compile_bin,fixture,launch,need,params,req,
                        runs,sample,sha,sim,join,rows_from_receipt,EXE,START)
P=HERE/"branch-controls.json.gz"
def plans():
    for tag in ("3896_0_0_0","3895_1_0_0","3908_0_0_1","3900_0_-1_0"):
        for aim in ("R","L","R,D","R,U","U","D"):
            for late in (0,2):
                # Not an input dictionary used for the proof. Deliberately
                # put K on the first live aim, to separate air from a
                # grounded buffered cancel. Alternate the approach side.
                approach=(["4,L","1,J","6,R"] if late else ["4,R","1,L,G,K","6,L"])
                tail=approach+(["2,R"] if late else [])+["1,X","3,"+aim,"1,"+aim+",K",
                    "3,R","1,R,G,J","6,R","1,R,D,X","3,R,D","1,R,D","3,R",
                    "1,R,K","8,R","1,R,U,Z","4,R,U","4,R,J","8,R"]
                yield tag,aim,late,tail

def capture():
    groups=list(plans());items=[]
    for i in range(0,len(groups),6):
        requests=[]
        for tag,aim,late,tail in groups[i:i+6]:
            pref=join(rows_from_receipt(ROOT/"fork1/kemap"/(tag+".head")),enter_after_last=True)
            raw=sim.expand(tail)
            requests.append({"batch":[req(pref+sim.compress(raw[:cut])) for cut in range(len(raw)+1)]})
        for (tag,aim,late,tail),b in zip(groups[i:i+6],runs(requests)):
            rs=b["results"];s=rs[0];g=s["time"];a=[]
            for q in rs[1:]:
                need(q["ok"] and not q["warnings"],"reference")
                if q["stop"] not in ("done","cutscene") or q["room"]!="end" or q["transitioning"]:break
                if q["time"]==g:continue
                need(q["time"]-g==170000,"clock");g=q["time"];a.append(sample(q["player"]))
                if q["stop"]=="cutscene":break
            need(len(a)>=12,"trivially short")
            items.append(dict(head=tag,aim=aim,late=late,inputs=tail,params=params(s["player"]),steps=a))
    return dict(sim=sha(EXE),start=sha(START),items=items)
def check(d,k,b):
    need((d["sim"],d["start"])==(sha(EXE),sha(START)),"probe source changed")
    cases=d["items"];o=launch(b,"".join(fixture(a,k) for a in cases))
    bad=[(a["head"],a["aim"],a["late"],t,a["steps"][t-1]) for a,t in zip(cases,o) if t]
    need(len(o)==len(cases) and not bad,("first failing counterfactuals",bad[:6]))
    print("off-incumbent prefixes",len(cases),"paid checks",sum(len(a["steps"]) for a in cases),flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--write",action="store_true");p.add_argument("--capture",action="store_true")
    p.add_argument("--sub",type=int,default=2);a=p.parse_args()
    if a.capture:
        r=capture()
        if a.write:P.write_bytes(gzip.compress(json.dumps(r,separators=(",",":")).encode(),mtime=0))
        need(r==json.loads(gzip.decompress(P.read_bytes())),"probe prices changed")
    else:r=json.loads(gzip.decompress(P.read_bytes()))
    with tempfile.TemporaryDirectory(dir=HERE) as t:check(r,a.sub,compile_bin(Path(t),a.sub))
~~~~~~

<a id="src-r5trace-py"></a>
## r5trace.py

[回到本节](README.md)

~~~~~~python
"""Instrument only provenance of endvalue R5 (no change to its transitions).
The resulting spine tracks the east cap's winning writer. A west cap at the
same cell might have a different writer: this is NOT a physical input word.
"""
from pathlib import Path
import json,subprocess,sys,tempfile
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/"optimality/upseam"))
from upseam import read,sha,wslpath,need
src=ROOT/"optimality/endvalue/relax.cpp"
def trace(tmp):
    need(sha(src)==read(ROOT/"optimality/endvalue/entry-values.json")["sha256"],"not archived R5")
    s=src.read_text(encoding="utf-8")
    def insert(old,new,n=1):
        nonlocal s
        need(s.count(old)==n,"instrumentation anchor "+old)
        s=s.replace(old,new)
    insert("struct Solver {",'''struct Rec{int parent,action,cap;};
struct Solver {
    int tick,from,action; vector<vector<Rec>> history;
    void dump(int cap){
        vector<array<int,5>> v={{tick,GOAL,cap,action,-1}};
        for(int k=from,t=tick-1;k>=0;t--){
            Rec h=history[t][k];v.push_back({t,WEST+k/(C*M*G*S),h.cap,h.action,k});k=h.parent;
        }
        reverse(v.begin(),v.end());
        for(auto v0:v)cerr<<v0[0]<<" "<<v0[1]<<" "<<v0[2]<<" "<<v0[3]<<" "<<v0[4]<<"\\n";
    }''')
    insert("nxt[k]=max(nxt[k],b);","if(b>nxt[k])history[tick][k]={from,action,b}; nxt[k]=max(nxt[k],b);")
    insert("active.clear();","history.assign(H+1,vector<Rec>(SZ,{-2,-9,-1})); active.clear();")
    insert("if(t<=12)for", "tick=t; if(t<=12)for")
    insert("cur[key]=max(cur[key],h.b);","if(h.b>cur[key])history[t-1][key]={-1,-1,h.b}; cur[key]=max(cur[key],h.b);")
    insert("if(cd==0) put","from=k; action=8; if(cd==0) put")
    insert("if(right>=GOAL)return t;","if(right>=GOAL){action=jumped+2*cash;dump(u);return t;}",2)
    insert("for(int p=left;p<=right;p++)put","action=jumped+2*cash; for(int p=left;p<=right;p++)put")
    code=tmp/"trace.cpp";code.write_text(s,encoding="utf-8");exe=tmp/"trace"
    subprocess.run(["wsl.exe","--exec","g++","-O3","-std=c++17",wslpath(code),"-o",wslpath(exe)],
                   timeout=45,check=True)
    path={}
    for name,x,b,clean in (("regular",3896,0,1),("WB",3895,0,2),("westRefund",3900,0,3)):
        r=subprocess.run(["wsl.exe","--exec",wslpath(exe)],input=f"{x} {b} 11 0 7 5 34 {clean}\n",
                         capture_output=True,text=True,timeout=40,check=True)
        result=[list(map(int,line.split())) for line in r.stderr.strip().splitlines()]
        need(result[-1][0]==int(r.stdout) and result[-1][1]==4077,"bad trace")
        path[name]=result
    return path
if __name__=="__main__":
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:a=trace(Path(tmp))
    p=HERE/"r5-spines.json"
    if "--write" in sys.argv:p.write_text(json.dumps(a,indent=1)+"\n",encoding="utf-8")
    need(a==read(p),"trace changed")
    for k,v in a.items():print(k,[(t,x,b,act) for t,x,b,act,_ in v if act!=0])
~~~~~~

<a id="src-release-front-py"></a>
## release_front.py

[回到本节](README.md)

~~~~~~python
"""Coupled exact continuation at the last retention-return anchor of the
2834 canonical entrance. At most two horizontal effects per forced-air
update, all six samples. See Bank.lean and README.md for the coverage proof."""
import argparse,itertools,json,math,sys,tempfile
from pathlib import Path
from testmotion import (HERE,ROOT,FPATH,EXE,START,compile_bin,need,read,runs,req,join,plan,sim,
                        words,sha,sample,f32,launch,stringify)
import gzip
def calc():
    d=json.loads(gzip.decompress(FPATH.read_bytes()))
    tag="3896_0_0_0";a=next(c for c in d["cases"] if c["head"]==tag)
    h=ROOT/"fork1/kemap"/(tag+".head");p,w=plan(h,words());cut=a["raw"][35]
    prefix=p+sim.compress(sim.expand(w)[:cut]);patterns=list(itertools.product(("R",""),repeat=6))
    z,q,stop=runs([req(prefix),{"batch":[req(prefix+sim.compress(b)) for b in patterns]},req(p+w)])
    s=z["player"]
    need(z["time"]==2870*170000 and stop["time"]-z["time"]==17*170000 and
         stop["detail"]=="end_city" and s["Position"]==[3972,-3080],"wrong anchor/witness")
    need(s["StateMachine.State"]==s["Dashes"]==s["jumpGraceTimer"]==s["wallBoostTimer"]==
         s["hopWaitX"]==s["forceMoveXTimer"]==s["dashAttackTimer"]==0 and
         s["currentLiftSpeed"]==[0,0] and s["liftSpeedTimer"]<=0 and
         s["varJumpTimer"]==0 and s["wallSpeedRetentionTimer"]>0 and
         351<s["wallSpeedRetained"]<=352 and s["Speed"][0]>0 and
         s["Speed"][1]<-59.998 and s["movementCounter"][1]<.373,
         "anchor does not satisfy return/air contract")
    dt=f32(.0166667)
    friction={k:f32(f32(f32(400 if k=="R" else 1000)*f32(.65))*dt) for k in ("R","")}
    cells={}
    # True initial y and fastest descent: even the most positive Y cannot
    # make a support at the START of any of the next six updates. Terrain
    # has no surface higher than -3080. Positions below are NOT cut by y
    # trajectories of the 64 representative words.
    for b,r in zip(patterns,q["results"]):
        need(r["ok"] and not r["warnings"] and r["stop"]=="done" and
             r["time"]-z["time"]==6*170000,"air reference")
        x=s["Position"][0];rem=f32(s["movementCounter"][0]);v=f32(s["wallSpeedRetained"])
        for k in b:
            v=f32(v-friction[k]);need(v>90,"run branch")
            rem=f32(rem+f32(v*dt));i=round(rem);x+=i;rem=f32(rem-i)
            need(3972<=x<=4020,"left clean interior")
        end=r["player"]
        need(x==end["Position"][0] and rem==f32(end["movementCounter"][0]) and
             v==f32(end["Speed"][0]) and end["Dashes"]==0 and end["wallSpeedRetentionTimer"]<=0,
             "binary32 horizontal recurrence disagrees with C#")
        i= min(3,max(0,math.floor((rem+.5)*4)))
        key=(x,i,1,0,math.ceil(v),0,0,0)
        cells[key]=cells.get(key,0)+1
    ps=sorted(cells);need(sum(cells.values())==64,"incomplete horizontal cover")
    lines=[]
    for k in ps:lines.extend([[k[0],0,0,0,0,0,6,10],list(k)])
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:v=launch(compile_bin(Path(tmp),4),stringify(lines))
    need(len(v)==len(ps) and min(v)==11,"a discounted route remains")
    return {"tag":tag,"rootSHA":sha(START),"headSHA":sha(h),"simSHA":sha(EXE),
            "motionSHA":sha(HERE/"motion.cpp"),"roomRawCut":cut,"localPaidCut":36,
            "absolutePaidCut":2870,"anchor":{k:s[k] for k in ("Position","movementCounter","Speed",
            "wallSpeedRetained","wallSpeedRetentionTimer","Dashes","jumpGraceTimer","wallBoostTimer",
            "dashCooldownTimer","varJumpTimer","hopWaitX","forceMoveXTimer","DashDir")},
            "choices":64,"distinctEndCells":len(ps),
            "cells":[{"cell":k,"words":cells[k],"lower":l} for k,l in zip(ps,v)],
            "paidLower":17,"paidWitness":17,"rawWitness":sim.compress(sim.expand(w)[cut:a["raw"][-1]])}
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--write",action="store_true");a=ap.parse_args()
    r=calc();p=HERE/"release-front.json"
    if a.write:p.write_text(json.dumps(r,indent=2)+"\n",encoding="utf-8")
    need(json.loads(json.dumps(r))==read(p),"release cut changed")
    print("exact remaining",r["paidLower"],"from",r["absolutePaidCut"],
          "complete free-flight branches",r["choices"],"terminal pricing cells",r["distinctEndCells"])
~~~~~~

<a id="src-testmotion-py"></a>
## testmotion.py

[回到本节](README.md)

~~~~~~python
"""Original paid trajectories, one-step inclusion checks and lower envelopes.

All game data are read-only. --capture extracts a compact fixture using the
documented C# batch serve API. A normal run checks it against input/engine
fingerprints, rebuilds the abstraction, checks every paid prefix, then prices.
"""
import argparse
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path[:0]=[str(ROOT/"optimality/endvalue"),str(ROOT/"host_port"),str(ROOT/"optimality/upseam")]
from value import EXE, START, need, read, req, runs, sha, validate_geometry, words, wslpath
from oracle import join, rows_from_receipt, sim
FPATH=HERE/"paid-prefixes.json.gz"
def f32(x):return struct.unpack("<f",struct.pack("<f",x))[0]
def nleft(s):
    n=0
    while s>0:
        n+=1;s=f32(s-f32(.0166667))
        need(n<=60,"timer outside ordinary room")
    return n
def vint(v):return int(math.copysign(math.ceil(abs(v)),v))
def params(p,spawn=False):
    rt=nleft(p["wallSpeedRetentionTimer"]);ret=vint(p["wallSpeedRetained"]) if rt else 0
    boost=p["wallBoostDir"] if p["wallBoostTimer"]>0 else 0
    need(p["hopWaitX"]==0 and p["liftSpeedTimer"]<=0 and
         p["currentLiftSpeed"]==[0,0] and p["StateMachine.State"]==0,"start")
    return [p["Position"][0],int(p["DashDir"]==[0,-1] and p["dashAttackTimer"]>0),
            boost,p["moveX"],ret,rt,int(spawn)]
def sample(p):
    st=p["StateMachine.State"];dash=p["DashDir"];pending=st==2 and dash==[0,0]
    mode=(3 if pending else 5 if dash[1]>0 else 4) if st==2 else (2 if dash[1]>0 and dash[0]!=0 else 1)
    v=p["beforeDashSpeed"][0] if pending else p["Speed"][0]
    rt=nleft(p["wallSpeedRetentionTimer"])
    return [p["Position"][0],p["movementCounter"][0],mode,max(0,nleft(p["dashCooldownTimer"])-1),
            max(0,vint(v)),max(0,-vint(v)),vint(p["wallSpeedRetained"]) if rt else 0,rt,
            p["Position"][1],p["movementCounter"][1],p["Speed"][1],int(p["onGround"]),
            int(p["Dashes"]),st]
def plan(h,lookup):
    return join(rows_from_receipt(h),enter_after_last=True),lookup[h.stem][1]
def capture(heads):
    lookup=words()
    cases=[]
    # One maintained simulator process per parcel; each batch is the full
    # original tape with common-prefix reuse and different cut points.
    for i in range(0,len(heads),8):
        batch=[]
        for h in heads[i:i+8]:
            pref,w=plan(h,lookup);a=sim.expand(w)
            batch.append({"batch":[req(pref+sim.compress(a[:n])) for n in range(len(a)+1)]})
        for h,bs in zip(heads[i:i+8],runs(batch)):
            zr=bs["results"];s=zr[0];prev=s["time"];steps=[];raw=[];p0=s["player"];pfee,wt=lookup[h.stem]
            need(s["room"]=="end" and s["time"]//170000==pfee["fee"],"entry clock")
            for n,v in enumerate(zr[1:],1):
                need(v["ok"] and not v["warnings"] and v["room"]=="end","partial C# result")
                if v["time"]==prev:continue
                need(v["time"]==prev+170000,"not an ordinary paid increment")
                prev=v["time"];steps.append(sample(v["player"]));raw.append(n)
                if v["stop"]=="cutscene":break
            need(v["stop"]=="cutscene" and v["detail"]=="end_city" and
                 len(steps)==pfee["achieved"],"end receipt")
            cases.append(dict(head=h.stem,headsha=sha(h),tailsha=hashlib.sha256(json.dumps(wt).encode()).hexdigest(),
                              g=pfee["fee"],params=params(p0),raw=raw,steps=steps))
        print("paid reference prefixes",min(i+8,len(heads)),"/",len(heads),flush=True)
    return {"sim":sha(EXE),"start":sha(START),"cases":cases}
def compile_bin(tmp,k,mut=None):
    b=tmp/(mut or "motion")
    flags=["-D"+mut] if mut else []
    subprocess.run(["wsl.exe","--exec","g++","-O3","-std=c++17",f"-DSUB={k}",*flags,
                    wslpath(HERE/"motion.cpp"),"-o",wslpath(b)],check=True,timeout=45)
    return b
def launch(exe,text,timeout=180):
    p=subprocess.run(["wsl.exe","--exec",wslpath(exe)],input=text,text=True,capture_output=True,timeout=timeout)
    need(p.returncode==0,p.stderr or "motion failed")
    return [int(s) for s in p.stdout.split()]
def stringify(rows):return "".join(" ".join(map(str,a))+"\n" for a in rows)
def actual_params(a):
    p=list(a["params"]);f=a["steps"][0]
    # On this source, the recorded first update could not have jumped or
    # dashed. The extra 40*dt rise certifies the initially overlapping,
    # standing jump-through boost; do not infer it from a nearby pose.
    if (3896<=p[0]<=3904 and p[1]==p[2]==p[5]==p[6]==0 and
        f[0]==p[0] and abs(f[8]+f[9]+3035.4167)<.001):
        p[6]=5
    return p
def fixture(a,k):
    lines=[actual_params(a)+[-len(a["steps"])]]
    for s in a["steps"]:
        x,r,m,cd,v,w,rt,ttl=s[:8]
        lines.append([x,min(k-1,max(0,math.floor((r+.5)*k))),m,cd,v,w,rt,ttl])
    return stringify(lines)
def mutants(tmp,d,k):
    result={}
    for flag,tag,t in (("OMIT_GHOST","3908_0_0_1",1),
                       ("OMIT_STAMP","3896_0_0_0",33),
                       ("OMIT_RETURN","3896_0_0_0",37)):
        sel=next(v for v in d["cases"] if v["head"]==tag)
        first,=launch(compile_bin(tmp,k,flag),fixture(sel,k))
        need(first==t,(flag,tag,"expected first failing update",t,"got",first))
        result[flag]=[tag,first]
    print("mutant first failures",result,flush=True)
    return result
def validate(tmp,d,k,audit_only,mutate):
    validate_geometry()
    need(d["sim"]==sha(EXE) and d["start"]==sha(START),"base simulator/initial state changed")
    modelsha=sha(HERE/"motion.cpp");b=compile_bin(tmp,k);cases=d["cases"];look=words();lines=[]
    for a in cases:
        p=ROOT/"fork1/kemap"/(a["head"]+".head")
        need(sha(p)==a["headsha"] and hashlib.sha256(json.dumps(look[a["head"]][1]).encode()).hexdigest()==a["tailsha"],
             "input changed")
        lines.append(fixture(a,k))
    checks=launch(b,"".join(lines))
    bad=[(a["head"],t,a["raw"][t-1],a["steps"][t-1]) for a,t in zip(cases,checks) if t]
    need(len(checks)==len(cases) and not bad,("uncovered paid transitions",bad[:6]))
    print("covered literal controls",len(cases),"paid steps",sum(len(a["steps"]) for a in cases),flush=True)
    if mutate:mutants(tmp,d,k)
    if audit_only:return
    # Identical relaxed parameters can share a solve; original U is always
    # taken from the matching physical input. Do not equate physical states.
    base=read(ROOT/"optimality/endvalue/entry-values.json")
    old={a["head"]:a for a in base["entries"]}
    def key(a):return tuple(actual_params(a)+[40])
    clean=(3896,0,0,0,0,0,1,32)
    bands=[(3896,1,0,0,r,4,which,40) for which in (2,3,4) for r in (0,130,170,260,325,512,1024,4096)]
    keys=sorted({key(a) for a in cases}|{clean}|set(bands))
    vals=launch(b,stringify(keys),timeout=250)
    need(len(vals)==len(keys),"missing solves")
    prices=dict(zip(keys,vals));results=[]
    for a in cases:
        # Standard pre-goal death: >52; out and ordinary return: >52.
        # Save&quit: exit wipe >=30, new spawn center 3896 rest; allow TWO
        # gratis active updates on re-entry (the source permits at most one).
        lo=max(old[a["head"]]["L"],min(prices[key(a)],30+prices[clean]-2))
        need(lo<=len(a["steps"]),"known finish rejected")
        results.append(dict(head=a["head"],g=a["g"],L=lo,U=len(a["steps"]),improvement=lo-old[a["head"]]["L"]))
    families=[]
    for w in bands:
        L=min(prices[w],30+prices[clean]-2)
        # Every real labelled entrance in this entire band must admit its known U.
        n=0
        for a in cases:
            x,att,boost,oldmx,rt,age,_=a["params"]
            dist=3908-x if rt>0 else x-3892
            if abs(rt)<=w[4] and (not rt or dist<={2:16,3:3,4:0}[w[6]]):
                need(L<=len(a["steps"]),"band contradicts positive control");n+=1
        families.append(dict(shape={2:"anywhere",3:"within3",4:"flush"}[w[6]],cap=w[4],L=L,knownMembers=n))
    need(sha(HERE/"motion.cpp")==modelsha,"model changed during solve")
    return dict(method="endmotion-kinetic",K=k,modelSHA=modelsha,cases=results,
                captureSHA=sha(FPATH),paidChecks=sum(len(a["steps"]) for a in cases),
                spawnLower=prices[clean],families=families,labelWholeL=min(a["g"]+a["L"] for a in results),
                labelWholeU=min(a["g"]+a["U"] for a in results))
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--capture",action="store_true");ap.add_argument("--write",action="store_true")
    ap.add_argument("--audit-only",action="store_true");ap.add_argument("--heads",nargs="*",default=[])
    ap.add_argument("--mutants",action="store_true")
    ap.add_argument("--sub",type=int,default=2)
    args=ap.parse_args()
    heads=sorted((ROOT/"fork1/kemap").glob("*.head"))
    if args.heads:heads=[h for h in heads if h.stem in args.heads]
    need(heads,"no input")
    if args.capture:
        d=capture(heads)
        if not args.heads:
            payload=json.dumps(d,separators=(",",":")).encode()
            if args.write:FPATH.write_bytes(gzip.compress(payload,mtime=0))
            need(json.loads(gzip.decompress(FPATH.read_bytes()))==d,"reference changed")
    else:
        d=json.loads(gzip.decompress(FPATH.read_bytes()))
        if args.heads:d["cases"]=[a for a in d["cases"] if a["head"] in args.heads]
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:report=validate(Path(tmp),d,args.sub,args.audit_only,args.mutants)
    if report:
        p=HERE/f"values-K{args.sub}.json"
        if not args.heads:
            if args.write:p.write_text(json.dumps(report,indent=1)+"\n",encoding="utf-8")
            need(read(p)==report,"pricing changed")
        print("joint labelled interval",report["labelWholeL"],report["labelWholeU"],"spawn",report["spawnLower"])
        print([a for a in report["cases"] if a["head"] in ("3895_1_0_0","3896_0_0_0","3900_0_-1_0")])
        for shape in ("anywhere","within3","flush"):
            print(shape,[a["L"] for a in report["families"] if a["shape"]==shape])
~~~~~~

<a id="src-wallfront-py"></a>
## wallfront.py

[回到本节](README.md)

~~~~~~python
"""First wall contact -> six late free controls -> terminal.

Exact C# expansion only where the old wall is still reachable; replace
each later forced airborne prefix by its finite signed-speed recurrence.
An optimistic hit is a residual obligation, never a purported new run.
"""
import argparse,gzip,itertools,json,math,os,struct,subprocess,tempfile
from pathlib import Path
from testmotion import (HERE,ROOT,START,EXE,FPATH,need,sha,read,plan,words,sim,req,runs,
                        f32,nleft,compile_bin,launch,stringify,params,wslpath)
from upseam import REPO
MOVES=[",".join(t for t in (d,g,*j) if t) for d in ("L","","R")
       for g in ("","G") for j in ((),("J",),("K",),("J","K"))]
COLS=("StateMachine.State","Dashes","Position","movementCounter","Speed","dashCooldownTimer","jumpGraceTimer",
      "wallSpeedRetained","wallSpeedRetentionTimer","wallBoostTimer","wallBoostDir","moveX","hopWaitX",
      "hopWaitXSpeed","Engine.TimeRate","Engine.TimeRateB","liftSpeedTimer","currentLiftSpeed","DashDir","dashAttackTimer")
def sign(x):return (x>0)-(x<0)
def key(p):return tuple(tuple(p[k]) if type(p[k]) is list else p[k] for k in COLS)
def capture(tmp,a,depth):
    hd=ROOT/"fork1/kemap"/(a["head"]+".head");pr,w=plan(hd,words())
    at=36-depth;prefix=pr+sim.compress(sim.expand(w)[:a["raw"][at-1]])
    r=runs([req(prefix)])[0];p0=r["player"]
    need(r["time"]==(a["g"]+at)*170000 and p0["StateMachine.State"]==p0["Dashes"]==0 and
         p0["jumpGraceTimer"]==p0["dashAttackTimer"]==p0["hopWaitX"]==0 and
         p0["Speed"][1]+15.001*depth < -39.99,"prefix outside rising wall segment")
    ck=tmp/"literal.ckpt"
    with sim.Sim(str(START)) as base:
        rr=base.run(prefix,stop_on_room=False);rr.save(str(ck))
    cmd=["wsl.exe","--exec","env","CELESTE_SIM_MAPS="+wslpath(REPO/"maps"),
         wslpath(EXE),"serve","--state",wslpath(ck)]
    groups={};count=0
    # An independent process per 12 batches bounds peak memory of large
    # JSON responses; the documented serve stdin closes at end-of-input.
    masks=itertools.product(MOVES,repeat=depth)
    for b0 in range(0,24**depth,3000):
        rows=list(itertools.islice(masks,min(3000,24**depth-b0)))
        bs=[[req(sim.compress(m)) for m in rows[i:i+250]] for i in range(0,len(rows),250)]
        requests=[req([])]+[{"batch":v} for v in bs]
        p=subprocess.run(cmd,input="".join(json.dumps(x,separators=(",",":"))+"\n" for x in requests),
                         text=True,encoding="utf-8",capture_output=True,check=True,timeout=90)
        replies=list(map(json.loads,p.stdout.splitlines()))
        need(key(replies[0]["player"])==key(p0),"saved prefix is not the unbroken state")
        for word,v in zip(rows,(v for b in replies[1:] for v in b["results"]),strict=True):
            need(v["ok"] and v["stop"]=="done" and not v["warnings"] and v["time"]==depth*170000 and
                 v["room"]=="end" and len(v["frames"])==1,"invalid short branch")
            pp=v["player"]
            need(pp["StateMachine.State"]==pp["Dashes"]==pp["jumpGraceTimer"]==pp["dashAttackTimer"]==0
                 and pp["Speed"][1]<-39.99 and pp["DashDir"][1]<0
                 and pp["Position"][0]<4077,"short branch left the normal, uncharged rising contract")
            z=key(pp);grp=groups.setdefault(z,dict(n=0,rep=word,p=dict(zip(COLS,z))))
            grp["n"]+=1;count+=1
    need(count==24**depth,"branch count")
    return groups

def free(p):
    # Largest guaranteed flying prefix above the highest support. An
    # upward cut is safe even if Check changes half gravity or var-jump.
    x,y=p["Position"];rx,ry=map(f32,p["movementCounter"]);v,vy=map(f32,p["Speed"])
    if not (p["StateMachine.State"]==p["Dashes"]==p["jumpGraceTimer"]==p["hopWaitX"]==0 and
            p["dashAttackTimer"]==0 and p["currentLiftSpeed"]==(0,0) and p["liftSpeedTimer"]<=0):
        return 0,None
    signs=(p["wallBoostDir"],nleft(p["wallBoostTimer"]),p["moveX"])
    ret=f32(p["wallSpeedRetained"]);live=p["wallSpeedRetentionTimer"]>0
    nodes={(x,rx,v,signs[1],signs[2])};k=0
    # Outward vertical bounds: include both multiplication and accumulator
    # errors. Choose smaller dt for a rising (negative) upper bound.
    top=y+ry+.00001;speed=vy+.00001;dt=f32(.0166667)
    while k<8 and top < -3079.50001 and (speed<0 or top< -3080.50001):
        sw=speed+15.001
        top2=top+sw*(.016666 if sw<0 else .016667)+.00001
        if top2>=-3079.50001:break
        nxt=set()
        for x,rx,v,timer,old in nodes:
            if timer and old==signs[0]:v=f32(130*old);timer=0
            if live and k==0 and sign(v)!=-sign(ret):v=ret
            for d in (-1,0,1):
                accel=400 if abs(v)>90 and sign(v)==d else 1000
                delta=f32(f32(f32(accel)*f32(.65))*dt);target=f32(90*d)
                nv=max(target,f32(v-delta)) if v>target else min(target,f32(v+delta))
                r=f32(rx+f32(nv*dt));i=round(r);r=f32(r-i)
                nxt.add((x+i,r,nv,max(0,timer-1),d if timer>1 else 0))
        if any(not 3924<=z[0]<4077 for z in nxt):break
        nodes=nxt;k+=1;speed=sw;top=top2
    return k,nodes if k else None

def solve(depth,write,kbin=4):
    a=next(z for z in json.loads(gzip.decompress(FPATH.read_bytes()))["cases"] if z["head"]=="3896_0_0_0")
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        tmp=Path(tmp);grp=capture(tmp,a,depth);pool={};weights={};reps={}
        for z in grp.values():
            p=z["p"];k,nodes=free(p);x=p["Position"][0];r=f32(p["movementCounter"][0])
            ttl=nleft(p["wallSpeedRetentionTimer"]);ret=p["wallSpeedRetained"]
            if not k:nodes={(x,r,f32(p["Speed"][0]),0,0)}
            else:ttl=0
            # Grant all newly inactive/coyote states even if one visible
            # projection is not physically realizable. Do NOT average x.
            cells={}
            for x,r,v,_,_ in nodes:
                sub=min(kbin-1,max(0,math.floor((r+.5)*kbin)))
                c=(x,sub);hi,lo=cells.get(c,(0,0));cells[c]=max(hi,math.ceil(v)),max(lo,math.ceil(-v))
            # 17 equals U at local 36; a strict counterexample has 16.
            ids=[]
            for (x,sub),(hi,lo) in cells.items():
                rec=(x,sub,1,0,hi,lo,int(math.copysign(math.ceil(abs(ret)),ret)) if ttl else 0,ttl)
                price=(16-k,rec);pool[price]=True;ids.append(price)
            weights[z["rep"]]=(k,z["n"],ids);reps[z["rep"]]=p
        ps=sorted(pool);lines=[]
        for horizon,cell in ps:lines.extend([[cell[0],0,0,0,0,0,6,horizon],list(cell)])
        rates=launch(compile_bin(tmp,kbin),stringify(lines),timeout=180)
    need(len(ps)==len(rates),"tail results");rate=dict(zip(ps,rates))
    histogram={};worst=[];mn=100
    for rep,(k,n,ids) in weights.items():
        bound=depth+k+min(rate[i] for i in ids);mn=min(mn,bound)
        histogram[bound]=histogram.get(bound,0)+n
        if bound<depth+17:worst.append((bound,rep,n,k))
    report={"anchorLocal":36-depth,"anchorPaid":2870-depth,"branches":24**depth,
            "distinctProjectedAfterBranch":len(grp),"pricedCells":len(ps),"counts":{str(k):n for k,n in histogram.items()},
            "modelSHA":sha(HERE/"motion.cpp"),"L":mn,"U":depth+17,
            "unresolvedRepresentatives":[list(a) for a in sorted(worst)[:20]]}
    # The 24 masks model actor updates, not visits to the pause menu.
    # An open+close pause incurs at least the nine stationary unpause
    # updates. Even a fully relaxed physical future from this very state
    # is too long once these paid updates are added.
    base=read(HERE/"release-front.json")
    need(base["rootSHA"]==sha(START) and base["simSHA"]==sha(EXE)
         and base["motionSHA"]==report["modelSHA"] and base["paidWitness"]==17,"different release witness")
    broad=json.loads(gzip.decompress((HERE/"backward-K4.json.gz").read_bytes()))
    need(broad["modelSHA"]==report["modelSHA"],"different bare price")
    bare=[e for e in broad["entries"] if any(h==a["head"] and i==36-depth and
          t==2870-depth for h,i,_,t in e["labels"])]
    need(len(bare)==1 and bare[0]["U"]==report["U"] and bare[0]["L"]+9>=report["U"],
         "an early pause still needs independent pricing")
    report.update(rootSHA=base["rootSHA"],headSHA=base["headSHA"],simSHA=base["simSHA"],bareL=bare[0]["L"])
    out=HERE/f"wallfront-{depth}.json"; report=json.loads(json.dumps(report))
    if write:out.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    need(report==read(out),"wall frontier changed")
    print({k:v for k,v in report.items() if k not in ("modelSHA","unresolvedRepresentatives")})
    if worst:print("cheapest survivors",sorted(worst)[:3])
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--depth",type=int,choices=(1,2,3),default=3)
    ap.add_argument("--write",action="store_true");x=ap.parse_args();solve(x.depth,x.write)
~~~~~~
