# stride · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Stride.lean](Stride.lean)

- [check.py](#src-check-py)
- [config.py](#src-config-py)
- [proof.py](#src-proof-py)
- [rails.py](#src-rails-py)
- [stride.cpp](#src-stride-cpp)
- [stridefilms.py](#src-stridefilms-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Offline checker: verify the entire domain at each deadline,
not just previously successful inputs. Default does not publish files."""
from config import HERE,ROOT,P,need,read,sh,compile_to,world,wsl,wslpath
import rails,stridefilms,proof
import tempfile,subprocess,json,argparse,hashlib
from pathlib import Path

def coverage(line):
    k=line.split()
    a={z:int(v)for z,v in zip(('room','reload','mode','deadline','date','door','verticalCells',
        'attempts','prepared','swept','nonempty','checksum'),k[:12],strict=True)}
    a['columns']=k[12:]
    need(bool(a['door'])==bool(a['columns']),'terminal drift')
    return a

def bills(d):
    old=read(P/'passgraph/certificate.json')
    first=old['prefix']['components']
    tail=read(P/'spindle/certificate.json')
    need([r['room']for r in first]==['1','2','3','4','3b','5'] and
         tail['bill']==dict(startTo6=454,first9=490,coil=135,firstFork=1079,remaining=382,
                            lower=1461,lowerMs=24837,upper=2887,ifWestFirst=1572),'changed parent')
    fees=[]
    for n,r in enumerate(first):
        room=r['room'];x=d[room];s=x+38
        reload=s if n==0 else (s+28 if room=='5' else r['offers'][1]['paid'])
        detour=min(3*40,4*37) if room=='5' else 3*37
        total=min(s,reload,detour)
        need(total==s and (room!='5' or s+28<=detour),'unpaid branch')
        fees.append([room,x,s,reload,detour,total])
    body=sum(r[-1] for r in fees)
    remaining=tail['bill']['first9']+tail['bill']['coil']
    after=body+remaining;west=after+min(tail['westFirst']['viaNoTapeOrTape'])
    bound=after+tail['bill']['remaining']
    need(body==522 and bound==1529 and west==1640,'chapter arithmetic')
    return dict(offers=fees,startTo6=body,middle=remaining,firstFork=after,
                lower=bound,lowerMs=17*bound,ifWestFirst=west,upper=tail['bill']['upper'])

def challenge(exe,grid,folder,rows):
    # A real one-step regression: turn off the upper for the refund
    # before F0. Rejection must occur at the same documented state.
    bad=subprocess.run(['wsl.exe','--exec',wslpath(exe),wslpath(grid),'1','120','64','0',
        wslpath(folder/'1.rows')],capture_output=True,text=True,timeout=30)
    need(bad.returncode==5 and 'prev 252 52 1 now 252 52 2' in bad.stderr and
         '0 130 0 0 1 0 660 0' in bad.stderr,('missing refund control',bad.returncode,bad.stderr[:400]))
    m,r,attrs,F=rails.atlas();k=read(P/'landmarks/certificate.json')
    for msg,mask,test in [
       ('4 free strip',F|{(108,-60)},lambda tiles:rails.rails(r,tiles)),
       ('toe barrier',F-{(139,-95)},lambda tiles:rails.opening(r,tiles)),
       ('outer shell',F-{(0,1)},lambda tiles:rails.static_checks(r,tiles,k)),
       ('underpass',F-{(38,-1)},lambda tiles:rails.static_checks(r,tiles,k))]:
        try:test(mask)
        except ValueError as e:need(msg in str(e),('guard',e,msg))
        else:raise ValueError('accepted geometry mutation: '+msg)
    # Also remove all remaining-distance pruning from the static check.
    for i,(room,v) in enumerate(rows.items(),1):
        limit=v['rejected']['deadline']
        q=coverage(wsl(exe,grid,str(i),str(limit),'32'))
        need(q['date']==limit and not q['door'] and q['attempts']>=v['rejected']['attempts'],
             ('unsafe deadline filter',room))
        print('uncut',room,q['date'],q['nonempty'],flush=True)

def static_proof(exe,grid,folder,tests):
    rows={}
    for i,(room,h) in enumerate([('1',52),('2',50),('3',55),('3b',51)],1):
        samples=tests['splits'][room]['samples']
        ctrl=wsl(exe,grid,str(i),'120','0','0',folder/(room+'.rows'))
        need(ctrl.strip()==f'{i} tested {samples}',('coverage',room))
        def run(limit,mode=0):
            v=coverage(wsl(exe,grid,str(i),str(limit),str(mode)))
            need(v['room']==i and v['mode']==mode and v['deadline']==limit and not v['reload'],
                 ('dispatch',v))
            return v
        # Dense rescanning, not the incremental work list, is the basis
        # of rejection. All maxima at every substage are propagated again.
        ok=run(h-1,16);fast=run(h-1);over=run(h)
        need(not ok['door'] and not fast['door'] and ok['date']==fast['date']==h-1 and
             (ok['nonempty'],ok['checksum'])==(fast['nonempty'],fast['checksum']) and
             ok['verticalCells']>fast['verticalCells'],'bad deadline')
        need(over['door'] and over['date']==h,'not the reported relaxed threshold')
        unlimited=run(h,1);full=run(h,2)
        need(unlimited['door'] and full['door'],'bad comparison')
        rows[room]=dict(rejected=ok,dirty=fast,firstAdmitted=over,unboundedX=unlimited['date'],
             freeRefill=full['date'])
        print('room',room,'controls',samples,'empty through',h-1,'next',over['columns'],
              'free X or free stock',unlimited['date'],full['date'],flush=True)
    return rows

def main(write,test):
    info=rails.audit()
    a=proof.lean(info,write)
    print('terrain and Lean ok',a['rows'],a['lastEvents'],flush=True)
    seed,edges=world()
    with tempfile.TemporaryDirectory(dir=HERE)as directory:
        f=Path(directory);grid=f/'world';exe=f/'sweep'
        grid.write_bytes(seed.encode('ascii'));compile_to(exe)
        tests=stridefilms.collect(f,True)
        data=static_proof(exe,grid,f,tests)
        if test:challenge(exe,grid,f,data)
    steps={n:q['firstAdmitted']['date'] for n,q in data.items()}
    steps.update({'4':info['limit4'],'5':info['limit5']})
    bill=bills(steps)
    report=dict(parent={n:sh(P/n/'certificate.json')for n in ('landmarks','passgraph','spindle')},
       checkedSource={n:sh(HERE/n) for n in ('stride.cpp','config.py','proof.py','rails.py','stridefilms.py','check.py')},
       grid=hashlib.sha256(seed.encode('ascii')).hexdigest(),rooms=edges,physics=info,controls=tests,
       static=data,kernel=a,bill=bill,liveAdvanced=False)
    dest=HERE/'certificate.json'
    if write:dest.write_bytes((json.dumps(report,indent=1)+'\n').encode('utf-8'))
    need(read(dest)==report,'changed receipt')
    print('validated:',bill,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for option in ['write','challenge']:p.add_argument('--'+option,action='store_true')
    args=p.parse_args();main(args.write,args.challenge)
~~~~~~

<a id="src-config-py"></a>
## config.py

[回到本节](README.md)

~~~~~~python
"""Physical room extents, socket sets, no route-specific input data."""
import sys,subprocess,math,json
from pathlib import Path
HERE=Path(__file__).resolve().parent
P=HERE.parent; ROOT=P.parent
sys.path.insert(0,str(P/'passgraph'))
from export import atlas,box,read,sh,need
from films import wslpath
def wsl(*args,capture=True,timeout=260):
    a=subprocess.run(['wsl.exe','--exec',*[wslpath(q) if isinstance(q,Path) else q for q in args]],
                     check=True,capture_output=capture,text=True,encoding='utf8',timeout=timeout)
    return a.stdout

def compile_to(exe):
    wsl('g++','-std=c++20','-msse4.1','-O3','-Wall','-Wextra','-Werror',
        HERE/'stride.cpp','-o',exe,capture=False)

def world():
    m,rs,at,F=atlas()
    k=read(P/'landmarks/certificate.json')
    rows=[]
    facts={}
    for nd,n in enumerate(['1','2','3','3b'],1):
        a=rs[n]
        x,y,w,h=(a[v] for v in ('x','y','width','height'))
        need((w,h)==(320,180) and not a['triggers'],'new geometry')
        inlet=[19,19,144] if n=='1' else None
        if not inlet:
            g,=k['firstFrontiers'][n];xs,=g['floorX'];f,t=g['readyFloorY']
            need(f==t and g['mode']=='U' and g['integerProvedBeforeThisFirstGate'],'inlet')
            inlet=xs+[f]
        need(k['conditionedRoof'][n]['ok'] and len(a['spawns'])==1,'spawn or socket')
        jump=[];spike=[];spring=[];crumble=[]
        for e in a['entities']:
            i=e['x']-x;j=e['y']-y;name=e['type']
            if name=='jumpThru':jump.append([i,j,e['width'],5])
            elif name=='spikesUp':spike.append([i,j-3,e['width'],3])
            elif name=='spring':spring.append([i-8,j-6,16,6])
            elif name=='crumbleBlock':crumble.append([i,j,e['width'],8])
            else:need(name in ('strawberry','goldenBerry','spikesLeft','wire'),('impulse',e))
        need((not spring or spring==[[112,138,16,6]]) and len(jump)<2 and
             len(crumble)==(4 if n=='3b' else 0),'extra moving piece')
        facts[n]=dict(origin=[x,y],inlet=inlet,spawns=a['spawns'],spring=spring,plates=jump,
            deny=spike,aperture=k['conditionedRoof'][n]['upFloorXRanges'],optional=crumble)
        origin=inlet[0]-x,inlet[1]-x,inlet[2]-y
        spawn=a['spawns'][0][0]-x,a['spawns'][0][1]-y
        xs=k['conditionedRoof'][n]['upFloorXRanges'][0]
        rows.append(' '.join(map(str,[nd,x,y,*origin,*spawn,xs[0]-x,xs[1]-x])))
        for group in [jump,spike,spring,crumble]:
            rows.append(str(len(group))+' '+' '.join(str(j) for r in group for j in r))
        for iy in range(-3,30):
            rows.append(''.join('1' if (ix+x//8,iy+y//8) in F else '0' for ix in range(-3,43)))
    need([facts[n]['inlet']for n in ('1','2','3','3b')]==
         [[19,19,144],[252,284,-9],[516,540,-193],[908,932,-561]],'entry')
    return '\n'.join(rows)+'\n',facts
if __name__=='__main__':
    (HERE/'test.grid').write_text(world()[0],encoding='ascii')
    compile_to(HERE/'test')
~~~~~~

<a id="src-proof-py"></a>
## proof.py

[回到本节](README.md)

~~~~~~python
from config import HERE,ROOT,need,sh,Path
import subprocess,tempfile,json

def lean(data,write=False):
    f=HERE/'Stride.lean';text=f.read_text(encoding='utf-8')
    values='def tab : List (List Nat) := [\n  '+',\n  '.join(map(json.dumps,data['room4'][:-1]))+']\n'
    values+='def stroke : List Nat := '+json.dumps(data['phases']['80'][1])+'\n'
    src=text[:text.index('-- DATA')]+'-- DATA\n'+values+text[text.index('-- END'):]
    with tempfile.TemporaryDirectory(dir=HERE) as d:
        test=Path(d)/f.name
        test.write_bytes(src.encode('utf-8'))
        proc=subprocess.run([str(ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'),
                             '-DwarningAsError=true',str(test)],text=True,encoding='utf8',capture_output=True,timeout=120)
    s=proc.stdout+proc.stderr
    if proc.returncode:print(s[:1600])
    need(not proc.returncode and not any(k in s for k in ('sorryAx','Lean.ofReduceBool'))
         and all('Stride.'+n in s for n in ('cutoff','inverseSpeed','four','five','sixPrices','chapter')),'kernel')
    if write:f.write_bytes(src.encode('utf8'))
    need(src==f.read_text(encoding='utf-8'),'changed source table')
    return dict(rows=35*17,lastEvents=len(data['room5']),sha=sh(f),axioms=s.strip().splitlines())

if __name__=='__main__':
    import rails,sys
    print(lean(rails.audit(),'--write'in sys.argv))
~~~~~~

<a id="src-rails-py"></a>
## rails.py

[回到本节](README.md)

~~~~~~python
"""Independent physical assumptions and envelopes for the moving rooms."""
from config import P,ROOT,need,read,sh,atlas,box
from interface import KB,sources
from fractions import Fraction as Q
import json,math,subprocess

def exact_sources(k,rs,F,attrs,m):
    native=sources(k,rs,F,attrs,m)
    need(native==read(P/'passgraph/certificate.json')['native'],'inconsistent source tree')
    code={'Player':['Speed.Y = -160f;', 'wallSpeedRetentionTimer = 0.06f;',
          'Speed.X += 40f * (float)moveX;', 'hopWaitXSpeed = (float)Facing * 100f;',
          'private void NormalEnd()', 'beforeDashSpeed = Speed;', 'Position += new Vector2(k, -1f);',
          'MoveH(Speed.X * Engine.DeltaTime, onCollideH);', 'dashAttackTimer = 0.3f;', 'DashDir = Vector2.Zero;',
          'Speed.X *= 1.2f;', 'forceMoveXTimer = 0.2f;', 'varJumpSpeed = (Speed.Y = -185f);',
          'new Hitbox(8f, 9f, -4f, -11f)', 'new Hitbox(8f, 4f, -4f, -6f)',
          'climbHopSolidPosition = climbHopSolid.Position;', 'private void ClimbHop()', 'deadOffset = from;'],
          'Actor':['Math.Round(movementCounter.X, MidpointRounding.ToEven)', 'LiftSpeedGraceTime = 0.16f;'],
          'Input':['SaveData.Instance.Assists.ThreeSixtyDashing','new Vector2(Math.Sign(value.X), Math.Sign(value.Y)).SafeNormalize()'],
          'ZipMover':['yield return 0.1f;', 'yield return 0.5f;', 'Ease.SineIn(at)'],
          'CrumblePlatform':['base(position, width, 8f, safe: false)','while (CollideCheck<Actor>() || CollideCheck<Solid>())'],
          'Solid':['entity.MoveVExact(move);','player.MoveV(1f);'],
          'DashBlock':['DashCollisionResults.Rebound;'], 'Spring':['player.SuperBounce(Top);'],
          'JumpthruPlatform':[], 'Level':['player.Top > (float)(bounds.Bottom + 4)']}
    guards={}
    for name,parts in code.items():
        path=KB/(name+'.cs');body=path.read_text(encoding='utf-8-sig')
        missing=[s for s in parts if s not in body]
        need(not missing,(name,missing))
        guards[name]=sh(path)
    dt=Q(k['source']['unitDelta']);e=Q(1,2**18)
    for s,z in [(105,1751),(120,2001),(160,2667),(185,3084),(169.71,2830),(240,4001)]:
        need(Q(str(s))*dt+e<=Q(z,1000),'vertical rate')
    need(dt*290+e<5 and Q(16971,100)**2*2>240**2 and 400*Q(64,100)*dt>4,
         'rate or friction')
    return guards

def static_checks(rs,F,k):
    out={}
    for n in ('1','2','3','3b'):
        a=rs[n];l,T=a['x'],a['y'];top=k['roof'][n]
        need(top['ok'] and top['targets']==[{'1':'2','2':'3','3':'4','3b':'5'}[n]],'roof')
        # Before crossing the bottom on the left of 2, all x are
        # confined to its interior. Reverse admission from the deep
        # east pocket into the left hole is blocked even on one read.
        end=192 if n=='2' else 200
        need(all(box(x,T-8,8,end+8)<=F for x in (l,l+312)),'outer shell')
        if n=='2':need(box(l+48,T+160,40,48)<=F,'underpass')
        prev={'1':None,'2':'1','3':'2','3b':'4'}[n]
        count=0
        if prev:
            p=rs[prev]
            right=p['x']+p['width']
            need(right=={'2':320,'3':560,'3b':1056}[n] and p['x']<=l,'lower span')
            for x in range(l+4,right):
                for f in range(T+181,T+(189 if n=='2' else 204)):
                    for h in (6,11):
                        if box(x-4,f-h,8,h)&F:continue
                        need(p['y']<=f-h/2+12<p['y']+p['height'] and not box(x-4,f+4-h,8,h)&F,
                             ('bottom not open',n,x,f,h))
                        count+=1
        out[n]=dict(bottomProbes=count,outerThrough=end-1)
    return out

def opening(rs,F):
    k=read(P/'landmarks/certificate.json')
    up,=k['firstFrontiers']['5']
    need(up['floorX']==[[1052,1076]] and up['readyFloorY']==[-741,-741] and
         box(1112,-760,16,40)<=F,'toe barrier')
    need(all(all(t['type']=='cameraTargetTrigger'for t in rs[n]['triggers'])
             for n in ('5a','5z')),'side trigger')
    g=k['projection']
    need(g['5']==['3b','4','5a','5z','6'] and
         all('6' not in g[n]for n in g['5'] if n!='6') and
         all(not {'npc','cassette','birdForsakenCityGem'}&{e['type']for e in rs[n]['entities']}
             for n in ('5','3b','5a','5z','6')),'short nonstandard route')
    # Reload without escrow. Bound either horizontal direction.
    # 0 = no F0. F0 cannot move; even allow a corner on each other frame.
    variants=[]
    for dash in range(7):
        path=[0]
        for i in range(1,7):
            if dash==0 or i<dash:v=130+40*i
            elif i==dash:v=0
            elif i==2:v=325
            else:v=(325+40*(i-2))*Q(1201,1000)
            px=0 if not v else max(2,math.ceil(v*Q(k['source']['unitDelta'])+Q(1,2**18)))+5
            path.append(path[-1]+px)
        variants.append(path)
    need(max(t[-1]for t in variants)<68 and max(t[5]for t in variants)<66,'respawn rush')
    return variants

def rails(rs,F):
    a=rs['4'];b=rs['5']
    for name,r in [('4',a),('5',b)]:
        need(not r['triggers'] and all(e['type'] in {'jumpThru','zipMover','wire','spikesLeft',
          'spikesRight','spikesUp','strawberry','dashBlock','spring','lightbeam'} for e in r['entities']),'rail support')
        need([e['y']for e in r['entities'] if e['type']=='spring']==([] if name=='4' else [-896]),'spring changed')
        need(sorted({e['y']for e in r['entities'] if e['type']=='jumpThru'})==([-480,-392] if name=='4' else [-752]),'plate')
        need(all(e['x']>=1328 and e['y']>=-784 for e in r['entities']if e['type']=='dashBlock'),'extra rebound')
    def carriage(r):
        e,=[s for s in r['entities']if s['type']=='zipMover']
        return [e[i]for i in ('x','y','width','height','nodes')]
    need(carriage(a)==[848,-472,24,16,[[920,-480]]] and not box(840,-496,112,56)&F,'4 free strip')
    need(carriage(b)==[1128,-760,32,16,[[1128,-840]]] and
         b['spawns']==[[1056,-752],[1336,-752]] and a['spawns']==[[776,-392]],'loaded rider')
    need(b['y']==-1024 and a['y']==-552 and
         box(1312,-896,8,8)<=F and
         [e['x']for e in b['entities']if e['type']=='spring']==[1320],'spring support')
    rec=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(P/'gateway/zipaudit.ps1')],
                  check=True,timeout=15,capture_output=True,text=True).stdout)
    cols={}
    for rise in [8,80]:
        z=[Q(row['e'])*rise for row in rec if row['s']==2]
        hi=[math.floor(x+Q(33,64))for x in z];lo=[math.ceil(x-Q(33,64))for x in z]
        need(len(z)==31 and all(lo[j]<=hi[j]<=lo[j+1]for j in range(30)) and
            lo[0]==hi[0]==0 and lo[-1]==hi[-1]==rise,'nonmonotone sample')
        need(max(hi[i]-lo[max(0,i-2)]for i in range(31))<=10,'stale displacement')
        cols[str(rise)]=[lo,hi]
    movement=opening(rs,F)
    # Reads 1..6 cannot arm. Saturate the first stroke as early as
    # possible from 7 on, even if X is wrong and the car was never hit.
    def d(t):return cols['80'][1][min(30,max(0,t-6-3))]
    def up(n):
        return [[j,d(j),d(j+14),766+d(j+14)+min(10,d(j))+5*(n-j+1)+17]
                for j in range(7,n+1)]
    t=up(50)
    need(max(h for _,_,_,h in t)==1018 and 766000+50*4001+17000<1019000 and
         50+3<30+28,'5 charge')
    # Arbitrary distribution of 8 direct + 8 tracked y pixels. Both
    # before and after each activity read, independently of X.
    data=[[394000+1000*i for i in range(17)]]
    for i in range(1,36):
        a=[]
        for v in data[-1]:
            z=v
            if v>=461000:z=max(z,min(v+1000,482000))
            if v>=473000:z=max(z,min(v+7000,482000))
            a.append(max(a[-1]+1000 if a else 0,z+(3000 if i<=11 else 4001)))
        data.append(a)
    need(data[-2][-1]==544023 and data[-1][-1]==548024 and
        394+11*3<446 and 482000+8000+12*4001<547000,'4 bound')
    return dict(phases=cols,room4=data,room5=t,reentry=movement,limit4=35,limit5=51)

def audit():
    k=read(P/'landmarks/certificate.json');m,r,a,F=atlas()
    return dict(files=exact_sources(k,r,F,a,m),static=static_checks(r,F,k),**rails(r,F))
if __name__=='__main__':print(audit()['static'])
~~~~~~

<a id="src-stride-cpp"></a>
## stride.cpp

[回到本节](README.md)

~~~~~~cpp
// Finite, permissive action cover. No TAS or states used to form a transition.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
#include <smmintrin.h>
using namespace std;

static void require(bool yes,const char* why){if(!yes){cerr<<why<<endl;exit(3);}}
constexpr int W=320, Y=216, LO=4, HI=316, N=Y*W, Q=37, INF=32767;
// q=0,1 normal incl Climb without/with stock; q=2 F0; q=3..12 U; q=13..22 diagonally up.
// 23/24 hot WB or spring; 25..34 other dashes. 35/36 for just-launched jump.
bool up(int q){return q>=3&&q<=12;}
bool diag(int q){return q>=13&&q<=22;}
bool flat(int q){return q>=25&&q<=34;}
bool hot(int q){return q==23||q==24;}
bool normal(int q){return q<2||hot(q)||q>=35;}
int age(int q){return q==2?0:q>=25?q-24:(q-3)%10+1;}
int adr(int x,int f,int q=0){return (q*Y+f)*W+x;}
int cap(int u){return u>2400?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int steps(int v){return v>=INF?W:(v/60+1);}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl,clk,grace,cred,hot;
    // clk=1+min(11,age), plus 16 if a phase still in Dash has charge.
    bool le(A t) const{
        auto a=bit_cast<__m128i>(*this),b=bit_cast<__m128i>(t);
        return _mm_testz_si128(_mm_subs_epu16(a,b),_mm_set1_epi32(-1));
    }
};
static_assert(sizeof(A)==16);
A combine(A a,A b){return bit_cast<A>(_mm_max_epu16(bit_cast<__m128i>(a),bit_cast<__m128i>(b)));}
struct Table{
    vector<A> m;vector<int> list;vector<char> queued;
    bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        arc++;
        auto &u=m[key];
        if(!p.le(u)){
            if(testing&&!u.clk)touched.push_back(key);
            revised++;u=combine(u,p);
            if(!queued[key]){queued[key]=1;list.push_back(key);}
        }
    }
    void clear_test(){
        for(int k:touched){m[k]={};queued[k]=0;}
        touched.clear();list.clear();
    }
    void all(){
        list.clear();
        for(int i=0;i<int(m.size());++i)if(m[i].clk){
            list.push_back(i);queued[i]=1;
        }
    }
    template<class F> void drain(F op){
        for(int i:list){
            queued[i]=0;
            int x=i%W,f=(i/W)%Y,q=i/N;
            op(x,f,q,m[i]);
        }
        list.clear();
    }
};
struct Box{int x,y,w,h;
    bool hits(int X,int F,int k) const{return x<X+4&&X-4<x+w&&y<F&&F-k<y+h;}
};
struct Map{
    int room,bx,by,left,right,foot,sx,sy,gx,gy;
    vector<Box> plates,spikes,springs,crumble;
    array<string,33> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==46,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
        for(int y=(f-h+24)/8;y<=(f-1+24)/8;y++)
            for(int i=(x-4+24)/8;i<=(x+3+24)/8;i++)if(tiles[y][i]=='1')return true;
        return false;
    }
    bool plate(int x,int f,int h)const{
        for(auto &b:plates)if(b.hits(x,f,h))return true;
        return false;
    }
    bool onPlate(int x,int f)const{
        for(auto &b:plates)if(b.y==f&&b.hits(x,f+1,6))return true;
        return false;
    }
    bool bot(int x,int f)const{return rock(x,f+1,6)||onPlate(x,f);}
    bool spike(int x,int f)const{
        for(auto &b:spikes)if(b.hits(x,f,6))return true;
        return false;
    }
};
struct Cell{
    int xl=0,xr=0;
    bool edge=false,inside=false,stand=false,ground=false,charge=false,
         wall=false,right=false,left=false,blockedR=false,blockedL=false,mayR=false,mayL=false,
         slip=false,optional=false,spring=false,snap=false,drift=false;
    int bar=0;
    unsigned corner=0;
};
struct Game{
    Map m;
    vector<Cell> cells;
    Table start,prepared,swept;
    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=a.ground;
            a.blockedR=m.rock(x+1,y,6);
            a.blockedL=m.rock(x-1,y,6);
            a.mayR=(!a.stand&&m.rock(x+1,y,11))||a.blockedR;
            a.mayL=(!a.stand&&m.rock(x-1,y,11))||a.blockedL;
            a.xl=a.blockedL||x==LO?x:at(x-1,y).xl;
            a.slip=m.bot(x,y)||m.rock(x,y,11)||m.onPlate(x,y-1);
            // Corrections that finish here vertically can originate
            // in contact with a ceiling at this very height.
            for(int i=1;i<=5;i++){
                a.left|=m.rock(x-i,y,a.stand?6:11);
                a.right|=m.rock(x+i,y,a.stand?6:11);
            }
            a.wall=a.left||a.right;
            for(int h:{6,11})if(m.rock(x,y,h)&&!m.rock(x,y+1,h)){
                for(int d:{-1,1})for(int j=1;j<=5;j++)if(!m.rock(x+d*j,y,h)){
                    a.corner|=1u<<(d*j+5);break;
                }
            }
            for(int i=0;i<4;i++)a.snap|=m.bot(x,y+i);
            a.drift=m.plate(x,y,11);
            for(auto &z:m.plates)if(z.hits(x,y,11)&&y<=z.y+6)a.bar=max(a.bar,y-z.y);
            for(auto &z:m.springs)if(z.hits(x,y,11))a.spring=true;
            for(auto &z:m.crumble)if(x>=z.x-12&&x<=z.x+z.w+12&&y>=z.y-8&&y<=z.y+28){
                a.optional=a.wall=a.left=a.right=a.mayL=a.mayR=a.snap=a.slip=true;
                a.corner=2047;
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
            }
        }
        for(int y=0;y<Y;y++)for(int x=HI;x>=LO;x--){
            auto &a=at(x,y);
            a.xr=a.blockedR||x==HI?x:at(x+1,y).xr;
        }
        // Ignore every possible slat/spring band when pricing the
        // remaining vertical distance to the socket. No x cost here.
        for(int f=5;f<Y;f++){
            int d=f-5;
            for(auto &s:m.plates)d-=clamp(f-(s.y-2),0,20);
            for(auto &s:m.springs)d-=clamp(f-(s.y-3),0,22);
            ceiling[f]=max(0,(d*1000-1000+4000)/4001);
        }
    }
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        int z=max(0,f);
        if(at(x,z).inside)return;
        if(z<=5){won=true;tops[x]=1;return;}
        // Clip to surviving continuations only. 2's west and 3's
        // west bottom holes always lead to the preceding room.
        if(f>195||(m.room>1&&x+m.bx<(m.room==2?320:m.room==3?560:1056)&&f>180))return;
        if(!(mode&32)&&ceiling[z]>horizon-tick)return;
        if(q>=35&&(at(x,z-1).stand||at(x,z-1).optional))q-=35;
        start.add(adr(x,z,q),p);
        // A supporting column does not require nonnegative vy at
        // next read. Never force a refill: include the spent copy.
        if(q==1||q==24||q==36)start.add(adr(x,z,q-1),p);
    }
    void rise(int x,int f,int q,A p){
        submit(x,f,q,p);
        auto &a=at(x,max(0,f));
        if(a.spring){
            A b=p;
            b.r=b.l=0;b.hot=22;b.cred=1000;b.clk=12;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)?0:up(q)?4001:diag(q)?2830:
                  hot(q)?(m.room==2?3084:2667):q>=35?1751:2001);
        int u=gain+p.cred;
        int y0=f-u/1000,y1=f+((q<2||flat(q)||hot(q))?5:0);
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&y>=f&&a.slip;
            if(over){
                A c=v;c.cred=max(500,int(c.cred));
                for(auto b=a.corner;b;b&=b-1)rise(clamp(x+countr_zero(b)-5,LO,HI),y,q,c);
            }
            if(under)v.cred=max(500,int(v.cred));
            if(under)for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
            else if(!a.inside)rise(x,y,q,v);
        }
        if(flat(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
            if(b.optional)for(int i=x-1;i<=x+1;i++)for(int j=f-4;j<=f+4;j++)
                rise(clamp(i,LO,HI),j,q,corrected);
            // Horizontal wall correction: dy<=4 instead of normal
            // vertical motion. Failed vertical prealignment permitted.
            for(int d:{-1,1})if(d<0?b.mayL:b.mayR)
                for(int h:{6,11})if(!m.rock(x,f,h)&&m.rock(x+d,f,h))
                    for(int v:{-1,1})for(int i=1;i<=4;i++){
                        int y=f+v*i;
                        if(m.rock(x+d,y,h)||!m.rock(x+d,y-v,h))continue;
                        int k=f;
                        while(k!=y&&!m.rock(x,k+v,h)&&!(v>0&&m.onPlate(x,k)))k+=v;
                        int z=m.rock(x+d,k,h)?x:clamp(x+d,LO,HI);
                        rise(z,k,q,corrected);
                    }
        }
    }
    void sweep(int x,int f,int q,A p){
        auto &o=at(x,f);
        if(q==2||up(q)){swept.add(adr(x,f,q),p);return;}
        int l=o.xl,r=o.xr;
        if(!(mode&1)){l=max(l,x-steps(p.l));r=min(r,x+steps(p.r));}
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            if(e>=0&&a.mayR){
                v.sr=max(p.sr,p.r);
                if(flat(q)||(diag(q)&&!a.blockedR))v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.sl=max(p.sl,p.l);
                if(flat(q)||(diag(q)&&!a.blockedL))v.l=p.l;
            }
            swept.add(adr(i,f,q),v);
        }
    }
    void plan(int x,int f,int q,A p,bool air=true){
        auto &a=at(x,f);
        auto put=[&](int y,A u){prepared.add(adr(x,y,q),u);};
        if(a.drift)p.cred=1000;
        // If MoveVExact(3) hits the first pixel it may zero a positive
        // residue without changing the physical coordinate.
        if(a.ground)p.cred=max(500,int(p.cred));
        put(f,p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(at(x,f+i).inside)break;
            A v=p;v.cred=1000;put(f+i,v);
        }
        if(a.drift){
            int n=max(1,air?a.bar:0);
            for(int i=1;i<=n;i++){
                if(at(x,f-i).inside)break;
                A v=p;v.cred=air?1000:p.cred;
                put(f-i,v);
            }
        }
    }
    void begin(int x,int f,int source,A p){
        int ago=(p.clk&15)-1,t=min(11,ago+1);
        auto &a=at(x,f);
        bool active=!normal(source);
        bool floor=a.ground&&source<35;
        bool charge=source==1||source==24||source==36||p.clk>=16||(floor&&a.charge&&ago>=5);
        if(mode&2)charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.sr);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        if(!a.mayR)v.sr=0;
        if(!a.mayL)v.sl=0;
        v.grace=last;v.clk=t+1;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.clk=1;c.sr=c.sl=c.hot=0;
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}
            plan(x,f,2,c,false);
        }
        if(source==2){
            auto b=v;b.clk=2+16*int(charge);
            b.r=max(170,int(v.r));b.l=max(170,int(v.l));
            plan(x,f,13,b);
            b.r=scale(max(240,int(v.r)));b.l=scale(max(240,int(v.l)));
            plan(x,f,25,b);
            b.r=b.l=b.sr=b.sl=0;b.hot=18;
            plan(x,f,3,b);
        }else if(active&&age(source)<10){
            A b=v;b.clk+=16*int(charge);
            plan(x,f,source+1,b);
            if(diag(source))plan(x,f,source+1+12,b);
        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        if(c.hot)c.hot--;
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(hot(source))z.hot=0;
            plan(x,f,charge,z,active);
        }
        if(hot(source)&&p.hot)plan(x,f,23+charge,c,false);
        if((!hot(source)&&p.hot&&a.wall)||(mode&8)){
            A z=c;z.hot=18;z.r=z.l=170;z.grace=0;
            plan(x,f,23+charge,z,active);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        if(a.wall||grace||(active&&a.bar)){
            int fixed=(active&&grace?325:205);
            A z=c;z.hot=z.grace=0;
            z.r=cap(max(fixed,int(v.r)-base+((grace||a.right||a.bar)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+((grace||a.left||a.bar)?49:0)));
            plan(x,f,35+charge,z,active);
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=205;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,(hot(source)?23:0)+charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;
                plan(i,f,charge,z,false);
                if(hot(source))plan(i,f,23+charge,z,false);
            }
        }
    }
    void advance(){
        tick++;
        if(mode&16)start.all();
        start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,8>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>a.clk>>a.grace>>a.cred>>a.hot){
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<196,"sample outside lattice");
            if(q>=35&&(at(x,y-1).stand||at(x,y-1).optional))q-=35;
            int k=adr(x,y,q);
            if(t){
                require(t==last+1,"gap in sample");
                won=false;tick=0;
                start.add(old,pre);advance();
                auto v=start.m[k];
                if((y<=5?!tops[x]:!a.le(v))){
                    cerr<<"sample "<<m.room<<" t="<<t<<" prev "<<old%W<<" "<<old/W%Y<<" "<<old/N<<" now "<<x<<" "<<y<<" "<<q<<endl;
                    print(pre);print(a);print(v);exit(5);
                }
                checks++;
                start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
    void run(bool fresh){
        bool cold=m.room>1&&!fresh;
        A startval{};startval.clk=cold?1:12;startval.cred=1000;
        if(cold){startval.sr=startval.sl=INF;startval.hot=18;}
        int lo=fresh?m.sx:m.left,hi=fresh?m.sx:m.right,f=fresh?m.sy:m.foot;
        for(int x=lo;x<=hi;++x)start.add(adr(x,f,1),startval);
        for(int i=1;i<=horizon&&!won;i++){
            advance();
            if(mode&4){
                int least=Y,west=LO,v=0;
                for(int k:start.list){
                    least=min(least,k/W%Y);west=max(west,k%W);v=max(v,int(start.m[k].r));
                }
                if(i%5==0||won)cerr<<m.room<<" "<<i<<" high "<<least<<" right "<<west<<" r "<<v<<" dirty "<<start.list.size()<<endl;
            }
        }
        uint64_t hash=0xcbf29ce484222325ULL,occupied=0;
        for(Table* t:{&start,&prepared,&swept}){
            for(int i=0;i<int(t->m.size());i++)if(t->m[i].clk){
                occupied++;
                hash=(hash^i)*0x100000001b3ULL;
                for(auto v:bit_cast<array<uint64_t,2>>(t->m[i]))hash=(hash^v)*0x100000001b3ULL;
            }
        }
        cout<<m.room<<" "<<fresh<<" "<<mode<<" "<<horizon<<" "<<tick<<" "<<won<<" "
            <<rows<<" "<<start.arc<<" "<<prepared.arc<<" "<<swept.arc<<" "<<occupied<<" "<<hash;
        for(int i=0;i<W;i++)if(tops[i]){
            int j=i;while(i+1<W&&tops[i+1])i++;
            cout<<" "<<j+m.bx<<"-"<<i+m.bx;
        }
        cout<<endl;
    }
};
int main(int argc,char**argv){
    require(argc>=5,"args grid room horizon mode [reload]");
    ifstream input(argv[1]);array<Map,4> maps;
    for(auto &a:maps)a.read(input);
    auto selected=maps.at(atoi(argv[2])-1);
    auto game=make_unique<Game>(selected,atoi(argv[3]),atoi(argv[4]));
    if(argc>6){
        ifstream in(argv[6]);game->probes(in);return 0;
    }
    game->run(argc>5&&atoi(argv[5]));
}
~~~~~~

<a id="src-stridefilms-py"></a>
## stridefilms.py

[回到本节](README.md)

~~~~~~python
"""One-step checks on unedited C# films starting at the native chapter root.
These are positive controls, not the domain of the theorem.
"""
from config import HERE,ROOT,P,need,sh,wslpath,read
from films import sim,runs,join,rows_from_receipt,START,EXE
import math
D=ROOT/'fork1/race_resume'

def state(p,t):
    x,y=p['Position'];vx,vy=p['Speed'];u,v=p['DashDir']
    dash=p['StateMachine.State']==2
    a=min(11,12-round(60*max(p['dashCooldownTimer'],0)))
    clk=a+1;d=p['Dashes'];hot=0
    grace=max(0,round(60*p['jumpGraceTimer'])-1)
    if p['wallSpeedRetentionTimer']>0:w=p['wallSpeedRetained']
    else:w=0
    if u==0 and v==-1:hot=max(0,round(60*p['dashAttackTimer']))
    if dash:
        if not a:q=2;vx=p['beforeDashSpeed'][0]
        elif u==0 and v==-1:q=2+a
        elif v<0:q=12+a
        else:q=24+a
        clk+=d*16
    elif min(vy,p['varJumpSpeed'] if p['varJumpTimer']>0 else 0)<-120:
        q=23+d
        hot=max(0,round(p['varJumpTimer']*60)-1)+max(0,math.ceil((-min(vy,p['varJumpSpeed'] if p['varJumpTimer']>0 else 0)-120)/15)-1)
    elif t and p['varJumpTimer']==.2 and vy in (-105,-52.5) and not p['AutoJump']:
        q=35+d
    else:q=d
    def speed(z):
        return math.ceil(max(0,z)*(1.201 if u and v>0 else 1))
    return [t,x,y,q,speed(vx),speed(-vx),speed(w),speed(-w),clk,grace,
            math.ceil(1000*(.5-p['movementCounter'][1])),hot]

def collect(folder,stress=False):
    result=read(D/'result.json');movie=ROOT/result['source']
    need([result[k] for k in ['map','side','slot','valid','completed','recorded_from_start',
          'native_ticks_100ns']]==['Celeste/1-ForsakenCity','A',14,True,True,True,490790000],'upper')
    words=rows_from_receipt(movie)
    z,=runs([dict(inputs=join(words),stop_on_room=False,time=True,track=['ZipMover'])])
    need(z['stop']=='cutscene' and z['events'][-1][1:]==['cutscene','end_city'] and
         z['time']==2887*170000,'uninterrupted control')
    base=read(START)['frame'];c={a:(f,z['times'][f-base-1]//170000)for f,k,a in z['events']if k=='entered'}
    c['1']=(base,0)
    names=['1','2','3','4','3b','5','6']
    need([c[n][1]for n in names]==[0,120,269,407,529,657,818],'other film')
    out={};queue=[];meta=[]
    for j,n in enumerate(names[:-1]):
        src=D/(n+'.state');snap=read(src);start,prior=c[n]
        actor=next(e for e in snap['entities']if e['type']=='Celeste.Player')
        machine,=[m['f']['state']for m in actor['c'] if m['type']=='Monocle.StateMachine']
        need(machine==0,'non-normal intro')
        p={**actor['f'],'StateMachine.State':machine}
        need(start==snap['frame'] and p['movementCounter']==[0,0] and
             not any(p[k][1]for k in ('currentLiftSpeed','lastLiftSpeed')),('dirty entry',n))
        if j:need(z['frames'][start-base-1][1:3]==p['Position'],'bad join')
        q=sim.expand(words[j]);group=[];record=[]
        prefix=[]
        for i in range(len(q)):
            f=start+i-base
            t=z['times'][f]//170000-prior
            if t==len(prefix):continue
            need(t==len(prefix)+1,('step',n,f))
            prefix.append(i+1)
            group.append(dict(inputs=sim.compress(q[:i+1]),player=True,rows='last',time=True,stop_on_room=False))
            record.append((t,f,i))
        need(t+40+prior==c[names[j+1]][1] and len(q)==prefix[-1],('bad fee',n))
        out[n]=dict(paid=t,source=sh(src),first=p['Position'])
        queue.extend([dict(state=wslpath(src)),dict(batch=group)]);meta.extend([None,(n,p,record)])
    files={}
    for item,response in zip(meta,runs(queue),strict=True):
        if not item:continue
        n,p,rows=item;lst=[state(p,0)]
        for (t,f,i),rr in zip(rows,response['results'],strict=True):
            need(rr['ok'] and not rr.get('warnings') and rr['frames'][-1]==z['frames'][f] and
                 rr['time']==t*170000,(n,t,'movie'))
            p=rr['player']
            if t==len(rows):
                need(rr['transitioning'],'missing aperture')
                # BeforeUpTransition has executed; use just the socket.
                lst.append([t,*p['Position'],0,*([0]*8)])
            else:lst.append(state(p,t))
        out[n]['last']=p['Position']
        if n in ['4','5']:continue
        files[n]=lst
    if stress:
        for n,ls in trials(words,files).items():files[n]+=ls
    for n,ls in files.items():
        path=folder/(n+'.rows')
        path.write_bytes((''.join(' '.join(map(str,row))+'\n'for row in ls)).encode('ascii'))
        out[n]['samples']=sum(bool(a[0])for a in ls);out[n]['points']=sh(path)
    movers={}
    for name,track in z['tracked'].items():
        n=name.split('@')[1].split('#')[0]
        if n in ['4','5']:
            start=c[n][0];born=next((a for a in track if a[1:]!=track[0][1:]),None)
            need(not born or born[0]>start,'early clock')
            movers[n]=[track[0],born]
    return dict(splits=out,movers=movers,exe=sh(EXE),start=sh(START),upper=sh(D/'result.json'),movie=sh(movie))

def trials(words,files):
    extras={}
    for n,j in zip(('1','2','3','3b'),(0,1,2,4)):
        path=D/(n+'.state');raw=sim.expand(words[j])
        _,timestamps=runs([dict(state=wslpath(path)),dict(inputs=words[j],stop_on_room=False,time=True)])
        dates=[0]+[a//170000 for a in timestamps['times']]
        original=files[n]
        need(len(original)==dates[-1]+1 and len(dates)==len(raw)+1,'test calendar')
        ps=[];asked=[]
        for i in range(len(raw)):
            if dates[i]==dates[i+1]:continue
            for branch in ('','R','L','U','D','R,G','L,G','R,J,K','L,J,K','G,J,K',
                    'R,G,J,K','L,G,J,K','D,R,X','U,R,Z','L,D,X,J','R,G,U,X','R,Z,J'):
                if raw[i]==branch:continue
                ps.append(dict(inputs=sim.compress(raw[:i]+[branch]),rows='last',
                    time=True,player=True,stop_on_room=False))
                asked.append((dates[i],branch))
        answers=runs([dict(state=wslpath(path))]+[dict(batch=ps[k:k+128])for k in range(0,len(ps),128)])[1:]
        add=extras[n]=[]
        for (t,cmd),a in zip(asked,(v for response in answers for v in response['results']),strict=True):
            need(a['ok'] and not a.get('warnings'),('probe failure',n,t,cmd))
            if a['stop']=='death' or a['transitioning']:continue
            need(a['stop']=='done' and a['time']==170000*(t+1),('probe cost',n,t,cmd,a['stop']))
            add.extend(([0,*original[t][1:]],state(a['player'],1)))
    return extras

if __name__=='__main__':
    import sys
    print({n:v.get('samples') for n,v in collect(HERE,'--stress' in sys.argv)['splits'].items()})
~~~~~~
