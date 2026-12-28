# gable4 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Gable.lean](Gable.lean)

- [gactor.py](#src-gactor-py)
- [gatechart.cc](#src-gatechart-cc)
- [gbase.py](#src-gbase-py)
- [gbrace.py](#src-gbrace-py)
- [gchart.py](#src-gchart-py)
- [gcost.py](#src-gcost-py)
- [gdrive.cc](#src-gdrive-cc)
- [gdual.py](#src-gdual-py)
- [gdyn.py](#src-gdyn-py)
- [gentry.py](#src-gentry-py)
- [gfacts.py](#src-gfacts-py)
- [gfeed.py](#src-gfeed-py)
- [gfocus.py](#src-gfocus-py)
- [ginspect.py](#src-ginspect-py)
- [glease.py](#src-glease-py)
- [glide.cc](#src-glide-cc)
- [glock.py](#src-glock-py)
- [gmanifest.py](#src-gmanifest-py)
- [gmeasure.py](#src-gmeasure-py)
- [gmove.cc](#src-gmove-cc)
- [gpilot.py](#src-gpilot-py)
- [gpositive.cc](#src-gpositive-cc)
- [gpush.cc](#src-gpush-cc)
- [greal.py](#src-greal-py)
- [grun.py](#src-grun-py)
- [gshadow.py](#src-gshadow-py)
- [gshaft.py](#src-gshaft-py)
- [gsort.cc](#src-gsort-cc)
- [gstep.py](#src-gstep-py)
- [gsync.py](#src-gsync-py)
- [gtests.py](#src-gtests-py)
- [gtransport.cc](#src-gtransport-cc)
- [gtrim.py](#src-gtrim-py)
- [gwake.py](#src-gwake-py)
- [motor.cc](#src-motor-cc)
- [Steps.lean](#src-steps-lean)
- [verify_gable.py](#src-verify-gable-py)

<a id="src-gactor-py"></a>
## gactor.py

[回到本节](README.md)

~~~~~~python
"""Go to the same gate for every real history: six updates after the
first true activating pose. If already at the exit, charge no suffix."""
from gbase import *
def frontG(rule,n,lev=0):
    s=braceG(rule,72)
    c=chan.inject
    s=s.replace('finishArc()', 'terminal()') # not finishArcs
    s=subG(s,'    if((a.kick&7)>=6){','    if(!permitted(x,y,q,a))return;',r'''    if((a.kick&7)>=6){
        req((a.kick&7)==6,"day");
        int debit=gate(y,q,a,pending,false);
        if(day+debit<=stopAt){
            terminal();
            if(victory<0){victory=parent;finalKey=key;finalA=a;}
        }
        return;
    }
''')
    # activation bits 3..7 are NOT ordered: reserve all eight bits for kick.
    s=c(s,'    key|=K(a.kick)<<49;', '''    key=(key&~(K(255)<<49))|(K(a.kick)<<49);''')
    if lev&1:s=tiltL(slopeV(s))
    if lev&2:s=steamL(s)
    if lev&4:
        s=mx.overlay(s,[
           ('            int sign=k?-1:1;\n            if(belted(q)){',
            '            if(grace&&(q==F||q==R))break;\n            int sign=k?-1:1;\n            if(belted(q)){'),
           ('if(!cell.in[1]&&!a.ground)for(int k:', 'if(!cell.in[1]&&!grace)for(int k:'),
           ('    if(day<=6)key|=', '    key=(key&~(K(7)<<57))|(K(a.grace)<<57);\n    if(day<=6)key|=')])
    if lev&8:
        # Right-wall refunds only, never release a signed hop as a westward refund by accident.
        s=c(s,'''    if(b.hop){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }''','    if(b.hop)b.reverse(100*XS);')
        s=directL(s)
        s=c(s,'if(b.hop==2)b.reverse(100*XS);','''if(b.hop==2){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=1;
    }''')
    if lev&16:
        s=c(s,'    pose(x,f,q,a);', '''    const int py=boardAt(x);
    if(q!=F||a.ground||!at(x,f).snap||(!rock(x,f+3)&&!(f<=py&&f+3>py))||!cleanG(x))
        pose(x,f,q,a);''')
        c0=[]
        for d in city['4']['entities']:
            if not d['type'].startswith('spikes'):continue
            x=d['x']-736;lo=x-11;hi=x+d.get('width',8)+11
            c0.append(f'(x<{lo}||x>{hi})')
        s=c(s,'void settleSnap(', 'bool cleanG(int x){return '+'&&'.join(c0)+';}\nvoid settleSnap(')
    return s
def sealG(s,review,band):
    sky=ribbonsL(s,review,band)
    # Retain the entire local motor label. Forget it across witnesses.
    sky=mx.overlay(sky,[('&&a.kick<16',''),('||a.kick>kick',''),('b.kick=kick;', 'b.kick=255;')])
    return sky
clasp.rules['wake']='(void)channel;'
clasp.rules['jamb']='''if(day<9)flags|=3+4+32;
if(x>=58&&x<122&&channel>800){flags|=1+8;if(channel>950)flags|=32;}
if(y<=100){flags|=3+4+128;}'''
def modelG(n,rule='pipe',lev='1',mode='320'):
    return int(n),int(mode),frontG(rule,int(n),int(lev)),crane.desk()
if __name__=='__main__':
    for i in (0,1,2,4,8,16,31):
        s=frontG('pipe',72,i)
        try:
            print(i,len(s),len(sealG(s,False,1)),len(sealG(s,True,1)))
        except Exception as exc:print('err',repr(exc)[:130])
~~~~~~

<a id="src-gatechart-cc"></a>
## gatechart.cc

[回到本节](README.md)

~~~~~~cpp
// Chart indexed by remaining paid movements; all motor phases and follow ages.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <vector>
using namespace std;
struct ArcG { int to, rise, platform, follow, guard, cap, step, dy, limit; };
constexpr int Z=547000,S=31*13*144,T=48;
int main(int argc,char**argv){
    if(argc!=4)return 1;
    ifstream f(argv[1],ios::binary);
    if(!f.good())return 2;
    vector<int> at{0};vector<ArcG> e;
    for(int k=0;k<S;k++){
        ArcG a;
        while(true){
            if(!f.read((char*)&a,sizeof(a)))return 3;
            if(a.to==-1)break;
            if(a.to<0||a.to>=S)return 4;
            e.push_back(a);
        }
        if(at.back()==int(e.size()))return 5;
        at.push_back(int(e.size()));
    }
    if(f.peek()!=EOF)return 6;
    vector<int> p(S*(T+1),Z);
    if(atoi(argv[3])){
        ifstream y(argv[2],ios::binary);
        if(!y.read((char*)p.data(),p.size()*4)||y.peek()!=EOF)return 7;
        for(int t=0;t<=T;t++){
            for(int i=0;i<S;i++){
                int h=p[t*S+i];
                if(h<=0||h>Z)return 8;
                if(t==0||h==1)continue;
                for(int j=at[i];j<at[i+1];j++){
                    const auto &a=e[j];
                    int d=max(h-1,min(h-1+a.rise,a.platform));
                    if(d<a.guard)continue;
                    int r=min(d,a.cap)+a.follow;
                    if(r>=a.step&&min(r+a.dy,a.limit)>=p[(t-1)*S+a.to]){
                        cerr<<"debt "<<t<<' '<<i<<' '<<j<<'\n';return 9;
                    }
                }
            }
        }
        cout<<"safe "<<T<<' '<<S<<' '<<e.size()<<endl;
        return 0;
    }
    for(int t=1;t<=T;t++)for(int i=0;i<S;i++){
        auto& u=p[t*S+i];
        for(int j=at[i];j<at[i+1];j++){
            const auto &a=e[j];
            int val=p[(t-1)*S+a.to];
            if(val>a.limit)continue;
            int g=max(val-a.dy,a.step)-a.follow;
            if(g>a.cap)continue;
            int direct=max(g,a.guard);
            u=min(u,max(1,direct<=a.platform?direct-a.rise:direct));
        }
    }
    ofstream y(argv[2],ios::binary);
    y.write((char*)p.data(),p.size()*4);
    cout<<"wrote "<<T<<' '<<S<<' '<<e.size()<<endl;
    return !y.good();
}
~~~~~~

<a id="src-gbase-py"></a>
## gbase.py

[回到本节](README.md)

~~~~~~python
"""An independent discharge of the live-car seam on room 4."""
from pathlib import Path
import sys
GD=Path(__file__).resolve().parent
sys.path.insert(0,str(GD.parent/'lamina'))
from lcheck import *
import clasp,crane,shuttle,grapple,transport,signal4,forge,inspect
GT=GD/'work';GA=GD/'ledger'
for p in [GT,GA]:p.mkdir(exist_ok=True)
SK=P/'skylift4'
def priorG():
    need(sh(LU/'certificate.json')=='170bef18cea54d9d433e9fcc590fe11eb4d065f4e6c6c6bdb8c487166ce12a1b','Lamina')
    return cert('lamina')
def parentG(k='clasp'):
    need(sh(SK/'certificate.json')=='f4d726a92a95e8ce26c75591620b0edb8c53dac1aac39d9addfb873beda08b88','Skylift')
    p=SK/'orders'/(k+'.bin')
    need(digestL(p)==cert('skylift4')['closure']['pins'][p.name],'key '+k)
    return p
def braceG(rule='pipe',time=72):
    return clasp.brace(rule,time).source
def grant(s,d):
    return mx.overlay(s,list(d.items()))
def subG(s,a,b,repl):
    return s[:s.index(a)]+repl+s[s.index(b,s.index(a)):]
if __name__=='__main__':
    print(parentG(),len(braceG()))
~~~~~~

<a id="src-gbrace-py"></a>
## gbrace.py

[回到本节](README.md)

~~~~~~python
"""Column-sensitive small-shaft cut. Arm and unarmed questions separate."""
from gfocus import *
def pinG(s):
    return chan.inject(s,'        if(a.r+a.l<0)return;\n        if(y==160){',r'''        if(x!=52)a.r=cl(a.r,780);
        if(x!=28)a.l=cl(a.l,780);
        if(x!=52&&x!=50)a.drop(1);
        if(x!=28&&x!=30)a.drop(-1);
        if(a.r+a.l<0)return;
        if(y==160){''')
def pathG(n,rule='pipe',kind='31',variant='1',lo='0',hi='0',grain='0',enh='1',sample='0'):
    n,m,s,f=followG(n,rule,kind,variant,lo,hi,grain,enh)
    s=pinG(s)
    if not int(variant)&2:
        s=chan.inject(s,'}else if(rider(x,y,q,slide)){','}else if(false&&rider(x,y,q,slide)){')
    a=int(sample)
    if a&1:
        s=chan.inject(s,'        hit(~0u);' if '        hit(~0u);' in s else '        terminal();\n        if(victory<0){victory=parent;finalKey=key;finalA=a;}',
           '        return;\n        if(victory<0){victory=parent;finalKey=key;finalA=a;}')
    return n,m,s,f
if __name__=='__main__':
    for a in sys.argv[1:]:
        if a.startswith('+'):emitG(a[1:],pathG)
        else:attemptG(a,pathG)
~~~~~~

<a id="src-gchart-py"></a>
## gchart.py

[回到本节](README.md)

~~~~~~python
from gcost import *
import math
CHART=GA/'vertical.g'
def curveG():
    f=np.float32;t=f(0);raw=[]
    for _ in range(31):
        d=f(f(1)-f(math.cos(f(f(math.pi/2)*t))))
        raw.append((float(f(f(848)+f(d*72))),float(f(f(472)+f(d*8)))))
        t=min(f(1),t+f(.0166667)*2)
    need(min(abs(.5-abs(x-round(x)))for r in raw for x in r)>.006,'motion clearance')
    tab=[]
    for i,(x,y)in enumerate(raw):
        dx=0 if not i else math.ceil((x-raw[i-1][0])*60+.18)
        dy=0 if not i else math.ceil((y-raw[i-1][1])*60+.18)
        tab.append([round(x)-736,552-round(y),dx,dy])
    need([80-z[1]for z in tab]==transport.D and max(r[2]for r in tab)<=227 and max(r[3]for r in tab)<=26,'trip')
    return tab
def chartG(write=False):
    sail.codegen()
    b=sail.transitions(False)
    with tempfile.TemporaryDirectory(dir=GT)as d:
        p=Path(d);q=p/'arrows';q.write_bytes(b.tobytes())
        run=chan.hall.compile(p,(GD/'gatechart.cc').read_text(encoding='utf8'))
        a=p/'vertical'
        r=wsl(run,q,a,'0')
        if write:
            need(not CHART.exists(),'existing')
            CHART.write_bytes(a.read_bytes())
        need(a.read_bytes()==CHART.read_bytes(),'recomputed')
        t=wsl(run,q,a,'1')
        need(t==r.replace('wrote','safe'),'dual')
        return dict(arcs=digestL(q),table=digestL(a),clearance=t.strip(),movement=curveG())
def valuesG():
    return np.memmap(CHART,mode='r',dtype='<i4').reshape((49,31,13,144))
if __name__=='__main__':
    y=chartG('--write'in sys.argv);print(y['clearance'],y['movement'][-4:])
~~~~~~

<a id="src-gcost-py"></a>
## gcost.py

[回到本节](README.md)

~~~~~~python
from gmeasure import *
import sail
def assess(z,t):
    a=read(SK/'sail.json')
    mat=np.array([a[0],a[1]],np.int32)
    q=z['q']
    k=np.where(q<=1,11,np.where(q==2,0,z['clk'].astype('i4')))
    k+=12*((q==3)|(q==4))
    k=np.where((q<=1)&(z['atk']==0)&(z['w']==0)&(z['u']<=131*60),23,k)
    phase=6*k+3*z['c']+1+(z['d']>=0)
    h=np.maximum(409000,1000*(552-z['y'])+(np.maximum(0,2*z['ay'].astype(int)-3600)*1000+3599)//3600)
    bill=np.maximum(t-z['t'],0)
    short=bill<=27
    charge=mat[(z['band']&16>0).astype('i4'),np.minimum(27,bill),phase]
    return (~short)|(h>=charge),h,phase
def coastG(label):
    p=readG(label)
    for n in range(62,74):
        b,h,phase=assess(p,n);z=p[b]
        if not len(z):continue
        print(n,len(z),'D',minD(z['t']),maxD(z['t']),'X',maxD(z['x'])+736,'H',maxD(h[b])//100,'C',sum(z['c'].astype(int)),dict(collections.Counter((phase[b]//6).tolist()).most_common(7)))
        if len(z)>200000:break
if __name__=='__main__':coastG(sys.argv[1])
~~~~~~

<a id="src-gdrive-cc"></a>
## gdrive.cc

[回到本节](README.md)

~~~~~~cpp
// Read a deterministic stream of t=(activation+6) input enclosures.
// At this date P(0) is still the original footprint for all source words.
struct EntryG {int t,x,y,q;Sky a;};
static_assert(sizeof(EntryG)==64);
struct LogG {K k; unsigned prev; Sky a;};
vector<LogG> ledger[124];
void showG(K k,const Sky&a){
    cout<<" @"<<when(k)<<' ';
    print(k,a);cout<<' '<<int(a.high)<<' '<<int(a.kick)<<' '<<int(a.i2)<<'\n';
}
void viewG(int t){
    cout<<"Goal "<<t;showG(finalKey,finalA);
    if(!history)return;
    unsigned pos=victory;
    while(pos!=~0u&&t>=1){
        auto &s=ledger[--t].at(pos);
        cout<<"state "<<t;showG(s.k,s.a);
        pos=s.prev;
    }
}
void drive(){
    fill(begin(gauge),end(gauge),0);
    firstTab.wipe();lastTab.wipe();dst->wipe();
    for(unsigned j=0;j<src->z.size();j++){
        auto& z=src->z[j];
        parent=j;auto k=z.id;
        bank(X(k),Y(k),phase(k),z.a,when(k));
    }
    for(auto &z:firstTab.z){
        parent=z.prev;auto k=z.id;motor=when(k);
        horizontal(X(k),Y(k),phase(k),z.a);
    }
    for(auto &z:lastTab.z){
        parent=z.prev;auto k=z.id;motor=when(k);
        vertical(X(k),Y(k),phase(k),z.a);
    }
}
int main(int argc,char**argv){
    req(argc==10,"arg");
    int start=atoi(argv[4]),end=atoi(argv[5]);stopAt=atoi(argv[6]);
    history=atoi(argv[7]);mode=0;
    int aisle=atoi(argv[8]),batch=atoi(argv[9]);
    req(start<=end&&end<=stopAt&&stopAt<=90&&start>=32,"range");
    req(aisle>=0&&aisle<batch,"batch");
    for(motor=0;motor<=30;motor++){
        ifstream f(argv[1]);make_board(f);
    }
    ifstream fee(argv[2],ios::binary);
    req(fee.read((char*)reachG,sizeof reachG).good()&&fee.peek()==EOF,"fee");
    ifstream in(argv[3],ios::binary);req(in.good(),"tickets");
    Tank u,v;src=&u;dst=&v;
    EntryG a0{};long long input=0,chosen=0,hot=0,selected=0;
    bool ready=bool(in.read((char*)&a0,sizeof(a0)));
    for(day=start;day<=stopAt;){
        motor=0;
        while(ready&&a0.t<=day){
            const auto&p=a0;
            if(p.t>=start){
                req(p.t==day,"entry order");
                if(p.t<=end){
                    chosen++;
                    if(int(input%batch)==aisle){
                        selected++;
                        Sky w=p.a;
                        req(p.y>5&&(w.kick&7)==6,"static acceptance");
                        w.kick=(w.kick&16)?12:0;
                        w.i2=0;
                        if(possibleG(stopAt-day,p.y,p.q,w)){
                            src->put(address(p.x,p.y,p.q,w,0),w,~0u);hot++;
                        }
                    }
                }
            }
            input++;
            ready=bool(in.read((char*)&a0,sizeof(a0)));
        }
        if(day==stopAt)break;
        if(history){
            for(auto &z:src->z)ledger[day].push_back({z.id,z.prev,z.a});
        }
        ++day;
        phaseLimit=min(30,day-start);
        drive();
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size();
        for(int v:gauge)cout<<' '<<v;
        cout<<' '<<hot<<' '<<writes<<' '<<trans[4]<<endl;
        if(victory>=0){viewG(day);return 0;}
        swap(src,dst);
    }
    while(ready){
        req(a0.t>end,"ticket reordering");input++;
        ready=bool(in.read((char*)&a0,sizeof(a0)));
    }
    req(in.eof()&&!in.gcount(),"tail");
    cout<<"OK "<<input<<' '<<chosen<<' '<<selected<<' '<<hot<<' '<<writes<<endl;
}
~~~~~~

<a id="src-gdual-py"></a>
## gdual.py

[回到本节](README.md)

~~~~~~python
from gfeed import *
billsG={
 'one':(39,42,'drive'),
 'two':(43,44,'drive'),
 'three':(45,47,'base'),
 'four':(48,50,'base'),
 'five':(51,62,'base')}
def auditG(rule):
    s=wakeG(rule)
    s=subG(s,'        struct Triple{','    bool covers(','''        auto x=bit_cast<array<int16_t,32>>(*this),y=bit_cast<array<int16_t,32>>(p);
        for(int i=0;i<16;i++)x[i]=max(x[i],y[i]);
        auto a=bit_cast<array<uint8_t,64>>(x),b=bit_cast<array<uint8_t,64>>(p);
        for(int i=32;i<64;i++)a[i]=max(a[i],b[i]);
        *this=bit_cast<Sky>(a);
    }
''')
    s=subG(s,'        x^=x>>30;','    void init(', '''        x^=x>>33;x*=0xff51afd7ed558ccdULL;
        x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;return x^(x>>33);
    }
''')
    s=subG(s,'        const bool unchanged=', '        auto final=[&]', '''        bool spent=(motor>0);
        if(y<=80&&motor<=2)spent=false;
        if(z.y-y>=9)spent=false;
        if(q==N&&b.d<-900&&z.y-y>=3)spent=false;
        if(q==C&&b.d<-900&&z.y-y>=4)spent=false;
        if((q==U||q==B)&&z.y>y)spent=false;
        const bool unchanged=!spent;
''')
    return mx.overlay(s,[
       ('for(unsigned j=0;j<src->z.size();j++)','for(unsigned j=src->z.size();j--;)'),
       ('for(auto &z:firstTab.z){','for(unsigned j=firstTab.z.size();j--;){auto& z=firstTab.z[j];'),
       ('for(auto &z:lastTab.z){','for(unsigned j=lastTab.z.size();j--;){auto& z=lastTab.z[j];'),
       ('for(motor=max(phaseFloor,old);motor<=min(old+2,phaseLimit);motor++){','for(motor=min(old+2,phaseLimit);motor>=max(old,phaseFloor);--motor){'),
       ('if(!a.ext[0]){unchangedHits++;return;}','if(!a.ext[0]){unchangedHits++;return;}req(false,"moving admission");')])
def runSlot(k,v=False):
    l,r,part=billsG[k]
    return runG('meter'+k,'rise4b',l,r,74,part,review=v,maker=auditG if v else wakeG)
def dollars(k):
    l,r,part=billsG[k]
    p=GT/('meter'+k+'.dyn');t=GT/('meter'+k+'.check')
    need(sh(p)==sh(t),'dual '+k)
    lines,a=samplesL(p)
    need([q[0]for q in a]==list(range(l+1,75)) and len(lines)==len(a)+1 and all(len(q)==18 for q in a),'scope')
    need(lines[-1].startswith('OK '),'active handoff not excluded: '+k)
    last=list(map(int,lines[-1].split()[1:]))
    need(last[0]==4488353 and last[1]==last[2]and last[3]<=last[2]and
       last[4]>0 and last[3:5]==a[-1][15:17] and all(min(z[1:5])>=0 for z in a),'input')
    return dict(range=[l,r],mode=part,regular=bytesL(wakeG(part)),review=bytesL(auditG(part)),daily=sh(p),
       peak=max(max(z[1:5])for z in a),count=sum(z[1]for z in a),final=last)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        k=arg.lstrip('+!')
        if arg[0]=='+':runSlot(k)
        if arg[0]in '+!':runSlot(k,True)
        print(k,dollars(k)['final'])
~~~~~~

<a id="src-gdyn-py"></a>
## gdyn.py

[回到本节](README.md)

~~~~~~python
"""Generate the dynamic actor enclosure after T+6. Static and moving solids
can both block paths; the rolling table uses a real footprint per phase."""
from gchart import *
parts={
    'base':'',
    'light':r'''key|=K(a.r<0?2:a.l<0?1:0)<<40;
        key|=K(bool(a.wr[0]))<<42;
        key|=K(a.d<=0?0:1)<<43;
        key|=K((a.clk+1)/3)<<44;''',
    'fine':r'''key|=K(a.r<0?2:a.l<0?1:0)<<40;
        key|=K(bool(a.wr[0]))<<42;
        key|=K(a.d<=0?0:a.u<0?2:1)<<43;
        key|=K(a.clk)<<45;
        key|=K(bool(a.jump||a.half))<<49;
        key|=K(a.leg+2*a.i1)<<50;
        if(x<172){
            key|=K(min(21,max(0,band)/160))<<52;
            key|=K(!!a.refund)<<57;
        }''',
    'min':'key|=K(bool(a.wr[0]))<<40;key|=K(a.d>0)<<41;'
}
def fileG(tag):return (GD/tag).read_text(encoding='utf8')
def dynG(rule='base'):
    c=chan.inject
    s=braceG()
    t=curveG()
    m=fileG('motor.cc').replace('CURVE',','.join('{'+','.join(map(str,p))+'}' for p in t)).replace('PARTITION',parts[rule])
    s=subG(s,'K address(', 'struct Spot{',m+'\n')
    s=mx.overlay(s,[
         ('b.a.join(a);hit(head[i]-1);return;', 'b.a.join(a);writes++;return;'),
         ('if(here)hit(z.size());','++writes;'),
         ('    int h0=h?11:6;','    if(atCar(x,y,h))return true;\n    int h0=h?11:6;'),
         ('Meta board[H+4][W];', 'Meta board[31][H+4][W];'),
         ('return board[y][x];','return board[motor][y][x];')])
    s=subG(s,'constexpr int paid[','int down(int v)',fileG('glide.cc')+'\n')
    s=subG(s,'void bank(','void drive(){',fileG('gpush.cc')+'\n')
    s=s[:s.index('void drive(){')]+fileG('gdrive.cc')
    s=subG(s,'        // The correction has priority','        s.attack=s.extra=s.i2=0;','')
    s=subG(s,'        if(x==108&&y>80&&y<=106)','        after(x,y,a,0,true);','')
    s=subG(s,'                if((x>=105&&x<=143&&y>=79', '                int pos=x;', '')
    s=subG(s,'    unsigned age=s.kick>>5;', '    // A hop does not erase',r'''    s.u=45*YS+2;s.d=80*YS+1;
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    Sky leave=s;impulse(leave);prepare(x,y,N,leave);
    if(atCar(x-1,y,1)||atCar(x+1,y,1))s.kick=12;
''')
    for z in ('if(delay(x,f)){deliver(f-33);return;}',
              'if(delay(x,y)){lastTab.put(address(x,y,q,a,2),a,parent);return;}',
              'if(q!=C)a.kick&=31;',
              'w.kick|=32;',
              'if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;'):
        s=c(s,z,'')
    # i2 is no longer the nonhorizontal attack hint. The fifth-column
    # correction is allowed even without it.
    for z in ('s','a','p','w','z','v'):
        s=s.replace(z+'.i2=17;','').replace('='+z+'.i2=','=')
    s=mx.overlay(s,[
        ('    prepare(x,y,N,p);','    impulse(p,i==1);\n    prepare(x,y,N,p);'),
        ('    // This room has no wind, water, or vertical LiftBoost.',
         '    // Include the largest possible old lift in an active variable jump.'),
        ('Sky c=b;c.u=max(int(b.u),n);','Sky c=b;c.u=max(int(b.u),n+(n==3150?30:60)*trip[motor].up);'),
        ('w.vy(0);w.zap();prepare(x,y,F,w);','w.vy(0);w.zap();if(boostX(w))w.r=cap(int(w.r)+boostX(w)+1);prepare(x,y,F,w);'),
        ('if(!cell.in[1]&&!a.ground)for(int k:', 'if(!cell.in[1]&&!grace)for(int k:'),
        ('            int sign=k?-1:1;\n            if(belted(q)){',
         '            if(grace&&(q==F||q==R))break;\n            int sign=k?-1:1;\n            if(belted(q)){')])
    need(s.count('z.vy(105*YS);z.jump=11;')==2,'neutral')
    s=s.replace('z.vy(105*YS);z.jump=11;', 'z.vy(105*YS);z.jump=11;impulse(z);')
    s=tiltL(slopeV(s,3))
    # No refund direction or static retention horizon claims in the live stage.
    return s
def runG(label,front,start,end,stop,rule='base',write=0,index=0,batch=1,seconds=520,
         maker=dynG,args=(),review=False):
    source=maker(rule,*args)
    path=GT/(label+('.check' if review else '.dyn'))
    when=time.monotonic()
    with tempfile.TemporaryDirectory(dir=GT)as d:
        t=Path(d);q=t/'ground';q.write_bytes(optics.world(4).encode())
        try:
            exe=chan.hall.compile(t,source)
            r=wsl('/usr/bin/prlimit','--as=12743895347','--',exe,q,CHART,GT/(front+'.gate'),
                *map(str,(start,end,stop,write,index,batch)),timeout=seconds)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            j=GT/(label+'-'+str(time.time_ns())+'.log')
            j.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(j.name,str(ex.stderr)[:490],str(ex.stdout)[-117:])
            raise
    if path.exists():need(path.read_bytes()==r.encode(),'equal')
    else:path.write_bytes(r.encode())
    rows,table=samplesL(path)
    print(label,round(time.monotonic()-when,2),max(max(z[1:5])for z in table),
        sum(z[1]for z in table),next((k for k in rows if k.startswith('Goal ')),rows[-1]),flush=True)
    return r
def goG(z,**kw):
    k,g,t,rule,*opts=z.split(':')
    return runG(k,g,*map(int,t.split('_')),rule,int(k.endswith('h')),*map(int,opts),**kw)
if __name__=='__main__':
    for z in sys.argv[1:]:goG(z)
~~~~~~

<a id="src-gentry-py"></a>
## gentry.py

[回到本节](README.md)

~~~~~~python
"""Separate supply dates. A different clock band is re-covered from all
original roots; no sibling band contributes a condition."""
from gbrace import *
def ticketG(n,lo,hi,rule='gable',profile='0'):
    n,m,s,g=pathG(n,rule,'31','3','0','0','0','1','1')
    lo,hi=int(lo),int(hi)
    s=mx.overlay(s,[
        ('    if(day+debit<=stopAt){',f'    if(day>={lo}&&day<={hi})if(day+debit<=stopAt){{'),
        ('    if(!permitted(x,y,q,a))return;',f'    if(day>={hi})return;\n    if(!permitted(x,y,q,a))return;'),
        ('}else if(rider(x,y,q,slide)){',f'}}else if(day+6>={lo}&&day+6<={hi}&&rider(x,y,q,slide)){{'),
        ('    if(y<=128)census(0,x);',f'    if(day+6>={hi}&&!(a.kick&7))return;\n    if(y<=128)census(0,x);')])
    a=int(profile)
    if a:
        s=finerL(s,lo-6,hi,3 if a%2 else 2)
        z=['(a.kick&7)&&y<=94&&x>=94','(a.kick&7)&&y<=86&&x>=95',
           '(a.kick&7)&&y<=82&&x>=109','(a.kick&7)&&y<=92&&x>=110','(a.kick&7)&&y<=84&&x>=116'][min(4,(a-1)//2)]
        s=chan.inject(s, f'if(day>={lo-6}&&day<={hi})',f'if(day>={lo-6}&&day<={hi}&&{z})')
        # The required refund/old jump bins are applied LAST.
        s=chan.inject(s,'    if(day<=6)key|=', '    key=(key&~(K(1)<<48))|(K(a.refund==12)<<48);\n    if(day<=6)key|=')
    return n,m,s,g
if __name__=='__main__':
    for v in sys.argv[1:]:
        if v.startswith('+'):emitG(v[1:],ticketG)
        else:attemptG(v,ticketG)
~~~~~~

<a id="src-gfacts-py"></a>
## gfacts.py

[回到本节](README.md)

~~~~~~python
"""Boundary facts for the first visit to 4. These are checks on inputs
and assumptions, not a compilation of C# to the movement relaxation."""
from gdual import *
from lheight import heightL,roundingL
def referenceG():
    a=priorG();parentG()
    parents=dict(a['parents'],lamina=sh(LU/'certificate.json'),skylift4=sh(SK/'certificate.json'))
    for k,v in cert('skylift4')['parents'].items():
        need(k not in parents or parents[k]==v,k)
        parents[k]=v
    need(all(sh(P/k/'certificate.json')==v for k,v in parents.items()),'references')
    for k in ('lamina','skylift4'):
        need(all(sh(P/k/f)==v for f,v in cert(k)['files'].items()),'untouched '+k)
    return parents
def linesG():
    return [
      checklines('Level','else if (FrozenOrPaused)','FrozenUpdate','PauseUpdate',
          'else if (!Transitioning)','if (RetryPlayerCorpse == null)','base.Update();',
          'TransitionUpdate','transition.Update();'),
      checklines('../Monocle/Scene','public virtual void Update()','Entities.Update();'),
      checklines('../Monocle/EntityList','internal void Update()','entity.Active','entity.Update();'),
      checklines('../Monocle/Coroutine','if (waitTimer > 0f)','waitTimer -=','enumerator.MoveNext()',
          'waitTimer = (float)enumerator.Current;'),
      checklines('ZipMover','private IEnumerator Sequence()','if (!HasPlayerRider())',
          'yield return 0.1f;','float at = 0f;','yield return null;',
          'at = Calc.Approach(at, 1f, 2f * Engine.DeltaTime);','Ease.SineIn(at)',
          'Vector2.Lerp(start, target, percent)','MoveTo(vector);','yield return 0.5f;','yield return null;'),
      checklines('Platform','public override void Update()','base.Update();','LiftSpeed = Vector2.Zero;',
          'LiftSpeed.X = moveH / Engine.DeltaTime;', 'movementCounter.X += moveH;',
          'Math.Round(movementCounter.X)','MoveHExact(num);','LiftSpeed.Y = moveV / Engine.DeltaTime;',
          'movementCounter.Y += moveV;','Math.Round(movementCounter.Y)','MoveVExact(num);',
          'MoveH(x - ExactPosition.X);','MoveV(y - ExactPosition.Y);','MoveToX(position.X);','MoveToY(position.Y);'),
      checklines('Actor','LiftSpeedGraceTime = 0.16f;', 'lastLiftSpeed = value;', 'liftSpeedTimer = LiftSpeedGraceTime;',
          'public virtual bool IsRiding(Solid solid)', 'Position + Vector2.UnitY','LiftSpeed = Vector2.Zero;',
          'liftSpeedTimer -= Engine.DeltaTime;','lastLiftSpeed = Vector2.Zero;'),
      checklines('Solid','HasPlayerRider()', 'public override void MoveHExact','GetRiders();',
          'Math.Sign(player.Speed.X)', '!riders.Contains(player)','player.MoveV(1f);','X += move;',
          'entity.MoveHExact(moveH, entity.SquishCallback, this);','entity.LiftSpeed = LiftSpeed;',
          'entity.MoveHExact(move);','entity.LiftSpeed = LiftSpeed;', 'public override void MoveVExact','GetRiders();',
          'Y += move;', 'entity.MoveVExact(moveV, entity.SquishCallback, this);','entity.LiftSpeed = LiftSpeed;',
          'entity.MoveVExact(move);','entity.LiftSpeed = LiftSpeed;'),
      checklines('Player','private Vector2 LiftBoost','climbTriggerDir = 0;','else if (Speed.Y >= 0f)',
          'wallBoostTimer -= Engine.DeltaTime;', 'moveX == wallBoostDir','jumpGraceTimer = 0.1f;',
          'dashRefillCooldownTimer -=','if (forceMoveXTimer > 0f)','moveX = forceMoveX;',
          'climbHopSolid = null;', 'climbHopSolid.Position - climbHopSolidPosition;','MoveHExact((int)vector.X);',
          'MoveVExact((int)vector.Y);','Facing = facings;', 'if (wallSpeedRetentionTimer > 0f)',
          'wallSpeedRetentionTimer -= Engine.DeltaTime;', 'if (hopWaitX != 0)','base.Update();',
          'MoveV(-40f * Engine.DeltaTime);','DashDir.Y == 0f','MoveVExact(3);',
          'MoveH(Speed.X * Engine.DeltaTime','MoveV(Speed.Y * Engine.DeltaTime','level.EnforceBounds(this)'),
      checklines('Player','OnTransition()', 'jumpGraceTimer = 0f;', 'TransitionTo(', 'ZeroRemainderX();','ZeroRemainderY();',
          'public void BeforeUpTransition()', 'Speed.X = 0f;', 'varJumpSpeed = (Speed.Y = -105f);',
          'AutoJump = true;', 'varJumpTimer = 0.2f;', 'dashCooldownTimer = 0.2f;',
          'public void Jump(', 'Speed += LiftBoost;', 'varJumpSpeed = Speed.Y;', 'private void SuperJump()',
          'Speed += LiftBoost;', 'Speed.X *= 1.25f;','Speed.Y *= 0.5f;', 'varJumpSpeed = Speed.Y;',
          'private void WallJump(', 'if (LiftSpeed == Vector2.Zero)','3f * -dir', 'LiftSpeed = solid.LiftSpeed;',
          'Speed += LiftBoost;', 'private void SuperWallJump(', 'Speed += LiftBoost;', 'private void ClimbJump()',
          'if (moveX == 0)','wallBoostTimer = 0.2f;'),
      checklines('Player','public override bool IsRiding(Solid solid)','StateMachine.State == 1',
          'climbTriggerDir != 0', 'base.IsRiding(solid)','wallSpeedRetentionTimer = 0.06f;',
          'private void OnCollideV', 'DashAttacking && Math.Abs(Speed.X) < 0.01f','num3 = 5;',
          'if (Speed.X <= 0.01f)', 'if (Speed.X >= -0.01f)', 'private int NormalUpdate()',
          'Speed.Y = LiftBoost.Y;','Speed += LiftBoost;','400f * num2 * Engine.DeltaTime',
          'ClimbTrigger(wallSlideDir);','if (jumpGraceTimer > 0f)', 'WallJumpCheck(1)', 'ClimbJump();',
          'private void ClimbBegin()', 'Speed.X = 0f;', 'climbNoMoveTimer = 0.1f;', 'wallBoostTimer = 0f;',
          'private int ClimbUpdate()', 'Speed += LiftBoost;', 'Speed += LiftBoost;', 'if (climbNoMoveTimer <= 0f)',
          'else if (SlipCheck())','ClimbHop();', 'Speed += LiftBoost;', 'private void ClimbHop()',
          'climbHopSolid = CollideFirst<Solid>', 'Speed.Y = Math.Min(Speed.Y, -120f);',
          'forceMoveX = 0;', 'forceMoveXTimer = 0.2f;', 'private bool SlipCheck(', 'TopLeft - Vector2.UnitX',
          'TopRight + Vector2.UnitY', 'vector + Vector2.UnitY * (-4f + addY)')]
def transitG():
    src=wakeG('base').split('// Read a deterministic stream')[0]+fileG('gtransport.cc')
    with tempfile.TemporaryDirectory(dir=GT)as d:
        run=chan.hall.compile(Path(d),src)
        try:v=wsl(run)
        except subprocess.CalledProcessError as x:
            p=GT/('geometry-'+str(time.time_ns())+'.log')
            p.write_text(x.stderr+'\n'+x.stdout,encoding='utf8');print(p,x.stderr[:180]);raise
    a=list(map(int,v.split()))
    need(len(a)==4 and a[1]>a[0]>50000 and a[2]>0 and a[3]>0,'transport')
    return dict(source=bytesL(src),trials=a)
if __name__=='__main__':
    print(len(referenceG()),len(linesG()),transitG())

def shapeG(tab):
    import runpy
    old=runpy.run_path(str(SK/'geometry.py'))['proofs']()
    need(old['grid']==bytesL(crane.desk()),'legacy')
    need(all(f not in (KB/file).read_text(encoding='utf-8-sig') for file in ('JumpthruPlatform.cs','Wire.cs','ZipMover.cs')
         for f in ['LedgeBlocker','ClimbBlocker','WindMover']),'no custom block')
    r=city['4']
    need(r['spawns']==[[776,-392]]and not r['triggers'],'ordinary')
    need(all(0<=b[0]-a[0]<=4 and 0<=a[1]-b[1]<=1 and a[2]<=b[2]and a[3]<=b[3] for a,b in zip(tab,tab[1:])),
         'enlarge by later phases only')
    need(tab[:3]==[[112,80,0,0],[112,80,7,1],[112,80,18,3]],'first change')
    for h in (6,11):
        for g in range(377,392):
            need(all(atW(x,g,h)==(764<=x<=788)for x in range(759,794)),'six')
        need(all(atW(x,g,h)for x in range(842,951) for g in range(442,482)),'no squish')
    # Check all columns that can acquire an extra side/roof. A free drop
    # target in the new configuration never requires sweeping through rock.
    hoppers=corner=walls=0
    for i,(mx,y0,*_)in enumerate(tab):
        def wall(x,y,h):return not atW(x+736,552-y,h)or(mx-4<x<mx+28 and y0<y<y0+16+h)
        for h in (6,11):
            for x in range(mx-10,mx+35):
                for y in range(y0-5,y0+31):
                    if wall(x,y,h):continue
                    walls+=1
                    need(wall(x,y+1,h)==wall(x,y+1,6),'floor')
                    if not wall(x,y+1,h):continue
                    need(not wall(x,y,11),'squeeze')
                    for d in (1,-1):
                        for n in range(1,5):
                            if wall(x+n*d,y+1,h):continue
                            need(all(not wall(x+p*d,y,h)for p in range(1,n+1)),'drop')
                            corner+=1
        for x in [mx-4,mx+28]:
            for y in range(y0+9,y0+27):
                need(any(y0<=y-h<y0+16 for h in [7,11]) and 99<x<219,'lip geometry')
                hoppers+=1
    return dict(old=old,grid=bytesL(optics.world(4)),walls=walls,drop=corner,lips=hoppers)
def calendarG():
    f=np.float32;dt=f(.0166667)
    def updates(n):
        v=f(n);q=0
        while v>0:
            v=f(v-dt);q+=1
            need(q<100,'timer')
        return q
    wait=[updates(x)for x in [.06,.1,.16,.2,.5]]
    need(wait==[4,6,10,12,30],'clocks')
    cycles=0
    for t0 in range(39,63):
        for t in range(t0+1,75):
            for start in (0,1):
                for last in (0,1):
                    i=max(0,min(30,t-last-(t0-6+start)-7))
                    need(min(30,max(0,t-t0-3))<=i<=min(30,t-t0-1) and
                        t-last-(t0-6+start)<7+30+30+1,'dates')
                    for prev in (0,1):
                        j=max(0,min(30,t-1-prev-(t0-6+start)-7))
                        need(j<=i<=j+2,'increment')
                        cycles+=1
    return dict(dt=float(dt),wait=wait,rows=cycles)
def shallowG():
    need(6*15.001<105 and 11*(3+1+2.001)+1<69,'before first activation')
    cut=shaftG()
    return dict(shaft=cut,rounds=roundingL(),rise=heightL()[2][-1])

def numericG(tab):
    from fractions import Fraction as Q
    z=P/'gateway'/'zipaudit.ps1'
    need(sh(z)=='bcef8848019259ed77f07a9f3dd2ce5c5c2fc49e45d74b59199e6dc95bde2f74','unit tests')
    c=checklines('../Monocle/Ease','Easer SineIn =','(float)Math.Cos((float)Math.PI / 2f * t) + 1f')
    vals=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(z)],
           capture_output=True,text=True,check=True,timeout=20).stdout)
    rows=[r for r in vals if r['s']==2.0]
    f=lambda k:float(np.float32(k))
    at=0;step=f(.0166667)
    margin=1;spare=1
    # Compare the .NET transcripts with a rational enclosure independent
    # of .NET. Room for alternate cos implementations, Lerp and exact pos.
    pad=Q(1,1024)
    need(72*Q(1,2**17)+6*Q(1,16384)+4*Q(1,2**21)<pad,'numeric room')
    for i,(a,(x,y,vx,u))in enumerate(zip(rows,tab,strict=True)):
        need(a['t']==at and a['a']==f(f(math.pi/2)*at)and (i==30)==(at==1),'phase')
        p=Q(a['a']);e=Q(a['e'])
        bands=[(-1)**k*p**(2*k)/math.factorial(2*k) for k in range(10)]
        need(1-sum(bands[:9])-Q(1,2**18)<=e<=1-sum(bands)+Q(1,2**18),'cosine')
        for dest,origin,d,fee in [(x+736,848,72,vx),(552-y,472,8,u)]:
            clear=Q(1,2)-abs(dest-origin-d*e)
            need(clear>pad,'integer phase')
            margin=min(margin,clear)
            if i:
                amt=(e-Q(rows[i-1]['e']))*d
                s=fee-(amt+2*pad)/Q(step)-Q(1,2**14)
                need(s>Q(1,20) and amt>2*pad,'speed')
                spare=min(spare,s)
        at=min(1.,f(at+f(2*step)))
    return dict(angles=bytesL(json.dumps(rows)),path=sh(z),ease=c,shift=str(pad),clearance=float(margin),slack=float(spare))
~~~~~~

<a id="src-gfeed-py"></a>
## gfeed.py

[回到本节](README.md)

~~~~~~python
from gmanifest import *
def plainG(data):
    z=data[data['y']<=5]
    a=data[data['y']>5]
    need(np.all(a['band']&7==6),'six days')
    return dict(records=len(data),hits=dict(sorted(collections.Counter(z['t'].tolist()).items())),
        supplied=dict(sorted(collections.Counter(a['t'].tolist()).items())),
        pending=len(a[a['band']&16>0]),loaded=len(a[a['c']>0]))
def feedG(k,write=False,live=True):
    fn,u=selectG(k);a=inspectG(k)
    p=GT/(k+'.gate')
    dest=GA/(k+'.feed.json')
    y=plainG(readG(k))
    need(len(readG(k))==a['counts'][-1] and p.stat().st_size==64*y['records'],'size')
    if live:
        with tempfile.TemporaryDirectory(dir=GT)as d:
            t=Path(d);z=t/'second'
            result=pilotG(u,fn,'verify',patch=lambda s:writeG(s,z))
            need(result==ledgeG(k,True).read_text(encoding='utf8'),'trace')
            cmp=chan.hall.compile(t,fileG('gsort.cc'))
            r=wsl(cmp,p,z,timeout=91).strip()
            need(r=='same '+str(y['records']),'sorted')
            keep(dest,dict(tape=digestL(p),review=digestL(z),test=r,report=y),write)
    x=read(dest)
    need(x['report']==json.loads(json.dumps(y))and x['tape']==digestL(p),'master')
    return x
if __name__=='__main__':
    for word in sys.argv[1:]:
        print(feedG(word.lstrip('+'),word.startswith('+'))['test'])
~~~~~~

<a id="src-gfocus-py"></a>
## gfocus.py

[回到本节](README.md)

~~~~~~python
"""Identify the cost of the static (or before-T+6) branch exactly once.
Do not filter any other branch by the resulting narrow masks."""
from gstep import *
def followG(n,rule='pipe',kind='31',variant='0',lo='1',hi='80',grain='0',enh='0'):
    v,m,s,g=(stepG if int(variant)&1 else modelG)(n,rule,kind)
    s=chan.inject(s,'if(day+debit<=stopAt){','if(day+debit<0){') if not int(variant)&2 else s
    if int(lo):
        s=finerL(s,int(lo),int(hi),int(grain))
    if int(enh)&1:
        s=chan.inject(s,'    if(day<=6)key|=', '    key=(key&~(K(1)<<48))|(K(a.refund==12)<<48);\n    if(day<=6)key|=')
        s=chan.inject(s,'if(b.refund){','if(b.refund&&(day==1||b.refund!=12)){')
    return v,m,s,g
if __name__=='__main__':
    for v in sys.argv[1:]:
        if v.startswith('+'):emitG(v[1:],followG)
        else:attemptG(v,followG)
~~~~~~

<a id="src-ginspect-py"></a>
## ginspect.py

[回到本节](README.md)

~~~~~~python
"""Verify six straight-shaft layers by rechecking every transition with
a different loop and movement bound. No next state may be unexplained."""
from gshaft import load0,flatten,expand
from gbase import collections, need, json, bytesL
B=10**10
def receipts(w,near=3):
    q=sorted(load0(w,near))
    yield q
    for _ in range(6):
        q=flatten((y for v in q for y in expand(v,w)),3600)
        yield q
def controlsG(x,v1,v2,refund,width):
    def delta(s,d,j):
        if abs(s)>=B:return s
        dest=5400*d
        u=260 if d and d*s>5400 else 650
        return min(max(dest,s-u+j),s+u+j)
    for d in (1,0,-1):
        l=delta(v1,d,-1);h=delta(v2,d,1)
        yield l,h,refund+int(d==refund)*refund
    for side,dist in ((1,width-x),(-1,x)):
        if dist>2:continue
        yield -7800*side,-7800*side,0
        yield delta(v1,0,-1),delta(v2,0,1),-side
        lo=delta(v1,side,-1);hi=delta(v2,side,1)
        yield max(-B,lo+2400*side-1)if lo!=-B else -B,min(B,hi+2400*side+1)if hi!=B else B,0
def auditS(first,nexts,width,idx):
    # Weighted by number of actual address probes, not the source proposals.
    old=collections.defaultdict(list)
    for row in nexts:
        old[row[:5]].append(row[5:])
    def enclosed(x,r,h,d,n,l,u,p,f,v):
        for z,t,a,b,e in old[(x,r,h,d,n)]:
            if z<=l and t>=u and a<=p and b>=f and v<=e:return True
        raise ValueError(('shaft omission',idx,x,r,h,d,n,l,u,p,f,v))
    n=0
    for x,r,h,d,life,l,u,a,b,e in reversed(first):
        need((d!=0)==(life>0) and 0<=life<=4 and -1800<=a<=b<=1800 and l<=u
             and (not life or e>=0),'entry')
        choices=[]
        if abs(r)==2:choices.extend([(l,u,0),(3900*r,3900*r,0)])
        else:choices.append((l,u,r))
        for low,high,left in choices:
            # Bypass negative wall balances on the opposing half even
            # when there is no representable smallest negative speed.
            cases=[]
            if not life:cases.append((low,high,0,0,0))
            else:
                if d>0 and low<0:cases.append((low,min(0,high),0,0,0))
                if d<0 and high>0:cases.append((max(0,low),high,0,0,0))
                if (high>=0 if d==1 else low<=0):
                    if (x==0 if d==-1 else x==width):
                        i=max(0,low)if d>0 else low
                        j=min(0,high)if d<0 else high
                        cases.append((i,j,0 if life==1 else d,life-1,0 if life==1 else e))
                    else:cases.append((-e if d==-1 else 0,e if d==1 else 0,0,0,0))
            for i,j,side,clock,value in cases:
                possible=[]
                if h==0:possible.append((i,j,0))
                elif min(h*i,h*j)<0:
                    if h<0:possible.append((max(0,i),j,0))
                    else:possible.append((i,min(0,j),0))
                if h and max(h*i,h*j)>=0:
                    if (x==width if h==1 else x==0):
                        possible.append((max(i,0) if h==1 else i,min(j,0)if h<0 else j,h))
                    else:possible.append((6000*h,6000*h,0))
                for i0,j0,hop in possible:
                    for lo,hi,token in controlsG(x,i0,j0,left,width):
                        # Strict errors < 5: integer feasibility via open ends.
                        if lo<0 and a+lo-5 < -x*3600-1800:
                            n+=enclosed(0,token,hop,side or -1,clock or 4,0,0,0,0,value if side else -lo)
                        if hi>0 and b+hi+5 > (width-x)*3600+1800:
                            n+=enclosed(width,token,hop,side or 1,clock or 4,0,0,0,0,value if side else hi)
                        for destination in range(width,-1,-1):
                            center=(destination-x)*3600
                            if a+lo-5>=center+1800 or b+hi+5<=center-1800:continue
                            n+=enclosed(destination,token,hop,side,clock,max(lo,center-b-1805),min(hi,center-a+1805),
                                       max(a+lo-center-5,-1800),min(b+hi-center+5,1800),value)
    return n
def shaftG(width=24):
    q=list(receipts(width))
    label=[]
    need(len(q[0])==15*(width+1+32),'roots')
    for k,z in enumerate(q):
        n=auditS(q[k-1],z,width,k)if k else 0
        label.append([len(z),n,bytesL(json.dumps(z)),max(j[6]for j in z),max(j[9]for j in z)])
    for x,r,h,d,a,l,u,p,f,e in q[6]:
        need(-9942<=l<=u<=9942 and e<=12084 and
            (x==0 or l>=-7800)and(x==width or u<=7800)and
            (d==0 or x in ((width,width-2)if d==1 else(0,2))),'final shaft cut')
    return label
if __name__=='__main__':print([v[:2]+v[3:]for v in shaftG()])
~~~~~~

<a id="src-glease-py"></a>
## glease.py

[回到本节](README.md)

~~~~~~python
"""Lift is attached to the supplying phase. A previous jump's velocity
does not rise because a zip that is no longer in contact accelerated."""
from glock import *
def widerG(s):
    s=mx.overlay(s,[
       ('kick,extra,i1,i2;','kick,extra,i1,i2;\n    uint8_t source,lease,ext[14];'),
       ('struct Triple{__m128i a,b,c;};','struct Triple{__m128i a,b,c,d;};'),
       ('_mm_max_epu8(v.c,w.c)});','_mm_max_epu8(v.c,w.c),_mm_max_epu8(v.d,w.d)});'),
       ('sizeof(Sky)==48','sizeof(Sky)==64'),
       ('sizeof(Spot)==64','sizeof(Spot)==80'),
       ('struct EntryG {int t,x,y,q;Sky a;};', '''struct EntryG {int t,x,y,q;array<unsigned char,48> a;
    Sky packet()const{
        array<uint8_t,64> v{};copy(a.begin(),a.end(),v.begin());
        return bit_cast<Sky>(v);
    }
};'''),
       ('Sky w=p.a;', 'Sky w=p.packet();')])
    return s.replace('array<uint64_t,6>','array<uint64_t,8>')
def fixLease(s):
    s=mx.overlay(s,[
       ('a.i2?trip[motor].vx*XS:0;', 'a.i2?trip[a.source].vx*XS:0;'),
       ('a.i2?trip[motor].up*YS:0;', 'a.i2?trip[a.source].up*YS:0;'),
       ('void impulse(Sky&a,bool hyper=false){','''void warmed(Sky&a,int id){
    if(id){a.source=id;a.i2=11;}
}
void impulse(Sky&a,bool hyper=false,bool jump=true){
    if(jump)a.lease=a.i2?a.source:0;'''),
       ('(n==3150?30:60)*trip[motor].up)', '(n==3150?30:60)*trip[p.lease].up)'),
       ('Sky c=b;c.u=max(int(b.u),', 'Sky c=b;c.lease=p.lease;c.u=max(int(b.u),'),
       ('impulse(leave);','impulse(leave,false,false);'),
       ('void nojump(){jump=half=high=0;}', 'void nojump(){jump=half=high=lease=0;}'),
       ('if(motor>0&&x>=p.x-7&&x<=p.x+31&&y>=p.y&&y<p.y+27)a.i2=11;',
        'if(motor>0&&x>=p.x-7&&x<=p.x+31&&y>=p.y&&y<p.y+27)warmed(a,motor);'),
       ('Sky a=b;a.i2=11;', 'Sky a=b;warmed(a,motor);'),
       ('b.i2=dec(b.i2);','b.i2=dec(b.i2);if(!b.i2)b.source=0;'),
       ("<<int(a.i2)<<'\\n';","<<int(a.i2)<<' '<<int(a.source)<<' '<<int(a.lease)<<'\\n';")])
    # ClimbJump, including its neutral and reverse cases, does not
    # implement entrance to a new carrier. The ordinary WallJump does.
    s=mx.overlay(s,[
        ('    allowLift(x,y,b);\n',''),
        ('        after(x,y,a,0,true);', '        allowLift(x,y,a);after(x,y,a,0,true);'),
        ('z.vx(sign*130*XS);z.tall();after(x,y,z,0);', 'z.vx(sign*130*XS);z.tall();allowLift(x,y,z);after(x,y,z,0);'),
        ('Sky z=active;z.tall();z.vx(sign*130*XS);', 'Sky z=active;z.tall();z.vx(sign*130*XS);allowLift(x,y,z);')])
    return s
def earnedG(rule='base',features=1):
    s=fixLease(widerG(motorG(rule)))
    if features&1:
        s=subG(s,'void bank(int x,int y,int q,Sky b,int old){','// Read a deterministic stream',fileG('gmove.cc')+'\n')
    return s
if __name__=='__main__':
    for z in sys.argv[1:]:goG(z,maker=earnedG)
~~~~~~

<a id="src-glide-cc"></a>
## glide.cc

[回到本节](README.md)

~~~~~~cpp
// Rows of the independently verified reverse-height screen.
int reachG[49][31][13][144];
bool possibleG(int left,int f,int q,const Sky& a){
    if(left>48)return true;
    int k=q<=C?11:q==F?0:a.clk;
    if(q==B||q==U)k+=12;
    if(q<=C&&!a.attack&&!a.high&&a.u<=131*YS)k=23;
    int code=6*k+3*a.charged+(a.d>=0?2:1);
    req(code<144&&a.kick<=12&&motor<31,"indices");
    int h=max(409000,1000*(552-f)+(max(0,2*int(a.ay)-Q)*1000+Q-1)/Q);
    return h>=reachG[left][motor][a.kick][code];
}
int gauge[10];
void census(int key,int x){gauge[key]=max(gauge[key],x);}
void settle(int x,int y,int q,Sky a){
    if(y>=196||(y>180&&x<exitWest))return;
    if(x<4||x>316||y<0){cerr<<"at "<<x<<" "<<y<<endl;req(false,"margin");}
    if(min(y,zone)>EV+17+4*(stopAt-day))return;
    Meta&m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    if((x>=66&&x<=75&&y>=99&&y<=133)||
       (x>=218&&x<=227&&y>=35&&y<=69)){
        if(a.l<=0)return;
        a.r=cl(a.r,0);
    }
    if(x>=13&&x<=22&&y>=115&&y<=149){
        if(a.r<=0)return;
        a.l=cl(a.l,0);
    }
    K key=address(x,y,q,a,0);
    if(y<=EV){
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        trans[3]++;
        return;
    }
    if(!possibleG(stopAt-day,y,q,a)){trans[4]++;return;}
    if(y<=72)census(0,x);
    if(y<=61)census(1,x);
    if(y<=40)census(2,x);
    if(x>=172)census(3,196-y);
    if(x>=150)census(4,196-y);
    if(x>=109)census(5,196-y);
    if(x>=140&&a.charged)census(6,196-y);
    if(x>=172&&a.charged)census(7,196-y);
    if(a.charged||m.floor)census(8,x);
    census(9,int(a.r));
    trans[2]++;
    dst->put(key,a,parent);
}
void emit(int x,int y,int q,Sky a){settle(x,y,q,a);}
~~~~~~

<a id="src-glock-py"></a>
## glock.py

[回到本节](README.md)

~~~~~~python
"""Auxiliary phase-aware geometry. Preserve Climb age and don't force a
ride merely because a previous state may have been following."""
from gdyn import *
def lockG(s):
    c=chan.inject
    s=mx.overlay(s,[
        ('return key;','if(q==C)key=(key&~(K(7)<<59))|(K(a.kick>>4)<<59);\n    return key;'),
        ('K(bool(a.kick))<<38','K(bool(a.kick&15))<<38'),
        ('code<144&&a.kick<=12','code<144&&(a.kick&15)<=12'),
        ('[motor][a.kick][code]','[motor][a.kick&15][code]'),
        ('    if(!b.kick)dx=up=0;\n    b.kick=dec(b.kick);', '''    if(!(b.kick&15))dx=up=0;
    if(b.kick&15)--b.kick;'''),
        ('w.kick=(w.kick&16)?12:0;', 'w.kick=((w.kick&16)?12:0)|(p.q==C?(w.kick>>5)<<4:0);'),
        ('void prepare(int x,int f,int q,Sky a){','void prepare(int x,int f,int q,Sky a){\n    if(q!=C)a.kick&=15;'),
        ('                prepare(pos,y-i,C,w);','                w.kick=(w.kick&15)|16;\n                prepare(pos,y-i,C,w);'),
        ('    s.u=45*YS+2;s.d=80*YS+1;',
            '''    unsigned age=s.kick>>4;
    bool locked=age&&age<=5;
    s.kick=(s.kick&15)|((age?min(age+1,6u):0u)<<4);
    s.u=locked?0:45*YS+2;s.d=80*YS+1;'''),
        ('    if(atCar(x-1,y,1)||atCar(x+1,y,1))s.kick=12;', '''    if(locked)return;
    auto p=trip[motor];
    if(atCar(x-1,y,1)||atCar(x+1,y,1)){
        // To actually latch this car, the vertical lip checks cannot be
        // backed by its body on the attached side.
        if(y<=p.y+8)s.kick=12;
    }''')])
    return s
def motorG(rule,kind=1):
    s=dynG(rule)
    if kind&1:s=lockG(s)
    return s
if __name__=='__main__':
    for z in sys.argv[1:]:goG(z,maker=motorG)
~~~~~~

<a id="src-gmanifest-py"></a>
## gmanifest.py

[回到本节](README.md)

~~~~~~python
"""Causal chain. Experimental receipts outside this list are not proofs."""
from gentry import *
from gwake import *
from ginspect import shaftG
from lread import pulseL,qL
staticG=[
  (modelG,'forge4b:80_wake_3:1:'),
  (modelG,'lit4b:80_jamb_31:1:forge4b'),
  (modelG,'trunk4b:80_pipe_31:2:lit4b'),
  (modelG,'grain4b:76_pipe_31:2:trunk4b'),
  (stepG,'rise4b:76_gable_31:2:grain4b'),
  (followG,'stow4b:76_gable_31_1_56_74_2_1:2:rise4b'),
  (pathG,'peak4b:76_gable_31_1_49_75_2_1:2:stow4b'),
  (pathG,'peakTop4b:76_gable_31_1_36_55_4_1:2:peak4b'),
  (pathG,'flat4:75_gable_31_1_0_0_0_1:2:peakTop4b'),
]
def selectG(label):
    return next((f,z)for f,z in staticG if z.split(':')[0]==label)
def readLayersG(k):
    with gridG(k).open('rb') as f:
        while t:=f.read(4):
            count,=struct.unpack('<I',t)
            rows=np.fromfile(f,dtype=pulseL,count=count)
            need(len(rows)==count and count<1<<25,'claims')
            yield rows
def inspectG(label):
    fn,arg=selectG(label)
    k,n,m,prod,g,root,atlas=keysG(arg,fn)
    rev=keysG(arg,fn,True)[3]
    need(not root and m==320 and label==k,'config')
    raw,x=samplesL(ledgeG(k));v,y=samplesL(ledgeG(k,True))
    sig=re.fullmatch(r'Cleared (\d+) red (\d+) tainted (\d+) support (\d+) terminal (\d+)',v[-1])
    need(sig and len(v)==n+1 and len(y)==n and len(x)<=n and x==y[:len(x)],'complete')
    need(all(z[0]==j and len(z)==23 and max(z[1:5])<2**24 and min(z[1:5])>=0
        and (z[1]==(75 if j==1 else y[j-2][4]))for j,z in enumerate(y,1))and
        all(not any(z[1:5])for z in y[len(x):]),'stages')
    reads=sum(z[1]for z in y)
    need(sum(y[-1][20:23])==(reads-75 if atlas else 0),'intersections')
    a,b,d,c,t=map(int,sig.groups())
    need(a>=b>=0 and 0<=d<=reads and a>=75+sum(sum(z[2:5])for z in y)+t,'clearance')
    days=[int(z.split()[1])for z in raw if z.startswith('Goal ')]
    dig=dict(producer=bytesL(prod),reviewer=bytesL(rev),board=bytesL(g),
             incoming=digestL(atlas)if atlas else None,release=sh(ledgeG(k)),receipt=sh(ledgeG(k,True)))
    plates=[]
    if k.endswith('b'):
        need(c>0 and t>0 and days and raw[-1].startswith('root ')and raw[-1].endswith(' 75'),'marked')
        dig['output']=digestL(gridG(k))
        for rows in readLayersG(k):
            plates.append(len(rows))
            if len(rows):
                w=rows['w']&0xffffff
                need(np.all(w[:-1]<=w[1:])and minD(rows['pose'])>0 and maxD(rows['pose'])<4 and
                    maxD(rows['hop'])<=1 and maxD(qL(rows))<=74,'shape')
        need(len(plates)==n and plates[-1]==0 and sum(plates)==c and gridG(k).stat().st_size==n*4+32*c,'totals')
    else:
        need(not any([b,d,c,t,days,gridG(k).exists()]) and raw[-1]=='excluded '+str(n),'fixed geometry')
    return dict(recipe=arg,maker=fn.__name__,anchors=dig,visits=reads,days=n,available=days,claims=plates,
           peak=max(max(z[1:5])for z in y),counts=[a,b,d,c,t])
def ledgerG():
    labels={}
    for fn,z in staticG:
        k,args,b,prev=z.split(':')
        obj=inspectG(k)
        if prev:
            need(labels[prev]['days']>=obj['days']and obj['anchors']['incoming']==labels[prev]['anchors']['output'],'antecedent')
        labels[k]=obj
    return labels
if __name__=='__main__':
    for k in sys.argv[1:]:
        if k.startswith('!'):
            fn,z=selectG(k[1:]);pilotG(z,fn,'verify');k=k[1:]
        print(k,inspectG(k)['counts'])
~~~~~~

<a id="src-gmeasure-py"></a>
## gmeasure.py

[回到本节](README.md)

~~~~~~python
"""Diagnostic export. Each entry in the file is a complete terminal box,
never a single guessed launch with independently sourced maxima."""
from grun import *
def writeG(s,path):
    fp=path.absolute().as_posix().replace('D:','MOUNT_ROOT')
    need(fp.startswith('MOUNT_ROOT/Games/') and not path.exists(),'fresh path')
    reps=[
       ('int gauge[10];', '''struct TokenG {int date,x,y,q; Sky a;};
static_assert(sizeof(TokenG)==64);
ofstream postG("'''+fp+'''",ios::binary);
void writeG(int x,int y,int q,Sky a){
    TokenG z{day,x,y,q,a};
    postG.write((char*)&z,sizeof(z));req(bool(postG),"output");
}
int gauge[10];'''),
       ('if(day+debit<=stopAt){', 'if(day+debit<=stopAt){\n            writeG(x,y,q,a);'),
       ('if(y<=EV){\n        terminal();', 'if(y<=EV){\n        writeG(x,y,q,a);terminal();')]
    if 'if(y<=EV){\n        return;' in s:reps.pop()
    return mx.overlay(s,reps)
grainG=np.dtype([(k,'<i4')for k in ('t','x','y','q')]+[(k,'<i2')for k in 'r l u d ax bx ay by wr er fr gr wl el fl gl'.split()]+[(k,'u1')for k in 'clk grace mark atk j h w refund hop floor c leg band extra crouch i2'.split()])
def readG(label):
    v=np.memmap(GT/(label+'.gate'),dtype=grainG,mode='r')
    return v
def emitG(a,fn=modelG):
    name=a.split(':')[0]
    r=pilotG(a,fn,patch=lambda s:writeG(s,GT/(name+'.gate')))
    need(len(readG(name))>0,'no tickets')
def briefG(label,coarse=1):
    a=readG(label)
    print(len(a),minD(a['t']),maxD(a['t']),np.sum(a['y']<=5))
    for t in sorted(set(a['t'])):
        if t%coarse:continue
        b=a[a['t']==t]
        def g(flag):
            s=b[flag]
            if not len(s):return '-'
            return str(552-minD(s['y']))+'/'+str(736+maxD(s['x']))
        print(t,len(b),g(b['t']>0),g(b['c']>0),g(b['q']==3),g(b['q']==4),g(b['w']>0),g(b['band']&16==16))
if __name__=='__main__':
    for k in sys.argv[1:]:
        if ':'in k:emitG(k)
        else:briefG(k)
~~~~~~

<a id="src-gmove-cc"></a>
## gmove.cc

[回到本节](README.md)

~~~~~~cpp
// All relevant directly transported poses fit inside the static clearance
// rectangle. No pushes into another solid and hence no Squish callback.
bool overlapsG(const Phase&z,int x,int y,int tall){
    return x>z.x-4&&x<z.x+28&&y>z.y&&y<z.y+16+(tall?11:6);
}
bool canRideG(const Phase&z,int x,int y,int tall){
    return (y==z.y&&x>z.x-4&&x<z.x+28)||
           ((x==z.x-4||x==z.x+28)&&y>z.y&&y<z.y+16+(tall?11:6));
}
template<class FN> void singleG(int id,int x,int y,int h,Sky b,const FN& give){
    Phase p=trip[id-1],v=trip[id];
    const int dx=v.x-p.x,up=p.y-v.y;
    if((!dx&&!up)||x<p.x-4||x>v.x+28||y<v.y||y>=p.y+16+(h?11:6)){
        give(x,y,b);return;
    }
    auto rise=[&](int a,int f,Sky c){
        if(!up){give(a,f,c);return;}
        if(overlapsG(v,a,f,h)){
            warmed(c,id);
            give(a,v.y,c);
        }else{
            give(a,f,c);
            Phase side=v;side.y=p.y;
            if(canRideG(side,a,f,h)){
                warmed(c,id);
                give(a,f-up,c);
            }
        }
    };
    if(!dx){rise(x,y,b);return;}
    Phase across=v;across.y=p.y;
    Phase adjusted=across;adjusted.y--;
    int extra=b.r>0&&overlapsG(adjusted,x,y,h)?2:0;
    auto c=b;
    if(extra)c.freeY();
    for(int n=0;n<=extra;n++){
        if(n&&overlapsG(p,x,y+n,h))break;
        int y1=y+n;
        if(overlapsG(across,x,y1,h)){
            Sky a=c;warmed(a,id);
            rise(v.x+28,y1,a);
        }else{
            rise(x,y1,c);
            if(!n&&canRideG(p,x,y,h)){
                Sky a=c;warmed(a,id);
                rise(x+dx,y,a);
            }
        }
    }
}
void bank(int x,int y,int q,Sky b,int old){
    b.i2=dec(b.i2);if(!b.i2)b.source=0;
    auto prev=trip[old];
    for(motor=old;motor<=min(old+2,phaseLimit);motor++){
        const auto z=trip[motor];
        int dx=z.x-prev.x,up=prev.y-z.y;
        auto final=[&](int px,int py,Sky a){
            groundedG(px,py,q,a,dx,up);
        };
        if((!dx&&!up)||x<prev.x-4||x>z.x+28||y<z.y||y>=prev.y+27){
            final(x,y,b);continue;
        }
        for(int h=0;h<2;h++)if(b.allows(h)){
            Sky w=b;w.choose(h);
            if(old+1==motor)singleG(motor,x,y,h,w,final);
            else singleG(old+1,x,y,h,w,[&](int x1,int y1,Sky a){
                singleG(motor,x1,y1,h,a,final);
            });
        }
    }
}
~~~~~~

<a id="src-gpilot-py"></a>
## gpilot.py

[回到本节](README.md)

~~~~~~python
from greal import *
def realG(write=False):
    obs,f=tripsG()
    s=wakeG('drive').split('int main(int argc')[0]+fileG('gpositive.cc')
    neg=chan.inject(s,'    int c=boostU(a);','    int c=0;')
    with tempfile.TemporaryDirectory(dir=GT)as d:
        p=Path(d);bank=p/'board';bank.write_text(optics.world(4),encoding='utf8')
        tape=p/'actual';tape.write_bytes(f.encode());out=[]
        for source in [s,neg]:
            try:
                run=chan.hall.compile(p,source)
                r=wsl(run,bank,tape)
                out.append([bytesL(source),0,r.strip()])
            except subprocess.CalledProcessError as err:
                out.append([bytesL(source),err.returncode,err.stderr.strip()])
        # C# lastLiftSpeed depends on whether the vertical component was
        # delivered at the integer step. It is not read from an edited state.
        if (not out[0][2].startswith('covered 93 ')or out[1][1]!=6):
            keep(GT/('positive-'+str(time.time_ns())+'.log'),out,True)
            print(str(out)[:562]);raise ValueError('actual')
    result=dict(**obs,probes=out)
    keep(GD/'actual.json',result,write)
    return out
if __name__=='__main__':print(realG('--write'in sys.argv))
~~~~~~

<a id="src-gpositive-cc"></a>
## gpositive.cc

[回到本节](README.md)

~~~~~~cpp
// Retain every pre-mover pose that could generate the recorded post-
// mover observation. The next update will run the carriage again from
// the unchanged pre-mover pose. No derived states are loaded by the game.
struct ObsG {
    int t,i,x,y,rx,ry;
    double vx,vy,bx,by;
    bool scan(ifstream&f){return bool(f>>t>>i>>x>>y>>rx>>ry>>vx>>vy>>bx>>by);}
    bool pass(int px,int py,const Sky&a)const{
        return x==px&&y==py&&a.charged&&a.r+.002>=vx&&a.l+.002>=-vx&&
            a.u+.002>=vy&&a.d+.002>=-vy&&
            a.ax>=1799+rx&&a.bx>=1799-rx&&a.ay>=1799+ry&&a.by>=1799-ry&&
            boostX(a)+.002>=bx&&boostU(a)+.002>=by;
    }
};
int main(int argc,char**argv){
    req(argc==3,"test arguments");
    for(motor=0;motor<=30;motor++){
        ifstream f(argv[1]);make_board(f);
    }
    ifstream f(argv[2]);ObsG old{};
    req(old.scan(f)&&old.t==61&&old.i==0,"entry");
    Tank a,b;src=&a;dst=&b;
    mode=0;motor=0;
    Sky w{};w.clk=12;w.charged=1;w.leg=1;w.grace=5;
    w.r=int(ceil(old.vx));w.l=-int(floor(old.vx));w.zeroY();
    w.ax=1801+old.rx;w.bx=1801-old.rx;
    src->put(address(old.x,old.y,N,w,0),w,0);
    int done=0;
    for(day=62;day<=92;day++){
        phaseLimit=phaseFloor=old.i;stopAt=day+60;
        drive();
        src->wipe();
        array<ObsG,3> want{};
        for(auto&v:want)req(v.scan(f)&&v.t==day,"tape");
        for(int j=0;j<3;j++){
            auto&v=want[j];int found=0;
            for(auto&s:dst->z)if(phase(s.id)==N){
                auto match=[&](int x,int y,Sky t){
                    if(v.pass(x,y,t)){
                        if(!j)src->put(s.id,s.a,0);
                        ++found;
                    }
                };
                if(v.i>old.i){
                    req(v.i==old.i+1,"one observation per motion");
                    for(int h:{0,1})if(s.a.allows(h)){
                        Sky c=s.a;c.choose(h);singleG(v.i,X(s.id),Y(s.id),h,c,match);
                    }
                }else match(X(s.id),Y(s.id),s.a);
            }
            if(!found){
                cerr<<"omitted "<<day<<' '<<j<<'\n';return 6;
            }
            ++done;
        }
        old=want[0];
    }
    string tail;req(!(f>>tail),"complete");
    cout<<"covered "<<done<<' '<<writes<<endl;
}
~~~~~~

<a id="src-gpush-cc"></a>
## gpush.cc

[回到本节](README.md)

~~~~~~cpp
// Trigger-dependent push. We over-allow all integer displacements between
// zero and the travel, preserving any possible heat until it times out.
void resolveG(int x,int y,int q,Sky b,bool grace){
    auto &t=at(x,y);
    if(t.in[0])return;
    if(t.in[1])b.leg=0;
    if(!b.leg&&!b.i1)return;
    allowLift(x,y,b);
    for(int s:{-1,1}){
        int16_t& val=s==1?b.r:b.l;
        int16_t *w=s==1?b.wr:b.wl;
        if(val<0){b.drop(s);continue;}
        if(w[0]&&!rock(x+s,y,!b.i1)){
            val=max(val,w[0]);
            int16_t& opp=s==1?b.l:b.r;
            opp=max<int>(0,opp);
        }
        if(t.can1[s==1]&&(b.leg||rock(x+s,y))){
            for(int k=0;k<3;k++)w[k]=w[k+1];
            w[3]=0;
        }else b.drop(s);
    }
    if(b.hop){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }
    graceNow=grace;
    if(dash(q)){
        int py=boardAt(x);
        if((q==F||q==R)&&y>py&&y<=py+6)inDash(x,py,b,q,grace);
        else inDash(x,y,b,q,grace);
    }else {
        if(q==N&&!b.ground&&b.i2&&b.d>=0)b.u=max<int>(b.u,boostU(b));
        normal(x,y,b,q,grace);
    }
}
void groundedG(int x,int y,int q,Sky b,int dx,int up){
    auto&t=at(x,y);
    if(t.in[0])return;
    if(t.in[1])b.leg=0;
    if(!b.i1&&!b.leg)return;
    if(b.refund)b.reverse(130*XS);
    b.refund=dec(b.refund);
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);
    if(!b.kick)dx=up=0;
    b.kick=dec(b.kick);
    for(int gr=0;gr<=1;gr++){
        Sky a=b;
        if(gr){
            if(!t.floor||a.d<0||t.poison)continue;
            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;
            if(b.clk>=6)a.charged=1;
        }else{
            if(t.floor&&a.u<=0)continue;
            a.ground=0;a.grace=dec(b.grace);
        }
        bool grace=gr||b.grace;
        if(!dx&&!up){resolveG(x,y,q,a,grace);continue;}
        for(int h=0;h<=1;h++)if(a.allows(h)){
            Sky p=a;p.choose(h);
            int x1=x,y1=y;
            while(x1<x+dx&&!rock(x1+1,y,h))++x1;
            if(x1<x+dx)p.zeroX();
            while(y1>y-up&&!rock(x1,y1-1,h))--y1;
            if(y1>y-up)p.zeroY();
            resolveG(x1,y1,q,p,grace);
        }
        // Actual timer may already have expired.
        resolveG(x,y,q,a,grace);
    }
}
void bank(int x,int y,int q,Sky b,int old){
    auto p=trip[old];
    b.i2=dec(b.i2);
    for(motor=old;motor<=min(old+2,phaseLimit);motor++){
        auto r=trip[motor];
        int dx=r.x-p.x,up=p.y-r.y;
        bool near=x>=p.x-4&&x<=r.x+28&&y>=r.y&&y<p.y+27;
        if(!near||(!dx&&!up)){
            groundedG(x,y,q,b,dx,up);
            continue;
        }
        Sky a=b;a.i2=11;
        for(int X1=x;X1<=x+dx;X1++){
            // Only MoveV(1) in Solid.MoveHExact can move a non-rider
            // down; allow it once per mover update before this player.
            const int down1=dx&&b.r>0?2*(motor-old):0;
            for(int y1=y-up;y1<=y+down1;y1++){
                Sky v=a;
                if(dx)v.freeX();
                if(up||down1)v.freeY();
                groundedG(X1,y1,q,v,dx,up);
            }
        }
    }
}
~~~~~~

<a id="src-greal-py"></a>
## greal.py

[回到本节](README.md)

~~~~~~python
"""Real-player differential trials from the original chapter start, not a
claim that an arbitrary kinetic token is physically reachable."""
from gdual import *
def tripsG():
    head=g.join(g.ROW[:3],enter_after_last=True)
    base=g.sim.expand(g.ROW[3])[:48]+['L']*20+['']*41
    inputs=[head+g.ROW[3],head+g.sim.compress(base)]
    labels=[]
    for t in range(61,93):
        for side in ([''] if t==61 else ['','R,J','L,J']):
            q=base[:t+6] if not side else base[:t+5]+[side]
            labels.append((t,side));inputs.append(head+g.sim.compress(q))
    allruns=g.runs([dict(inputs=v,stop_on_room=False,player=True,track=['ZipMover'],time=True)for v in inputs])
    normal,idle=allruns[:2]
    n=sum(int(k.split(',')[0])for k in head)
    need(all(z['frames'][:n]==normal['frames'][:n] and z['times'][:n]==normal['times'][:n] for z in allruns),'same real start')
    need(normal['times'][n-1]==407*170000 and normal['times'][-1]==489*170000,'standard')
    def hits(z):return {w[0]:w[1:] for nm,i in z['tracked'].items()if '@4#2' in nm for w in i}
    need(all(p==[848,-472]for p in hits(normal).values()) and any(x[1:]==['room','3b'] for x in normal['events']),'static')
    s=hits(idle)
    need(min(t//170000-407 for t,(f,x,y,*_)in zip(idle['times'],idle['frames'])if
         s.get(f)==[848,-472] and round(y)==-472 and 845<=round(x)<=875)==55,'platform')
    info=[];item=[];curves=curveG()
    for (t,d),z in zip(labels,allruns[2:],strict=True):
        f,x,y,v,u,q,c,o=z['frames'][-1];p=z['player']
        pos=hits(z)[f]
        motor=max(0,t-62)
        py=curves[motor]
        need(z['stop']=='done'and z['room']=='4'and z['times'][-1]==(407+t)*170000 and
           pos==[736+py[0],py[1]-552] and q=='Normal' and c==1,'tick '+str((t,d)))
        need(z['frames'][:-1]==idle['frames'][:len(z['frames'])-1] and
            z['times']==idle['times'][:len(z['times'])],'alternate last input only')
        ex,ey=p['Position']
        X,Y=p['lastLiftSpeed']
        need(0<=X<=py[2] and 0<=-Y<=py[3],'phase limits')
        if t==61:
            need([ex,ey,o]==[866,-472,1]and p['jumpGraceTimer']==0.1 and p['wallSpeedRetentionTimer']<=0 and
                p['dashCooldownTimer']<=0 and p['dashAttackTimer']<=0 and not p['varJumpTimer']
                and not p['wallBoostTimer'] and not p['hopWaitX'] and p['DashDir']==[0,0]and v>72,'root')
        info.append([t,d,f,ex,ey,x,y,v,u,o,pos,X,Y,p['liftSpeedTimer']])
        item.append([t,motor,ex-736,ey+552,round(3600*(x-ex)),round(3600*(ey-y)),
          v*6,-u*60,X*6,-Y*60])
    vals={(r[0],r[1]):r for r in info}
    need(vals[69,'R,J'][8]==-105 and -114<vals[70,'R,J'][8]<-113 and
         vals[92,''][10]==[920,-480]and -9<vals[69,''][12]<-8 and not vals[68,''][12],'lift pair')
    p=''.join(' '.join(map(str,b))+'\n'for b in item)
    return dict(title='ordinary platform and moving awards',source=sh(g.START),executable=sh(g.EXE),
        input=bytesL(json.dumps(inputs)),base=info[0],records=info[1:],data=bytesL(p)),p
if __name__=='__main__':
    result,inp=tripsG()
    print(result['base'],len(result['records']),result['data'])
~~~~~~

<a id="src-grun-py"></a>
## grun.py

[回到本节](README.md)

~~~~~~python
from gactor import *
def gridG(k):return GT/(k+'.dat')
def ledgeG(k,rev=False):return GT/(k+('.chk'if rev else'.out'))
def keysG(spec,fn=modelG,review=False):
    label,fields,band,prev=spec.split(':')
    n,m,s,g=fn(*fields.split('_'))
    src=sealG(s,review,int(band))
    root=parentG(prev[1:]) if prev.startswith('@')else None
    need(not root or n<=72,'old cost')
    atlas=gridG(prev) if prev and not root else None
    return label,n,m,src,g,root,atlas
def pilotG(spec,fn=modelG,do='setup',patch=None,cap=532):
    review=do in ('verify','reject')
    k,n,m,s,g,root,other=keysG(spec,fn,review)
    if patch:s=patch(s)
    aim=gridG(k)if k.endswith('b')else None
    path=ledgeG(k,review)
    if not review:need(not path.exists()and(not aim or not aim.exists()),'exists '+k)
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=GT)as d:
        t=Path(d);q=t/'ground';q.write_bytes(g.encode())
        try:
            run=chan.hall.compile(t,s)
            res=wsl('/usr/bin/prlimit','--as=13743895347','--',run,q,str(n),str(m),
              str(int(do=='trace' or k.endswith('h')and not review)),aim or '-',root or '-',other or '-',timeout=cap)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as x:
            j=GT/f'{k}-{time.time_ns()}.log';j.write_text(str(x)+'\n'+str(x.stderr)+'\n'+str(x.stdout),encoding='utf8')
            print(j.name,str(x.stderr)[:565],str(x.stdout)[-130:],flush=True)
            raise
    if path.exists():need(path.read_bytes()==res.encode(),'replayed '+k)
    else:path.write_bytes(res.encode())
    lines,a=samplesL(path)
    print(k,round(time.monotonic()-start,1),max(max(w[1:5])for w in a),round(sum(w[1] for w in a)/1e6,3),
       [int(w.split()[1])for w in lines if w.startswith('Goal ')][:4],
       lines[-1]if review else aim.stat().st_size if aim else lines[-1][:52],flush=True)
    return res
def attemptG(a,fn=modelG):
    w,*q=a.split('=')
    return pilotG(w,fn,*q)
if __name__=='__main__':
    for a in sys.argv[1:]:attemptG(a)
~~~~~~

<a id="src-gshadow-py"></a>
## gshadow.py

[回到本节](README.md)

~~~~~~python
"""Price each chamber twice: with a fixed actor and with the first
date at which the moving actor could alter a query. Let it run without
marking a change only where the fixed-actor shadow is proved sufficient."""
from gsync import *
def shadowG(rule,timing=2,variant=0):
    s=syncG(rule,timing)
    s=mx.overlay(s,[
       ('return key;', 'key|=K(a.ext[0])<<63;return key;'),
       ('if(y<=EV){\n        if(victory<0)', '''if(y<=EV){
        if(!a.ext[0]){unchangedHits++;return;}
        if(victory<0)'''),
       ('long long writes;', 'long long writes,unchangedHits;'),
       ('        auto final=[&](int px,int py,Sky a){','''        const bool unchanged= !motor ||
            (motor<=2&&y<=80) ||
            y<=z.y-9 ||
            (y<=z.y-4 && (q==N||q==C) && b.d<=-901) ||
            (y<z.y && (q==U||q==B));
        auto final=[&](int px,int py,Sky a){
            if(!unchanged||(b.kick&15))a.ext[0]=1;'''),
       ('<<hot<<\' \'<<writes<<endl;', '<<hot<<\' \'<<writes<<\' \'<<unchangedHits<<endl;'),
       ("<<int(a.lease)<<'\\n';","<<int(a.lease)<<' '<<int(a.ext[0])<<'\\n';")])
    return s
if __name__=='__main__':
    for z in sys.argv[1:]:goG(z,maker=shadowG)
~~~~~~

<a id="src-gshaft-py"></a>
## gshaft.py

[回到本节](README.md)

~~~~~~python
"""An independent small shaft controller, before the side wall opens.
Horizontal free credit and post-hit expiry matter; neither a climb policy
nor the precise incoming wall-speed magnitude is required."""
from gbase import *
from collections import defaultdict,Counter
Q=3600;I=10**10
def coin(f,v,side):
    if abs(v)==I:return v
    d=90*side*60
    rate=260 if side*v>5400 else 650
    if v<=d: return min(d,v+rate+f)
    return max(d,v-rate+f)
def uadd(n,x):return n if abs(n)==I else n+x
def load0(width,near=3,imp=None):
    for x in range(width+1):
        for r in (0,1,-1,2,-2):
            for h in (0,1,-1):
                for d in (0,1,-1):
                    if d and ((x if d==-1 else width-x)>near):continue
                    for a in (range(1,5)if d else[0]):
                        yield (x,r,h,d,a,0,0,0,0,(I if imp is None else imp*60)if d else 0)
def banks(v,w):
    x,r,h,d,a,l,u,p,f,e=v
    lo,up,nr=l,u,r
    wall=x==w if d==1 else x==0
    if not d:yield (nr,h,0,0,lo,up,0)
    if d:
        neg,hi=(lo,up)if d>0 else(-up,-lo)
        if neg<0:
            y,z=neg,min(hi,0)
            yield (nr,h,0,0,y if d>0 else -z,z if d>0 else -y,0)
        if hi>=0:
            if not wall:
                yield (nr,h,0,0,0 if d>0 else -e,e if d>0 else 0,0)
            else:
                y,z=max(0,neg),hi
                yield (nr,h,d if a>1 else 0,a-1,y if d>0 else -z,z if d>0 else -y,e if a>1 else 0)
def press(x,w,u):
    r,h,d,a,l,b,e=u
    if min(h*l,h*b)<0:yield r,0,d,a,l,b,e
    if not h or (x==w if h>0 else x==0):
        yield r,h,d,a,l,b,e
    elif max(h*l,h*b)>=0:yield r,0,d,a,6000*h,6000*h,e
def control(r,l,b,x,w):
    for m in (-1,0,1):
        p=coin(-1,l,m);q=coin(1,b,m)
        # The stored moveX used by the next refund check is this m.
        # -2/+2 are a possible refund at the following tick, no new timer.
        yield 2*r if r==m else r,p,q
        if m and (x if m<0 else w-x)<=2:
            yield 0,uadd(p,2400*m-1),uadd(q,2400*m+1)
        if not m:
            for g in (-1,1):
                if (x if g<0 else w-x)<=2:
                    yield -g,p,q
                    yield 0,-g*7800,-g*7800
def edges(v,w):
    x,r,h,d,a,l,b,p,f,e=v
    for j in banks(v,w):
        for nr,nh,nd,na,lo,up,amount in press(x,w,j):
            for r1,z,k in control(nr,lo,up,x,w):
                vmin=max(-w-2,(p+z-5+1800)//Q)
                vmax=min(w+2,(f+k+5+1800)//Q)
                if vmin < -x and z<0:
                    yield (0,r1,nh,nd or -1,na or 4,0,0,0,0,amount if nd else -z)
                if vmax > w-x and k>0:
                    yield (w,r1,nh,nd or 1,na or 4,0,0,0,0,amount if nd else k)
                for dx in range(max(vmin,-x),min(vmax,w-x)+1):
                    m=Q*dx
                    rlo=max(-1800,p+z-m-5);rhi=min(1800,f+k-m+5)
                    vlow=max(z,m-1800-f-5);vhi=min(k,m+1800-p+5)
                    if rhi>=rlo and vhi>=vlow:
                        yield (x+dx,r1,nh,nd,na,vlow,vhi,rlo,rhi,amount)
def expand(v,w):
    x,r,h,d,a,l,b,p,f,e=v
    if r in (-2,2):
        # Either take the still-live payment with the already chosen direction
        # before the wall check, or let it expire.
        for c in (0,r//2*7800):
            yield from edges((x,0,h,d,a,c if c else l,c if c else b,p,f,e),w)
    else:
        # No matching previous movement: keep only the unpaid branch.
        yield from edges(v,w)
def key(v,res):
    x,r,h,d,a,l,b,p,f,e=v
    return x,r,h,d,a,(l>0)-(b<0),l//900,b//900, p//res,f//res
def flatten(s,res):
    m={}
    for v in s:
        g=key(v,res)
        if g in m:
            p=m[g]
            m[g]=p[:5]+(min(v[5],p[5]),max(v[6],p[6]),min(v[7],p[7]),max(v[8],p[8]),max(v[9],p[9]))
        else:m[g]=v
    return sorted(m.values())
def top(v):
    return [max(k[6]for k in v),max([0]+[k[9] for k in v if k[3]>0])]
def showshaft(w,n=6,r=600):
    q=list(load0(w))
    for t in range(1,n+1):
        q=flatten((y for v in q for y in expand(v,w)),r)
        print(t,len(q),top(q),[top([v for v in q if v[0]==x])for x in range(w-4,w+1)],flush=True)
    return q
if __name__=='__main__':showshaft(*map(int,sys.argv[1:]))
~~~~~~

<a id="src-gsort-cc"></a>
## gsort.cc

[回到本节](README.md)

~~~~~~cpp
// Compare the entire multiset, not just a polynomial or a sorted hash.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
using Input=array<uint32_t,16>;
vector<Input> load(const char* name){
    ifstream f(name,ios::binary|ios::ate);
    auto n=long(f.tellg());
    if(n<=0||n%64||n>=2000000000)exit(4);
    vector<Input> v(n/64);
    f.seekg(0);if(!f.read((char*)v.data(),n))exit(5);
    if(f.peek()!=EOF)exit(6);
    for(size_t i=0;i<v.size();i++){
        if(i&&v[i-1][0]>v[i][0])exit(7);
        if(v[i][1]>=320||v[i][2]>=196||v[i][3]>9)exit(8);
    }
    sort(v.begin(),v.end());return v;
}
int main(int n,char **v){
    if(n!=3)return 1;
    auto p=load(v[1]),q=load(v[2]);
    if(p!=q)return 2;
    cout<<"same "<<p.size()<<'\n';
}
~~~~~~

<a id="src-gstep-py"></a>
## gstep.py

[回到本节](README.md)

~~~~~~python
from gmeasure import *
def glassG(s):
    c=chan.inject
    s=mx.overlay(s,[
        ('a.r=cl(a.r,180*XS);a.l=cl(a.l,180*XS);',
        '''a.r=cl(a.r,995);a.l=cl(a.l,995);
        if(a.r+a.l<0)return;
        if(y==160){
            if(q!=N || a.u<6300||a.d< -6300)return;
            a.vy(6300);a.ay=cl(a.ay,2);if(a.ay+a.by<3600)return;
        }
        if(y==161){a.d=cl(a.d,-4498);if(a.u+a.d<0)return;}
        if(y==162){a.d=cl(a.d,-3598);if(a.u+a.d<0)return;}'''),
        ('a.wr[i]=cl(a.wr[i],220*XS+1);','a.wr[i]=cl(a.wr[i],1209);'),
        ('a.wl[i]=cl(a.wl[i],220*XS+1);','a.wl[i]=cl(a.wl[i],1209);')])
    return s
def stepG(*args):
    n,m,s,f=modelG(*args)
    return n,m,glassG(s),f
clasp.rules['gable']='''
    if(day<=13){
        flags|=63;
        key|=K(min(15,max(0,channel-540)/51))<<59;
    }else if(y>90&&x<144){
        flags|=15+128;
        if(channel>605)flags|=32;
        if(x>=80)flags|=16;
        if(a.high)key|=K(a.high)<<58;
    }else if(x<135){
        flags|=15+128+32+16;
        key|=K(a.high?a.high:a.jump?16+min(15,int(a.jump)):a.half?30:0)<<58;
    }else if(x<=182&&channel>590){
        flags|=15+32;
        if(x>=160)flags|=16;
        key|=K(min(31,max(0,channel-628)/53))<<58;
    }else flags|=7+128;
'''
if __name__=='__main__':
    for u in sys.argv[1:]:
        if u.startswith('+'):emitG(u[1:],stepG)
        else:attemptG(u,stepG)
~~~~~~

<a id="src-gsync-py"></a>
## gsync.py

[回到本节](README.md)

~~~~~~python
from gtrim import *
# Preserve the orientation and geometry of the upper passage while still
# grouping states very aggressively in the unconstrained low apron.
parts['lintel']='''if(x>=131&&y<=85){
     key|=K(bool(a.wr[0]))<<40;
     key|=K(a.leg+2*a.i1)<<41;
     key|=K(a.r<0?2:a.l<0?1:0)<<43;
     key|=K(a.d<=0?0:1)<<45;
     key|=K((a.clk+2)/3)<<46;
     key|=K(bool(a.jump||a.half))<<49;
     if(x<175&&y<=72){
         key|=K(min(45,max(0,band)/142))<<50;
         key|=K(bool(a.refund))<<56;
     }
}'''
parts['hoop']='''if(x>=114&&y<=83){
     key|=K(bool(a.wr[0]))<<40;
     key|=K(a.leg+2*a.i1)<<41;
     key|=K(a.r<0?2:a.l<0?1:0)<<43;
     key|=K(a.d<=0?0:1)<<45;
     key|=K((a.clk+2)/3)<<46;
     key|=K(bool(a.jump||a.half))<<49;
     if(x<175&&y<=73){
       key|=K(min(45,max(0,band)/100))<<50;
       key|=K(bool(a.refund))<<56;
       if(q!=C) key|=K(min(15,int(a.jump)))<<59;
     }
}
if(y>=70&&band>1550)key|=K(1)<<58;
'''
def syncG(rule='base',timing=2):
    s=trimG(rule)
    if timing==0:return s
    s=mx.overlay(s,[('int phaseLimit=0;', 'int phaseLimit=0,phaseFloor=0;'),
        ('for(motor=old;motor<=min(old+2,phaseLimit);motor++){',
         'for(motor=max(phaseFloor,old);motor<=min(old+2,phaseLimit);motor++){'),
        ('phaseLimit=min(30,day-start);',
        'phaseLimit=min(30,day-start-1);phaseFloor=clamp(day-end-3,0,30);' if timing==2 else
        'phaseLimit=min(30,day-start);phaseFloor=clamp(day-end-4,0,30);')])
    return s
if __name__=='__main__':
    for z in sys.argv[1:]:goG(z,maker=syncG)
~~~~~~

<a id="src-gtests-py"></a>
## gtests.py

[回到本节](README.md)

~~~~~~python
from gpilot import *
from ginspect import receipts,auditS
def checkTest(write=False):
    a=list(receipts(24));damaged=[q for q in a[6]if not(q[0]==22 and q[3]>0)]
    omission=None
    try:auditS(a[5],damaged,24,6)
    except ValueError as x:omission=x.args[0]
    need(omission and omission[:3]==('shaft omission',6,22),'detected missing outward jump')
    with tempfile.TemporaryDirectory(dir=GT)as d:
        t=Path(d)
        def runBad(s,*args):
            program=chan.hall.compile(t,s)
            try:wsl('/usr/bin/prlimit','--as=12743895347','--',program,*args,timeout=361)
            except subprocess.CalledProcessError as ex:
                return [bytesL(s),ex.returncode,ex.stderr.strip()]
            raise ValueError('counterexample vanished')
        w=t/'map';w.write_bytes(optics.world(4).encode())
        z=valuesG().copy();z[1]=547000
        x=t/'bad';x.write_bytes(z.tobytes())
        y=t/'arcs';y.write_bytes(sail.transitions(False).tobytes())
        fee=runBad(fileG('gatechart.cc'),y,x,'1')
        need(fee[1]==9 and fee[2].startswith('debt 1 '),'broken transition')
        src=chan.inject(auditG('base'),'if(!a.ext[0]){unchangedHits++;return;}req(false,"moving admission");',
                'if(!a.ext[0]){cerr<<"stationary "<<day<<"\\n";exit(6);}req(false,"moving admission");')
        shadow=runBad(src,w,CHART,GT/'rise4b.gate','51','62','74','0','0','1')
        if shadow[1:]!=[6,'stationary 74']:
            keep(GT/('static-'+str(time.time_ns())+'.log'),shadow,True)
            raise ValueError(shadow[1:])
    out=dict(shortened=omission,fee=fee,paired=shadow)
    keep(GD/'negative.json',out,write)
    return out
if __name__=='__main__':print(checkTest('--write'in sys.argv))
~~~~~~

<a id="src-gtransport-cc"></a>
## gtransport.cc

[回到本节](README.md)

~~~~~~cpp
// Test the motor in isolation. Exhaust all local integer overlaps. The
// reference uses endpoint collision widths and separately re-tests riding
// before each axis (Solid.MoveHExact/MoveVExact). No real input assumptions.
long long bodies=0,choices=0,shifted=0,award=0;
struct RectG{int left,top,right,bottom;};
RectG playerRect(int x,int y,int h){return {x-4,y-h,x+4,y};}
RectG platformRect(int i){return {trip[i].x,trip[i].y,trip[i].x+24,trip[i].y+16};}
bool touchRect(RectG a,RectG b){
    return a.right>b.left&&a.left<b.right&&a.bottom>b.top&&a.top<b.bottom;
}
bool couldRide(int x,int y,int h,RectG z){
    for(auto [i,j]:{pair(1,0),pair(-1,0),pair(0,1)})
        if(touchRect(playerRect(x+i,y+j,h),z))return true;
    return false;
}
struct ResultG{int x,y;bool hot,wide;};
void probe(int i,int x,int y,int h,bool positive){
    auto p=platformRect(i-1),v=platformRect(i);
    if(touchRect(playerRect(x,y,h),p))return;
    ++bodies;
    int dx=v.left-p.left,dy=v.top-p.top;
    vector<ResultG> got;
    Sky b{};b.zeroX();b.zeroY();
    b.vx(positive?1:-1);b.choose(h==11);
    singleG(i,x,y,h==11,b,[&](int a,int f,Sky z){
        req(z.ax>=1800&&z.bx>=1800&&z.ay>=1800&&z.by>=1800,"balance");
        got.push_back({a,f,z.i2>=11&&z.source==i,z.ay==3600&&z.by==3600});
    });
    RectG across{v.left,p.top,v.right,p.bottom},alt=across;--alt.top;--alt.bottom;
    for(int rid=0;rid<=int(bool(dx)&&couldRide(x,y,h,p));rid++){
        bool nudge=dx&&positive&&!rid&&touchRect(playerRect(x,y,h),alt);
        for(int n=0;n<=(nudge?2:0);n++){
            int a=x,f=y;bool given=false;
            for(int j=0;j<n;j++){
                if(touchRect(playerRect(x,f+1,h),p))break;
                ++f;
            }
            if(dx&&touchRect(playerRect(x,f,h),across)){
                a+=dx-((x-4)-p.right);given=true;
            }else if(rid){a+=dx;given=true;}
            for(int past=0;past<=int(bool(dy)&&couldRide(a,f,h,across));past++){
                int u=f;bool heat=given;
                if(dy&&touchRect(playerRect(a,f,h),v)){
                    u+=dy-(f-p.top);heat=true;
                }else if(past){u+=dy;heat=true;}
                req(!touchRect(playerRect(a,u,h),v),"penetration");
                bool covered=false;
                for(auto &o:got)if(o.x==a&&o.y==u&&(!heat||o.hot)&&(!nudge||o.wide))covered=true;
                if(!covered){cerr<<"transport "<<i<<" "<<x<<" "<<y<<" "<<h<<" "<<positive<<" "<<rid<<" "<<n<<" "<<past<<" -> "<<a<<" "<<u<<endl;exit(3);}
                ++choices;shifted+=(x!=a||u!=y);award+=heat;
            }
        }
    }
}
int main(){
    for(int i=1;i<=30;i++){
        auto p=platformRect(i-1),v=platformRect(i);
        for(int x=p.left-8;x<=v.right+8;x++)for(int y=v.top-3;y<=p.bottom+12;y++)
            for(int h:{11,6})for(bool d:{true,false})probe(i,x,y,h,d);
    }
    cout<<bodies<<" "<<choices<<" "<<shifted<<" "<<award<<endl;
}
~~~~~~

<a id="src-gtrim-py"></a>
## gtrim.py

[回到本节](README.md)

~~~~~~python
"""Side passage below the upper shaft: use the true fifth-pixel test,
and preserve a jump's credit until a real subsequent lift award."""
from glease import *
def trimG(rule='base',switch=3):
    c=chan.inject
    s=earnedG(rule)
    if switch&1:
        s=c(s,'for(int k:{0,1})if(int d=a.nudge[h][k]){','''for(int k:{0,1})if(int d=a.nudge[h][k]){
            if(s.u<=0||(abs(d)==5&&(s.r<-1||s.l<-1)))continue;''')
    if switch&2:
        s=c(s,'        s.attack=s.extra=0;\n        if(q==U)q=T;', '''        int n0=a.nudge[h][0],n1=a.nudge[h][1];
        if((n0&&abs(n0)<=4&&s.r<=0)||(n1&&abs(n1)<=4&&s.l<=0))return;
        if(n0&&n1&&abs(n0)<=4&&abs(n1)<=4)return;
        s.attack=s.extra=0;
        if(q==U)q=T;''')
    return s
if __name__=='__main__':
    for z in sys.argv[1:]:goG(z,maker=trimG)
~~~~~~

<a id="src-gwake-py"></a>
## gwake.py

[回到本节](README.md)

~~~~~~python
from gshadow import *
parts['race']='''if(y<=93&&x>=95){
        key|=K(a.d<=-901?0:a.d<=0?1:a.u<0?3:2)<<40;
        key|=K(a.r<0?2:a.l<0?1:0)<<42;
        key|=K(bool(a.wr[0]))<<44;
        key|=K(bool(a.half)+2*bool(a.jump))<<45;
        key|=K((a.clk+1)/3)<<47;
        if(x>=136&&y<=75)key|=K(a.leg+2*a.i1)<<50;
        if(band>1690){
            key|=K(min(15,(band-1610)/432)+1)<<52;
        }
    }'''
parts['drive']='''if(y<=100&&x>=90){
        key|=K(a.d<=-901?0:a.d<=0?1:a.u<0?3:2)<<40;
        key|=K(bool(a.wr[0]))<<42;
        key|=K((a.clk+2)/3)<<43;
        if(x>=145&&y<=75)key|=K(a.leg+2*a.i1)<<46;
        if(band>1680)key|=K(min(6,(band-1670)/675)+1)<<48;
    }'''
def wakeG(rule,timing=2):
    s=shadowG(rule,timing)
    return chan.inject(s,'(y<=z.y-4 && (q==N||q==C) && b.d<=-901) ||',
         '(y<=z.y-4 && q==C && b.d<=-901) || (y<=z.y-3 && q==N && b.d<=-901) ||')
if __name__=='__main__':
    for z in sys.argv[1:]:goG(z,maker=wakeG)
~~~~~~

<a id="src-motor-cc"></a>
## motor.cc

[回到本节](README.md)

~~~~~~cpp
// i2: upper bound on remaining activation of a horizontal/vertical lift.
// kick: upper bound on remaining externally followed car increments.
// Motor distances are integer positions, not endpoint velocities.
struct Phase {int x,y,vx,up;};
constexpr Phase trip[]={CURVE};
static_assert(size(trip)==31);
int motor=0; // player body and geometry use this phase until the next read
int phaseLimit=0;
int boostX(const Sky&a){return a.i2?trip[motor].vx*XS:0;}
int boostU(const Sky&a){return a.i2?trip[motor].up*YS:0;}
void impulse(Sky&a,bool hyper=false){
    int b=boostX(a);
    if(hyper)b=(5*b+3)/4;
    if(b)a.r=cap(int(a.r)+b+1);
    int c=boostU(a);
    if(c)a.u+= (hyper?(c+1)/2:c)+1;
}
bool atCar(int x,int y,int h){
    auto p=trip[motor];
    return x+4>p.x&&x-4<p.x+24&&y>p.y&&y-(h?11:6)<p.y+16;
}
void allowLift(int x,int y,Sky &a){
    auto p=trip[motor];
    if(motor>0&&x>=p.x-7&&x<=p.x+31&&y>=p.y&&y<p.y+27)a.i2=11;
}
// A raster cell distinguishes motion phase. Any optional omitted
// distinction is a convex hull or union of abilities, not a prune.
K address(int x,int y,int q,Sky a,int ph){
    K key=x+(K(y)<<9)+(K(q)<<17)+(K(a.charged)<<21);
    if(dash(q))key|=K(a.clk)<<22;
    else {
        key|=K(a.u>0?(a.u+959)/960:0)<<22;
        key|=K(bool(a.high))<<26;
    }
    key|=K(bool(a.mark))<<27;
    if(ph==1)key|=K(bool(a.ground))<<28;
    key|=K(motor)<<29;
    key|=K(a.grace)<<34;
    key|=K(bool(a.attack))<<37;
    key|=K(bool(a.kick))<<38;
    key|=K(bool(a.i2))<<39;
    int band=max(int(a.r),int(a.wr[0]));
    (void)band;
    PARTITION
    return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
int when(K k){return k>>29&31;}
long long writes;
~~~~~~

<a id="src-steps-lean"></a>
## Steps.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 8000000
namespace Gable

/- A lift certificate does not assert that a candidate path with a late
  hit is physically realizable. It only transfers genuine prefixes. -/
inductive Path {A : Type} (r : A → A → Prop) : A → A → Prop where
  | refl {a} : Path r a a
  | more {a b c} : Path r a b → r b c → Path r a c

theorem toShadow {A : Type} {r : A → A → Prop} {used cold : A → Prop}
    (persistent : ∀ x y, r x y → used x → used y)
    (simulate : ∀ x y, r x y → cold x → ¬used y → cold y)
    {a b : A} (h : Path r a b) (base : cold a) (last : ¬used b) : cold b := by
  induction h with
  | refl => exact base
  | more _ link ih =>
    have prev := fun z => last (persistent _ _ link z)
    exact simulate _ _ link (ih prev) last

theorem discharge {A : Type} {r : A → A → Prop} {used cold goal : A → Prop}
    (persistent : ∀ x y, r x y → used x → used y)
    (simulate : ∀ x y, r x y → cold x → ¬used y → cold y)
    (frozen : ∀ x, cold x → ¬goal x)
    {a : A} (moving : ∀ x, Path r a x → used x → ¬goal x)
    (initial : cold a) {b : A} (h : Path r a b) : ¬goal b := by
  by_cases v : used b
  · exact moving b h v
  · exact frozen b (toShadow persistent simulate h initial v)

theorem noFalseErase {S T : Type} {r : S → S → Prop} {w : T → T → Prop}
    {marked : S → Prop} {cover : T → S → Prop}
    (shows : ∀ x y, r x y → ∀ b, cover b x → ∃ c, w b c ∧ cover c y)
    (tip : T → Prop) (good : S → Prop)
    (visible : ∀ x b, cover b x → marked x → good x → tip b)
    {a b s} (h : Path r a b) (init : cover s a)
    (audit : ∀ z, Path w s z → ¬tip z) (p : marked b) : ¬good b := by
  have rep : ∃ z, Path w s z ∧ cover z b := by
    clear p visible
    induction h with
    | refl => exact ⟨_,.refl,init⟩
    | more _ edge ih =>
      obtain ⟨u,ok,en⟩ := ih
      obtain ⟨v,e,vv⟩ := shows _ _ edge u en
      exact ⟨v,.more ok e,vv⟩
  obtain ⟨z,v,hz⟩ := rep
  exact fun hb => audit _ v (visible b z hz p hb)

theorem split {written live : Prop} (coverage : live → written) (verified : ¬written) :
    ¬live := fun h => verified (coverage h)

theorem tier (t : Nat) (a : 39 ≤ t) (b : t ≤ 62) :
    (39≤t ∧ t≤42) ∨ (43≤t ∧ t≤44) ∨ (45≤t ∧ t≤47) ∨
    (48≤t ∧ t≤50) ∨ (51≤t ∧ t≤62) := by omega

theorem keepCredit (x y u : Int) (hx : x ≤ u) (hy : y ≤ u) : max x y ≤ u := by omega
theorem keepTag (m a b : Nat) (hx : m ≤ a ∨ m ≤ b) : m ≤ max a b := by omega
theorem joinPending (p q u v : Nat) (a : p ≤ q) (b : u ≤ v) :
    16*p+u ≤ 16*q+v := by omega
theorem joinPhase (p q a b : Nat) (ha : a < 16) (hb : b < 16) (eq : p=q) :
    max (16*p+a) (16*q+b) = 16*p + max a b ∧ max a b < 16 := by omega

def phase (d s : Nat) : Nat := min 30 (d-s)
theorem span (t t0 l u e a : Nat) (s : l≤t0) (b : t0≤u)
    (j : e≤1) (k : a≤1) :
    phase t (u+3) ≤ phase t (t0+e+a+1) ∧ phase t (t0+e+a+1) ≤ phase t (l+1) := by
  unfold phase; omega

theorem gap (t t0 prev last a : Nat) (j : prev≤1) (k : last≤1) :
    phase t (t0+prev+a+1) ≤ phase (t+1) (t0+last+a+1) ∧
    phase (t+1) (t0+last+a+1) ≤ phase t (t0+prev+a+1) + 2 := by
  unfold phase; omega

theorem late (t0 d : Nat) (h : 39≤t0) (g : d≤74) :
    d < t0 + 1 + 30 + 30 + 1 := by omega
theorem noRear (t d : Nat) (h : 12≤t) (g : d≤75) : d < t+7+30+30+1 := by omega
theorem pre (t d b a : Nat) (h : d≤t+6) :
    phase d (t+7+b+a)=0 := by unfold phase; omega

/- Full proof by a local reverse bound on every edge at the test
   height, plus monotonicity. No assertion of exact attained height. -/
def lift (x n u : Int) := max x (min (x+n) u)
theorem liftMono (x y n u : Int) (g : x ≤ y) : lift x n u ≤ lift y n u := by
  unfold lift; omega

theorem feeArc (x y n u g c d h a b t : Int) (small : x < y)
    (hit : g ≤ lift x n u) (climb : h ≤ min (lift x n u) c + d)
    (test : g ≤ lift (y-1) n u → h ≤ min (lift (y-1) n u) c + d →
      min (min (lift (y-1) n u) c + d + a) b < t) :
    min (min (lift x n u) c + d + a) b < t := by
  have w := liftMono x (y-1) n u (by omega)
  have v := test (by omega) (by omega)
  omega

inductive EndIn {A : Type} (step : A → A → Prop) (accept : A → Prop) :
    Nat → A → Prop where
  | endNow {x t} : accept x → EndIn step accept t x
  | advance {x y t} : step x y → EndIn step accept t y → EndIn step accept (t+1) x

theorem blocks {A : Type} {step : A → A → Prop} {accept : A → Prop}
    (below : Nat → A → Prop) (pay : ∀ t x, below t x → ¬accept x)
    (stays : ∀ t x y, below (t+1) x → step x y → below t y)
    {n : Nat} {s} (out : EndIn step accept n s) : ¬below n s := by
  induction out with
  | endNow a => exact fun k => pay _ _ k a
  | advance p _ ih => exact fun k => ih (stays _ _ _ k p)

theorem flatOver (y z : Int) (h : y ≤ z-9) : y+8 < z := by omega
theorem higher (y z : Int) (h : y ≤ z-3) : y+3 ≤ z := by omega
theorem rising (v a : Int) (h : v ≤ -901) (c : a ≤ 901) : v+a ≤ 0 := by omega
theorem openTop (f p : Int) (h : p+8<f) (l : f < p+27) :
    (p ≤ f-7 ∧ f-7<p+16) ∨ (p ≤ f-11 ∧ f-11<p+16) := by omega

theorem wall (x n : Int) (lower : -1800≤x) (upper : x≤1800)
    (u : -1800 ≤ n+x ∧ n+x ≤ 1800) : -3600≤n ∧ n≤3600 := by omega
theorem aSixth (v p : Nat) (a : v≤9942) (b : p≤12084) : v ≤ 10*995 ∧ p ≤ 10*1209 := by omega
theorem waits (t : Nat) (elapsed : 105000 ≤ t*15001) : 7 ≤ t := by omega
theorem route (n : Nat) (a : 74<n) : 115 ≤ n+40 := by omega
theorem retreat (h s t : Nat) (a : 7≤h) (b : 3*37≤s) (c : h+s≤t+2) : 116≤t := by omega
theorem first (q : Nat) (h : 115≤q ∨ 122≤q ∨ 116≤q) : 115≤q := by omega
theorem join3 (q b : Nat) (h : 394≤q) (r : 115≤b) : 509≤q+b := by omega
theorem join6 (q b c : Nat) (h : 509≤q) (r : 113≤b) (u : 134≤c) : 756≤q+b+c := by omega
theorem join9 (q b c : Nat) (h : 756≤q) (r : 157≤b) (u : 697≤c) : 1610≤q+b+c := by omega
theorem chapter (q b : Nat) (h : 1610≤q) (r : 882≤b ∨ 950≤b) : 2492≤q+b := by omega
theorem west (q b : Nat) (h : 1610≤q) (r : 950≤b) : 2560≤q+b := by omega
theorem result (t : Nat) (h : t<2887 → 2492≤t) : 2492 ≤ t ∧ 42364 ≤ t*17 := by omega
theorem openGap : 2887-2492=395 ∧ 2887*17=49079 ∧ 2560*17=43520 := by decide
~~~~~~

<a id="src-verify-gable-py"></a>
## verify_gable.py

[回到本节](README.md)

~~~~~~python
"""First influence at a moving-platform seam: verifier and replay entry.
Ordinary run checks sealed products, real + damaged controls, and Lean.
Use --replay to repeat CPU-intensive scalar reachability from the roots."""
from gfacts import *
from gtests import realG,checkTest
def checkStagesG(m,h,d,geometry):
    seq=list(m)
    need(seq==['forge4b','lit4b','trunk4b','grain4b','rise4b','stow4b','peak4b','peakTop4b','flat4'],'line')
    need([z['days']for z in m.values()]==[80,80,80,76,76,76,76,76,75] and
      all(z['anchors']['board']==geometry['old']['grid'] for z in m.values()),'scope')
    need(not any(m['flat4']['counts'][1:])and not m['flat4']['available'],'cold refusal')
    by=h['report'];offers={int(k):v for k,v in by['supplied'].items()}
    need(by['records']==m['rise4b']['counts'][-1]==4488353 and
        h['test']=='same 4488353' and by['hits']=={'74':22,'75':326,'76':918} and
        sorted(offers)==list(range(39,63)) and sum(offers.values())==4487087,'handoff')
    assign=[]
    for k,val in d.items():
        lo,hi=val['range'];v=list(range(lo,hi+1))
        assign+=v
        price=sum(offers[t]for t in v)
        q,r,l,p,t,g=val['final']
        need(q==by['records'] and r==l==price>=p>0 and t>0 and g>=0,'supply '+k)
    need(assign==sorted(offers) and [z['final'][-1]for z in d.values()]==[0,0,50,130,364],'all dates')
    return dict(issued=sum(offers.values()),early=sum(by['hits'].values()),fixed=sum(z['final'][-1]for z in d.values()),
        counts=[sum(q['counts'][j]for q in m.values())for j in range(5)],stat=sum(z['visits']for z in m.values()),
        live=sum(z['count']for z in d.values()),transfers=sum(z['final'][4]for z in d.values()),
        peak=max(max(z['peak']for z in d.values()),max(z['peak']for z in m.values())))
def newG(m,b):
    old=priorG();p=old['bill']
    w=cert('skylift4')['bill']['four']
    need(w==[105,122,111] and p['first4']==394 and p['lower']==2482 and p['gap']==405,'prior')
    cold=m['flat4']['days'];hard=min(74,cold)
    need(hard==74 and b['issued']==4487087 and b['fixed']==544,'refusal')
    three=3*37
    fee=[hard+1+40,w[1],three+min(28,7)-2]
    need(fee==[115,122,116],'routes')
    sensitivity=dict(previous=min(w),movementOnly=min(fee[0],w[1],w[2]),
        returnOnly=min(w[0],fee[1],fee[2]),both=min(fee))
    add=min(fee)-min(w)
    official=[[a,b,v+add*int(a=='4'),u,gap-add*int(a=='4')]for a,b,v,u,gap in old['official']]
    lo,up,gap=[sum(x[j]for x in official)for j in [2,3,4]]
    first=[sum(x[2]for x in official[:n])for n in range(2,6)];f=first[-1]+p['mid']
    need([row[2]for row in official[:5]]==[120,274,115,113,134]and
       [lo,up,gap,first,f]==[2492,2887,395,[394,509,622,756],1610],'sum')
    need([min(q)for q in old['arms']]==p['after9']==[882,950]and
        p['toK']==157 and old['bill']['mid']==854 and cert('quarry6')['dfa']['proof']['result'][0]==697,'arms')
    west=f+p['after9'][1]
    need(west==2560<=cert('flintlock')['goal']==2886 and lo==f+p['after9'][0],'domain')
    pay=read(ROOT/'fork1/race_resume/result.json')
    need([pay[k]for k in ['map','side','slot','paid_game_ticks','native_ticks_100ns']]==
        ['Celeste/1-ForsakenCity','A',14,2887,2887*170000]and
        all(pay[k]for k in ['valid','completed','recorded_from_start']),'incumbent')
    bill=dict(p,first3b=first[1],first5=first[2],first6=first[3],first9=f,
         fork=[f+j for j in p['segment']],lower=lo,west=west,ms=17*lo,westMs=west*17,gap=gap)
    return dict(bill=bill,official=official,arms=old['arms'],four=fee,contrast=sensitivity,prior=p)
def certifyG(write=False,preview=False):
    f=GD/'certificate.json'
    need(not write or not f.exists(),'immutable report')
    refs=referenceG();a=linesG()
    proof=chan.panes.proofs(False,GD,'Steps.lean','Gable')
    need(len(proof)==34,'logic')
    stats=shallowG()
    t=chartG()
    geom=shapeG(t['movement']);numeric=numericG(t['movement']);c=calendarG()
    moves=transitG();m=ledgerG()
    feed=feedG('rise4b',live=False)
    d={k:dollars(k)for k in billsG}
    roll=checkStagesG(m,feed,d,geom)
    print('coverage',roll,flush=True)
    bill=newG(m,roll)
    shots=realG();bad=checkTest()
    need(shots[1][1:]==[6,'omitted 70 1'] and bad['paired'][1:]==[6,'stationary 74'],'controls')
    files=sorted(p for p in GD.iterdir()if p!=f and p.suffix in ('.py','.cc','.lean','.log','.md','.json'))
    out=dict(parents=refs,gameAdvanced=False,code=a,logic=proof,six=stats,calendar=c,numeric=numeric,geometry=geom,
        transport=moves,height=t,cold=m,feed=feed,live=d,stats=roll,tests=[shots,bad],files={p.name:sh(p)for p in files},**bill)
    if not preview:keep(f,out,write)
    return out
def replayG(spec):
    full=not spec
    known=cert('gable4')
    labels=[v.split(':')[0]for _,v in staticG]+list(billsG)
    need(set(spec)<=set(labels),'labels')
    for job in labels:
        if not full and job not in spec:continue
        if job in billsG:
            runSlot(job,True);need(dollars(job)==known['live'][job],job)
        else:
            if job=='rise4b':need(feedG(job)==known['feed'],'transport file')
            else:pilotG(selectG(job)[1],selectG(job)[0],'verify')
            need(inspectG(job)==known['cold'][job],job)
if __name__=='__main__':
    if sys.argv[1:2]==['--replay']:replayG(sys.argv[2:])
    else:
        need(sys.argv[1:] in ([],['--write'],['--preview']),'mode')
        h=certifyG('--write'in sys.argv,'--preview'in sys.argv)
        print(sh(GD/'certificate.json')if '--preview'not in sys.argv else 'preview',h['bill'])
~~~~~~
