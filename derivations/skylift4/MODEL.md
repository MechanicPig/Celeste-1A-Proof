# skylift4 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Skylift.lean](Skylift.lean)

- [ahead.cc](#src-ahead-cc)
- [amber.py](#src-amber-py)
- [Barrier.lean](#src-barrier-lean)
- [boots.py](#src-boots-py)
- [clasp.py](#src-clasp-py)
- [crane.py](#src-crane-py)
- [downstream.py](#src-downstream-py)
- [escrow.py](#src-escrow-py)
- [film.py](#src-film-py)
- [flock.py](#src-flock-py)
- [fresh.py](#src-fresh-py)
- [geometry.py](#src-geometry-py)
- [grapple.py](#src-grapple-py)
- [judge.py](#src-judge-py)
- [lanes.py](#src-lanes-py)
- [line.py](#src-line-py)
- [motioncheck.py](#src-motioncheck-py)
- [palm.py](#src-palm-py)
- [rails.py](#src-rails-py)
- [sail.py](#src-sail-py)
- [shuttle.py](#src-shuttle-py)
- [signal.cc](#src-signal-cc)
- [signal4.py](#src-signal4-py)
- [terms.py](#src-terms-py)
- [threshold.cc](#src-threshold-cc)
- [thrust.py](#src-thrust-py)
- [transport.py](#src-transport-py)
- [verify_sky.py](#src-verify-sky-py)

<a id="src-ahead-cc"></a>
## ahead.cc

[回到本节](README.md)

~~~~~~cpp

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <vector>
#include <tuple>
using namespace std;
struct Arrow{
    int target,dz,top,toFollow,from,cap,test,gain,finalCap;
};
int prop(int h,const Arrow& e){
    const int direct=max(h,min(h+e.dz,e.top));
    if(direct<e.from)return 0;
    const int q=min(direct,e.cap)+e.toFollow;
    if(q<e.test)return 0;
    return min(q+e.gain,e.finalCap);
}
int main(int argc,char**argv){
    if(argc!=4)return 4;
    int n=atoi(argv[3]);
    if(n!=27)return 4;
    const int step=13*138,height=547000;
    int size=step*(n+1);
    ifstream g(argv[1],ios::binary),b(argv[2]);
    vector<vector<Arrow>> table(size);
    for(int p=0;p<n*step;p++){
        while(true){
            Arrow z;
            if(!g.read((char*)&z,sizeof z))return 5;
            if(z.target==-1)break;
            if(z.target<0||z.target>=size)return 6;
            table[p].push_back(z);
        }
        if(table[p].empty())return 7;
    }
    if(g.peek()!=EOF)return 8;
    long long count=0;
    for(int r=0;r<=n;r++){
        // The maximum over all below-threshold starting classes at once.
        vector<int> states(size,0),child(size,0);
        for(int i=0;i<138;i++){
            int bound;if(!(b>>bound)||bound<=0||bound>height)return 9;
            states[12*138+i]=bound-1;
        }
        int closest=height;
        for(int day=0;day<=r;day++){
            int peak=*max_element(states.begin(),states.end());
            if(peak>=height){ cerr<<"leak: "<<r<<" "<<day<<" "<<peak<<"\n";return 10; }
            closest=min(closest,height-peak);
            if(day==r)break;
            fill(child.begin(),child.end(),0);
            for(int k=0;k<size;k++)if(states[k]){
                for(const auto& next:table[k])if(next.target/step<=day+1){
                    auto &v=child[next.target];
                    v=max(v,prop(states[k],next));count++;
                }
            }
            states.swap(child);
        }
        cout<<r<<" "<<closest<<" "<<count<<"\n";
    }
    int v;if(b>>v)return 11;
}
~~~~~~

<a id="src-amber-py"></a>
## amber.py

[回到本节](README.md)

~~~~~~python

from signal4 import *
rules['initial4']=r'''
    if(day<=10){
       flags|=55+4096;
       if(channel>535)key|=K(min(63,(channel-525)/24))<<57;
    }
    if(x>=42&&x<145&&y<145){
       flags|=2+128;
       if(x<110&&y<=123)flags|=1+8;
       if(y<=113)key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
    if(x>=135&&y<74)flags|=7;
'''
rules['middle4']=r'''
   if(day<=11){
      flags|=63+4096;
      if(channel>540)key|=K(min(63,(channel-530)/19))<<57;
   }else if(y>=110&&channel>720)flags|=1+2+32;
   if(x>39&&x<164&&y<=129){
      flags|=15+128;
      if(y<93)flags|=16;
      if(x<114)flags|=4096;
      key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
   if(x>=164&&y<75)flags|=7+128;
'''
def reel(n='initial4',deadline=72):
    # Distinct digital range for the elapsed-tag bits.
    return unit(n,deadline)
if __name__=='__main__':build4('amber',reel(),'stone')
~~~~~~

<a id="src-barrier-lean"></a>
## Barrier.lean

[回到本节](README.md)

~~~~~~lean

import Init
set_option maxHeartbeats 8000000
namespace Skylift
-- Right retention is first checked in 4 after the camera zeroes X.
theorem inlet (x t : Int) (p : x+3 ≥ 292) (z : t=x-240) : t ≥ 49 := by omega
theorem stay1 (x y z : Int) (a : x ≥ 49) (b : y ≥ x+3) (c : z ≥ y+3)
    (f : z ≤ 52) : False := by omega
theorem narrow (i j v : Nat) (age : 6+j+1 ≤ i+4) (cap : 3 ≤ i → v ≤ 220*6+1) :
    v ≤ 1321 := by omega
theorem noReturn (a b t : Nat) (h : a ≥ 12) (lag : b ≥ a+6) (window : t ≤ 72) :
    t < b+30+30 := by omega
theorem early (n : Nat) (travel : 69*10000 ≤ 10000 + n*50001) :
   12 ≤ n := by omega
theorem reserve (f b : Int) (occ : f ≤ 63) (span : b ≤ f+8) : b < 72 := by omega
theorem first (f b : Int) (occ : f ≤ 71) (span : b ≤ f+8) : b < 80 := by omega
theorem lateral (x p : Int) (stop : x ≤ 97) (move : p ≤ x+4+5+1) : p+4 < 112 := by omega
theorem swing (n : Nat) (v : 868500 ≤ 3600*n) : 242 ≤ n := by omega
theorem impact (f : Int) (lo : 89 ≤ f) (hi : f ≤ 106) :
    (80 ≤ f-7 ∧ f-7 < 96) ∨ (80 ≤ f-11 ∧ f-11 < 96) := by omega
-- Correct directional implication for an inverse charge. A successful
-- continuation of remaining length r can never be below the threshold.
theorem receipt {H B d : Nat}
   (blocks : H < B → ¬(d ≤ 27))
   (q : d ≤ 27) : B ≤ H := by omega
theorem simulate {t h c p n : Nat} (early : t ≤ h)
    (e : c ≤ p) (g : h+p ≤ n) : t+c ≤ n := by omega
theorem debounce {s t r : Nat} (a : 6 ≤ s) (j : s+r ≤ t) :
    6+r ≤ t := by omega
theorem amount {d k : Nat}
    (b : 65 ≤ d ∧ d+40 ≤ k ∨ 55 < d ∧ d+28+40 ≤ k+2 ∨ 37*3 ≤ k) :
    105 ≤ k := by omega
theorem joint {g r h e l : Nat} (a : 386 ≤ g) (b : 105 ≤ r)
    (c : 113 ≤ h) (d : 128 ≤ e) (x : 708 ≤ l) : 1440 ≤ g+r+h+e+l := by omega
theorem all {p n : Nat} (h : 1440 ≤ p) (b : p+755 ≤ n ∨ p+791 ≤ n) : 2195 ≤ n := by omega
~~~~~~

<a id="src-boots-py"></a>
## boots.py

[回到本节](README.md)

~~~~~~python

"""Stress the inherited velocity case from actual 3->4 transitions.
All proposals start at the saved ordinary 3 entrance or at chapter start."""
from film import *
def alternate():
    tape=sim.expand(g.ROW[2])
    seeds=[]
    for j in range(95,101):
        for hold in (5,6,7,8,9):
            for b in ('R','L',''):
                seeds.append(tape[:j]+['R,J']*hold+['R,G,K','R,G,J']*2+[b]*12)
    rows=video.bat('3',[dict(inputs=sim.compress(s),time=True)for s in seeds])
    inbound={}
    for s,r in zip(seeds,rows,strict=True):
        if r['stop']!='room' or r['detail']!='4':continue
        t=len(r['frames'])
        words=s[:t]+['']*40
        inbound.setdefault(tuple(words),(r['time']//170000,t))
    plans=[dict(inputs=sim.compress(list(x)),rows='last',stop_on_room=False,time=True,player=True)for x in inbound]
    a,b={},{}
    for seq,v in zip(inbound,video.bat('3',plans),strict=True):
        need(v['room']=='4'and v['stop']=='done'and not v['transitioning'],'origin')
        y=v['player'];s=pose(y)
        if any(s[11:19]):
            a.setdefault((s[0],*s[11:19]),(seq,s))
    # Include the most retained and all distinct receiving columns.
    for k,(p,s)in sorted(a.items(),key=lambda a:-max(a[0][1:])):
        b.setdefault(k[0],(p,s))
    need(b and max(b)>=50,'west/east orientation')
    pre=sim.expand(g.join(g.ROW))[:read(video.game('3'))['frame']-read(g.START)['frame']]
    seen={};record=[]
    for (p,s),arr in zip(b.values(),g.runs([dict(inputs=sim.compress(pre+list(w)),time=True,player=True,
          rows='last',stop_on_room=False)for w,v in b.values()]),strict=True):
        need(arr['room']=='4'and not arr['transitioning']and pose(arr['player'])==s,'whole')
        record.append(dict(keys=sim.compress(list(p)),arrive=arr['time']//170000,pose=s))
        trial=[]
        for first in ('R','L','R,G,J','L,G,J','J','','G','K','R,G,J,K'):
            for body in ('R,J','R,G,K','L,J','J','G','R','R,D',''):
                last=first
                for i in range(1,11):
                    trial.append(list(p)+[first]+[body]*(i-1))
        variants={}
        for j,tape in enumerate(trial):
            variants.setdefault(tuple(tape),j)
        new=video.bat('3',[dict(inputs=sim.compress(list(t)),time=True,stop_on_room=False,player=True,
              rows='last')for t in variants])
        convert={p:s}
        for t,r in zip(variants,new,strict=True):
            need(r['stop']=='done'and r['room']=='4'and not r['transitioning'],'10 prepaid')
            z=pose(r['player']);v=t[:-1]
            tm=len(t)-len(p)
            need(r['time']==170000*(inbound[p][0]+40+tm),'lockout')
            seen.setdefault(tuple([tm,1,*convert[v],*z]),sim.compress(list(t[len(p):])))
            convert[t]=z
    return dict(inlets=record,all=len(a),rows=[list(t)for t in seen],suffixes=list(seen.values()))
def exercise(write=False,films=False):
    p=R/'boots.json'
    if write or films:keep(p,alternate(),write)
    return read(p)
if __name__=='__main__':
    y=exercise('make'in sys.argv)
    from shuttle import ship
    print([(v['arrive'],v['pose'][0],v['pose'][11])for v in y['inlets']],len(y['rows']))
    print(test(y['rows'],dict(ordinary=unit(n=72),cut=ship())))
~~~~~~

<a id="src-clasp-py"></a>
## clasp.py

[回到本节](README.md)

~~~~~~python

"""Observable consequence of the earlier room: no full-speed hyper on
the final 3->4 side check. Ordinary and pre-armed roots remain disjoint."""
from shuttle import *
def seam(s):
    return overlay(s,[
        ('if(x>=46)a.wr[i]=HI;', 'if(x>=49)a.wr[i]=HI;'),
        ('if(x<=34)a.wl[i]=HI;', 'if(x<=31)a.wl[i]=HI;'),
        ('a.wr[i]=cl(a.wr[i],(i==0?280:220)*XS+1);','a.wr[i]=cl(a.wr[i],220*XS+1);'),
        ('a.wl[i]=cl(a.wl[i],(i==0?280:220)*XS+1);','a.wl[i]=cl(a.wl[i],220*XS+1);')])
def slip(s):
    return overlay(s,[
      ('        s.attack=s.extra=s.i2=0;\n        if(q==U)', '''        // The correction has priority over a full stop in the absence
        // of other collisions that override a normal solid.
        int n0=a.nudge[h][0],n1=a.nudge[h][1];
        if((n0&&abs(n0)<=4&&s.r<=0)||(n1&&abs(n1)<=4&&s.l<=0))return;
        if(n0&&n1&&abs(n0)<=4&&abs(n1)<=4)return;
        s.attack=s.extra=s.i2=0;
        if(q==U)'''),
      ('                if(!rock(x+d*2,y-i,1))continue;', '''                if(!rock(x+d*2,y-i,1))continue;
                if((x>=105&&x<=143&&y>=79&&y<=112)&&i>0){
                    if(rock(x+d*2,y,1)||(i==2&&rock(x+d*2,y-1,1)))continue;
                }''')])
rules['pipe']=r'''
    if(day<=12){
       flags|=63+4096;
       if(channel>605)key|=K(min(63,(channel-600)/19))<<57;
    }else if(x>=47&&x<151&&y>68){
       flags|=7+8+128;
       if(channel>660){
           flags|=32;
           if(y>=118)key|=K(min(63,(channel-610)/22))<<57;
       }
       if(y<=122){
           if(x>=88)flags|=16+4096;
           if(a.high)key|=K(a.high)<<57;
           else if(a.attack)key|=K(16+int(a.attack))<<57;
           else if(x>=97&&y>88)key|=K(36+min(27,max(0,int(a.u)+1800)/275))<<57;
       }
    }else if(y<=95){
       flags|=15+128;
       if(x<170)key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
def brace(label='pipe',n=72,quality=slip):
    a=ship(label,n)
    return Scheme(a.tag,a.ticks,a.mode,quality(seam(a.source)))
if __name__=='__main__':build4('clasp',brace(),'rail')
~~~~~~

<a id="src-crane-py"></a>
## crane.py

[回到本节](README.md)

~~~~~~python

"""Chamber four until the first platform motion. Not a live game controller."""
from pathlib import Path
import sys,time,hashlib,subprocess,tempfile,struct,gzip
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R.parent/'shatter3b'))
from forge import *
import hall
from lens import peek
def page(n):return (R/n).read_text(encoding='utf8')
def desk(tag=None):
    links=world(4).splitlines()
    a=links[-33:]
    for i in [10,11]:
        v=a[3+i]
        need(v[17:20]=='000','garage')
        a[i+3]=v[:17]+'111'+v[20:]
    return '\n'.join(links[:-33]+a)+'\n'
def map4():
    s=r'''
constexpr int levelId=4,exitWest=80,zone=69;
inline int boardAt(int x){
   return x>=21&&x<=59?160:x>=77&&x<=99?72:280;
}
inline bool lip(int x,int y){return boardAt(x)==y;}
inline bool overlay(int x,int y,int tall){int py=boardAt(x);return y>py&&y<py+5+(tall?11:6);}
inline bool bouncing(int,int){return false;}
'''
    return inject(scope(3),defs(3),s)
def obj(tag):
    g=driver('3'+tag)
    v=entry('3'+tag)
    if tag=='R':
        z=overlay(v,[('x=32;x<=32','x=40;x<=40'),('address(x,168,N','address(x,160,N')])
    else:
        z=overlay(v,[
        ('x=20;x<=44','x=28;x<=52'),
        ('x>=38||levelId==3','x>=46'),
        ('x<=26||levelId==3','x<=34')])
    return inject(g,v,z)
def static4(tag='D'):
    s=map4()+'\n'+motion()+'\n'+physics()+'\n'+obj(tag)
    s=overlay(s,[
        ('if((q==F||q==R)&&y>py&&y<=py+6&&crossbar(x)){','''int py=boardAt(x);
            if((q==F||q==R)&&y>py&&y<=py+6){'''),
        ('            settleSnap(x,f-rise,q,s);','''            if(rise&&rock(x,f-1,h)){
                s.zeroY();settleSnap(x,f,q,s);
            }else settleSnap(x,f-rise,q,s);'''),
        ('if(y>=196||(y>180&&x<exitWest))','if(y>=196||(y>180&&x<exitWest))')])
    s=bound(s)
    s=overlay(s,[('inlet&&levelId==2&&day==6','inlet&&levelId==4&&day==6'),
             ('if(x<12||x>44||y<160||y>175)','if(x<28||x>52||y<160||y>175)')])
    # Tumbler's 240/280 W budget. Keep arbitrary initial hop/extra timers
    # in the A part until a source proof explicitly removes them.
    return direction(prone(s))
def instrument(s):
    c=r'''
long long top[201]{},bankhit[201]{};
int vBest[201]{},yBest[201]{},uGoal[201]{};
inline bool touch(int x,int y){
    return (x>=109&&x<=139&&y==80)||((x==108||x==140)&&y>80&&y<=106);
}
void meter(int x,int y,Sky a){
    if(!touch(x,y))return;
    if(y==80)top[day]++;else bankhit[day]++;
    vBest[day]=max(vBest[day],int(a.r));
    yBest[day]=max(yBest[day],160-y);
    if(a.charged)uGoal[day]=max(uGoal[day],160-y);
}
'''
    return overlay(s,[
     ('Tank *src,',c+'\nTank *src,'),
     ('    K key=address(x,y,q,a,0);','    meter(x,y,a);\n    K key=address(x,y,q,a,0);'),
     ('        for(auto j:trans)cout','''        cout<<top[day]<<" "<<bankhit[day]<<" "<<vBest[day]<<" "<<yBest[day]<<" "<<uGoal[day]<<" ";
        for(auto j:trans)cout''')])
def base(label=None,n=75,kind='D',mode=320):
    s=static4(kind)
    if label:s=pcode(s,label)
    return Scheme('4'+kind,n,mode,compact(s))
def scout(p,title,prev=None,hist=False,sense=True,timeout=275):
    with tempfile.TemporaryDirectory(dir=R)as tmp:
        w=Path(tmp);m=w/'board'
        m.write_bytes(desk().encode())
        t=time.time()
        try:
            x=compile(w,instrument(p.source)if sense else p.source)
            raw=wsl(x,m,str(p.ticks),str(p.mode),str(int(hist)),'-',prev or '-',timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            bad=R/('probe-'+str(time.time_ns())+'.log')
            bad.write_text(str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(bad.name,str(ex.stderr)[:500],str(ex.stdout)[-130:]);raise
        save=R/(title+'.out')
        need(not save.exists(),'new recording')
        save.write_bytes(raw.encode())
        a=[list(map(int,r.split()))for r in raw.splitlines()if r[0].isdigit()]
        first=[min([p[0]for p in a if p[i]]or[0])for i in [15,16,19]]if sense else[]
        print(title,round(time.time()-t,1),raw.splitlines()[-1][:53],max(v[1]for v in a),
              sum(v[1]for v in a),first,flush=True)
        if hist:peek(save)
        return raw
if __name__=='__main__':scout(base(n=int(sys.argv[1]),kind=sys.argv[2]),sys.argv[3])
~~~~~~

<a id="src-downstream-py"></a>
## downstream.py

[回到本节](README.md)

~~~~~~python

"""Vertical continuation with no pending climb-hop passenger, both for
takeoff at phase 0, and for a later first possible effect of a live car."""
from rails import *
def moves():
    product(False)
    from transport import arcs5
    # Up to the stop after the 30th movement; no return.
    d=[]
    for i in range(rank(31,0,0,0,0)):
        s=code(i)
        for k,*z in arcs5(s,min(30,s[0]+2)):d.append([rank(*k),*z])
        d.append([-1]+[0]*8)
    return np.array(d,dtype='<i4')
def alt():
    # At every elapsed date r, offer either i=0 at the beginning (relative
    # phase bound), or any phase with any future steps (absolute envelope).
    return overlay(page('threshold.cc'),[
        ('vector<int> a((m+1)*layer),b(a.size());','vector<int> a(31*layer),b(a.size());'),
        ('t=r-1;t>=0;t--','t=0;t<r;t++'),
        ('i<(t+1)*layer;i++','i<31*layer;i++'),
        ('if(v.target>=(t+2)*layer)continue;',''),
        ('if(t==m-1&&at!=e.size())','if(at!=e.size())'),
        ("for(int j=0;j<138;j++)cout<<' '<<a[12*138+j];","""for(int j=0;j<138;j++){
             int k=547000;
             for(int phase=0;phase<=30;phase++)k=min(k,a[phase*layer+j]);
             cout<<' '<<k;
        }""")])
def phase0():
    return inject(page('threshold.cc'),'a[12*138+j]','a[j]')
def shoot(body,e):
    with tempfile.TemporaryDirectory(dir=R)as tmp:
        p=Path(tmp);m=p/'steps';m.write_bytes(e.tobytes())
        c=compile(p,body);out=wsl(c,m,'27')
        a=[list(map(int,row.split()))for row in out.splitlines()]
        need(len(a)==28 and all(t[0]==i and len(t)==139 for i,t in enumerate(a)),'rate')
        return [r[1:]for r in a]
def build():
    x=packed();y=moves()
    a=shoot(phase0(),x);b=shoot(alt(),y)
    for z in (a,b):need(all(1<=v<=QH for r in z for v in r) and
             all(all(u>=v for u,v in zip(s,t))for s,t in zip(z,z[1:])),'monotone fees')
    need(all(v>=u for q,w in zip(a,read(R/'vertical.json')['rows']) for v,u in zip(q,w)),'no unpaid pointer')
    return dict(arcs=[len(x),len(y)],modes=[a,b])
@lru_cache(None)
def tariffs():
    a=read(R/'rates.json')['modes']
    amounts=',\n'.join('{'+',\n'.join('{'+','.join(map(str,w))+'}'for w in level)+'}'for level in a)
    return 'constexpr int table2[2][28][138]={'+amounts+'};\n'
if __name__=='__main__':
    ans=build()
    p=R/'rates.json';keep(p,ans,not p.exists())
    for b in [read(R/'vertical.json')['rows']]+ans['modes']:
        print([next((j for j,row in enumerate(b)if row[a*6+1+3*d]<=h),28) for a,d,h in [(11,1,473000),(11,0,492000),(14,0,492000),(11,1,453000)]])
~~~~~~

<a id="src-escrow-py"></a>
## escrow.py

[回到本节](README.md)

~~~~~~python

from amber import *
from downstream import tariffs
def quarantine(s):
    a=overlay(s,[
        ('int gate(int y,int q,Sky a){',tariffs()+'''int gate(int y,int q,Sky a,bool pending,bool late){'''),
        ('while(first<=27&&cost[first][phase]>h)first++;', '''while(first<=27&&(pending?cost[first][phase]:table2[late][first][phase])>h)first++;'''),
        ('req(b.kick<=6,"delay age");','''req(!(b.kick&8),"delay age");
    if(q==C&&(x==108||x==140)&&y>80&&y<=106)b.kick|=16;'''),
        ('    a.kick&=7;', '''    bool pending=a.kick&16;
    a.kick&=23;'''),
        ('''    if(a.kick==6){deliver(gate(y,q,a));return;}
    if(!permitted(x,y,q,a))return;
    if(a.kick){''','''    if((a.kick&7)>=6){
        bool late=(a.kick&7)==7;
        if(!pending&&(y<=63||(y<=71&&(q==U||q==B)))){
            a.kick=7;
            dst->put(address(x,y,q,a,0),a,parent);
        }else{
            req(!pending||!late,"missed a moving platform");
            deliver(gate(y,q,a,pending,late));
        }
        return;
    }
    if(!permitted(x,y,q,a))return;
    if(a.kick&7){'''),
     ('Sky b=a;b.kick=1;', 'Sky b=a;b.kick|=1;')])
    return a
rules['shadow']=r'''
    if(day<=11){
       flags|=63+4096;
       if(channel>780)key|=K(min(63,(channel-775)/23))<<57;
    }else if(x<=132&&y>119){
       flags|=3+128;
       if(channel>825)flags|=4+8+32;
    }
    if(y<=124){
       flags|=7+128;
       if(x<148){
          flags|=8+4096;
          key|=K(a.high?a.high:15+int(a.attack))<<57;
          if(y<106&&x>=76)flags|=16;
       }
    }
'''
def shadow(label='shadow',n=72):
    return unit(label,n,change=quarantine)
if __name__=='__main__':build4('bronze',shadow(),'coal')
~~~~~~

<a id="src-film-py"></a>
## film.py

[回到本节](README.md)

~~~~~~python

"""Original 4 active calls and a real moving-car variant, never spliced states."""
from thrust import *
from collections import Counter
import numpy as np,random
g=video.g;sim=g.sim
raw=sim.expand(g.ROW[3]);start=video.game('4')
def pose(p):
    r=video.S.real(p);r[0]-=736;r[1]+=552
    return r
def first_pose():
    p=next(q for q in read(start)['entities']if q['type']=='Celeste.Player')
    return pose({**p['f'],'StateMachine.State':next(c['f']['state']for c in p['c']if c['type']=='Monocle.StateMachine')})
def query(row):
    return dict(inputs=sim.compress(row),player=True,time=True,stop_on_room=False,rows='last',track=['ZipMover'])
def car(z):
    return z['tracked']['Celeste.ZipMover@4#2']
def collect():
    actual=sim.expand(g.join(g.ROW))
    i=read(start)['frame']-read(g.START)['frame']
    control=raw[:48]+['L']*20+['']*25
    r,m=g.runs([dict(inputs=sim.compress(q),time=True,stop_on_room=False,track=['ZipMover'])
        for q in [actual,actual[:i]+control]])
    need(r['time']==2887*170000 and m['frames'][:i]==r['frames'][:i] and r['times'][i-1]==407*170000,'roots')
    def time_idx(j):return r['times'][i+j-1]//170000-407
    need(len(raw)==91 and time_idx(len(raw))==82 and time_idx(len(raw)+40)==122,'prices')
    d=[int(r0['frame'])for r0 in [read(g.START),read(start)]]
    need(d[1]==d[0]+i and [d[1]+91,'room','3b']in r['events']and [d[1]+131,'entered','3b']in r['events'],'gates')
    need(all(u[1:]==[848,-472]for u in car(r) if u[0]<=d[1]+91),'stationary mission')
    poses=[[m['times'][w[0]-d[0]-1]//170000-407,*w[1:]]for w in car(m)]
    need(next(u for u in poses if u[1]!=848)==[65,849,-472]and
      next(u for u in poses if u[2]!=-472)==[69,853,-473],'motion')
    moves=['','R','L','U','D','K','G,J','J','G','X','Z','U,X','R,U,Z','R,X','L,D,X','R,D,X',
           'R,G,J,K','L,G,J,K','R,G','L,G','D,G','U,G','L,D,G,J','R,K','L,K','U,K','R,Z,J','L,X','L,U,X',
           'U,G,K','R,U,G','L,U,G','R,D,G,K,J','J,K']
    req=[];orders=[]
    for j,u in enumerate(raw):
        t=time_idx(j+1)
        if t==time_idx(j):continue
        for h,k in enumerate(dict.fromkeys([u]+moves)):
            orders.append(('master',j,t,h))
            req.append(query(raw[:j]+[k]))
    for j in range(1,len(control)+1):
        orders.append(('motor',j-1,m['times'][i+j-1]//170000-407,0))
        req.append(query(control[:j]))
    tr=dict(master=[first_pose()],motor=[first_pose()])
    old={};stops=Counter();ride=[]
    for shape,task,q in zip(orders,req,video.bat('4',req),strict=True):
        name,j,t,h=shape
        if not h:
            need(q['frames'][-1]==(r if name=='master'else m)['frames'][i+j] and q['time']==t*170000,'calibrated')
        if name=='motor':
            if t<len(tr[name]):continue
            p=q['player'];x,y=p['Position']
            a=car(q)[-1]
            ride.append([t,x,y,*a[1:],*p['Speed'],p['StateMachine.State'],p['Dashes'],
                         p['climbTriggerDir'],*p['currentLiftSpeed'],*p['lastLiftSpeed']])
        if q['stop']=='death':stops['death']+=1;continue
        need(q['time']==t*170000,'clock')
        u=q['player'];z=pose(u)
        src=tr[name][t-1]
        if not h:
            need(t==len(tr[name]),'ordered')
            tr[name].append(z)
        if name=='motor'and t>60:continue
        if q['transitioning']:
            need(z[1]<=5,'top')
            stops['exit']+=1
        if any(c[1:]!=[848,-472]for c in car(q)):stops['moved']+=1;continue
        old.setdefault(tuple(src+z),(name,t,j,h,task['inputs']))
    need(len(tr['master'])==83 and ride[54][1:3]==[855,-472]and ride[60][1:3]==[866,-472],'touch')
    meta,b,idx=video.S.summarize(old,len(orders),stops)
    meta.update(carDates=poses,origin=sh(start),official=tr['master'],motor=ride,choice=sim.compress(control))
    return meta,b,idx
def body(write=False,fresh=False):
    if write or fresh:
        s,d,a=collect()
        keep(R/'signals.json',[s,a],write)
        if write:(R/'signals.rows').write_bytes(d)
    meta,orders=read(R/'signals.json')
    bits=(R/'signals.rows').read_bytes()
    need(meta['hash']==hashlib.sha256(bits).hexdigest() and meta['origin']==sh(start)and
        meta['source']==list(map(sh,[g.START,g.EXE,g.MOVIE])),'replay')
    table=np.fromstring(bits.decode(),sep=' ',dtype=np.int32).reshape(-1,71)
    rows=[[o[1],0,*z[1:].tolist()]for o,z in zip(orders,table,strict=True)]
    return meta,rows
def test(rows,src):
    stats={}
    with tempfile.TemporaryDirectory(dir=R)as tmp:
        v=Path(tmp);m=v/'map';m.write_bytes(desk().encode())
        p=v/'probe';p.write_bytes(''.join(' '.join(map(str,[j,*a]))+'\n'for j,a in enumerate(rows)).encode())
        for name,q in src.items():
            try:
                exe=compile(v,video.probe_code(q.source))
                w=wsl(exe,m,p,str(q.mode),'extra')
            except subprocess.CalledProcessError as e:
                print(str(e.stderr)[:230])
                (R/f'compile-{time.time_ns()}.txt').write_text(str(e.stderr)+'\n'+str(e.stdout));raise
            if not w.startswith(f'tested {len(rows)} miss 0 '):
                ids=[int(l.split()[1])for l in w.splitlines()if l.startswith('miss ')]
                f=R/('fail-'+str(time.time_ns())+'.json')
                keep(f,dict(source=q.source,group=name,ids=ids,bad=[rows[i]for i in ids[:60]],report=w),True)
                print(f.name,len(ids),w[:450]);raise ValueError('drift')
            stats[name]=w.strip()
    return stats
if __name__=='__main__':
    m,a=body('save'in sys.argv)
    print(len(a),m['paths'],m['stops'],flush=True)
    print(test(a,dict(fixed=unit(n=72),weak=lift4())))
~~~~~~

<a id="src-flock-py"></a>
## flock.py

[回到本节](README.md)

~~~~~~python

"""Sensor controls for timing and all six lag reads. No synthetic starts."""
from boots import *
from clasp import *
from film import test as check_moves
need(check_moves.__module__=='film','intended coverage checker')
def stress(n=1350):
    src=read(start)['frame']
    dirs=['L','R','','L,G','R,G','L,U','R,U','U','R,D','L,D','D']
    buttons=['G,J','G,J,K','X','Z','X,J','J','K','G','D','']
    rng=random.Random(490227)
    def rand():return ','.join(v for v in (rng.choice(dirs),rng.choice(buttons)) if v)
    trials={}
    for i in range(n):
        p=raw[:rng.randint(0,len(raw)-3)]
        for j in range(rng.randint(1,4)):p+=[rand()]*rng.randint(1,17)
        trials.setdefault(tuple(p),rand())
    for off in (0,6,12,16,20,29,34,39,42,48,56,63,70):
        for z in ('R,G,J','R,U,Z','L,G','R,G','R','L,U,X','R,D,X','R,J','R,D','R,X','R,U,G'):
            for t in (2,4,5,10,14,18,27,37):
                trials.setdefault(tuple(raw[:off]+[z]*t),rand())
    jobs=[query(a)for p,b in trials.items() for a in (list(p),list(p)+[b])]
    ans=iter(video.bat('4',jobs))
    seen={};moves=0;candidate=0
    for i,v in enumerate(trials):
        t,q=next(ans),next(ans)
        if any(z['room']!='4' or z['stop']!='done'or z['transitioning']for z in [t,q]):continue
        if t['time']==q['time']:continue
        # Exclude even fractional motion onset. Also avoid a stale lift.
        if any(p[0]<src or p[1:]!=[848,-472]for p in car(q))or any(
              z['player'][f]!=[0,0] for z in (t,q)for f in ('lastLiftSpeed','currentLiftSpeed')):
            moves+=1;continue
        need(t['time']+170000==q['time'],'adjacency')
        tr=q['time']//170000
        u,w=pose(t['player']),pose(q['player'])
        # A full recording just before a first antenna hit is always stationary.
        if tr>=145:continue
        if (u[0]==108 or u[0]==140)and 80<u[1]<=106:candidate+=1
        seen.setdefault(tuple([tr,0,*u,*w]),jobs[i*2+1]['inputs'])
    return dict(trials=len(trials),moving=moves,side=candidate,inputs=list(seen.values()),rows=[list(x)for x in seen])
def loaded(save=False,full=False):
    f=R/'extra.json'
    if save or full:keep(f,stress(),save)
    e=read(f)
    m,a=body(fresh=save or full)
    t=exercise(films=save or full)
    return m,t,e,a+t['rows']+e['rows']
def expanded(rows):
    z=pad(rows)
    # The byte formerly used for springs is kept fixed. It is no longer a
    # numeric upper bound; it's the start of the phase machine, as for samples.
    for r in z:r[33]=0
    return z
if __name__=='__main__':
    m,t,e,p=loaded('save'in sys.argv)
    print(len(p),e['trials'],e['moving'],e['side'],flush=True)
    print(check_moves(expanded(p),dict(raw=unit(n=72),seal=brace())))
~~~~~~

<a id="src-fresh-py"></a>
## fresh.py

[回到本节](README.md)

~~~~~~python
# Exact copies of our antecedent transitions; checked by rails.product()
M=10**8
D=[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 7, 7, 8, 8]
def lift(h,e):
    _,dz,pmax,lag,cond,cap,h0,v,ceiling=e
    g=max(h,min(h+dz,pmax))
    if g<cond:return 0
    u=min(g,cap)+lag
    if u<h0:return 0
    return min(u+v,ceiling)
def arcs5(k,maxi,mode=0):
    i,w,a,b,c=k
    weak=a==23
    if weak:a=11
    fixed=a>12
    if fixed:a-=12
    for j in range(i,min(i+2,maxi)+1):
        delta=1000*(D[j]-D[i])
        push=474000+D[j]*1000
        lag=delta if w else 0
        r=max(0,w-1)
        power=(2368 if j else 2001)if weak else(3201 if j else 3000)
        speed=4001 if a!=10 and a!=11 else power
        n=1 if a==12 else (a+13 if fixed and a<10 else min(11,a+1))
        if weak:n=23
        options=[(b,0,M)]
        if not b and 5<=a<=11 and (c==2 or mode&1):
            options.extend([(1,0,409000),(1,472000,473000+1000*D[j]),(1,480000,481000)])
        for tank,cond,cap in options:
            def send(q,h,s,d):return (q,delta,push,lag,cond,cap,h,s,d)
            if a==11 and tank:
                # If this very read reloads on high support there is no
                # drift on F0. No west movement to a higher plate at F4.
                u=(j,r,12 if cond and not (mode&2) else 0,0,2)
                yield send(u,0,0,M)
                if u[2]!=12:yield send(u,465000,1000,481000)
            dst=(j,r,n,tank,0)
            warm=(j,r,n,tank,1)
            hot=(j,r,n,tank,2)
            fast=a!=11 and not (fixed and a==10)
            if fast:
                yield send(hot,0,speed,M)
                yield send(hot,465000,speed+1000,481000+speed)
                if not fixed and (a!=12 or mode&2):yield send(hot,474000,speed+6000,481000+speed)
            else:
                yield send(dst,0,speed,M)
                yield send(dst,465000,speed+1000,481000+speed)
                # Non-rising after a normal read. Permit the free climb
                # alignment only from a nonnegative source. A rising
                # actor in Climb does not enter Climb a second time.
                yield send(warm,0,1000,M)
                yield send(warm,465000,2000,482000)
                if c:
                    u=2001 if c==2 else 0
                    yield send(hot,0,u,M)
                    yield send(hot,465000,1000,481000)
                # Bonk: low ceilings paid in full up to g=460; all
                # higher static undersides at -488 or higher (g>=477).
                yield send(hot,0,speed,460000)
                for need0,top in [(477000,477000),(482000,M)]:
                    yield send(hot,need0-speed,speed,top)
                    yield send(hot,max(465000,need0-speed-1000),speed+1000,min(top,481000+speed))
            yield send((j,12,n,tank,0),0,2001,473000+1000*D[j]+2001)
def threshold(e,y):
    _,delta,push,lag,cond,cap,level,add,end=e
    b=max(level,y-add)-lag
    if end<y or b>cap:return None
    needed=max(b,cond)
    return max(1,needed-delta if needed<=push else needed)
~~~~~~

<a id="src-geometry-py"></a>
## geometry.py

[回到本节](README.md)

~~~~~~python

"""Solid, slat and car premises in the original 4 grid."""
from crane import *
from collections import Counter
from functools import lru_cache
def proofs():
    data=read(video.game('4'))
    a=atlas()[1]['4'];st=atlas()[2]['4']
    need(a['spawns']==[[776,-392]] and not a['triggers'] and
      data['level']['bounds']==[736,-552,320,180]and not st['disableDownTransition']
      and not st['space']and not st['underwater'] and st['windPattern']=='None','world')
    front=cert('landmarks')
    need(front['projection']['4']==['3','3b']and front['conditionedRoof']['4']['ok'] and
        front['firstFrontiers']['4']==[dict(source='3',dest='4',mode='U',floorX=[[764,788]],
                               readyFloorY=[-377,-377],integerProvedBeforeThisFirstGate=True)],'receiver')
    e=a['entities']
    need(Counter(q['type']for q in e)==dict(jumpThru=2,spikesRight=1,zipMover=1,spikesLeft=2,spikesUp=1,wire=2),'actors')
    m,=[q for q in e if q['type']=='zipMover']
    need([m['x'],m['y'],m['width'],m['height'],m['nodes']]==[848,-472,24,16,[[920,-480]]],'cab')
    slots=[]
    for rec in data['entities']:
        if rec['type']not in ('Celeste.Spikes','Celeste.ZipMover','Celeste.JumpthruPlatform'):continue
        j=rec['f'];x,y=j['Position'];c=j['collider']
        need(j['Collidable']and c['$col']=='Hitbox','shape')
        slots.append((x-736+c['pos'][0],y+552+c['pos'][1],c['w'],c['h']))
    need(sorted(slots)==sorted([(16,112,3,32),(221,32,3,32),(69,96,3,32),(80,109,16,3),
                            (24,160,32,5),(80,72,16,5),(112,80,24,16)]),'entities')
    t=data['solids'];ff=t['rows']
    need(t['origin']==[704,-584]and t['cellsX']==48 and t['cellsY']==31 and
        t['cellWidth']==t['cellHeight']==8 and world(4).splitlines()[-33:-3]==[w[1:-1]for w in ff[1:]],'crop')
    @lru_cache(None)
    def free(x,y,h):
        return all(ff[j][k]=='0'for j in range((y-h+32)//8,(y-1+32)//8+1)
                  for k in range((x-4+32)//8,(x+3+32)//8+1))
    @lru_cache(None)
    def rock(x,y,h):return not free(x,y,h)or(108<x<140 and y>80 and y-h<96)
    def board(x):return 160 if 21<=x<=59 else 72 if 77<=x<=99 else 280
    for j,r in enumerate(desk().splitlines()[-33:-3]):
        for k,v in enumerate(r):need(rock(8*k-20,8*j-16,6)==(v=='1'),'foreground')
    # wall tube 3 and interior tube 4
    last=cert('tumbler')['geometry']['after'][1]
    need(last==[764,788,-391,-357,1890],'scope')
    for h in (6,11):
        for y in range(161,176):
            for x in range(24,57):need(rock(x,y,h)==(not 28<=x<=52),'collar')
    scan=drop=align=0;slip=0;down=0
    squares=[];blocked=0
    for y in range(1,196):
        for x in range(4,317):
            py=board(x)
            for h in (6,11):
                if rock(x,y,h):continue
                scan+=1
                if x<80 and y>180:
                    need(0<=y-184+12-h/2<180 and not rock(x,y+4,h),'drop')
                    down+=1
                else:need(12<=x<=308,'border')
                need(rock(x,y+1,h)==rock(x,y+1,6),'support')
                if py<y<py+5+h:
                    slip+=1
                    blocked+=int(rock(x,y-1,h))
                    if y<=py+6:
                        align+=1
                        need(all(not rock(x,r,h)for r in range(py,y)),'align')
                    for L,T,W,H0 in slots:
                        if H0 not in (3,32):continue
                        need(x+4<=L or x-4>=L+W or py>=T+H0+11 or y<=T,'blocker')
                if y==py or rock(x,y+1,h):
                    if h==6 and rock(x,y,11):squares.append([x,y])
                    for s in (-1,1):
                        for i in (1,2,3,4):
                            z=x+s*i
                            if board(z)==y or rock(z,y+1,h):continue
                            need(all(not rock(x+s*q,y,h)for q in range(1,i+1)),'corner')
                            drop+=1
    point=0
    for x,probe in [(108,112),(140,135)]:
        for y in range(89,107):
            need(112<=probe<136 and
                any(80<=y-d<96 for d in (7,11)),'no hop')
            need(free(x,y,11)and all(free(x+i,y,11)for i in (-1,1,-2,2)),'air')
            point+=1
    # Red delay columns must be unreachable in every stage.
    need(all(rock(4,y,6)for y in range(25,68)),'reserve')
    return dict(slots=slots,grid=hashlib.sha256(desk().encode()).hexdigest(),receiver=last,
                poses=scan,drop=drop,slat=slip,blocked=blocked,align=align,duck=squares,down=down,point=point)
if __name__=='__main__':print(proofs())
~~~~~~

<a id="src-grapple-py"></a>
## grapple.py

[回到本节](README.md)

~~~~~~python

"""Differentiate fresh grips and real opportunities for a car-follow pointer.
kick now encodes this disjunction, not a player timer from the engine."""
from line import *
rules['anchor']=r'''
    if(day<=10){
       flags|=63+4096;
       key|=K(min(63,max(0,channel-660)/24))<<57;
    }else if(x>=40&&x<142&&y>=109){
       flags|=7+128+8;
       if(channel>=735)flags|=32;
       if(x>=87&&y<126)flags|=16;
    }else if(y<=108){
       flags|=7+128;
       if(x<=142&&x>=62&&y>=64)flags|=8+16;
       if(a.high)key|=K(a.high)<<57;
       else if(a.attack)key|=K(16+int(a.attack))<<57;
       else if(x>=86&&x<=121&&y>=75&&y<=109)
          key|=K(36+min(27,max(0,int(a.d)+1800)/200))<<57;
    }
'''
def tighten(s):
    return overlay(s,[
      ('if(flags&4096)key|=', 'if((flags&4096)&&q!=C)key|='),
      ('    a.kick&=23;', '    a.kick&=247;'),
      ('if(q==C&&(x==108||x==140)&&y>80&&y<=88)b.kick|=16;', ''),
      ('void prepare(int x,int f,int q,Sky a){','''void prepare(int x,int f,int q,Sky a){
    if(q!=C)a.kick&=31;'''),
      ('prepare(pos,y-i,C,w);','''w.kick|=32;
                prepare(pos,y-i,C,w);'''),
      ('s.u=45*YS+2;s.d=80*YS+1;','''unsigned age=s.kick>>5;
    bool locked=age&&age<=5;
    s.kick=(s.kick&31)|((age?min(age+1,6u):0u)<<5);
    s.u=locked?0:45*YS+2;s.d=80*YS+1;'''),
      ('    if((x==108||x==140)&&y>88&&y<=101)return;', '''    if(locked)return;
    if((x==108||x==140)&&y>88&&y<=101)return;
    if((x==108||x==140)&&y>80&&y<=88)s.kick|=16;'''),
      ('a.fresh(130*XS);a.zap();a.leg=1;', '''a.fresh(130*XS);a.zap();a.leg=1;
        if(x==108&&y>80&&y<=106)a.r=40*XS;
        if(x==140&&y>80&&y<=106)a.l=40*XS;''')
    ])
def price4(rule='anchor',n=72):
    z=lift4(n,rule)
    return Scheme(z.tag,z.ticks,z.mode,tighten(z.source))
if __name__=='__main__':build4('grip',price4(),'rail')
~~~~~~

<a id="src-judge-py"></a>
## judge.py

[回到本节](README.md)

~~~~~~python

"""Independently price all actions from every starting class below each bound."""
from rails import *
def forward(data,edges):
    with tempfile.TemporaryDirectory(dir=R)as tmp:
        d=Path(tmp);m=d/'arcs';b=d/'launch'
        m.write_bytes(edges.tobytes())
        def emit(u):b.write_bytes(''.join(' '.join(map(str,row))+'\n'for row in u).encode())
        exe=compile(d,page('ahead.cc'))
        emit(data)
        got=wsl(exe,m,b,'27',timeout=40)
        rows=[list(map(int,l.split()))for l in got.splitlines()]
        need([r[0]for r in rows]==list(range(28))and all(u[1]>0 for u in rows),'predecessors')
        wrong=[list(q) for q in data]
        wrong[21][11*6+2]+=1
        emit(wrong)
        try:wsl(exe,m,b,'27',timeout=40)
        except subprocess.CalledProcessError as ex:
            need(ex.returncode==10 and ex.stderr.startswith('leak: 21 '),'mutant')
            return dict(checks=rows,mutant=ex.stderr.strip())
        raise ValueError('accepted t21+1')
def certify():
    used=read(R/'vertical.json')
    ar=packed()
    need(used['hash']==hashlib.sha256(ar.tobytes()).hexdigest()and used['size']==len(ar),'moves')
    return forward(used['rows'],ar)
if __name__=='__main__':
    z=certify();print(z['checks'][-1],z['mutant'])
~~~~~~

<a id="src-lanes-py"></a>
## lanes.py

[回到本节](README.md)

~~~~~~python

"""Independently verify both no-pointer tariffs from all launch classes."""
from downstream import *
def all_live():
    a=overlay(page('ahead.cc'),[
        ('int size=step*(n+1);','int size=step*31;'),
        ('p<n*step;', 'p<size;'),
        ('states[12*138+i]=bound-1;', 'for(int phase=0;phase<31;phase++)states[step*phase+i]=bound-1;'),
        ('if(next.target/step<=day+1)','')
    ])
    return a
def zero():
    return inject(page('ahead.cc'),'states[12*138+i]=bound-1;', 'states[i]=bound-1;')
def forward_check(a,b,c):
    with tempfile.TemporaryDirectory(dir=R)as tmp:
        p=Path(tmp)
        exe=compile(p,a);g=p/'edges';h=p/'prices'
        g.write_bytes(b.tobytes())
        h.write_bytes(''.join(' '.join(map(str,row))+'\n'for row in c).encode())
        try:out=wsl(exe,g,h,'27',timeout=60)
        except subprocess.CalledProcessError as ex:
            f=R/('broken-'+str(time.time_ns())+'.txt');f.write_text(str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(f,ex.stderr[:380]);raise
        ans=[list(map(int,t.split()))for t in out.splitlines()]
        need(len(ans)==28 and all(x[0]==i and x[1]>=1 for i,x in enumerate(ans)),'duration')
        return ans
def pay():
    m=read(R/'rates.json')
    one=packed();two=moves()
    need([len(one),len(two)]==m['arcs'],'frames')
    return [forward_check(zero(),one,m['modes'][0]),forward_check(all_live(),two,m['modes'][1])]
if __name__=='__main__':print([t[-1]for t in pay()])
~~~~~~

<a id="src-line-py"></a>
## line.py

[回到本节](README.md)

~~~~~~python

from thrust import *
rules['rail']=r'''
    if(day<=10){
       flags|=63+4096;
       if(channel>=720)key|=K(min(63,(channel-700)/22))<<57;
    }else if(x>38&&x<=150&&y>108){
       flags|=7+8+128;
       if(channel>810){
          flags|=32;
          if(channel>1040)key|=K(min(63,(channel-1020)/23))<<57;
       }
    }else if(y<=108){
       flags|=3+4+128;
       if(x>61&&x<143)flags|=8+4096;
       if(x>85&&x<143&&y>71)flags|=16;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
def rail(n=72):return lift4(n,'rail')
if __name__=='__main__':build4('rail',rail(),'bronze')
~~~~~~

<a id="src-motioncheck-py"></a>
## motioncheck.py

[回到本节](README.md)

~~~~~~python

"""Check the delayed handoff on the ledger itself, not just unlabelled poses."""
from flock import *
def witness():
    m,_=body()
    word=sim.expand(m['choice'])
    jobs=[query(word[:j])for j in range(1,len(word)+1)]
    it=video.bat('4',jobs)
    states={};motions={}
    for j,r in enumerate(it):
        p=r['player'];tm=r['time']//170000
        if 50<=tm<=65:
            states[tm]=pose(p);motions[tm]=p['currentLiftSpeed']
    need(states[55][:2]==[119,80] and states[61][:2]==[130,80]
        and all(motions[t]==[0,0]for t in range(50,62)),'first position')
    return states
def controls(sources):
    stages=witness();rows=[]
    for t in range(55,61):
        x=[t,0,*stages[t-1],*stages[t]]
        x[33]=t-55;x[68]=t-54
        rows.append(x)
    tag=check_moves(rows,sources)
    # Demand a positive clock transaction for the actual handoff day. At
    # age six there are no usual stationary successors on this branch.
    case=[61,0,*stages[60],*stages[61]]
    case[33]=6
    charged=stages[61];need(charged[29]==1 and charged[2]==0 and charged[6]>=0,'motion')
    h=1000*(552-charged[1])+(max(0,2*charged[9]-3600)*1000+3599)//3600
    with tempfile.TemporaryDirectory(dir=R)as tmp:
        d=Path(tmp);p=d/'plate';f=d/'stage'
        f.write_bytes(desk().encode());p.write_bytes(('0 '+' '.join(map(str,case))+'\n').encode())
        bills={}
        for label,q in sources.items():
            weak='paid[3]' in q.source
            k=23 if weak else 11
            z=read(R/'sail.json')[0]if weak else read(R/'vertical.json')['rows']
            fee=next((j for j,row in enumerate(z)if row[k*6+5]<=h),28)
            src=video.probe_code(q.source)
            a=src.index('        if(w.y<=EV)')
            end=src.index('        if(!ok)',a)
            src=src[:a]+'''        for(auto& v:dst->z){
            int x=X(v.id), y=Y(v.id);
            req(delay(x,y),"ordinary leak");
            cout<<"delay "<<y-32<<"\\n";
            if(x==4&&y-32<='''+str(fee)+''')ok=true;
        }
'''+src[end:]
            out=wsl(compile(d,src),f,p,str(q.mode))
            delays=sorted(int(v.split()[1])for v in out.splitlines()if v.startswith('delay '))
            need(delays and out.splitlines()[-1]=='tested 1 miss 0 terminal 0','quote '+str(delays))
            bills[label]=[h,fee,delays]
    return dict(rows=rows,seal=case,dates=tag,bills=bills)
if __name__=='__main__':
    z=controls(dict(plain=unit(n=72),latest=brace()))
    print(z['bills'])
~~~~~~

<a id="src-palm-py"></a>
## palm.py

[回到本节](README.md)

~~~~~~python

from clasp import *
def face(s):
    return inject(s,'if(!rock(x+d*2,y-i,1))continue;','''if(!rock(x+d*2,y-i,1))continue;
                if((k&&a.r<0)||(!k&&a.l<0))continue;''')
rules['palm']=r'''
    if(day<=10){
        flags|=55+4096;
        key|=K(min(63,max(0,channel-650)/19))<<57;
    }else if(x>37&&x<157&&y>=70){
       flags|=7+8+128;
       if(y>=118){
          if(channel>810){
             flags|=32;
             key|=K(min(63,max(0,channel-775)/22))<<57;
          }
       }else if(x>=80){
          flags|=16+32+4096;
          if(a.attack)key|=K(a.attack)<<57;
          else if(a.high)key|=K(a.high+18)<<57;
          else key|=K(33+min(30,int(a.ay)/122))<<57;
       }
    }else if(y<80)flags|=7+128;
'''
def bank(n=67):
    a=brace('palm',n)
    return Scheme(a.tag,n,a.mode,face(a.source))
def slice4(key,n,write=False):
    p=key+'q'+str(n)
    c=crop(vault/(key+'.bin'),n);f=vault/(p+'.bin')
    if write:
        need(not f.exists(),'fresh time')
        f.write_bytes(c)
    need(f.read_bytes()==c,'transfer')
    return p
if __name__=='__main__':build4('palm',bank(),slice4('clasp',67,True))
~~~~~~

<a id="src-rails-py"></a>
## rails.py

[回到本节](README.md)

~~~~~~python

"""Post-motion edges reused from the audited Beam tables.
Translate every (ride phase, follow budget, dash code, stock, support)
transition to an inverse threshold. No simulator or live game calls."""
from crane import *
import itertools
from functools import lru_cache
import numpy as np
QH=547000;MAX=27;M=10**8
steps=cert('baton')['rails']['phases']['8']
need(steps[0]==steps[1]and len(steps[0])==31,'trajectory')
def product(f):
    src=P/'beam3';j=cert('beam3')['files']
    a=['# Exact copies of our antecedent transitions; checked by rails.product()',
       'M=10**8','D='+repr(steps[0])]
    for k,start,end in [('motion4.py','def lift(',None),
                        ('springless.py','def arcs5(','def compute('),('dual4.py','def threshold(','def forward(')]:
        p=src/k
        need(j[k]==sh(p),'arcs')
        w=p.read_text(encoding='utf8')
        a.append(w[w.index(start):w.index(end)if end else None].strip())
    t=('\n'.join(a)+'\n').encode()
    p=R/'transport.py'
    if f:
        need(not p.exists(),'already present')
        p.write_bytes(t)
    need(p.read_bytes()==t,'transitions')
def rank(i,w,a,b,c):
    return (((i*13+w)*23+a)*2+b)*3+c
def code(i):
    i,c=divmod(i,3);i,b=divmod(i,2);i,a=divmod(i,23);j,w=divmod(i,13)
    return j,w,a,b,c
def packed():
    product(False)
    from transport import arcs5
    g=[]
    for i in range(rank(MAX,0,0,0,0)):
        s=code(i)
        need(rank(*s)==i,'index')
        for v in arcs5(s,min(MAX,s[0]+2)):
            k,*z=v
            g.append([rank(*k),*z])
        g.append([-1]+[0]*8)
    a=np.array(g,dtype='<i4')
    need(len(a)>100 and np.all((a[:,0]==-1)|((a[:,0]>=0)&(a[:,0]<rank(MAX+1,0,0,0,0)))),'successor')
    return a
def execute():
    events=packed();n=len(events)
    with tempfile.TemporaryDirectory(dir=R)as tmp:
        p=Path(tmp)
        f=p/'moves';f.write_bytes(events.tobytes())
        x=compile(p,page('threshold.cc'))
        t=wsl(x,f,str(MAX),timeout=100)
    r=[list(map(int,line.split())) for line in t.splitlines()]
    need(len(r)==MAX+1 and all(row[0]==i and len(row)==139 for i,row in enumerate(r)),'calendar')
    need(all(max(row[1:])<=QH and min(row[1:])>0 for row in r),'finite')
    need(all(all(u>=q for u,q in zip(a[1:],b[1:]))for a,b in zip(r,r[1:])),'deadline')
    return dict(hash=hashlib.sha256(events.tobytes()).hexdigest(),size=n,rows=[v[1:] for v in r])
@lru_cache(None)
def rates():
    z=read(R/'vertical.json')
    table=',\n'.join('{'+','.join(map(str,v))+'}'for v in z['rows'])
    return 'constexpr int cost[28][138]={'+table+'};\n'
def test():
    if not (R/'transport.py').exists():product(True)
    t=time.time()
    d=execute()
    print(len(d['rows']),d['size'],round(time.time()-t,2))
    keep(R/'vertical.json',d,not(R/'vertical.json').exists())
    for a in (0,2,10,11,13,18,22):
        for b in (0,1):
            print(a,b,[next((j for j,row in enumerate(d['rows'])if row[6*a+3*b+2]<=h),28)for h in [440000,472000,493000]])
if __name__=='__main__':test()
~~~~~~

<a id="src-sail-py"></a>
## sail.py

[回到本节](README.md)

~~~~~~python

"""Is there a high jump lease or pure-U action left?
When absent, normal updates until the next fresh dash cannot fly like a WB."""
from downstream import *
from lanes import forward_check,all_live,zero
import transport
def codegen(write=False):
    product(False)
    s=page('transport.py')
    s=overlay(s,[
      ('    fixed=a>12','    weak=a==23\n    if weak:a=11\n    fixed=a>12'),
      ('        power=3201 if j else 3000','        power=(2368 if j else 2001)if weak else(3201 if j else 3000)'),
      ('        options=[(b,0,M)]','        if weak:n=23\n        options=[(b,0,M)]')])
    z=R/'fresh.py'
    if write:
        need(not z.exists(),'law')
        z.write_bytes(s.encode())
    need(z.read_bytes()==s.encode(),'normalized edges')
def scal(a):
    return a.replace('*23','*24').replace('138','144')
def pos(i,w,a,b,c):return (((i*13+w)*24+a)*2+b)*3+c
def transitions(phase0):
    from fresh import arcs5 as transfer
    count=27 if phase0 else 31;op=[]
    for i in range(count):
        for w in range(13):
            for a in range(24):
                for b in (0,1):
                    for c in range(3):
                        k=(i,w,a,b,c)
                        for q,*v in transfer(k,min(i+2,30 if not phase0 else 27)):
                            op.append([pos(*q),*v])
                        op.append([-1,0,0,0,0,0,0,0,0])
    return np.array(op,dtype='<i4')
def fees(s,m):
    with tempfile.TemporaryDirectory(dir=R)as tmp:
        p=Path(tmp);f=p/'moves'
        f.write_bytes(m.tobytes())
        t=wsl(compile(p,scal(s)),f,'27')
    rows=[list(map(int,l.split()))for l in t.splitlines()]
    need(len(rows)==28 and all(v[0]==i and len(v)==145 for i,v in enumerate(rows)),'shape')
    return [v[1:]for v in rows]
def audit(build=False,write=False):
    codegen(not(R/'fresh.py').exists()and write)
    f=R/'sail.json';y=[];tests=[]
    mark=read(R/'rates.json')['modes']
    if not build and not write:known=read(f)
    for j,m in enumerate([transitions(True),transitions(False)]):
        p=[phase0(),alt()][j];q=[zero(),all_live()][j]
        for d in ([0,12]if not j else[0]):
            dn=mark[j] if not d else read(R/'vertical.json')['rows']
            if d:
                p=page('threshold.cc');q=page('ahead.cc')
            data=fees(p,m)if build or write else known[len(y)]
            need(all(f[:138]==src for f,src in zip(data,dn,strict=True)),'same ordinary')
            need(all(1<=z<=QH for row in data for z in row),'bounds')
            tests.append(forward_check(scal(q),m,data))
            y.append(data)
    keep(f,y,write)
    return tests
@lru_cache(None)
def prices():
    ans=read(R/'sail.json')
    norm=[a[:138]for a in ans[1]]
    need(norm==read(R/'vertical.json')['rows'],'old fee')
    cost=[]
    for m in ans:
        cost.append('{'+',\n'.join('{'+','.join(map(str,h))+'}'for h in m)+'}')
    return 'constexpr int paid[3][28][144]={'+',\n'.join(cost)+'};\n'
if __name__=='__main__':
    w=audit(True,'write'in sys.argv)
    print([q[-1]for q in w])
    for curve in read(R/'sail.json'):
        print([(t,[next((i for i,p in enumerate(curve)if p[6*k+1]<=t),28)for k in (11,23)]) for t in [446000,456000,466000,483000]])
~~~~~~

<a id="src-shuttle-py"></a>
## shuttle.py

[回到本节](README.md)

~~~~~~python

"""No direct phase privilege while still far away from the car.
Before the first possible effect one may use the stationary controller."""
from grapple import *
def early(s):
    # Apply the same straight-throat tests of Prism. Accounts also for
    # non-pure attacks of W by supplying the extra/I2 flags.
    s=intake(s)
    return inject(s,'if(b.hop)b.reverse(100*XS);','''if(b.hop){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }''')
def spread(s):
    return inject(s, 'if(!pending&&(y<=63||(y<=71&&(q==U||q==B)))){', '''
        bool west=(q==N||q==C)&&x<=97&&a.r<=180*XS&&a.wr[0]<=180*XS;
        bool high=(q==U||q==B)&&y<=(late?71:79);
        bool up=(q==N||q==C)&&a.d<=-901&&y<=(late?68:76);
        if(!pending&&(y<=(late?63:71)||high||up||west)){''')
rules['rigging']=r'''
   if(day<=12){
       flags|=63+4096;
       if(channel>654)key|=K(min(63,(channel-650)/19))<<57;
   }
   if(day>=13&&x>=53&&x<=138&&y>=65){
       flags|=7+128;
       if(y<=142){
          flags|=8+4096;
          if(x>88&&y<117)flags|=16;
          if(a.high)key|=K(a.high)<<57;
          else if(a.attack)key|=K(16+int(a.attack))<<57;
          else if(channel>=755)key|=K(35+min(28,max(0,channel-755)/40))<<57;
       }
   }
   if(y<65)flags|=15+128;
'''
def ship(rule='rigging',n=72):
    s=price4(rule,n)
    return Scheme(s.tag,n,s.mode,spread(early(s.source)))
if __name__=='__main__':build4('wind',ship(),'rail')
~~~~~~

<a id="src-signal-cc"></a>
## signal.cc

[回到本节](README.md)

~~~~~~cpp

// A red channel inside the solid left border represents a proven delay,
// NOT a player. Red channels are never filtered by inherited player cuts.
inline bool delay(int x,int y){return x==4&&33<=y&&y<=60;}
inline void deliver(int t){
    if(t==0){
        hit(~0u);
        if(victory<0){
            victory=parent; finalA=Sky{};finalA.tall();
            finalKey=address(4,32,N,finalA,0);
        }
    }else if(day+t<=stopAt){
        req(t>=1&&t<=28,"wait range");
        Sky p{};p.tall();p.clk=12;
        dst->put(address(4,32+t,N,p,0),p,parent);
    }
}
int gate(int y,int q,Sky a){
    // 11 is free normal, 0 direction not yet set. U/RU keep vertical
    // attack services in a separate phase as in Beam. Upward collisions
    // T/L may instead join the more permissive side branches.
    int k=q<=C?11:q==F?0:int(a.clk);
    if(q==B||q==U)k+=12;
    int phase=(6*k+3*a.charged+(a.d>=0?2:1));
    req(phase>=0&&phase<138,"motor class");
    int h=max(409000,1000*(552-y)+(max(0,2*int(a.ay)-Q)*1000+Q-1)/Q);
    int first=0;
    while(first<=27&&cost[first][phase]>h)first++;
    return first;
}
inline bool rider(int x,int y,int q,bool sliding){
    return (x>108&&x<140&&y==80)||
       ((x==108||x==140)&&y>80&&y<=106&&(q==C||(q==N&&sliding)));
}
~~~~~~

<a id="src-signal4-py"></a>
## signal4.py

[回到本节](README.md)

~~~~~~python

"""Independently branch before and after a real opportunity to start the car."""
from rails import *
def cut(s):
    s=overlay(s,[
     ('jump=half=high=kick=0;', 'jump=half=high=0;'),
     ('if(kick)kick--;',''),
     ('p.jump||p.high||p.half||p.kick','p.jump||p.high||p.half'),
     ('160*YS,3150,185*YS','160*YS,3150'),
     ('n==3150?c.half:c.kick','c.half'),
     ('n==3150?p.half:p.kick','p.half'),
     ('if(day<=6)key|=K(inlet)<<63;', '''if(day<=6)key|=K(inlet)<<63;
    key|=K(a.kick)<<49;'''),
     ('int gauge[10];',rates()+page('signal.cc')+'\nint gauge[10];'),
     ('if(min(y,zone)>EV+1+4*(stopAt-day))', 'if(min(y,zone)>EV+17+4*(stopAt-day))'),
     ('if(min(y,zone)>EV+1+4*(stopAt-day+1))','if(min(y,zone)>EV+17+4*(stopAt-day+1))'),
     ('if(min(f,zone)>EV+1+', 'if(min(f,zone)>EV+17+'),
     ('void bank(int x,int y,int q,Sky b){','''void bank(int x,int y,int q,Sky b){
    if(delay(x,y)){ firstTab.put(address(x,y,q,b,1),b,parent);return; }'''),
     ('    if(b.refund)b.reverse(130*XS);','''    req(b.kick<=6,"delay age");
    if(q==N&&b.d>=0&&(t.can1[0]||t.can1[1]))b.kick|=8;
    if(b.refund)b.reverse(130*XS);'''),
     ('void horizontal(int x,int y,int q,Sky a){','''void horizontal(int x,int y,int q,Sky a){
    if(delay(x,y)){lastTab.put(address(x,y,q,a,2),a,parent);return;}'''),
     ('void vertical(int x,int f,int q,Sky a){','''void vertical(int x,int f,int q,Sky a){
    if(delay(x,f)){deliver(f-33);return;}'''),
     ('    K key=address(x,y,q,a,0);','''    bool slide=a.kick&8;
    a.kick&=7;
    K key=address(x,y,q,a,0);'''),
     ('    if(!permitted(x,y,q,a))return;','''    req(!delay(x,y),"not reserved");
    if(a.kick==6){deliver(gate(y,q,a));return;}
    if(!permitted(x,y,q,a))return;
    if(a.kick){
        a.kick++;
        key=address(x,y,q,a,0);
    }else if(rider(x,y,q,slide)){
        Sky b=a;b.kick=1;
        dst->put(address(x,y,q,b,0),b,parent);
    }''')])
    # Dormant code has no callers but should not corrupt the delay field.
    s=inject(s,'b.kick=11;', '')
    need(s.count('hit(~0u);')==2,'terminal paths')
    return inject(s.replace('hit(~0u);','finishArc();'),'inline bool delay(int x,int y)',
                  'void finishArc(){hit(~0u);}\ninline bool delay(int x,int y)')
def unit(rule=None,n=74,tag='D',change=lambda s:s,mode=320):
    v=base(rule,n,tag,mode)
    return Scheme(v.tag,v.ticks,v.mode,change(cut(v.source)))
vault=R/'orders'
def build4(code,s,prev=None,make=True,review=False):
    with tempfile.TemporaryDirectory(dir=R)as tmp:
        return hall.ledger(vault,code,s,vault/(prev+'.bin')if prev else None,make=make,
               review=review,at=None if make else Path(tmp),certify=review and not make,grid=desk)
def pilot(n=74,tag='D',title='probe',rule=None):
    v=unit(rule,n,tag)
    return scout(v,title,hist=False,sense=False)
if __name__=='__main__':pilot(int(sys.argv[1]),*sys.argv[2:])
~~~~~~

<a id="src-terms-py"></a>
## terms.py

[回到本节](README.md)

~~~~~~python

from line import *
def telescope(spec,title,old='rail',horizon=67):
    s=inject(spec.source,'deliver(gate(y,q,a,pending,late));','''int charge=gate(y,q,a,pending,late);
            if(day+charge<='''+str(horizon)+'''){
                cout<<"P "<<day+charge<<" "<<day<<" "<<late<<" "<<pending<<" ";
                print(address(x,y,q,a,0),a);
                cout<<" "<<int(a.high)<<" "<<int(a.leg)<<" "<<int(a.i1)<<" "<<int(a.hop)<<'\\n';
            }
            deliver(charge);''')
    plan=Scheme(spec.tag,spec.ticks,spec.mode,s)
    a=scout(plan,title,vault/(old+'.bin'),True,False)
    tab=rows(a)
    print(len(tab))
    for day in sorted(set(v[0]for v in tab)):
        c=[v for v in tab if v[0]==day]
        print(day,len(c),[(min(r),max(r))for r in [list(v)for v in zip(*c)][1:9]])
def rows(a):return [list(map(int,x.split()[1:]))for x in a.splitlines()if x.startswith('P ')]
if __name__=='__main__':telescope(rail(),'exposure')
~~~~~~

<a id="src-threshold-cc"></a>
## threshold.cc

[回到本节](README.md)

~~~~~~cpp

#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <fstream>
#include <cstdlib>
using namespace std;
struct Edge { int target, dz, top, grace, from, cap, test, gain, roof; };
constexpr int layer=13*23*2*3;
int main(int argc,char**argv){
    if(argc!=3)return 1;
    int m=atoi(argv[2]);
    vector<Edge> e;
    ifstream f(argv[1],ios::binary);
    Edge p;
    while(f.read((char*)&p,sizeof(p)))e.push_back(p);
    if(f.gcount()||!f.eof()||m!=27)return 2;
    vector<int> a((m+1)*layer),b(a.size());
    for(int r=0;r<=m;r++){
        fill(a.begin(),a.end(),547000);
        for(int t=r-1;t>=0;t--){
            size_t at=0;
            for(int i=0;i<(t+1)*layer;i++){
                int best=547000;
                while(e.at(at).target!=-1){
                    auto v=e[at++];
                    if(v.target>=(t+2)*layer)continue;
                    int goal=a.at(v.target);
                    if(v.roof<goal)continue;
                    int l=max(v.test,goal-v.gain)-v.grace;
                    if(l>v.cap)continue;
                    int h=max(l,v.from);
                    best=min(best,max(1,h<=v.top?h-v.dz:h));
                }
                at++;
                b[i]=best;
            }
            if(t==m-1&&at!=e.size())return 3;
            a.swap(b);
        }
        cout<<r;
        for(int j=0;j<138;j++)cout<<' '<<a[12*138+j];
        cout<<'\n';
    }
}
~~~~~~

<a id="src-thrust-py"></a>
## thrust.py

[回到本节](README.md)

~~~~~~python

from escrow import *
from sail import prices
def weak(s):
    i=s.index('constexpr int cost[')
    j=s.index('// A red channel',i)
    k=s.index('constexpr int table2[',j)
    m=s.index('int gate(',k)
    u=s[:i]+prices()+s[j:k]+s[m:]
    return overlay(u,[
         ('int phase=(6*k+3*a.charged+', '''if(q<=C&&!a.attack&&!a.high&&a.u<=131*YS)k=23;
    int phase=(6*k+3*a.charged+'''),
         ('phase<138','phase<144'),
         ('(pending?cost[first][phase]:table2[late][first][phase])','paid[late?2:int(pending)][first][phase]'),
         ('y>80&&y<=106)b.kick|=16;','y>80&&y<=88)b.kick|=16;'),
         ('    // A hop does not erase', '''    if((x==108||x==140)&&y>88&&y<=101)return;
    // A hop does not erase''')])
def spikes(s):
    return inject(s,'    bool slide=a.kick&8;', '''    if((x>=66&&x<=75&&y>=99&&y<=133)||
       (x>=218&&x<=227&&y>=35&&y<=69)){
        if(a.l<=0)return;
        a.r=cl(a.r,0);
    }
    if(x>=13&&x<=22&&y>=115&&y<=149){
        if(a.r<=0)return;
        a.l=cl(a.l,0);
    }
    bool slide=a.kick&8;''')
rules['sail']=r'''
    if(day<=10){
       flags|=63+4096;
       key|=K(min(63,max(0,int(a.wr[0])+int(a.r)-620)/26))<<57;
    }else if(x<113&&y>116){
       flags|=7+128+32;
       if(channel>980)key|=K(min(63,max(0,channel-920)/29))<<57;
    }
    if(y<=133&&x>=41){
       flags|=15+128;
       if(x<145){
           flags|=4096;
           if(y<=112)flags|=16+32;
           if(a.high)key|=K(a.high)<<57;
           else if(a.attack)key|=K(16+int(a.attack))<<57;
           else key|=K(35+min(28,int(a.ay)/129))<<57;
       }
    }
'''
def lift4(n=72,label='sail'):
    return unit(label,n,change=lambda s:spikes(weak(quarantine(s))))
if __name__=='__main__':build4('sail',lift4(),'bronze')
~~~~~~

<a id="src-transport-py"></a>
## transport.py

[回到本节](README.md)

~~~~~~python
# Exact copies of our antecedent transitions; checked by rails.product()
M=10**8
D=[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 7, 7, 8, 8]
def lift(h,e):
    _,dz,pmax,lag,cond,cap,h0,v,ceiling=e
    g=max(h,min(h+dz,pmax))
    if g<cond:return 0
    u=min(g,cap)+lag
    if u<h0:return 0
    return min(u+v,ceiling)
def arcs5(k,maxi,mode=0):
    i,w,a,b,c=k
    fixed=a>12
    if fixed:a-=12
    for j in range(i,min(i+2,maxi)+1):
        delta=1000*(D[j]-D[i])
        push=474000+D[j]*1000
        lag=delta if w else 0
        r=max(0,w-1)
        power=3201 if j else 3000
        speed=4001 if a!=10 and a!=11 else power
        n=1 if a==12 else (a+13 if fixed and a<10 else min(11,a+1))
        options=[(b,0,M)]
        if not b and 5<=a<=11 and (c==2 or mode&1):
            options.extend([(1,0,409000),(1,472000,473000+1000*D[j]),(1,480000,481000)])
        for tank,cond,cap in options:
            def send(q,h,s,d):return (q,delta,push,lag,cond,cap,h,s,d)
            if a==11 and tank:
                # If this very read reloads on high support there is no
                # drift on F0. No west movement to a higher plate at F4.
                u=(j,r,12 if cond and not (mode&2) else 0,0,2)
                yield send(u,0,0,M)
                if u[2]!=12:yield send(u,465000,1000,481000)
            dst=(j,r,n,tank,0)
            warm=(j,r,n,tank,1)
            hot=(j,r,n,tank,2)
            fast=a!=11 and not (fixed and a==10)
            if fast:
                yield send(hot,0,speed,M)
                yield send(hot,465000,speed+1000,481000+speed)
                if not fixed and (a!=12 or mode&2):yield send(hot,474000,speed+6000,481000+speed)
            else:
                yield send(dst,0,speed,M)
                yield send(dst,465000,speed+1000,481000+speed)
                # Non-rising after a normal read. Permit the free climb
                # alignment only from a nonnegative source. A rising
                # actor in Climb does not enter Climb a second time.
                yield send(warm,0,1000,M)
                yield send(warm,465000,2000,482000)
                if c:
                    u=2001 if c==2 else 0
                    yield send(hot,0,u,M)
                    yield send(hot,465000,1000,481000)
                # Bonk: low ceilings paid in full up to g=460; all
                # higher static undersides at -488 or higher (g>=477).
                yield send(hot,0,speed,460000)
                for need0,top in [(477000,477000),(482000,M)]:
                    yield send(hot,need0-speed,speed,top)
                    yield send(hot,max(465000,need0-speed-1000),speed+1000,min(top,481000+speed))
            yield send((j,12,n,tank,0),0,2001,473000+1000*D[j]+2001)
def threshold(e,y):
    _,delta,push,lag,cond,cap,level,add,end=e
    b=max(level,y-add)-lag
    if end<y or b>cap:return None
    needed=max(b,cond)
    return max(1,needed-delta if needed<=push else needed)
~~~~~~

<a id="src-verify-sky-py"></a>
## verify_sky.py

[回到本节](README.md)

~~~~~~python
"""Offline, rooted validity checks; no untrusted coordinates or simulated resets."""
from motioncheck import *
from line import rail
import rails,judge,lanes,sail,downstream
from importlib.util import spec_from_file_location,module_from_spec
def facility():
    link=spec_from_file_location('local_car',R/'geometry.py')
    geo=module_from_spec(link)
    link.loader.exec_module(geo)
    return geo
geo=facility()
def stages():
    return [('renew',unit(n=55,tag='R'),None),('stone',unit(n=72),None),('amber',reel(),'stone'),
         ('coal',reel('middle4'),'amber'),('bronze',shadow(),'coal'),('rail',rail(),'bronze'),('clasp',brace(),'rail')]
import argparse
FILES='''crane.py signal.cc signal4.py amber.py escrow.py thrust.py grapple.py line.py
shuttle.py clasp.py geometry.py film.py boots.py flock.py motioncheck.py verify_sky.py
transport.py fresh.py rails.py threshold.cc ahead.cc judge.py downstream.py lanes.py sail.py
vertical.json rates.json sail.json Barrier.lean Skylift.lean boots.json extra.json
signals.rows signals.json local-import-first.txt flock-first.txt flock-after.txt'''.split()
def parents():
    f=cert('shatter3b')
    need(sh(S/'certificate.json')=='238639acb4e5c4c4ef2e50c3951344f521d645ee1ef5fceaadbf0f0bfc76d23c','Shatter')
    need(Path(geo.__file__).resolve()==R/'geometry.py' and Path(hall.__file__).resolve()==S/'hall.py','origins')
    for k,v in f['files'].items():need(sh(S/k)==v,'ancestry '+k)
    for k,v in f['closure']['pins'].items():need(sh(S/'courts'/k)==v,'court '+k)
    g=cert('helix3')
    for k,v in g['files'].items():need(sh(H/k)==v,'helix '+k)
    need(g['parent']==precert(),'interface')
    ans={'shatter3b':sh(S/'certificate.json'),**f['parents']}
    for k in ('baton','landmarks'):ans[k]=cert('iris1')['parents'][k]
    for k,v in ans.items():need(sh(P/k/'certificate.json')==v,k)
    rails.product(False);sail.codegen()
    return ans
def geometry():
    z=geo.proofs()
    solid=panes.profile(3)[2];n=0
    for h in (6,11):
        for y in range(-5,38):
            for x in range(267,294):
                need(solid(x,y,h)==(not 268<=x<=292),'straight')
                n+=1
    z['incoming']=n
    need(z['poses']==79450 and not z['blocked'] and not z['duck'],'survey')
    return z
def recheck(l,a,b,sanitizer=False):
    need(0<=a<b<=len(l),'range')
    with tempfile.TemporaryDirectory(dir=R)as tmp:
        p=Path(tmp)
        for k,s,prev in l[a:b]:
            inc=vault/(prev+'.bin')if prev else None
            r=hall.ledger(vault,k,s,inc,at=p,no_sanitize=not sanitizer,grid=desk)
            need(sh(p/(k+'.bin'))==sh(vault/(k+'.bin'))==r['projection'],'projection')
def proof_fees(full=False):
    if full:
        need(rails.execute()==read(R/'vertical.json'),'full rotor')
        need(downstream.build()==read(R/'rates.json'),'partial rotor')
    a=judge.certify();b=lanes.pay();c=sail.audit(build=full)
    need(a['mutant']=='leak: 21 21 548618' and len(c)==3,'rates')
    totals=[z[-1][2]for z in [a['checks'],*b,*c]]
    need(totals==[28287754,28287754,73543005,40535488,40535488,102381450],'arcs')
    return dict(base=a,variants=b,weak=c,totals=totals)
def flights(l,films):
    meta,w,f,pairs=loaded(False,films)
    need(len(pairs)==2352 and (len(f['rows']),len(w['rows']))==(1638,336),'control size')
    seeds={k:s for k,s,prev in l[1:]}
    probes=check_moves(expanded(pairs),seeds)
    need(all(t=='tested 11760 miss 0 terminal 35'for t in probes.values()),'stress')
    bill=controls(dict(plain=seeds['stone'],latest=seeds['clasp']))
    need(bill['bills']==dict(plain=[472000,20,[19,20]],latest=[472000,20,[20]]),'contact')
    return dict(shots=meta['paths'],motions=meta['pairs'],shape=[len(w['rows']),len(f['rows'])],
         free=probes,delay=bill)
def price(x):
    p=cert('shatter3b')['bill']
    need(p['items']==[120,266,95,113,128]and p['first4']==386 and p['mid']==708 and
        p['lower']==2185 and p['west']==2221 and p['after9']==[755,791]and p['upper']==2887,'history')
    need(x['first']==[0,60,61,62,63,64,65],'dates')
    d=max(x['first'])+40;r=56+28-2+40;via=3*37
    terms=p['items'].copy();terms[2]=min(d,r,via)
    six=sum(terms);nine=six+p['mid']
    east,west=[nine+q for q in p['after9']]
    need((d,r,via,six,nine,east,west)==(105,122,111,732,1440,2195,2231)and
         west<cert('tumbler')['guard'],'prices')
    return dict(items=terms,four=[d,r,via],first4=p['first4'],first5=sum(terms[:4]),
          first6=six,mid=p['mid'],first9=nine,segment=p['segment'],fork=[nine+t for t in p['segment']],
          after9=p['after9'],lower=east,west=west,upper=p['upper'],ms=17*east,westMs=17*west,
          gap=p['upper']-east,optimal=False)
def verify(write=False,films=False,motion=False,fees=False,full=False,arcs=None,sanitize=False):
    p=R/'certificate.json'
    need(not write or not p.exists(),'sealed')
    par=parents();files={k:sh(R/k)for k in FILES}
    a=stages()
    if arcs:recheck(a,*arcs,sanitizer=sanitize)
    m=validate(vault,a)
    for k,s,prev in a:
        need(m['data'][k]['entry']['data']['roots']==([0,1,0]if k=='renew'else[75,75,50]),'roots')
        need(s.ticks==(55 if k=='renew'else 72)and s.mode==320,'modes')
    logic=dict(room=geometry(),lean=panes.proofs(False,R,'Barrier.lean','Skylift'))
    for f,b,fn in [('tolls',fees or full,lambda:proof_fees(full)),
                  ('flights',films or motion,lambda:flights(a,films or write))]:
        h=R/(f+'.json')
        if b or write:
            print(f,flush=True)
            keep(h,fn(),write)
        files[h.name]=sh(h)
    bill=price(m)
    keep(p,dict(parents=par,files=files,logic=logic,closure=m,bill=bill,
         liveGameAdvanced=False,scope='First 4 to first 3b. Vertical price is not a concrete suffix.'),write)
    print('Skylift',bill['lower'],bill['west'],bill['gap'],m['checks'],m['survivors'],sh(p))
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    for x in ['films','write','motion','fees','full','sanitize']:cli.add_argument('--'+x,action='store_true')
    cli.add_argument('--arcs',nargs=2,type=int)
    verify(**vars(cli.parse_args()))
~~~~~~
