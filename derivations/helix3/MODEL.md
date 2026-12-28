# helix3 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Helix.lean](Helix.lean)

- [epoch.py](#src-epoch-py)
- [evidence.py](#src-evidence-py)
- [genes.py](#src-genes-py)
- [Joint.lean](#src-joint-lean)
- [market.py](#src-market-py)
- [phase.py](#src-phase-py)
- [pillars.py](#src-pillars-py)
- [sales.py](#src-sales-py)
- [splice.py](#src-splice-py)
- [verify_helix.py](#src-verify-helix-py)

<a id="src-epoch-py"></a>
## epoch.py

[回到本节](README.md)

~~~~~~python

"""Direct chamber 3 on a rapid arrival from #2. No marker, no horizontal phase
in the final shaft. The old sign is not assumed erased by transfer."""
from pillars import *
rules['tower']=r'''
   if(day<=10){
      flags|=63+4096;
      key|=K(min(63,max(0,channel-570)/20))<<57;
   }else if(x<=108&&y>112){
      flags|=7+128;
      if(channel>=700){
         flags|=8+32;
         if(channel>=981)key|=K(min(63,(channel-980)/23))<<57;
      }
   }
   if(x>=75&&x<=153&&y<=119&&y>=74){
       flags|=7+8+128+4096;
       if(x<96){
           if(channel>780)flags|=16+32;
           key|=K(min(63,max(0,channel-520)/29))<<57;
       }else if(day>=19){
           if(x>=107)flags|=16+32;
           if(a.half||a.high)key|=K(a.high?a.high:16+a.half)<<57;
           else key|=K(32+min(7,int(a.ay)/470)+min(3,int(a.by)/930)*8)<<57;
       }
   }else if(x>=136&&x<250&&channel>800){
       flags|=63;
       key|=K(min(63,max(0,channel-800)/26))<<57;
   }
   if(x>=250){
       flags|=7+128;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
def lamp(name='tower',c=1295,n=89):
    # 6*215.6667 rounded outwards with a 1/6 spare.
    s=width(fine(name,n).source,c,c,False)
    return Scheme('3D',n,320,s)
def assay(name,kind='tower',prior='d89',c=1295):
    path(lamp(kind,c).source,89,prior,'heli-'+name)
if __name__=='__main__':assay(*sys.argv[1:])
~~~~~~

<a id="src-evidence-py"></a>
## evidence.py

[回到本节](README.md)

~~~~~~python

"""How to price the boundary using an outer relaxation, not the motion
of the best recording or componentwise minima of incompatible histories."""
from phase import *
from fractions import Fraction as Q
import numpy as np
def parents():
    need(precerr()==2357,'comparison')
    restriction('x2','x2q103',103)
    return [('j0',focus('jet',n=103),'x2q103'),('j1',focus('drive',n=103),'j0')]
def precerr():return cert('prism2')['parents']['guard']
def prefix(binary,n):
    b=binary.read_bytes()
    i=0
    for t in range(1,n+1):
        m=struct.unpack_from('<I',b,i)[0]
        z=np.frombuffer(b,'<u4',count=m,offset=i+4)
        i+=4*(m+1)
        need(not m if t==n else m and np.all(z[1:]>z[:-1]),'sequence')
        yield t,z&511,(z>>9)&255,z>>17
    need(i==len(b),'eof')
def alignment(mask='j1',n=103):
    z=B/(mask+'.bin')
    w=[];border=[];b=[]
    for t,x,y,tag in prefix(z,n):
        if t==n:continue
        if np.any((x>=109)&(x<=131)&(y>=137)&(y<=139)&np.isin(tag,[0,73])):b.append(t)
        active=(x>=276)&(x<=300)&(y<=101)
        if np.any(active):
            border.append((t,int(y[active].min()),int(y[active].max())))
        if t>=76:
            need(np.all(active),'all in the east')
            if t>=82:need(np.all(tag<=12),'only N, C, F, U')
            if t>=89:need(not np.any(tag==2),'no initiation')
            if t>=99:need(np.all(tag<=1),'no active pulse')
            w.append([t,len(x),int(min(x)),int(max(x)),int(min(y)),int(max(y)),sorted(int(u)for u in np.unique(tag))])
    need(b and max(b)==46 and border[0]==(57,101,101)and border[3][0:2]==(60,96),'early')
    need(len(w)==27 and min(row[4]for row in w)==6,'dates')
    return dict(label=sh(z),crop=sh(B/'x2q103.bin'),window=w,early=border[:5],spring=[min(b),max(b)])
def extension():
    # Geometric footprint of *entire* straight shaft; includes the possible
    # part after the early stop at f<=5. Also a fourth-body check on thresholds.
    data=panes.material(3)
    tests=0
    rock=panes.profile(2)[2]
    for h in [6,11]:
        for f in range(-5,102):
            for x in range(261,309):
                need(rock(x,f,h)==(not 276<=x<=300),'vertical')
                tests+=1
            for x in range(276,301):
                need(not rock(x,f+1,h),'no support')
                tests+=1
    need(panes.speed()['duration']==28 and 38*40001+10000<154*10000,'last height')
    p=panes.cert('landmarks')
    need(p['projection']['3']==['2','4']and p['firstFrontiers']['4'][0]['floorX']==[[764,788]],'cut')
    need(p['conditionedRoof']['2']['survivingFootAtLeast']==-181 and
         p['conditionedRoof']['2']['minUpFoot']>=-189,'roof')
    # Minimum free step for strict speeds. Margin dominates two 32-bit roundings
    # around 3..4. The DT used in the original engine is itself float32.
    need(240*dt-Q(3,10**6)>4 and 180*dt-Q(3,10**6)>3,'strict motion')
    need(10*3>24 and 7*4>24,'horizontal')
    need(Q(180)-(400*Q(65,100)*dt)+40+Q(1,1000)<Q(1295,6),'store')
    return dict(map=data,tube=tests,fast=[1295,1295],general=[1681,1681])
def verify_joint():
    a=validate(B,parents())
    need(a['first']==[97,97],'earlier under looser scheme')
    return dict(table=a,stamp=alignment(),geometry=extension())
if __name__=='__main__':
    a=verify_joint()
    print(a['table']['checks'],a['stamp']['early'],a['geometry']['tube'])
~~~~~~

<a id="src-genes-py"></a>
## genes.py

[回到本节](README.md)

~~~~~~python

"""Lineage distinguishes provenance but never introduces a precondition.
No springs in 3, so put a lineage colour in the unused Sky.kick byte.
The sensor partition of the outer state is refreshed at voluntary impulses.
For generic coverage probes the byte is cleared at test comparison."""
from splice import *
rules['sole']=r'''
   if(day<=11){
      flags|=63+4096;
      key|=K(min(63,max(0,channel-475)/19))<<57;
   }else if(x<=87||y>=118){
      flags|=7+4096;
      if(channel>755)flags|=32;
      if(channel>1150)key|=K(min(63,(channel-1150)/20))<<57;
   }
   if(x>=78&&x<155&&y>=74&&y<=117){
      flags|=15+32+128+4096;
      if(x>111)flags|=16;
      if(a.half||a.high)key|=K(a.high?a.high:16+a.half)<<57;
      else if(y>=91&&y<100)
          key|=K(32+min(7,int(a.ay)/452)+8*min(3,int(a.by)/920))<<57;
   }else if(x>=146&&x<252){
      flags|=15+32+128;
      if(channel>960)key|=K(min(63,(channel-960)/25))<<57;
   }
   if(x>=252){
      flags|=15+128;
      key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
def lineage(s,start=13,end=61,left=72,right=199,kind=0):
    # New source state not part of the real controller: no logic can ask
    # for any particular value, and bit-joins in the verifier are unchanged.
    a=f'''if(day>={start}&&day<={end}&&x>={left}&&x<={right}&&y<=128){{
        req(!(flags&(512+1024+2048)),"room");
        key|=K(a.kick&63)<<49;
    }}'''
    labels=[
       'i==2?day%20+1:i==1?day%20+21:day%20+41',
       'i==2?x-89:i==1?x-85:0',
       'i==2?1+(day%9)*5+(x%5):i==1?46+day%16:0',
       'i==2?1+(day%10)*4+(y%4):i==1?41+day%20:0'
    ]
    s=overlay(s,[
        ('if(kick)kick--;',''),
        ('jump=half=high=kick=0;', 'jump=half=high=0;'),
        ('p.jump||p.high||p.half||p.kick','p.jump||p.high||p.half'),
        ('160*YS,3150,185*YS','160*YS,3150'),
        ('    if(day<=6)key|=K(inlet)', '    '+a+'\n    if(day<=6)key|=K(inlet)'),
        ('if(i==0){p.jump=11;',f'p.kick={labels[kind]};\n    if(i==0){{p.jump=11;')])
    need(not any('kick' in l and 'kick='not in l and 'kick&'not in l and 'leg,kick'not in l and
                '?p.half:p.kick'not in l and '?c.half:c.kick'not in l for l in s.splitlines()),'colour')
    return s
def bio(kind=0,wide=False,name='sole',**params):
    p=fine(name)if wide else lamp(name)
    return Scheme('3D',89,320,lineage(p.source,kind=kind,**params))
if __name__=='__main__':go('n89',bio(),'i89')
~~~~~~

<a id="src-joint-lean"></a>
## Joint.lean

[回到本节](README.md)

~~~~~~lean

import Init
set_option maxHeartbeats 8000000
namespace Helix
-- A run of large horizontal free displacements in a 24-column uniform
-- throat. Harmless preparatory pauses can be discounted explicitly.
theorem packed (s f n : Nat) (len : n = s+f) (short : f ≤ 1)
    (width : 4*s ≤ 24) : n ≤ 7 := by omega
theorem packedFast (s : Nat) (width : 3*s ≤ 24) : s ≤ 8 := by omega
theorem gap240 (x z : Int) (inside : z ≤ 300)
    (probe : x + 3 > 300) (motion : z ≥ x+4) : False := by omega
theorem gap180 (x z : Int) (inside : z ≤ 300)
    (probe : x + 3 > 300) (motion : z ≥ x+3) : False := by omega
theorem cash (n t : Nat) (h : n ≥ 28) (j : n ≤ t + 3) : 25 ≤ t := by omega
theorem fromCash (t a b : Nat) (h : 25 ≤ t) (old : t = b+1)
    (supply : b ≤ 9+a) (steps : a ≤ 7) : False := by omega
theorem rapidCash (d t : Nat) (earliest : d ≥ 98) (j : d ≤ t + 3) :
    95 ≤ t := by omega
theorem rapidFree (t a : Nat) (h : 95 ≤ t) (supply : t ≤ 83+a)
    (steps : a ≤ 8) : False := by omega
theorem cursor (d e : Nat) (gate : 98 ≤ e)
    (cost : d ≤ 99) : d ≤ e+1 ∧ e-1 ≥ 97 := by omega
theorem arrives (t p : Nat) (tall : 154*10000 ≤ 10000+t*40001)
    (across : 3*37+t ≤ p+2) : 148 ≤ p := by omega
theorem reset (a : Nat) (closed : 71 < a) :
    138 ≤ 28+a+40-2 := by omega
theorem second (d p : Nat)
    (exp : 100 ≤ d) (third : 86+40 ≤ p) :
    266 ≤ d+40+p := by omega
theorem receipt (a b : Nat) (e : (138 ≤ a ∧ 128 ≤ b) ∨ (140 ≤ a ∧ 126 ≤ b)) :
    266 ≤ a+b := by omega
theorem novelty (b : Nat) (v : 138 ≤ b ∨ 148 ≤ b) : 128 ≤ b := by omega
theorem passage {s t u v w r p : Nat}
    (e : 120 ≤ s) (k : 266 ≤ t+u) (d : 95 ≤ v) (a : 105 ≤ w)
    (c : 128 ≤ r) (g : 708 ≤ p) : 1422 ≤ s+t+u+v+w+r+p := by omega
theorem heads {n a : Nat} (e : 1422 ≤ n)
    (b : n+755 ≤ a ∨ n+791 ≤ a) : 2177 ≤ a := by omega
~~~~~~

<a id="src-market-py"></a>
## market.py

[回到本节](README.md)

~~~~~~python

from epoch import *
rules['spine']=r'''
   if(day<=11){
      flags|=63+4096;
      key|=K(min(63,max(0,channel-580)/19))<<57;
   }
   if(day>11&&x<93) {
      flags|=15+4096;
      if(channel>680){
          flags|=32;
          key|=K(min(63,max(0,channel-700)/24))<<57;
          if(channel>1380)flags|=16;
      }
   }
   if(x>=93&&x<151&&y>72&&y<118){
      flags|=63+128+4096;
      if(a.high||a.half)key|=K(a.high?a.high:16+a.half)<<57;
      else {
         int up=a.u,down=a.d;
         int bucket=(up>=0?(up%900)/225:min(3,(-up-1)/300));
         key|=K(32+bucket+4*min(7,max(0,down+450)/230))<<57;
      }
   }
   if(x>=151&&x<=248){
      flags|=15+32+128;
      if(channel>900){
         key|=K(min(63,max(0,channel-890)/21))<<57;
         flags|=16;
      }
   }
   if(x>=249){
      flags|=15+128+16;
      key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
def invoice(key,r,prev):
    return go(key,lamp(r),prev)
if __name__=='__main__':invoice('i89','spine','h89')
~~~~~~

<a id="src-phase-py"></a>
## phase.py

[回到本节](README.md)

~~~~~~python

"""Independent price and receiver for room 3.
Access permanent Iris/Prism laws by directory, not by importing a live simulator."""
from pathlib import Path
import sys
H=Path(__file__).resolve().parent
P=H.parent
E=P/'prism2'
sys.path.insert(0,str(E))
from prismtests import *
from clerestory import *
need(D==E,'producer directory')
def base():
    short=garage/'alpha89.bin'
    need(short.read_bytes()==crop(garage/'alpha.bin',89),'restricted')
    return [('reset',Scheme('3R',71,64,roomthree('3R')),None),
        ('alpha',third('starter',97),None),('b89',third('stock',89),'alpha89'),
        ('c89',fine('copper'),'b89'),('d89',fine('opal'),'c89')]
def report():
    u=base()
    z=validate(garage,u)
    print(z['first'],z['survivors'],z['checks'])
    return z
def scheme(name,recipe=lambda x:x,n=89):
    return Scheme('3D',n,320,recipe(fine(name,n).source))
def flag(x):
    a=(H/x).read_text(encoding='utf8')
    return a
def precert(s='prism2'):
    p=P/s
    part=cert(s)
    need(sh(p/'certificate.json')=='9fbbe6d5f3a2ce31fed1ce353646c84a7c88050ec9b2b5f51336f0d7bfd9ae96','parent')
    for f,h in part['files'].items():need(sh(p/f)==h,'ancestor '+f)
    for f,h in part['stages']['pins'].items():need(sh(p/'bridges'/f)==h,'arc '+f)
    need(part['parents']==sourcepins()and part['logic']['straight']==panes.corridor(),'guards')
    return sh(p/'certificate.json')
if __name__=='__main__':report();print(precert())
~~~~~~

<a id="src-pillars-py"></a>
## pillars.py

[回到本节](README.md)

~~~~~~python

from phase import *
rules['mist']=r'''
   if(day<=11){
      flags|=63+4096;
      int ball=max(channel,int(a.wl[0]));
      key|=K(min(63,max(0,ball-480)/23))<<57;
   }else if(y>=132&&x<100){
      flags|=7+8;
      if(channel>=805){
          flags|=32;
          if(channel>=1270)key|=K(min(63,(channel-1270)/21))<<57;
      }
   }
   if(day>=15&&x>=89&&x<=150&&y>=80&&y<=119){
      flags|=31+32+128;
      if(a.high||a.half)key|=K(a.high?a.high:16+a.half)<<57;
      else{
          int top=min(7,max(0,int(a.u)+899)/225%8);
          int below=min(3,max(0,int(a.d)+600)/470);
          key|=K(32+top+below*8)<<57;
      }
   }else if(x>=141&&x<254&&channel>=880){
      flags|=31+32;
      key|=K(min(63,(channel-880)/26))<<57;
   }else if(x>=254){
      flags|=15+128;
      key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
def width(s,max_r,max_l=1681,mark=True):
    return overlay(s,[
      ('if(x>=38)a.wr[i]=280*XS+1;',f'if(x>=38)a.wr[i]={max_r};'),
      ('if(x<=26)a.wl[i]=280*XS+1;',f'if(x<=26)a.wl[i]={max_l};'),
      ('int m=0;m<2;',f'int m=0;m<{2 if mark else 1};')])
def path(s,n,prior,label):
    from lens import peek
    a=solve('3D',n,320,label,'trio/'+prior,False,fn=lambda _:s)
    peek(E/(label+'.out'),0,45)
    return a
if __name__=='__main__':
    v=int(sys.argv[1])
    nm=sys.argv[2]if len(sys.argv)>2 else 'mist'
    path(width(fine(nm).source,v),89,'d89','front-'+nm+str(v))
~~~~~~

<a id="src-sales-py"></a>
## sales.py

[回到本节](README.md)

~~~~~~python

"""Aperture 2->3: what can cross soon enough? independent cross-chamber assay."""
from phase import *
from collections import Counter
AWAY=r'''
struct Sale {
    int high, attack, hop, credit, highJump;
    long long count;
    int xPos[4],xNeg[4];
    void book(Sky a){
        count++;high=max(high,int(a.mark));
        attack=max(attack,int(a.attack));
        hop=max(hop,int(a.hop));
        credit=max(credit,int(a.refund));
        highJump=max(highJump,int(a.high));
        for(int i=0;i<4;i++){
            xPos[i]=max(xPos[i],int(a.wr[i]));
            xNeg[i]=max(xNeg[i],int(a.wl[i]));
        }
    }
    void show(int t,int x,int mac){
        if(!count)return;
        cout<<"M "<<t<<' '<<x<<' '<<mac<<' '<<count<<" "<<attack<<" "<<hop<<" "<<credit<<" "<<highJump;
        for(auto w:xPos)cout<<" "<<w;
        for(auto w:xNeg)cout<<" "<<w;
        cout<<'\n';
    }
};
Sale out[W][2];
void showDay(){
    for(int i=0;i<W;i++)for(int a:{0,1}){
        out[i][a].show(day,i,a);
        out[i][a]=Sale{};
    }
}
'''
rules['well']=r'''
   if(day<=12) {
       flags|=55+4096;
       key|=K(min(63,max(0,channel-660)/24))<<57;
   }
   if(day>12&&x>=55&&x<240&&channel>870){
       flags|=7+32+8;
       if(channel>=1210)key|=K(min(63,(channel-1210)/30))<<57;
   }
   if(x>=240&&y<=122){
       flags|=15+128;
       if(y<88)flags|=32;
       key|=K(a.high?a.high:(15+int(a.attack)))<<57;
   }
'''
rules['joint']=r'''
   if(day<=10){
       flags|=63+4096;
       key|=K(min(63,max(0,channel-590)/21))<<57;
   }else if(x>=50&&x<245&&channel>900){
       flags|=1+2+4+8+32;
       if(x>=80)key|=K(min(63,max(0,channel-1170)/28))<<57;
   }
   if(x>=245&&y<=125){
       flags|=15+32+128;
       int active=max(int(a.wr[0]),int(a.wl[0]));
       if(y<=43){
          flags|=16+1024;
          if(active>700)key|=K(32+min(31,max(0,active-700)/32))<<57;
          else key|=K(a.high?a.high:15+int(a.attack))<<57;
       }else key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
def data(s):
    return overlay(s,[
        ('if((mode&64)&&d&&day>4','if((mode&64)&&d&&y>35&&day>4'),
        ('Tank *src,',AWAY+'\nTank *src,'),
        ('        hit(~0u);','        out[x][a.mark].book(a);\n        hit(~0u);'),
        ('if(victory>=0){goal();if(!recordArcs)return 0;victory=-1;}','if(victory>=0){showDay();victory=-1;}')])
def body(k):
    return [tuple(map(int,s[2:].split()))for s in k.splitlines()if s.startswith('M ')]
def view(k):
    a=body(k)
    for t in sorted(set(v[0]for v in a)):
        b=[r for r in a if r[0]==t]
        print(t,'heads',len(b),'mark',sum(r[2]for r in b),'hit',sum(r[3]for r in b),
              'w',max(r[8]for r in b),max(r[12]for r in b),'at',[(r[1]-256,r[8])for r in b if r[8]>=910][:10])
def plain(source,n,mask,name,mode=320,code=data,save=True):
    with tempfile.TemporaryDirectory(dir=H)as tmp:
        p=Path(tmp)
        f=p/'map';f.write_bytes(world(2).encode())
        start=time.time()
        try:
            exe=compile(p,code(source))
            ans=wsl(exe,f,str(n),str(mode),'0','-',B/(mask+'.bin'),timeout=282)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as ex:
            bad=H/('source-'+str(time.time_ns())+'.txt')
            bad.write_text(str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(bad,str(ex.stderr)[:400]);raise
        print(name,round(time.time()-start,1),flush=True)
        if save:
            q=H/(name+'.out')
            need(not q.exists(),'new sale')
            q.write_bytes(ans.encode())
        return ans
if __name__=='__main__':
    mask,n,code,name=sys.argv[1:]
    view(plain(focus(code,n=int(n)).source,int(n),mask,name))
~~~~~~

<a id="src-splice-py"></a>
## splice.py

[回到本节](README.md)

~~~~~~python

from market import *
rules['seam']=r'''
   if(day<=12){
      flags|=47+4096;
      key|=K(min(63,max(0,channel-470)/17))<<57;
   }else if(x<103&&y>=114){
      flags|=15+32+4096;
      if(channel>870)key|=K(min(63,max(0,channel-850)/21))<<57;
   }
   if(x>=75&&x<152&&y>=77&&y<120){
      flags|=63+128+4096;
      if(a.half||a.high)key|=K(a.high?a.high:16+a.half)<<57;
      else if(x>=108){
         key|=K(32+min(15,int(a.ay)/228)+(int(a.by)>=1800)*16)<<57;
      }else key|=K(min(63,max(0,channel-800)/21))<<57;
   }
   if(x>=152&&x<252){
      flags|=63+128;
      if(channel>=830)key|=K(min(63,(channel-820)/24))<<57;
   }
   if(x>=252){
      flags|=15+128;
      key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
if __name__=='__main__':invoice('m89','seam','i89')
~~~~~~

<a id="src-verify-helix-py"></a>
## verify_helix.py

[回到本节](README.md)

~~~~~~python

"""Certify a lower bound for the joint 2+3 and reprice the prefix."""
from evidence import *
from market import *
import argparse
def signed():
    a='''phase.py evidence.py pillars.py epoch.py market.py verify_helix.py Joint.lean Helix.lean
lean-1797768388841653800.log'''.split()
    b='''cross3.py garage.py studio.py airlock.py feather.py spool.py clerestory.py
cases3.json cases3.rows trio/alpha89.bin'''.split()
    files={fn:sh(H/fn)for fn in a}
    files.update({'../prism2/'+fn:sh(E/fn)for fn in b})
    return files
def plan():
    return base()+[('h89',lamp(),'d89'),('i89',lamp('spine'),'h89')]
def compute(main):
    c=cert('prism2')['bill'];q=cert('beam3')['bill']
    need(c['items']==[120,138,207,105,128] and c['mid']==708 and c['lower']==2161 and
         c['west']==2197 and c['after9']==[755,791] and c['upper']==2887,'earlier price')
    need(q['bridge']==[207]*3 and 72+40+95==q['bridge'][1],'replacing 3 and 4')
    seq=plan()
    def toll(j):
        f=main['first'][j]
        return f if f else seq[j][1].ticks+1
    b=max(toll(i)for i in range(1,5))
    d=max(toll(i)for i in range(1,7))
    short,full=120,138
    rec=toll(0)+28-2+40;again=111+39-2
    any3=min(rec,again,b+40);quick3=min(rec,again,d+40)
    k=min(138+quick3,140+any3)
    need((rec,again,any3,quick3,k)==(138,148,126,128,266),'cases')
    terms=[short,k,95,105,128]
    six=sum(terms)
    nine=six+c['mid']
    east,west=[nine+p for p in c['after9']]
    need([six,nine,east,west]==[714,1422,2177,2213] and west<precerr(),'settlement')
    return dict(thirdReset=rec,thirdReturn=again,any3=any3,fast3=quick3,
          combining=[[138,139,quick3],[140,None,any3]],
          items=terms,first3=c['first3'],first4=short+k,first6=six,mid=c['mid'],first9=nine,lower=east,
          segment=c['segment'],fork=[nine+t for t in c['segment']],after9=c['after9'],west=west,
          upper=c['upper'],ms=17*east,westMs=17*west,gap=c['upper']-east,optimal=False)
def tests(seq,write=False,films=False,motion=False):
    c=H/'control.json'
    if write or films or motion:
        opt={q:seq[i][1] for i,q in [(1,'main'),(4,'stored'),(6,'paired')]}
        keep(c,independently(3,opt,films or write),write)
    q=read(c)
    need(q['real']==885 and q['control']==[269,367,407,290,397,437]and q['check']==shape(3) and
         q['widened']==3540 and all(v=='tested 4425 miss 0 terminal 0'for v in q['output'].values())
         and set(q['defects'])=={'credit','plate'},'tests')
    return q
def verify(write=False,arcs=None,opening=None,films=False,motion=False,sanitize=False):
    f=signed()
    par=precert()
    seq=plan()
    if opening:inspect(B,parents(),*opening,sanitize=sanitize)
    if arcs:inspect(garage,seq,*arcs,sanitize=sanitize)
    early=verify_joint()
    main=validate(garage,seq)
    need(main['first']==[0,76,81,84,86,87,88],'closure')
    for i,(q,s,before)in enumerate(seq):
        r=main['data'][q]['entry']['data']['roots']
        need(r==([0,1,0]if i==0 else[75,75,50]if i<5 else[50,50,25]),'admission')
    bill=compute(main)
    check=tests(seq,write,films,motion)
    f['control.json']=sh(H/'control.json')
    logic=panes.proofs(False,H,'Joint.lean','Helix')
    broken=challenge(garage,seq[5])
    tot=[q+t for q,t in zip(main['checks'],early['table']['checks'],strict=True)]
    p=H/'certificate.json'
    keep(p,dict(parent=par,files=f,previous=early,admission=main,checks=tot,bill=bill,control=check,lean=logic,
         negative=broken,liveGameAdvanced=False,scope='conditional 2/3 lower bound only; time at first handoff to 4 not proved tight'),write)
    print('Helix',bill['first4'],bill['lower'],bill['west'],bill['gap'],tot,sh(p),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    for m in ['write','films','motion','sanitize']:a.add_argument('--'+m,action='store_true')
    for m in ['arcs','opening']:a.add_argument('--'+m,type=int,nargs=2)
    verify(**vars(a.parse_args()))
~~~~~~
