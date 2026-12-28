# prism2 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Prism.lean](Prism.lean)

- [airlock.py](#src-airlock-py)
- [chord.py](#src-chord-py)
- [clerestory.py](#src-clerestory-py)
- [crop.py](#src-crop-py)
- [cross3.py](#src-cross3-py)
- [diode.py](#src-diode-py)
- [feather.py](#src-feather-py)
- [focus.py](#src-focus-py)
- [garage.py](#src-garage-py)
- [Gate.lean](#src-gate-lean)
- [guard.py](#src-guard-py)
- [leanmem.py](#src-leanmem-py)
- [optics.py](#src-optics-py)
- [panes.py](#src-panes-py)
- [prismtests.py](#src-prismtests-py)
- [raster.py](#src-raster-py)
- [saddle.py](#src-saddle-py)
- [sentry.py](#src-sentry-py)
- [silver.py](#src-silver-py)
- [slat.cc](#src-slat-cc)
- [spool.py](#src-spool-py)
- [spring.cc](#src-spring-cc)
- [stroke.py](#src-stroke-py)
- [studio.py](#src-studio-py)
- [table.py](#src-table-py)
- [upper.cc](#src-upper-cc)
- [verify_prism.py](#src-verify-prism-py)
- [vista.py](#src-vista-py)
- [witness.py](#src-witness-py)

<a id="src-airlock-py"></a>
## airlock.py

[回到本节](README.md)

~~~~~~python

"""Dispatch finer intervals specifically on outward travel."""
from studio import *
from focus import direction
rules['copper']=r'''
    if(day<=9){
       flags|=63;
       if(channel>490)key|=K(min(63,(channel-485)/29))<<57;
    }
    if(x>=48&&x<=146&&channel>=765&&day>9){
       flags|=2+4+8+32;
       key|=K(min(63,(channel-755)/32))<<57;
    }
    if(x>=85&&x<=136&&y<120&&channel<765){
       flags|=7+128;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
    if(x>146&&channel>=980){
       flags|=7+8+32;
       if(x<248)key|=K(min(63,(channel-970)/29))<<57;
    }
    if(x>=248&&y<=76)flags|=7+128;
'''
def fine(which,n=89):
    return Scheme('3D',n,320,direction(third(which,n).source))
def refresh(key,which,prev,n=89,review=False,make=True):
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        return ledger(garage,key,fine(which,n),garage/(prev+'.bin'),make=make,review=review,
                      at=None if make else Path(tmp),certify=(not make and review))
if __name__=='__main__':
    refresh(*sys.argv[1:4],n=int(sys.argv[4]) if len(sys.argv)>4 else 89)
~~~~~~

<a id="src-chord-py"></a>
## chord.py

[回到本节](README.md)

~~~~~~python
from saddle import *
from leanmem import compact
rules['pulse']=r'''
    if(day<=9){
        flags|=39+4096;
        if(channel>760)key|=K(min(63,max(0,channel-625)/18))<<57;
    }
    if(x>=38&&x<251&&channel>=990){
       flags|=1+2+8+128;
       if(x>=86&&x<246&&channel>1290){
          key|=K(min(62,(channel-1280)/33))<<57;
          if(x<125&&y>=132)flags|=16;
       }else flags|=32;
    }
    if(x>=251&&y<=126){
       flags|=7+128;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
rules['cover']=r'''
    if(day<=9){
        flags|=55+4096;
        if(channel>625)key|=K(min(63,max(0,channel-620)/23))<<57;
    }
    if(day>9&&x<235&&channel>1000){
        flags|=7+8+32;
        if(x>90&&channel>=1320)key|=K(min(63,(channel-1320)/22))<<57;
    }
    if(x>=235&&y<=123){
        flags|=7+128;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
rules['hunter']=r'''
    if(day<=10){
        flags|=47+4096;
        if(channel>628)key|=K(min(63,(channel-625)/24))<<57;
    }
    if(day>10&&x<245&&channel>1020){
        flags|=7+8+32;
        if(x>=90&&channel>1450)key|=K(min(62,(channel-1450)/28))<<57;
        if(x>=100&&x<211&&channel>1370)flags|=16;
    }
    if(x>=245&&y<=123){
        flags|=7+128;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
def choose(name,mode=320,tag='2D',n=108,fix=compact):
    return Scheme(tag,n,mode,fix(refine(tag,name)))
def run(key,name,prev,rev=False,n=108,mode=320):
    return ledger(B,key,choose(name,mode,n=n),B/(prev+'.bin'),make=True,review=rev)
def inspect1(key,sp,prev=None,certify=False):
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        v=Path(tmp)
        a=ledger(B,key,sp,B/(prev+'.bin')if prev else None,make=False,review=True,at=v,certify=certify)
        need(sh(v/(key+'.bin'))==sh(B/(key+'.bin'))==a['projection'],'projection')
    return a
if __name__=='__main__':run(*sys.argv[1:])
~~~~~~

<a id="src-clerestory-py"></a>
## clerestory.py

[回到本节](README.md)

~~~~~~python

"""R3: fixed 3-read collar, shared with R2 except plate height."""
from spool import *
def collar(s):
    return inject(s,'    Meta &m=at(x,y);', r'''    if(levelId==3&&inlet&&day<=3){
        if(x<20||x>44||y<168||y>175)return;
        int ycap=day==1?280*XS+1:day==2?240*XS:180*XS;
        a.r=cl(a.r,ycap);a.l=cl(a.l,ycap);
        for(int i=0;i<4;i++){
            a.wr[i]=cl(a.wr[i],316*XS+1);
            a.wl[i]=cl(a.wl[i],316*XS+1);
        }
    }
    Meta &m=at(x,y);''')
rules['prune']=r'''
   if(day<=11){
       flags|=63+4096;
       if(channel>720)key|=K(min(63,max(0,channel-710)/20))<<57;
   }else if(x<96){
       flags|=7;
       if(channel>=790)flags|=8+32;
   }
   if(x>=96&&x<=158&&y>71&&y<118){
       flags|=15+128;
       if(x>108&&day>=21){
          flags|=16+32;
          if(a.high||a.half)key|=K(a.high?a.high:16+a.half)<<57;
          else if(y>=91&&y<=102)key|=K(32+min(7,int(a.ay)/452)+min(3,int(a.by)/910)*8)<<57;
          else if(channel>=900)key|=K(min(31,(channel-900)/39))<<57;
       }
   }else if(x>=118&&x<249&&channel>=780){
       flags|=15+32;
       key|=K(min(63,max(0,channel-780)/25))<<57;
       if(channel>=1570)flags|=16;
   }
   if(x>=249){
       flags|=15+128;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
def front(name='prune',n=89,f=collar):
    return Scheme('3D',n,320,f(fine(name,n).source))
def go(key,s,prev,check=False,new=True):
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        return ledger(garage,key,s,garage/(prev+'.bin'),make=new,review=check,at=None if new else Path(tmp),certify=(not new and check))
if __name__=='__main__':go('f89',front(),'d89')
~~~~~~

<a id="src-crop-py"></a>
## crop.py

[回到本节](README.md)

~~~~~~python
"""Using a necessary cut for an earlier challenge:
positions of interest only through t-1; t is already a terminal."""
from focus import *
def crop(path,n):
    z=path.read_bytes();j=0
    for _ in range(n-1):
        j+=4+4*struct.unpack_from('<I',z,j)[0]
    need(j<len(z),'length')
    return z[:j]+bytes(4)
def restriction(name,short,n,write=False):
    y=crop(B/(name+'.bin'),n);p=B/(short+'.bin')
    if write:p.write_bytes(y)
    need(p.read_bytes()==y,'projection restriction')
    return p
rules['jet']=r'''
   if(day<=10){
       flags|=55+4096;
       if(channel>680)key|=K(min(63,(channel-680)/16))<<57;
   }else if(x>=38&&x<=248&&channel>905){
       flags|=7+8+32;
       if(x>=108&&x<=200)flags|=128;
   }
   if(x>248&&y<=124){
       flags|=15+128;
       key|=K(a.high?a.high:(15+int(a.attack)))<<57;
   }
'''
rules['key']=r'''
   if(day<=13){
       flags|=63;
       if(channel>=715)key|=K(min(63,(channel-715)/17))<<57;
   }else if(x>41&&x<244&&channel>=1190){
       flags|=15+32;
       key|=K(min(63,(channel-1180)/21))<<57;
   }
   if(x>=244&&y<=125){
       flags|=7+128;
       key|=K(a.high?a.high:(15+int(a.attack)))<<57;
   }
'''
rules['dart']=r'''
   if(day<=11){
       flags|=63+4096;
       if(channel>=680)key|=K(min(63,(channel-680)/19))<<57;
   }else if(x>=33&&x<246&&channel>=980){
       flags|=15+32;
       if((y>130&&x>95)||(x>144&&x<196))flags|=16;
       if(channel>=1430)key|=K(min(63,(channel-1430)/23))<<57;
   }
   if(x>=246&&y<=125){
       flags|=7+128;
       key|=K(a.high?a.high:(15+int(a.attack)))<<57;
   }
'''
if __name__=='__main__':
    n,name,id,prev=sys.argv[1:];n=int(n)
    pre=prev+'q'+str(n)
    restriction(prev,pre,n,True)
    nextday(id,name,pre,n)
~~~~~~

<a id="src-cross3-py"></a>
## cross3.py

[回到本节](README.md)

~~~~~~python
"""Pilot only. Last nine straight checks from Tumbler plus a longer
24-column final clear run in room 2. Test the stronger incoming ceiling."""
from saddle import *
def narrow(s):
    return overlay(s,[
      ('if(x>=38||levelId==3)a.wr[i]=HI;','if(x>=38)a.wr[i]=280*XS+1;'),
      ('if(x<=26||levelId==3)a.wl[i]=HI;','if(x<=26)a.wl[i]=280*XS+1;')])
def roomthree(tag='3D'):
    if tag=='3R':return high(tag)
    return narrow(intake(high(tag)))
def probe(n=96,which='soft',lab='beam3',mode=320):
    fn=roomthree if which=='live'else (lambda k:memory(roomthree(k)))
    w=solve('3D',n,mode,lab,fn=fn)
    from lens import peek
    peek(D/(lab+'.out'))
if __name__=='__main__':probe()
~~~~~~

<a id="src-diode-py"></a>
## diode.py

[回到本节](README.md)

~~~~~~python
from guard import *
rules={
'port':r'''
   if(day<=8){
      flags|=63+4096;
      key|=K(min(63,max(0,int(a.r))/30))<<57;
   }else if(channel>760){
      flags|=1+2+8+128;
      if(x>=37&&x<=164&&y>=90&&day<=39)flags|=32;
   }
   if(x>=255){
      flags|=4+128;
      key|=K(a.high)<<58;
   }
''',
'plate':r'''
   if(x<109&&day<=18&&(channel>620||a.attack)){
      flags|=63;
      key|=K(min(63,max(0,channel)/32))<<57;
   }
   if(x>=96&&day<=45&&channel>850)flags|=63;
   if(x>=246){
      flags|=3+4+128;
      key|=K(a.high)<<58;
   }''',
'top':r'''
   if(x>=252){
      flags|=1+2+4+128;
      key|=K(a.high)<<58;
   }
   if(day<=10)flags|=55;
   if(channel>=880&&x<=238){
      flags|=7+8+32;
   }
'''
}
def pcode(s,name):
    i=s.index('    if((mode&1)||ph==1)')
    j=s.index('    if(day<=6)key',i)
    k=s[i:j].replace('mode&','flags&')
    add='    int flags=mode;int channel=max(int(a.r),int(a.wr[0]));\n'+rules[name]
    d=s[:i]+add+'\n'+k+s[j:]
    return d
def prone(s):
    return overlay(s,[
     ('if(m.poison&&a.u<=0)return;', 'if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}'),
     ('if(!t.floor||a.d<0)continue;', 'if(!t.floor||a.d<0||t.poison)continue;')])
def enrich(tag,name='port',s=high):
    return prone(pcode(s(tag),name))
def test(name,previous,tag='2D',out='r1',mode=320,n=98,mask=True,fn=high):
    w=solve(tag,n,mode,out,old=previous if previous!='-'else None,
        paint=mask,fn=lambda tag:enrich(tag,name,fn))
    if not mask:
        from lens import peek
        peek(D/(out+'.out'),3,n)
    return w
if __name__=='__main__':
    name,prev,out,*p=sys.argv[1:]
    test(name,prev,out=out,n=int(p[0])if p else 98,mask='t'not in p)
~~~~~~

<a id="src-feather-py"></a>
## feather.py

[回到本节](README.md)

~~~~~~python

from airlock import *
rules['opal']=r'''
   if(day<=8){
      flags|=55+4096;
      key|=K(min(63,max(0,channel-610)/19))<<57;
   }
   if(day>8&&x<143){
      if(channel>=880){
         flags|=15+32;
         key|=K(min(63,max(0,channel-840)/29))<<57;
         if(channel>=1350&&x>=88)flags|=16;
      }
      if(x>82&&y<=119){
         flags|=7+8+128;
         if(channel<960)key|=K(a.high?a.high:15+int(a.attack))<<57;
      }
   }
   if(x>=143&&x<257){
      flags|=7+8+128;
      if(channel>=740){
          flags|=32;
          key|=K(min(63,max(0,channel-720)/24))<<57;
      }
      if(channel>=1490)flags|=16;
   }
   if(x>=257){
      flags|=63+128;
      key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
if __name__=='__main__':refresh('d89','opal','c89')
~~~~~~

<a id="src-focus-py"></a>
## focus.py

[回到本节](README.md)

~~~~~~python
from chord import *
def direction(s):
    return overlay(s,[
      ('w.u=cl(w.u,Q*(n+1)+1);w.d=cl(w.d,Q*(1-n)+1);',
       '''w.u=cl(w.u,Q*(n+1)+1);w.d=cl(w.d,Q*(1-n)+1);
        if(n<0)w.u=cl(w.u,0);
        if(n>0)w.d=cl(w.d,0);'''),
      ('b.r=horiz(b.r,d);b.l=horiz(b.l,-d);','''b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        if(d<0)b.r=cl(b.r,0);
        if(d>0)b.l=cl(b.l,0);''')])
rules['day']=r'''
   if(day<=10){
       flags|=55+4096;
       if(channel>=680)key|=K(min(62,max(0,channel-680)/19))<<57;
   }else if(x>46&&x<=240&&channel>990){
       flags|=1+2+4+8+32;
       if(x>=88&&channel>=1410){
           key|=K(min(63,max(0,channel-1400)/21))<<57;
           if(x>=150)flags|=16;
       }
   }
   if(x>240&&y<=125){
       flags|=7+128;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
rules['loft']=r'''
    if(day<=11){
        flags|=55+4096;
        if(channel>560)key|=K(min(63,max(0,channel-560)/21))<<57;
    }else if(x>37&&x<206&&channel>980){
        flags|=15+32;
        if(x>=108&&channel>1320)key|=K(min(63,max(0,channel-1320)/21))<<57;
    }
    if(x>=204&&y<=125){
        flags|=7+128;
        if(x>239)key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
def focus(name,t='2D',n=108):
    return choose(name,tag=t,n=n,fix=lambda s:compact(direction(s)))
def nextday(key,rule,prev,n=108):
    return ledger(B,key,focus(rule,n=n),B/(prev+'.bin'),make=True,review=False)
if __name__=='__main__':nextday(*sys.argv[1:])
~~~~~~

<a id="src-garage-py"></a>
## garage.py

[回到本节](README.md)

~~~~~~python
from cross3 import *
from leanmem import compact
rules['starter']=r'''
    if(day<=7){
        flags|=39+4096;
        key|=K(min(63,max(0,channel-600)/23))<<57;
    }
    if(x>=90&&x<=145&&y<=110){
        flags|=2;
        key|=K(a.high?a.high:(15+int(a.attack)))<<57;
    }
    if(channel>780)flags|=1;
'''
rules['second']=r'''
    if(day<=12)flags|=55+4096;
    if(channel>760&&day<=20){
        flags|=3+8;
        key|=K(min(63,max(0,channel-700)/31))<<57;
    }
    if(x>=86&&x<=152&&y<=116){
        flags|=7+8+128;
        key|=K(a.high?a.high:(15+int(a.attack)))<<57;
    }
    if(x>128&&channel>940)flags|=3+4+32;
'''
def third(which,n=97):
    s=roomthree()
    s=compact(prone(pcode(s,which)))
    return Scheme('3D',n,320,s)
garage=D/'trio'
def trip(key,which,prev=None,build=True,verify=False,n=97):
    b=garage/(prev+'.bin') if prev else None
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        return ledger(garage,key,third(which,n),b,make=build,review=verify,
                      at=None if build else Path(tmp),certify=(not build and verify))
if __name__=='__main__':trip(*sys.argv[1:])
~~~~~~

<a id="src-gate-lean"></a>
## Gate.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 8000000
namespace Prism
-- Positive direction; the left statement follows under x ↦ 56-x.
-- Free here means no horizontal collision. A regular CJ needs a 3-pixel
-- probe; a free step above 180 necessarily moves at least three pixels.
theorem rejectTap (x z : Int) (near : x + 3 > 44)
    (move : z ≥ x+3) (wall : z ≤ 44) : False := by omega
theorem second (x0 x1 x2 : Int) (reach : x2 ≤ 44)
    (progress : x2 ≥ x1+3)
    (origin : (38 ≤ x0 ∧ x0+3 ≤ x1) ∨ x1 ≥ 41) : x2 = 44 := by omega
theorem noTwo (x0 x1 x2 : Int) (reach : x2 ≤ 44)
    (progress : x2 ≥ x1+4)
    (origin : (38 ≤ x0 ∧ x0+4 ≤ x1) ∨ x1 ≥ 41) : False := by omega
-- After the second update a new >180 free speed would require either a
-- free predecessor heading the same way or a fresh close-wall jump.
theorem noThree (x z : Int) (reach : z ≤ 44) (progress : z ≥ x+3)
    (source : x = 44 ∨ x + 3 > 44) : False := by omega

-- Six checks have happened. The horizon j=0 is next, j=1 the one after.
theorem fourth (paid j : Nat) (live : 6+j+1 ≤ paid+4) : 3+j ≤ paid := by omega
theorem value (paid j u : Nat) (live : 6+j+1 ≤ paid+4)
    (price : paid = 3 → u ≤ 280*6+1)
    (low : 4 ≤ paid → u ≤ 220*6+1) :
    u ≤ if j = 0 then 280*6+1 else 220*6+1 := by
  split <;> omega

-- No transfer of a common equation to a presumed actual state.
theorem lastTube (n h : Nat) (limit : n ≤ 27) (extra : h ≤ n) (fast : h ≤ 11)
  (tower : 97*10000 ≤ 10000 + 40001*h + 31670*(n-h)) : False := by omega
theorem returns (n : Nat) (v : 131*10000 ≤ 10000+40001*n) : 33 ≤ n := by omega
theorem coat {t : Nat} (e : t ≤ 6)
  (old : 105*1000 ≤ 15001*t) : False := by omega
theorem retariff {c a b n : Nat} (d : 3*37 ≤ c) (rise : 33 ≤ n)
   (branch : 7 ≤ a ∨ 28 ≤ b) :
   149 ≤ c+a+b+n-2 := by omega
theorem restart {n : Nat} (h : n > 83) : 150 ≤ n+28-2+40 := by omega

-- In terms of the first nonexcluded call D for the direct entrance.
def direct (D : Nat) := D+40
theorem invoice {D p : Nat} (early : D ≤ 109)
    (q : direct D ≤ p ∨ 150 ≤ p ∨ 149 ≤ p) : direct D ≤ p := by
  unfold direct at *
  omega
theorem total {D p x y z w k : Nat}
    (e : 120 ≤ p) (f : direct D ≤ x) (g : 207 ≤ y)
    (h : 105 ≤ z) (i : 128 ≤ w) (j : 708 ≤ k) :
    600+D+708 ≤ p+x+y+z+w+k := by
  unfold direct at f
  omega
~~~~~~

<a id="src-guard-py"></a>
## guard.py

[回到本节](README.md)

~~~~~~python
from optics import *
def bound(s):
    replace=overlay
    s=replace(s,[
      ('K address(int x','int inlet=0;\nK address(int x'),
      ('    return key;','    if(day<=6)key|=K(inlet)<<63;\n    return key;'),
      ('auto c=a;c.attack=18;', 'inlet=0;auto c=a;c.attack=18;'),
      ("if(entryType=='A')continue;","if(entryType=='A')continue;inlet=1;".replace('continue;inlet','continue;\\n       inlet').replace('\\n','\n')),
      ('parent=i;bank(', 'parent=i;inlet=k>>63;bank('),
      ('parent=z.prev;\n        horizontal','parent=z.prev;inlet=k>>63;\n        horizontal'),
      ('parent=z.prev;\n        vertical','parent=z.prev;inlet=k>>63;\n        vertical'),
      ('    Meta &m=at(x,y);','''    if(inlet&&levelId==2&&day==6){
        if(x<12||x>44||y<160||y>175)return;
        a.r=cl(a.r,240*XS+1);a.l=cl(a.l,240*XS+1);
        for(int i=0;i<4;i++){
            a.wr[i]=cl(a.wr[i],280*XS+1);
            a.wl[i]=cl(a.wl[i],280*XS+1);
        }
    }
    Meta &m=at(x,y);'''),
    ])
    return s
def door(s):
    return inject(s,'    Meta &m=at(x,y);',r'''    if(levelId==2&&(x<276||y>=102)&&stopAt-day<28)return;
    Meta &m=at(x,y);''')
def memory(s):
    s=inject(s,'void drive(){',local('upper.cc')+'\nvoid drive(){')
    s=inject(s,'parent=i;inlet=k>>63;','if(skip(z))continue;\n        parent=i;inlet=k>>63;')
    s=inject(s,'if(history)record();','if(history)record();req(!recordArcs&&liveMask.empty(),"cache scope");'.replace('record();req','record();\n        req'))
    return inject(s,'for(auto j:trans)cout','trans[3]=suppressed;\n        for(auto j:trans)cout')
def high(tag):return door(bound(generate(tag)))
def memo(tag):return memory(high(tag))
if __name__=='__main__':
    tag,n,mode,name,*rest=sys.argv[1:]
    fn=high if name.startswith('g')else memo
    solve(tag,int(n),int(mode),name,*rest,fn=fn)
~~~~~~

<a id="src-leanmem-py"></a>
## leanmem.py

[回到本节](README.md)

~~~~~~python
"""Compact temporary generator memory only. Forward reviewer has no DAG."""
from optics import *
TMP=r'''struct Lists{
    vector<unsigned char> v;
    void push_back(unsigned k){
        req(k<0xffffffu||k==~0u,"index too wide");
        v.push_back(k);v.push_back(k>>8);v.push_back(k>>16);
    }
    unsigned get(unsigned j)const{
        unsigned k=unsigned(v[j])+(unsigned(v[j+1])<<8)+(unsigned(v[j+2])<<16);
        return k==0xffffffu?~0u:k;
    }
};
struct Arcs{
    vector<unsigned char> start;vector<unsigned> wide;
    Lists link;unsigned last=0;bool started=false;
    void open(){
        if(!started){started=true;return;}
        req(link.v.size()<uint64_t(~0u),"overflow");
        unsigned count=(link.v.size()-last)/3;last=link.v.size();
        if(count>=255){wide.push_back(count);count=255;}
        start.push_back(count);
    }
    void seal(){start.shrink_to_fit();link.v.shrink_to_fit();}
    vector<char> back(const vector<char>& live){
        vector<char> cold(start.size());
        size_t wi=0,j=0;
        for(unsigned i=0;i<start.size();i++){
            unsigned n=start[i];if(n==255)n=wide.at(wi++);
            for(unsigned u=0;u<n;u++){
                auto k=link.get(j+u*3);
                if(k==~0u||live.at(k)){cold[i]=1;break;}
            }
            j+=3*n;
        }
        req(wi==wide.size()&&j==link.v.size(),"arity");
        return cold;
    }
};
'''
def compact(s):
    exit=s.index('struct Layer{')
    b=s[:s.index('struct Arcs{')]+TMP+s[exit:]
    # reviewer erases the DAG, starting at 'struct Arcs{'. Lists only a definition.
    return inject(b,'    cutDay(2);\n}', '''    cutDay(2);
    if(recordArcs)for(auto &z:here->edge)z.seal();
}''')
~~~~~~

<a id="src-optics-py"></a>
## optics.py

[回到本节](README.md)

~~~~~~python
"""Independent room-specific extensions to the immutable Iris static chamber.
All X,F inside a sweep are relative to (240,-184), or to (496,-368) in #3."""
from pathlib import Path
import sys,time,subprocess,tempfile,hashlib,struct
D=Path(__file__).resolve().parent;P=D.parent;I=P/'iris1';ROOT=P.parent
sys.path.insert(0,str(I))
from host import world,compile,code,atlas,need,sh,wsl,cert,read,dt,KB,keep
from adaptive import inject
def local(n):return (D/n).read_text(encoding='utf8')
def overlay(s,mods):
    for a,b in mods:s=inject(s,a,b)
    return s
def defs(k):
    a=atlas()[1][str(k)];l=a['x'];t=a['y']
    need([a[d]for d in ('width','height','triggers')]==[320,180,[]],'static')
    e=a['entities']
    plate,=[(q['x']-l,q['y']-t,q['width'])for q in e if q['type']=='jumpThru']
    spr=[(q['x']-l,q['y']-t)for q in e if q['type']=='spring']
    need((plate,spr)==(((8,160,40),[(120,144)])if k==2 else ((16,168,32),[])),'sites')
    cut={'2':80,'3':64}[str(k)]
    a,b,w=plate
    return f'''
constexpr int levelId={k},px={a},py={b},pw={w},exitWest={cut},zone={136 if k==2 else 159};
inline bool crossbar(int x){{return x>px-4&&x<px+pw+4;}}
inline bool lip(int x,int y){{return crossbar(x)&&y==py;}}
inline bool overlay(int x,int y,int tall){{return crossbar(x)&&y>py&&y<py+5+(tall?11:6);}}
inline bool bouncing(int x,int y){{return levelId==2&&x>=109&&x<=131&&y>=141&&y<=154;}}
'''
def scope(k):
    s=code('frame.cc').replace('leg,role','leg,kick')
    return overlay(s,[
     ('jump=half=high=0','jump=half=high=kick=0'),
     ('if(high)high--;','if(high)high--;if(kick)kick--;'),
     ('struct Meta{',defs(k)+'struct Meta{'),
     ('a.floor=rock(x,y+1);','a.floor=rock(x,y+1)||lip(x,y);'),
     ('if(!a.snap&&rock(x,y+i))','if(!a.snap&&(rock(x,y+i)||lip(x,y+i-1)))'),
     ('req(yes.size()==1,"origin");','req(!yes.empty(),"origin");'),
     ('cout<<"root "<<int(yes[0])<<endl;', 'cout<<"root "<<count(yes.begin(),yes.end(),1)<<" "<<yes.size()<<endl;')])
def motion():
    s=code('effects.cc')
    s=overlay(s,[
    ('void emit(int x,int y,int q,Sky a){','void settle(int x,int y,int q,Sky a){'),
    ('if(y>=196)return;','if(y>=196||(y>180&&x<exitWest))return;'),
    ('if(y>EV+1+4*(stopAt-day))','if(min(y,zone)>EV+1+4*(stopAt-day))'),
    ('if(y>EV+1+4*(stopAt-day+1))','if(min(y,zone)>EV+1+4*(stopAt-day+1))'),
    ('if(f>EV+1+4*(stopAt-day+1)||','if(min(f,zone)>EV+1+4*(stopAt-day+1)||'),
    ('int down(int v){',local('spring.cc')+'\nint down(int v){'),
    ('while(f-z1>lo&&!at(x,z1+1).in[small])', 'while(f-z1>lo&&!at(x,z1+1).in[small]&&!lip(x,z1))'),
    ('while(f-i>lo&&!at(x,i+1).in[h])','while(f-i>lo&&!at(x,i+1).in[h]&&!lip(x,i))'),
    ('if(!at(z,f+1).in[h])','if(!at(z,f+1).in[h]&&!lip(z,f))'),
    ('while(i!=b&&!at(x,i+v).in[h])','while(i!=b&&!at(x,i+v).in[h]&&!(v>0&&lip(x,i)))'),
    ('else if((mode&64)&&d){','else if((mode&64)&&d&&day>4&&(levelId!=2||j<104||j>136)){'),
    ('void prepare(int x,int f,int q,Sky a){','void settleSnap(int x,int f,int q,Sky a){'),
    ('while(y<f+3&&!at(x,y+1).in[h])','while(y<f+3&&!at(x,y+1).in[h]&&!lip(x,y))')])
    return s+'\n'+local('slat.cc')
def physics():
    s=code('controller.cc')
    s=overlay(s,[
     ('p.role=0;',''),
     ('p.jump||p.high||p.half','p.jump||p.high||p.half||p.kick'),
     ('105*YS,160*YS,3150','105*YS,160*YS,3150,185*YS'),
     ('?p.high:p.half','?p.high:n==3150?p.half:p.kick'),
     ('?c.high:c.half','?c.high:n==3150?c.half:c.kick'),
     ('void normal(int x,int y,Sky a,int q)','void normal(int x,int y,Sky a,int q,bool grace)'),
     ('void inDash(int x,int y,Sky a,int q)','void inDash(int x,int y,Sky a,int q,bool grace)'),
     ('a.role=1;',''),('a.role=bool(b.grace);',''),
     ('if(dash(q))inDash(x,y,a,q);else normal(x,y,a,q);','''bool grace=gr||b.grace;
        if(dash(q)){
            // DashUpdate aligns BEFORE checking super/wall taps or changing angle.
            if((q==F||q==R)&&y>py&&y<=py+6&&crossbar(x)){
                inDash(x,py,a,q,grace);
            }else inDash(x,y,a,q,grace);
        }else normal(x,y,a,q,grace);''')])
    return s.replace('a.role','grace').replace('z.role=','')
def driver(tag):
    s=code('driver.cc')
    s=s[:s.index('void launch(){')]+entry(tag)+s[s.index('#ifndef PROFILE'):]
    return s.replace('stopAt<=100','stopAt<=200')
def entry(tag):
    k=tag[0];v=tag[1:]
    need(v in ('D','R','A','W','X'),'initiative')
    a=atlas()[1][k]
    l,t=a['x'],a['y'];sp,=a['spawns']
    lo,hi=([12,44]if k=='2' else[20,44])
    if v=='R':lo=hi=sp[0]-l
    rootY=sp[1]-t if v=='R'else 175
    return f'''
constexpr char entryType='{v}';
void launch(){{
   for(int x={lo};x<={hi};x++){{
       Sky a{{}};a.charged=1;a.zeroX();a.zeroY();
       if(entryType=='R'){{
           a.tall();a.clk=12;
           src->put(address(x,{rootY},N,a,0),a,0);
           continue;
       }}
       a.either();a.vy(105*YS);a.jump=11;
       if(entryType!='W'){{
           auto c=a;c.attack=18;c.extra=18;c.i2=18;c.refund=12;c.hop=1;
           src->put(address(x,175,N,c,0),c,0);
       }}
       if(entryType=='A')continue;
       a.refund=12;a.hop=1;
       for(int i=0;i<4;i++){{
           if(x>={hi-6}||levelId==3)a.wr[i]=HI;
           if(x<={lo+6}||levelId==3)a.wl[i]=HI;
       }}
       for(int m=0;m<2;m++){{
           a.mark=m;
           src->put(address(x,175,N,a,0),a,0);
       }}
   }}
}}
'''
def generate(tag='2D'):return '\n'.join([scope(int(tag[0])),motion(),physics(),driver(tag)])
def solve(tag,n,mode=64,label='last',old=None,paint=False,trace=True,fn=generate,flags=(),timeout=280):
    txt=fn(tag)
    before=D/(old+'.bin')if old else '-'
    after=D/(label+'.bin')if paint else '-'
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        root=Path(tmp);f=root/'board';f.write_bytes(world(int(tag[0])).encode())
        b=time.time()
        try:
            bin=compile(root,txt,flags)
            out=wsl(bin,f,str(n),str(mode),str(int(trace and not paint)),after,before,timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as ex:
            log=D/f'failure-{time.time_ns()}.txt'
            log.write_text(str(ex.stderr)+'\n'+str(ex.stdout)+'\n'+str(ex),encoding='utf8')
            print(log,str(ex.stderr)[:850],str(ex.stdout)[-180:],flush=True);raise
        (D/(label+'.out')).write_bytes(out.encode())
        rows=[list(map(int,v.split()))for v in out.splitlines()if v[0].isdigit()]
        g=next((v for v in out.splitlines()if v.startswith('Goal')),'none')
        lens=[list(map(int,w.split()[1:]))for w in out.splitlines()if w.startswith('V ')]
        print(tag,n,mode,label,round(time.time()-b,1),g[:41],'peak',max(r[1]for r in rows),'sum',sum(r[1]for r in rows),'back',sum(z[2]for z in lens),flush=True)
        return out
if __name__=='__main__':
    tag,n,m,lab,*others=sys.argv[1:]
    if lab.endswith('+'):solve(tag,int(n),int(m),lab[:-1],*others,paint=True)
    else:solve(tag,int(n),int(m),lab,*others)
~~~~~~

<a id="src-panes-py"></a>
## panes.py

[回到本节](README.md)

~~~~~~python

"""Independent checks tied to the original static geometry and logged scene."""
from sentry import *
from foundation import pin,verify_curve
import re
def material(k):
    a,b,solid,x0,y0,w=profile(k)
    patch=read(ROOT/f'fork1/race_resume/{k}.state')
    p=patch['level'];tx,ty=a['x'],a['y']
    v=atlas()[2][str(k)]
    need(not v['disableDownTransition'] and not v['underwater'] and not v['space']
        and v['windPattern']=='None','origin world')
    need(p['bounds']==[tx,ty,320,180] and p['wind']==[0,0] and p['cameraLockMode']==0,'base')
    need(cert('landmarks')['projection'][str(k)]==[str(k-1),str(k+1)],'path')
    names=dict(spikesUp='Celeste.Spikes',jumpThru='Celeste.JumpthruPlatform',spring='Celeste.Spring')
    for u,t in names.items():
        need(sorted([q['x'],q['y']]for q in a['entities']if q['type']==u)==
             sorted(q['f']['Position'] for q in patch['entities']if q['type']==t),'entities')
    opts=[q['attrs'] for q in a['entities']if q['type']=='spring']
    need(all(q.get('playerCanUse',True)for q in opts),'spring')
    support=0;lower=0;narrow=0;shapes=0
    # Filtering at y>=196, down return case and throat. The horizontal part
    # of one update precedes the main vertical part, but any crouch-escape,
    # climb and snap, and any edge correction, must also pay the collar.
    cutoff=b['x']+b['width']-tx
    for x in range(4,317):
        for f in range(1,196):
            for h in [6,11]:
                if solid(x,f,h):continue
                shapes+=1
                if f>180 and x<cutoff:
                    if k==2 and f>188:continue  # not reachable on the left: see below
                    need(0<=f+ty-h/2+12-b['y']<b['height']and not solid(x,f+4,h),'return')
                    lower+=1
                    continue
                need(x>=12 and x<=308,'sides')
                if f>180:need(x>=cutoff+4,'other pits')
                need(solid(x,f+1,h)==solid(x,f+1,6),'stand floor')
                if solid(x,f+1,6)or(x0-4<x<x0+w+4 and f==y0):
                    support+=1
                    need(f%8==0,'grid feet')
                    if h==6 and solid(x,f,11):narrow+=1
    # Only positions below the limit in the left-hand gap can return.
    # Check a full collar. No corrections over 5, no crossing down the side.
    for x in range(cutoff-13,cutoff+7):
        for f in range(161 if k==2 else 169,201):
            # Right-hand side may be open for room3. Require 13 blocked columns on left.
            if x<cutoff:need(solid(x,f,6),'side wall')
    # All blockade tests of jump-through overlap in the two new chambers.
    count=0
    for x in range(x0-3,x0+w+4):
        for h in (6,11):
            for f in range(y0+1,y0+5+h):
                if solid(x,f,h):continue
                for q in a['entities']:
                    if q['type']!='spikesUp':continue
                    need(x+4<=q['x']-tx or x-4>=q['x']+q['width']-tx,'blocked')
                count+=1
    e=sockets(k)
    need((lower,count,narrow)==(e[1],e[2],e[-1]),'cross')
    return dict(examined=shapes,opens=lower,feet=support,short=narrow,slat=count,rest=e,grid=hashlib.sha256(world(k).encode()).hexdigest())
def titles():
    s=pin()
    need(s==cert('iris1')['engine'],'inherited engine')
    return dict(s,**{n:sh(KB/(n+'.cs'))for n in [
        'JumpThru','JumpthruPlatform','Spring','MapData','LevelData','Platform','PlayerCollider']})
def proofs(write=False,folder=D,source='Gate.lean',name='Prism'):
    s=(folder/source).read_text(encoding='utf8')
    theorems=re.findall(r'^theorem (\w+)',s,re.M)
    need(theorems and 'sorry' not in s and 'native_decide' not in s and 'axiom ' not in s,'declarations')
    s+='\n'+''.join('#print axioms '+n+'\n'for n in theorems)+'end '+name+'\n'
    a=folder/(name+'.lean')
    if write:a.write_bytes(s.encode())
    need(a.read_bytes()==s.encode(),'text')
    x=subprocess.run([ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-j3','-DwarningAsError=true',a],
                     capture_output=True,encoding='utf8',timeout=180)
    r=x.stdout.strip().splitlines()
    if x.returncode or x.stderr or len(r)!=len(theorems):
        bad=folder/('lean-'+str(time.time_ns())+'.log')
        bad.write_text(x.stdout+'\n'+x.stderr,encoding='utf8')
        print(bad.name,x.stdout[:1250]);raise ValueError('lean')
    for n,u in zip(theorems,r,strict=True):
        need(u.startswith("'"+name+"."+n+"' ")and 'sorryAx'not in u and 'ofReduceBool'not in u,n)
    return r
if __name__=='__main__':
    print('engine',len(titles()))
    for k in (2,3):print(k,material(k))
    print('Lean',len(proofs(True)))
~~~~~~

<a id="src-prismtests-py"></a>
## prismtests.py

[回到本节](README.md)

~~~~~~python

"""Independent replay probes. Widening happens only on the C++-cover side."""
from raster import *
import random
def replay(k):
    g=video.g
    total,=g.runs([dict(inputs=g.join(g.ROW),time=True,stop_on_room=False)])
    need(total['time']==2887*170000 and not total.get('warnings')and total['events'][-1][1:]==['cutscene','end_city'],'whole')
    stamp=read(g.START)['frame']
    t0,t1=([120,269]if k==2 else [269,407])
    i,j,m=[total['times'].index(t*170000)+1 for t in [t0,t1-40,t1]]
    need([stamp+i,'entered',str(k)]in total['events'] and
         [stamp+j,'room',str(k+1)]in total['events']and[stamp+m,'entered',str(k+1)]in total['events'],'events')
    need(m-j==40 and m-i==len(g.sim.expand(g.ROW[k-1]))+40 and
         stamp+i==read(video.game(k))['frame'],'duration')
    return [t0,t1-40,t1,i,j,m]
def allrows(k):
    d,b,z=video.stored(k)
    a=video.np.fromstring(b.decode(),sep=' ',dtype=video.np.int32).reshape(-1,71)
    rows=[[q[0],1,*sample[1:].tolist()]for q,sample in zip(z,a,strict=True)]
    need(max(t[0] for t in rows)<=155,'bounds')
    return rows
def pad(rows):
    rng=random.Random(14151)
    v=[]
    cap=[30000,30000,14400,14400]+[3600]*4+[30000]*8+[12,5,0,18,11,11,14,12,1,0,1,1,11,18,1,18]
    for row in rows:
        v.append(row)
        for i in range(4):
            b=row.copy()
            for j,c in enumerate(cap):
                if not c or(j==16 and b[4]>=2):continue
                if i==0:b[5+j]=c
                elif rng.randrange(3)==0:b[5+j]=rng.randrange(b[5+j],c+1)
            v.append(b)
    return v
def mutations(k,rows,s):
    disabled=[
        ('plate','if(a.ground||a.u<0||!overlay(x,f,1)){','if(true){'),
        ('credit','if(w[0]&&!rock(x+s,y,!b.i1)){','if(false){')]
    if k==2:disabled.append(('spring','if(bouncing(x,y)&&a.d>=0){','if(false){'))
    results={}
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        r=Path(tmp);p=r/'seq';f=r/'scene'
        f.write_bytes(world(k).encode())
        p.write_bytes(''.join(' '.join(map(str,[i,*a]))+'\n' for i,a in enumerate(rows)).encode())
        for name,l,h in disabled:
            law=inject(s.source,l,h)
            exe=compile(r,video.probe_code(law))
            out=wsl(exe,f,p,str(s.mode))
            miss=[int(q.split()[1])for q in out.splitlines()if q.startswith('miss ')]
            need(len(miss)>0 and out.splitlines()[-1].startswith(f'tested {len(rows)} miss {len(miss)} '),'undetected '+name)
            results[name]=dict(count=len(miss),example=miss[0],row=rows[miss[0]])
    return results
def independently(k,source,films=False,negative=True):
    m=shape(k,films)
    rows=allrows(k);arm=[]
    if k==2:
        extra,v=video.old2();arm=[extra[t]for t in ('retained','angle','race')]
        rows+=v
    broad=pad(rows)
    good=video.runrows(broad,source,k)
    mutationsSeen=mutations(k,rows,next(iter(source.values())))if negative else {}
    return dict(check=m,control=replay(k),real=len(rows),widened=len(broad)-len(rows),incoming=arm,
                output=good,defects=mutationsSeen,challenge=hashlib.sha256(json.dumps(broad).encode()).hexdigest())
if __name__=='__main__':
    m=independently(2,{'cheap':rig('cheap'),'chute':rig('chute')},'--films'in sys.argv)
    print(m['real'],m['output'],m['control'],{k:p['count']for k,p in m['defects'].items()})
~~~~~~

<a id="src-raster-py"></a>
## raster.py

[回到本节](README.md)

~~~~~~python

"""Certificate loader, cut and sibling tampering tests. No game control."""
import witness as video
from crop import *
import panes
import gzip,json
from table import header,lens
need(Path(video.__file__).resolve()==D/'witness.py','local witness import')
def layers(bit,n):
    p=0;seen=[]
    for i in range(n*3):
        need(p+4<=len(bit),'boundary')
        w=struct.unpack_from('<I',bit,p)[0]
        p+=4
        nextp=p+(w+7)//8
        need(w<=1<<26 and nextp<=len(bit),'width')
        if w%8:need(bit[nextp-1]>>(w%8)==0,'trailing')
        seen.append((p,nextp,w));p=nextp
    need(p==len(bit),'truncated')
    return seen
def row(folder,key,s,incoming=None):
    f=lambda t:folder/(key+'.'+t)
    a=read(f('entry.json'));b=read(f('checked.json'))
    base=header(s)
    need(a['incoming']==(sh(incoming)if incoming else None),'drift previous')
    need(all(a[u]==v for u,v in base.items()),'generator signature')
    need(a['projection']==sh(f('bin'))and a['producer']==sh(f('out'))and a['bits']==sh(f('gz')),'ink')
    data,_=lens(f('out').read_text(encoding='ascii'),s.ticks)
    bits=gzip.decompress(f('gz').read_bytes())
    need(hashlib.sha256(bits).hexdigest()==a['plain'],'labels')
    spans=layers(bits,s.ticks)
    need([sum(t[2] for t in spans[-j::-3])for j in range(1,4)]==data['count'],'size')
    p=spans[-1]
    need(data==a['data']and p[2]==data['roots'][1]and
        sum(x.bit_count()for x in bits[p[0]:p[1]])==data['roots'][0],'roots')
    c,h,t=b['checks']
    need(0<h<=c and bool(t)==bool(data['first'])and (t or c==h),'reviewer')
    return dict(entry=a,checked=b)
def validate(folder,runs):
    answers={};pins={}
    for key,s,before in runs:
        inc=folder/(before+'.bin') if before else None
        answers[key]=row(folder,key,s,inc)
        for q in ['out','gz','bin','entry.json','checked.json']:
            p=folder/(key+'.'+q)
            pins[p.name]=sh(p)
    c=list(answers.values())
    return dict(pins=pins,data=answers,first=[v['entry']['data']['first']for v in c],
                survivors=[v['entry']['data']['slots']for v in c],
                checks=[sum(v['checked']['checks'][i]for v in c)for i in range(3)])
def challenge(folder,spec):
    key,s,before=spec
    bits=gzip.decompress((folder/(key+'.gz')).read_bytes());slices=layers(bits,s.ticks)
    open_i=slices[-1];n=0
    while not bits[open_i[0]+n//8]>>(n%8)&1:n+=1
    bad=bytearray(bits);bad[open_i[0]+n//8]^=1<<(n%8)
    tests=[('colour leak',bad),('extra bytes',bits+b'\0'),('bits',bits[:-1])]
    # The first marked root must either reach a marked prepared point or a goal.
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        v=Path(tmp);m=v/'grid';c=v/'bad';m.write_bytes(world(int(s.tag[0])).encode())
        exe=compile(v,__import__('table').reviewer(s.source))
        failures={}
        for why,d in tests:
            c.write_bytes(d)
            try:
                wsl(exe,m,str(s.ticks),str(s.mode),v/'out',folder/(before+'.bin')if before else '-',c)
            except subprocess.CalledProcessError as ex:
                need(ex.returncode==4 and ex.stderr.strip()==why,'damaged '+ex.stderr[:80])
                failures[why]=ex.returncode
            else:raise ValueError('accepted '+why)
    return failures
def inspect(folder,plan,a,b,sanitize=False):
    need(0<=a<b<=len(plan),'slice')
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        t=Path(tmp)
        for key,s,before in plan[a:b]:
            prior=folder/(before+'.bin')if before else None
            u=ledger(folder,key,s,prior,make=False,review=True,at=t,no_sanitize=not sanitize)
            need(sh(t/(key+'.bin'))==sh(folder/(key+'.bin'))==u['projection'],'derivation')
def sourcepins():
    p=cert('iris1')
    need(sh(I/'certificate.json')=='cbf724e08915c5b33ef2131284f85b6c5ff5d6af2f793f823cb9b3a1cd931879','parent')
    for k,h in p['files'].items():need(sh(I/k)==h,'ancestor '+k)
    for k,h in p['imports'].items():need(sh(P/k)==h,'import '+k)
    need(p['engine']==panes.pin()and cert('tumbler')['guard']==2357,'parent evidence')
    return dict(iris=sh(I/'certificate.json'),controls=panes.titles(),guard=2357)
def shape(k,videoAgain=False):
    a=video.stored(k);d,b,labels=a
    if videoAgain:
        f,v,w=video.cases(k)
        need(b==v and json.loads(json.dumps([f,w]))==[d,labels],'film')
    need(d['state']==sh(video.game(k))and
          d['source']==list(map(sh,[video.g.START,video.g.EXE,video.g.MOVIE])),'replay sources')
    need(d['traces'][0]==video.origin(k)and len(d['traces'])==(109 if k==2 else 98),'arrival')
    need(len(labels)==d['pairs']==(1878 if k==2 else 885) and d['springs']==(44 if k==2 else 0),'physical')
    return {key:d[key]for key in ('state','source','hash','paths','pairs','springs','stops')}
~~~~~~

<a id="src-saddle-py"></a>
## saddle.py

[回到本节](README.md)

~~~~~~python
"""Eastern pressure cells. The timing guard is independent of the hash policy."""
from stroke import *
from table import Scheme,ledger
rules['cheap']=r'''
    if(day<=9){
        flags|=55+4096;
    }
    if(x>=250&&y<=121){
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
    if(channel>=910&&x>=38)flags|=2;
'''
def rig(suffix,tag='2D',n=108):
    c=refine(tag,suffix)
    return Scheme(tag,n,320,c)
B=D/'bridges'
def trial(which,start='base',prev=None,n=108,review=True):
    a=rig(which,n=n)
    return ledger(B,start,a,B/(prev+'.bin')if prev else None,True,review)
if __name__=='__main__':
    tag,n,lab,mask,*old=sys.argv[1:]
    fn=lambda t:refine(t,tag)
    w=solve('2D',int(n),320,lab,*old,paint=bool(int(mask)),fn=fn)
    if not int(mask):
        from lens import peek
        peek(D/(lab+'.out'),6)
~~~~~~

<a id="src-sentry-py"></a>
## sentry.py

[回到本节](README.md)

~~~~~~python
"""Room-specific checks, independently using the original saved level grid."""
from optics import *
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
def profile(k=2):
    data=read(ROOT/'fork1/race_resume'/(str(k)+'.state'))
    f=data['solids'];a=world(k).splitlines()[-33:]
    rooms=atlas()[1]
    lv=rooms[str(k)]
    x0,y0=[lv[j]for j in ['x','y']]
    need(f['origin']==[x0-32,y0-32]and f['cellsX']==48 and f['cellsY']==31 and
         f['cellWidth']==f['cellHeight']==8 and a[:30]==[v[1:-1]for v in f['rows'][1:]],'grid')
    need(Counter(t['type']for t in lv['entities'])==(
        dict(spikesUp=3,jumpThru=1,strawberry=1,spring=1)if k==2 else
        dict(spikesUp=5,jumpThru=1,strawberry=1,wire=2)),'sprites')
    need(not lv['triggers']and lv['spawns']==([[264,-24]] if k==2 else [[528,-200]]),'respawn')
    need(all(not t['attrs'].get('winged')and not t.get('nodes') for t in lv['entities']if t['type']=='strawberry'),'no seeds')
    p,=[v for v in lv['entities']if v['type']=='jumpThru']
    px,py,pw=p['x']-x0,p['y']-y0,p['width']
    need((px,py,pw)==((8,160,40)if k==2 else (16,168,32)),'slat')
    @lru_cache(None)
    def rock(x,y,h):
        return any(f['rows'][j][t]!='0'for j in range((y-h+32)//8,(y-1+32)//8+1)
                   for t in range((x-4+32)//8,(x+3+32)//8+1))
    return lv,rooms[str(k-1)],rock,px,py,pw
def sockets(k=2):
    a,old,rock,px,py,pw=profile(k);bottom=old['x']+old['width']-a['x']
    need(bottom==(80 if k==2 else 64)and old['x']<=a['x'],'bond')
    facts=cert('landmarks')
    top=facts['firstFrontiers'][str(k)]
    need(facts['conditionedRoof'][str(k)]['ok'] and
         facts['conditionedRoof'][str(k)]['targets']==[{'1':'2','2':'3','3':'4'}[str(k)]],'up')
    lo,hi=([12,44]if k==2 else[20,44])
    need(len(top)==1 and top[0]['floorX']==[[a['x']+lo,a['x']+hi]]and
         top[0]['readyFloorY']==[a['y']+175]*2,'cut')
    checked=0
    for y in range(181,189 if k==2 else 196):
        for x in range(4,bottom):
            for h in [6,11]:
                if rock(x,y,h):continue
                need(old['y']<=y+a['y']-h/2+12<old['y']+old['height'] and not rock(x,y+4,h),'down')
                checked+=1
    # No legal pre-H state near the lower left can enter from the east under the block.
    for y in range(1,196):
        for x in range(4,12):
            if y<=180:need(rock(x,y,6),'west')
            need(rock(320-x,y,6),'east')
    if k==2:
        need(all(rock(x,y,6)for x in range(48,88)for y in range(161,202)),'collar')
    # The slat overlaps the player for at most 15 columns in height.
    b=0;ends=Counter()
    for x in range(px-3,px+pw+4):
        for h in (6,11):
            for y in range(py+1,py+5+h):
                if rock(x,y,h):continue
                need(not rock(x,y-1,h),'free rise')
                if y-py<=6:
                    need(all(not rock(x,j,h)for j in range(py,y)),'alignment')
                b+=1;ends[h]+=1
    need(all(e['x']-a['x']>=px+pw+8 for e in a['entities'] if e['type']=='spikesUp'),'drift test')
    # Enumerate down-correction *solid* side reach; no first-cell loss.
    exits=0;duck=0
    for y in range(8,193,8):
        for x in range(12,309):
            for h in [6,11]:
                if rock(x,y,h):continue
                lip=px-4<x<px+pw+4 and py==y
                if not(lip or rock(x,y+1,h)):continue
                if h==6 and rock(x,y,11):duck+=1
                for s in [-1,1]:
                    for d in range(1,5):
                        j=x+s*d
                        if rock(j,y+1,h)or(px-4<j<px+pw+4 and y==py):continue
                        need(all(not rock(x+i*s,y,h)for i in range(1,d+1)),'through')
                        exits+=1
    return [bottom,checked,b,ends[6],ends[11],exits,duck]
def corridor():
    a,prev,rock,px,py,pw=profile()
    tests=0
    # No f<=101 suffix can switch to the exit without returning low.
    for y in range(1,102):
        for h in [6,11]:
            for x in range(261,309):
                need(rock(x,y,h)==(not 276<=x<=300),'shaft')
                tests+=1
            if y<=5:need(all(rock(x,y,h)for x in range(4,276)),'false door')
            if y>=99:
                need(all(rock(x,y,h) or not rock(x,y+3,h)for x in range(12,301)),'adjacency')
    # Small-body overlap is impossible above/below the spring on the pillar;
    # moving straight to the top has no side correction or upper obstacle.
    for x in range(109,132):
        for y in range(137,145):need(not rock(x,y,11),'spring return')
        for y in range(145,155):need(rock(x,y,6),'spring support')
    for y in range(160,176):
        for x in range(8,49):
            for h in [6,11]:
                need(rock(x,y,h)==(not 12<=x<=44) if y>160 else rock(x,y,h)==(x<12),'inlet')
    return tests
def speed():
    # Unit interval LSB errors from pre-checked 32b projection.
    r=3*Q(1,10**6)
    need(180*dt-r>3 and 240*dt-r>4,'direction')
    need(Q(1,2)+170*dt+r<4,'away')
    need(6*(900*dt+Q(1,2**16))<105 and (6*40+5*105)*dt+Q(51,100)<15,'last H')
    need(6*145*dt+Q(51,100)<16,'through six')
    need(11*40001+16*31670+10000<97*10000 and
         32*40001+10000<131*10000,'gate')
    need(185*dt+Q(1,2**20)<Q(6167,2000),'phase rate')
    z=cert('tumbler')['geometry']
    need(z['after'][0]==[252,284,-23,11,2450] and z['before']==[516,540,-181,-135,2970],'tubes')
    return dict(entrance=z['after'][0],tall=z['before'],rate=[11,16],duration=28)
if __name__=='__main__':print(sockets(),corridor(),speed())
~~~~~~

<a id="src-silver-py"></a>
## silver.py

[回到本节](README.md)

~~~~~~python

from crop import *
rules['silver']=r'''
    if(day<=12){
       flags|=63+4096;
       if(channel>580)key|=K(min(63,(channel-575)/24))<<57;
    }
    if(day>12&&channel>=935&&x>=43&&x<242){
       flags|=15+32;
       if(x>118||channel>=1490){
           key|=K(min(63,max(0,channel-1200)/23))<<57;
           if(x>=145)flags|=16;
       }
    }
    if(x>=242&&y<=145){
       flags|=63+128;
       key|=K(a.high?a.high:(15+int(a.attack)))<<57;
    }
'''
if __name__=='__main__':nextday('s2','silver','s1',98)
~~~~~~

<a id="src-slat-cc"></a>
## slat.cc

[回到本节](README.md)

~~~~~~cpp
void prepare(int x,int f,int q,Sky a){
    if(a.ground||a.u<0||!overlay(x,f,1)){
        settleSnap(x,f,q,a);return;
    }
    // If climbing up is not certain, explicitly allow a frame without drift.
    if(q==C)settleSnap(x,f,q,a);
    for(int h=0;h<=1;h++)if(a.allows(h)){
        Sky m=a;m.choose(h);
        if(!overlay(x,f,h)){
            settleSnap(x,f,q,m);continue;
        }
        if(a.d>0){
            Sky r=m;r.u=min(int(a.u),0);settleSnap(x,f,q,r);
        }
        m.d=min(0,int(a.d));
        for(int rise:{0,1}){
            int up=m.ay+2401-Q*rise,dn=m.by-2399+Q*rise;
            if(up<0||dn<0)continue;
            Sky s=m;s.ay=cl(up,Q);s.by=cl(dn,Q);
            settleSnap(x,f-rise,q,s);
        }
    }
}
~~~~~~

<a id="src-spool-py"></a>
## spool.py

[回到本节](README.md)

~~~~~~python

from feather import *
rules['frost']=r'''
   if(day<=9){
       flags|=63+4096;
       if(channel>=560)key|=K(min(63,(channel-560)/17))<<57;
   }else if(x<93){
       flags|=1+2+8;
       if(channel>940){
          flags|=4+32;
          if(channel>=1220)key|=K(min(63,(channel-1220)/22))<<57;
       }
   }
   if(x>=93&&x<=158&&y>=75&&y<=118){
       flags|=15+128;
       if(day>=21&&x>104){
          flags|=16+32;
          if(a.high||a.half)key|=K(a.high?a.high:16+a.half)<<57;
          else if(y>=93&&y<=99){
              key|=K(32+min(7,max(0,int(a.ay))/480)+min(3,max(0,int(a.by))/950)*8)<<57;
          }else if(channel>=1060)key|=K(min(31,(channel-1060)/33))<<57;
       }
   }else if(x>=140&&x<255&&channel>850){
       flags|=63;
       key|=K(min(63,(channel-850)/24))<<57;
   }
   if(x>=255){
       flags|=7+128;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
if __name__=='__main__':refresh('e89','frost','d89')
~~~~~~

<a id="src-spring-cc"></a>
## spring.cc

[回到本节](README.md)

~~~~~~cpp
void emit(int x,int y,int q,Sky a){
    if(bouncing(x,y)&&a.d>=0){
        // Optional when testing by the larger collision body.  On a real
        // spring, Speed.X is 0, but unspent dash markers and retention
        // can survive.  Do not propagate a dash label after SuperBounce.
        Sky b=a;b.vx(0);b.vy(185*YS);b.nojump();b.kick=11;
        b.grace=b.attack=b.extra=b.i2=b.refund=0;b.charged=1;b.freeY();b.either();
        for(int t=137;t<=139;t++)settle(x,t,N,b);
    }
    settle(x,y,q,a);
}
~~~~~~

<a id="src-stroke-py"></a>
## stroke.py

[回到本节](README.md)

~~~~~~python
from diode import *
# 2: West intake. Distinguishes a live pure up from the remaining entries.
def intake(s):
    s=overlay(s,[
        ('c.attack=18;c.extra=18;c.i2=18;c.refund=12;c.hop=1;', 'c.attack=18;'),
        ('a.refund=12;a.hop=1;', 'a.refund=12;a.hop=1;a.extra=18;a.i2=18;'),
        ('a.r=cl(a.r,240*XS+1);a.l=cl(a.l,240*XS+1);','a.r=cl(a.r,180*XS);a.l=cl(a.l,180*XS);'),
        ('a.wr[i]=cl(a.wr[i],280*XS+1);','a.wr[i]=cl(a.wr[i],(i==0?280:220)*XS+1);'),
        ('a.wl[i]=cl(a.wl[i],280*XS+1);','a.wl[i]=cl(a.wl[i],(i==0?280:220)*XS+1);'),
    ])
    return s
rules['drive']=r'''
    if(day<=11&&channel>420){
        flags|=15+4096;
        key|=K(min(61,max(0,channel-400)/21))<<57;
    }
    if(x<50&&day<=16)flags|=5+4096;
    if(x>=44&&x<=226&&channel>=900&&day>11){
       flags|=1+2+4+8+32;
       if(channel>=1140)key|=K(min(62,max(0,channel-1110)/35))<<57;
    }
    if(y<123&&x>=228){
       flags|=7+128;
       key|=K(a.high)<<58;
    }
'''
rules['chute']=r'''
    if(day<=14&&channel>560){
       flags|=15+32;
    }
    if(day<=11)flags|=4096+7;
    if(channel>=720&&x>=37&&x<=248){
       flags|=7+8+32;
    }
    if(x>248&&y<=124){
       flags|=13+128;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
def refine(tag,name='chute'):
    return intake(enrich(tag,name))
def sweep(name,old,label,n=98,mode=320,mask=True):
    s=solve('2D',n,mode,label,old,mask,fn=lambda t:refine(t,name))
    if not mask:
        from lens import peek
        peek(D/(label+'.out'),1)
    return s
if __name__=='__main__':
    rule,before,l,*params=sys.argv[1:]
    sweep(rule,before,l,n=int(params[0])if params else 98,mask='t'not in params)
~~~~~~

<a id="src-studio-py"></a>
## studio.py

[回到本节](README.md)

~~~~~~python
from garage import *
from crop import crop
rules['stock']=r'''
    if(day<=10){
       flags|=63;
       key|=K(min(63,max(0,channel-700)/26))<<57;
    }
    if(day>=11&&channel>=900){
        flags|=1+2+8;
        if(x>119&&x<252)flags|=32;
    }
    if(x>90&&x<150&&y<113){
       flags|=7+128;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
    if(x>=238&&y<=70)flags|=7+128;
'''
def first(n,r='stock'):
    p=garage/('alpha'+str(n)+'.bin')
    need(not p.exists(),'new cut')
    p.write_bytes(crop(garage/'alpha.bin',n))
    return trip('b'+str(n),r,'alpha'+str(n),n=n)
if __name__=='__main__': first(int(sys.argv[1]))
~~~~~~

<a id="src-table-py"></a>
## table.py

[回到本节](README.md)

~~~~~~python
"""Certificate ledger for one or many entrances.
Every invocation rebuilds from those entrances; no floating point
checkpoint projections or time caches cross a run boundary."""
from optics import *
import ledger as old
import gzip,json
from dataclasses import dataclass
@dataclass(frozen=True)
class Scheme:
    tag:str
    ticks:int
    mode:int
    source:str
def reviewer(s):
    a=old.reference(s)
    launch=s[s.index('constexpr char entryType'):s.index('#ifndef PROFILE')]
    a=a[:a.index('void launch(){')]+launch+a[a.index('int main(int argc'):]
    return overlay(a,[
      ('req(route[1].open.n==1,"entrance");','req(route[1].open.n>0,"entrance");'),
      ('req(stopAt==79,"deadline");','req(stopAt>0&&stopAt<=200,"deadline");'),
      ('cout<<"checked "<<route[1].open.live(0)<<" "<<audited', '''unsigned open=0;
    for(uint32_t i=0;i<route[1].open.n;i++)open+=route[1].open.live(i);
    cout<<"checked "<<open<<" "<<route[1].open.n<<" "<<audited'''),
      ('parent=i;\n        if(accepted)', 'parent=i;inlet=k>>63;\n        if(accepted)'),
      ('        horizontal(X(k)','        inlet=k>>63;horizontal(X(k)'),
      ('        vertical(X(k)','        inlet=k>>63;vertical(X(k)'),
    ])
def lens(y,n,checking=False):
    lines=y.splitlines()
    rows=[list(map(int,a.split()))for a in lines if a[0].isdigit()]
    core=[r[:5]for r in rows];b=lines[-1].split()
    need(len(rows)==n and [q[0]for q in core]==list(range(1,n+1))and all(x[4]==z[1]for x,z in zip(rows,rows[1:])),'calendar')
    if checking:
        need(b[0]=='checked'and len(b)==6,'check')
        goals=[r[0]for r in rows if r[-1]]
        counts=[r[5]for r in rows]
        bill=list(map(int,b[3:]))
        need(bill==rows[-1][6:],'bill')
    else:
        need(b[0]=='root'and len(b)==3,'root')
        goals=[int(a.split()[1])for a in lines if a.startswith('Goal')]
        labels=[list(map(int,t[2:].split()))for t in lines if t.startswith('V ')][::-1]
        need(len(labels)==n and all(q[0]+1==r[0]and q[1]==r[1]for q,r in zip(labels,rows)),'layer')
        counts=[q[2]for q in labels]
        bill=None
    op,total=map(int,b[1:3])
    need(total==rows[0][1]and 0<=op<=total and bool(op)==bool(goals),'source')
    need(bool(counts[0])==bool(op) and counts[0]<=op,'first plane')
    return dict(first=min(goals)if goals else 0,roots=[op,total,counts[0]],slots=sum(counts[1:]),peak=max(z[1]for z in rows),
                count=[sum(q[j]for q in rows)for j in [1,2,3]],fields=old.shrows(counts),sizes=old.shrows(core)),bill
def header(s):
    return dict(scenario=[s.tag,s.ticks,s.mode],production=old.bodyhash(old.original(s.source)),
                review=old.bodyhash(reviewer(s.source)),program=old.bodyhash(s.source))
def ledger(folder,title,s,before=None,make=False,review=True,no_sanitize=True,at=None,timeout=289,certify=False):
    folder.mkdir(exist_ok=True)
    out=folder if at is None else at
    table=folder/(title+'.entry.json'); bits=folder/(title+'.gz')
    proj=out/(title+'.bin');chart=folder/(title+'.out')
    meta={**header(s),'incoming':sh(before)if before else None}
    a=read(table) if table.is_file()else{}
    before=before if before else '-'
    def run(path,snippet,inp,params,opts):
        t0=time.perf_counter()
        try:
            exe=compile(path,snippet,opts)
            ans=wsl(exe,inp,*params,timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            log=D/f'reject-{time.time_ns()}.log'
            log.write_text(str(err.stderr)+'\n'+str(err.stdout)+'\n'+str(err),encoding='utf8')
            print(log,str(err.stderr)[:660],str(err.stdout)[-180:],flush=True);raise
        return ans,round(time.perf_counter()-t0,1)
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        v=Path(tmp);p=v/'tint';r=v/'map';r.write_bytes(world(int(s.tag[0])).encode())
        if make:
            need(at is None and not table.exists(),'new')
            params=[str(s.ticks),str(s.mode),'0',proj,before,p]
            y,t=run(v,old.original(s.source),r,params,())
            chart.write_bytes(y.encode())
            info,_=lens(y,s.ticks)
            b=p.read_bytes()
            bits.write_bytes(gzip.compress(b,compresslevel=2,mtime=0))
            a=dict(**meta,producer=sh(chart),bits=sh(bits),plain=hashlib.sha256(b).hexdigest(),projection=sh(proj),data=info)
            keep(table,a,True)
            print(title,'generate',t,info['first'],info['slots'],info['peak'],flush=True)
        if review:
            need(all(a.get(u)==w for u,w in meta.items())and a['bits']==sh(bits)and a['producer']==sh(chart),'package')
            p.write_bytes(gzip.decompress(bits.read_bytes()))
            need(sh(p)==a['plain'],'payload')
            fresh=v/'project';opts=()if no_sanitize else ('-O2','-fsanitize=undefined','-fno-sanitize-recover=all')
            y,t=run(v,reviewer(s.source),r,[str(s.ticks),str(s.mode),fresh,before,p],opts)
            info,cost=lens(y,s.ticks,True)
            need(sh(fresh)==a['projection']and info==a['data']and lens(chart.read_text(),s.ticks)[0]==info,'derivation')
            if not make:
                need(at is not None,'read-only')
                proj.write_bytes(fresh.read_bytes())
            print(title,'audit',t,info['first'],info['slots'],cost,flush=True)
            paper=folder/(title+'.checked.json')
            if certify:need(not paper.exists(),'already recorded')
            keep(paper,dict(hash=old.bodyhash(y),checks=cost),make or certify)
    return a
~~~~~~

<a id="src-upper-cc"></a>
## upper.cc

[回到本节](README.md)

~~~~~~cpp
// Timeless overapproximation. After the inlet restrictions have expired,
// inclusion in *one actually expanded* ancestor suffices. No time masks.
vector<Spot> cache;
long long suppressed=0;
bool skip(Spot &z){
    if(day<9)return false;
    if(cache.empty())cache.resize(1<<22);
    auto &old=cache[Tank::mix(z.id)&(cache.size()-1)];
    if(old.id==z.id){
        if(old.a.covers(z.a)){suppressed++;return true;}
        if(mode&(1<<18))z.a.join(old.a);
    }
    old=z;
    return false;
}
~~~~~~

<a id="src-verify-prism-py"></a>
## verify_prism.py

[回到本节](README.md)

~~~~~~python

"""Bound the compulsory room 2 segment; do not control game or update time."""
from prismtests import *
import silver,argparse
FILES='''optics.py slat.cc spring.cc guard.py diode.py stroke.py table.py saddle.py chord.py
leanmem.py focus.py crop.py silver.py vista.py witness.py sentry.py Gate.lean Prism.lean panes.py
raster.py prismtests.py verify_prism.py cases2.rows cases2.json
failure-1797763724436413300.txt measured-first.log'''.split()
def series():
    return [('restart',Scheme('2R',83,64,bound(generate('2R'))),None),
            ('base',rig('cheap'),None),('x1',rig('port'),'base'),('x2',rig('chute'),'x1'),
            ('s0',focus('drive',n=98),'x2q98'),('s1',focus('dart',n=98),'s0')]
def price(cases,seq):
    # A bound can be read from every independently verified complete relaxation.
    # A zero first date means no release through the challenge horizon.
    fee=[t or a.ticks+1 for (_,a,_),t in zip(seq,cases['first'],strict=True)]
    c=cert('iris1')['bill']
    need(c['items']==[120,119,207,105,128]and c['first9']==1387 and c['after9']==[755,791]and
        c['upper']==2887 and c['mid']==708 and c['lower']==2142 and c['west']==2178,'cost base')
    m=max(fee[1:]);reset=fee[0]+28-2+40;reentry=37*3+7+33-2
    need(97<=m<=109 and reset==150 and reentry==149,'horizons')
    second=min(m+40,reset,reentry)
    terms=c['items'].copy();terms[1]=second
    six=sum(terms);nine=six+c['mid']
    a,b=[nine+p for p in c['after9']]
    need(terms[0]+terms[1]<=269 and six==600+m and
         b==a+36<cert('tumbler')['guard'] and a-c['lower']==m-79,'arithmetic')
    return dict(releases=fee,second=second,alternatives=[m+40,reset,reentry],
                items=terms,first3=sum(terms[:2]),first6=six,mid=c['mid'],first9=nine,
                segment=c['segment'],fork=[nine+p for p in c['segment']],after9=c['after9'],
                lower=a,west=b,ms=17*a,westMs=17*b,upper=c['upper'],gap=c['upper']-a,optimal=False)
def main(write=False,films=False,motion=False,arcs=None,sanitize=False):
    series0=series()
    pa=sourcepins();names={p:sh(D/p)for p in FILES}
    labels=[r[0]for r in series0]
    if 's0'in labels:
        short=restriction('x2','x2q98',98)
        names['bridges/'+short.name]=sh(short)
    if arcs:inspect(B,series0,*arcs,sanitize=sanitize)
    info=validate(B,series0)
    need(all(d==[99,99,66]or(d[1:]==[99,0]and d[0]==0)or d==[0,1,0]
             for d in [v['entry']['data']['roots']for v in info['data'].values()]),'inlets')
    bill=price(info,series0)
    logic=dict(board=panes.material(2),straight=panes.corridor(),speed=panes.speed(),
               lemmas=panes.proofs(),broken=challenge(B,series0[1]))
    v=D/'coverage.json'
    if write or films or motion:
        sample={'basic':series0[1][1],'firstpass':series0[3][1],'last':series0[-1][1]}
        keep(v,independently(2,sample,films or write),write)
    rec=read(v)
    need(rec['check']==shape(2)and rec['real']==1916 and rec['widened']==7664 and
        all(q.startswith('tested 9580 miss 0 ')for q in rec['output'].values())and
        sorted(rec['defects'])==['credit','plate','spring'],'controller')
    names[v.name]=sh(v)
    final=dict(parents=pa,files=names,logic=logic,stages=info,controls=rec,bill=bill,liveGameAdvanced=False,
               scope='First paid room 2 to first paid room 3; no alignment assumption on arrival; not a route or optimality.')
    t=D/'certificate.json';keep(t,final,write)
    print('Prism 2',bill['second'],bill['first3'],bill['lower'],bill['west'],bill['gap'],info['first'],info['checks'],sh(t))
    return final
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--write',action='store_true')
    a.add_argument('--films',action='store_true')
    a.add_argument('--motion',action='store_true')
    a.add_argument('--arcs',nargs=2,type=int,metavar=('FIRST','STOP'))
    a.add_argument('--sanitize',action='store_true')
    main(**vars(a.parse_args()))
~~~~~~

<a id="src-vista-py"></a>
## vista.py

[回到本节](README.md)

~~~~~~python
from optics import *
import samples as S
from proofreads import g
import random,collections,json
def game(k):return ROOT/'fork1/race_resume'/f'{k}.state'
def body(k,p):
    flag=p['varJumpSpeed']==-185
    a=S.real(p if not flag else {**p,'varJumpSpeed':-105})
    a[0]-=[0,0,240,496][k];a[1]+=(k-1)*184
    if flag:a[19+12]=a[19+4];a[19+4]=0
    return a
def origin(k):
    v=read(game(k))
    p=next(r for r in v['entities']if r['type']=='Celeste.Player')
    m=next(c['f']['state']for c in p['c']if c['type']=='Monocle.StateMachine')
    return body(k,{**p['f'],'StateMachine.State':m})
def bat(k,jobs):
    batches=[dict(batch=jobs[i:i+80])for i in range(0,len(jobs),80)]
    for i in range(0,len(batches),55):
        req=[dict(state=g.wslpath(game(k)))]+batches[i:i+55]
        for p in g.runs(req)[1:]:
            for row in p['results']:
                need(row['ok']and not row.get('warnings'),'authority')
                yield row
def cases(k=2,count=600):
    raw=g.sim.expand(g.ROW[k-1])
    def test(plan):return dict(inputs=g.sim.compress(plan),time=True,player=True,rows='last',stop_on_room=False)
    key=['','R','L','U','D','R,G','L,G','R,J,K','L,J,K','G,J,K','R,G,J,K','L,G,J,K',
       'D,R,X','U,R,Z','L,D,X,J','R,G,U,X','R,Z,J','U,X','L,U,X','L,G,U','R,G,U','R,D,J,K','L,D,J,K',
       'J','K','G','D,G','Z','X','R,G,J','L,G,K','L,U,Z','R,U,J','R,G,D','L,D,G,K,J','L,G,X,J,K']
    full,=g.runs([dict(inputs=g.join(g.ROW),time=True,stop_on_room=False)])
    off=read(game(k))['frame']-read(g.START)['frame']
    t0=full['times'][off-1]//170000;need(t0==(120 if k==2 else 269),'origin')
    tmp=[]
    canonical=[origin(k)]
    for i,u in enumerate(raw):
        if full['times'][off+i]==full['times'][off+i-1]:continue
        t=full['times'][off+i]//170000-t0
        for j,w in enumerate(dict.fromkeys([u]+key)):
            tmp.append((t,i,j,test(raw[:i]+[w])))
    rows={};tags=collections.Counter()
    for (t,i,j,v),r in zip(tmp,bat(k,[x[-1]for x in tmp]),strict=True):
        if not j:need(r['frames'][-1]==full['frames'][off+i],'origin trace')
        if r['stop']=='death' or r['transitioning']:
            tags[r['stop']]+=1;continue
        need(r['stop']=='done'and r['time']==t*170000,'clock')
        new=body(k,r['player']);before=canonical[t-1]
        if not j:
            need(t==len(canonical),'ordering')
            canonical.append(new)
        rows.setdefault(tuple(before+new),(t,i,j,v['inputs']))
    rng=random.Random(45000+k)
    vset={}
    for i in range(count):
        s=raw[:rng.randrange(len(raw))]
        for _ in range(rng.randrange(1,4)):
            s+=[rng.choice(key)]*rng.randint(1,21)
        vset.setdefault(tuple(s),rng.choice(key))
    if k==2:
        # near and at the spring. Include carried wall speeds and
        # alternate releases rather than a synthetic spring state.
        for i in (0,5,8,13,15,24,27,29,30):
            for x in ['R','R,D','R,J','R,D,X','R,X','R,Z','R,G,J,K']:
                for n in range(1,47):
                    vset[tuple(raw[:i]+[x]*n)]=x
    jobs=[a for s,x in vset.items()for a in(test(list(s)),test(list(s)+[x]))]
    it=iter(bat(k,jobs))
    for i in range(len(vset)):
        a,b=next(it),next(it)
        if b['stop']!='done'or b['room']!=str(k)or b['transitioning']or a['room']!=str(k)or a['transitioning']or a['stop']!='done':continue
        if a['time']==b['time']:continue
        t=b['time']//170000
        r1=body(k,a['player']);r2=body(k,b['player'])
        rows.setdefault(tuple(r1+r2),(t,-1,0,jobs[2*i+1]['inputs']))
    allz=S.summarize(rows,len(vset)+len(tmp),tags)
    allz[0]['state']=sh(game(k))
    allz[0]['traces']=canonical
    allz[0]['sp']=sum(r[31]or r[66] for r in rows)
    allz[0]['springs']=sum(1 for r in rows if r[31]or r[66])
    return allz
def probe(a,k=2,mode=320,tag='test'):
    d,b,h=a
    with tempfile.TemporaryDirectory(dir=D)as v:
        w=Path(v);p=w/'keys';p.write_bytes(b)
        x=w/'room';x.write_bytes(world(k).encode())
        c=compile(w,'#define PROFILE\n'+generate(str(k)+'D')+'\n'+code('probe.cc'))
        r=wsl(c,x,p,str(mode),'extra')
        print(tag,len(h),d['springs'],r.splitlines()[-1],flush=True)
        if not r.startswith('tested'):
            err=[int(v.split()[1])for v in r.splitlines()if v.startswith('miss')]
            name='leak-'+str(time.time_ns())
            keep(D/(name+'.json'),dict(data=d,material=generate(str(k)+'D'),rows=[(h[t],b.splitlines()[t].decode())for t in err[:50]],report=r),True)
            print(name,r[:580]);raise ValueError('motion')
        return r
def stored(k):
    m,b=read(D/f'cases{k}.json')
    a=(D/f'cases{k}.rows').read_bytes()
    need(hashlib.sha256(a).hexdigest()==m['hash'],'data')
    return m,a,b
if __name__=='__main__':
    k=int(sys.argv[1])
    if len(sys.argv)==2:
        r=cases(k);d,b,x=r
        keep(D/f'cases{k}.json',[d,x],True)
        (D/f'cases{k}.rows').write_bytes(b)
    else:r=stored(k)
    probe(r,k)
~~~~~~

<a id="src-witness-py"></a>
## witness.py

[回到本节](README.md)

~~~~~~python
"""Additional control evidence. Uses only simulator button streams and exposed states."""
from vista import *
from focus import focus
import numpy as np
def old2():
    proof=cert('baton')['controls']
    root=proof['armed']['inputs'];other=proof['counterexample']['inputs']
    movie=g.sim.expand(other)
    r,=g.runs([dict(inputs=other,time=True,stop_on_room=False)])
    t=r['times'].index(196*170000)
    need(r['frames'][t][1:5]==[253,-9,0,-105],'Baton')
    seeds={'angle':g.sim.compress(movie[:t+1]),'retained':root}
    raw=g.sim.expand(g.join(g.ROW))
    seeds['race']=g.sim.compress(raw[:132])
    jobs=[]
    for k,q in seeds.items():
        jobs.append((k,q))
    for i in range(t+1,len(movie)):jobs.append(('angle%d'%(i-t),g.sim.compress(movie[:i+1])))
    for n,q in enumerate(proof['armed']['suffix'][1:]):
        v=g.sim.expand(q)
        for i in range(len(v)):jobs.append((f'w{n}/{i+1}',root+g.sim.compress(v[:i+1])))
    rows={}
    for (k,w),r in zip(jobs,S.batch([dict(inputs=w,time=True,stop_on_room=False,rows='last',player=True)for k,w in jobs]),strict=True):
        need(r['room']=='2'and not r['transitioning'],'seam')
        p=r['player']
        rows[k]=[r['time']//170000,*body(2,p),p['wallSpeedRetained'],p['varJumpSpeed']]
    need(rows['retained'][1:3]==[12,175]and rows['retained'][-2]==-61.66671 and rows['retained'][1+15]==371,'cold')
    need(rows['angle'][1:3]==[13,175] and rows['angle'][1+19+3]>0,'hot')
    need(rows['race'][1:]==origin(2)+[243.49976,-105],'campaign')
    pairs=[]
    for i in range(2):
        p=rows['retained']
        for j in range(1,7):
            q=rows[f'w{i}/{j}']
            need(q[0]==p[0]+1,'clock')
            pairs.append([q[0]-189,1,*p[1:36],*q[1:36]])
            p=q
        need(12<=p[1]<=44 and 160<=p[2]<=175,'collar')
    prev=rows['angle']
    for r in [v for k,v in rows.items()if k.startswith('angle')][1:]:
        if r[0]==prev[0]:continue
        need(r[0]==prev[0]+1,'tick')
        pairs.append([r[0]-196,0,*prev[1:36],*r[1:36]])
        prev=r
    need(prev[0]>=220 and any(q[0]==24 and not q[1]and q[37+5]==9600 for q in pairs),'late')
    return rows,pairs
def probe_code(source):
    from optics import inject,code
    a=code('probe.cc')
    a=inject(a,'while(file>>u){','while(file>>u>>day>>inlet){')
    a=inject(a,'stopAt=98;day=1;', 'stopAt=205;day=1;')
    return '#define PROFILE\n'+source+'\n'+a
def oldrows(k=2):
    data,v,jobs=stored(k)
    arr=np.fromstring(v.decode(),sep=' ',dtype=np.int32).reshape(-1,71)
    samples=[]
    for n,b in zip(jobs,arr):
        if n[0]>=133:continue
        samples.append([n[0],1,*b[1:].tolist()])
    return samples
def runrows(rows,sources,k=2):
    from optics import compile
    out={}
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        path=Path(tmp)
        block=path/'unit';board=path/'map'
        block.write_bytes(''.join(' '.join(map(str,[i,*u]))+'\n' for i,u in enumerate(rows)).encode())
        board.write_bytes(world(k).encode())
        for label,s in sources.items():
            blob=probe_code(s.source)
            exe=compile(path,blob)
            w=wsl(exe,board,block,str(s.mode),'more')
            out[label]=w.strip()
            if not w.startswith('tested '+str(len(rows))+' miss 0 '):
                bad=D/('drift-'+str(time.time_ns())+'.json')
                ids=[int(p.split()[1])for p in w.splitlines()if p.startswith('miss ')]
                keep(bad,dict(program=blob,label=label,rejected=[rows[i]for i in ids[:50]],ids=ids,detail=w),True)
                print(bad,w[:490]);raise ValueError(label)
    return out
def examine(k=2):
    a,b=old2()
    print(len(a),len(b))
    rows=oldrows(k)+b
    from saddle import rig
    print(runrows(rows,dict(basic=rig('cheap'),last=focus('day')),k))
if __name__=='__main__':examine()
~~~~~~
