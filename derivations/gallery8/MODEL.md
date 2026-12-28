# gallery8 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Gallery.lean](Gallery.lean)

- [All.lean](#src-all-lean)
- [apron8.py](#src-apron8-py)
- [arch8.py](#src-arch8-py)
- [azure8.py](#src-azure8-py)
- [bell8.py](#src-bell8-py)
- [cheek.py](#src-cheek-py)
- [chime8.py](#src-chime8-py)
- [contact8.py](#src-contact8-py)
- [dome8.py](#src-dome8-py)
- [lattice8.py](#src-lattice8-py)
- [mark8.py](#src-mark8-py)
- [net8.py](#src-net8-py)
- [rafter8.py](#src-rafter8-py)
- [Reduct.lean](#src-reduct-lean)
- [separate.py](#src-separate-py)
- [stone.py](#src-stone-py)
- [vault8.py](#src-vault8-py)
- [verify_gallery.py](#src-verify-gallery-py)

<a id="src-all-lean"></a>
## All.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Gallery
abbrev Edge := Nat × Nat × Nat
inductive Walk (es : List Edge) : Nat → Nat → Prop where
  | start : Walk es 0 0
  | snoc {i j c t u : Nat} (pre : Walk es i t) (edge : (i,j,c) ∈ es) (pay : t+c ≤ u) :
      Walk es j u
def Good (h : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (h e.2.1 ≤ h e.1+e.2.2)
theorem bound (h : Nat → Nat) (es : List Edge) (z : h 0 = 0) (ok : Good h es = true)
    {i t : Nat} (w : Walk es i t) : h i ≤ t := by
  unfold Good at ok
  induction w with
  | start => exact Nat.le_of_eq z
  | @snoc i j c t u _ edge pay prev =>
    have q : h j ≤ h i + c := of_decide_eq_true (List.all_eq_true.mp ok (i,j,c) edge)
    omega

-- A local schedule, not a synthetic change of physical time.
theorem opened (s d : Int) (born : s ≥ 31) (before : d ≤ 48) (after : d > s) :
    1 ≤ d-s ∧ d-s ≤ 17 := by omega

theorem lateMove (s m : Int) (late : s ≥ 34) (wait : m ≥ s+15) : m ≥ 49 := by omega

theorem farGate (s d : Int) (date : s ≥ 31) (cost : d ≥ s+18) :
    d ≥ 49 := by omega

theorem noHighSlip (g m : Int) (before : g < 1787)
    (phase : m ≤ 4) : g < (1800-m)-6 := by omega

theorem bottom (y d : Int) (move : d ≤ 4) (pushed : y ≥ 1744-d-11) :
    y > 1704 := by omega

theorem remote (p b : Int) (marked : 48 ≤ b)
    (before : p ≥ b+1) : p ≥ 49 := by omega

theorem unpriced (q b c : Int) (width : b ≤ 14)
    (paid : c ≤ 6*q) (gap : 2892-2833 ≤ c+b) : q ≥ 8 := by omega

theorem follow (l p t : Int) (paid : p ≥ 49)
    (east : l ≥ p+8) (exit : t ≥ l+11+1) : t ≥ 69 := by omega

theorem slit (s l t : Int) (early : 31 ≤ s)
    (reach : l ≥ s+18 ∨ l ≥ 49) (exit : t ≥ l+21-1) : t ≥ 69 := by omega

theorem bounce (e t : Int) (later : 44 ≤ e) (up : t ≥ e+24+1) :
    t ≥ 69 := by omega

theorem load (e t : Int) (cut : 26 ≤ e)
    (after : 43 ≤ t-e) : 69 ≤ t := by omega

theorem trunk (a b c d : Int) (j : a ≥ 261) (s : b ≥ 69)
    (u : c ≥ 69) (x : d ≥ 43) : a+b+c+d+160 ≥ 602 := by omega

theorem updated (a b c e w : Int) (entry : a ≥ 738) (standing : b ≥ 148)
    (cold : c ≥ min 602 611) (east : e ≥ 755) (west : w ≥ 791) :
    a+b+c ≥ 1488 ∧ a+b+c+e ≥ 2243 ∧ a+b+c+w ≥ 2279 := by omega

theorem limits : 2243*17=38131 ∧ 2279*17=38743 ∧ 2887-2243=644 ∧ 2279<2357 := by decide

def edges : List Edge :=
[(0,1,221),
(0,2,262),
(0,3,301),
(0,4,291),
(1,1,0),
(1,5,37),
(2,1,0),
(2,6,41),
(2,7,41),
(2,8,41),
(2,9,41),
(2,10,41),
(3,1,0),
(3,11,41),
(3,12,109),
(4,1,0),
(4,13,41),
(4,11,41),
(4,14,63),
(4,10,41),
(5,1,0),
(5,15,37),
(6,1,0),
(6,16,37),
(6,17,37),
(6,13,37),
(7,1,0),
(7,13,41),
(7,18,55),
(7,19,48),
(8,1,0),
(8,13,41),
(8,11,41),
(8,20,60),
(8,10,41),
(9,1,0),
(9,15,37),
(9,21,37),
(9,22,37),
(9,23,37),
(9,24,37),
(9,13,37),
(9,25,37),
(9,26,37),
(9,10,37),
(10,1,0),
(10,6,37),
(10,13,37),
(10,11,37),
(10,27,37),
(10,9,37),
(10,28,37),
(11,1,0),
(11,13,41),
(11,29,41),
(11,19,41),
(12,1,0),
(12,30,41),
(12,31,61),
(12,32,109),
(12,33,64),
(12,34,64),
(13,1,0),
(13,6,41),
(13,35,41),
(13,8,41),
(13,9,41),
(13,10,41),
(14,1,0),
(14,13,41),
(14,11,41),
(14,36,41),
(14,37,84),
(15,1,0),
(15,5,37),
(15,22,37),
(16,1,0),
(16,23,37),
(17,1,0),
(17,23,37),
(17,16,37),
(17,6,37),
(17,25,37),
(17,26,37),
(18,1,0),
(18,11,41),
(18,38,109),
(19,1,0),
(19,13,41),
(19,11,41),
(19,39,63),
(19,10,41),
(20,1,0),
(20,13,41),
(20,11,41),
(20,36,41),
(20,37,84),
(21,1,0),
(21,22,37),
(21,23,37),
(22,1,0),
(22,15,37),
(22,21,37),
(23,1,0),
(23,21,37),
(23,22,37),
(23,16,37),
(23,24,37),
(23,17,37),
(24,1,0),
(24,15,37),
(24,21,37),
(24,22,37),
(24,23,37),
(25,1,0),
(25,21,37),
(25,22,37),
(25,23,37),
(25,24,37),
(25,17,37),
(25,26,37),
(25,9,37),
(26,1,0),
(26,15,37),
(26,21,37),
(26,22,37),
(26,24,37),
(26,17,37),
(26,6,37),
(26,13,37),
(26,25,37),
(26,9,37),
(27,1,0),
(27,13,41),
(27,11,41),
(27,40,51),
(27,10,41),
(28,1,0),
(28,21,37),
(28,22,37),
(28,23,37),
(28,16,37),
(28,24,37),
(28,17,37),
(28,6,37),
(28,25,37),
(28,26,37),
(28,9,37),
(28,10,37),
(29,1,0),
(29,11,41),
(29,41,76),
(30,1,0),
(30,11,41),
(30,42,41),
(31,1,0),
(31,43,41),
(31,44,41),
(32,1,0),
(32,31,41),
(32,45,41),
(32,33,41),
(32,46,83),
(32,34,41),
(33,1,0),
(33,11,41),
(33,43,41),
(33,45,41),
(33,47,41),
(33,34,41),
(34,1,0),
(34,43,41),
(34,31,41),
(34,45,41),
(34,33,41),
(35,1,0),
(35,13,41),
(35,29,55),
(35,19,48),
(36,1,0),
(36,13,41),
(36,11,41),
(36,48,41),
(36,10,41),
(37,1,0),
(37,11,41),
(37,43,41),
(37,49,55),
(37,47,41),
(37,34,41),
(38,1,0),
(38,43,41),
(38,31,41),
(38,50,96),
(38,33,41),
(38,34,41),
(39,1,0),
(39,13,41),
(39,11,41),
(39,36,41),
(39,37,84),
(40,1,0),
(40,13,41),
(40,11,41),
(40,36,41),
(40,37,61),
(41,1,0),
(41,43,41),
(41,31,41),
(41,51,82),
(41,33,41),
(41,34,41),
(42,1,0),
(42,43,41),
(42,31,41),
(42,52,68),
(42,33,41),
(42,34,41),
(43,1,0),
(43,11,41),
(43,45,41),
(44,1,0),
(44,43,41),
(44,31,41),
(44,52,43),
(44,33,41),
(44,34,41),
(45,1,0),
(45,43,41),
(45,31,41),
(45,52,41),
(45,33,41),
(45,34,41),
(47,1,0),
(47,13,41),
(47,11,41),
(47,36,41),
(47,33,41),
(48,1,0),
(48,13,41),
(48,11,41),
(48,36,41),
(48,37,41),
(49,1,0),
(49,43,41),
(49,31,41),
(49,53,49),
(49,33,41),
(49,34,41),
(50,1,0),
(50,31,41),
(50,45,41),
(50,33,41),
(50,54,83),
(50,34,41),
(51,1,0),
(51,31,41),
(51,45,41),
(51,33,41),
(51,54,83),
(51,34,41),
(52,1,0),
(52,31,41),
(52,45,41),
(52,33,41),
(52,54,63),
(52,34,41),
(53,1,0),
(53,31,41),
(53,45,41),
(53,33,41),
(53,54,69),
(53,34,41)]
def money : Nat → Nat
  | 0 => 0
  | 1 => 221
  | 2 => 262
  | 3 => 301
  | 4 => 291
  | 5 => 258
  | 6 => 303
  | 7 => 303
  | 8 => 303
  | 9 => 303
  | 10 => 303
  | 11 => 332
  | 12 => 410
  | 13 => 332
  | 14 => 354
  | 15 => 295
  | 16 => 340
  | 17 => 340
  | 18 => 358
  | 19 => 351
  | 20 => 363
  | 21 => 340
  | 22 => 332
  | 23 => 340
  | 24 => 340
  | 25 => 340
  | 26 => 340
  | 27 => 340
  | 28 => 340
  | 29 => 373
  | 30 => 451
  | 31 => 471
  | 32 => 519
  | 33 => 474
  | 34 => 474
  | 35 => 373
  | 36 => 395
  | 37 => 438
  | 38 => 467
  | 39 => 414
  | 40 => 391
  | 41 => 449
  | 42 => 492
  | 43 => 479
  | 44 => 512
  | 45 => 515
  | 46 => 602
  | 47 => 479
  | 48 => 436
  | 49 => 493
  | 50 => 563
  | 51 => 531
  | 52 => 555
  | 53 => 542
  | 54 => 611
  | _ => 0

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
theorem valid : Good money edges = true := by decide

theorem at46 (t : Nat) (w : Walk edges 46 t) : 602 ≤ t := by
  exact bound money edges rfl valid w

theorem at54 (t : Nat) (w : Walk edges 54 t) : 611 ≤ t := by
  exact bound money edges rfl valid w
~~~~~~

<a id="src-apron8-py"></a>
## apron8.py

[回到本节](README.md)

~~~~~~python
"""Re-enter at a proved first rider. The stone may move before the last horizontal slice."""
from mark8 import *
def bare8(tag=None):
    _,r,A,F=atlas()
    rows=gridA().splitlines()
    return '\n'.join(rows[:-39])+'\n'+'\n'.join(
       ''.join('1' if (i,j)in F else '0'for i in range(331,393))for j in range(-239,-200))+'\n'
def carpet8(tag):
    return bare8()if tag.startswith('apron')else gridA()
def apron(n=17):
    s=film().source
    s=section(s,'    const int g=1888-y;', '    trans[2]++;','''    const int g=1888-y;
    census(0,x);census(1,g);census(2,a.r);
    census(3,a.wr[0]);
    if(x>=156)census(4,g);
''')
    s=inject(s,'    if(y>227||x<28)return;', '''    if(y<=101){early(x,y,q,a);return;}
    if(y>227||x<28)return;''')
    s=s.replace('341','220').replace('340','219')
    s=overlay(s,[
      ('Meta rooms[2]', 'int offset8;Meta rooms[10]'),
      ('rooms[blank][y][x]', 'rooms[2*offset8+int(blank)][y][x]'),
      ('for(bool b:{false,true})for(int y=0;y<=H;y++)',
       'for(offset8=0;offset8<=4;offset8++)for(bool b:{false,true})for(int y=0;y<=H;y++)'),
      ('    // 2712, -1768 and', '''    if(x>=133&&x<=155&&y>88+offset8&&y<144+offset8+h0)return true;
    // 2712, -1768 and''')])
    s=section(s,'void bank(','void drive(){',r'''int range8(){return day>=15?4:0;}
void bank(int x,int y,int q,Sky a){
    int extra=range8()&&132<=x&&x<=156?4:0;
    for(offset8=0;offset8<=(122<=x&&x<=166?range8():0);offset8++)
    for(int n=0;n<=extra;n++){
        auto b=a;
        if(extra)b.freeY();
        blank=false;if(!rock(x,y+n))fromBank(x,y+n,q,b);
        if((x<=66&&y>=98&&y<=162)||(x>=214&&y>=130&&y<=194)){
            blank=true;fromBank(x,y+n,q,b);
        }
    }
}
void horizontal(int x,int y,int q,Sky a){
    for(offset8=0;offset8<=range8();offset8++){
        blank=false;if(!rock(x,y))fromHorizontal(x,y,q,a);
        if(y>=112&&y<=178){
            blank=true;if(!rock(x,y))fromHorizontal(x,y,q,a);
        }
    }
}
void vertical(int x,int y,int q,Sky a){
    for(offset8=0;offset8<=(122<=x&&x<=166?range8():0);offset8++){
        blank=false;if(!rock(x,y))fromVertical(x,y,q,a);
        if((x<=66&&y>=98&&y<=162)||(x>=214&&y>=130&&y<=194)){
            blank=true;fromVertical(x,y,q,a);
        }
    }
}
''')
    s=section(s,'void launch(){','#ifndef PROFILE',r'''void launch(){
    blank=false;offset8=0;
    for(int y=147;y<=154;y++){
        Sky a{};a.either();a.charged=0;a.freeX();a.freeY();
        a.clk=12;a.fresh(1440);a.u=6300;a.d=9600;
        for(int i=0;i<4;i++)a.wr[i]=a.wl[i]=1440;
        a.extra=a.i2=18;a.hop=1;a.refund=12;a.jump=a.half=12;
        for(int t:{N,C})src->put(address(132,y,t,a,0),a,0);
    }
}
''')
    return Scheme('apron',n,64,s)
if __name__=='__main__':
    t=run(apron(),'apron',bare8,True)
    print([u[5:10]for u in t])
~~~~~~

<a id="src-arch8-py"></a>
## arch8.py

[回到本节](README.md)

~~~~~~python
from dome8 import *
parent.rules['daily8']=r'''
    if(day<=21){
        flags|=1+2+8+128+256+16+1024;
        if(channel>=810&&day>7)flags|=32;
    }else if(x<180){
        if(channel>1120)flags|=32;
        flags|=1+2+128;
    }else{
        flags|=1+2+8+128;
        if(channel>1080)flags|=32;
    }
'''
def arch(k='W',sense=34,price=72):
    return form8(k,price,sense,'daily8',spring=min(46,price-26))
def narrow(k='W'):
    s=arch(k)
    v=Scheme('tr',31,64,s.source)
    return run(v,'trace'+k,gridA,True,area8/('p'+k+'.bin'))
if __name__=='__main__':
    for k in sys.argv[1:]or['W']:narrow(k)
~~~~~~

<a id="src-azure8-py"></a>
## azure8.py

[回到本节](README.md)

~~~~~~python
"""First riders and the first spring. Sensor-aware ceiling for the static body."""
from separate import *
def wrap8(s):
    # Preserve identical microstages for the independent forward sweep.
    s=section(s,'void drive(){','void record(){','''// all three bridge routines decide local layout afresh.
void bank(int x,int y,int q,Sky b){
    b.kick=0; // no Rebound in room 8; independent trigger bit until next update.
    if(q==N&&b.d>=0)b.kick=128;
    blank=false;if(!rock(x,y))fromBank(x,y,q,b);
    if((x>=22&&x<=66&&y>=98&&y<=162)||(x>=214&&x<=274&&y>=130&&y<=194)){
        blank=true;fromBank(x,y,q,b);
    }
}
void horizontal(int x,int y,int q,Sky b){
    blank=false;if(!rock(x,y))fromHorizontal(x,y,q,b);
    if(y>=112&&y<=178){
        blank=true;fromHorizontal(x,y,q,b);
    }
}
void vertical(int x,int y,int q,Sky b){
    blank=false;if(!rock(x,y))fromVertical(x,y,q,b);
    if((x>=22&&x<=66&&y>=98&&y<=162)||(x>=214&&x<=274&&y>=130&&y<=194)){
        blank=true;fromVertical(x,y,q,b);
    }
}
'''+parent.cold(48).source.split('void drive(){',1)[1].split('void record(){',1)[0].join(['void drive(){','']))
    for f in ('horizontal','vertical','bank'):
        s=s.replace('void '+f+'(','void from'+f.capitalize()+'(',1)
    return s
def flag(s):
    s=section(s,'    const int g=1888-y;', '    trans[2]++;','''    const int g=1888-y;
    census(0,g);census(1,x);
    if(x>=132&&x<=156){
        census(2,g);
        if(g>=1734&&(q==C||a.kick>=128||g>=1800))census(3,g);
        if(g>=1734&&q==C)census(4,g);
        if(g>=1734&&q==C&&g>=1794)census(5,g);
    }
    if(x>=220)census(6,g);
    if(x>=261&&x<=283&&g>=1670&&g<=1683)census(7,g);
    if(x>=220&&g>=1808)census(8,x);
    if(x>=215)census(9,a.r);
''')
    return s
def film(kind='W',n=32,mode=64):
    sc=split8(kind,n,mode);s=flag(wrap8(sc.source))
    return Scheme('film'+kind,n,mode,s)
if __name__=='__main__':
    for k in sys.argv[1:] or ['W','A','N']:
        t=run(film(k),'film'+k,gridA)
        print(k,[(v[0],v[7],v[8],v[9])for v in t if v[7]>=1734][:9],flush=True)
~~~~~~

<a id="src-bell8-py"></a>
## bell8.py

[回到本节](README.md)

~~~~~~python
"""Measurement pulses for the first use of a movable body.
A sensor is an accepting predicate, NOT an early stop. With merged
fields a possible rider need not be the token wanting to keep climbing.
"""
from cheek import *
def rings8(sc,n,end=51,ordered=False):
    k=26 if sc.tag.endswith('N')else 0
    s=inject(sc.source,'&&target)){', '''&&target)||
       (day<='''+str(end-k)+'''&&q==C&&(x==132||x==156)&&h>=1794)){''')
    s=inject(s,'''        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;''','''        if(victory<0){victory=parent;finalKey=key;finalA=a;}''')
    s=inject(s,'    if(day>='+str(n-k)+'){','    if(day>='+str(max(n,end)-k)+'){')
    if ordered:
        # Only normal wall slide, before non-ground movement.
        s=inject(s,'    blank=false;if(!rock(x,y))fromBank(x,y,q,b);','''    blank=false;Sky v=b;
    if(!at(x,y).can1[0]&&!at(x,y).can1[1])v.kick=0;
    if(!rock(x,y))fromBank(x,y,q,v);''')
        s=inject(s,'        blank=true;fromBank(x,y,q,b);','''        blank=true;
        if(!at(x,y).can1[0]&&!at(x,y).can1[1])b.kick=0;
        fromBank(x,y,q,b);''')
    return Scheme('bell'+sc.tag,sc.ticks,sc.mode,s)
def bell8(k='W',price=72,sense=34,carry=51,kind='b',key='mid8'):
    if kind=='b':return rings8(form8(k,price,sense),price-26,carry)
    sc=cheek(k,sense,price,key)
    return rings8(sc,min(46,price-26),carry,True)
if __name__=='__main__':
    for k in sys.argv[1:]:
        m=write8('b'+k,bell8(k),now='save')
        print(m['data']['roots'],flush=True)
~~~~~~

<a id="src-cheek-py"></a>
## cheek.py

[回到本节](README.md)

~~~~~~python
"""Carry a one-sided retention mark and make a neutral refund consumable."""
from arch8 import *
def refine8(s,k):
    if k=='W':
        s=inject(s,'        for(int i=0;i<4;i++)a.wr[i]=a.wl[i]=HI;','')
        s=inject(s,'            a.mark=t;src->put(address(x,207,N,a,0),a,0);','''            a.mark=t;
            for(inlet=0;inlet<=1;inlet++){
                for(int i=0;i<4;i++){
                    a.wr[i]=inlet?HI:0;a.wl[i]=inlet?0:HI;
                }
                src->put(address(x,207,N,a,0),a,0);
            }''')
    s=overlay(s,[
      ('    if(b.refund)b.reverse(130*XS);','''    if(b.refund){
        if(day<=18){
            Sky z=b;z.refund=0;z.fresh(130*XS);
            fromBank(x,y,q,z);
        }else b.reverse(130*XS);
    }'''),
      ('x>=132&&x<=156&&h>=1734&&(q==C||a.kick>=128||h>=1800)','h>=1734&&(((x==132||x==156)&&(q==C||a.kick>=128))||(x>=132&&x<=156&&h>=1800))')])
    return s
parent.rules['mid8']=r'''
    if(day<=16){
        flags|=1+2+8+128+256+16+1024+4;
        if(channel>=730)flags|=32;
        if(day<=9)flags|=2048;
    }else if(x<180){
        if(channel>1350)flags|=32;
        flags|=1+2+128;
    }else{
        flags|=1+2+8+128;
        if(channel>1230)flags|=32;
    }
'''
def cheek(k='W',t=34,price=72,nm='mid8'):
    sc=form8(k,price,t,nm)
    return Scheme('cheek'+k,sc.ticks,sc.mode,refine8(sc.source,k))
if __name__=='__main__':
    for k in sys.argv[1:]:
        sc=cheek(k)
        s=sc.source
        s=inject(s,'    census(0,g);census(1,x);','''    census(0,g);census(1,x);
    if(x>=59)census(9,a.r);
    if(x>=59)census(5,a.wr[0]);''')
        q=run(Scheme('t',32,64,s),'alt'+k,gridA,True,area8/('p'+k+'.bin'))
        print(k,[(t[0],t[10],t[14])for t in q[7:18]])
~~~~~~

<a id="src-chime8-py"></a>
## chime8.py

[回到本节](README.md)

~~~~~~python
from rafter8 import *
parent.rules['chime8']=r'''
    flags|=1+2+4+8+16+128+256;
    if(day<=18||channel<=930)flags|=1024;
    if(day<=21)flags|=2048;
    if(channel>800)flags|=32;
    if(day>8){
        key|=K(a.jump?a.jump:(a.half?13:0))<<57;
        if(a.u>=0&&a.d>=0)key|=K(1)<<61;
    }
'''
def chime(k):
    sc=bell8(k,kind='q',key='chime8')
    s=inject(sc.source,'(a.r)+149)/150','(a.r)+96)/97')
    return Scheme('chime'+k,sc.ticks,sc.mode,s)
def print_sensor(sc,tag,mask):
    s=sc.source
    s=inject(s,'        if(victory<0){victory=parent;finalKey=key;finalA=a;}', '''        cout<<"new "<<day<<' '<<x<<' '<<y<<' '<<q<<' '<<int(a.charged)<<' '<<a.r<<' '<<a.wr[0]<<' '<<a.u<<' '<<a.d<<endl;''')
    run(Scheme(sc.tag,sc.ticks,sc.mode,s),tag,gridA,past=area8/(mask+'.bin'))
    z=defaultdict(list)
    for x in (GL/(tag+'.out')).read_text().splitlines():
        if x.startswith('new '):
            t,l,y,q,c,v,w,up,d=map(int,x.split()[1:])
            z[t,l,q].append((1888-y,c,v,w,up,d))
    for k,u in sorted(z.items())[:22]:
        print(k,len(u),min(x[0]for x in u),list(map(max,zip(*u))))
if __name__=='__main__':
    for k in sys.argv[1:]:
        print_sensor(chime(k),'view'+k,'r'+k)
~~~~~~

<a id="src-contact8-py"></a>
## contact8.py

[回到本节](README.md)

~~~~~~python
"""Physical one-step and timing witnesses. In particular, +15 really occurs."""
from net8 import *
import random
def real8(p):
    a=video.S.real(p)
    a[0]-=2672;a[1]+=1888
    return a
def plate(k):
    b=[x for t,x in k['tracked'].items()if 'FallingBlock@8#' in t]
    need(len(b)==1,'state')
    return b[0]
def mast8():
    words=g.sim.expand(g.join(g.ROW))
    full=g.runs([dict(inputs=g.sim.compress(words),time=True,stop_on_room=False,track=['FallingBlock'])])[0]
    w=g.sim.expand(g.ROW[11]);j=read(video.game('8'))['frame']-read(g.START)['frame']
    need(words[j:j+len(w)]==w and full['time']==2887*170000 and
        full['events'][-1][1:]==['cutscene','end_city'],'real full')
    bad=w[:30]+['U,Y']*6+['R,G']*20+['L,J']*27
    probe=w[:30]+['U,Y']*6+['R,G']*20+['L']*23
    late=w[:30]+['U,Y']*6+['R,G']*60
    plans=[w,probe,late]
    batch=[dict(inputs=g.sim.compress(p),time=True,track=['FallingBlock'])for p in plans]
    failed=dict(inputs=g.sim.compress(bad),time=True,track=['FallingBlock'])
    dead=next(video.bat('8',[failed]))
    need(dead['stop']=='death'and dead['time']==63*170000 and
          all(p[-1]==-1800 for p in plate(dead)),'premature walljump')
    local=list(video.bat('8',batch));start=[]
    first=next(iter(video.bat('8',[dict(inputs=g.sim.compress(w[:30]+['U,Y']*6+['R,G']*20),
        time=True,player=True)])))
    need(real8(first['player'])[:3]==[132,132,1],'rider')
    need(local[0]['frames']==full['frames'][j:j+len(w)]and local[0]['stop']=='room' and local[0]['detail']=='8b'
            and local[0]['time']==98*170000,'chapter segment')
    pre=words[:j];z=[dict(inputs=g.sim.compress(pre+p),time=True,stop_on_room=False,track=['FallingBlock'])
                   for p in plans[1:]]
    for v,b in zip(g.runs(z),local[1:],strict=True):
        need(v['frames'][j:]==b['frames'] and v['time']==b['time']+1572*170000,'lift replay')
    jobs=[];meta=[]
    edit=['','R','L','G','R,G','L,G','D','L,D','R,D','R,G,U','R,J,G','R,K','J,L','J,K','J,K,G',
           'U,X','U,Z','R,Z','R,D,X','L,D,X','R,U,X','L,U,Z','R,J,X','U,G','G,J','G,K']
    for i,(p,q)in enumerate(zip(plans,local,strict=True)):
        money=[0]+[v//170000 for v in q['times']]
        hit=next((t for t,o in zip(money[1:],q['frames'])if o[5]=='Climb' and 2803<=o[1]<=2805),None)
        z=plate(q)
        moved=next((t for t,o in zip(money[1:],z)if o[-1]!=-1800),None)
        start.append([money[-1],hit,moved,z[-1][-1]])
        for ii,t in enumerate(money[1:]):
            if money[ii]==t or (moved and t>=moved):continue
            for l,a in enumerate(dict.fromkeys([p[ii]]+(edit if t>1 else []))):
                jobs.append(dict(inputs=g.sim.compress(p[:ii]+[a]),player=True,time=True,rows='last'))
                meta.append([i,ii,t,l])
    need([a[1:3]for a in start]==[[None,None],[50,65],[50,89]],'15 and held rider')
    rows={};prev={};cnt=Counter()
    for (i,j,t,l),plan,b in zip(meta,jobs,video.bat('8',jobs),strict=True):
        if b['stop']=='death':need(l,'control died');cnt['death']+=1;continue
        need(b['time']==170000*t and b['stop']in ('room','done'),'same time')
        a=real8(b['player'])
        if b['stop']=='room':need(b['detail']=='8b'and a[0]>=341,'out');cnt['exit']+=1
        if not l:prev[i,t]=a
        if t==1:continue
        x,y,q=prev[i,t-1][:3]
        if x in (132,156)and y<=154:cnt['atStone']+=1
        if x>=221:cnt['east']+=1
        rows.setdefault((t,0,*prev[i,t-1],*a),plan['inputs'])
    return dict(basis=[sh(p)for p in (g.EXE,g.START,g.MOVIE,video.game('8'))],activity=start,plans=batch,
                stats=dict(cnt),pairs=list(map(list,rows)),tapes=list(rows.values()),
                failure=dict(task=failed,stop=dead['stop'],time=dead['time']))
def box_test(sc,pairs,label,negative=False):
    s=sc.source
    s=section(s,'    int h=1888-y;', '    const int g=1888-y;', '    a.kick=0;\n')
    p=video.probe_code(s)
    p=inject(p,'if(w.y<=EV){','if(w.x>=341){')
    if negative:
        p=inject(p,'    if(a.charged&&a.clk==12){','    if(false&&a.charged&&a.clk==12){')
    with tempfile.TemporaryDirectory(dir=GL)as tmp:
        d=Path(tmp);f=d/'map';a=d/'pairs'
        f.write_bytes(gridA().encode())
        a.write_bytes(''.join(' '.join(map(str,[i,*r]))+'\n'for i,r in enumerate(pairs)).encode())
        try:y=wsl(compile(d,p),f,a,str(sc.mode),'full')
        except subprocess.CalledProcessError as u:
            target=GL/('err-'+str(time.time_ns())+'.log');target.write_text(str(u.stderr)+'\n'+str(u.stdout))
            print(target.name,str(u.stderr)[:300]);raise
    ids=[int(x.split()[1])for x in y.splitlines()if x.startswith('miss')]
    if bool(ids)!=negative:
        dest=GL/('counter'+str(time.time_ns())+'.json')
        keep(dest,dict(experiment=label,examples=[pairs[i]for i in ids[:20]],ids=ids,log=y,src=p),True)
        print(dest.name,y[:375]);raise ValueError(label)
    return dict(omitted=ids,final=y.strip().splitlines()[-1])
def samples8(films=False):
    f=GL/'contacts.json'
    if films:keep(f,mast8(),not f.exists())
    q=read(f)
    need(q['basis']==[sh(p)for p in (g.EXE,g.START,g.MOVIE,video.game('8'))],'seals')
    p=parent.pad(q['pairs'])
    for z in p:z[33]=0  # dedicated sensor bit, not part of real movement
    checks={}
    for k,c,w,n in [('base',bell8('A'),p[::5],False),('fine',gate8('W'),p,False),
                     ('dropDash',bell8('A'),p[::5],True)]:
        checks[k]=box_test(c,w,k,n)
        print(k,checks[k]['final'],flush=True)
    return dict(count=len(q['pairs']),checks=checks,dates=q['activity'],hits=q['stats'])
if __name__=='__main__':
    print(samples8('--film'in sys.argv)['dates'])
~~~~~~

<a id="src-dome8-py"></a>
## dome8.py

[回到本节](README.md)

~~~~~~python
from azure8 import *
area8=GL/'ink'
def ceiling(g,n):
    h=max(1722000,g*1000+1000)
    for j in range(n):
        a=h
        if h>=1773000:a=max(a,min(1793000,h+1000))
        if h>=1786000:a=max(a,min(1793000,h+7000))
        h=a+4001
    return h
def bound8(age):
    return [next(g for g in range(1661,1811) if ceiling(g,t)>=1808000)for t in range(age+1)]
def form8(kind='W',price=72,sense=34,fast=None,mode=64,load=0,spring=None):
    if kind=='N':load=26
    n=price-1-load
    s=film(kind,n,mode).source
    # expiry is a necessary condition for all three observations
    if spring is None:spring=price-26
    use=price-26-load
    a=max(sense-load,spring-load)
    s=inject(s,'    if(false){','''    int h=1888-y;
    const bool alley=x>=132&&x<=156&&h>=1734&&(q==C||a.kick>=128||h>=1800);
    const bool target=x>=261&&x<=283&&h>=1670&&h<=1683;
    a.kick=0;
    if((day<='''+str(sense-load)+'''&&alley)||(day<='''+str(spring-load)+'''&&target)){''')
    # Need to handle any possible earlier body launch. After sensor and
    # spring invoices expire, a physical charge to 1808 remains mandatory.
    s=inject(s,'    if(!permitted(x,y,q,a))return;', '''    if(day>='''+str(a)+'''){
        int n=stopAt-day;
        static constexpr int threshold[]={'''+','.join(map(str,bound8(n)))+'''};
        if(!n||h<threshold[n-1])return;
        if(n<=18){
            int w=max(325*XS,int(a.r));
            for(auto z:a.wr)w=max(w,int(z));
            int k=n<=12?148:179;
            if(w<HI&&(341-x-6*n)*72000LL>1LL*k*n*(2*w+246*(n+1)))return;
        }
    }
    if(!permitted(x,y,q,a))return;''')
    s=inject(s,'if(q==N&&b.d>=0)b.kick=128;',f'if(day<={sense-load}&&q==N&&b.d>=0)b.kick=128;')
    if fast:s=parent.pcode(s,fast)
    return Scheme('dome'+kind,n,mode,s)
def write8(tag,sc,old=None,now='all',san=False,folder=area8):
    a=now in ('save','all')
    with tempfile.TemporaryDirectory(dir=GL)as tmp:
        return hall.ledger(folder,tag,sc,folder/(old+'.bin') if old else None,
                    make=a,review=now!='save',no_sanitize=not san,at=None if a else Path(tmp),
                    certify=now=='check',grid=gridA)
if __name__=='__main__':
    for k in sys.argv[1:]:
        m=write8('p'+k,form8(k),now='save')
        print(m['data']['roots'],flush=True)
~~~~~~

<a id="src-lattice8-py"></a>
## lattice8.py

[回到本节](README.md)

~~~~~~python
from contact8 import *
import struct
def engine8():
    s=read(video.game('8'))
    _,r,A,F=atlas()
    room=r['8']
    need(not room['triggers'] and not A['8'].get('space',False) and s['level']['inSpace']==False and not A['8']['underwater']and
            A['8']['windPattern']=='None','medium')
    need([room[k]for k in ('x','y','width','height')]==[2696,-1856,320,180],'frame')
    need(s['solids']['origin']==[2664,-1888],'origin')
    figs=defaultdict(list);pairs=0;cnt=0
    for j,t in enumerate(s['solids']['rows']):
        for i,v in enumerate(t):
            need((v=='1')==((333+i,-236+j)in F),'foreground')
            pairs+=1
    for z in s['entities']:
        k=z['type'].split('.')[-1]
        if k not in ('FallingBlock','JumpthruPlatform','Spikes','CrumblePlatform','Spring'):continue
        a=z['f'];c=a['collider'];x,y=a['Position']
        need(c['$col']=='Hitbox' and a['Collidable'],'blocker')
        figs[k].append([x+c['pos'][0],y+c['pos'][1],c['w'],c['h']])
    need(figs['FallingBlock']==[[2808,-1800,16,56]] and figs['Spring']==[[2936,-1686,16,6]],'stone')
    need(figs['CrumblePlatform']==[[2712,-1768,8,8],[2904,-1736,24,8]],'holes')
    need(sorted(figs['JumpthruPlatform'])==[[2712,-1704,24,5],[2896,-1704,24,5],
            [2904,-1792,8,5],[2936,-1720,24,5],[2952,-1680,16,5]],'slats')
    for a in ['bell','apron']:
        lines=(gridA()if a=='bell'else bare8()).splitlines()
        n=int(lines[0])
        need(len(lines)==n+40 and n==9,'array')
        spikes=[[int(v)for v in u.split()]for u in lines[1:n+1]]
        for p,q,w,h in spikes:
            need([2672+p,q-1888,w,h]in figs['Spikes'] and (2672+p)!=2808,'no moving spine')
        for j,t in enumerate(lines[-39:]):
            for i,v in enumerate(t):
                x=i+331;y=j-239
                z=351<=x<353 and -225<=y<-218
                need(not z or (x,y)not in F,'cavity')
                need((v=='1')==((x,y)in F or (a=='bell'and z)),'tile')
                cnt+=1
    # No alternative west clamp: any possible west sweep into the aperture
    # goes to 8zb. X passing through the two thick columns cannot skip it.
    span=band(F,2693,2700,1652,1884);curtain=band(F,2877,2891,1652,1884)
    need(span==list(range(1768,1787))and min(curtain)==1680 and max(curtain)==1754,'seams')
    # In the crossing strip 2472..2487 would require g<=1770
    # (or >=1856); 2656..2671 needs g>=1784.
    need(not (set(band(F,2472,2487,1750,1800))&set(band(F,2656,2671,1750,1800))),'west cap')
    need(1768-12>1676 and 1786+10+11<1856 and 2472-8-5>2376,'side probe')
    # Independent local choice for each disappearing solid. At most one
    # can matter to a horizontal sweep, including its two-side correction.
    nearC=[set(),set()]
    for j,(x,y,w,h)in enumerate(figs['CrumblePlatform']):
        for f in range(100,192):
            if any(g>y+1888 and g<y+1888+h+t for g in range(f-4,f+5)for t in (6,11)):
                nearC[j].add(f)
    need(not(nearC[0]&nearC[1]) and (nearC[0]|nearC[1])<=set(range(112,179)),'independent holes')
    # LedgeBlocker requests at one of the two right slats can fail.
    # For any other slat a positive overlap must never touch a spike at
    # the proposed alignment or blocker query.
    legal=0
    def meets(x,y,w,h,i,j,u,v):return x+w>i and x<i+u and y+h>j and y<j+v
    for v,y,w,k in figs['JumpthruPlatform']:
        for x in range(v-3,v+w+4):
            for t in (6,11):
                for f in range(y+1,y+5+t):
                    for b in figs['Spikes']:
                        if (meets(x-4,y-t,8,t,*b) or meets(x-4,f-t-2,8,t,*b)):
                            need(221<=x-2672 and 168<=f+1888<=200 and y+1888>=168,'blocker query')
                            legal+=1
    need(legal>0,'paid overlaps')
    return dict(cols=figs,engine=pairs,cells=cnt,contacts=legal,gate=[min(span),max(span)],
        sensitivity=[[min(v),max(v)]for v in nearC],field=sh(video.game('8')))
def sequence8():
    def f32(x):return struct.unpack('f',struct.pack('f',x))[0]
    dt=f32(.0166667)
    clock=f32(.2);w=0
    while clock>0:
        clock=f32(clock-dt);w+=1
    y=u=p=0;curve=[]
    for j in range(7):
        u=f32(u+f32(dt*500))
        dy=f32(u*dt);y=f32(y+dy)
        n=round(y);p+=n
        curve.append([u,y,p])
        y=f32(y-n)
    k=cert('capstan')['physics']
    need(w==12 and curve[:3]==k['motion']and k['firstMove']==15,'phase')
    need([j[2]for j in curve[:5]]==[0,0,1,1,2]and curve[5][2]<=4,'slack')
    need(1744-4-11>1704,'no gap squish')
    p=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    s=(KB/'Spikes.cs').read_text(encoding='utf-8-sig')
    need('TriggerPlatform'not in s and 'climbTriggerDir = 0;'in p and 'wallSlideDir = 0;'in p and
        'ClimbTrigger(wallSlideDir);'in p and 'ClimbTrigger((int)Facing);'in p and
        'if (climbTriggerDir != 0)'in p and 'forceMoveX = 0;'in p,'climb code')
    return dict(wait=w,trajectory=curve,source={k:sh(KB/(k+'.cs'))for k in
            ['Player','Actor','Level','Spikes','FallingBlock','Solid','CrumblePlatform','Spring']})
def post8():
    # Algebra below 1808. For passing day tau give H=1759, i.e. even
    # more than the usual initial H=1755+4.001 bound rounded to a cell.
    q=cert('aqueduct')
    need(q['scans']['east'][5]==21 and q['geometry']['width']==45 and
         q['geometry']['free']==[*range(2839,2844),*range(2856,2860),*range(2887,2892)],'east width')
    rows=read(P/'aqueduct'/'flow-east.json')['rows']
    need([v[9]for v in rows]==[0]*20+[21]and [v[0]for v in rows]==list(range(1,22)),'last pass')
    def costs(h):
        t=[h]
        while t[-1]<1808000:
            a=t[-1]
            for s in (1680000,1704000,1720000,1792000):
                if t[-1]>=s-19000:a=max(a,min(t[-1]+1000,s+1000))
                if t[-1]>=s-6000:a=max(a,min(t[-1]+7000,s+1000))
            t.append(a+4001)
        return t
    s=costs(1688000);f=costs(1759000)
    need(s==q['fees']['bounce']and len(s)==25 and f==q['fees']['slit']and len(f)==12,'slat')
    # Recheck the shorter application in the controller's deadline test,
    # granting H=1722 even on a lower route and allowing an extra 1 at the lip.
    threshold=bound8(71)
    for n,b in enumerate(threshold):
        need(ceiling(b,n)>=1808000 and (b==1661 or ceiling(b-1,n)<1808000),'threshold')
    return dict(deadline=threshold,spring=s,slit=f,free=14,active=45,toll=21)
if __name__=='__main__':
    s=engine8();print(s['contacts'],s['sensitivity']);print(sequence8()['trajectory']);print(post8()['active'])
~~~~~~

<a id="src-mark8-py"></a>
## mark8.py

[回到本节](README.md)

~~~~~~python
from chime8 import *
def gate8(k,amt=69,first=31,key='chime'):
    sc=chime(k) if key=='chime' else raft(k)
    # To charge T only need exclude activations ≤T-36 except for those
    # re-priced on the local ledger. A nonempty Hop bought at t+1 costs
    # 8 more to the last low crossing and 11+1 after it.
    n=amt-36
    need(n<=34 and amt<=72,'old measurement contract')
    test='''    const bool match=x==132&&h>=1734&&h<=1741&&(q==N||q==C)&&
        !a.charged&&!a.mark&&!a.high&&!a.attack&&!a.grace&&
        a.r<=1440&&a.l<=1440&&a.u<=6300&&a.d<=9600&&
        all_of(a.wr,a.wr+4,[](int v){return v<=1440;})&&
        all_of(a.wl,a.wl+4,[](int v){return v<=1440;});
    if((day<='''+str(n)+'''&&alley&&(!match||day<'''+str(first)+'''))||
       (day<='''+str(amt-26)+'''&&target)||
       (day<='''+str(amt-22)+'''&&q==C&&(x==132||x==156)&&h>=1794)){
'''
    s=section(sc.source,'    if((day<=34&&alley)','        terminal();',test)
    return Scheme('gate'+k,sc.ticks,sc.mode,s)
if __name__=='__main__':
    for k in sys.argv[1:]:
        a=write8('m'+k,gate8(k),'r'+k)
        print(a['data']['roots'])
~~~~~~

<a id="src-net8-py"></a>
## net8.py

[回到本节](README.md)

~~~~~~python
from apron8 import *
def ledge8(n=17,mode=64+1+2+32+128+4096):
    s=apron(n)
    return Scheme('apronK',n,mode,s.source)
def store_apron(key,spec,mask=None,how='all',san=False):
    a=how in ('save','all')
    with tempfile.TemporaryDirectory(dir=GL)as tmp:
        return hall.ledger(area8,key,spec,area8/(mask+'.bin')if mask else None,
                 make=a,review=how!='save',no_sanitize=not san,at=None if a else Path(tmp),
                 certify=how=='check',grid=bare8)
if __name__=='__main__':
    store_apron('ap',apron())
    store_apron('ap1',ledge8(),'ap')
~~~~~~

<a id="src-rafter8-py"></a>
## rafter8.py

[回到本节](README.md)

~~~~~~python
from bell8 import *
parent.rules['raft8']=r'''
    if(day<=35){
        flags|=1+2+4+8+16+128+256;
        if(day<15||channel<=1050)flags|=1024;
        if(day<=16)flags|=2048;
        if(channel>820)flags|=32;
        if(day>=11){
            key|=K(a.jump?a.jump:(a.half?13:0))<<57;
            if(a.high)key|=K(1)<<61;
        }
    }else flags|=1+2+8+16+128;
'''
def raft(k):
    a=bell8(k,kind='q',key='raft8')
    s=inject(a.source,'(a.r)+149)/150','(a.r)+76)/77')
    return Scheme('raft'+k,a.ticks,a.mode,s)
if __name__=='__main__':
    for k in sys.argv[1:]:
        write8('r'+k,raft(k),'q'+k)
~~~~~~

<a id="src-reduct-lean"></a>
## Reduct.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Gallery
abbrev Edge := Nat × Nat × Nat
inductive Walk (es : List Edge) : Nat → Nat → Prop where
  | start : Walk es 0 0
  | snoc {i j c t u : Nat} (pre : Walk es i t) (edge : (i,j,c) ∈ es) (pay : t+c ≤ u) :
      Walk es j u
def Good (h : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (h e.2.1 ≤ h e.1+e.2.2)
theorem bound (h : Nat → Nat) (es : List Edge) (z : h 0 = 0) (ok : Good h es = true)
    {i t : Nat} (w : Walk es i t) : h i ≤ t := by
  unfold Good at ok
  induction w with
  | start => exact Nat.le_of_eq z
  | @snoc i j c t u _ edge pay prev =>
    have q : h j ≤ h i + c := of_decide_eq_true (List.all_eq_true.mp ok (i,j,c) edge)
    omega

-- A local schedule, not a synthetic change of physical time.
theorem opened (s d : Int) (born : s ≥ 31) (before : d ≤ 48) (after : d > s) :
    1 ≤ d-s ∧ d-s ≤ 17 := by omega

theorem lateMove (s m : Int) (late : s ≥ 34) (wait : m ≥ s+15) : m ≥ 49 := by omega

theorem farGate (s d : Int) (date : s ≥ 31) (cost : d ≥ s+18) :
    d ≥ 49 := by omega

theorem noHighSlip (g m : Int) (before : g < 1787)
    (phase : m ≤ 4) : g < (1800-m)-6 := by omega

theorem bottom (y d : Int) (move : d ≤ 4) (pushed : y ≥ 1744-d-11) :
    y > 1704 := by omega

theorem remote (p b : Int) (marked : 48 ≤ b)
    (before : p ≥ b+1) : p ≥ 49 := by omega

theorem unpriced (q b c : Int) (width : b ≤ 14)
    (paid : c ≤ 6*q) (gap : 2892-2833 ≤ c+b) : q ≥ 8 := by omega

theorem follow (l p t : Int) (paid : p ≥ 49)
    (east : l ≥ p+8) (exit : t ≥ l+11+1) : t ≥ 69 := by omega

theorem slit (s l t : Int) (early : 31 ≤ s)
    (reach : l ≥ s+18 ∨ l ≥ 49) (exit : t ≥ l+21-1) : t ≥ 69 := by omega

theorem bounce (e t : Int) (later : 44 ≤ e) (up : t ≥ e+24+1) :
    t ≥ 69 := by omega

theorem load (e t : Int) (cut : 26 ≤ e)
    (after : 43 ≤ t-e) : 69 ≤ t := by omega

theorem trunk (a b c d : Int) (j : a ≥ 261) (s : b ≥ 69)
    (u : c ≥ 69) (x : d ≥ 43) : a+b+c+d+160 ≥ 602 := by omega

theorem updated (a b c e w : Int) (entry : a ≥ 738) (standing : b ≥ 148)
    (cold : c ≥ min 602 611) (east : e ≥ 755) (west : w ≥ 791) :
    a+b+c ≥ 1488 ∧ a+b+c+e ≥ 2243 ∧ a+b+c+w ≥ 2279 := by omega

theorem limits : 2243*17=38131 ∧ 2279*17=38743 ∧ 2887-2243=644 ∧ 2279<2357 := by decide
~~~~~~

<a id="src-separate-py"></a>
## separate.py

[回到本节](README.md)

~~~~~~python
from stone import *
def split8(kind='W',n=30,mode=64):
    s=amber(n).source
    if kind=='A':s=inject(s,'        for(int i=0;i<4;i++)a.wr[i]=a.wl[i]=HI;','')
    if kind=='W':s=inject(s,'a.attack=a.extra=a.i2=18;', 'a.extra=a.i2=18;')
    if kind=='N':s=start(s,'fresh')
    return Scheme('split'+kind,n,mode,s)
if __name__=='__main__':
    for k in sys.argv[1:]:
        q=run(split8(k),'split'+k,gridA)
        print([(v[0],v[6],v[8],v[11],v[14])for v in q if v[0]%3==0])
~~~~~~

<a id="src-stone-py"></a>
## stone.py

[回到本节](README.md)

~~~~~~python
"""8 measurement before motion of the stone. Candidate engine."""
from vault8 import *
def gridA(tag=None):
    _,r,A,F=atlas()
    ox,top=2672,1888
    spikes=[(z['x']-ox,top+z['y']-3,z['width'],3)for z in r['8']['entities']
                if z['type']=='spikesUp'and z['x']!=2808]
    F=F|{(i,j)for i in range(351,353)for j in range(-225,-218)}
    return str(len(spikes))+'\n'+''.join('%d %d %d %d\n'%z for z in spikes)+'\n'.join(
       ''.join('1' if (i,j)in F else '0'for i in range(331,393))for j in range(-239,-200))+'\n'
def preset(s):
    s=section(s,'   if(x>=37&&x<=59','    return 310;', '''   if(x>=37&&x<=67)return 184;
    if(x>=229&&x<=243&&y<=140)return 96;
    if(x>=221&&x<=251)return 184;
    if(x>=261&&x<=291&&y<=186)return 168;
    if(x>=277&&x<=299)return 208;
''')
    s=inject(s,'void use(Sky a){blank=a.kick>=128;}','void use(Sky){ }')
    s=inject(s,'    int h0=h?11:6;','''    int h0=h?11:6;
    // 2712, -1768 and 2904, -1736. Independent local choices.
    if(!blank&&((x>=37&&x<=51&&y>120&&y<128+h0)
             ||(x>=229&&x<=259&&y>152&&y<160+h0)))return true;''')
    # blockers: do not insist on alignment or drift
    s=inject(s,'        if(!overlay(x,f,h)){','''        if(x>=221&&f>=168&&f<=200&&overlay(x,f,h))settleSnap(x,f,q,m);
        if(!overlay(x,f,h)){''')
    s=inject(s,'                inDash(x,py,a,q,grace);','''                if(x>=221&&py>=168)inDash(x,y,a,q,grace);
                inDash(x,py,a,q,grace);''')
    s=overlay(s,[
      ('inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);','''inlet=k>>63;
        int x=X(k),y=Y(k);
        blank=false; if(!rock(x,y))bank(x,y,phase(k),z.a);
        if((x>=22&&x<=66&&y>=98&&y<=162)||(x>=214&&x<=274&&y>=130&&y<=194)){
            blank=true;bank(x,y,phase(k),z.a);
        }'''),
      ('        horizontal(X(k),Y(k),phase(k),z.a);','''        int x=X(k),y=Y(k);
        blank=false;if(!rock(x,y))horizontal(x,y,phase(k),z.a);
        if(y>=112&&y<=178){
            blank=true;horizontal(x,y,phase(k),z.a);
        }'''),
      ('        vertical(X(k),Y(k),phase(k),z.a);','''        int x=X(k),y=Y(k);
        blank=false;if(!rock(x,y))vertical(x,y,phase(k),z.a);
        if((x>=22&&x<=66&&y>=98&&y<=162)||(x>=214&&x<=274&&y>=130&&y<=194)){
            blank=true;vertical(x,y,phase(k),z.a);
        }''')])
    s=section(s,'    if(x>=216)census','    trans[2]++;','''    const int g=1888-y;
    census(0,g);
    if(x>=132&&x<=156){
        census(1,g);
        if(g>=1734&&(q==C||m.floor))census(2,g);
    }
    if(x>=220)census(3,g);
    if(x>=261&&x<=283&&g>=1670&&g<=1683)census(4,g);
    if(x>=220&&g>=1808)census(5,x);
    census(6,x);
    if(x>=219&&a.charged)census(7,g);
    if(x>=210&&g>=1744)census(8,a.r);
    if(x>=215)census(9,a.r);
''')
    s=section(s,'    int n=stopAt-day;', '    if(!permitted(x,y,q,a))return;', '')
    s=inject(s,'if(y>205||x<28)return;', 'if(y>227||x<28)return;')
    return s
def start(s,kind='any'):
    initial='''
void launch(){
    blank=false;
    for(int x=44;x<=60;x++){
        Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();
        a.vx(0);a.vy(105*YS);a.jump=12;
        for(int i=0;i<4;i++)a.wr[i]=a.wl[i]=HI;
        a.attack=a.extra=a.i2=18;a.hop=1;a.refund=12;
        req(!rock(x,207),"start");
        for(int t:{0,1}){
            a.mark=t;src->put(address(x,207,N,a,0),a,0);
        }
    }
}
'''
    if kind=='fresh':initial='''
void launch(){
    blank=false;Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();
    a.clk=12;
    src->put(address(48,184,N,a,0),a,0);
}
'''
    return section(s,'void launch(){','#ifndef PROFILE',initial)
def amber(n=46,kind='any',mode=64):
    return Scheme('amber',n,mode,start(preset(parent.cold(n).source),kind))
if __name__=='__main__':
    for k in sys.argv[1:]or['any']:
        run(amber(47,k),'amber-'+k,gridA)
~~~~~~

<a id="src-vault8-py"></a>
## vault8.py

[回到本节](README.md)

~~~~~~python
"""R is the last east-side arrival above the underpass ceiling."""
from pathlib import Path
import sys
GL=Path(__file__).resolve().parent
sys.path.insert(0,str(GL.parent/'turn9'))
from verify_turn import *
import pilot
def grid8(tag=None):
    _,r,A,F=atlas()
    return '0\n'+'\n'.join(''.join('1' if (i,j)in F else '0'for i in range(355,417))
                         for j in range(-239,-200))+'\n'
def section(s,a,b,m):
    i=s.index(a);j=s.index(b,i+len(a))
    return s[:i]+m+s[j:]
def right8():
    s=parent.cold(36).source
    s=section(s,'   if(x>=37&&x<=59','    return 310;', '''   (void)y;
    if(x>=37&&x<=51)return 96;
''')
    s=section(s,'    int n=stopAt-day;', '    if(!permitted(x,y,q,a))return;', '')
    s=section(s,'    if(x>=216)census','    trans[2]++;','''    census(0,1888-y);
    if(y<=80)census(1,x);
    if(y<=80)census(2,a.r);
    if(y<=80)for(auto v:a.wr)census(3,v);
    if(y<=96)census(4,a.r);
    if(y<=96)for(auto v:a.wr)census(5,v);
    if(y<=110)census(6,a.r);
    if(y<=110)for(auto v:a.wr)census(7,v);
''')
    s=s.replace('341','149').replace('340','148')
    s=overlay(s,[
        ('if(y>205||x<28)return;', 'if(y>133||x<28)return;'),
        ('for(int x=28;x<=148;x++)for(int y=201;y<=205;y++){',
         'for(int x=28;x<=132;x++)for(int y=129;y<=133;y++){'),
        ('for(int n:{105*YS,160*YS,3150,120*YS})','for(int n:{105*YS,160*YS,3150,185*YS})'),
        ('a.high=14;a.kick=9;', 'a.high=14;a.kick=12;')
    ])
    return s
def ask(s,price=99999):
    return inject(s,'    terminal();\n    if(victory<0)', '''    int peak=int(a.r);
    for(auto v:a.wr)peak=max(peak,int(v));
    gauge[8]=max(gauge[8],max(peak,1));
    gauge[9]=max(gauge[9],a.charged?peak:0);
    if(peak<='''+str(price)+''')return;
    terminal();
    if(victory<0)''')
def run(sc,tag,grid=grid8,history=False,past=None):
    f=GL/(tag+'.out')
    need(not f.exists(),'unique')
    with tempfile.TemporaryDirectory(dir=GL)as tmp:
        p=Path(tmp);m=p/'map';m.write_bytes(grid().encode())
        t=time.time()
        try:
            y=wsl(compile(p,sc.source),m,str(sc.ticks),str(sc.mode),str(int(history)),'-',past or '-',timeout=265)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as e:
            log=GL/('error'+str(time.time_ns())+'.log')
            log.write_text(str(e.stderr)+'\n'+str(e.stdout)+'\n'+str(e),encoding='utf8')
            print(log,str(e.stderr)[:230],str(e.stdout)[-123:]);raise
        f.write_bytes(y.encode())
        rows=[list(map(int,z.split()))for z in y.splitlines()if z[0].isdigit()]
        print(tag,round(time.time()-t,2),next((z for z in y.splitlines()if z.startswith('Goal')),'none'),rows[-1][:15],sum(z[1]for z in rows),flush=True)
        return rows
def probe(n=22,mode=64):
    return Scheme('test8',n,mode,ask(right8()))
if __name__=='__main__':run(probe(),'draft')
~~~~~~

<a id="src-verify-gallery-py"></a>
## verify_gallery.py

[回到本节](README.md)

~~~~~~python
"""Replay accepted proof artefacts only. No gameplay commands or imported states."""
from lattice8 import *
import argparse
def lineage8():
    need(sh(TURN/'certificate.json')=='0b3295d9859bd2815136428a667a9b30d640404e8838ce42345d5d4ef2113274','turn')
    q=cert('turn9')
    need(all(sh(TURN/i)==j for i,j in q['files'].items()),'files')
    need(q['parents']==parents_turn()and q['prefix']==tolls_turn()and q['price']==extensions(),'admission')
    need(q['bill']==parent.receipts()and q['dfa']['proof']['result']==receipt(goods())['result'],'root')
    return dict(turn=sh(TURN/'certificate.json'),flow=sh(P/'aqueduct'/'flow-east.json'))
def ledgers8():
    q=[]
    for k in 'WA':
        q+= [('b'+k,bell8(k),None),('q'+k,bell8(k,kind='q'),'b'+k),
            ('r'+k,raft(k),'q'+k),('m'+k,gate8(k),'r'+k)]
    return q+[('bN',bell8('N'),None),('ap',apron(),None),('ap1',ledge8(),'ap')]
def counts8():
    q=ledgers8()
    u=parent.validate(area8,q)
    need(u['first']==[26,31,32,0,26,30,31,0,0,16,0],'first')
    for k,t in [('bW',34),('bA',34),('qW',68),('qA',34),('mA',34),('mW',68),('bN',1),('ap',16),('ap1',16)]:
        need(u['data'][k]['entry']['data']['roots'][1]==t,k)
    for k in ('mA','mW','bN','ap1'):
        v=u['data'][k]
        need(v['entry']['data']['roots'][0]==0 and v['checked']['checks'][-1]==0,k)
    for k,t,p in q:
        s=t.source
        if k.startswith('ap'):
            need('return day>=15?4:0' in s and 'if(y<=101){early' in s and 'if(x>=220)' in s,
                 'rider prices')
        else:
            need('if(y>227||x<28)return;'in s and '&&q==C&&(x==132||x==156)&&h>=1794)'in s,'shape')
            need(s.count('fromHorizontal(')==3 and s.count('fromBank(')>=3,'layers')
            if k[0]=='m':
                need('if((day<=33&&alley&&(!match||day<31))'in s and
                     '(day<=43&&target)'in s and '(day<=47&&q==C'in s and
                     'a.r<=1440&&a.l<=1440&&a.u<=6300&&a.d<=9600'in s,'challenge')
            if k=='bN':
                need('if((day<=8&&alley)'in s and '(day<=20&&target)'in s and
                     '(day<=25&&q==C'in s,'reset')
    return u
def bill8():
    prior=cert('turn9')['bill']
    A=34+15
    B=31+17+1
    C=48+1
    tags=dict(latent=min(A,B)+21-1,bounce=44+24+1,noChange=72,
              follow=C+8+11+1,rebuilt=min(26+46,26+21+25,26+9+15+20,26+26+1+8+12))
    cost=min(tags.values())
    need(cost==69,'slack')
    # Only the single first straight 8->8b toll is increased.
    test=bump(goods(),{'eight':cost});z=duel(test)
    need([v for v in test if v[1]=='eight']==[(('@','7','8','8b'),'eight',69)],'route')
    need(z['proof']['result']==[602,602,611],'DFA')
    a=prior['first6'];b=prior['toK'];m=b+z['proof']['result'][0]
    h=a+m
    seg=prior['segment'];post=prior['after9']
    e,w=[h+j for j in post]
    u=prior['upper']
    need((e,w,h)==(2243,2279,1488) and w<cert('tumbler')['guard']==2357,'range')
    bill=dict(first6=a,toK=b,mid=m,first9=h,segment=seg,fork=[h+n for n in seg],
        after9=post,lower=e,west=w,ms=17*e,westMs=17*w,upper=u,gap=u-e,optimal=False)
    return dict(price=cost,parts=tags,dfa=z,bill=bill)
def review8(i,j,ub):
    need(0<=i<j<=len(ledgers8()),'segment')
    for k,t,p in ledgers8()[i:j]:
        if k in ('ap','ap1'):store_apron(k,t,p,'audit',ub)
        else:write8(k,t,p,'audit',ub)
def verify(write=False,films=False,arcs=None,sanitize=False):
    dest=GL/'certificate.json';need(not write or not dest.exists(),'sealed')
    pa=lineage8();geo=engine8();pulse=sequence8();prior=post8()
    if arcs:review8(*arcs,sanitize)
    if write or films:keep(GL/'probes.json',samples8(write or films),write)
    q=read(GL/'probes.json')
    need(q['count']==744 and q['dates']==[[98,None,None,-1800],[73,50,65,-1791],[90,50,89,-1799]] and
         len(q['checks']['dropDash']['omitted'])==32 and q['checks']['base']['omitted']==q['checks']['fine']['omitted']==[],'replay')
    closure=counts8();v=bill8()
    logs=leangen(GL,'Gallery','Reduct.lean',v['dfa']['proof'],write)
    fs='apron8 arch8 azure8 bell8 cheek chime8 contact8 dome8 lattice8 mark8 net8 rafter8 separate stone vault8 verify_gallery'.split()
    files={k:sh(GL/k)for k in [f+'.py'for f in fs]+
           ['Reduct.lean','All.lean','Gallery.lean','probes.json','contacts.json','import-amber.log',
            'error1797829728908441800.log']}
    keep(dest,dict(parents=pa,files=files,geometry=geo,clock=pulse,door=prior,
         closure=closure,lean=logs,**v,liveGameAdvanced=False),write)
    print('Gallery',v['bill']['lower'],v['bill']['west'],v['bill']['gap'],len(logs),closure['checks'],sh(dest))
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for k in ('write','films','sanitize'):ap.add_argument('--'+k,action='store_true')
    ap.add_argument('--arcs',type=int,nargs=2)
    verify(**vars(ap.parse_args()))
~~~~~~
