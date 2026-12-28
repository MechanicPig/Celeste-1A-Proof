# viaduct8 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Viaduct.lean](Viaduct.lean)

- [archesVT.py](#src-archesvt-py)
- [bluffVT.py](#src-bluffvt-py)
- [brackets.py](#src-brackets-py)
- [Closed.lean](#src-closed-lean)
- [cornVT.py](#src-cornvt-py)
- [courseVT.py](#src-coursevt-py)
- [crimpVT.py](#src-crimpvt-py)
- [currentVT.py](#src-currentvt-py)
- [fieldVT.py](#src-fieldvt-py)
- [funnelVT.py](#src-funnelvt-py)
- [impactVT.py](#src-impactvt-py)
- [invoiceVT.py](#src-invoicevt-py)
- [logicVT.py](#src-logicvt-py)
- [offers.py](#src-offers-py)
- [Passages.lean](#src-passages-lean)
- [passVT.py](#src-passvt-py)
- [refineVT.py](#src-refinevt-py)
- [riderVT.py](#src-ridervt-py)
- [spoolVT.py](#src-spoolvt-py)
- [springVT.py](#src-springvt-py)
- [stencilVT.py](#src-stencilvt-py)
- [tackVT.py](#src-tackvt-py)
- [tollVT.py](#src-tollvt-py)
- [verify_viaduct.py](#src-verify-viaduct-py)
- [viaduct.py](#src-viaduct-py)

<a id="src-archesvt-py"></a>
## archesVT.py

[回到本节](README.md)

~~~~~~python
"""Which suffixes enter the already certified aperture, and which cannot see each other?"""
from viaduct import *
import wafer_geo
import ramp_ledger as rx
import wbase
ok=qbase.atW
rg=qbase.rangesW
def hz(x,g,h=6):return ok(x,g,h)
def bands(x,l,h):return rg([g for g in range(l,h+1)if hz(x,g)])
def dimsVT():
    all0=wafer_geo.record8()
    need(json.loads(json.dumps(all0))==cert('wafer8')['geometry'],'map')
    zones={k:list(qbase.border(k))for k in ['7','7a','8','9z','8z','8zb','8b']}
    need(zones=={'7':[2540,2852,1456,1672],'7a':[2860,3220,1456,1672],
        '8':[2700,3012,1676,1856],'9z':[2700,3012,1856,2048],'8z':[2060,2372,1584,1888],
        '8zb':[2380,2692,1672,1888],'8b':[3020,3332,1724,1904]},'bounds')
    # 8zb eastern hole. Neither high nor low lip can be vaulted.
    need(all(bands(x,1648,1906)==[[1768,1786]]for x in range(2677,2697)),'east gap')
    need(all(not hz(x,g)for x in range(2525,2693)for g in range(1648,1672)),'low lip')
    need(all(not hz(x,g)for x in range(2380,2693)for g in range(1875,1907)),'ceiling')
    need(all(not hz(2717,g)for g in range(1768,1787)),'east end')
    need(all(not hz(x,g)for x in range(2852,2872)for g in range(1430,1680)),'7a west')
    need(all(not hz(x,g)for x in range(2693,2701)for g in range(1655,1871)if not 1768<=g<=1786),'opposite hole')
    need(qbase.city['7a']['spawns']==[[2920,-1608]],'inside')
    gap=[[x,g,h] for h in (6,11)for g in range(1666,1676)for x in range(2700,3013)if hz(x,g,h)]
    for x,g,h in gap:
        need(hz(x,g-4,h),'no delayed cabinet')
        need(2716<=x<=2732 or x==2916 or 2956<=x<=2964,'isolated')
        need(1456<g+h/2-12<1672,'down probe')
    for x in range(2856,3016):
        for g in range(1667,1678):
            if not hz(x,g):continue
            need(x==2916 or 2956<=x<=2964,'up probe')
    need(not qbase.city['8']['triggers']and not qbase.city['7a']['triggers'],'no pad transfer')
    sp=qbase.city['8']['spawns']
    need(sp==[[2720,-1704],[3008,-1808],[2960,-1680],[2908,-1792]],'stations')
    def closest(u,v):
        labels={};pad=1<<50
        for x in range(u[0],u[1]+1):
            for g in range(v[0],v[1]+1):
                d=sorted(((x-a)**2+(g+b)**2,a,-b)for a,b in sp)
                m,x0,g0=d[0];pad=min(pad,d[1][0]-m)
                labels[x0,g0]=True
        need(pad>0,'strict closest')
        return [list(map(list,sorted(labels))),pad]
    west=closest([2692,2722],[1755,1794])
    south=closest([2916,2964],[1667,1681])
    need(west[0]==[[2720,1704]]and south[0]==[[2960,1680]],'cold restarts')
    # A path must cross this interval before entering the *other*
    # chamber whose floor starts at height 1864. No assertion there.
    rows=[rg([x for x in range(2700,3013)if hz(x,g)])for g in range(1851,1868)]
    need(rows[:13]==[[[2908,2908]]]*13 and rows[13]==[[2788,2860],[2892,2908]],'roof of 8')
    east=rows
    return dict(rooms=zones,west=west,south=south,probes=len(gap),north=east)
def roofVT():
    data={}
    for k,c in [('A',0),('W',0),('N',26)]:
        key='stone'+k
        out=(rx.RA/(key+'.out')).read_text()
        code=(rx.RA/(key+'.cpp')).read_text()
        need('constexpr int westEnd='+str(61-c)+';'in code and 'if(day>='+str(56-c)+'){'in code,
             'first prefilter')
        need('if(x>=220)census(6,g);'in code and 'zone=0;'in code,'endpoint')
        r=yl.stripH(k,out)[:55-c]
        need(len(r)==55-c and max(x[5]for x in r)<1851,'old height')
        y=max(x[11]for x in r)
        need(y<=1814,'ascent')
        data[k]=[len(r),max(x[5]for x in r),y,r[-1][11]]
    # No new upward grant. A spring, a late crossing into the east or
    # the 1792 platform restarts BELOW the same 1815 bound.
    need(1815000+8*4001<1851000 and 55+8==63,'north alternatives')
    return data
def wheelsVT():
    from fractions import Fraction as F
    cars=qbase.case('7a','zipMover')
    z=[[c['x'],-c['y'],c['width'],c['height'],*c['nodes'][0]]for c in cars]
    need(z==[[3032,1528,16,16,3032,-1600],[3088,1520,16,16,3088,-1592],[3144,1536,16,16,3144,-1608]],'three cars')
    pl=[-c['y']for c in qbase.case('7a','jumpThru')]
    need(max(pl)==1592 and not qbase.case('7a','fallingBlock'),'high slat')
    cp=wbase.priorW()['motion']
    need(cp['wait']==[4,6,10,12,30]and all(sh(qbase.KB/(k+'.cs'))==h for k,h,r in cert('windlass8')['programs']),'mechanics')
    # The 16th forward value, using 16.01/30 and 22/7 above the true angle.
    x=F(1601,3000)*F(11,7)
    amp=72*(x*x/2-x**4/24+x**6/720)+F(1,1024)
    need(amp<F(51,2),'round up')
    need(1660-15*8>1536 and 36-16-7<=16,'motion only after alert')
    # After the last new supply, at most 10 more active updates; any
    # residual pointer may claim at most the entire early rise once.
    start=1536+25+9
    after=[start]
    for _ in range(10):
        h=after[-1]
        h=max(h,min(1594,h+7)if 1586<=h<=1594 else h,
                min(1594,h+1)if 1573<=h<=1594 else h)
        after.append(h+5)
    need(1536+25+9+10*6+7+25<1667,'no inherited grant')
    need(1+17+72>37+17+23==1+17+59,'amortized')
    return dict(cars=z,taylor=[amp.numerator,amp.denominator],last=after,
        upper=1536+25+9+10*6+7+25,reserve=59)
if __name__=='__main__':
    print(dimsVT());print(roofVT());print(wheelsVT())
~~~~~~

<a id="src-bluffvt-py"></a>
## bluffVT.py

[回到本节](README.md)

~~~~~~python
"""Charge a specific projected future rise, not speed, and keep the
forced jump class exact before allowing wall actions."""
from viaduct import *
from currentVT import *
def exactVT(s):
    c=chan.inject
    s=c(s,'    return key;',r'''    key&=~(K(15)<<57);
    key|=K(a.grace)<<57;
    key|=K(a.refund==12)<<60;
    return key;''')
    s=c(s,'if(!cell.in[1]&&!a.ground)for(int k:', 'if(!cell.in[1]&&!grace)for(int k:')
    s=c(s,'            int sign=k?-1:1;\n            if(belted(q)){','''            if(grace&&(q==F||q==R))break;
            int sign=k?-1:1;
            if(belted(q)){''')
    s=c(s,'    if(b.refund){','    if(b.refund&&(day==1||b.refund!=12)){')
    return s
def bluffVT(plan):
    stem,bits=plan.rsplit('.',1);bits=int(bits)
    n,m,s,g=currentVT(stem)
    c=chan.inject
    if bits&2:
        low,high=(163,306)if bits&4 else (210,323)
        s=c(s,'    return key;',r'''    if(x>=LEFT&&x<=RIGHT&&y<185){
        const int flight=max(int(a.u),-int(a.d));
        int a3=int(a.u)*3-1720;
        if(a.jump)a3=max(a3,6300*min(3,int(a.jump)));
        if(a.high)a3=max(a3,9600*min(3,int(a.high)));
        if(a.half)a3=max(a3,3150*min(3,int(a.half)));
        int f=max(0,(a.ay+a3)/3600);
        int b7=max(f,(int(a.ay)+flight*4-3700)/3600);
        K sig=K((f*19+b7)*4+(a.d>0)+2*(a.u<=0));
        sig=139*sig+int(a.jump)+13*int(a.high)+61*int(a.half);
        sig=82*sig+clamp(channel/100,0,80);
        sig=23*sig+int(a.clk);
        sig=7*sig+int(a.leg)+2*a.i1;
        sig=13*sig+!!a.wr[0]+2*!!a.hop+4*!!a.refund;
        if(kfine){
            sig=29*sig+clamp(int(a.r)/60,0,28);
            sig=11*sig+a.ay/481;
        }
        sig^=sig>>21;sig*=0xa0761d6478bd642fULL;sig^=sig>>26;
        key=(key&(((K(1)<<30)-1)|(K(7)<<61)))|(((sig>>33)&((K(1)<<27)-1))<<30);
    }
    return key;'''.replace('LEFT',str(low)).replace('RIGHT',str(high)).replace('kfine','true' if bits&8 else 'false'))
    if bits&16:
        s=c(s,'    return key;',r'''    if(x>=187&&x<=310&&y<=173&&q==N){
        key|=K(a.jump+14*!!a.half)<<34;
        key|=K(a.high>>1)<<49;
        if(ph==0)key|=K(!!a.i1+2*a.leg)<<53;
        else if(ph==1)key|=K(a.u>=0)<<53;
    }
    return key;''')
    if bits&1:s=exactVT(s)
    return n,m,s,g
if __name__=='__main__':withVT(sys.argv[1:],bluffVT,lightVT)
~~~~~~

<a id="src-brackets-py"></a>
## brackets.py

[回到本节](README.md)

~~~~~~python
from viaduct import *
def rulesVT(day=82,end=72,north=63,south=59,red=43,warm=True):
    # Suffixes, unless they start with @. All charges are minimum
    # prices, not increments. An amortization can ONLY be used as a
    # terminal arc. A word accepted here does not specify a movement.
    opts=[]
    def offer(word,label,price):opts.append((tuple(word.split()),label,price))
    for source in ['8','8z']:
        for goal in ['7','9z']:offer(source+' 8zb '+goal,'hole'+source+'_'+goal,700)
    offer('8 7a 7','cliff',700)
    offer('7z 8z 8zb 8z 8zb 8','bent',47)
    offer('7z 8z 8zb 8 8b 9','lock',red)
    offer('@ 7z 8z 8zb 8 8b 9','clean',72)
    for x,tag in [('@ 7 8','once'),('6c 7 8','upper')]:
        offer(x+' 7a 8 8b 9',tag+'Back',south)
        offer(x+' 9z',tag+'N',north)
        offer(x+' 8b 9',tag+'Path',end if tag=='once'else 72)
        offer(x+' 8b',tag+'Fast',day if tag=='once'or warm else 82)
        offer(x+' 7 8 8b',tag+'Drop',82)
        offer(x+' 8zb 8 8b',tag+'L',21)
        offer(x+' 8zb 8 8b 9',tag+'Lend',72)
    offer('@ 7 6c 7 8','climbAgain',90)
    return opts
def curveInfoVT(prove=True):
    b,p=foundationVT()
    out=[]
    for j in range(39):
        a=rulesVT(day=82+j)
        q=b.receipt(p+a)
        out.append(q['result'])
    print([v[0] for v in out]);return out
if __name__=='__main__':
    b,p=foundationVT()
    extra=rulesVT(98,87)
    q=b.receipt(p+extra);print(q['stats'],q['result'])
    surveyVT(q,42,10)
    print(curveInfoVT()[-1])
~~~~~~

<a id="src-closed-lean"></a>
## Closed.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace Viaduct

-- Neither equality of whole histories nor equality of their optimal
-- completions is a premise. Open questions are implications at a price.
theorem refine {α : Type} (payer current next : α → Prop)
    (a : ∀ w, payer w → current w)
    (b : ∀ w, current w → payer w → next w) :
    ∀ w, payer w → next w := fun w h => b w (a w h) h
theorem endRefine {α : Type} (payer current : α → Prop)
    (a : ∀ w, payer w → current w)
    (b : ∀ w, current w → ¬payer w) :
    ∀ w, ¬payer w := fun w h => b w (a w h) h
theorem trace (p : Nat → Prop) (k : Nat) (root : p 0)
    (step : ∀ n, n < k → p n → p (n+1)) : p k := by
  induction k with
  | zero => exact root
  | succ n ih => exact step n (by omega) (ih (fun i h => step i (by omega)))
theorem marked (x y : Bool) : (x || y) = false → x=false ∧ y=false := by
  cases x <;> cases y <;> simp
theorem dominance (cost : Nat → Nat) (edge : Nat → Prop)
    (fee : Nat) (proof : ∀ i, edge i → fee ≤ cost i)
    (i j : Nat) (a : edge i) (b : cost i ≤ cost j) : fee ≤ cost j :=
  Nat.le_trans (proof i a) b

-- The chamber can be visited repeatedly. All three tests are cuts at
-- the last visit; no inequality is extrapolated beyond its deadline.
theorem lastLip (k t r : Nat) (enough : k ≥ r - 20) (early : t < r)
    (mustPay : t+1 ≥ k+21) : False := by omega
theorem rebirth (s t r : Nat) (h : t ≥ 26) (late : s ≥ r-26) : t+s ≥ r := by omega
theorem plunger (a b : Nat) (before : a ≥ 57) (arrival : b ≥ 41) :
    a+b ≥ 98 := by omega
theorem plungerLeft (l t s : Nat) (hs : 57 ≤ s) (pre : s ≤ l)
    (late : l+20 ≤ t) (cheap : t < 98) : l-s ≤ 20 := by omega
theorem westGuard (p y h d f : Nat) (rise : 1 ≤ d ∧ d ≤ 3)
    (wasFree : 144+p+h ≤ y+d) (old : y ≤ f)
    (wouldOverlap : f < 144+p+h) : y+2 ≥ f ∧ 144+p+h ≤ f+3 := by omega
theorem firstJam (p h f : Nat) (a : f < 144+p+h) (b : h ≤ 11) (c : f ≥ 184) : p ≥ 30 := by omega
theorem columns (z g : Nat) (h : z ≤ 2524) (k : 1768 ≤ g ∧ g ≤ 1786) :
    z < 2536 ∧ 1672 < g ∧ g+11 < 1856 := by omega
theorem waitWheel (t : Nat) (a : 1660 ≤ 1536+8*t) : 16 ≤ t := by omega
theorem youngWheel (t r : Nat) (a : 16 ≤ t) (b : r ≤ 36) :
    r-t-7 ≤ 16 := by omega
theorem shortReturn : 1536+25+9+10*6+7+25 < 1667 := by decide
theorem receipt (a b c : Nat) (payA : a ≥ 1) (payB : b ≥ 17) (payC : c ≥ 23)
    (fresh : a ≤ 36 → c ≥ 72) : 1+17+59 ≤ a+b+c := by
  by_cases ha : a ≤ 36
  · have := fresh ha
    omega
  · omega
theorem earlyRoof (g p : Nat) (before : g ≤ 1815000) (terms : p ≤ 8) :
    g+4001*p < 1851000 := by omega
theorem afterEast (day p : Nat) (start : day ≥ 55) (arrival : 1851000 ≤ 1815000 + 4001*p) :
    day+p ≥ 63 := by omega

-- Prefix maxima along all finite walks, including arbitrarily many loops.
abbrev Edge := Nat × Nat × Nat
inductive Travel (es : List Edge) : Nat → Nat → Prop where
  | root : Travel es 0 0
  | buy {i j c f n : Nat} : Travel es i f → (i,j,c) ∈ es → f+c ≤ n → Travel es j n
def Prices (p : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (p e.2.1 ≤ p e.1 + e.2.2)
theorem paid {es : List Edge} (p : Nat → Nat) (z : p 0 = 0)
    (k : Prices p es = true) {i f : Nat} (walk : Travel es i f) : p i ≤ f := by
  unfold Prices at k
  induction walk with
  | root => exact Nat.le_of_eq z
  | @buy i j c a n _ h y ih =>
    have b : p j ≤ p i + c := of_decide_eq_true (List.all_eq_true.mp k (i,j,c) h)
    omega

-- From the expanded graph: no limit on the number of visits.
def arrival : List Nat := [0, 226, 301, 384, 344, 263, 342, 342, 420, 379, 342, 425, 514, 379, 385, 414, 416, 300, 379, 379, 410, 390, 431, 480, 374, 337, 411, 416, 416, 416, 453, 379, 466, 426, 555, 575, 643, 578, 617, 420, 446, 455, 519, 540, 460, 472, 564, 504, 596, 489, 596, 637, 616, 658, 678, 658, 755, 637, 619, 619, 658, 576, 496, 606, 560, 581, 601, 669, 604, 548, 651, 725, 637, 718, 637, 673, 678, 719, 680, 660, 699, 705, 667, 601, 622, 642, 772, 645, 677, 700, 699, 706]
def toll (i : Nat) : Nat := arrival.getD i 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 301),
  (0, 3, 384),
  (0, 4, 344),
  (1, 1, 0),
  (1, 5, 37),
  (2, 1, 0),
  (2, 6, 41),
  (2, 7, 41),
  (2, 8, 740),
  (2, 9, 740),
  (2, 10, 41),
  (3, 1, 0),
  (3, 11, 41),
  (3, 12, 130),
  (4, 1, 0),
  (4, 13, 41),
  (4, 14, 41),
  (4, 15, 70),
  (4, 16, 740),
  (5, 1, 0),
  (5, 17, 37),
  (6, 1, 0),
  (6, 18, 37),
  (6, 19, 37),
  (6, 13, 37),
  (7, 1, 0),
  (7, 13, 41),
  (7, 20, 68),
  (7, 21, 48),
  (8, 1, 0),
  (8, 13, 41),
  (8, 22, 41),
  (8, 23, 60),
  (8, 16, 41),
  (9, 1, 0),
  (9, 17, 37),
  (9, 24, 37),
  (9, 25, 37),
  (9, 26, 37),
  (9, 27, 37),
  (9, 13, 37),
  (9, 28, 37),
  (9, 29, 37),
  (9, 16, 37),
  (10, 1, 0),
  (10, 6, 37),
  (10, 13, 37),
  (10, 22, 737),
  (10, 30, 737),
  (10, 9, 37),
  (10, 31, 37),
  (11, 1, 0),
  (11, 13, 41),
  (11, 32, 41),
  (11, 33, 41),
  (12, 1, 0),
  (12, 34, 41),
  (12, 35, 61),
  (12, 36, 129),
  (12, 37, 64),
  (12, 38, 103),
  (13, 1, 0),
  (13, 6, 41),
  (13, 39, 41),
  (13, 8, 41),
  (13, 9, 41),
  (13, 16, 41),
  (14, 1, 0),
  (14, 13, 41),
  (14, 40, 61),
  (14, 33, 41),
  (15, 1, 0),
  (15, 13, 41),
  (15, 22, 41),
  (15, 41, 41),
  (15, 42, 105),
  (16, 1, 0),
  (16, 6, 37),
  (16, 13, 37),
  (16, 22, 37),
  (16, 30, 37),
  (16, 9, 37),
  (16, 31, 37),
  (17, 1, 0),
  (17, 5, 37),
  (17, 25, 37),
  (18, 1, 0),
  (18, 26, 37),
  (19, 1, 0),
  (19, 26, 37),
  (19, 18, 37),
  (19, 6, 37),
  (19, 28, 37),
  (19, 29, 37),
  (20, 1, 0),
  (20, 22, 41),
  (20, 43, 130),
  (21, 1, 0),
  (21, 13, 41),
  (21, 22, 41),
  (21, 44, 70),
  (21, 16, 41),
  (22, 1, 0),
  (22, 13, 41),
  (22, 45, 41),
  (22, 33, 41),
  (23, 1, 0),
  (23, 13, 41),
  (23, 22, 41),
  (23, 41, 41),
  (23, 46, 84),
  (24, 1, 0),
  (24, 25, 37),
  (24, 26, 37),
  (25, 1, 0),
  (25, 17, 37),
  (25, 24, 37),
  (26, 1, 0),
  (26, 24, 37),
  (26, 25, 37),
  (26, 18, 37),
  (26, 27, 37),
  (26, 19, 37),
  (27, 1, 0),
  (27, 17, 37),
  (27, 24, 37),
  (27, 25, 37),
  (27, 26, 37),
  (28, 1, 0),
  (28, 24, 37),
  (28, 25, 37),
  (28, 26, 37),
  (28, 27, 37),
  (28, 19, 37),
  (28, 29, 37),
  (28, 9, 37),
  (29, 1, 0),
  (29, 17, 37),
  (29, 24, 37),
  (29, 25, 37),
  (29, 27, 37),
  (29, 19, 37),
  (29, 6, 37),
  (29, 13, 37),
  (29, 28, 37),
  (29, 9, 37),
  (30, 1, 0),
  (30, 13, 41),
  (30, 22, 41),
  (30, 47, 51),
  (30, 16, 41),
  (31, 1, 0),
  (31, 24, 37),
  (31, 25, 37),
  (31, 26, 37),
  (31, 18, 37),
  (31, 27, 37),
  (31, 19, 37),
  (31, 6, 37),
  (31, 28, 37),
  (31, 29, 37),
  (31, 9, 37),
  (31, 16, 37),
  (32, 1, 0),
  (32, 22, 41),
  (32, 48, 130),
  (33, 1, 0),
  (33, 13, 41),
  (33, 22, 41),
  (33, 49, 63),
  (33, 16, 41),
  (34, 1, 0),
  (34, 22, 41),
  (34, 50, 41),
  (35, 1, 0),
  (35, 51, 740),
  (35, 52, 41),
  (36, 1, 0),
  (36, 53, 41),
  (36, 54, 41),
  (36, 55, 41),
  (36, 56, 112),
  (36, 57, 41),
  (37, 1, 0),
  (37, 22, 41),
  (37, 51, 740),
  (37, 58, 41),
  (37, 59, 41),
  (37, 57, 740),
  (38, 1, 0),
  (38, 51, 41),
  (38, 53, 41),
  (38, 60, 41),
  (38, 55, 41),
  (39, 1, 0),
  (39, 13, 41),
  (39, 45, 55),
  (39, 33, 48),
  (40, 1, 0),
  (40, 22, 41),
  (40, 61, 130),
  (41, 1, 0),
  (41, 13, 41),
  (41, 22, 41),
  (41, 62, 41),
  (41, 16, 41),
  (42, 1, 0),
  (42, 22, 41),
  (42, 51, 740),
  (42, 63, 87),
  (42, 64, 41),
  (42, 57, 740),
  (43, 1, 0),
  (43, 65, 41),
  (43, 66, 61),
  (43, 67, 129),
  (43, 68, 64),
  (43, 57, 103),
  (44, 1, 0),
  (44, 13, 41),
  (44, 22, 41),
  (44, 41, 41),
  (44, 46, 105),
  (45, 1, 0),
  (45, 22, 41),
  (45, 69, 76),
  (46, 1, 0),
  (46, 22, 41),
  (46, 51, 740),
  (46, 70, 87),
  (46, 64, 41),
  (46, 57, 740),
  (47, 1, 0),
  (47, 13, 41),
  (47, 22, 41),
  (47, 41, 41),
  (47, 46, 76),
  (48, 1, 0),
  (48, 65, 41),
  (48, 66, 61),
  (48, 71, 129),
  (48, 68, 64),
  (48, 57, 103),
  (49, 1, 0),
  (49, 13, 41),
  (49, 22, 41),
  (49, 41, 41),
  (49, 46, 84),
  (50, 1, 0),
  (50, 51, 41),
  (50, 72, 41),
  (50, 73, 122),
  (50, 74, 41),
  (50, 57, 41),
  (51, 1, 0),
  (51, 22, 41),
  (51, 54, 41),
  (52, 1, 0),
  (52, 51, 41),
  (52, 72, 41),
  (52, 75, 57),
  (52, 74, 41),
  (52, 57, 41),
  (53, 1, 0),
  (53, 51, 41),
  (53, 76, 41),
  (54, 1, 0),
  (54, 51, 41),
  (54, 72, 41),
  (54, 77, 41),
  (54, 74, 41),
  (54, 57, 41),
  (55, 1, 0),
  (55, 22, 41),
  (55, 51, 41),
  (55, 54, 41),
  (55, 59, 41),
  (55, 57, 41),
  (57, 1, 0),
  (57, 51, 41),
  (57, 53, 41),
  (57, 54, 41),
  (57, 55, 41),
  (58, 1, 0),
  (58, 51, 41),
  (58, 72, 41),
  (58, 78, 61),
  (58, 74, 41),
  (58, 57, 41),
  (59, 1, 0),
  (59, 13, 41),
  (59, 22, 41),
  (59, 41, 41),
  (59, 79, 41),
  (60, 1, 0),
  (60, 51, 41),
  (60, 72, 41),
  (60, 80, 41),
  (60, 74, 41),
  (60, 57, 41),
  (61, 1, 0),
  (61, 65, 41),
  (61, 66, 61),
  (61, 81, 129),
  (61, 68, 64),
  (61, 57, 103),
  (62, 1, 0),
  (62, 13, 41),
  (62, 22, 41),
  (62, 41, 41),
  (62, 46, 76),
  (63, 1, 0),
  (63, 51, 41),
  (63, 72, 41),
  (63, 82, 61),
  (63, 74, 41),
  (63, 57, 41),
  (64, 1, 0),
  (64, 13, 41),
  (64, 22, 41),
  (64, 41, 41),
  (64, 83, 41),
  (65, 1, 0),
  (65, 22, 41),
  (65, 84, 41),
  (66, 1, 0),
  (66, 51, 740),
  (66, 85, 41),
  (67, 1, 0),
  (67, 53, 41),
  (67, 54, 41),
  (67, 55, 41),
  (67, 86, 112),
  (67, 57, 41),
  (68, 1, 0),
  (68, 22, 41),
  (68, 51, 740),
  (68, 87, 41),
  (68, 59, 41),
  (68, 57, 740),
  (69, 1, 0),
  (69, 65, 41),
  (69, 66, 61),
  (69, 88, 129),
  (69, 68, 64),
  (69, 57, 103),
  (70, 1, 0),
  (70, 51, 41),
  (70, 72, 41),
  (70, 89, 49),
  (70, 74, 41),
  (70, 57, 41),
  (71, 1, 0),
  (71, 53, 41),
  (71, 54, 41),
  (71, 55, 41),
  (71, 86, 112),
  (71, 57, 41),
  (72, 1, 0),
  (72, 51, 740),
  (72, 76, 41),
  (73, 1, 0),
  (73, 53, 41),
  (73, 54, 41),
  (73, 55, 41),
  (73, 86, 83),
  (73, 57, 41),
  (74, 1, 0),
  (74, 22, 41),
  (74, 51, 740),
  (74, 54, 41),
  (74, 59, 41),
  (74, 57, 740),
  (75, 1, 0),
  (75, 53, 41),
  (75, 54, 41),
  (75, 55, 41),
  (75, 86, 99),
  (75, 57, 41),
  (76, 1, 0),
  (76, 51, 41),
  (76, 72, 41),
  (76, 77, 57),
  (76, 74, 41),
  (76, 57, 41),
  (77, 1, 0),
  (77, 53, 41),
  (77, 54, 41),
  (77, 55, 41),
  (77, 86, 63),
  (77, 57, 41),
  (78, 1, 0),
  (78, 53, 41),
  (78, 54, 41),
  (78, 55, 41),
  (78, 86, 112),
  (78, 57, 41),
  (79, 1, 0),
  (79, 22, 41),
  (79, 51, 740),
  (79, 54, 46),
  (79, 59, 41),
  (79, 57, 740),
  (80, 1, 0),
  (80, 53, 41),
  (80, 54, 41),
  (80, 55, 41),
  (80, 86, 75),
  (80, 57, 41),
  (81, 1, 0),
  (81, 53, 41),
  (81, 54, 41),
  (81, 55, 41),
  (81, 86, 112),
  (81, 57, 41),
  (82, 1, 0),
  (82, 53, 41),
  (82, 54, 41),
  (82, 55, 41),
  (82, 86, 112),
  (82, 57, 41),
  (83, 1, 0),
  (83, 22, 41),
  (83, 51, 740),
  (83, 54, 87),
  (83, 59, 41),
  (83, 57, 740),
  (84, 1, 0),
  (84, 51, 41),
  (84, 72, 41),
  (84, 77, 122),
  (84, 74, 41),
  (84, 57, 41),
  (85, 1, 0),
  (85, 51, 41),
  (85, 72, 41),
  (85, 90, 57),
  (85, 74, 41),
  (85, 57, 41),
  (87, 1, 0),
  (87, 51, 41),
  (87, 72, 41),
  (87, 91, 61),
  (87, 74, 41),
  (87, 57, 41),
  (88, 1, 0),
  (88, 53, 41),
  (88, 54, 41),
  (88, 55, 41),
  (88, 86, 112),
  (88, 57, 41),
  (89, 1, 0),
  (89, 53, 41),
  (89, 54, 41),
  (89, 55, 41),
  (89, 86, 83),
  (89, 57, 41),
  (90, 1, 0),
  (90, 53, 41),
  (90, 54, 41),
  (90, 55, 41),
  (90, 86, 99),
  (90, 57, 41),
  (91, 1, 0),
  (91, 53, 41),
  (91, 54, 41),
  (91, 55, 41),
  (91, 86, 112),
  (91, 57, 41)]

theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem directRoute {t : Nat} (h : Travel routes 56 t) :
    755 ≤ t := paid toll (by rfl) fixedTable h
theorem detour {t : Nat} (h : Travel routes 86 t) :
    772 ≤ t := paid toll (by rfl) fixedTable h
theorem door {v t : Nat} (h : Travel routes v t) (j : v=56 ∨ v=86) :
    755 ≤ t := by
  rcases j with rfl|rfl
  · exact directRoute h
  · have := detour h
    omega
theorem chapter (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i=56 ∨ i=86) (east : b ≥ 944) :
    2645 ≤ k+a+b := by
  have := door walk last
  omega
theorem westBound (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i=56 ∨ i=86) (west : b ≥ 989) :
    2690 ≤ k+a+b := by
  have := door walk last
  omega
theorem clocks : 2645*17=44965 ∧ 2690*17=45730 ∧
    2887*17=49079 ∧ 2887-2645=242 := by decide
~~~~~~

<a id="src-cornvt-py"></a>
## cornVT.py

[回到本节](README.md)

~~~~~~python
"""Meter the final jump off the east shelf. Keep kinetic endpoint pairs
only where the edge can consult them before the deadline."""
from viaduct import *
from passVT import *
def cornVT(plan):
    args,level=plan.rsplit('.',1);level=int(level)
    n,m,s,g=funnelVT(args)
    c=chan.inject
    s=c(s,'    return key;',r'''    if(day>=beginDay && x>=leftmost && y<=lowest){
        K h=K(a.clk)+K(a.jump)*16+K(a.high)*256+K(a.half)*4096;
        h=h*4+a.leg+2*a.i1;
        h=h*9+bool(a.wr[0])+2*bool(a.hop)+4*bool(a.refund);
        h=h*3601+a.ax;h=h*3601+a.ay;
        h=h*60001+a.r+HI;h=h*60001+a.u+HI;
        h=h*60001+a.wr[0];
        h=h*129+a.d+14400;
        if(tightP){
            h=h*60001+a.l+HI;
            h=h*3601+a.bx;h=h*3601+a.by;
        }
        h^=h>>25;h*=0x523ee0753b4be7cdULL;h^=h>>23;
        key=(key&(((K(1)<<30)-1)|(K(127)<<57)))|(((h>>37)&((K(1)<<pBits)-1))<<30);
    }
    return key;'''.replace('beginDay',str(79-2*(level%4))).replace('leftmost',str(313-2*(level%4)))
           .replace('lowest',str(85+4*(level%4))).replace('tightP','true'if level&4 else'false')
           .replace('pBits',str(10+((level>>3)%6)*2)))
    return n,m,s,g
def namesVT(names):
    withVT(names,cornVT,leakVT)
if __name__=='__main__':namesVT(sys.argv[1:])
~~~~~~

<a id="src-coursevt-py"></a>
## courseVT.py

[回到本节](README.md)

~~~~~~python
"""When there is no bounce in the rest of this visit, buy the aperture."""
from refineVT import *
def courseVT(plan):
    k,p,t,b=plan.split('.');bits=int(b)
    n,m,s,g=refineVT(k+'.'+p+'.'+t+'.'+str(bits&63))
    c=chan.inject
    s=between(s,'    const bool target=x>=261','        int n=stopAt-day;','''    {
''')
    # Cut the LAST low throat, not the first.
    if bits&64:
        s=c(s,'        if(!n||h<threshold[n-1])return;',r'''        if(!n||h<threshold[n-1])return;
        if(x<220){
            int r=westEnd-day;
            if(h>1759+8*r)return;
            if(r<=18){
                int w=max(325*XS,int(a.r));
                for(auto z:a.wr)w=max(w,int(z));
                int k=r<=12?148:179;
                if(w<HI&&(220-x-10*r)*72000LL>1LL*k*r*(2*w+246*(r+1)))return;
            }
        }''')
    return n,m,s,g
if __name__=='__main__':byVT(sys.argv[1:],courseVT)
~~~~~~

<a id="src-crimpvt-py"></a>
## crimpVT.py

[回到本节](README.md)

~~~~~~python
"""Sort receipts at their source, separately compress each inversion tile.
The forward validator need not link the codec or trust this computation."""
from viaduct import *
from stencilVT import *
from types import FunctionType
def padVT(s,grade=1):
    c=chan.inject
    s=c(s,'struct Roll{',r'''extern "C" {
size_t ZSTD_compressBound(size_t);
size_t ZSTD_compress(void*,size_t,const void*,size_t,int);
size_t ZSTD_decompress(void*,size_t,const void*,size_t);
unsigned ZSTD_isError(size_t);
}
struct Roll{
    size_t packed=0;''')
    s=c(s,'    row.ends.clear();row.arc.clear();v.shrink_to_fit();',r'''    row.ends.clear();row.arc.clear();
    if(v.size()>=8192){
        thread_local Bytes tmp;
        tmp.resize(ZSTD_compressBound(v.size()));
        size_t a=ZSTD_compress(tmp.data(),tmp.size(),v.data(),v.size(),GRADE_VALUE);
        req(!ZSTD_isError(a),"tile encoding");
        if(a<v.size()){
            r.packed=v.size();
            v.assign(tmp.begin(),tmp.begin()+a);
        }
    }
    v.shrink_to_fit();'''.replace('GRADE_VALUE',str(grade)))
    s=c(s,'    auto &r=sheet[i];auto &v=r.coded;',r'''    auto &r=sheet[i];
    thread_local Bytes raw;
    if(r.packed){
        raw.resize(r.packed);
        size_t a=ZSTD_decompress(raw.data(),raw.size(),r.coded.data(),r.coded.size());
        req(!ZSTD_isError(a)&&a==raw.size(),"tile decoding");
    }
    const auto &v=r.packed?raw:r.coded;''')
    return s
def zippedVT(plan,adj,model,fn=pencilVT):
    n,m,s,g=fn(plan,adj,model)
    if adj:s=padVT(s)
    return n,m,s,g
def withVT(names,model=courseVT,fn=zippedVT):
    old=liveSL
    play=FunctionType(old.__code__,dict(old.__globals__,TFLAGS=TFLAGS+('-Wl,--no-as-needed','-l:libzstd.so.1')),old.__name__,old.__defaults__)
    run=FunctionType(runVT.__code__,dict(runVT.__globals__,liveSL=play),'test',runVT.__defaults__)
    for q in names:
        tag,plan,*rest=q.split(':')
        run(tag,plan,*rest,model=model,fn=fn)
if __name__=='__main__':withVT(sys.argv[1:])
~~~~~~

<a id="src-currentvt-py"></a>
## currentVT.py

[回到本节](README.md)

~~~~~~python
"""Reverse horizontal consent: an upper bound on speed is not
independent of how much horizontal remainder was just spent."""
from viaduct import *
from tackVT import *
import wbase
def momentumVT(s):
    inc=(wbase.WI/'arc.hpp').read_text(encoding='ascii')
    c=chan.inject
    s=c(s,'    void vx(int n){r=n;l=-n;}',inc+'    void vx(int n){r=n;l=-n;unitX(n);}')
    # Preserve numerical maxima, not bytewise maxima, for the 8 moments.
    s=between(s,'        using I=array<int16_t,48/2>;','    }\n    bool covers(',r'''        using I16=array<int16_t,32>;using U8=array<uint8_t,64>;
        auto a=bit_cast<I16>(*this),b=bit_cast<I16>(p);
        for(unsigned j=0;j!=16;++j)a[j]=max(a[j],b[j]);
        auto x=bit_cast<U8>(a),y=bit_cast<U8>(p);
        for(unsigned j=32;j!=48;++j)x[j]=max(x[j],y[j]);
        *this=bit_cast<Sky>(x);
        for(int j=0;j<8;j++)m[j]=max(m[j],p.m[j]);
''')
    def sub(pairs):
        nonlocal s
        for a,b in pairs:s=c(s,a,b)
    sub([('void fresh(int n){r=l=n;}','void fresh(int n){r=l=n;unitX(n);}'),
         ('void reverse(int n){r=', 'void reverse(int n){optionX(n);r='),
         ('void zeroX(){ax=bx=Q/2;}', 'void zeroX(){ax=bx=Q/2;resetX();}'),
         ('void freeX(){ax=bx=Q;}', 'void freeX(){ax=bx=Q;resetX();}'),
         ('sizeof(Sky)==48&&','sizeof(Sky)==64&&offsetof(Sky,m)==48&&'),
         ('sizeof(Spot)==64','sizeof(Spot)==80'),
         ('val=max(val,w[0]);','if(s==1){b.optionX(w[0]);}val=max(val,w[0]);'),
         ('s.r=mul(s.r);','s.amplifyX();s.r=mul(s.r);'),
         ('swept(j,y,q,b);','b.advanceX(a,d);swept(j,y,q,b);'),
         ('void pose(int x,int f,int q,Sky a){','void pose(int x,int f,int q,Sky a){\n    a.boundX();'),
         ('b.r=friction(a.r,a.ground);','b.r=friction(a.r,a.ground);b.brakeX();'),
         ('z.r=add(b.r,240);','z.r=add(b.r,240);z.shiftX(241);'),
         ('a.r=679;a.l=-678;', 'a.unitX(679);a.r=679;a.l=-678;'),
         ('if(sign>0){h.r=upper;', '''if(sign>0){
                    if(lower==1221){h.optionX(1019);h.amplifyX();}
                    else h.optionX(lower==1440?1440:1019);
                    h.r=upper;''')])
    if 'b.r=max<int>(b.r,b.hop?'in s:
        s=c(s,'b.r=max<int>(b.r,b.hop?', 'if(b.hop){b.optionX(130*XS);}b.r=max<int>(b.r,b.hop?')
    need(s.count('z.r=add(z.r,240);')==2,'taps')
    s=s.replace('z.r=add(z.r,240);','z.r=add(z.r,240);z.shiftX(241);').replace('array<uint64_t,6>>','array<uint64_t,8>>')
    return s
def currentVT(plan):
    p,last=plan.rsplit('.',1)
    n,m,s,g=tackVT(p)
    z=int(last)
    if z&1:s=momentumVT(s)
    if z&2:
        s=chan.inject(s,'    return key;',r'''    if(x>=208&&x<=323&&y<=172){
        if(q==N){
            key|=K(a.jump+14*!!a.half)<<34;
            key|=K(!!a.high)<<60;
        }
        if(ph==1)key|=K((a.u>0)+2*(a.d>=0))<<45;
        if(ph==2)key|=K((a.u>0)+2*(a.d>=0))<<42;
        if(!ph)key|=K(a.leg+2*a.i1)<<32;
    }
    return key;''')
    if z&4:
        s=chan.inject(s,'    return key;',r'''    if(x>=192&&x<=278){
        if(q==N)key|=K(a.clk)<<49;
        if(ph>0){
            key|=K(clamp((int(a.u)+14400)/912,0,31))<<55;
            key|=K(!!a.leg)<<60;
        }
    }
    return key;''')
    return n,m,s,g
if __name__=='__main__':withVT(sys.argv[1:],currentVT,lightVT)
~~~~~~

<a id="src-fieldvt-py"></a>
## fieldVT.py

[回到本节](README.md)

~~~~~~python
"""Extended lower aperture in room 8; full sources come from the old witnesses."""
from viaduct import *
from porter import *
import ramp_ledger as rx
import re
def ageVT(s,shift,t):
    c=chan.inject
    limit=t-21-shift
    b=[min(64,rx.reachX(j+shift))for j in range(limit+1)]
    mx=b[-1]
    a=s.index('constexpr int westEnd=')
    j=s.index('inline int span8()',a)
    s=s[:a]+f'constexpr int westEnd={limit};\nconstexpr int fallen[{limit+1}]={{'+','.join(map(str,b))+'};\nthread_local int zrock=0;\n'+s[j:]
    s=c(s,'Meta rooms[50]',f'Meta rooms[{2*(mx+1)}]')
    s=c(s,'zrock<=24;',f'zrock<={mx};')
    # Be explicit about squishes. A block is one solid delta per S;
    # landing or riding without being pushed uses ordinary exploration.
    s=c(s,'    if(motion)b.freeY();',r'''    if(motion&&y>160)b.freeY();
    if(x>132&&x<156&&last>=30){
        int foot=x<140||x>148?184:208;
        if(y<=foot&&y>=foot-2){
            blank=false;
            for(int h:{6,11}){
                if((h==6&&!b.i1)||(h==11&&!b.leg))continue;
                for(zrock=foot+1-144-h;zrock<=last&&zrock<=y+3-144-h;zrock++){
                    auto tryAt=[&](int k,int f){
                        if(rock(k,f))return;
                        Sky c=b;c.either();c.zeroY();
                        fromBank(k,f,q,c);
                    };
                    tryAt(x,foot);
                    if(foot==184){
                        if(x<=135)tryAt(132,foot);
                        if(x>=153)tryAt(156,foot);
                        if(x>=137&&x<=139)for(int y=185;y<=187;y++)tryAt(140,y);
                        if(x>=149&&x<=151)for(int y=185;y<=187;y++)tryAt(148,y);
                    }
                }
            }
        }
    }''')
    return s
def apertureVT(plan):
    # tag, refinement, minimum fee claimed, optional bits
    k,p,t,bits=plan.split('.');t=int(t);bits=int(bits)
    need(82<=t<=99,'focus')
    shift=(k=='N')*26
    n,m,s,_,_=rx.lakeX(f'{k}.{p}.{t-1}.{t-26}.{t-30}')
    s=chan.inject(s,'    a.kick=0;\n    if((day<=','    if(q!=C)a.kick=0;\n    if((day<=')
    s=between(s,'    if((day<=','        terminal();',f'''    if(day<={t-26-shift}&&target){{
''')
    s=rx.redH(rx.installX(s,61,shift))
    s=ageVT(s,shift,t)
    if bits&1:s=signedSL(s)
    return n,m,s,rx.ap.bare8()
def tiledVT(plan,adj=False,model=apertureVT):
    n,m,s,g=model(plan)
    s=tightSL(adjSL(s) if adj else tileSL(s))
    need('thread_local int zrock' in s and 'thread_local bool blank;'in s,'private')
    return n,m,s,g
def runVT(tag,plan,prior='-',style='p',lanes='10',model=apertureVT,fn=tiledVT):
    n,m,s,g=fn(plan,style=='p',model)
    own=VTQ/(tag+'.bin')
    need((not own.exists())or style!='p','protect')
    foot=[own if style=='c'else'-',VTQ/(prior+'.bin')if prior!='-'else'-']
    if style=='p':foot.append(own)
    play=type(liveSL)(liveSL.__code__,dict(liveSL.__globals__,TSL=VTQ),liveSL.__name__,liveSL.__defaults__)
    return play(tag if style!='c'else tag+'F',s,n,m,g,foot,int(lanes))
if __name__=='__main__':
    for q in sys.argv[1:]:runVT(*q.split(':'))
~~~~~~

<a id="src-funnelvt-py"></a>
## funnelVT.py

[回到本节](README.md)

~~~~~~python
"""Fine movement partitions start above a selected height. The
remaining bits distinguish a bounded number of future profiles; collisions join."""
from viaduct import *
from bluffVT import *
def funnelVT(plan):
    stem,grade=plan.rsplit('.',1)
    info=stem.split('.')
    n,m,s,g=bluffVT(stem)
    h,b=map(int,grade.split('-'))
    c=chan.inject
    need(1<=b<=27 and int(info[-1])&2,'importance')
    s=c(s,'&&y<185){\n        const int flight=',f'&&y<={h}){{\n        const int flight=')
    if b<27:
        s=c(s,'key=(key&(((K(1)<<30)-1)|(K(7)<<61)))|(((sig>>33)&((K(1)<<27)-1))<<30);',f'''key=(key&(((K(1)<<30)-1)|(K(7)<<61)))|(((sig>>33)&((K(1)<<{b})-1))<<30);''')
    return n,m,s,g
def lastVT(plan,adj,model):
    n,m,s,g=lightVT(plan,adj,model)
    if adj:
        # Include the day on which any terminal fired in the diagnostic
        # only: the acceptance passes are regenerated without this output.
        s=chan.inject(s,'    exits++;req(sending>=0&&watch,"graph entry");',
            '    censusFired: exits++;req(sending>=0&&watch,"graph entry");'.replace('censusFired: ','mine->g[7]=max(mine->g[7],100000);'))
    return n,m,s,g
if __name__=='__main__':withVT(sys.argv[1:],funnelVT,lightVT)
~~~~~~

<a id="src-impactvt-py"></a>
## impactVT.py

[回到本节](README.md)

~~~~~~python
"""Recheck the only new external translations: S on the west approach."""
from viaduct import *
from rangeSL import rampSL
from stencilVT import spanProofVT
import ramp_map as rm
def elbowsVT():
    marks=rm.stonesX()
    need(json.loads(json.dumps(marks))==cert('ramp8')['stone'],'hop source')
    d=yp.tw.shift_table(80,0)
    edges=[0]*31+[min(64,z)for z in d]
    need(all(0<=edges[j]-edges[j-1]<=3 and edges[j]<=min(64,rm.reachX(j))for j in range(1,len(edges))),'new clock cap')
    need(edges[45]==0 and edges[46]==1 and edges[61]==24 and edges[64]==32,'joint')
    def fit(x,y,h):return qbase.atW(x+2672,1888-y,h)
    feet=[]
    for x in range(133,156):
        q=184 if x<140 or x>148 else 208
        for h in (6,11):
            need(all(fit(x,y,h)for y in range(88,q+1))and not fit(x,q+1,h),'actual ledge')
        for k in ('crumbleBlock','jumpThru'):
            for z in qbase.case('8',k):
                need(x+2672+4<=z['x']or x+2672-4>=z['x']+z['width'],'not on another actor')
        feet.append([x,q])
    success=[];total=dead=0
    for x,Y in feet:
        for h in (6,11):
            for end in range(1,65):
                base=144+end
                target=base+h
                for move in (1,2,3):
                    if move>end:continue
                    for y in range(Y-2,Y+1):
                        if not target-move<=y<=Y<target:continue
                        for shrink in ([False,True]if h==11 else [False]):
                            total+=1
                            k=6 if shrink else h
                            def good(i,j):
                                return fit(i,j,k)and not(132<i<156 and end+88<j<target-h+k)
                            if shrink and good(x,Y):p=(x,Y)
                            elif shrink and good(x,target):p=(x,target)
                            else:
                                p=next(((x+i*a,z+j*b)for z in (Y,target)for i in range(4)
                                    for j in range(6)if i or j for a in (1,-1)for b in (1,-1)
                                    if good(x+i*a,z+j*b)),None)
                            if p is None:dead+=1;continue
                            need(y>=Y-2 and Y+1-144-h<=end<=y+3-144-h and end>=30,'dispatch')
                            u,v=p
                            need(p==(x,Y)or Y==184 and(
                                133<=x<=135 and p==(132,Y)or 153<=x<=155 and p==(156,Y)
                                or 185<=v<=187 and (137<=x<=139 and u==140 or 149<=x<=151 and u==148)),'branches')
                            success.append([x,h,end,move,y,int(shrink),u,v])
    moved=[v for v in success if v[0]!=v[-2]]
    need(dead>0 and moved and {v[-2]for v in moved}=={132,140,148,156},'nontrivial shift')
    return dict(sweep=edges[:81],feet=feet,cases=total,dead=dead,proxy=min(success),early=min(v[2]for v in success),
        shift=len(moved),example=moved[0],strip=yl.digestH(json.dumps(success).encode()))
def springboardVT():
    a,=qbase.case('8','spring')
    need((a['x'],a['y'])==(2944,-1680),'site')
    g=[[x,y,h]for x in range(261,284)for y in range(205,219)for h in [6,11]
      if qbase.atW(2672+x,1888-y,h)]
    need(g and all(268<=x<=283 and 205<=y<=208 and all(qbase.atW(2672+x,1888-u,11)
        for u in range(201,y+1))for x,y,h in g),'up corridor')
    a=cert('ramp8')
    for k in ['bridgeW','bridgeA','stoneN']:
        code=(rm.RA/(k+'.cpp')).read_text()
        n=30 if k=='stoneN'else 56
        need('x>=261&&x<=283&&h>=1670&&h<=1683' in code and f'(day<={n}&&target)'in code,
            'old observation')
        need((rm.RA/(k+'.out')).read_text().splitlines()[-1].endswith('terminal 0'),'old closed')
    # Full and shortened suffix use same first tag, with the broader
    # spring domain starting one day after the earlier test expired.
    return dict(corridor=len(g),days=[57,40,98],alive=rampSL(99)['refill'])
def checkImpactVT():
    return dict(squeeze=elbowsVT(),release=springboardVT(),caps=rampSL(99),windows=spanProofVT())
if __name__=='__main__':
    z=checkImpactVT()
    for k in ('squeeze','release'):print(k,{q:v for q,v in z[k].items()if q not in ['sweep','feet']})
~~~~~~

<a id="src-invoicevt-py"></a>
## invoiceVT.py

[回到本节](README.md)

~~~~~~python
"""Audit targets are generated from the root again; compressed proposals
are only a suggested separator. Code and outputs are immutable after seal."""
from viaduct import *
from riderVT import *
from arcsSL import cashSL
import numpy as np,gzip,time,struct
from functools import lru_cache
def entriesVT():
    return dict(
        pond98=('s57.0.98.3.1','',False),
        wayNb=('rN.0.94.1.0','',True),
        earnN=('rN.1.94.15.0','wayNb',False),
        foldA=('rA.0.94.1.0','',True),
        foldW=('rW.0.94.1.0','',True),
        dockA=('cA.1.94.7.1','foldA',True),
        earnW=('rW.1.94.7.1','foldW',True),
        highW=('cW.1.94.7.7','earnW',True),
        highA=('cA.1.94.7.15','dockA',True),
        willowW=('cW.1.91.7.1.7','highW',True),
        willowA=('cA.1.91.7.1.7','highA',True),
        pressW=('cW.1.91.7.3.9.7','willowW',True),
        pressA=('cA.1.91.7.3.9.7','willowA',True),
        bulwW=('cW.1.90.7.1.1.1.17','pressW',True),
        bulwA=('cA.1.90.7.1.1.1.17','pressA',True),
        upperW=('cW.1.90.7.1.1.1.3.110-11','bulwW',True),
        upperA=('cA.1.90.7.1.1.1.3.110-11','bulwA',True),
        neckW=('cW.1.90.7.1.1.1.11.116-16','upperW',True),
        neckA=('cA.1.90.7.1.1.1.11.116-16','upperA',True),
        glassW=('cW.1.89.7.1.1.1.11.128-11','neckW',True),
        glassA=('cA.1.89.7.1.1.1.11.128-11','neckA',True),
    )
@lru_cache(None)
def codeVT(k):
    if k.count('.')==4:n,m,s,g=riderVT(k)
    elif k.count('.')==5:
        from tackVT import tackVT
        n,m,s,g=tackVT(k)
    elif k.count('.')==9:
        from passVT import passVT
        n,m,s,g=passVT(k)
    elif k.count('.')==8:
        from funnelVT import funnelVT
        n,m,s,g=funnelVT(k)
    elif k.count('.')==7:
        from bluffVT import bluffVT
        n,m,s,g=bluffVT(k)
    else:
        from currentVT import currentVT
        n,m,s,g=currentVT(k)
    s=tightSL(tileSL(s))
    if k.count('.')>=5:
        s=chan.inject(s,'        report(*src,firstTab,lastTab,*dst);', '''        report(*src,firstTab,lastTab,*dst);
        {
           uint64_t events=0;for(auto&r:laneStat)events+=r.terminalCount;
           cout<<"All "<<day<<" "<<events<<endl;
        }''')
    return n,m,s,g
def recoverVT(tag):
    return np.frombuffer(gzip.decompress((VTC/(tag+'.vtm')).read_bytes()),dtype='<u4').cumsum(dtype='<u4').tobytes()
def lensVT(tag,mode='read',dest=None):
    if not tag:return
    path=VTC/(tag+'.vtm')
    if mode=='pack':
        need(not path.exists(),'packed')
        b=(VTQ/(tag+'.bin')).read_bytes()
        z=np.frombuffer(b,dtype='<u4')
        delta=np.diff(z,prepend=np.zeros(1,dtype='<u4'))
        path.write_bytes(gzip.compress(delta.tobytes(),compresslevel=3,mtime=0))
    raw=recoverVT(tag)
    if mode=='pack':need(raw==b,'lossless')
    f=np.frombuffer(raw,dtype='<u4')
    pages=list(yl.pagesH(raw))
    need(len(pages)>1 and pages[-1][0]==0,'trailing zero')
    for n,i,j in pages:
        x=f[i//4+1:j//4]
        need(len(x)==n<8_000_000 and (not n or int(x[-1])<(1<<24)and bool(np.all(x[1:]>x[:-1]))),'strict order')
    if dest:dest.write_bytes(raw)
    return dict(hash=yl.digestH(raw),stored=sh(path),count=sum(n for n,i,j in pages),peak=max(n for n,i,j in pages),days=len(pages))
def taskVT(tag,mode='read',th=10):
    plan,prev,active=entriesVT()[tag];own=tag if active else ''
    if mode=='pack':
        lab=lensVT(own,mode)
        print(tag,lab and lab['count'],flush=True);return
    target=VTC/(tag+'.json');src=VTC/(tag+'.cpp');body=VTC/(tag+'.out')
    fresh=mode=='seal';act=mode!='read'
    need(not fresh or not target.exists(),'locked '+tag)
    kind,p,t,bits,fine,*_=plan.split('.')
    n,m,s,g=codeVT(plan)
    need(m==64 and n==int(t)-1-(26 if kind[-1]=='N'else int(kind[1:])if kind[0]=='s'else 0),'bounds')
    need('thread_local int zrock' in s and not any(t in s for t in ('ZSTD','runReverse','chronometer','watch=','ofstream f(')),'unassisted')
    need('b.prev|=prev;b.a.join(a);'in s and 'if(support.empty()||parent)'in s and 'exit(5);'in s,'acceptance')
    need('if(!t.poison&&b.clk>=7)'in s and 'return day<=westEnd?'in s,'clock')
    if kind[0]!='s':
        need(f'constexpr int westEnd={n-20};'in s,'portal')
    if kind[0]=='r':
        need(f'if(day<={n-25}&&target)'in s,'sensor')
    else:need('&&target)'not in s,'without bounce')
    stamp=time.monotonic()
    with tempfile.TemporaryDirectory(dir=VTQ)as folder:
        d=Path(folder);q=[d/k if k else '-'for k in (own,prev)]
        a,b=[lensVT(k,dest=path if act else None)for k,path in zip([own,prev],q)]
        if a:need(a['days']==n and a['count']>0,'proposal')
        if b:need(b['days']>=n and entriesVT()[prev][2],'basis')
        if act:
            call=FunctionType(cashSL.__code__,dict(cashSL.__globals__,TSL=VTQ),'cash',cashSL.__defaults__)
            data=call(d,s,n,m,g,q,tag,th)
        else:data=body.read_bytes().decode()
    days=yl.stripH(tag,data)
    need(len(days)==n and all(x[4]==y[1]for x,y in zip(days,days[1:])),'scan')
    footer=data.splitlines()[-1].split()
    need(footer[::2]==['Cleared','red','tainted','support','terminal']and len(footer)==10,'numbers')
    stats=dict(zip(footer[::2],map(int,footer[1::2])))
    need(stats['Cleared']>0 and stats['support']==(a['count']if a else 0),'red charge')
    need((stats['terminal']>0)==active and (stats['red']>0)==active and (stats['tainted']>0)==active,'leaf')
    if active:
        ref=yl.stripH(tag,(VTQ/(tag+'.data')).read_text())
        # Proposals not trusted. Extra test for common fields, not order.
        need([x[:15] for x in ref]==[x[:15]for x in days],'independent quantities')
    rec=dict(plan=plan,n=n,mode=m,world=yl.digestH(g.encode()),prev=prev,mask=a,basis=b,
        code=yl.digestH(s.encode()),report=yl.digestH(data.encode()),stats=stats,peak=max(max(x[1:5])for x in days))
    if plan.count('.')>=5:
        dates=[list(map(int,l.split()[1:]))for l in data.splitlines()if l.startswith('All ')]
        need([a for a,_ in dates]==list(range(1,n+1))and
            all(a[1]<=b[1]for a,b in zip(dates,dates[1:])) and dates[-1][1]==stats['terminal'],'dates')
        rec.update(first=min([x for x,y in dates if y]+[n+1]))
    yl.depositH(src,s.encode(),fresh);yl.depositH(body,data.encode(),fresh);yl.keep(target,rec,fresh)
    if act:print(tag,stats['Cleared'],stats['terminal'],round(time.monotonic()-stamp,2),flush=True)
    return rec
if __name__=='__main__':
    mode,*names=sys.argv[1:]
    need(mode in ['read','verify','pack','seal'],'option')
    for k in names:taskVT(k,mode)
~~~~~~

<a id="src-logicvt-py"></a>
## logicVT.py

[回到本节](README.md)

~~~~~~python
from viaduct import *
from tollVT import *
def compileVT(d,write=False):
    rows=d['proof']
    ((top,a),(bend,b))=rows['term']
    p=invoiceEndVT(d)['bill'];u=rows['pay'][bend]
    need([a,b]==[4,-1]and p['K9']<u==772,'terminal indices')
    s=(VT/'Passages.lean').read_text()
    s+='\n-- From the expanded graph: no limit on the number of visits.\n'
    s+='def arrival : List Nat := '+str(rows['pay'])+'\n'
    s+='def toll (i : Nat) : Nat := arrival.getD i 0\n'
    s+='def routes : List Edge := [\n  '+',\n  '.join(str(tuple(a))for a in rows['edges'])+']\n'
    s+=f'''
theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem directRoute {{t : Nat}} (h : Travel routes {top} t) :
    {p['K9']} ≤ t := paid toll (by rfl) fixedTable h
theorem detour {{t : Nat}} (h : Travel routes {bend} t) :
    {u} ≤ t := paid toll (by rfl) fixedTable h
theorem door {{v t : Nat}} (h : Travel routes v t) (j : v={top} ∨ v={bend}) :
    {p['K9']} ≤ t := by
  rcases j with rfl|rfl
  · exact directRoute h
  · have := detour h
    omega
theorem chapter (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i={top} ∨ i={bend}) (east : b ≥ 944) :
    {p['lower']} ≤ k+a+b := by
  have := door walk last
  omega
theorem westBound (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i={top} ∨ i={bend}) (west : b ≥ 989) :
    {p['west']} ≤ k+a+b := by
  have := door walk last
  omega
theorem clocks : {p['lower']}*17={p['ms']} ∧ {p['west']}*17={p['westMs']} ∧
    2887*17=49079 ∧ 2887-{p['lower']}={p['gap']} := by decide
'''
    file=VT/'Closed.lean'
    if write:need(not file.exists(),'no overwrite');file.write_bytes(s.encode())
    need(file.read_bytes()==s.encode(),'actual graph')
    return chan.panes.proofs(write,VT,'Closed.lean','Viaduct')
if __name__=='__main__':
    d=sequenceVT(int(sys.argv[1]))
    if len(sys.argv)>2 and sys.argv[2]=='preflight':
        with tempfile.TemporaryDirectory(dir=VTQ)as folder:
            d0=Path(folder);(d0/'Passages.lean').write_bytes((VT/'Passages.lean').read_bytes())
            VT=d0
            print(len(compileVT(d,True)))
    else:print(len(compileVT(d,'--write'in sys.argv)))
~~~~~~

<a id="src-offers-py"></a>
## offers.py

[回到本节](README.md)

~~~~~~python
"""What would be useful if true? This file never prices alone."""
from viaduct import *
def priceVT(day=82,end=72,extra=0):
    out=[]
    def fee(w,z,q):out.append((tuple(w.split()),z,q))
    fee('8z 8zb 7','downVoid',700)
    fee('8z 8zb 9z','topVoid',700)
    fee('8z 8zb 8','span',15)
    fee('8z 8zb 8 8b','span8',9)
    fee('@ 7z 8z 8zb 8 8b 9','safe',72)
    fee('@ 7 8 9z','arch',63)
    fee('@ 7 8 7a 8 8b 9','south',67)
    fee('@ 7 8 8b','main',day)
    fee('@ 7 8 8b 9','direct',end)
    if extra:
        fee('@ 6b 6c 7 8 8b 9','other',72)
        fee('@ 6b 6c 7z 8z 8zb 8 8b 9','sideBack',43)
        fee('@ 7 8 7 8 8b 9','againFinal',72)
        fee('7z 8z 8zb 8 8b 9','wideWest',43)
    return out
def quoteVT(day=94,end=84,extra=0,cap=40,limit=19):
    b,p=foundationVT()
    a=p+priceVT(day,end,extra)
    d=b.receipt(a)
    return surveyVT(d,cap,limit)
if __name__=='__main__':quoteVT(*map(int,sys.argv[1:]))
def barrelVT(day=82,end=72):
    out=priceVT(day,end,0)
    def add(w,z,v):out.append((tuple(w.split()),z,v))
    # exact subwords tested separately
    for a in ['8']:
        for b in ('7','9z'):add(a+' 8zb '+b,a+'east'+b,700)
    add('8 7a 7','southWall',700)
    add('6c 7 8 7a 8 8b 9','coldS',62)
    add('6c 7 8 9z','coldN',63)
    add('6c 7 8 7 8 8b','liftR',82)
    add('6c 7 8 8b 9','highR',72)
    add('6c 7 8 8zb 8 8b 9','redR',72)
    add('6c 7 8 8zb 8 8b','redD',21)
    add('@ 7 8 8zb 8 8b 9','redO',72)
    add('@ 7 8 7 8 8b','secondO',82)
    add('@ 7 6c 7 8','repeat',90)
    add('@ 6b 6c 7z 8z 8zb 8 8b 9','sideBack',43)
    add('7z 8z 8zb 8 8b 9','wideWest',43)
    return out
def progressVT(entries,cap=45,limit=15):
    b,p=foundationVT()
    d=b.receipt(p+entries)
    print(d['stats'],d['result'])
    return surveyVT(d,cap,limit)
~~~~~~

<a id="src-passages-lean"></a>
## Passages.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace Viaduct

-- Neither equality of whole histories nor equality of their optimal
-- completions is a premise. Open questions are implications at a price.
theorem refine {α : Type} (payer current next : α → Prop)
    (a : ∀ w, payer w → current w)
    (b : ∀ w, current w → payer w → next w) :
    ∀ w, payer w → next w := fun w h => b w (a w h) h
theorem endRefine {α : Type} (payer current : α → Prop)
    (a : ∀ w, payer w → current w)
    (b : ∀ w, current w → ¬payer w) :
    ∀ w, ¬payer w := fun w h => b w (a w h) h
theorem trace (p : Nat → Prop) (k : Nat) (root : p 0)
    (step : ∀ n, n < k → p n → p (n+1)) : p k := by
  induction k with
  | zero => exact root
  | succ n ih => exact step n (by omega) (ih (fun i h => step i (by omega)))
theorem marked (x y : Bool) : (x || y) = false → x=false ∧ y=false := by
  cases x <;> cases y <;> simp
theorem dominance (cost : Nat → Nat) (edge : Nat → Prop)
    (fee : Nat) (proof : ∀ i, edge i → fee ≤ cost i)
    (i j : Nat) (a : edge i) (b : cost i ≤ cost j) : fee ≤ cost j :=
  Nat.le_trans (proof i a) b

-- The chamber can be visited repeatedly. All three tests are cuts at
-- the last visit; no inequality is extrapolated beyond its deadline.
theorem lastLip (k t r : Nat) (enough : k ≥ r - 20) (early : t < r)
    (mustPay : t+1 ≥ k+21) : False := by omega
theorem rebirth (s t r : Nat) (h : t ≥ 26) (late : s ≥ r-26) : t+s ≥ r := by omega
theorem plunger (a b : Nat) (before : a ≥ 57) (arrival : b ≥ 41) :
    a+b ≥ 98 := by omega
theorem plungerLeft (l t s : Nat) (hs : 57 ≤ s) (pre : s ≤ l)
    (late : l+20 ≤ t) (cheap : t < 98) : l-s ≤ 20 := by omega
theorem westGuard (p y h d f : Nat) (rise : 1 ≤ d ∧ d ≤ 3)
    (wasFree : 144+p+h ≤ y+d) (old : y ≤ f)
    (wouldOverlap : f < 144+p+h) : y+2 ≥ f ∧ 144+p+h ≤ f+3 := by omega
theorem firstJam (p h f : Nat) (a : f < 144+p+h) (b : h ≤ 11) (c : f ≥ 184) : p ≥ 30 := by omega
theorem columns (z g : Nat) (h : z ≤ 2524) (k : 1768 ≤ g ∧ g ≤ 1786) :
    z < 2536 ∧ 1672 < g ∧ g+11 < 1856 := by omega
theorem waitWheel (t : Nat) (a : 1660 ≤ 1536+8*t) : 16 ≤ t := by omega
theorem youngWheel (t r : Nat) (a : 16 ≤ t) (b : r ≤ 36) :
    r-t-7 ≤ 16 := by omega
theorem shortReturn : 1536+25+9+10*6+7+25 < 1667 := by decide
theorem receipt (a b c : Nat) (payA : a ≥ 1) (payB : b ≥ 17) (payC : c ≥ 23)
    (fresh : a ≤ 36 → c ≥ 72) : 1+17+59 ≤ a+b+c := by
  by_cases ha : a ≤ 36
  · have := fresh ha
    omega
  · omega
theorem earlyRoof (g p : Nat) (before : g ≤ 1815000) (terms : p ≤ 8) :
    g+4001*p < 1851000 := by omega
theorem afterEast (day p : Nat) (start : day ≥ 55) (arrival : 1851000 ≤ 1815000 + 4001*p) :
    day+p ≥ 63 := by omega

-- Prefix maxima along all finite walks, including arbitrarily many loops.
abbrev Edge := Nat × Nat × Nat
inductive Travel (es : List Edge) : Nat → Nat → Prop where
  | root : Travel es 0 0
  | buy {i j c f n : Nat} : Travel es i f → (i,j,c) ∈ es → f+c ≤ n → Travel es j n
def Prices (p : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (p e.2.1 ≤ p e.1 + e.2.2)
theorem paid {es : List Edge} (p : Nat → Nat) (z : p 0 = 0)
    (k : Prices p es = true) {i f : Nat} (walk : Travel es i f) : p i ≤ f := by
  unfold Prices at k
  induction walk with
  | root => exact Nat.le_of_eq z
  | @buy i j c a n _ h y ih =>
    have b : p j ≤ p i + c := of_decide_eq_true (List.all_eq_true.mp k (i,j,c) h)
    omega
~~~~~~

<a id="src-passvt-py"></a>
## passVT.py

[回到本节](README.md)

~~~~~~python
"""At the last corner only, separate co-ordinates capable of
different upper-right payments on the remaining contact-free flight."""
from viaduct import *
from funnelVT import *
def passVT(plan):
    args,mode=plan.rsplit('.',1);k=int(mode)
    n,m,s,g=funnelVT(args)
    c=chan.inject
    s=c(s,'    return key;',r'''    if(day>=earliest && x>=startX && y<=174){
        K ticket = (unsigned(int(a.r)+HI)/grain)*16u+min(int(a.clk),12);
        ticket=ticket*12u+min(11,!!a.wr[0]+!!a.wr[1]+!!a.wr[2]+!!a.wr[3]+5*!!a.hop);
        ticket=ticket*91u+unsigned(a.wr[0])/grain;
        ticket=ticket*7u+a.leg+2*a.i1+4*(a.d>=0);
        ticket=ticket*32u+!!a.attack+2*!!a.high+4*!!a.jump+8*!!a.half;
        ticket=ticket*19u+min(18,(a.u+14400)/1300);
        if(sharp){
            ticket=ticket*1701u+int(a.u)+14500+int(a.d);
            ticket=ticket*257u+int(a.ax)/60;
            ticket=ticket*257u+int(a.ay)/60;
            ticket=ticket*257u+int(a.wr[0])*7+int(a.l);
            ticket=ticket*257u+int(a.jump)*16+int(a.high);
        }
        ticket^=ticket>>24;ticket*=0xa0761d6478bd642fULL;
        key=(key&(((K(1)<<30)-1)|(K(127)<<57)))|(((ticket>>37)&((K(1)<<27)-1))<<30);
    }
    return key;'''.replace('earliest',str(72-4*(k&3))).replace('startX',str(287-(k&3)*8))
                       .replace('grain',str(1 if k&4 else 29)).replace('sharp','true'if k&8 else 'false'))
    # Keep the obligation projection; capacity restrictions apply only
    # to how many refinements of an otherwise identical code we ask for.
    s=c(s,'(((ticket>>37)&((K(1)<<27)-1))<<30);',
        '(((ticket>>37)&((K(1)<<'+str(7+(k>>4)) +')-1))<<30);')
    return n,m,s,g
def leakVT(plan,adj,model):
    n,m,s,g=lightVT(plan,adj,model)
    s=chan.inject(s,'        report(*src,firstTab,lastTab,*dst);',r'''        report(*src,firstTab,lastTab,*dst);
        if(day>=73){
          Spot *p=nullptr;int u=-1;
          dst->each([&](Spot&q){
            if(Y(q.id)>137)return;
            auto &a=q.a;
            int r=max(a.r,a.wr[0]),dx=Q*X(q.id)+a.ax+10*r*(stopAt-day);
            if(!p||dx>u){p=&q;u=dx;}
          });
          if(p){
            auto &a=p->a;
            cout<<"Late "<<day<<" "<<u<<" ";print(p->id,a);
            cout<<" "<<int(a.d)<<" "<<a.bx<<" "<<a.by<<" "<<int(a.i1)<<" "<<int(a.leg)<<endl;
          }
        }''')
    return n,m,s,g
if __name__=='__main__':withVT(sys.argv[1:],passVT,leakVT)
~~~~~~

<a id="src-refinevt-py"></a>
## refineVT.py

[回到本节](README.md)

~~~~~~python
from spoolVT import *
import vault_slope as vs,llens
def curveVT(s):
    # No vertical wind. This branch does not follow the spring, until
    # a subsequent inclusion that handles it separately.
    c=chan.inject
    s=c(s,'if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;', '')
    for a,b in [('s.extra=s.i2=0;','s.extra=0;'),('a.extra=a.i2=0;','a.extra=0;'),('p.extra=p.i2=p.grace=0;','p.extra=p.grace=0;'),
                ('z.extra=z.i2=0;','z.extra=0;'),('z.i2=17;',''),('v.i2=17;',''),('v.mark=v.i2=0;','v.mark=0;'),
                ('b.i2=dec(b.i2);',''),('w.attack=w.i2=0;','w.attack=0;')]:
        need(a in s,a);s=s.replace(a,b)
    s=s.replace('a.attack=a.extra=a.i2=18;','a.attack=a.extra=18;a.i2=16;').replace('a.extra=a.i2=18;','a.extra=18;a.i2=16;')
    s=c(s,'b.d=min(240*YS,int(p.d)+901);','''b.d=min({240*YS,int(p.d)+901,
            max((160+5*int(p.i2))*YS+1,int(p.d)-899)});''')
    s=c(s,'    if(a.d>=0&&a.leg){','''    a.i2=(a.d>=160*YS)?min(16,int(a.i2)+1):max(0,int(a.i2)-1);
    if(a.d>=0&&a.leg){''')
    return s
def refineVT(plan):
    n,m,s,g=apertureVT(plan)
    tag,p,t,bits=plan.split('.');bits=int(bits)
    c=chan.inject
    if bits&2:
        s=llens.tiltL(vs.slopeV(s,6 if p!='0'else 7))
        s=c(s,'bool graceNow;', 'thread_local bool graceNow;')
    if bits&4:s=curveVT(s)
    if bits&8:
        s=c(s,'    return key;',r'''    if(x>=200&&y<=179){
        int z=clamp((int(max(a.r,a.wr[0]))-800)/110,0,31);
        if(z>0){key|=K(z)<<55;key|=K(!!a.wr[0])<<61;}
        key|=K(a.d>0)<<48;
        key|=K(a.d>=0)<<49;
        if(q==N)key|=K(a.clk>=10)<<50;
    }
    return key;''')
    if bits&16:
        s=c(s,'    return key;',r'''    if(x>=87&&x<=237){
        if(q==N)key|=K(!!a.high+!!a.half*2+!!a.jump*4)<<49;
        key|=K(bool(a.d>0))<<60;key|=K(a.clk>=7)<<48;
        if(ph==1)key|=K(!!a.i1)<<59;
    }
    return key;''')
    if bits&32:
        s=c(s,'    return key;',r'''    if(x>=214&&x<=335){
        if(ph==1||ph==2)key|=K(clamp((int(a.d)+14400)/1000,0,30))<<55;
        if(!ph)key|=K(!!a.half+2*!!a.jump+4*!!a.high+8*!!a.leg+16*!!a.i1)<<55;
        key|=K(a.u>0)<<49;
    }
    return key;''')
    return n,m,s,g
if __name__=='__main__':byVT(sys.argv[1:],refineVT)
~~~~~~

<a id="src-ridervt-py"></a>
## riderVT.py

[回到本节](README.md)

~~~~~~python
"""Budget-sensitive refinements on the still active ledge. Unsigned
stamps are projections; all other distinctions only choose join points."""
from viaduct import *
from crimpVT import *
from springVT import springVT
import wfront
def safeVT(s):
    if 'b.r=cl(b.r,(Q*d+a.bx+5)/10);' in s:
        s=wfront.safeW(s)
    need('b.r=cl(b.r,(Q*d+a.bx+5)/10);' not in s,'all safe')
    return s
def riderVT(plan):
    kind,p,t,b,extra=plan.split('.')
    function={'s':springVT,'r':refineVT,'c':courseVT}[kind[0]]
    args=kind[1:]+'.'+p+'.'+t+'.'+b
    n,m,s,g=function(args)
    s=safeVT(s)
    if int(b)&64:s=chan.inject(s,'if(h>1759+8*r)', 'if(h>1759+20*r)')
    if int(extra)&1:s=threeVT(s)
    if int(extra)&2:
        s=chan.inject(s,'    return key;',r'''    if(x>=191&&y<=177){
        int z=clamp((int(max(a.r,a.wr[0]))-720)/145,0,31);
        key&=~(K(63)<<55);key|=K(z)<<55;
        key|=K(bool(a.wr[0]))<<60;
        if(ph==2)key|=K(a.d>=0)<<48;
        if(ph==1)key|=K(a.u>0)<<49;
    }
    return key;''')
    if int(extra)&4:
        s=chan.inject(s,'    return key;',r'''    if(x>=188&&y<=178){
        key|=K(a.leg+2*a.i1)<<45;
        key|=K(!!a.half+2*!!a.jump)<<50;
        key|=K(a.d>0)<<61;
    }
    return key;''')
    if int(extra)&8:
        s=chan.inject(s,'    return key;',r'''    if(x>=211&&x<=308&&y<=181){
        key|=K(a.clk>=10)<<44;
        key|=K(clamp((int(a.u)+14400)/1240,0,30))<<34;
    }
    return key;''')
    return n,m,s,g
def lightVT(plan,adj,model):
    return zippedVT(plan,adj,model,packVT)
if __name__=='__main__':withVT(sys.argv[1:],riderVT,lightVT)
~~~~~~

<a id="src-spoolvt-py"></a>
## spoolVT.py

[回到本节](README.md)

~~~~~~python
"""Do not count the same arrow ten times if ten boulder ages allow it.
Different parents are not identified. Independent tagged forward pass is required."""
from fieldVT import *
def spoolVT(s):
    return chan.inject(s,'        unsigned end=z;',r'''        if(e-z>6){
            sort(row.arc.begin()+z,row.arc.begin()+e);
        }
        unsigned end=z;''')
def packVT(plan,adj,model):
    n,m,s,g=tiledVT(plan,adj,model)
    if adj:s=spoolVT(s)
    return n,m,s,g
def byVT(names,model=apertureVT,fn=packVT):
    for q in names:
        tag,plan,*rest=q.split(':')
        runVT(tag,plan,*rest,model=model,fn=fn)
if __name__=='__main__':byVT(sys.argv[1:])
~~~~~~

<a id="src-springvt-py"></a>
## springVT.py

[回到本节](README.md)

~~~~~~python
"""Last spring, independent of how early readings selected it.
Claims are offsets from the SAME morning as the main room."""
from refineVT import *
def springVT(plan):
    h,p,t,bits=plan.split('.')
    t=int(t);bits=int(bits);h=int(h)
    # First omitted potential spring date = h (including its payment).
    n,m,s,g=refineVT(f'A.{p}.{t}.{bits}')
    n-=h
    need(57<=h<t-21 and 1<=t-h-21<n,'reserve')
    c=chan.inject
    s=between(s,'constexpr int westEnd=', 'thread_local int zrock=0;',f'''constexpr int westEnd={t-21-h};
''')
    s=c(s,'return day<=westEnd?fallen[day]:0;',f'return day<=westEnd?{min(64,rx.reachX(t-21))}:0;')
    s=between(s,'    const bool target=x>=261','        int n=stopAt-day;','''    {
''')
    # At initial exposure g<=1687, the maximum of the two lease
    # values is used for the upper end, and 105 for the lower.
    s=c(s,'    b.kick=q==C?min(6,int(b.kick)+1):0;','')
    s=c(s,'    s.kick=v.kick;\n    s.u=v.kick<6?0:45*YS+2;', '    s.u=45*YS+2;')
    s=c(s,'    if(v.kick<6)return;','')
    s=c(s,'for(int n:{105*YS,160*YS,3150,120*YS})','for(int n:{105*YS,160*YS,3150,185*YS})')
    s=c(s,'c.d=min(int(b.d),-n);','c.d=min(int(b.d),-(n==185*YS?105*YS:n));')
    s=between(s,'void launch(){','#ifndef PROFILE',r'''void launch(){
    blank=false;zrock=0;
    for(int x=261;x<=283;x++)for(int f=201;f<=208;f++){
        if(rock(x,f))continue;
        Sky a{};a.either();a.freeX();a.freeY();
        a.charged=1;a.clk=12;a.hop=1;a.vy(185*YS);a.kick=12;a.i2=16;
        for(int i=0;i<4;i++)a.wr[i]=a.wl[i]=HI;
        for(int t:{0,1}){
            a.mark=t;src->put(address(x,f,N,a,0),a,0);
        }
    }
}
''')
    return n,m,s,g
if __name__=='__main__':byVT(sys.argv[1:],springVT)
~~~~~~

<a id="src-stencilvt-py"></a>
## stencilVT.py

[回到本节](README.md)

~~~~~~python
"""One representative at each change in all rows a phase can actually query."""
from viaduct import *
from courseVT import *
def threeVT(s):
    c=chan.inject
    s=between(s,'inline bool distinct8(', 'void bank(',r'''// The block is present at oversteps 89..149 (short) and 89..154 (stand).
// When zrock advances by one, only rows at 88,149 or 154 can change.
inline bool distinct8(int y,int pad){
    int f=y-zrock;
    return !zrock||abs(f-88)<=pad||abs(f-149)<=pad||abs(f-154)<=pad;
}
''')
    s=c(s,'if(!distinct8(f,12))continue;','if(!distinct8(f,5))continue;')
    s=c(s,'if(!distinct8(y,14))continue;','if(!distinct8(y,6))continue;')
    s=c(s,'    int last=span8();',r'''    int last=span8();
    const bool vertex=dash(q)&&q!=F&&b.u>=0&&b.d>=0;
    const int pad=vertex?4:0;
    int left=x-down(b.bx+delta(b.l))-2,right=x+down(b.ax+delta(b.r))+2;
    // Containment probes may fire also at the source itself.
    left=min(left,x-2);right=max(right,x+2);
    bool crumble=(y+pad>120&&y-pad<139&&left<=51&&right>=37)||
                 (y+pad>152&&y-pad<171&&left<=259&&right>=229);
    if(right<133||left>155)last=0;''')
    s=c(s,'if(!distinct8(y,5))continue;','if(!distinct8(y,pad))continue;')
    s=c(s,'if(y>=112&&y<=178){','if(crumble){')
    return s
def pencilVT(plan,adj,model):
    n,m,s,g=packVT(plan,adj,model)
    return n,m,threeVT(s),g
def spanProofVT():
    points=[]
    for r in [0,4,5,6,11,13]:
        t=0;ex=0;wide=0
        for y in range(6,234):
            last=None;seen=set()
            for z in range(65):
                signature=tuple((i,h)for i in range(y-r,y+r+1)for h in (6,11)if 88+z<i<144+z+h)
                change=not z or any(abs(y-z-i)<=r for i in [88,149,154])
                if change:last=signature;t+=1
                if r not in (0,11,13)and signature!=last:raise ValueError((y,z,r))
                need(last==signature,'representative')
                if not z or abs(y-z-88)<=r+1 or 150-r-1<=y-z<=155+r+1:seen.add(signature);wide+=1
                need(signature in seen,'old representative')
                ex+=1
        points.append([r,ex,wide,t])
    return points
if __name__=='__main__':
    if len(sys.argv)==1:print(spanProofVT())
    else:byVT(sys.argv[1:],courseVT,pencilVT)
~~~~~~

<a id="src-tackvt-py"></a>
## tackVT.py

[回到本节](README.md)

~~~~~~python
"""Alternative reach shapes: return direction, supply ages and overhang history."""
from viaduct import *
from riderVT import *
def eastRefundVT(s):
    # mirror Lamina: an eastern 130 returned by CJ wants a WESTERN wall.
    c=chan.inject
    need(s.count('z.refund=12;')==2 and '    if(b.hop){' in s,'side')
    s=s.replace('z.refund=12;', 'z.refund=12;z.hop=max<int>(z.hop,1-k);')
    s=c(s,'a.hop=1;', 'a.hop=2;')
    s=c(s,'s.hop=1;', 's.hop=2;')
    s=c(s,'p.refund=fromGrip?12:0;', 'p.refund=fromGrip?12:0;if(fromGrip&&!p.hop)p.hop=1;')
    s=c(s,'if(b.hop){\n        b.reverse(100*XS);','if(b.hop==2){\n        b.reverse(100*XS);')
    s=c(s,'if(!t.can1[0]&&!t.can1[1])b.hop=0;', 'if(!t.can1[0]&&!t.can1[1])b.hop=1;')
    s=c(s,'z.refund=0;z.fresh(130*XS);','z.refund=0;if(b.hop)z.fresh(130*XS);else z.vx(-130*XS);')
    s=c(s,'}else b.reverse(130*XS);','''}else {
            b.r=max<int>(b.r,b.hop?130*XS:-130*XS);
            b.l=max<int>(b.l,130*XS);
        }''')
    return s
def tackVT(plan):
    args,z=plan.rsplit('.',1);z=int(z)
    n,m,s,g=riderVT(args)
    c=chan.inject
    if z&1:s=eastRefundVT(s)
    if z&2:
        s=c(s,'    return key;',r'''    if(day>=10&&x>=60&&x<=225&&channel>1140){
        key|=K(bool(a.jump)+2*bool(a.half))<<50;
        if(ph!=0){
            key|=K(a.d>0)<<49;
            key|=K(a.u>0)<<54;
            key|=K(a.leg+2*a.i1)<<55;
        }else{
            key|=K(a.clk>=7)<<49;
            key|=K(!!a.wr[0])<<54;
        }
    }
    return key;''')
    if z&4:
        s=c(s,'    return key;',r'''    if(x>=145&&x<235&&channel>780&&y<=180){
        if(q==N)key|=K(int(a.jump)+14*!!a.half)<<55;
        if(ph!=2)key|=K(clamp((int(a.r)+200)/125,0,31))<<33;
        key|=K(!!a.wr[0])<<60;key|=K(a.d>=0)<<61;
    }
    return key;''')
    if z&8:
        s=c(s,'    return key;',r'''    if(x>=235){
        if(ph!=2&&q==N)key|=K(int(a.jump))<<34;
        if(max(a.r,a.wr[0])>1000){
            key|=K(a.jump?1:a.half?2:a.high?3:0)<<48;
            key|=K(a.clk>=6)<<52;
            key|=K(!!a.refund)<<54;
            key|=K(clamp((int(a.r)+200)/85,0,47))<<55;
        }
    }
    return key;''')
    if z&16:
        s=c(s,'    return key;',r'''    if(x>=100&&x<245&&y<=176){
        key|=K(clamp((int(a.u)+14400)/907,0,31))<<33;
        if(ph==0&&q==N)key|=K(a.jump+13*!!a.half)<<55;
    }
    return key;''')
    if z&32:
        s=c(s,'    return key;',r'''    if(x<=185&&channel>1120&&y>=150&&day<=56){
        if(ph==1||ph==2)key|=K(a.d>0?1:a.u>0?2:3)<<58;
        else key|=K(clamp((int(a.r)-1080)/65,0,31))<<57;
    }
    return key;''')
    return n,m,s,g
if __name__=='__main__':withVT(sys.argv[1:],tackVT,lightVT)
~~~~~~

<a id="src-tollvt-py"></a>
## tollVT.py

[回到本节](README.md)

~~~~~~python
"""Cross-check the public conditional prices in a fresh suffix DFA."""
from viaduct import *
from brackets import rulesVT
def sequenceVT(credit=90):
    b,parent=foundationVT()
    new=rulesVT(credit,72)
    def bundle(x):
        plan=parent+x
        tab=b.receipt(plan)
        return [tab['result'][0],tab['result'][1],tab['result'][2]]
    book=parent+new
    bank=b.duel(book)
    receipt=bank['proof'];edges=receipt['edges'];s=receipt['states'];t=receipt['term']
    need(82<=credit<=98 and receipt['result']==[748+credit-82,748+credit-82,772],'branch prices')
    need(list(b.check_turn(receipt))==receipt['stats'],'potential')
    # Replay every price change, not merely the shortest word. New
    # terminal amortizations need their two earlier charges unspent.
    parents=collections.defaultdict(list)
    for u,v,w in edges:parents[v].append((u,w))
    reserves=[]
    for i,(u,ids,_)in enumerate(s):
        if u!='8b':continue
        for j,a in ids:
            word,label,value=book[j]
            if label not in ('upperBack','onceBack')or a+1!=len(word)or word[-1]!='9':continue
            f=[w for x,y,w in edges if x==i and s[y][0]=='9']
            need(f==[40+59],'terminal')
            for h,p in parents[i]:
                need(s[h][0]=='8'and p==40+17,'body b untouched')
                for r,k in parents[h]:
                    need(s[r][0]=='7a'and k==41,'body a untouched')
                    reserves.append([r,h,i,k,p,f[0]])
    need(len(reserves)>=2,'both forms')
    rhs=[10**7]*len(s)
    for i,z in t:rhs[i]=0
    for _ in s:
        for i,j,w in edges:rhs[i]=min(rhs[i],rhs[j]+w)
    need(rhs[0]==receipt['result'][0]and max(rhs)<10000000 and
         all(rhs[i]<=w+rhs[j]for i,j,w in edges),'reverse check')
    base=bundle([]);head=[k for k in new if k[1]in ('onceFast','upperFast')]
    first=bundle(head)
    parallel=bundle([k for k in new if k not in head])
    sens={}
    for z in range(0,36):
        # For z>16 this is a hypothetical sensitivity, not a proposed
        # universal price for the direct section.
        sens[str(z)]=bundle(rulesVT(82+z))
        need(sens[str(z)][0]==748+min(24,z),'schedule')
    need(base==[748]*3 and first[0]==parallel[0]==748,'requires two parts')
    omit={}
    for keep,v,h in new:
        r=bundle([k for k in new if k[1]!=v])
        omit[v]=r
        need(r[0]<=receipt['result'][0],'negative')
    # Absolute cross-price check across all previous monitor entries.
    return dict(orders=book,proof=receipt,reverse=rhs,reserves=reserves,old=base,head=first,
                others=parallel,sensitivity=sens,omit=omit,prices=[credit,72])
def invoiceEndVT(d):
    old=basisVT()
    need(old['bill']['lower']==2638 and old['bill']['K9']==748 and old['bill']['firstK']==946,'upstream')
    fee=d['proof']['result'][0]
    g=fee-748
    t=old['bill'].copy()
    i,=[j for j,q in enumerate(old['official'])if q[:2]==['7','9']]
    need(old['official'][i]==['7','9',364,399,35],'middle fascia')
    changed=[a.copy()for a in old['official']]
    changed[i][2]+=g;changed[i][4]-=g
    f9=946+fee
    lower,west=[f9+c for c in t['after9']]
    need([sum(r[i]for r in changed)for i in (2,3,4)]==[lower,2887,2887-lower]
        and (lower,west)==(2638+g,2683+g),'budget')
    t.update(first9=f9,fork=[f9+w for w in t['segment']],mid=t['mid']+g,K9=fee,
         lower=lower,west=west,ms=lower*17,westMs=west*17,gap=2887-lower)
    m=ROOT/'fork1/race_resume/result.json'
    need(sh(m)==old['recorded']and read(m)['paid_game_ticks']==2887 and not t['optimal'],'upper')
    return dict(prior=old['bill'],bill=t,official=changed,recorded=old['recorded'],arms=old['arms'],
                gain=g,joint=old['joint'],gameAdvanced=False)
if __name__=='__main__':
    q=sequenceVT()
    print(q['proof']['stats'],q['reserves'])
    print(q['proof']['result'],[(s,x[0])for s,x in q['omit'].items()if x[0]<756])
    print(invoiceEndVT(q)['bill'])
~~~~~~

<a id="src-verify-viaduct-py"></a>
## verify_viaduct.py

[回到本节](README.md)

~~~~~~python
"""Whole pressure ledger. Default=authenticated replay of the recorded tables.
--job TAG recompiles and recomputes that forward check from scratch.
No simulator, active save, or motion trace is used as a lower bound."""
from viaduct import *
from invoiceVT import *
from logicVT import *
from archesVT import *
from impactVT import *
from verify_slalom import sourcesSL
RATE=89
def sourcesVT():
    old=basisVT()
    chain=sourcesSL()
    need(chain==old['parents'],'earlier seals')
    chain['slalom12']=SLAM
    for tag in 'slalom12 strake6a windlass8 anchor8 derrick7 ramp8 wafer8 keel8 gallery8 capstan aqueduct chute7 iris1'.split():
        x=cert(tag);d=VT.parent/tag
        need(sh(d/'certificate.json')==chain[tag],'ancestor '+tag)
        for k,v in x.get('parents',{}).items():
            if k in chain:need(v==chain[k],'cross '+tag+'/'+k)
            elif k in 'windlass8 anchor8 derrick7 ramp8 wafer8 keel8 gallery8 capstan aqueduct chute7 iris1'.split():chain[k]=v
        for path,v in x['files'].items():need(sh(d/path)==v,'source '+tag+'/'+path)
    for k,t in cert('ramp8')['ledger']['items'].items():
        for sx,j in [('out','report'),('cpp','code')]:
            need(sh(rx.RA/(k+'.'+sx))==t[j],'aperture '+k)
    return chain
def filesVT():
    n=entriesVT()
    target=[p for p in VT.iterdir()if p.suffix in ('.md','.py','.lean','.hpp','.log')]
    target+=list(VTC.iterdir())+[VTQ/(k+'.data')for k,v in n.items()if v[2]]
    target+=list(VTQ.glob('run-*.log'))
    for k in 'arch01 arch02 assay1 assay2 name stencilA cornCamp cornFix edgeW2 upW'.split():target.append(VTQ/(k+'.log'))
    need(len(list(VTC.iterdir()))==3*len(n)+sum(v[2]for v in n.values()),'complete set')
    return {p.relative_to(VT).as_posix():sh(p) for p in sorted(target)}
def regressionVT():
    rows={}
    for a,b,n,cols in [('wayWb','foldW',71,20),('seaA','dockA',66,15)]:
        f,=VTQ.glob('run-'+a+'-*.log')
        s=f.read_text()
        x=yl.stripH(a,s);y=yl.stripH(b,(VTQ/(b+'.data')).read_text())
        need('bad_alloc'in s and len(x)==n<len(y)and
             all(u[:cols]==v[:cols]for u,v in zip(x,y))and
             not any(any(u[18:])for u in x),'rolling repair')
        rows[a]=[b,len(x),len(y),cols]
    for a,b,k in [('reachW','upW','upperW'),('edgeW','edgeW2','edge2W'),('cornA','cornFix','reedA')]:
        f,=VTQ.glob('run-'+a+'-*.log')
        x=f.read_text().splitlines()
        y=(VTQ/(b+'.log')).read_text().splitlines()
        need('index'in x and any(z.startswith(k+' ')and ' Cleared 'in z for z in y),'overflow guard')
        rows[a]=[k,max(int(z.split()[0])for z in x if z and z[0].isdigit())]
    return rows
def scanVT(k,r):
    p=(VTC/(k+'.cpp')).read_text()
    kind,_,val,*_=r['plan'].split('.');price=int(val)
    entry=kind[-1]if kind[0]!='s'else'S'
    lag={'A':0,'W':0,'S':57,'N':26}[entry]
    need(price>=dict(A=RATE,W=RATE,S=98,N=94)[entry] and price-1-lag==r['n'],'sensor price')
    need(f'constexpr int westEnd={price-lag-21};'in p and
        'if(day>=westEnd&&x<220)return;'in p and
        'if(!n||h<threshold[n-1])return;'in p and
        'if(x>=341){early(x,y,q,a);return;}'in p and
        'if(!permitted(x,y,q,a))return;'in p,'criteria '+k)
    need(('const bool target=x>=261'in p)==(kind[0]=='r'),'spring split')
    if kind[0]=='r':need(f'if(day<={price-lag-26}&&target)'in p,'spring probe')
    if entry=='S':need('a.vy(185*YS);a.kick=12;'in p and 'a.wl[i]=HI;'in p,'superbounce')
    if k.startswith('neck'):
        need('key|=K(a.grace)<<57;'in p and 'key|=K(a.refund==12)<<60;'in p and
             'events+=r.terminalCount;'in p and r['first']==RATE,'charge '+k)
    need('if(!support.empty()&&day>=2&&support[stamp('in p and
         'b.prev|=prev;b.a.join(a);'in p and 'tally(parent);exits++;'in p and
         '    if(support.empty()||parent)'in p,'taint OR')
    return [entry,lag,price,price-lag-21]
def layersVT():
    runs={};fees={}
    for k,(p,prev,active) in entriesVT().items():
        r=taskVT(k)
        need((r['plan'],r['prev'],bool(r['mask']))==(p,prev,active),'version '+k)
        need(r['basis']==(runs[prev]['mask']if prev else None),'transfer '+k)
        fees[k]=scanVT(k,r)
        if prev:
            need(fees[prev][0]==fees[k][0] and runs[prev]['n']>=r['n'],'date and initial set')
            need(p[0]=='c'or runs[prev]['plan'][0]==p[0],'weaker obligations')
        runs[k]=r
    need([k for k,q in runs.items()if not q['prev']]==['pond98','wayNb','foldA','foldW'],'four roots')
    need([k for k,q in runs.items()if not q['mask']]==['pond98','earnN'],'closed leaves')
    need(all(runs[k]['stats']['terminal']==0 for k in ['pond98','earnN']),'no terminal')
    need({z['world']for z in runs.values()}=={yl.digestH(rx.ap.bare8().encode())},'map binding')
    charges={k:runs['neck'+k]['first']for k in ['A','W']}
    needs={'S':57+runs['pond98']['n']+1,'N':26+runs['earnN']['n']+1,**charges}
    need(min(needs.values())==RATE and needs['N']==94 and needs['S']==98,'coverage')
    steps=sum(r['stats']['Cleared']for r in runs.values())
    pos=sum(r['stats']['terminal']for r in runs.values())
    need((steps,pos)==(60417173541,611014),'workload')
    return dict(runs=runs,prices=needs,thresholds=fees,checked=steps,alarms=pos)
def verifyVT(mode='read'):
    dst=VT/'certificate.json'
    need(mode!='write' or not dst.exists(),'lock')
    files=filesVT();a=sourcesVT();b=regressionVT()
    c=dict(geometry=dimsVT(),north=roofVT(),wheels=wheelsVT(),impact=checkImpactVT())
    d=sequenceVT(RATE)
    kernel=compileVT(d,False)
    need(len(kernel)==26,'Lean obligations')
    print('gate',d['proof']['result'],'ancestors',len(a),'controls',len(b),flush=True)
    ledger=layersVT()
    pack=dict(**invoiceEndVT(d),parents=a,controls=b,cover=c,monitor=d,layers=ledger,lean=kernel,files=files)
    need(filesVT()==files,'no race')
    print(len(files),ledger['checked'],ledger['prices'],pack['bill']['lower'],pack['bill']['west'],pack['bill']['gap'])
    if mode!='preview':
        yl.keep(dst,pack,mode=='write')
        print(sh(dst))
    return pack
if __name__=='__main__':
    opts=sys.argv[1:]
    if not opts or opts in (['--write'],['--preview']):verifyVT(opts[0][2:]if opts else'read')
    elif opts==['--list']:print(*entriesVT())
    else:
        need(opts[:1]==['--job']and len(opts)>1,'command')
        for k in opts[1:]:taskVT(k,'verify')
~~~~~~

<a id="src-viaduct-py"></a>
## viaduct.py

[回到本节](README.md)

~~~~~~python
"""Unify prices at the last approach to 8b. Offline graph only."""
from pathlib import Path
import sys,json,collections,inspect
VT=Path(__file__).resolve().parent
sys.path.insert(0,str(VT.parent/'slalom12'))
from slalom import *
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'strake6a'))
import starboard as st
VT=Path(__file__).resolve().parent
VTQ=VT/'trial';VTC=VT/'checks'
SLAM='816580caf53ed2e799da442ac72af913d234c731430d52146fc4c96bc5178c54'
def basisVT():
    need(sh(SL/'certificate.json')==SLAM,'slalom')
    return cert('slalom12')
def foundationVT():
    b,_=st.D.arbill.ffare.graphF()
    old=cert('strake6a')['monitor']['dfa']
    plans=[(tuple(t),k,v) for t,k,v in old['rules']]
    need(json.loads(json.dumps(b.duel(plans)['proof']))==old['proof'],'old graph')
    return b,plans
def surveyVT(proof,upto=40,count=17,show=True):
    edges=collections.defaultdict(list);b=[999999]*len(proof['states'])
    for i,j,u in proof['edges']:edges[i].append((j,u))
    for a,q in proof['term']:b[a]=0
    for _ in b:
        for i,j,u in proof['edges']:b[i]=min(b[i],u+b[j])
    def lead(i,c,path):
        if c+b[i]>748+upto:return
        if b[i]==0:yield c,path;return
        for j,u in edges[i]:
            if u and j!=1:yield from lead(j,c+u,path+[(proof['states'][j][0],u-40)])
    rows=sorted(lead(0,0,[]))
    if show:
        print(len(rows),'min',b[0])
        for c,t in rows[:count]:print(c,' '.join(k+':'+str(u)for k,u in t))
    return b[0],rows
if __name__=='__main__':
    m,p=foundationVT()
    print(m.__file__)
    print(inspect.getsource(m.price))
    print(inspect.getsource(m.duel))
~~~~~~
