# watershed6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Watershed.lean](Watershed.lean)

- [bridgeWS.py](#src-bridgews-py)
- [chimneyWS.py](#src-chimneyws-py)
- [cleanWS.py](#src-cleanws-py)
- [contrastWS.py](#src-contrastws-py)
- [Docket.lean](#src-docket-lean)
- [dorsalWS.py](#src-dorsalws-py)
- [exposureWS.py](#src-exposurews-py)
- [lateWS.py](#src-latews-py)
- [logicWS.py](#src-logicws-py)
- [loopsWS.py](#src-loopsws-py)
- [materialWS.py](#src-materialws-py)
- [panWS.py](#src-panws-py)
- [pathWS.py](#src-pathws-py)
- [payoutWS.py](#src-payoutws-py)
- [pitWS.py](#src-pitws-py)
- [Prices.lean](#src-prices-lean)
- [priceWS.py](#src-pricews-py)
- [returnsWS.py](#src-returnsws-py)
- [sharpWS.py](#src-sharpws-py)
- [stockWS.py](#src-stockws-py)
- [surveyWS.py](#src-surveyws-py)
- [temperWS.py](#src-temperws-py)
- [verify_watershed.py](#src-verify-watershed-py)
- [watershed.py](#src-watershed-py)

<a id="src-bridgews-py"></a>
## bridgeWS.py

[回到本节](README.md)

~~~~~~python
"""One calendar spanning opposite necks when they have entered 6c.
Every fee subtraction is made on the 6b origin, never on the chassis."""
from watershed import *
from sharpWS import *
from stockWS import *
import adjSL
def fogWS(names,cut,overrides={},store=WSQ,rates=None):
    data=[];labels=[];partitions=[]
    for i,k in enumerate(catalog):
        key=next(r for r,(q,*_) in relWS.items() if k in q.split())
        if key not in names:continue
        fee=relWS[key][1] if rates is None else rates.get(k,relWS[key][1])
        stop=cut-fee-30
        upper=0
        for a in list(overrides.get(k,[]))+[shippingWS(k)]:
            q=np.fromfile(store/(a+'.stock'),arbor.dtype)
            t=q['t']
            need(np.all(t[:-1]<=t[1:]),'time series')
            r=q[(t<=stop)&(t>upper)]
            if len(r):
                r['t']+=fee
                data.append(r)
                labels.append(np.full(len(r),i,np.uint8))
                partitions.append((k,a,fee,upper+1,min(stop,int(t[-1])),len(r)))
            upper=max(upper,int(t[-1]))
            if upper>=stop:break
        need(upper>=stop,'late day')
    r=np.concatenate(data);l=np.concatenate(labels)
    j=np.argsort(r['t'],kind='stable')
    return r[j],l[j],partitions
def universalWS(rows,cut,depth,opts,until):
    f=int(rows['t'][0])
    n,m,s,g=arbor.costAR(f,cut,until,2023)
    need(until<=176 and f>until,'lease')
    s=arbor.qprice.salaryQ(arbor.qprice.effectQ(s,f,until,1),360,1)
    s=arbor.incisionAR(s,depth)
    s=arbor.qm.redH(s)
    if opts&1:s=protectWS(motionsWS(s))
    s=chan.inject(s,'bool graceNow;','thread_local bool graceNow;')
    return n,m,s,g
def masterWS(rows,cut,depth,opts=3,until=176,how='check',fn=None):
    n,m,s,g=universalWS(rows,cut,depth,opts,until)
    if fn:s=fn(s)
    if how=='map':
        s=tightSL(adjSL.adjSL(s))
        s=interestWS(s,int(rows['t'][0]))
    else:s=tightSL(tileSL(s))
    if opts&2:s=linkWS(s)
    if how=='shot':s=blankWS(s)
    return n,m,s,g,rows.tobytes()
def interestWS(s,first):
    # Distinguish every inlet arc by its own node. This is a *proposal*
    # mechanism. The forward challenge neither splits nor relies on these nodes.
    c=chan.inject
    s=c(s,'void issue();','void issue();thread_local int receipt;')
    s=c(s,'if(day<', 'if(receipt==0&&day<')if s.count('if(day<')==1 else c(s,'if(day<'+str(s.split('if(day<')[-1].split(')')[0])+')firstTab.put','if(receipt==0&&day<'+str(s.split('if(day<')[-1].split(')')[0])+')firstTab.put')
    s=c(s,'        issue();return;', '        if(receipt){issue();}return;')
    s=c(s,f'    for(auto &p:stock[day+{first}-1]){{',f'    for(auto &p:stock[day+{first}-1]){{\n        if(&p!=&stock[day+{first}-1][receipt-1])continue;')
    s=c(s,f'    for(auto &p:stock[day+{first}-1]){{\n        if(&p!=&stock[day+{first}-1][receipt-1])continue;',
        '    for(int once=1;once;--once){auto &p=stock[day+'+str(first)+'-1].at(receipt-1);')
    s=c(s,'    act(*src,firstTab,[](Spot&z){',r'''    {
        auto&v=src->g.at(320).strip.z;
        unsigned n=stock[day+FIRST-1].size();intake.at(day).resize(n);
        for(unsigned j=0;j<n;j++){
            Sky w{};w.either();
            v.push_back({address(6,160,N,w,0),0,int(j+1),w});
        }
    }
    act(*src,firstTab,[](Spot&z){
        receipt=X(z.id)==6?z.score:0;'''.replace('FIRST',str(first)))
    s=c(s,'if(day<=6)key|=K(inlet)<<63;', 'if(day<=6)key|=K(inlet)<<63;')
    s=c(s,'void runReverse(',r'''array<Bytes,210> intake;
void runReverse(''')
    s=c(s,'                auto &o=out[t-1];',r'''                auto&v=(*prev)[320];auto &k=intake.at(t);
                req(v.size()>=k.size(),"length");copy(v.end()-k.size(),v.end(),k.begin());
                auto &o=out[t-1];''')
    s=c(s,'    ofstream f(path,ios::binary);',r'''    ofstream f(path,ios::binary);
    ofstream pay(string(path)+".fee",ios::binary);
    for(int d=1;d<=stopAt;d++)if(!intake[d].empty())pay.write((const char*)intake[d].data(),intake[d].size());
    pay.close();req(pay.good(),"record");''')
    return s
premiumP={'glowA':['prA'],'glowM':['prM'],'glowV':['prV'],'glowAQ':['prQ'],'glowJT':['prJ']}
wideP=dict(premiumP,glowB=['prB'],wiN=['prN'],wiR=['prR'],wiS=['prS'],wiT=['prT'],wiF=['prF'],wiB=['prRB'])
def readyWS(k,cut,field=None,names=wideP):
    a,c,_=fogWS(k,cut,names)
    if field:a=a[np.isin(c,[catalog.index(q)for q in field.split()])]
    a['t']-=relWS[k][1]
    return a
~~~~~~

<a id="src-chimneyws-py"></a>
## chimneyWS.py

[回到本节](README.md)

~~~~~~python
from watershed import *
from cleanWS import *
from pathWS import ribbonWS
def strandWS(s,first,proviso):
    field=s[s.index('struct Invoice'):s.index('void early(')]
    s=between(s,'struct Invoice','void early(','')
    s=chan.inject(s,'void drive(){', '''void issue(){
    for(auto &p:stock
        bank(p.x,1472-p.g,p.q,p.a);
}
void drive(){''')
    s=ribbonWS(s,first)
    s=between(s,'void issue()', 'void drive(){','')
    s=s.replace('if(X(z.id)==6)continue;','').replace('X(z.id)+2320','X(z.id)+2112').replace('1472-Y(z.id)','1408-Y(z.id)')
    s=chan.inject(s,'if(z.prior!=~0u){','if(day&&z.prior!=~0u){')
    s=chan.inject(s,'void early(int x,int y,int q,Sky a){',field+'void early(int x,int y,int q,Sky a){\n    if('+proviso+')terminal();')
    return s
def spotWS(k,v,q,proviso,fn=None,tag=None,level=1):
    key=cert('arbor6')['runs']['cases'][k]['extra']['T']
    def change(s):
        s=premiumWS(s,level)
        if fn:s=fn(s)
        return strandWS(s,key,proviso)
    launchWS(tag or q,k,v,change)
if __name__=='__main__':
    for v in sys.argv[1:]:
        k,cut,tag,velocity=v.split(':')
        spotWS(k,int(cut),tag,'a.r>='+velocity+'*XS&&y<=58&&q==N')
~~~~~~

<a id="src-cleanws-py"></a>
## cleanWS.py

[回到本节](README.md)

~~~~~~python
"""Price the supplier at the source, not the result of the sale."""
from watershed import *
from sharpWS import *
from stockWS import *
def premiumWS(s,level=1):
    c=chan.inject
    s=motionsWS(s)
    s=c(s,'b.refund&&b.refund!=12','b.refund&&(day<=1||b.refund!=12)')
    s=c(s,'    return key;',r'''    key|=K(a.grace)<<59;
    if(max(int(a.wr[0]),int(a.r))>=935||a.u>=10440||a.kick) {
        key|=K(!!a.kick)<<55;
        key|=K(!!a.jump+2*!!a.half)<<36;
        key|=K(!!a.attack)<<48;
        if(LEVEL>=1){
            key|=K(min(31,max(0,max(int(a.r),int(a.wr[0]))-935)/130+1))<<42;
            key|=K(a.clk>=11?2:a.clk>=6?1:0)<<38;
        }
        if(LEVEL>=2)key|=K(a.leg+2*a.i1)<<54;
        if(LEVEL>=3)key|=K(a.kick?a.kick:a.jump)<<49;
    }
    return key;'''.replace('LEVEL',str(level)))
    # Keep vertical speed and horizontal speed together on the receipt.
    s=c(s,'    if(0>0){\n        key|=K(a.clk)','    if(1>0){\n        key|=K(a.clk)')
    return s
def gateWS(s,extra):
    if extra&1:
        s=s.replace('a.fresh(30000);a.grace=5;','a.fresh(30000);a.grace=0;')
    if extra&2:
        s=s.replace('a.wr[i]=a.wl[i]=30000','a.wr[i]=a.wl[i]=0')
    if extra&4:
        s=s.replace('a.fresh(30000);','a.fresh(500*XS);')
    if extra&8:
        s=s.replace('a.refund=12;a.attack=a.extra=a.i2=18;a.hop=1;', 'a.refund=11;a.extra=a.i2=18;a.attack=0;a.hop=1;')
    if extra&16:
        s=s.replace('a.clk=12;a.jump=a.half=11;a.high=14;a.kick=14;','a.clk=12;a.jump=a.half=11;a.high=12;a.kick=9;')
        s=s.replace('a.u=241*YS','a.u=180*YS').replace('int hot=240*YS','int hot=180*YS')
    return s
def goWS(cmd):
    tag,k,end,level,extra=cmd.split(':')
    a,z=launchWS(tag,k,int(end),lambda s:gateWS(premiumWS(s,int(level)),int(extra)))
    print(tag,[(j,int(i.sum()))for j in [1324,1340,1350,1360]if (i:=(a['g']>=j)&(a['r']>=300*6)).any()],flush=True)
if __name__=='__main__':
    for p in sys.argv[1:]:goWS(p)
def premiumSafeWS(s,level=1):
    s=premiumWS(s,level)
    if 'day+a.high' in s:
        c=chan.inject
        # In warm 6b, bit 59 is already the hot WB expiry partition.
        # Never overlap a required key. Bits 40/41 and 47 unused in m=67.
        s=c(s,'    key|=K(a.grace)<<59;',r'''    req(mode==67,"meter");
    key|=K(a.grace&3)<<40;key|=K(a.grace>3)<<47;''')
        s=c(s,'                b.prev|=prev;',r'''                req(a.grace==b.a.grace&&(a.refund==12)==(b.a.refund==12),"fresh");
                auto cls=[](Sky v){return ((v.jump&&day+v.jump<=15)?1:0)+
                       ((v.half&&day+v.half<=15)?2:0)+((v.high&&day+v.high<=18)?4:0);};
                req(cls(a)==cls(b.a),"lease");
                b.prev|=prev;''')
    return s
~~~~~~

<a id="src-contrastws-py"></a>
## contrastWS.py

[回到本节](README.md)

~~~~~~python
"""Experimental question: do the new aperture predicates change the verdict?
Same delivery day and same downstream kernel, except the offer under test."""
from watershed import *
from materialWS import *
def settingWS(test):
    # Do not edit the witness, its keys, or any delivery.
    groups={'freshM':'M','wholeM':'M','minusN':'vNarrow','minusB':'vSoon'}
    tag=groups[test];cut=276
    plan=[]
    if test=='freshM':
        # The upgraded physics but the old free age 14.
        a=panelWS('glowM',cut-29-30,'prM',None,WSC,plan)
        (n,m,s,g,h),first=issueSharpWS('M',cut,2,3,rows=a)
    else:
        base=276 if test=='wholeM' else 277
        (n,m,s,g,h),first,cut,plan=entryWS(tag,WSC,base)
    return (n,m,blankWS(s),g,h),first,cut
def dataWS(test,how='read'):
    prog,first,cut=settingWS(test)
    n,m,s,g,h=prog;name='co'+test
    need(n+first+1==cut,'test price')
    if how=='new':z=maskWS(name,prog)
    else:
        z=(WSQ/(name+'.drive')).read_text()
        if how=='rerun':need(z==maskWS(name,prog,copy=False,threads=9),'replay')
    t=yl.stripH(test,z)
    rows=[tuple(map(int,line.split()[1:]))for line in z.splitlines() if line.startswith('F ')]
    need(len(rows)==n and len(t)==n and all(p==i for i,(p,*_) in enumerate(rows,1)),'per-read')
    a=[p+first for p,k,_ in rows if k]
    return dict(first=first,cut=cut,fired=min(a,default=None),pending=rows[-1][1],
      ops=rows[-1][2],source=yl.digestH(s.encode()),file=yl.digestH(z.encode()),input=yl.digestH(h))
if __name__=='__main__':
    for k in sys.argv[2:]:
        d=dataWS(k,sys.argv[1]);print(k,d['fired'],d['pending'],flush=True)
~~~~~~

<a id="src-docket-lean"></a>
## Docket.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 50000000
set_option maxRecDepth 12288
namespace Watershed

-- Ordinary DP replacement is not unconditional equality. We use only
-- the covering direction, and may use a different proof on the tail.
theorem invoice {A B : Type} (done : A → Nat → Prop) (offer : B → Nat → Prop)
    (fee : A → Nat) (price : B → Nat) (cover : A → B)
    (origin : ∀ s, price (cover s) ≤ fee s)
    (forward : ∀ s n, done s n → offer (cover s) n)
    (k : Nat) (proof : ∀ b n, offer b n → k ≤ price b + n) :
    ∀ s n, done s n → k ≤ fee s + n := by
  intro s n q
  have a := origin s
  have d := proof _ _ (forward s n q)
  omega

-- A real state can be in multiple reachable boxes; retaining at least
-- one cover suffices through any finite sequence of transitions.
inductive Run {A : Type} (step : A → A → Prop) : Nat → A → A → Prop where
  | stay (a : A) : Run step 0 a a
  | next {n : Nat} {a b c : A} : Run step n a b → step b c → Run step (n+1) a c

theorem inductCover {A B : Type} {step : A → A → Prop}
    (layer : Nat → B → Prop) (covered : B → A → Prop)
    (continues : ∀ n b x y, layer n b → covered b x → step x y →
       ∃ c, layer (n+1) c ∧ covered c y)
    (n : Nat) (x y : A) (start : ∃ c, layer 0 c ∧ covered c x)
    (r : Run step n x y) : ∃ c, layer n c ∧ covered c y := by
  induction r with
  | stay => exact start
  | next _ s ih =>
    obtain ⟨b,h,g⟩ := ih start
    exact continues _ b _ _ h g s

theorem feeSwitch {u f p k b a : Nat} (inside : u+b ≤ f)
    (longer : a ≤ b) (early : u+b ≤ k → p ≤ u+b)
    (late : k < u+b → p ≤ u+a) : p ≤ f := by
  by_cases z : u+b ≤ k
  · have := early z; omega
  · have := late (by omega); omega

theorem cutoff {y k b : Nat} (late : k < y+30 → 29 ≤ b)
    (early : y+30 ≤ k → k ≤ y+b) : k ≤ y+b := by
  by_cases t : y+30 ≤ k
  · exact early t
  · have := late (by omega)
    omega

theorem mixed {u d : Nat} (bill : d=0 ∨ d=2) :
    u+136+d ≤ 180 ∨ 178 < u+136 := by omega

-- Reach estimates use integer height potential, not physical real speed.
theorem eastFast {j h n : Nat}
    (few : j ≤ 9) (top : h ≤ 1203000) (need : 1243000 ≤ h + 4001*j + 999*n) :
    4 ≤ n := by omega

theorem noAnother {h a b : Nat} (top : h ≤ 1203000)
    (zero : a+b ≤ 8) (need : 1243000 ≤ h + 5000*a + 4001*b) : b=0 ∧ a=8 := by omega

theorem k4 {h a b : Nat} (top : h ≤ 1198000)
    (few : a+b ≤ 9) (need : 1243000 ≤ h + 5000*a + 4001*b) : b=0 ∧ a=9 := by omega

theorem afterPower {x f p : Nat} (start : x ≤ 206) (slots : f ≤ 3)
    (ex : p ≤ x+41*f) : p ≤ 350 := by omega

theorem pocketMixed {n a b : Nat} (used : 1264000 ≤ n)
    (meter : n ≤ 1208000+2001+8*5000+4769+4302+4001 ∨
             n ≤ 1215000+7*5000+4769+4302+4001 ∨
             n ≤ a+4001*b)
    (t : a ≤ 1215000) (l : b ≤ 12) : False := by omega
theorem afterOld {age r : Nat} (paid : 10+age ≥ 13)
    (left : age+r ≤ 14) : r ≤ 11 := by omega
theorem ordinary {n : Nat} (m : n+10 ≥ 13) (endAt : n ≤ 11) : 11-n ≤ 8 := by omega
theorem finalEcho {n : Nat} (m : n ≥ 10) (short : n ≤ 11) : 11-n ≤ 1 := by omega
theorem tower (x k : Nat) (lip : x ≥ 2164) (charged : k ≥ 2) :
    x+5*k>2172 := by omega
theorem western (x k : Nat) (n : x ≤ 2024) (e : k ≤ 16) :
    x + 7*k + 25 < 2164 := by omega

def Cases (t : Nat) : Prop :=
  (280 ≤ t) ∨ (279 ≤ t) ∨ (276 ≤ t) ∨
  (193+233 ≤ t+150) ∨ (188+235 ≤ t+136) ∨
  (188+236 ≤ t+147) ∨ (200+223 ≤ t+147)
theorem direct (t c : Nat) (account : Cases t) (cam : c ≥ 80) :
    356 ≤ t+c := by unfold Cases at account; omega

theorem coldTurn {d q e : Nat} (entry : d ≥ 106) (next : q ≥ 1)
    (fresh : e ≥ 8+219-135 ∨ e ≥ 220-119 ∨ e ≥ 19+223-150 ∨ e ≥ 19+223-147) :
    356 ≤ d+q+e+157 := by omega
theorem shortWest {p t k : Nat} (a : p ≥ 151)
    (bands : (p ≥ 177 ∧ t ≥ 1 ∧ k ≥ 21) ∨ (t ≥ 27 ∧ k ≥ 21) ∨
      (p ≥ 169 ∧ t ≥ 9 ∧ k ≥ 21) ∨ (t ≥ 19 ∧ k ≥ 29)) :
    356 ≤ p+t+k+157 := by omega
theorem reserve {n : Nat} (already : 260 ≤ n) : 356 ≤ n+26+70 := by omega

abbrev Edge := Nat × Nat × Nat
inductive Travel (es : List Edge) : Nat → Nat → Prop where
  | root : Travel es 0 0
  | buy {i j c f n : Nat} : Travel es i f → (i,j,c) ∈ es → f+c ≤ n → Travel es j n
def Prices (p : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (p e.2.1 ≤ p e.1 + e.2.2)
theorem paid {es : List Edge} (p : Nat → Nat) (z : p 0 = 0)
    (k : Prices p es = true) {i f : Nat} (walk : Travel es i f) : p i ≤ f := by
  induction walk with
  | root => exact Nat.le_of_eq z
  | @buy i j c a n _ h y ih =>
    have b : p j ≤ p i + c := of_decide_eq_true (List.all_eq_true.mp k (i,j,c) h)
    omega

-- car day, speed allowance, minimum j, earliest total date
def mornings : List (Nat × Nat × Nat × Nat) := [(9, 5, 19, 165), (10, 13, 19, 166), (11, 21, 18, 166), (12, 28, 18, 167), (13, 36, 17, 167), (14, 44, 16, 167), (15, 51, 15, 167), (16, 59, 14, 167), (17, 66, 14, 168), (18, 73, 13, 168)]

def good (x : Nat × Nat × Nat × Nat) : Bool :=
  let (_,v,j,t) := x
  decide (165≤t ∧ 13≤j ∧ v+105≤190 ∧ v+160≤235 ∧
          ((167≤t) ∨ (v+160≤190 ∧ j≥17)))
theorem early : mornings.all good = true := by decide +kernel
theorem oldFee {d v j t : Nat} (ticket : (d,v,j,t) ∈ mornings) :
  165 ≤ t ∧ 13 ≤ j ∧ (167≤t ∨ v+160≤190 ∧ 17≤j) := by
  have h := List.all_eq_true.mp early _ ticket
  simp [good] at h
  omega
abbrev Rate := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
def test (x : Rate) : Bool :=
  let (t,_,j,_,_,_,bare,_,gross) := x
  decide (bare < 1243000 ∧ (t=168 → gross < 1243000) ∧
          (j≤5 → gross < 1243000) ∧ (6≤j ∧ j≤9 → gross ≤ 1203000+5000*j))
def high : List Rate := [
  (168, 19, 12, 4069, 3, 1169, 1217828, 1192, 1240828),
  (168, 20, 11, 4269, 3, 1170, 1216959, 1192, 1238959),
  (168, 21, 10, 4502, 3, 1172, 1217020, 1192, 1237020),
  (168, 22, 9, 4702, 3, 1173, 1215318, 1192, 1234318),
  (168, 23, 8, 4902, 3, 1175, 1214216, 1192, 1231216),
  (168, 24, 7, 5000, 4, 1177, 1212000, 1193, 1228000),
  (168, 25, 6, 5000, 4, 1179, 1209000, 1193, 1223000),
  (168, 26, 5, 5000, 4, 1181, 1206000, 1193, 1218000),
  (168, 27, 4, 5000, 4, 1183, 1203000, 1193, 1213000),
  (168, 28, 3, 5000, 4, 1185, 1200000, 1193, 1208000),
  (168, 29, 2, 5000, 4, 1187, 1197000, 1193, 1203000),
  (168, 30, 1, 5000, 4, 1189, 1194000, 1193, 1198000),
  (169, 19, 13, 4069, 3, 1169, 1221897, 1195, 1247897),
  (169, 20, 12, 4269, 3, 1170, 1221228, 1195, 1246228),
  (169, 21, 11, 4502, 3, 1172, 1221522, 1195, 1244522),
  (169, 22, 10, 4702, 3, 1173, 1220020, 1195, 1242020),
  (169, 23, 9, 4902, 3, 1175, 1219118, 1195, 1239118),
  (169, 24, 8, 5000, 4, 1177, 1217000, 1196, 1236000),
  (169, 25, 7, 5000, 4, 1179, 1214000, 1196, 1231000),
  (169, 26, 6, 5000, 4, 1181, 1211000, 1196, 1226000),
  (169, 27, 5, 5000, 4, 1183, 1208000, 1196, 1221000),
  (169, 28, 4, 5000, 4, 1185, 1205000, 1196, 1216000),
  (169, 29, 3, 5000, 4, 1187, 1202000, 1196, 1211000),
  (169, 30, 2, 5000, 4, 1189, 1199000, 1196, 1206000),
  (169, 31, 1, 5000, 5, 1192, 1197000, 1197, 1202000),
  (170, 19, 14, 4069, 3, 1169, 1225966, 1197, 1253966),
  (170, 20, 13, 4269, 3, 1170, 1225497, 1197, 1252497),
  (170, 21, 12, 4502, 3, 1172, 1226024, 1197, 1251024),
  (170, 22, 11, 4702, 3, 1173, 1224722, 1197, 1248722),
  (170, 23, 10, 4902, 3, 1175, 1224020, 1197, 1246020),
  (170, 24, 9, 5000, 4, 1177, 1222000, 1198, 1243000),
  (170, 25, 8, 5000, 4, 1179, 1219000, 1198, 1238000),
  (170, 26, 7, 5000, 4, 1181, 1216000, 1198, 1233000),
  (170, 27, 6, 5000, 4, 1183, 1213000, 1198, 1228000),
  (170, 28, 5, 5000, 4, 1185, 1210000, 1198, 1223000),
  (170, 29, 4, 5000, 4, 1187, 1207000, 1198, 1218000),
  (170, 30, 3, 5000, 4, 1189, 1204000, 1198, 1213000),
  (170, 31, 2, 5000, 5, 1192, 1202000, 1199, 1209000),
  (170, 32, 1, 5000, 5, 1194, 1199000, 1199, 1204000),
  (171, 19, 15, 4069, 3, 1169, 1230035, 1200, 1261035),
  (171, 20, 14, 4269, 3, 1170, 1229766, 1200, 1259766),
  (171, 21, 13, 4502, 3, 1172, 1230526, 1200, 1258526),
  (171, 22, 12, 4702, 3, 1173, 1229424, 1200, 1256424),
  (171, 23, 11, 4902, 3, 1175, 1228922, 1200, 1253922),
  (171, 24, 10, 5000, 4, 1177, 1227000, 1201, 1251000),
  (171, 25, 9, 5000, 4, 1179, 1224000, 1201, 1246000),
  (171, 26, 8, 5000, 4, 1181, 1221000, 1201, 1241000),
  (171, 27, 7, 5000, 4, 1183, 1218000, 1201, 1236000),
  (171, 28, 6, 5000, 4, 1185, 1215000, 1201, 1231000),
  (171, 29, 5, 5000, 4, 1187, 1212000, 1201, 1226000),
  (171, 30, 4, 5000, 4, 1189, 1209000, 1201, 1221000),
  (171, 31, 3, 5000, 5, 1192, 1207000, 1202, 1217000),
  (171, 32, 2, 5000, 5, 1194, 1204000, 1202, 1212000),
  (171, 33, 1, 5000, 5, 1197, 1202000, 1202, 1207000),
  (172, 19, 16, 4069, 3, 1169, 1234104, 1202, 1267104),
  (172, 20, 15, 4269, 3, 1170, 1234035, 1202, 1266035),
  (172, 21, 14, 4502, 3, 1172, 1235028, 1202, 1265028),
  (172, 22, 13, 4702, 3, 1173, 1234126, 1202, 1263126),
  (172, 23, 12, 4902, 3, 1175, 1233824, 1202, 1260824),
  (172, 24, 11, 5000, 4, 1177, 1232000, 1203, 1258000),
  (172, 25, 10, 5000, 4, 1179, 1229000, 1203, 1253000),
  (172, 26, 9, 5000, 4, 1181, 1226000, 1203, 1248000),
  (172, 27, 8, 5000, 4, 1183, 1223000, 1203, 1243000),
  (172, 28, 7, 5000, 4, 1185, 1220000, 1203, 1238000),
  (172, 29, 6, 5000, 4, 1187, 1217000, 1203, 1233000),
  (172, 30, 5, 5000, 4, 1189, 1214000, 1203, 1228000),
  (172, 31, 4, 5000, 5, 1192, 1212000, 1204, 1224000),
  (172, 32, 3, 5000, 5, 1194, 1209000, 1204, 1219000),
  (172, 33, 2, 5000, 5, 1197, 1207000, 1204, 1214000),
  (172, 34, 1, 5000, 5, 1199, 1204000, 1204, 1209000)]

theorem higher : high.all test = true := by decide +kernel
theorem overdue {t d j r l h a e b : Nat} (ticket : (t,d,j,r,l,h,a,e,b) ∈ high)
    (reach : b≥1243000) : a < 1243000 ∧ t≠168 ∧ 6≤j ∧
    (j≤9 → b ≤ 1203000+5000*j) := by
  have g := List.all_eq_true.mp higher _ ticket
  simp [test] at g
  omega
def detours : List Nat := [360, 376, 358, 367, 356, 359, 360, 356, 356, 356, 356, 356, 356, 356, 365, 359, 356, 356, 382, 382, 356, 356, 360, 359, 357]

theorem toother : (detours.all fun p => decide (356≤p)) = true := by decide +kernel
theorem otherFee {p : Nat} (h : p ∈ detours) : 356≤p :=
  of_decide_eq_true (List.all_eq_true.mp toother _ h)
def values : List Nat := [0, 226, 301, 396, 344, 263, 342, 342, 420, 379, 342, 437, 526, 379, 385, 414, 416, 300, 379, 379, 410, 390, 431, 480, 374, 337, 411, 416, 416, 416, 453, 379, 478, 426, 567, 587, 655, 590, 629, 420, 446, 455, 519, 540, 460, 472, 564, 504, 608, 489, 608, 647, 628, 670, 684, 670, 775, 643, 631, 631, 670, 576, 496, 606, 560, 581, 601, 669, 604, 548, 651, 737, 647, 730, 647, 685, 688, 725, 692, 672, 711, 705, 667, 601, 622, 642, 779, 645, 677, 700, 699, 706]
def toll (k : Nat) : Nat := values.getD k 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 301),
  (0, 3, 396),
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
  (36, 56, 120),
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

theorem fixed : Prices toll routes = true := by decide +kernel
theorem normal {t : Nat} (h : Travel routes 56 t) : 775 ≤ t :=
  paid toll (by rfl) fixed h
theorem others {t : Nat} (h : Travel routes 86 t) : 779 ≤ t :=
  paid toll (by rfl) fixed h
theorem bridge {v t : Nat} (h : Travel routes v t) (j : v=56 ∨ v=86) :
    775 ≤ t := by
  rcases j with rfl|rfl
  · exact normal h
  · have := others h
    omega
theorem chapter (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i=56 ∨ i=86) (east : b ≥ 944) :
    2665 ≤ k+a+b := by
  have := bridge walk last
  omega
theorem westBound (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i=56 ∨ i=86) (west : b ≥ 989) :
    2710 ≤ k+a+b := by
  have := bridge walk last
  omega
theorem clock : 2665*17=45305 ∧ 2710*17=46070 ∧
    2887*17=49079 ∧ 2887-2665=222 := by decide
~~~~~~

<a id="src-dorsalws-py"></a>
## dorsalWS.py

[回到本节](README.md)

~~~~~~python
"""Sensitivity to simultaneous crossing impulse, charge, and vertical loan."""
from watershed import *
from cleanWS import *
def sunWS(s,h,v=0,r=0,last=0,opts=0):
    c=chan.inject
    if h:
        s=s.replace('a.IGNORE','')
        # All heat-carrying ordinary keys N at the West cut.
        s=c(s,'        a.u=235*YS;a.d=240*YS;',f'''        a.u=235*YS;a.d=240*YS;
        if({last}>0)a.kick={last};
        if({h}&&{v}<5000){{
            a.r={v}*XS;
            for(int i=0;i<4;++i)if(x<60||{r})a.wr[i]={v}*XS;
        }}
        if({opts}&1)a.grace=a.mark=a.attack=0;''')
        if opts&2:s=c(s,'        a.mark=1;\n        offer(x,y,N,a);','        a.mark=0;\n        offer(x,y,N,a);')
        if opts&4:s=c(s,'        a.u=235*YS;a.d=240*YS;','        a.u=235*YS;a.d=240*YS;\n        if(y==98)continue;')
    return s
def sunGoWS(cmd):
    tag,k,n,v,r,count,opt=cmd.split(':')
    launchWS(tag,k,int(n),lambda s:sunWS(premiumWS(s,1),1,int(v),int(r),int(count),int(opt)))
if __name__=='__main__':
    for arg in sys.argv[1:]:sunGoWS(arg)
~~~~~~

<a id="src-exposurews-py"></a>
## exposureWS.py

[回到本节](README.md)

~~~~~~python
"""Independent scalar and geometric checks at the dated cuts.
See ASCENT / POCKET for the structural implications from actual actions."""
from watershed import *
import arheight as ah
import arheats as he
from temperWS import earlyWS
from fractions import Fraction as Fr
from math import ceil
def refWS():
    z=cert('arbor6')
    need(st.calendarSK()==cert('strake6a')['clock'],'rider assumptions')
    w=ah.qf.cc.bill_gate6()['arms']
    rail=cert('flume')['tower']['rails']
    lo,hi=rail['samples']
    need(len(lo)==len(hi)==31 and (hi[-1],lo[-1])==(48,48),'motion')
    need(len(w)==21 and all(v==d+109 for d,v,*_ in w),'V day')
    need(he.timersAR()['counts']==[6,9,10,12,15,18,30] and 138+8+29+30>203,'ages')
    return w,lo,hi
def westWS():
    w,lo,hi=refWS()
    dt=Fr(4473933,2**28)
    need(900*dt-15>Fr(1,65536)+Fr(1,1000000) and 290-8*15==170,'eight subtractions')
    # Max H (in units of 1/1000) by active m, v>170 at D, or remainder>0.
    z=ah.lateAR(1215000+9*5000,16,[4001]*16,False)
    b=ah.lateAR(1235000,16,[4001]*16,False)
    need(z[10]<1307000 and z[11]<1310000 and b[-1]<1307000 and 235*100-5*1499<170*100,'last ordinary')
    # The current hot variable jump cannot recover after any F (timer <=11).
    # Old Q at or before the last direct V contact, followed by F.
    ref=[]
    for nf in range(1,3):
        for p in range(1,22): # charge age at the first post-d read
            h=1215000
            for age in range(p,22):
                free=5000 if age<=15 else 4769 if age==16 else 4302 if age==17 else 4001
                rise=0 if age==nf else 4001 if nf<age<=nf+11 else free
                h=ah.gifts(h,True)+rise
                need(h<1307000,'too close after F')
            ref.append([nf,p,h])
    need(171*1201**2<350*10**6 and 241*1201**2<350*10**6
         and 29000-8*1499<=17100 and ah.lateAR(1190000,21,[5000]*21,True)[-1]<1307000,'no new H')
    # Geometry needed when moving east with credit >350; the sides of
    # the lower high passage are independent of pose.
    def at(x,y,b):return ah.qf.atW(x,y,b)
    pieces=[]
    for h in (6,11):
        for y in range(1159,1261):
            for x in range(2012,2104):
                if not at(x,y,h):continue
                need(at(x+5,y,h) and at(x,y-1,h),'western wall')
        # Between 2109 and 2155 no placement at this height, up to 1287.
        need(all(not at(x,y,h)for x in range(2109,2156)for y in range(1259,1288)),'middle column')
        need(all(not at(x,y,h)for x in range(2165,2173)for y in range(1267,1296)),'tooth')
        need(all(not at(x,y,h)for x in range(2173,2197)for y in range(1267,1328)),'back')
        need(all(at(x,y,h)for x in range(2164,2173)for y in range(1296,1312)),'corridor')
        need(all(not at(x,y,h) for x in range(2148,2164) for y in range(1307,1328)),'roof')
        need(all(at(x,y,h)==(x>=2164 or y<=1312-h+0) for x in range(2156,2165)for y in range(1260,1307)),'slot')
        land=[]
        for y in range(1159,1261):
            for x in range(2104,2213):
                if at(x,y,h)and not at(x,y-1,h):land.append((x,y))
        need(all(y in (1160,1192)and x>=2109 for x,y in land),'low floors')
        steps=set()
        for x in range(2104,2213):
            for y in range(1159,1261):
                if not at(x,y,h):continue
                for dy in (1,-1):
                    if not at(x,y+dy,h):
                        for u in range(1,6):
                            if at(x-u,y+dy,h):
                                steps.add(x-u)
                                break
        need(steps<={2108,2124,2164,2172,2196} and min(steps)>2103,'nudge')
        pieces.append([h,len(land),sorted(steps)])
    # Four activities of wall carry cannot clear 1288 from a ceiling of
    # 1260, not even with the plate. No horizontal gifts on a hot flight.
    need(ah.lateAR(1260000,5,[4001]*5,False)[-1]<1288000,'retention')
    need(ah.lateAR(1288000,4,[4001]*4,False)[-1]<1307000 and
         1299999+4001<1307000,'at least five / two')
    dt=Fr(4473933,2**28)
    need(350*dt>5 and 2*350*dt>9 and 5*350*dt>18 and 2104+5>2108,'corridor run')
    need(2210-9*6-5*5>2123 and ceil(325*dt)==6,'active pointer')
    need(1193000+5*5000<1235000 and 1158000+32000+9*5000<=1235000,'floor')
    # No large east deposit is created by steering, by a refund or by
    # the one hidden downward multiplier after crossing to X<=2103.
    need(241*1201/1000+41<350 and 325<350 and 192-10<188,'reset')
    nudges=set()
    for h in (6,11):
        for y in range(1159,1307):
            for x in range(2012,2164):
                if at(x,y,h)and not at(x,y+1,h):
                    c=next((x+i for i in range(1,6)if at(x+i,y+1,h)),None)
                    if c:nudges.add(c)
    need(nudges=={2020,2028,2124,2156,2164}and 2024+7*16+5*5<2164 and
         ceil(367*dt)<=7 and 1215+7*5<1254,'short wall or recent clamp')
    return dict(after=z,before=b,extensions=ref,walls=pieces,east=sorted(nudges))
def earlyAgeWS():
    a=earlyWS()
    need([r[0] for r in a]==list(range(9,19))and min(r[5]for r in a)==165 and
       min(r[4]for r in a)==13 and all((r[2]+160<=190 and r[4]>=17)or r[5]>=167 for r in a),
       'cold allowance')
    need(11-(13-10)==8 and 14-(13-10)==11 and 14-(17-10)<=8,'retained')
    return a
def eastWS():
    w,lo,hi=refWS()
    age=cert('arcade6')['movement']['lift']
    a=he.earlyStep();b=he.earlyHop()
    # No westbound H assumptions after day 187. Prior absolute 205,4 bounds
    # and geometry through the last check needed before Quarry's broad case.
    need(203+223-147>=276 and 204<138+67,'rider')
    # At most 13 reads from a final direct interaction to an old echo.
    # For a visit to 1264 with echo alive, n>=10, so no new heat.
    need(1215+9*5<1264 and 1208000+2001+12*4001<1264000 and
         1215000+12*4001<1264000,'forced Q')
    # If the only quick rise came from a Q issued *before* P, the
    # last pre-existing hot lease is already at age >=7 at P.
    rates=[5000]*8+[4769,4302,4001,4001]
    need(2*max(0,290000-16*14990)-240000<4769*60 and
         2*max(0,290000-17*14990)-240000<4302*60,'decay')
    limits=[1208000+2001+sum(rates[:11]),1215000+sum(rates[1:11])]
    need(max(limits)<1264000 and 12+6>=18 and 1+6==7 and 1+12>12,'no late F')
    dt=Fr(4473933,2**28)
    need(ceil(206*dt)==4 and 2228+3*(4+2)<=2246 and 2246<2256,'exit width')
    gap=[]
    # Check actual nudges; merely counting such a nudge as a main sweep
    # would be too strong near the right edge of the 1264 shelf.
    for h in (6,11):
        for x in range(2228,2256):
            for y in range(1228,1276):
                if not ah.qf.atW(x,y,h):continue
                for dy in (1,-1):
                    if not ah.qf.atW(x,y+dy,h):
                        for a0 in range(1,6 if dy==1 else 5):
                            if ah.qf.atW(x+a0,y+dy,h):gap.append((h,x,y,dy,a0));break
    need(not gap,'no east nudge')
    # Profiles of the early paid B/T buyers.
    def lag(d):
        return max(hi[i]-lo[max(0,i-2)]for i in range(min(d-8,30)+1))
    calendar=[]
    for T in range(168,173):
        for d in range(19,1+T-137):
            if T-137-d<1:continue
            j=T-137-d
            vmax=age[d-1]['rate'][0] if d<=29 else 5000
            if d<=29:need(max(age[d-1]['rate'][:j])<=vmax,'phase cap')
            # No echo contributing after last direct V, respectively
            # final echo at least k=1 player step before D.
            by=1161+hi[min(d-8,30)]
            end=1161+hi[T-146]+lag(d)
            jcap=by*1000+j*vmax
            ged=end*1000+j*vmax
            need(jcap<1243000,'no no-echo')
            if T==168:need(ged<1243000,'sufficient cooling on day 168')
            if j<=5:need(ged<1243000,'too little ascent')
            if 6<=j<=9:
                # P+12 is at least k=1 before today's D. Exclude k>=5.
                need(end<=1203 and 1167+hi[T-145-5]+5*j<1243,'time slack')
            calendar.append([T,d,j,vmax,lag(d),by,jcap,end,ged])
    need(1167+hi[27]==1208 and 1208000+8*4001<1243000 and
         1158+32+9*5<1243 and b['ceil'][1]<1243000 and b['top']*1000+2001+7*5000+5*4001<1243000,'H during actual P')
    need(1203000+3*5000+6*4001<1243000 and 1203000+8*5000==1243000 and
         1167+hi[23]+8*5+4.001<1243 and 206+41*3<350,'after Q')
    return dict(tall=limits,early=calendar,gap=gap,prior=[a,b,he.heightQ()])
def weatherWS():
    return dict(west=westWS(),mid=earlyAgeWS(),east=eastWS())
~~~~~~

<a id="src-latews-py"></a>
## lateWS.py

[回到本节](README.md)

~~~~~~python
"""Forward incidences for V-day >=19. The lease bits are mandatory."""
from watershed import *
from cleanWS import *
import pitWS
def guardedWS(s,k,arm):
    # Common version of the safe emitter. In cold residual cases
    # only the dedicated old jump field can encode warmth; new jumps cold.
    c=chan.inject
    if arm=='fresh':return premiumSafeWS(s)
    if arm=='low':s=pitWS.fireWS(s,0,3)
    elif arm=='high':s=pitWS.bareWS(s,2246,206,1,1)
    else:raise ValueError(arm)
    # Uniformly drop all date-dependent ext (no new heating).
    s=c(s,'    key|=K(a.grace)<<59;',r'''    req(mode==67,"meter");
    key|=K(a.grace&3)<<40;key|=K(a.grace>3)<<47;''')
    need('inline int oldLift(){return day<=0?heat:0;}' in s,'no fresh loans')
    a=next(r.strip()for r in s.splitlines()if 'int ext='in r)
    s=c(s,a,'int ext=0;')
    s=c(s,'                b.prev|=prev;',r'''                req(a.grace==b.a.grace&&(a.refund==12)==(b.a.refund==12),"fresh");
                b.prev|=prev;''')
    return s
def qloadWS(q):
    if q[0]=='f':return 'wi'+q[1],176,'fresh'
    elif q[0]=='p':return 'wi'+q[1],178,'high'
    elif q[0]=='l':return 'wi'+q[1],174,'low'
    raise KeyError(q)
if __name__=='__main__':
    for q in sys.argv[1:]:
        k,n,a=qloadWS(q)
        launchWS(q,k,n,lambda s:guardedWS(s,k,a))
~~~~~~

<a id="src-logicws-py"></a>
## logicWS.py

[回到本节](README.md)

~~~~~~python
from watershed import *
from priceWS import *
def concreteWS():
    s=(WS/'Prices.lean').read_text()
    day=earlyAgeWS()
    s+='\n-- car day, speed allowance, minimum j, earliest total date\n'
    s+='def mornings : List (Nat × Nat × Nat × Nat) := '+str([(d,y,m,t)for d,_,y,__,m,t,*_ in day])+'\n'
    s+='''
def good (x : Nat × Nat × Nat × Nat) : Bool :=
  let (_,v,j,t) := x
  decide (165≤t ∧ 13≤j ∧ v+105≤190 ∧ v+160≤235 ∧
          ((167≤t) ∨ (v+160≤190 ∧ j≥17)))
theorem early : mornings.all good = true := by decide +kernel
theorem oldFee {d v j t : Nat} (ticket : (d,v,j,t) ∈ mornings) :
  165 ≤ t ∧ 13 ≤ j ∧ (167≤t ∨ v+160≤190 ∧ 17≤j) := by
  have h := List.all_eq_true.mp early _ ticket
  simp [good] at h
  omega
abbrev Rate := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
def test (x : Rate) : Bool :=
  let (t,_,j,_,_,_,bare,_,gross) := x
  decide (bare < 1243000 ∧ (t=168 → gross < 1243000) ∧
          (j≤5 → gross < 1243000) ∧ (6≤j ∧ j≤9 → gross ≤ 1203000+5000*j))
'''
    table=eastWS()['early']
    s+='def high : List Rate := [\n  '+',\n  '.join(str(tuple(z))for z in table)+']\n'
    s+='''
theorem higher : high.all test = true := by decide +kernel
theorem overdue {t d j r l h a e b : Nat} (ticket : (t,d,j,r,l,h,a,e,b) ∈ high)
    (reach : b≥1243000) : a < 1243000 ∧ t≠168 ∧ 6≤j ∧
    (j≤9 → b ≤ 1203000+5000*j) := by
  have g := List.all_eq_true.mp higher _ ticket
  simp [test] at g
  omega
'''
    a=bypassWS()
    s+='def detours : List Nat := '+str(sum(list(a['prices'].values()),[]))+'\n'
    s+='''
theorem toother : (detours.all fun p => decide (356≤p)) = true := by decide +kernel
theorem otherFee {p : Nat} (h : p ∈ detours) : 356≤p :=
  of_decide_eq_true (List.all_eq_true.mp toother _ h)
'''
    k=ledgerWS()['monitor']['proof']
    s+='def values : List Nat := '+str(k['pay'])+'\n'
    s+='def toll (k : Nat) : Nat := values.getD k 0\n'
    s+='def routes : List Edge := [\n  '+',\n  '.join(str(tuple(x))for x in k['edges'])+']\n'
    s+='''
theorem fixed : Prices toll routes = true := by decide +kernel
theorem normal {t : Nat} (h : Travel routes 56 t) : 775 ≤ t :=
  paid toll (by rfl) fixed h
theorem others {t : Nat} (h : Travel routes 86 t) : 779 ≤ t :=
  paid toll (by rfl) fixed h
theorem bridge {v t : Nat} (h : Travel routes v t) (j : v=56 ∨ v=86) :
    775 ≤ t := by
  rcases j with rfl|rfl
  · exact normal h
  · have := others h
    omega
theorem chapter (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i=56 ∨ i=86) (east : b ≥ 944) :
    2665 ≤ k+a+b := by
  have := bridge walk last
  omega
theorem westBound (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i=56 ∨ i=86) (west : b ≥ 989) :
    2710 ≤ k+a+b := by
  have := bridge walk last
  omega
theorem clock : 2665*17=45305 ∧ 2710*17=46070 ∧
    2887*17=49079 ∧ 2887-2665=222 := by decide
'''
    return s
def kernelWS(mode):
    src=concreteWS();write=mode!='read'
    def work(p):
        f=p/'Docket.lean'
        if write:
            need(not f.exists()and not (p/'Watershed.lean').exists(),'frozen')
            f.write_bytes(src.encode())
        need(f.read_bytes()==src.encode(),'proof state')
        return chan.panes.proofs(write,p,'Docket.lean','Watershed')
    if mode=='probe':
        with tempfile.TemporaryDirectory(dir=WSQ)as temp:
            home=Path(temp)
            try:return work(home)
            finally:
                for a in home.glob('lean-*.log'):(WSQ/a.name).write_bytes(a.read_bytes())
    return work(WS)
if __name__=='__main__':print(len(kernelWS(sys.argv[1])))
~~~~~~

<a id="src-loopsws-py"></a>
## loopsWS.py

[回到本节](README.md)

~~~~~~python
"""Short returns replace the specific direct-date claim, never the topological cut."""
from watershed import *
from stockWS import *
from sharpWS import *
def loopSunWS(s,b=0):
    c=chan.inject
    h='for(int x=edge?100:52;x<=(edge?116:60);x++)'
    if b==1:
        # warmed only by one floor spring, no upward lift
        s=c(s,'if(2&&2!=edge+1)continue;','if(1&&1!=edge+1)continue;')
        s=c(s,'int hot=240*YS;','int hot=186*YS;')
        s=c(s,'a.u=241*YS;','a.u=186*YS;')
    if b==2:
        # right upper station
        s=between(s,'void launch(){','#ifndef PROFILE',r'''void launch(){
        Sky a{};a.fresh(240*XS);a.vy(0);a.freeX();a.freeY();
        a.either();a.clk=12;a.charged=1;a.grace=5;
        src->put(address(208,104,N,a,0),a,0);
}
''')
    return s
def restartWS(cut=70,spread=1):
    # One representative, standing stationary in 6c.
    k='A'
    c=chan.inject
    a=np.zeros(1,arbor.dtype)
    for name,v in dict(t=140,x=16,g=1304,r=spread*6,l=spread*6,
                       ax=3600,bx=3600,ay=3600,by=3600,clk=12,grace=5,charged=1,
                       leg=1,i1=1).items():
        a[name][0]=v
    h=cut+140
    def build(s,f):return c(s,'req(!p.a.grace,"no grace across the door");','req(p.a.grace==5,"restart");')
    return issueSharpWS('A',h+32,2,3,build,a)
if __name__=='__main__':
    if 'first'in sys.argv:
        launchWS('echoA','glowM',154,lambda s:loopSunWS(s,1))
        launchWS('homeB','glowA',151,lambda s:loopSunWS(s,2))
    if 'second'in sys.argv:
        a=np.fromfile(WSQ/'homeB.stock',arbor.dtype)
        progressWS('resetB','A',135+46+32,2,3,rows=a)
    if 'third'in sys.argv:
        (n,m,s,g,h),f=restartWS(70,240)
        z=maskWS('resetC',(n,m,blankWS(s),g,h))
        infoWS('resetC',f,z)
~~~~~~

<a id="src-materialws-py"></a>
## materialWS.py

[回到本节](README.md)

~~~~~~python
"""Source-to-consumer replay. Inputs borne by trial/ are redundant, not dependencies."""
from watershed import *
from payoutWS import *
from lateWS import *
dockets=list(NAMES)+['east','station']
def recipesWS():
    simple={'prA':('glowA',184),'prB':('glowB',180),'prM':('glowM',190),'shJ':('glowJT',188)}
    procedures={shippingWS(k):(k,227,None)for k in catalog}
    procedures.update({name:(k,n,premiumWS) for name,(k,n)in simple.items()})
    procedures['shQ']=('glowAQ',187,lambda s:sunWS(premiumWS(s),1,350,0,1,0))
    procedures['shV']=('glowV',187,lambda s:sunWS(premiumWS(s),1,350,0,0,0))
    for k,(_,__,count,delta) in mist.items():
        name=('mist'if k=='x'else'cool')+k.upper()
        procedures[name]=('glowM',180-delta,lambda s,k=k:temperedWS(s,k))
    for n in 'fN fF fB fT lB lT pR pS'.split():
        k,end,arm=qloadWS(n)
        procedures[n]=(k,end,lambda s,k=k,a=arm:guardedWS(s,k,a))
    procedures['echoA']=('glowM',154,lambda s:loopSunWS(s,1))
    procedures['homeB']=('glowA',151,lambda s:loopSunWS(s,2))
    return procedures
def recordWS(p,fname,data,how):
    f=p/fname
    if how=='mount':
        need(not f.exists(),'protected: '+fname)
        f.write_bytes(data)
    need(f.read_bytes()==data,'content: '+fname)
def setWS(name,x,how,compress=False):
    if compress:x=gzip.compress(x,compresslevel=3,mtime=0)
    recordWS(WSC,name+('.gz'if compress else''),x,how)
def statWS(nm,k,rule,ledger,stock,prior,depth):
    n,m,s,g=rule
    z=ledger.decode()
    table=yl.stripH(nm,z);end=z.splitlines()[-2:]
    need(len(z.splitlines())==n+2 and len(table)==n and m==67 and
         re.fullmatch('Cleared [0-9]+ red 0 tainted 0 support 0 terminal 0',end[-1])and
         re.fullmatch('Invoice [0-9]+ [0-9]+',end[0]),'stock verification '+nm)
    a,b=map(int,end[0].split()[1:])
    need(a>=b>0 and b*64==len(stock),'ledger count')
    u=np.frombuffer(stock,arbor.dtype)
    h0=cert('arbor6')['runs']['cases'][k]['extra']['T']
    need(np.all(u['t'][1:]>=u['t'][:-1])and h0<u['t'][0] and u['t'][-1]==h0+n,'prefix')
    # Every delivery, including duplicates, must be accounted for.
    if depth:
        need(depth==227-h0 and n==depth,'annual')
        before=getWS(k)
        t=yl.stripH(k,(arbor.AC/(k+'.out')).read_text())
        need(t==table[:len(t)],'dated overlap')
        need(bytesWS(before)==bytesWS(u[u['t']<=prior]),'delivered overlap')
    return dict(n=n,m=m,T=h0,last=h0+n,condition=k,code=yl.digestH(s.encode()),
      world=yl.digestH(g.encode()),items=b,issued=a,stock=yl.digestH(stock),log=yl.digestH(ledger),
      first=int(u['t'][0]),qmax=int(u['x'].max()),rmax=int(u['r'].max()),verification=end[1],
      origin=sh(arbor.AC/(k+'.cpp')),matchedThrough=prior if depth else None)
def bytesWS(a):
    return np.sort(a.view('V64')).tobytes()
def sourceWS(nm,how='read'):
    k,end,fn=recipesWS()[nm]
    n,m,s,g,prior=extensionWS(k,end)
    if fn:s=fn(s)
    setWS(nm+'.cc',s.encode(),how)
    for t in ['supply','stock']:
        f=nm+'.'+t
        if how=='mount':setWS(f,(WSQ/f).read_bytes(),how,t=='stock')
    z=(WSC/(nm+'.supply')).read_bytes()
    v=fixedWS(nm+'.stock',WSC)
    if how=='rerun':
        a,o=launchWS('again'+nm,k,end,fn,th=9,save=False)
        need(z==o.encode() and bytesWS(np.frombuffer(v,arbor.dtype))==bytesWS(a),'source repro '+nm)
    return statWS(nm,k,(n,m,s,g),z,v,prior,n if fn is None else 0)
def physicsWS(tag,how='read'):
    name='proof'+tag
    if how=='mount':setWS(name+'.drive',(WSQ/(name+'.drive')).read_bytes(),how)
    result=chargeWS(tag,folder=WSC,how='read',stock=WSC)
    (n,m,s,g,h),_,_,_=entryWS(tag,WSC)
    setWS(name+'.cc',s.encode(),how)
    if how=='rerun':
        line=maskWS(name,(n,m,s,g,h),threads=9,copy=False)
        need(line.encode()==(WSC/(name+'.drive')).read_bytes(),'terminal accounting')
    return result
def materialWS(how):
    p=recipesWS()
    out={}
    for j,k in enumerate(p):
        if j%5==0:print(k,j,len(p),flush=True)
        out[k]=sourceWS(k,how)
    r={}
    for k in dockets:
        print('delivery',k,flush=True)
        r[k]=physicsWS(k,how)
    return dict(sources=out,doors=r)
if __name__=='__main__':
    if sys.argv[1]=='job':
        for v in sys.argv[2:]:
            r=(physicsWS if v in dockets else sourceWS)(v,'rerun')
            print('reproduced',v,r['n'])
    else:
        v=materialWS(sys.argv[1])
        print(len(v['sources']),len(v['doors']))
~~~~~~

<a id="src-panws-py"></a>
## panWS.py

[回到本节](README.md)

~~~~~~python
"""Proof proposals and true challenges over the integral calendar."""
from watershed import *
from bridgeWS import *
import subprocess
def stageWS(tag,prog,prior=None,support=None,get=False,th=10,
            lim=483,mem=14800000000,folder=WSQ,save=True):
    n,m,s,g,h=prog
    t=time.perf_counter()
    output=folder/(tag+'.drive')
    need(not output.exists() or not save,'replay '+tag)
    def attach(d,data,name):
        if data is None:return '-'
        if type(data)==bytes:p=data
        else:p=(folder/(data+'.bin')).read_bytes()
        f=d/name;f.write_bytes(p);return f
    with tempfile.TemporaryDirectory(dir=WSQ) as tmp:
        d=Path(tmp);f=d/'city';(d/'city.arm').write_bytes(h);f.write_bytes(g.encode())
        a=attach(d,support,'challenged')
        b=attach(d,prior,'parent')
        k=d/'next'
        try:
            exe=chan.hall.compile(d,s,(*TFLAGS,'-DLANES='+str(th)))
            z=wp.wsl('/usr/bin/prlimit',f'--as={mem}','--','/usr/bin/env','MALLOC_ARENA_MAX=6',exe,f,str(n),str(m),'0',a,b,k,timeout=lim)
        except (subprocess.SubprocessError,TimeoutError)as err:
            msg=repr(err)+'\n'+str(getattr(err,'stderr',''))+'\n'+str(getattr(err,'stdout',''))
            v=WSQ/f'err-{tag}-{time.time_ns()}.log'
            v.write_bytes(msg.encode());print(v.name,msg[-250:],flush=True);raise
        result={}
        if get:
            for r,ext in [('next','.bin'),('next.fee','.fee')]:
                if (d/r).exists():
                    result[ext]=(d/r).read_bytes()
                    if save:(folder/(tag+ext)).write_bytes(result[ext])
        if save:output.write_bytes(z.encode())
    print(tag,round(time.perf_counter()-t,2),z.splitlines()[-1],flush=True)
    return z,result
def summaryWS(tag,rows,labels,z,resp):
    f=resp['.fee']
    need(len(f)==len(rows)and not set(f)-{1,0},'fees')
    mask=np.frombuffer(f,np.uint8)>0
    v=[n for n,*_ in yl.pagesH(resp['.bin'])]
    print('calendar',tag,len(f),mask.sum(),sum(v),max(v),flush=True)
    for i in np.unique(labels):
        a=rows[mask&(labels==i)]
        if not len(a):continue
        g=a['g']
        print(catalog[i],len(a),min(a['t']),max(a['t']),min(g),max(g),np.bincount(a['q']).tolist(),flush=True)
def panoramaWS(tag,k,cut,depth,opts,how,prior=None,fn=None,names=premiumP,rows0=None,th=10):
    from pathlib import Path
    if rows0 is None:rows,labels,_=fogWS(k,cut,names)
    else:rows,labels=rows0
    prog=masterWS(rows,cut,depth,opts,176,how,fn)
    z,r=stageWS(tag,prog,prior,get=how=='map',th=th)
    if how=='shot':infoWS(tag,int(rows[0]['t']),z)
    if how=='map':summaryWS(tag,rows,labels,z,r)
if __name__=='__main__':
    for v in sys.argv[1:]:
        tag,k,cut,tier,opt,how,*rest=v.split(':')
        panoramaWS(tag,k,int(cut),int(tier),int(opt),how,*rest)
~~~~~~

<a id="src-pathws-py"></a>
## pathWS.py

[回到本节](README.md)

~~~~~~python
"""Diagnostic only. Recover arbitrary parent ancestry of abstract alarm.
It need not be a trajectory, or even locally consistent across a box."""
from watershed import *
from sharpWS import *
def ribbonWS(s,first):
    c=chan.inject
    s=between(s,'void terminal(){','void early(',r'''struct Z {
        unsigned id,prior;
        int16_t r,l,u,d,w;
        uint8_t clk,grace,jump,kick,high,attack,refund,post;
        Z(K i,Sky a,unsigned p):id(i),prior(p),r(a.r),l(a.l),u(a.u),d(a.d),w(a.wr[0]),clk(a.clk),grace(a.grace),
           jump(a.jump),kick(a.kick),high(a.high),attack(a.attack),refund(a.refund),post(a.leg*2+a.i1){}
};
vector<vector<Z>> old[210];
void showBack(int day,Z z){
    cout<<"Z "<<day+FIRST<<" "<<X(z.id)+2320<<" "<<1472-Y(z.id)<<" "<<phase(z.id)<<" "<<(z.id>>21&1)
        <<" "<<int(z.clk)<<" "<<int(z.jump)<<" "<<int(z.high)<<" "<<int(z.kick)<<" "<<int(z.grace)
        <<" "<<int(z.attack)<<" "<<int(z.refund)<<" "<<int(z.post)<<" "<<z.r<<" "<<-z.l
        <<" "<<z.u<<" "<<-z.d<<" "<<z.w<<endl;
    if(z.prior!=~0u){auto &k=old[day-1].at(z.prior>>23).at(z.prior&8388607);showBack(day-1,k);}
}
void pushOld(){
    auto &a=old[day-1];a.resize(BN);
    #pragma omp parallel for num_threads(LANES) schedule(dynamic,1)
    for(int i=0;i<BN;i++){
        auto&v=a[i];auto&w=src->g[i].strip.z;v.reserve(w.size());
        for(auto&z:w){
           if(X(z.id)==6)continue;
           req(v.size()<8388607,"parent size");
           unsigned p=(i<<23)+v.size();
           v.emplace_back(z.id,z.a,z.prev);z.prev=p;
        }
    }
}
void terminal(){
    exits++;
    #pragma omp critical(trail)
    {
        static int bought=0;
        if(++bought<=5){cout<<"ALARM "<<day+FIRST<<" "<<bought<<endl;
          showBack(day-1,old[day-1].at(parent>>23).at(parent&8388607));}
    }
}
'''.replace('FIRST',str(first)))
    s=c(s,'void issue(){\n    for(auto &p:stock','void issue(){\n    auto &rec=old[day-1][0];for(auto &p:stock')
    s=c(s,'bank(p.x,1472-p.g,p.q,p.a);',r'''parent=rec.size();req(rec.size()<8388607,"item");
        rec.emplace_back(address(p.x,1472-p.g,p.q,p.a,0),p.a,~0u);
        bank(p.x,1472-p.g,p.q,p.a);''')
    s=c(s,'    req(red<=1,"indicator");','    red=0;')
    s=c(s,'b.prev|=prev;b.a.join(a);',r'''int value=a.r+a.wr[0]/2+a.ay/10+a.u/10;
                if(value>b.score){b.prev=prev;b.score=value;}
                b.a.join(a);''')
    s=c(s,'        drive();','        pushOld();drive();')
    return s
if __name__=='__main__':
    for cmd in sys.argv[1:]:
        tag,k,n,t,ops=cmd.split(':')
        (n,m,s,g,h),f=issueSharpWS(k,int(n),int(t),int(ops))
        z=maskWS(tag,(n,m,ribbonWS(s,f),g,h))
        print(next((k for k in z.splitlines()if k.startswith('ALARM')),'none'))
~~~~~~

<a id="src-payoutws-py"></a>
## payoutWS.py

[回到本节](README.md)

~~~~~~python
"""Individual 6c challenges, after defining chronological scopes in 6b.
Labels are independent of any path shadow, and recomputed at read time."""
from watershed import *
from stockWS import *
from sharpWS import *
from temperWS import *
from dorsalWS import sunWS
from lateWS import guardedWS,qloadWS
from loopsWS import loopSunWS,restartWS
import re,gzip
NAMES={
    'A':('glowA',32,'prA'),
    'B':('glowB',32,'prB'),
    'U':('glowV glowAQ glowJT',31,'shV shQ shJ'),
    'M':('glowM',29,'tempered'),
    'vPocket':('wiR wiS',28,'pR pS'),
    'vNarrow':('wiN wiF',28,'fN fF'),
    'vSoon':('wiB wiT',29,'lB lT'),
    'vFree':('wiB wiT',33,'fB fT'),
}
outGrade={'A':280,'B':280,'U':279,'M':280,'vPocket':280,'vNarrow':276,'vSoon':276,'vFree':276}
def fixedWS(file,folder=WSQ):
    if folder==WSQ:return (folder/file).read_bytes()
    f=folder/(file+'.gz')
    return gzip.decompress(f.read_bytes())
def issueFileWS(file,folder=WSQ):
    v=fixedWS(file+'.stock',folder)
    a=np.frombuffer(v,arbor.dtype)
    need(len(a)and np.all(a['t'][1:]>=a['t'][:-1]),'order')
    return a
def panelWS(keys,stop,origins,gauge,store,plan):
    v=[]
    for k,root in zip(keys.split(),origins.split(),strict=True):
        delta=0
        for tier in [root,shippingWS(k)]:
            a=issueFileWS(tier,store)
            load=a[(a['t']>delta)&(a['t']<=stop)]
            dx=min(int(a['t'][-1]),stop)
            need(dx>=delta,'monotone')
            plan.append([k,tier,delta+1,dx,len(load)])
            v.append(load);delta=dx
            if dx==stop:break
        need(delta==stop,'support horizon')
    a=np.concatenate(v)
    return a[np.argsort(a['t'],kind='stable')]
def mixedWS(cut,store,plan):
    parts=[]
    for tier,fee in [('coolL',0),('coolH',2),('mistX',2)]:
        a=issueFileWS(tier,store).copy()
        need(a['t'][-1]==180-fee,'span')
        plan.append([tier,0,180-fee,fee,len(a)])
        a['t']+=fee
        parts.append(a)
    # The unrestricted repeated suffix has the OLD clock; start
    # at 179, not at 181. The two complementary issues overlap.
    rest=panelWS('glowM',cut-29-30,'prM',None,store,plan)
    parts.append(rest[rest['t']>178])
    z=np.concatenate(parts)
    return z[np.argsort(z['t'],kind='stable')]
def entryWS(tag,store=WSQ,override=None):
    plan=[]
    if tag in NAMES:
        keys,payment,files=NAMES[tag]
        cap=override if override is not None else outGrade[tag]
        key='R' if tag.startswith('v') else tag
        target=cap-payment+relWS[key][1]
        if tag=='M':v=mixedWS(cap,store,plan)
        else:v=panelWS(keys,cap-payment-30,files,payment,store,plan)
        ans,first=issueSharpWS(key,target,2,3,rows=v)
        first+=payment-relWS[key][1]
        need(first+ans[0]+1==cap,'calendar')
        return ans,first,cap,plan
    if tag=='station':
        ans,f=restartWS(70,240)
        return ans,0,70,plan
    if tag=='east':
        a=issueFileWS('homeB',store)
        ans,f=issueSharpWS('A',213,2,3,rows=a)
        return ans,f-167,46,plan
    raise KeyError(tag)
def chargeWS(tag,name=None,folder=WSQ,how='new',override=None,stock=WSQ):
    if name is None:name='proof'+tag
    (n,m,s,g,h),first,cut,plan=entryWS(tag,stock,override)
    need(first+n+1==cut and 'failed clearance' in s and 'issue()'in s,'full input')
    if how=='new':
        z=maskWS(name,(n,m,s,g,h))
    else:z=(folder/(name+'.drive')).read_text()
    last=z.splitlines()[-1]
    t=yl.stripH(tag,z)
    need(re.fullmatch('Cleared [0-9]+ red 0 tainted 0 support 0 terminal 0',last)and len(t)==n
         and [v[0]for v in t]==list(range(1,n+1)),'discharge')
    return dict(n=n,m=m,first=first,cut=cut,code=yl.digestH(s.encode()),grid=yl.digestH(g.encode()),
        source=yl.digestH(h),items=len(h)//64,plan=plan,report=yl.digestH(z.encode()),last=last)
if __name__=='__main__':
    for a in sys.argv[1:]:chargeWS(a)
~~~~~~

<a id="src-pitws-py"></a>
## pitWS.py

[回到本节](README.md)

~~~~~~python
"""The late V pocket: forward challenges for a narrower intervention."""
from watershed import *
from cleanWS import *
from bridgeWS import *
def thinWS(s,maxx=2249,speed=0,heat=0,mode=0):
    c=chan.inject
    if 'for(int x=100;x<=155;x++)'in s:
        s=c(s,'for(int x=100;x<=155;x++)',f'for(int x=100;x<={maxx-2112};x++)')
    if speed:
        s=c(s,'    src->put(address(x,y,q,a,0),a,0);',f'''    a.r=cl(a.r,{speed}*XS);a.l=cl(a.l,{speed}*XS);
    for(int i=0;i<4;++i){{a.wr[i]=cl(a.wr[i],{speed}*XS);a.wl[i]=cl(a.wl[i],{speed}*XS);}}
    src->put(address(x,y,q,a,0),a,0);''')
    if heat:
        s=s.replace('int hot=290*YS;',f'int hot={heat}*YS;').replace('a.u=290*YS;',f'a.u={heat}*YS;')
    if mode&1:
        s=s.replace('day<=2?', 'day<=0?').replace('day<=2+', 'day<=0+').replace('day+count<=2+', 'day+count<=0+')
    if mode&2:s=s.replace('a.grace=5;\n        for(int i=0;i<4;i++)a.wr[i]', 'a.grace=0;\n        for(int i=0;i<4;i++)a.wr[i]')
    if mode&4:s=s.replace('a.attack=a.extra=a.i2=18;', 'a.attack=0;a.extra=a.i2=18;')
    return s
def shaftWS(s,*a):
    return thinWS(premiumWS(s,1),*a)
def tryWS(cmd):
    tag,key,last,*numbers=cmd.split(':')
    return launchWS(tag,key,int(last),lambda s:shaftWS(s,*map(int,numbers)))
if __name__=='__main__':
    for cmd in sys.argv[1:]:tryWS(cmd)
def bareWS(s,width=2246,cap=206,left=0,debug=0):
    s=shaftWS(s,width,cap,0,1)
    s=between(s,'        a.mark=0;\n        offer(x,y,N,a);','\n    }\n}\n}\n}',r'''        a.attack=a.extra=a.i2=0;
        for(int b=0;b<=MARK;b++) {
            a.mark=b;offer(x,y,N,a);offer(x,y,C,a);
        }'''.replace('MARK',str(int(debug>0))))
    if not left:s=s.replace('a.grace=5;\n        for(int i=0;i<4;i++)a.wr', 'a.grace=0;\n        for(int i=0;i<4;i++)a.wr')
    return s
def dryWS(tag,k,end=178,width=2246,cap=206,left=1,debug=0):
    return launchWS(tag,k,end,lambda s:bareWS(s,width,cap,left,debug))
def fireWS(s,allow=0,kind=0,cap=0):
    s=thinWS(premiumWS(s,1),speed=cap)
    for a in ['day<=4?', 'day<=4+extra', 'day+count<=4+']:
        s=chan.inject(s,a,a.replace('4',str(allow)))
    if kind&1:
        s=s.replace('a.kick=14;', 'a.kick=11;')
    if kind&2:
        # Use the genuine low-pocket case instead of the middle wildcard.
        s=chan.inject(s,'for(int y=154;y<=165;y++){','for(int y=161;y<=165;y++){')
    if kind&4:
        s=s.replace('a.grace=5;\n        for(int i=0;i<4;i++)a.wr','a.grace=0;\n        for(int i=0;i<4;i++)a.wr')
    return s
def forceWS(tag,k,allow=0,kind=0,cap=0,end=174):
    return launchWS(tag,k,end,lambda s:fireWS(s,allow,kind,cap))
~~~~~~

<a id="src-prices-lean"></a>
## Prices.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 50000000
set_option maxRecDepth 12288
namespace Watershed

-- Ordinary DP replacement is not unconditional equality. We use only
-- the covering direction, and may use a different proof on the tail.
theorem invoice {A B : Type} (done : A → Nat → Prop) (offer : B → Nat → Prop)
    (fee : A → Nat) (price : B → Nat) (cover : A → B)
    (origin : ∀ s, price (cover s) ≤ fee s)
    (forward : ∀ s n, done s n → offer (cover s) n)
    (k : Nat) (proof : ∀ b n, offer b n → k ≤ price b + n) :
    ∀ s n, done s n → k ≤ fee s + n := by
  intro s n q
  have a := origin s
  have d := proof _ _ (forward s n q)
  omega

-- A real state can be in multiple reachable boxes; retaining at least
-- one cover suffices through any finite sequence of transitions.
inductive Run {A : Type} (step : A → A → Prop) : Nat → A → A → Prop where
  | stay (a : A) : Run step 0 a a
  | next {n : Nat} {a b c : A} : Run step n a b → step b c → Run step (n+1) a c

theorem inductCover {A B : Type} {step : A → A → Prop}
    (layer : Nat → B → Prop) (covered : B → A → Prop)
    (continues : ∀ n b x y, layer n b → covered b x → step x y →
       ∃ c, layer (n+1) c ∧ covered c y)
    (n : Nat) (x y : A) (start : ∃ c, layer 0 c ∧ covered c x)
    (r : Run step n x y) : ∃ c, layer n c ∧ covered c y := by
  induction r with
  | stay => exact start
  | next _ s ih =>
    obtain ⟨b,h,g⟩ := ih start
    exact continues _ b _ _ h g s

theorem feeSwitch {u f p k b a : Nat} (inside : u+b ≤ f)
    (longer : a ≤ b) (early : u+b ≤ k → p ≤ u+b)
    (late : k < u+b → p ≤ u+a) : p ≤ f := by
  by_cases z : u+b ≤ k
  · have := early z; omega
  · have := late (by omega); omega

theorem cutoff {y k b : Nat} (late : k < y+30 → 29 ≤ b)
    (early : y+30 ≤ k → k ≤ y+b) : k ≤ y+b := by
  by_cases t : y+30 ≤ k
  · exact early t
  · have := late (by omega)
    omega

theorem mixed {u d : Nat} (bill : d=0 ∨ d=2) :
    u+136+d ≤ 180 ∨ 178 < u+136 := by omega

-- Reach estimates use integer height potential, not physical real speed.
theorem eastFast {j h n : Nat}
    (few : j ≤ 9) (top : h ≤ 1203000) (need : 1243000 ≤ h + 4001*j + 999*n) :
    4 ≤ n := by omega

theorem noAnother {h a b : Nat} (top : h ≤ 1203000)
    (zero : a+b ≤ 8) (need : 1243000 ≤ h + 5000*a + 4001*b) : b=0 ∧ a=8 := by omega

theorem k4 {h a b : Nat} (top : h ≤ 1198000)
    (few : a+b ≤ 9) (need : 1243000 ≤ h + 5000*a + 4001*b) : b=0 ∧ a=9 := by omega

theorem afterPower {x f p : Nat} (start : x ≤ 206) (slots : f ≤ 3)
    (ex : p ≤ x+41*f) : p ≤ 350 := by omega

theorem pocketMixed {n a b : Nat} (used : 1264000 ≤ n)
    (meter : n ≤ 1208000+2001+8*5000+4769+4302+4001 ∨
             n ≤ 1215000+7*5000+4769+4302+4001 ∨
             n ≤ a+4001*b)
    (t : a ≤ 1215000) (l : b ≤ 12) : False := by omega
theorem afterOld {age r : Nat} (paid : 10+age ≥ 13)
    (left : age+r ≤ 14) : r ≤ 11 := by omega
theorem ordinary {n : Nat} (m : n+10 ≥ 13) (endAt : n ≤ 11) : 11-n ≤ 8 := by omega
theorem finalEcho {n : Nat} (m : n ≥ 10) (short : n ≤ 11) : 11-n ≤ 1 := by omega
theorem tower (x k : Nat) (lip : x ≥ 2164) (charged : k ≥ 2) :
    x+5*k>2172 := by omega
theorem western (x k : Nat) (n : x ≤ 2024) (e : k ≤ 16) :
    x + 7*k + 25 < 2164 := by omega

def Cases (t : Nat) : Prop :=
  (280 ≤ t) ∨ (279 ≤ t) ∨ (276 ≤ t) ∨
  (193+233 ≤ t+150) ∨ (188+235 ≤ t+136) ∨
  (188+236 ≤ t+147) ∨ (200+223 ≤ t+147)
theorem direct (t c : Nat) (account : Cases t) (cam : c ≥ 80) :
    356 ≤ t+c := by unfold Cases at account; omega

theorem coldTurn {d q e : Nat} (entry : d ≥ 106) (next : q ≥ 1)
    (fresh : e ≥ 8+219-135 ∨ e ≥ 220-119 ∨ e ≥ 19+223-150 ∨ e ≥ 19+223-147) :
    356 ≤ d+q+e+157 := by omega
theorem shortWest {p t k : Nat} (a : p ≥ 151)
    (bands : (p ≥ 177 ∧ t ≥ 1 ∧ k ≥ 21) ∨ (t ≥ 27 ∧ k ≥ 21) ∨
      (p ≥ 169 ∧ t ≥ 9 ∧ k ≥ 21) ∨ (t ≥ 19 ∧ k ≥ 29)) :
    356 ≤ p+t+k+157 := by omega
theorem reserve {n : Nat} (already : 260 ≤ n) : 356 ≤ n+26+70 := by omega

abbrev Edge := Nat × Nat × Nat
inductive Travel (es : List Edge) : Nat → Nat → Prop where
  | root : Travel es 0 0
  | buy {i j c f n : Nat} : Travel es i f → (i,j,c) ∈ es → f+c ≤ n → Travel es j n
def Prices (p : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (p e.2.1 ≤ p e.1 + e.2.2)
theorem paid {es : List Edge} (p : Nat → Nat) (z : p 0 = 0)
    (k : Prices p es = true) {i f : Nat} (walk : Travel es i f) : p i ≤ f := by
  induction walk with
  | root => exact Nat.le_of_eq z
  | @buy i j c a n _ h y ih =>
    have b : p j ≤ p i + c := of_decide_eq_true (List.all_eq_true.mp k (i,j,c) h)
    omega
~~~~~~

<a id="src-pricews-py"></a>
## priceWS.py

[回到本节](README.md)

~~~~~~python
"""Project all first passages through the same door monitor used by Gondola."""
from watershed import *
from returnsWS import *
def ledgerWS():
    base=priorWS()
    b,_=foundationVT()
    old=base['monitor']['proof']
    plans=[(tuple(t),k,v) for t,k,v in base['monitor']['orders']]
    need(plans[0]==(('@','7'),'upper',344) and json.loads(json.dumps(b.receipt(plans)))==old,'DFA replay')
    def trial(n,w=0,r=0):
        v=[(t,k,c+[n,w,r,0][min(i,3)])for i,(t,k,c)in enumerate(plans)]
        return v,b.receipt(v)
    fresh,q=trial(12)
    need(json.loads(json.dumps(q['states']))==old['states']and q['term']==old['term'],'partition')
    delta=[[a,z]for a,z in zip(old['edges'],q['edges'],strict=True)if a!=z]
    need(delta==[[[0,3,384],[0,3,396]]],'one entry')
    need(q['term']==[[56,4],[86,-1]]and list(b.check_turn(q))==q['stats'],'potential')
    gesture=[]
    for gain in range(36):
        v=[trial(12+gain,w,r)[1]['result'][0] for w,r in ((0,0),(gain,0),(gain,gain))]
        need(v==[min(779,775+gain),min(781,775+gain),775+gain],'propagation')
        gesture.append([gain,*v])
    bill=base['bill'].copy()
    labels=[u.copy()for u in base['official']]
    i,=[i for i,v in enumerate(labels) if v[:2]==['5','7']]
    labels[i][2]+=12;labels[i][4]-=12
    fee=q['result'][0]
    need(q['result']==[775,775,779]and fee-old['result'][0]==12,'bill entry')
    first9=bill['firstK']+fee
    a,w=[first9+x for x in bill['after9']]
    bill.update(K9=fee,first9=first9,mid=bill['mid']+12,fork=[first9+u for u in bill['segment']],
         lower=a,west=w,gap=2887-a,ms=17*a,westMs=17*w)
    need([sum(u[j]for u in labels)for j in (2,3,4)]==[a,2887,2887-a] and a==2665 and w==a+45
         and not bill['optimal'],'chapter')
    rec=ROOT/'fork1/race_resume/result.json'
    need(sh(rec)==base['recorded'] and read(rec)['paid_game_ticks']==2887,'still same witness')
    return dict(monitor=dict(orders=fresh,proof=q,projection=gesture,delta=delta),
       prior=base['bill'],bill=bill,gain=12,official=labels,recorded=base['recorded'],gameAdvanced=False,
       arms=base['arms'],joint=base['joint'])
def linksWS(r):
    need(r['doors']['station']['cut']==70 and r['doors']['east']['cut']==46,'stations')
    need({k:r['doors'][k]['cut']for k in NAMES}==outGrade,'conditions')
    src=r['sources']
    # No packet after cutoff-30 is required: the late C lemma covers
    # the very next day and beyond, on that origin's clock.
    rel={}
    for k,(group,overhead,roots) in NAMES.items():
        rate=outGrade[k]
        key='R' if k.startswith('v')else k
        last=rate-overhead-30
        _,_,heatL=relWS[key]
        fee=rate-overhead
        need(not heatL or last+1>=189,'late heat expiry')
        if k=='M':
            records=[['glowM','coolL',0,178],['glowM','coolH',2,178],['glowM','mistX',2,178],
                ['glowM','prM',0,190],['glowM','allM',0,last]]
        else:
            records=[]
            for u,v in zip(group.split(),roots.split(),strict=True):
                records+=[[u,v,0,src[v]['last']],[u,shippingWS(u),0,last]]
        for u,v,d,t in records:
            need(src[v]['condition']==u and src[v]['last']>=t and t+d<=last,'coverage')
        rel[k]=dict(bought=overhead,until=heatL,issued=records,covered=last,
                    arms=[[v,src[v]['T']+overhead+d] for u,v,d,t in records])
    # Records after the earlier launch fee rejoin a wider lease at the
    # unshifted day, so absolute expiry cannot be tightened by the switch.
    need(150+31==181 and 153+28==181 and 136+29==165 and 140+28==168,'origins')
    v=[min(outGrade.values()),193-150+233,188-136+235,188-147+236,200-147+223]
    need(min(v)==276 and 80+min(v)==356,'direct')
    return dict(tariff=rel,cases=v)
if __name__=='__main__':print(ledgerWS()['bill'])
~~~~~~

<a id="src-returnsws-py"></a>
## returnsWS.py

[回到本节](README.md)

~~~~~~python
"""Price every extra chamber word including repeated chambers and late station use."""
from watershed import *
from payoutWS import *
from exposureWS import *
def curvesWS():
    fn=st.fn;fw=fn.fq.waveZ
    arms,lo,hi=refWS()
    # Late t >=225. Either a cold leave, a new grant or reloading.
    y=fw(1211,21,4001)
    fresh=max(fw(h//1000,32-(d-1),5000)[-1] for d,T,h,*_ in arms if d<=33)
    need(y[-1]<1304000 and fresh<1304000 and 1180+21*4.001<1304,'cold 22 or hot 33')
    west=[]
    for t in range(151,169):
        need(t-137>=9,'initial')
        z=max(fw(h//1000,t-137-d,5000)[-1]for d,T,h,*_ in arms if 137+d<=t)
        need(z<1291000,'s0 activation')
        west.append([t,z])
    # Low turn via 6a. In the warm subcase p<158 implies d<=20.
    eff=cert('arcade6')['movement']['lift']
    need(all(not x['rate']or max(x['rate'])<=4002 for x in eff[:8]) and max(max(x['rate'])for x in eff[8:20])<=4502,'early rail')
    a=fw(1211,30,4502)
    need(a[16]<1304000 and a[30]+1000<1371000 and
        1337+8*4.001<1371,'no C through 30 or sprint')
    need(fw(1211,7,5000)[-1]<1307000 and min(d-1+j for d,_,__,j,*_ in arms)>=19,'last gates')
    # If s0: V impact cannot reach x=2325 under 33, full grant there
    # still needs at least 21. If no V and through A/B, guard paid C.
    rise=fw(1312,12,4001)
    need(rise[-1]+1000<1371000 and 1337+8*4.001<1371 and
         1329+1+8*5<1371,'s0 after D')
    return dict(none=y,fresh=fresh,first=west,arm=a,rise=rise)
def echoWS():
    # Upper cutoff in just the q+e_to_D=4/5 spring case.
    w=st.fn.fq
    v=issueFileWS('echoA',WSC)
    need(v['t'][0]==141 and v['t'][-1]==154 and max(v['x'])<=92,'echo')
    unique=np.unique(v[['x','g']])
    need(all(w.atW(int(a['x'])+2320,int(a['g']),6)for a in unique),'aperture')
    log=[]
    for t in range(5,15):
        z=v[v['t']==t+136]
        y=int(max(z['g']))
        n=14-t
        val=max((y+1)*1000+4001*n,1337000+max(3170*n,4001*(n-1)))
        need(val<1371000,'too early C')
        log.append([t,len(z),y,val])
    sides=w.city['s0']['entities']
    spring=[(a['x'],-a['y'])for a in sides if a['type']=='spring']
    need(spring==[(1912,1304)] and all(a['x']+a['width']<1880 for a in sides if a['type']=='jumpThru'),'no board')
    return dict(response=log,spring=spring,positions=len(unique))
def bypassWS():
    c=curvesWS();e=echoWS()
    old=st.turnsSK()
    need(old==cert('strake6a')['returns'] and len(old['grid'])==16 and sum(c[1]==344 for c in old['grid'].values())==13,'previous accounting')
    z=cert('arbor6')['returns']['doors']
    words=cert('arcade6')['walk']['other']['rows']
    eligible=[a for a,b,q in words if q is not None]
    need([' '.join(v)for v in eligible if len(v)<=4]==z['first'] and
        all(a[-2:]==['6b','6c'] for a in eligible if len(a)>=4) and
        all('s1' not in a for a in eligible if a[0]=='6a'),'terminal movement')
    coord=cert('arbor6')['returns']['station']
    need(coord['margin']>0 and coord['X']<=2104,'127+ separate case')
    low=[8+219-135,220-119,19+223-147,19+223-150]
    need(min(low)==92,'low return')
    bills={
     'four':[151+40+4*37+21],
     'five':[151+40+5*37,106+3*40+3*37+21],
     'six':[105+40+6*37],
     'late':[225+80+22+29,225+80+33+21,225+80+26+29],
     'restart':[260+26+70],
     'backWest':[151+157+27+21,151+157+19+29,169+157+9+21,
                 177+157+1+21,151+157+26+1+21],
     'backLow':[106+157+1+v for v in low],
     'secondSpawn':[127+157+26+46,106+157+1+26+min(low),106+157+1+22+26+70],
     'afterV':[158+157+1+40,146+157+1+31+21,146+157+1+17+1+9+29,
               146+157+1+26+29,146+157+1+6+26+21]
    }
    need(min(min(a)for a in bills.values())==356,'all detours')
    return dict(geometry=c,echo=e,words=eligible,prices=bills,low=low)
if __name__=='__main__':print(bypassWS()['prices'])
~~~~~~

<a id="src-sharpws-py"></a>
## sharpWS.py

[回到本节](README.md)

~~~~~~python
"""Invariant-preserving front/back movement reductions. No operand truncation."""
from watershed import *
from surveyWS import *
import skive
from currentVT import momentumVT
def shippingWS(k):
    return 'all'+('LB'if k=='wiB'else (k[4:]if k.startswith('glow')else k[2:]))
def seriesWS(key,cut,group=None):
    group0,fee,_=relWS[key]
    packs=[]
    for k in (group or group0).split():
        name=shippingWS(k)
        q=WSQ/(name+'.stock')
        m=np.fromfile(q,arbor.dtype)
        need(m['t'][-1]>=cut-fee-30 and m['t'][0]>0 and len(m)>0,'money')
        r=m[m['t']<=cut-fee-30]
        if len(r):packs.append(r)
    a=np.concatenate(packs)
    return a[np.argsort(a['t'],kind='stable')]
def motionsWS(s):
    c=chan.inject
    s=skive.signedSK(s,256)
    # A newly created refund is only observed by the immediately
    # following read using the previous MoveX. We only use the deduction
    # when all incoming offers are already past that one-read guard.
    s=c(s,'    return key;',r'''    key|=K(a.refund==12)<<56;
    return key;''')
    # A body marker originally used as a key can occupy bit 56 in finer
    # splits, so overwrite the optional bit before adding the exact one.
    s=c(s,'    key|=K(a.refund==12)<<56;', '    key&=~(K(1)<<56);key|=K(a.refund==12)<<56;')
    s=c(s,'    if(b.refund)b.reverse(130*XS);', '''    if(b.refund&&b.refund!=12)b.reverse(130*XS);''')
    return s
def linkWS(s):
    s=momentumVT(s)
    c=chan.inject
    s=c(s,'static_assert(sizeof(Invoice)==64&&sizeof(Sky)==48);',
        'static_assert(sizeof(Invoice)==80&&sizeof(Sky)==64&&offsetof(Invoice,a)==16);')
    s=c(s,'    while(book.read((char*)&w,sizeof w)){','''    while(book.read((char*)&w,64)){
        w.a.unitX(int(w.a.r));''')
    return s
def protectWS(s):
    c=chan.inject
    s=c(s,'        req(!p.a.grace,','        req(p.a.refund!=12,"timer");\n        req(!p.a.grace,')
    s=c(s,'                b.prev|=prev;',r'''                req(b.a.grace==a.grace&&(b.a.refund==12)==(a.refund==12),"fresh action");
                b.prev|=prev;''')
    return s
def issueSharpWS(k,cut,tier=0,opts=1,fn=None,rows=None):
    data=rows if rows is not None else seriesWS(k,cut)
    (n,m,s,g,h),first=issueWS(k,cut,tier,data)
    s=laneWS(s)
    if opts&1:s=protectWS(motionsWS(s))
    if opts&2:s=linkWS(s)
    if fn:s=fn(s,first)
    return (n,m,s,g,h),first
def progressWS(tag,k,cut,tier,opts,fn=None,rows=None,th=10):
    (n,m,s,g,h),first=issueSharpWS(k,cut,tier,opts,fn,rows)
    s=blankWS(s)
    z=maskWS(tag,(n,m,s,g,h),threads=th)
    infoWS(tag,first,z)
if __name__=='__main__':
    for z in sys.argv[1:]:
        tag,k,*r=z.split(':')
        progressWS(tag,k,*map(int,r))
~~~~~~

<a id="src-stockws-py"></a>
## stockWS.py

[回到本节](README.md)

~~~~~~python
"""Extend the *same* dated A/B exposure queries; identical old prefix required.
Changing horizon cannot invalidate the inherited geometry or a held-up clock."""
from watershed import *
import time
catalog='glowA glowB glowV glowAQ glowJT glowM wiN wiF wiR wiS wiB wiT'.split()
def extensionWS(k,end,base=1):
    # work on a precisely matched upstream envelope
    rec=cert('arbor6')['runs']['cases'][k]
    paid=rec['extra']['T']
    old=rec['extra']['last'];period=end-paid
    f=arbor.AC/(k+'.cpp')
    need(sh(f)==rec['code'] and rec['n']==old-paid and 0<period<199,'origin')
    s=f.read_text()
    g=arbor.qm.cc.sillmap()
    need(yl.digestH(g.encode())==rec['world'],'grid')
    # Replace output-stage order only, serialize by signature, sort outside.
    c=chan.inject
    s=c(s,'        drain();swap(src,dst);','        swap(src,dst);')
    s=c(s,'    ++issued;',r'''    #pragma omp critical(rowsWS)
    {
    ++issued;''')
    s=c(s,f'}}else p=Invoice{{day+{paid},xx,g,q,a}};',f'}}else p=Invoice{{day+{paid},xx,g,q,a}};\n    }}')
    s=tightSL(tileSL(s))
    s=c(s,'        swap(src,dst);','        drain();swap(src,dst);')
    need('thread_local bool mightHaveGrace;'in s and 'thread_local bool blank;'in s,'private')
    return period,rec['m'],s,g,old
def launchWS(name,k,end,opts=None,th=10,save=True):
    import subprocess
    n,m,s,g,old=extensionWS(k,end)
    if opts:s=opts(s)
    rec=cert('arbor6')['runs']['cases'][k]
    out=WSQ/(name+'.supply');raw=WSQ/(name+'.stock')
    need(not out.exists()and not raw.exists(),'exists')
    stamp=time.perf_counter()
    with tempfile.TemporaryDirectory(dir=WSQ)as folder:
        d=Path(folder);f=d/'map';f.write_bytes(g.encode())
        try:
            ex=chan.hall.compile(d,s,(*TFLAGS,'-DLANES='+str(th)))
            z=wp.wsl('/usr/bin/prlimit','--as=15100000000','--','/usr/bin/env','MALLOC_ARENA_MAX=6',
               ex,f,str(n),str(m),'0','-','-',timeout=486)
        except subprocess.SubprocessError as err:
            msg=repr(err)+'\n'+str(getattr(err,'stderr',''))+'\n'+str(getattr(err,'stdout',''))
            f=WSQ/f'err-{name}-{time.time_ns()}.log'
            f.write_bytes(msg.encode());print(f.name,msg[-249:],flush=True);raise
        if save:out.write_bytes(z.encode())
        a=np.fromfile(d/'map.arm',arbor.dtype)
        if save:raw.write_bytes(a.tobytes())
    t=yl.stripH(k,z)
    if opts is None:
        yy=yl.stripH(k,(arbor.AC/(k+'.out')).read_text())
        need(t[:rec['n']]==yy[:n],'old rows')
        before=getWS(k)
        bag=lambda a:np.sort(a.view('V64')).tobytes()
        need(bag(before[before['t']<=end])==bag(a[a['t']<=old]),'all deliveries')
    print(name,len(a),min(a['t']),max(a['t']),max(a['r']),max(a['x']),max(x[1]for x in t),round(time.perf_counter()-stamp,2),flush=True)
    return a,z
if __name__=='__main__':
    for w in sys.argv[1:]:
        tag,k,n=w.split(':');launchWS(tag,k,int(n))
~~~~~~

<a id="src-surveyws-py"></a>
## surveyWS.py

[回到本节](README.md)

~~~~~~python
"""Unchecked early invoices. Extend only as a stress test and never assume
no new sellers after the dates recorded by the ancestor."""
from watershed import *
def laneWS(s):
    s=arbor.qm.redH(s)
    s=tightSL(tileSL(s))
    if 'bool graceNow;'in s and 'thread_local bool graceNow;'not in s:
        s=chan.inject(s,'bool graceNow;','thread_local bool graceNow;')
    return s
def blankWS(s):
    # Deliberately turn the success check into measurement for this test.
    c=chan.inject
    s=between(s,'void terminal(){','void early(','''void terminal(){tally(parent);exits++;}
''')
    s=c(s,'        report(*src,firstTab,lastTab,*dst);','''        report(*src,firstTab,lastTab,*dst);
        {
          uint64_t cnt=0,cost=0;
          for(auto&w:laneStat){cnt+=w.terminalCount;cost+=w.cleared;}
          cout<<"F "<<day<<' '<<cnt<<' '<<cost<<endl;
        }''')
    return s
def measureWS(tag,k,t=276,mode=0,base=None,fn=None):
    a,u=issueWS(k,t,mode,base)
    n,m,s,g,h=a
    if fn:s=fn(s,u)
    s=blankWS(laneWS(s))
    r=maskWS(tag,(n,m,s,g,h))
    infoWS(tag,u,r)
def infoWS(tag,u,r):
    rows=yl.stripH(tag,r)
    costs=[tuple(map(int,l.split()[1:]))for l in r.splitlines()if l.startswith('F ')]
    x=[t+u for t,b,l in costs if b]
    A=[t[0]+u for t in rows if t[7]>=1371-1255]
    B=[t[0]+u for t in rows if t[9]]
    print(tag,u,max(max(z[1:5])for z in rows),[min(k)if k else None for k in (x,A,B)],flush=True)
if __name__=='__main__':
    for p in sys.argv[1:]:
        tag,k,n,m=p.split(':')
        measureWS(tag,k,int(n),int(m))
~~~~~~

<a id="src-temperws-py"></a>
## temperWS.py

[回到本节](README.md)

~~~~~~python
"""M split. Until day 188. No early read beyond the last retained delta."""
from watershed import *
from cleanWS import *
import arheats
def earlyWS():
    z=arheats.qf.cc.bill_gate6()['arms']
    v=cert('flume')['tower']['rails']['velocity']
    lines=[]
    for d,t,h,*_ in z[:10]:
        speed=max(v[:d-8])
        warm=(max(185,162+speed)*100+2)//3-3000+2
        free=min(4002,max(3170,warm))
        vals=arheats.relaxedAR(h,20,free)
        j=next(i for i,y in enumerate(vals)if max(y)>=1243000)
        fee=t+j+28
        need(max(160+speed,185)<190 or fee>=167,'late boost')
        need(max(vals[13])<=1243026 and j>=13 and fee>=165 and 105+speed<=180 and 160+speed<=235,'deadline')
        lines.append([d,h,speed,free,j,fee,max(vals[j-1]),max(vals[j])])
    return lines
# c = credited run, cap in px/s, height, hold, additional fee (above 165)
mist={'l':(5000,190,8,0),'h':(350,235,11,2),'x':(800,235,2,2)}
def cutsWS(s,kind):
    cap,w,m,fee=mist[kind];v=cap*6
    s=s.replace('30000);a.r=cl(a.r,30000);',f'{v});a.r=cl(a.r,{v});')
    s=chan.inject(s,'a.wl[i]=cl(a.wl[i],30000);a.wr[i]=cl(a.wr[i],30000);',f'a.wl[i]=cl(a.wl[i],{v});a.wr[i]=cl(a.wr[i],{v});')
    s=chan.inject(s,'int hot=240*YS;',f'int hot={w}*YS;')
    s=chan.inject(s,'a.kick=14;\n        a.u=241*YS;',f'a.kick={m};\n        a.u={w}*YS;')
    # If it really gained five, only the pure-up family need stay.
    s=chan.inject(s,'        a.u='+str(w)+'*YS;a.d=240*YS;', '        a.u='+str(w)+'*YS;a.d=240*YS;\n'+r'''        if(y==161){
             auto b=a;b.vx(0);b.zap();
             for(int age=1;age<=10;++age){b.clk=age;b.vy(240*YS);offer(x,y,U,b);
                                       b.vy(0);offer(x,y,T,b);}
             continue;
        }''')
    return s
def temperedWS(s,kind,lvl=1,opt=0):
    u=cutsWS(premiumWS(s,lvl),kind)
    return gateWS(u,opt)
if __name__=='__main__':
    print(earlyWS(),flush=True)
    for c in sys.argv[1:]:
        name,k,end,lvl,*opts=c.split(':')
        launchWS(name,'glowM',int(end),lambda s:temperedWS(s,k,int(lvl),int(opts[0]) if opts else 0))
def jointWS(tag,cut,fee=0):
    a=np.fromfile(WSQ/'prM.stock',arbor.dtype)
    b=np.fromfile(WSQ/'allM.stock',arbor.dtype)
    pieces=[]
    for k,(_,__,___,s) in mist.items():
        x=np.fromfile(WSQ/(('mist'if k=='x'else'cool')+k.upper()+'.stock'),arbor.dtype)
        need(x['t'][-1]==180-s,'span')
        x['t']+=s
        pieces.append(x)
    pieces+=[a[(a['t']>178)],b[(b['t']>max(a['t']))&(b['t']<=cut-29-30)]]
    x=np.concatenate(pieces);x=x[np.argsort(x['t'],kind='stable')]
    if tag is not None:progressWS(tag,'M',cut,2,3,rows=x)
    return x
~~~~~~

<a id="src-verify-watershed-py"></a>
## verify_watershed.py

[回到本节](README.md)

~~~~~~python
"""Cold replay verifies immutable receipts, physical emitter source,
release schedules, the two calendar DPs, all walks and the Lean kernel;
--job re-executes one or more of the independent physical calculations."""
from watershed import *
from materialWS import *
from contrastWS import *
from logicWS import *
from verify_gondola import sourcesGD
tests=['freshM','wholeM','minusN','minusB']
def priorFilesWS():
    z=priorWS()
    need(z['parents']==sourcesGD(),'prior uses')
    for k,h in z['files'].items():need(sh(GD/k)==h,'changed '+k)
    return {**z['parents'],'gondola8':GONDOLA}
def filesWS():
    u=[p for p in WS.iterdir()if p.suffix in ('.py','.lean','.md')]
    need(len(list(WSC.iterdir()))==3*len(recipesWS())+2*len(dockets),'sealed calculations')
    u+=list(WSC.iterdir())
    u+=[WSQ/('co'+k+'.drive') for k in tests]
    u+=[WSQ/(p+'.log')for p in ('pan0','pan1','pan2','chim0','chim1','theory0','theory1','theory2',
                                 'guard1','guard2','payX','payY','redo1','redo2','redo3','redo4','redo5','redo6','redo7','co1','mount')]
    u+=list(WSQ.glob('lean-*.log'))+list(WSQ.glob('err-deck0*.log'))
    u+=[WSQ/('deck'+str(i)+'.'+k)for i in [0,1]for k in ('bin','fee','drive')]
    return {p.relative_to(WS).as_posix():sh(p) for p in sorted(u)}
def counterWS():
    v={k:dataWS(k)for k in tests}
    a=[(t['cut'],t['fired'],t['pending'])for t in v.values()]
    need(a==[(276,266,32080),(276,None,0),(277,276,1),(277,276,2)],'contrasts')
    # Diagnostics only. Full runs never apply these reverse masks.
    stairs=[]
    for i in [0,1]:
        f=WSQ/f'deck{i}.fee';a=f.read_bytes()
        b=(WSQ/f'deck{i}.bin').read_bytes()
        p=[x for x,*_ in yl.pagesH(b)]
        need(not set(a)-{0,1},'boolean')
        stairs.append([len(a),a.count(1),sum(p),max(p)])
    need(stairs==[[2577047,1372045,28412664,955616],[2577047,269409,7730091,208668]],'hypotheses')
    return dict(runs=v,trial=stairs)
def replaysWS():
    z={}
    for i in range(1,8):
        p=WSQ/f'redo{i}.log';raw=p.read_bytes()
        for line in raw.decode('utf-16' if raw[:2] in [b'\xff\xfe',b'\xfe\xff']else'utf-8-sig').splitlines():
            if line.startswith(('checked ','reproduced ')):
                a=line.split();k=a[1]
                need(k not in z and a[0]==('checked' if i>=6 else 'reproduced'),'repeat')
                z[k]=p.name
    need(sorted(z)==sorted([*recipesWS(),*dockets,*tests])and len(z)==45,'full replay')
    return z
def verifyWS(mode):
    f=WS/'certificate.json'
    need(mode!='write'or not f.exists(),'locked')
    old=priorFilesWS()
    files=filesWS()
    p=ledgerWS()
    print('fees',p['monitor']['proof']['result'],len(old),len(files),flush=True)
    c=counterWS()
    a=weatherWS();d=bypassWS()
    smoke=kernelWS('read')
    need(len(smoke)==33,'theorems')
    x=materialWS('read')
    z=linksWS(x)
    vals=list(x['doors'].values());bids=list(x['sources'].values())
    counts=dict(post=sum(int(u['last'].split()[1])for u in vals),first=sum(int(u['verification'].split()[1])for u in bids),
      issued=sum(u['issued']for u in bids),carried=sum(u['items']for u in bids),
      delivered=sum(u['items']for u in vals))
    print(counts,flush=True)
    need(files==filesWS(),'race')
    v=dict(**p,files=files,parents=old,exposure=a,returns=d,physics=x,verification=counts,costs=z,controls=c,lean=smoke,rerun=replaysWS())
    print(p['bill']['lower'],p['bill']['west'],p['bill']['gap'])
    if mode!='preview':
        yl.keep(f,v,mode=='write')
        print(sh(f))
    return v
if __name__=='__main__':
    a=sys.argv[1:]
    if a in [[],['--preview'],['--write']]:verifyWS(a[0][2:]if a else 'read')
    elif a==['--list']:print(*recipesWS(),*dockets,*tests)
    else:
        need(len(a)>1 and a[0]=='--job','--job name')
        for n in a[1:]:
            if n in tests:r=dataWS(n,'rerun')
            elif n in dockets:r=physicsWS(n,'rerun')
            else:r=sourceWS(n,'rerun')
            print('checked',n,flush=True)
~~~~~~

<a id="src-watershed-py"></a>
## watershed.py

[回到本节](README.md)

~~~~~~python
"""The annual / full interval pricing question for K -> first 6c."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'gondola8'))
from gondola import *
from lanesGD import runGD
import arcert as arbor
WS=Path(__file__).resolve().parent
WSQ=WS/'trial'
WSC=WS/'checks'
GONDOLA='1f115081ef79df23d90c2e1b975448814e97b9613d9c78d0806dfec9fbbdc26b'
def priorWS():
    need(sh(GD/'certificate.json')==GONDOLA,'parent')
    return cert('gondola8')
def getWS(k):
    u,h=arbor.shelfAR(k)
    need(cert('arbor6')['runs']['cases'][k]['extra']['stock']==h,'receipts')
    return u
relWS={
 'A':('glowA',32,0),'B':('glowB',32,0),
 'U':('glowV glowAQ glowJT',31,150),'M':('glowM',29,147),
 'R':('wiN wiF wiR wiS wiB wiT',28,147)
}
def paidWS(key,raw=True):
    group,fee,until=relWS[key]
    data=np.concatenate([getWS(k) for k in group.split()])
    if not raw:data['t']+=fee
    return data[np.argsort(data['t'],kind='stable')]
def maskWS(k,src,tdir=WSQ,tlim=485,flags=TFLAGS,threads=10,copy=True,mem=15100000000):
    # src = n,m,s,grid,additional binary
    import subprocess
    n,m,s,g,material=src
    stamp=time.perf_counter()
    target=tdir/(k+'.drive')
    need(not target.exists()or not copy,'prior run')
    with tempfile.TemporaryDirectory(dir=WSQ)as folder:
        d=Path(folder);f=d/'city';f.write_bytes(g.encode())
        if material is not None:(d/'city.arm').write_bytes(material)
        try:
            exe=chan.hall.compile(d,s,(*flags,'-DLANES='+str(threads)))
            z=wp.wsl('/usr/bin/prlimit',f'--as={mem}','--','/usr/bin/env','MALLOC_ARENA_MAX=6',exe,f,str(n),str(m),'0','-','-',timeout=tlim)
        except (subprocess.SubprocessError,TimeoutError) as err:
            msg=repr(err)+'\n'+str(getattr(err,'stderr',''))+'\n'+str(getattr(err,'stdout',''))
            f=WSQ/f'err-{k}-{time.time_ns()}.log'
            f.write_bytes(msg.encode());print(f.name,msg[-201:],flush=True);raise
    if copy:target.write_bytes(z.encode())
    print(k,round(time.perf_counter()-stamp,2),z.splitlines()[-1],flush=True)
    return z
def issueWS(key,cut=278,tier=0,source=None):
    gh,fee,until=relWS[key]
    if source is None:source=paidWS(key)
    _,m,s,g,_=arbor.shipAR(f'~tmp/{cut-fee}/{until}/{tier}',source)
    first=int(source['t'][0])
    return (cut-fee-1-first,m,s,g,source.tobytes()),first+fee
if __name__=='__main__':print(priorWS()['bill']['lower'])
~~~~~~
