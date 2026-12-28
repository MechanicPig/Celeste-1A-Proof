# harbor9 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Harbor.lean](Harbor.lean)

- [Gate.lean](#src-gate-lean)
- [h9audit.py](#src-h9audit-py)
- [h9bar.py](#src-h9bar-py)
- [h9base.py](#src-h9base-py)
- [h9bids.py](#src-h9bids-py)
- [h9blocks.py](#src-h9blocks-py)
- [h9books.py](#src-h9books-py)
- [h9cap.py](#src-h9cap-py)
- [h9contrast.py](#src-h9contrast-py)
- [h9divide.py](#src-h9divide-py)
- [h9elbow.py](#src-h9elbow-py)
- [h9false.py](#src-h9false-py)
- [h9fare.py](#src-h9fare-py)
- [h9focus.py](#src-h9focus-py)
- [h9invoice.py](#src-h9invoice-py)
- [h9joint.py](#src-h9joint-py)
- [h9launch.py](#src-h9launch-py)
- [h9ledger.py](#src-h9ledger-py)
- [h9motor.py](#src-h9motor-py)
- [h9offer.py](#src-h9offer-py)
- [h9order.py](#src-h9order-py)
- [h9pocket.py](#src-h9pocket-py)
- [h9price.py](#src-h9price-py)
- [h9reset.py](#src-h9reset-py)
- [h9roof.py](#src-h9roof-py)
- [h9ruler.py](#src-h9ruler-py)
- [h9shift.py](#src-h9shift-py)
- [h9spawn.py](#src-h9spawn-py)
- [h9spur.py](#src-h9spur-py)
- [h9tail.py](#src-h9tail-py)
- [h9true.py](#src-h9true-py)
- [verify_harbor9.py](#src-verify-harbor9-py)

<a id="src-gate-lean"></a>
## Gate.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 64000000
set_option maxRecDepth 16000
namespace Harbor

/- In the quotient the time-of-deposit may be cheaper than the
feasible time. It is NOT allowed to be dearer. In particular an
overlap of observations is not used as equality of future languages. -/
theorem replaceComplete {S : Type} (suffix : S → Nat → Prop)
    (x y : S) (a b n : Nat) (sim : ∀ i, suffix y i → ∃ j, j ≤ i ∧ suffix x j)
    (earlier : a ≤ b) (legal : suffix y n) :
    ∃ m, suffix x m ∧ a+m ≤ b+n := by
  obtain ⟨j, hj, ok⟩ := sim n legal
  exact ⟨j,ok,by omega⟩

theorem oneSided {S A : Type} (b : Nat) (eligible : S → Prop)
    (cost : S → Nat) (cover : S → A → Prop)
    (price : A → Nat) (needed : A → Nat)
    (represent : ∀ s, eligible s → ∃ a, cover s a)
    (sound : ∀ s a, cover s a → price a + needed a ≤ cost s)
    (cut : ∀ a, b ≤ price a + needed a) :
    ∀ s, eligible s → b ≤ cost s := by
  intro s hs
  obtain ⟨a,ha⟩ := represent s hs
  exact Nat.le_trans (cut a) (sound s a ha)

-- Later births are separate source vertices, not descendants
-- of a prior color. At a merge the mark is the OR of all parents.
theorem color (born fin : Nat) (pass bad : Nat → Prop)
    (newBad : ∀ i, born ≤ i → i < fin → ¬pass i → bad (i+1))
    (propagate : ∀ i, born < i → i < fin → bad i → bad (i+1))
    (clean : ¬bad fin) : ∀ i, born ≤ i → i < fin → pass i := by
  intro i hi h
  apply Classical.byContradiction
  intro leak
  have spread : ∀ j, i < j → j ≤ fin → bad j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hv hw
      by_cases eq : i=j
      · subst j
        exact newBad i hi h leak
      · exact propagate j (by omega) (by omega) (ih (by omega) (by omega))
  exact clean (spread fin h (Nat.le_refl _))

theorem projected {A : Type} (stamp : A → Nat) (keep : Nat → Nat → Prop)
    (p q : Nat → A) (i : Nat)
    (same : stamp (p i) = stamp (q i)) (ok : keep i (stamp (p i))) :
    keep i (stamp (q i)) := by rw [← same]; exact ok

theorem calendar (origin arrival bill actual dur : Nat)
    (cheap : origin ≤ arrival) (steps : actual = arrival + dur)
    (paid : 69 ≤ actual) (w : actual ≤ bill) :
    max 69 (origin+dur) ≤ actual ∧ dur ≤ bill-origin := by omega
theorem sameCut (r c : Nat) (passed : 23 ≤ r) (window : r+c≤78) :
    22+c ≤ 23+c ∧ 23+c≤78 ∧ c≤55 ∧ c<56 := by omega
theorem windows (x : Nat) (l : 23≤x) (r : x≤68) :
    (23≤x ∧ x≤24) ∨ (25≤x ∧ x≤27) ∨ (28≤x ∧ x≤30) ∨
    (31≤x ∧ x≤34) ∨ (35≤x ∧ x≤39) ∨ (40≤x ∧ x≤46) ∨
    (47≤x ∧ x≤68) := by omega
theorem resetWindows (x : Nat) (l : 17≤x) (r : x≤44) :
    (17≤x ∧ x≤20) ∨ (21≤x ∧ x≤24) ∨ (25≤x ∧ x≤33) ∨
    (34≤x ∧ x≤44) := by omega
theorem ticket (r p n : Nat) (influence : r+10 ≤ p) (seen : p≤n) :
    r≤n-10 := by omega
theorem birthDate (l t i n : Nat) (h : l ≤ t) (pay : l + n = 123)
    (day : i = t+1-l) : i + (122-t) = n ∨ 122<t := by omega
theorem dormant (r h : Nat) (cap : h≤1930000+4001*r)
    (upper : 2019000≤h) : 43≤r+24 := by omega
theorem meet (r t : Nat) (opened : 43≤r) (low : r ≤ t)
    (limit : t≤91) : t-r ≤ 48 ∧ (t≤80 → t-r≤37) := by omega
theorem oldCredit (k : Nat) (h : 12 ≤ k) : 10 < k := by omega
theorem bottom (g h : Int) (low : g≤1891) (size : h≤11) :
    -g-h > -1908+4 := by omega
theorem front (oldLeft newLeft x : Int)
    (a : oldLeft+28 ≤ x) (b : x < newLeft+28) :
    0 < newLeft+28-x ∧ newLeft+28-x ≤ newLeft-oldLeft := by omega
theorem under (f h : Nat) (a : 118≤f) (b : h≤6) :
    112+h ≤ f := by omega
theorem around (r n : Nat) (quiet : r+22≥n) :
    n ≤ r+10+12 ∧ n ≤ r+11+11 := by omega
theorem seenChip (r n : Nat) (h : r+23 ≤ n) (cap : n≤r+28) :
    (r+11)+6≥n-11 ∧ n-20 < r+11 := by omega
theorem lastChip (p n : Nat) (late : p+20>n) :
    n-9≤p+12 := by omega
theorem earlyRider (r n : Nat) (a : r+23≤n) (b : n≤r+28) :
    n-r=23 ∨ n-r=24 ∨ n-r=25 ∨ n-r=26 ∨ n-r=27 ∨ n-r=28 := by omega
theorem aboveCar (g : Nat) (portal : 2135≤max 2041 (g+1)) :
    2120+11 < g ∧ 2120+6<g := by omega
theorem highChip (g : Nat) (finish : 2147≤max 2041 (g+1)) :
    2136+6<g := by omega
theorem noBlind (g : Nat) (a : 2135≤max 2041 (min 2126 (g+1))) :
    False := by omega
theorem strand (k : Nat) (zero : k=0)
    (credit : Prop) (needs : credit → k>0) : ¬credit := by
  intro h
  have := needs h
  omega

def slab (t : Nat) : Nat :=
  if t≤73 then 740 else if t≤74 then 780 else if t≤75 then 820 else
  if t≤76 then 880 else if t≤77 then 930 else 1020
theorem aligned (r t : Nat) (h : r≤t) :
    slab r ≤ slab t := by
  unfold slab
  repeat first | split | omega
theorem rounded (v budget next : Int) (credit : v≤6*budget)
    (half : 6*next≤v+3) : next≤budget := by omega
theorem covers (t n v : Nat) (_from9 : 69 ≤ t)
    (cheap : t ≤ 78 → (73 ≤ t ∧ v ≤ slab t) ∨ 123 ≤ t+n)
    (g1 : v≤740 → 50≤n) (g7 : v≤780 → 49≤n) (g2 : v≤820 → 48≤n)
    (g6 : v≤880 → 47≤n) (g5 : v≤930 → 46≤n) (g3 : v≤1020 → 45≤n)
    (bridge : t≤80 → 44≤n) (extend : t≤91 → 42≤n)
    (older : 36≤n) : 123≤t+n := by
  by_cases end0 : t≤78
  · rcases cheap end0 with left | ok
    · rcases left with ⟨l,r⟩
      unfold slab at r
      repeat first | split at r | omega
    · exact ok
  · omega

theorem stampEarly (t n h : Nat) (a : 69≤t)
    (low : 33≤n ∨ (14≤h ∧ 14≤n)) : 123 ≤ t+h+26+n := by omega
theorem stampLate (t n : Nat) (a : 91<t)
    (floor : 8≤n) : 123≤t+26+n := by omega
theorem anyReset (t n : Nat) (_a : 51≤t) (_h : 69≤t+24)
    (later : 123≤t+24+n) : 123+2≤t+26+n := by omega

theorem routePrices :
    123+80+199=402 ∧ 4*37+(12-2)+(21-2)+min 26 (30-2)+199=402 ∧
    40+(69-2)+111+(16-2)+174=406 ∧ 40+(69-2)+111+(12-2)+174=402 ∧
    40+(69-2)+148+174=429 ∧ 6*37+(12-2)+174=406 := by decide
theorem routeMin (i : Nat) (b : i<6) (A : Nat → Nat)
    (direct : 402≤A 0) (cold : 402≤A 1) (last : 406≤A 2)
    (extra : 402≤A 3) (d : 429≤A 4) (six : 406≤A 5) : 402≤A i := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases this with h|h|h|h|h|h <;> subst i <;> omega
theorem ordinary (a b c : Nat) (p : 1651≤a) (q : 402≤b)
    (r : 169+288+47≤c) : 2557≤a+b+c := by omega
theorem remaining (t : Nat) (arms :
    906≤t ∨ 939≤t ∨ 1044≤t ∨ 1079≤t ∨ 1050≤t ∨
    1229≤t ∨ 1032≤t ∨ 962≤t) : 2557≤1651+t := by omega
theorem nativeTime :
    2557*17=43469 ∧ 2887*17=49079 ∧ 2887-2557=330 := by decide
~~~~~~

<a id="src-h9audit-py"></a>
## h9audit.py

[回到本节](README.md)

~~~~~~python
"""Cross-check the two chamber proofs and their calendars, not just counts.
'read' never recompiles the C++ proof automata. --check in verify_harbor9 does.
The C++ motion enclosure and the source-to-motion arguments remain reviewable
obligations: checking the arithmetic is not a formalization of Player.cs."""
from h9blocks import *
from h9fare import cost9
from h9contrast import experiments9
from h9ruler import ruler9
def infra9():
    old=source9()
    p=predecessor9()
    for f,ref in [(b9.BA.parent,old),(CD,p)]:
        for k,v in ref['files'].items():need(sh(f/k)==v,'parent '+str(f.name)+'/'+k)
    need(b9t.parentB()==old['parents'],'route identities')
    maps=b9t.spaceB()
    days=b9e.daysB()
    need(maps==old['geometry'] and days==old['obligations'] and days['firstGate']==43,'geometry')
    need(maps['shaft']==[3420,3444,2019,2023] and maps['peg']==85,'initial layer')
    # A downward warp at such a low position is ruled out by the ACTUAL
    # other room rectangles; not by testing the current foreground alone.
    nearby=[]
    for l,r in b9t.city.items():
        a,b,c,d=b9t.border(l)
        if a-4<=3556 and b+4>=3388:
            nearby.append([l,a,b,c,d])
            need(c>=1904 or d<1800,'southern neighbor '+l)
    # for Y > -1892 down to admitted floor y=229 (other lower
    # records are handled by Balcony9); Test top and possible exit probes
    need(1891+11<1908-4 and 2088-229-12>=1800 and 2088-197+6<1904,'bottom')
    need([q['type']for q in b9t.city['9b']['triggers']]==['changeRespawnTrigger']*2,'triggers')
    trig=b9t.city['9b']['triggers'][0]
    need([trig[k]for k in ('x','y','width','height','nodes')]==[3832,-2152,32,40,[[3872,-2136]]],'high')
    need(trig['x']-4+1==3829 and -trig['y']-40-11+1==2102,'half-open')
    return dict(boundaries=nearby,previous=[sh(CD/'certificate.json'),sh(b9.BA.parent/'certificate.json')],
                maps=maps,gate=days)
def daily9(k):
    return b9.stripH(k,(HA9/(k+'.out')).read_text(encoding='utf8'))
def seeds9(k):
    return (HA9/(k+'.out')).read_text(encoding='utf8').splitlines()[0].split()
def cold9():
    packs={}
    for k,t0,t1,f in [('j7',23,30,HA9),('dispatch',22,68,HA9),('coldR',17,45,b9.BA),('coldI',22,58,b9.BA)]:
        count=collections.Counter()
        for t,x,y,q,a in label9(roster9(k,f)):
            need((x in (84,116) and 72<y<=122 and (q==1 or (q==0 and a[28]>=128))) or
                (y==72 and 84<x<116),'car sensor '+k)
            count[t]+=1
        need(min(count)==t0 and max(count)==t1,'sensor dates')
        if f==HA9:
            d=daily9(k)
            need(len(d)==t1 and min(q[0]for q in d if q[5])==t0,'opening')
        packs[k]=[[t,count[t]] for t in range(1,t1+1)]
    return packs
def shaft9():
    exits={}
    for k,days,num in [('extend',48,18592),('bridge',37,14774)]:
        rows=daily9(k)
        need(len(rows)==days and rows[0][1]==9375,'all upper seeds')
        out=[r for r in rows if r[5]]
        need(out and out[0][0]==12 and out[-1][0]==days,'range')
        for r in out:
            need(333<=r[5]<=370 and 2040<=r[6]<=2061 and r[14]<=48 and
                r[7]<30000 and r[8:11]==[0,0,0] and r[12]<=334,'portal expiry')
        exits[k]=[[r[0],*r[5:15]] for r in out]
        need(len(roster9(k,HA9))==num*60,'receipts')
    return exits
def articles9(k):
    if not read(HA9/(k+'.entry.json'))['wire'][1]:return []
    money=k.startswith(('issue','sail','slim'))
    need(money or k in ('extend','bridge'),'article role '+k)
    args=list(label9(roster9(k,HA9)))
    groups=collections.defaultdict(list)
    for t,x,y,q,a in args:
        need((69<=t<=78) if money else (12<=t<=(37 if k=='bridge'else 48)),'date '+k)
        need(36<=x<=66 and 163<=y<=184 and 0<=q<=9 and
             a[4:8]==[1800]*4 and a[8:16]==[0]*8 and a[17]==0 and a[26:28]==[1,1] and
             a[28]<128 and a[30]==1 and a[18]<=1 and a[16]<=12,'delivery')
        if q>=2:need((q==2 and a[16]==0) or (q>2 and 1<=a[16]<=10),'dash')
        groups[t].append([x+3528,2224-y,a[0],a[1],a[2],a[3]])
    return [[t,len(rows),*map(max,zip(*rows))]for t,rows in sorted(groups.items())]
def bornCost9():
    d=daily9('born')
    need(len(d)==13 and all(not any(r[5:7])for r in d[:3]),'early mechanism')
    east=max(r[7]for r in d)
    need(east<2102 and not any(r[9]for r in d[:11]) and d[11][9],'no early height')
    return dict(east=east,firstHigh=min(r[0]for r in d if r[9]),firstReset=14)
def shadows9(keys):
    # Read unmasked results. A first rider not using the post-sale
    # horizontal credit is still reported. No exit-only lens is read here.
    rows=[]
    for k in keys:
        q=read(HA9/(k+'.entry.json'))
        need(not q['prior'],'contacts cannot be filtered by a later E alert')
        stage=(HA9/(k+'.out')).read_text().splitlines()
        pocket={q['n']-v[0]:v[6]for v in daily9(k)if v[6]}
        x={}
        for line in stage:
            if not line.startswith('Post '):continue
            a=list(map(int,line.split()[1:]))
            n,w,count,g,gap,r,stop,d,h,grace,attack,high,clk,u,back,heat,down=a
            sideDay=(23<=n<=27) or (n==28 and w in (0,1) and
                 read(HA9/'car28.entry.json')['summary']['terminal']==0)
            need(count>0 and sideDay and w in (0,1,3)and stop==heat==0 and d<=1 and h<=1
                 and grace<=5 and attack<=18 and high<=14 and clk<=12 and back<=12 and
                 down<=14400 and u<=10200,'early user '+k+' '+line)
            if w==3:
                need(n<=26 and g==2120 and gap==104 and r<=250*6,'upper '+k)
            else:
                need(g<=2117 and gap<=136 and r<=130*6 and u<=160*60,'side '+k)
                if w==1:need(not r and u<=2702 and down<=4802,'climbing '+k)
            rows.append([k,*a])
            x[n]=max(x.get(n,0),g)
        need(x==pocket,'matched sensors')
    return rows
if __name__=='__main__':
    print(infra9()['boundaries'],flush=True)
    print([(k,sum(n for t,n in a))for k,a in cold9().items()])
    print({k:len(v)for k,v in shaft9().items()},bornCost9())
    for k in ['extend','bridge','issue23','issue25','issue47']:print(k,articles9(k)[:1])
    print(len(shadows9(['g1','g2','g3','g4','g5','g6','g7','g10','uproof','claim23','pc25arcb'])))
~~~~~~

<a id="src-h9bar-py"></a>
## h9bar.py

[回到本节](README.md)

~~~~~~python
"""Joint plate camera and car clock. Watch incoming impulse to the slot
instead of the position that has already used a stored impulse."""
from h9launch import *
def cheap9(plan):
    first,h,j,f,key,*a=plan.split('.')
    i=first[0];h=int(h);j=int(j);f=int(f);key=int(key)
    lo,hi=(int(a[0]),int(a[1]))if a else (0,0)
    spec=first+'.'+str(h)+'.'+str(j)+'.'+str(int(a[2])if len(a)>2 else 0)+'.'+str(lo)+'.'+str(hi)
    n,m,s,w,_=(b9.fairB if j and lo else b9.unitsB)(spec)
    s=physical9(s,f)
    if key&16:s=scope9(s,key,34 if not lo else 8)
    if key&32:s=chan.inject(s,'    return key;',r'''    if(x>=150&&y<=84){
        key|=K(a.d>=0)<<47;
        key|=K(a.heat>0)<<58;
        key|=K(bool(a.peg))<<59;
        key|=K(bool(a.high))<<60;
        key|=K(min(31,max(0,int(a.r)+209)/210))<<42;
    }
    return key;''')
    source='cold'+i if lo else None
    return n,m,s,w,source
def chart9(plan):
    n,m,s,w,wire=cheap9(plan)
    g=plan.split('.')
    s=between(s,'    if(sensor(x,y,q,a))census(0,x);','    if(!permitted',r'''    if(x>=196&&g>=2019){
        if(x<=220&&g<=2023){
            int speed=max(int(a.r),int(a.wr[0]));
            census(0,x);
            census(1,speed);
            if(a.charged)census(2,speed+1);
            if(a.heat)census(3,x);
            if(a.peg)census(4,x);
        }
        if(x>=221)census(5,x);
        if(x>=221&&a.charged)census(6,x);
    }
    census(7,x);
    if(x>=333){
        census(8,x);
        census(9,max(int(a.r),int(a.wr[0])));
        return;
    }
    K key=address(x,y,q,a,0);
'''.replace('if(a.heat)','if(0)'if wire is None else 'if(a.heat)').replace('if(a.peg)','if(0)'if wire is None else 'if(a.peg)'))
    return n,m,s,w,wire
def showBar9(tag,d=0):
    z=(HT9/(tag+'.out')).read_text().splitlines()
    z=[list(map(int,l.split()))for l in z if l and l[0].isdigit()]
    print(tag,'first',*(min((v[0]+d for v in z if v[k+5]),default=0)for k in range(10)))
    print('t,opening,charged,motor,peg,east,door,v')
    for v in z:
        if v[0]+d>=39 and ((v[0]+d)%3==0 or v[13]):print(v[0]+d,v[6]//6,v[7]//6,*v[8:11],v[13],v[14]//6)
if __name__=='__main__':
    for a in sys.argv[1:]:
        if a[0]=='@':showBar9(a[1:].split('.')[0],int(a.split('.')[1]))
        elif a[0]=='!':tap9(a[1:],cheap9,a.split(':')[0][-1])
        else:tap9(a,chart9,'')
~~~~~~

<a id="src-h9base-py"></a>
## h9base.py

[回到本节](README.md)

~~~~~~python
"""Question: can early offers pay both the shaft and the far roof?
Operate only on locally retained evidence. Predecessor folders remain read-only."""
from pathlib import Path
import sys,inspect,functools,gzip,collections,struct
H9=Path(__file__).resolve().parent
sys.path.insert(0,str(H9.parent/'cleft12'))
from verify_cleft12 import *
import bal_complete as b9, bal_edges as b9e, bal_table as b9t
from types import FunctionType
HT9=H9/'trial';HT9.mkdir(exist_ok=True)
HA9=H9/'checks';HA9.mkdir(exist_ok=True)
def roster9(k,where=b9.BA):
    raw=gzip.decompress((where/(k+'.arm.gz')).read_bytes())
    need(len(raw)>0 and not len(raw)%60 and sh(where/(k+'.entry.json')),'header')
    wire=read(where/(k+'.entry.json'))['wire']
    need(wire==[k,len(raw)//60,yl.digestH(raw)],'origin')
    return raw
def label9(raw):
    for t,k,*v in struct.iter_unpack('<iQ16h16B',raw):
        yield t,k&511,k>>9&255,k>>17&15,v
def source9():
    need(sh(b9.BA.parent/'certificate.json')=='33a87b560939633161817c74afa300ec8cb835fb4b97c0f4b6516087e5ff0234','base9')
    return cert('balcony9')
def view9(data,indices):
    return [max(a[k]for a in data)for k in indices]
if __name__=='__main__':print(source9()['through11'])
def predecessor9():
    f=CD/'certificate.json'
    need(sh(f)=='43ebff95a3c464f7470476d6321e49ff719f7f146e72ef44e4c559d59395d699','Cleft12')
    return read(f)
def tap9(label,opt,rates):
    # all scratch in one sibling, not in the sealed predecessor.
    tag,plan,*last=label.split(':')
    n,m,s,g,wire=opt(plan)
    def init(d):
        if wire:
            src=HT9/(wire+'.arm')
            if (HA9/(wire+'.entry.json')).is_file():
                b=roster9(wire,HA9)
                if src.exists():
                    other=src.read_bytes()
                    def asrows(z):
                        need(len(z)%60==0,'frame width')
                        return sorted(z[j:j+60]for j in range(0,len(z),60))
                    need(asrows(other)==asrows(b),'draft differs from committed wire')
            else:b=src.read_bytes() if src.exists()else roster9(wire)
            (d/'grid.arm').write_bytes(b)
    return b9.trialsH(tag,n,m,s,arms='o'in rates,lens='b'in rates,hist='h'in rates,
        prior=HT9/(last[0]+'.bin')if last else None,folder=HT9,footprint=g,extra=init,timeout=485)
def batch9(a,f,t=''):
    for entry in a:tap9(entry,f,t or entry.split(':')[0][-1])
~~~~~~

<a id="src-h9bids-py"></a>
## h9bids.py

[回到本节](README.md)

~~~~~~python
"""Minimize conditional label costs, not all active states.
A cheaper producer in a different abstract domain may be used IF
the observation history is a required one and the projected body order
remains the same. No per-coordinate 'minimum' of real states is imported."""
from h9blocks import *
import h9offer as sell9a
def fit9(plan):
    params,fmt=plan.split('_')
    model=int(fmt)
    n,m,s,w,seed=trim9(params)
    c=chan.inject
    # Share the previous plate and timeline. Only change the joins:
    # late velocity alone may rule out the offending history, or at
    # worst reduce the number of independent purchases downstream.
    if model&1:
        s=c(s,'    if(2>=2){','    if(2>=2 && x>=138 && y<=108){')
    if model&2:
        s=c(s,'    if(2>=2){',r'''    if(2>=2 && (x>=120 || y<=92)){
        key|=K(min(7,(a.clk+1)/2))<<38;
        key|=K(min(27,max(0,int(a.r)+259)/260))<<42;
        key|=K(a.leg)<<55;key|=K(a.i1)<<56;
    }
    if(day<11&&q<=C&&x<139){''')
    if model&4:
        s=c(s,'    return key;',r'''    if(q<=C&&x<138){
        key|=K(min(15,max(0,int(a.r)+239)/240))<<42;
        key|=K(a.d>=0)<<47;
    }
    return key;''')
    if model&8:
        s=c(s,'    return key;',r'''    if(x<196){
        key|=K(min(15,max(0,int(a.r)+149)/150))<<42;
        key|=K(bool(a.heat))<<58;
        key|=K(a.d>=0)<<47;
    }
    return key;''')
    if model&16:
        # Only split a state's charge age when new charge may be used.
        s=c(s,'    if(2>=2){',r'''    if(2>=2 && q<=C){
        key|=K((a.clk<6)?(a.clk+1)/2:(4+(a.clk-6)/2))<<38;
        key|=K(min(23,max(0,int(a.r)+209)/210))<<42;
        key|=K(bool(a.leg&&!a.i1))<<55;
    }
    if(x>=159&&y<=81){''')
    if model&32:
        s=c(s,'    if(2>=2){',r'''    if(2>=2 && q<=C){
        key|=K(min(10,int(a.clk))/3)<<38;
        key|=K(min(22,max(0,int(a.r)+209)/210))<<42;
    }
    if(x>=195&&y<=74){''')
    return n,m,s,w,seed
def plans9a():
    d={}
    for r in (39,46):
        d['extra'+str(r)]=early9,f'Id.{r}.3.7',None,None,'arm'
    return d
def register9(k):return plans9a()[k]
def extra9(r,run):
    key='extra'+str(r)
    if run:
        fun,z,*_=register9(key)
        tap9(key+':'+z,fun,'o')
        check9(key,'mark',register9)
    else:check9(key,'read',register9)
    v=list(label9(roster9(key,HA9)))
    for a,b,_ in ORIGINS9:
        c=[(max(q[0],q[8]),2088-y,x)for t,x,y,u,q in v if a<=t<=b]
        if c:print(a,b,len(c),*map(max,zip(*c)),flush=True)
def mall9(k):
    for a in k:
        if a.startswith('extra'):extra9(int(a[5:]),True)
        elif a.startswith('='):extra9(int(a[6:]),False)
        else:
            pilot9(a,fit9)
            sell9a.offerings(a.split(':')[0])
if __name__=='__main__':mall9(sys.argv[1:])
CUTS9A={31:[12,18,22,26,30,34,39],35:[12,18,22,26,30,34,39],40:[10,16,21,25,29,33]}
def choice9(k):
    if k.startswith('extra'):return register9(k)
    r=int(k[-2:])
    a,b,_=next(p for p in ORIGINS9 if p[0]==r)
    source='extra46'if r>=40 else 'extra39'
    spec=source+f'/0/I.78.2.3.0.{a}.{b}~7'
    if k.startswith('sail'):fmt=32
    elif k.startswith('short'):fmt=16
    elif k.startswith('soft'):fmt=2
    elif k.startswith('tight'):fmt=0
    elif k=='slim40':fmt=32;spec=spec.replace('extra46','dispatch')
    else:raise ValueError(k)
    return fit9,spec+'_'+str(fmt),None,'cw'+str(a)+'b','sale'
~~~~~~

<a id="src-h9blocks-py"></a>
## h9blocks.py

[回到本节](README.md)

~~~~~~python
"""Bounded-span scalar traversal for long applications of a joint
clock/velocity split. A block never starts with a loose player or a new ticket."""
from h9books import *
import hashlib
def program9block(body):
    n,m,s,world,seed=body
    s=yp.tw.midT(yl.redH(s))
    # A restore loads the complete layer, there must be no second
    # insertion of the earliest passengers into a disposable table.
    s=chan.inject(s,'    updateRail(0);Tank u,v;src=&u;dst=&v;launch(string(argv[1])+".arm");',r'''    updateRail(0);Tank u,v;src=&u;dst=&v;
    req(argc==11,"stage bounds");
    if(atoi(argv[7])==1)launch(string(argv[1])+".arm");
    else cout<<"Seeds 0 0"<<endl;''')
    # advance the geometry and lens reader to the exact next active read
    # on reload; committed Spot keys carry timers, direction, heat etc.
    s=chan.inject(s,'    for(day=open;day<=close;day++){',r'''    for(day=1;day<open;day++){updateRail(day);selectDay();}
    for(day=open;day<=close;day++){''')
    need('offers(string(argv[1])+".sold");' in s and 'sizeof(Spot)==80' in s,'staged use')
    return n,m,s,world,seed
def loadMask9(prev):
    locked=HA9/(prev+'.entry.json')
    if locked.exists():
        meta=read(locked)
        buf=gzip.decompress((HA9/(prev+'.gz')).read_bytes())
        need(yl.digestH(buf)==meta['masks'][prev][1]and meta['summary']['terminal'],'proof inlet')
    else:
        # Only for staging. Check the SHA against a cleared upstream
        # program in the read step, not just against one's own test.
        buf=(HT9/(prev+'.bin')).read_bytes()
    return buf
def step9(path,d,n):
    with path.open('rb')as f:need(struct.unpack('<II',f.read(8))==(d,n),'body count')
    need(path.stat().st_size==8+80*n,'stride')
    return sh(path)
def count9data(out,lo,hi):
    s=out.splitlines()
    need(s[0].startswith('Seeds ')and len(s)==hi-lo+3,'split days')
    rows=[list(map(int,r.split()))for r in s[1:-1]]
    need([a[0]for a in rows]==list(range(lo,hi+1))and all(len(a)==20 for a in rows)
          and all(a[4]==b[1]for a,b in zip(rows,rows[1:])),'actual days')
    tag=s[-1].split()
    need(tag[::2]==['Cleared','red','tainted','support','terminal'] and len(tag)==10 and int(tag[1])>0 and
         tag[3::2]==['0']*4,'clear')
    return rows,int(tag[1])
def blocks9(key,mode,cut,fn=qbins9):
    build=mode=='mark'
    need(mode in ('test','read','mark'),'mode')
    func,spec,tag,prev,export=fn(key)
    need(not tag and prev and export=='sale','unused check')
    n,m,src,w,seed=program9block(func(spec))
    dates=[0,*cut,n]
    need(all(a<b for a,b in zip(dates,dates[1:])),'coverage')
    dest=HA9/(key+'.entry.json')
    need(not (build and dest.exists()),'frozen')
    py=HA9/(key+'.cpp')
    yl.depositH(py,src.encode(),build)
    t0=time.monotonic();wires=[];entries=[]
    relay=roster9(seed,HA9);who=read(HA9/(seed+'.entry.json'))['wire']
    if not build:need((HA9/(prev+'.entry.json')).exists(),'parent not closed')
    t=loadMask9(prev);need(len(list(yl.pagesH(t)))>=n,'mask extent')
    with tempfile.TemporaryDirectory(dir=HT9)as tmp:
        p=Path(tmp);mask=p/'mask';mask.write_bytes(t)
        a=p/'g';a.write_bytes(w.encode());(p/'g.arm').write_bytes(relay)
        exe=chan.hall.compile(p,src)if mode!='read'else None
        for l,r in zip(dates,dates[1:]):
            f=HA9/(key+f'-{r}.out')
            if mode=='read':
                vid=f.read_bytes().decode()
                K=read(dest)
                active=K['stages'][len(entries)]
                final=active['sha']
            else:
                inlet=p/f'slot{l}'
                try:vid=wsl(exe,a,str(n),str(m),'0','-',mask,str(1+l),str(r),inlet,p/f'slot{r}',timeout=512)
                except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as ex:
                    log=HT9/f'stage-{key}-{time.time_ns()}.log'
                    log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
                    print(log.name,str(ex.stderr)[:200],str(ex.stdout)[-130:],flush=True)
                    raise
                wires.append((p/'g.sold').read_bytes())
            rows,cost=count9data(vid,l+1,r)
            first=rows[0][1];last=rows[-1][4]
            if l:need(first==entries[-1]['last'],'continuity')
            if mode!='read':
                if l:need(step9(inlet,l,first)==entries[-1]['sha'],'intake')
                final=None if r==n else step9(p/f'slot{r}',r,last)
                print(key,l+1,r,round(time.monotonic()-t0,2),cost,first,last,len(wires[-1])//60,flush=True)
            need((final is None)==(r==n)and(not final or len(final)==64),'handoff')
            yl.depositH(f,vid.encode(),build)
            entries.append(dict(lo=l+1,hi=r,first=first,last=last,peak=max(max(a[1:5])for a in rows),
                                hits=cost,report=sh(f),sha=final))
    B=HA9/(key+'.arm.gz')
    if mode!='read':
        v=sort9(b''.join(wires))
        if build and not B.exists():B.write_bytes(gzip.compress(v,compresslevel=4,mtime=0))
        need(v==gzip.decompress(B.read_bytes()),'transcripts')
    v=gzip.decompress(B.read_bytes())
    need(v==sort9(v),'canonical')
    wire=[key,len(v)//60,yl.digestH(v)]
    obj=dict(q=key,n=n,m=m,spec=spec,code=sh(py),world=yl.digestH(w.encode()),prior=prev,priorMask=yl.digestH(t),
           ancestor=who,wire=wire,stages=entries,peak=max(a['peak'] for a in entries),
           summary={'Cleared':sum(a['hits']for a in entries),'red':0,'tainted':0,'support':0,'terminal':0})
    yl.keep(dest,obj,build)
    if mode!='read':
        print('complete',*wire[:2],flush=True)
    return obj
if __name__=='__main__':
    blocks9(sys.argv[2],sys.argv[1],[int(t)for t in sys.argv[3:]])
~~~~~~

<a id="src-h9books-py"></a>
## h9books.py

[回到本节](README.md)

~~~~~~python
"""Both halves of a calendar keep the same block ordering."""
from h9ledger import *
from h9spawn import born9
from h9tail import after9
from h9focus import focus9,sell9
ORIGINS9=[(23,24,'j7'),(25,27,'j7'),(28,30,'j7'),(31,34,'dispatch'),(35,39,'dispatch'),(40,46,'dispatch'),(47,68,'dispatch')]
def booksets9():
    a=baseBook9()
    a['born']=(born9,'13.0',None,None,None)
    for l,r,d in ORIGINS9[1:]:
        k=f'{d}/0/I.78.'
        h=f'.3.0.{l}.{r}'
        f='bw'+str(l)+'b';z='cw'+str(l)+'b'
        a[f]=small9,k+'0'+h+'~3',f,None,None
        a[z]=small9,k+'1'+h+'~7',z,f,None
        a['issue'+str(l)]=trim9,k+'2'+h+'~7',None,z,'sale'
        a['claim'+str(l)]=paired9,'issue'+str(l)+'.122.32',None,None,None
    a.pop('claim47')
    a.pop('claim25')
    a['pc25arcb']=after9,'issue25.71.122.32.0','pc25arcb',None,None
    a['pc25xb']=after9,'issue25.71.122.40.3',None,'pc25arcb',None
    return a
def qbins9(k):return booksets9()[k]
if __name__=='__main__':payer9(sys.argv[1:],qbins9)
~~~~~~

<a id="src-h9cap-py"></a>
## h9cap.py

[回到本节](README.md)

~~~~~~python
"""Observability experiment: separate the risk of the first contact in
the western blind chamber from the threat on the eastern side itself."""
from h9base import *
def visor9(plan):
    # n is total, extend old watch by n-41
    n,m,i,*rest=map(int,plan.split('.'))
    wait=n-23;c=chan.inject
    n,m,s,w,wire=b9.realB('x'+str(wait)+('v'if i&1 else '')+'.'+str(n)+'.'+str(m)+'.3588.1800.0.2059')
    s=c(s,'(chip&&day<=21&&g==2136)',f'(chip&&day<={n-20}&&g==2136)')
    s=c(s,'||(chip&&day<=18);',f'||(chip&&day<={n-23});')
    if i&2:s=standC(s)
    if i&4:s=safeW(tiltL(zeroF(s,7)))
    s=between(s,'    if(chip)census(8,1+day);','    if(!permitted(','''    if(censusActive9){
        if(event)census(0,g);
        if(pocket)census(1,g);
        if(rider)census(2,g);
        if(chip)census(3,g);
        if(x>=150)census(4,g);
        if(g>=2088)census(5,x);
        if(x>=280)census(6,g);
        if(x>=280&&a.charged)census(7,g);
        if(x>=280&&g>=2150)census(8,g);
        if(x>=280&&g>=2160&&a.charged)census(9,g);
    }
    if(event||pocket){early(x,y,q,a);return;}
'''.replace('if(censusActive9)',''))
    if i&8:s=chan.inject(s,'if(event||pocket){','if(event){')
    if rest:
        wire='extend'
        s=chan.inject(s,'t<=28&&z.charged','t<=48&&z.charged')
        s=chan.inject(s,'y>=161&&y<=196','y>=160&&y<=196')
        if rest[0]>0:s=chan.inject(s,'        use(z);req(!rock(x,y),"terrain");',f'''        if(t>{rest[0]})continue;
        use(z);req(!rock(x,y),"terrain");''')
    return n,m,s,w,wire
if __name__=='__main__':batch9(sys.argv[1:],visor9)
~~~~~~

<a id="src-h9contrast-py"></a>
## h9contrast.py

[回到本节](README.md)

~~~~~~python
"""Matched controls. The observer and the search key stay unchanged,
including the extra pointer bit, even when the rule is disabled."""
from h9books import *
from h9true import real9
def earlyBars9():
    y={}
    for k in ['i0','i3','j3','k3','j7','j15']:
        v=list(label9((HT9/(k+'.arm')).read_bytes()))
        y[k]=[min(t for t,*_ in v),min(t for t,x,f,q,u in v if q==0),
              min(t for t,x,f,q,u in v if x==116),min(t for t,x,f,q,u in v if x==116 and u[26])]
    return y
def fluke9():
    log=HT9/'run-pc25b-1798314933401994900.log'
    t=log.read_text(encoding='utf8')
    first=[k.rstrip() for k in t.splitlines() if k and k[0].isdigit()]
    same={}
    for ext in ['bin','out']:
        base=sh(HT9/f'pc25arcb.{ext}')
        need(base==sh(HT9/f'pc25againb.{ext}'),'repeat proposal')
        same[ext]=base
    need('arity'in t and len(first)==52 and first==[k.rstrip()for k in (HT9/'pc25arcb.out').read_text().splitlines()
          if k and k[0].isdigit()],'the failure must have been after the 52nd row')
    return dict(log=sh(log),rows=len(first),replicas=same)
def counter9(tag,act):
    q='g'+str(tag)
    fn,opts,*_=qbins9(q)
    n,m,s,w,r=fn(opts)
    need(r=='extend','root')
    alt=exempt9(opts)
    need(alt[2]!=s and alt[2].replace('(void)has;','if(!has)continue;')==s,'single change')
    good=yl.redH(s);bad=yl.redH(alt[2])
    need(good.encode()==(HA9/(q+'.cpp')).read_bytes()and bad.replace('(void)has;','if(!has)continue;')==good,'same base')
    dest=HA9/(q+'.control')
    if act!='read':
        with tempfile.TemporaryDirectory(dir=HT9)as d:
            u=Path(d);p=u/'g';p.write_bytes(w.encode())
            (u/'g.arm').write_bytes(roster9(r,HA9))
            exe=chan.hall.compile(u,bad)
            try:out=wsl(exe,p,str(n),str(m),'0','-','-',timeout=260)
            except subprocess.CalledProcessError as failure:
                need(failure.returncode==5 and failure.stderr.strip()==f'failed clearance {n} 0 1','missed challenge')
                rows=b9.stripH(q,failure.stdout)
                positive=b9.stripH(q,(HA9/(q+'.out')).read_text())
                need(len(rows)==n-1 and next((a[0]for a,b in zip(rows,positive)if a!=b),None)==n-11,'matched prefix')
                data=dict(name=q,n=n,old=yl.digestH(good.encode()),altered=yl.digestH(bad.encode()),
                         sweep=yl.digestH(failure.stdout.encode()),rejection=failure.stderr.strip(),firstDifference=n-11,unchanged=n-12)
            else:raise ValueError('no alert '+q+' '+out[-40:])
    else:data=read(dest)
    need(data['rejection']==f'failed clearance {n} 0 1'and data['old']==sh(HA9/(q+'.cpp')) and
         data['altered']==yl.digestH(bad.encode()) and data['unchanged']==n-12 and data['firstDifference']==n-11,'record')
    yl.keep(dest,data,act=='mark')
    if act!='read':print(q,data['rejection'],flush=True)
    return data
def experiments9(act='read'):
    pair=real9()
    yl.keep(HA9/'real.json',pair,act=='mark')
    earlier=fluke9()
    return dict(controls=pair,debug=earlier,changed=[counter9(k,act)for k in range(1,8)])
if __name__=='__main__':
    if sys.argv[1]=='debug':print(fluke9(),earlyBars9())
    else:print(len(experiments9(sys.argv[1])['changed']))
~~~~~~

<a id="src-h9divide-py"></a>
## h9divide.py

[回到本节](README.md)

~~~~~~python
"""Revisit the original, deliberately large group without relying on a
timeout retry. The failed batch had already finished five of six days;
split the SAME automaton by day and the next starting slab by chunks.
The 32M single-read and 512-second caps stay in force. No retry loop."""
from h9bids import *
def parts9(s):
    # Original intake: <32M in a single span. Allow TWO disjoint
    # bounded spans in the contiguous file, retaining the exact same order.
    return between(s,'        uint32_t start[2];restore.read','    }\n    for(day=1;day<open;',r'''        uint32_t start[2];restore.read((char*)start,8);
        req(restore.good()&&start[0]+1==unsigned(open)&&start[1]>0,"intake");
        const unsigned one=20000000, first=min(one,start[1]), second=start[1]-first;
        req(first<32000000 && second<=one && second<32000000,"two intakes");
        src->wipe();src->z.resize(start[1]);
        restore.read((char*)src->z.data(),sizeof(Spot)*first);
        req(restore.good(),"first page");
        if(second)restore.read((char*)(src->z.data()+first),sizeof(Spot)*second);
        req(restore.good()&&restore.peek()==EOF,"checkpoint");
''')
def splitCheck9(mode='read',repeat=0):
    fn,spec,_,prev,_=qbins9('issue40')
    n,m,s,w,c=program9block(fn(spec))
    need((HA9/'issue40.cpp').read_bytes()==s.encode(),'original failed source')
    src=parts9(s)
    need(src.replace('restore.read((char*)(src->z.data()+first),sizeof(Spot)*second);',';')!=src,'two pages')
    probe=HT9/'stage-issue40-1798316517884573900.log'
    first=[list(map(int,k.split()))for k in probe.read_text().splitlines()if k and k[0].isdigit()]
    need([k[0]for k in first]==[23,24,25,26,27] and 'timed out after 512' in probe.read_text(),'failure')
    start=HT9/'h40022.relay'; h0='bff691b56974800de9359d9aace0cabadf1c780cd612ac90de882236895c513f'
    cuts=[22,24,26,28]
    name=f'half{repeat}'
    track=HA9/(name+'.repair')
    save=mode=='mark'
    need(mode in ('mark','read','test')and (not save or not track.exists()),'trial')
    if mode=='read':
        v=read(track)
        need(v['original']==sh(probe) and v['sha']==yl.digestH(src.encode())and
             v['first']==h0 and v['counters'][:5]==first and v['counters'][5][0]==28,'replay')
        return v
    need(step9(start,22,first[0][1])==h0,'source checkpoint mismatch')
    birth=roster9(c,HA9)
    mask=loadMask9(prev)
    joint=[];edges=[];u=start;now=time.monotonic()
    with tempfile.TemporaryDirectory(dir=HT9)as tmp:
        p=Path(tmp);a=p/'g';a.write_bytes(w.encode());(p/'g.arm').write_bytes(birth)
        z=p/'label';z.write_bytes(mask)
        exe=chan.hall.compile(p,src)
        for l,r in zip(cuts,cuts[1:]):
            new=p/f'roll{r}'
            try:vid=wsl(exe,a,str(n),str(m),'0','-',z,str(l+1),str(r),u,new,timeout=512)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as e:
                loc=HT9/f'half-{repeat}-{time.time_ns()}.log'
                loc.write_text(str(e)+'\n'+str(e.stdout)+'\n'+str(e.stderr));raise
            data,hits=count9data(vid,l+1,r)
            need(not (p/'g.sold').read_bytes(),'no early articles')
            sums=joint[-1][15:] if joint else [0]*5
            for v in data:
                v[15:]=[t+x for t,x in zip(sums,v[15:],strict=True)]
                if joint:need(v[1]==joint[-1][4],'batch')
                joint.append(v)
            need(joint[:5]==first[:min(len(joint),5)],'original day headers and all counters')
            hs=step9(new,r,joint[-1][4])
            edges.append([l+1,r,hits,joint[-1][4],hs])
            print(name,l+1,r,hits,hs[:14],round(time.monotonic()-now,1),flush=True)
            if u!=start:u.unlink() # disposable previous page after SHA/reload
            u=new
    obj=dict(original=sh(probe),old=yl.digestH(s.encode()),sha=yl.digestH(src.encode()),first=h0,stages=edges,counters=joint)
    yl.keep(track,obj,save)
    return obj
if __name__=='__main__':
    a=sys.argv[1]
    for w in sys.argv[2:]:
        print(splitCheck9(a,int(w))['stages'][-1],flush=True)
~~~~~~

<a id="src-h9elbow-py"></a>
## h9elbow.py

[回到本节](README.md)

~~~~~~python
"""Refine the map *after* the last upward passage. Time-of-sale bins
ensure a later, faster projection doesn't retroactively enhance a day-12 handoff."""
from h9roof import *
def elbow9(plan):
    n,f,d,*args=map(int,plan.split('.'))
    s=physical9(b9.screenUpperB(1),3);c=chan.inject
    if f&1:
        s=c(s,'    return key;',r'''    if(x<=270){
        key|=K(a.heat>0)<<58;
        key|=K(bool(a.high))<<59;
        key|=K(bool(a.peg))<<60;
        key|=K(bool(a.half||a.jump))<<37;
        key|=K(a.d>=0)<<54;
    }
    return key;''')
    if f&2:
        s=c(s,'    return key;',r'''    if(y>=29&&y<=71){
        key|=K(clamp((int(a.r)-2600)/1200,0,9))<<42;
        key|=K(a.d>=0)<<54;
        key|=K(bool(a.attack))<<48;
    }
    return key;''')
    if f&4:
        s=c(s,'    return key;',r'''    if(x>=213){
        key|=K(min(12,int(a.clk)))<<38;
        key|=K(a.leg)<<56;
    }
    return key;''')
    s=b9.catalogB(s,d)
    if f&8:s=c(s,'    auto [it,b]=books.emplace(k,TabB{day,a});',r'''    k=x+(K(y)<<9)+(K(q)<<17)+(K(a.clk)<<21)+(K(a.mark)<<25)
        +(K(a.high)<<26)+(K(a.attack>0)<<30)+(K(a.jump)<<31)+(K(day)<<35)
        +(K(a.d>=0)<<41)+(K(min(30,max(0,int(a.r)+599)/600))<<42)
        +(K(min(15,max(0,int(a.u)+899)/900))<<47);
    auto [it,b]=books.emplace(k,TabB{day,a});''')
    return n,(args+[0])[0],s,b9.tilesB(),None
if __name__=='__main__':
    for k in sys.argv[1:]:
        if ':'in k:tap9(k,elbow9,'o')
        ledg9(k.split(':')[0])
~~~~~~

<a id="src-h9false-py"></a>
## h9false.py

[回到本节](README.md)

~~~~~~python
"""A genuine single-change control. A valid follow reference is still
written, expired, and retained in the exact same projection, just ignored
when granting the last eleven displacements."""
from h9pocket import *
def exempt9(k):
    n,m,s,w,a=funnel9(k)
    return n,m,chan.inject(s,'            if(!has)continue;','            (void)has;'),w,a
if __name__=='__main__':batch9(sys.argv[1:],exempt9)
~~~~~~

<a id="src-h9fare-py"></a>
## h9fare.py

[回到本节](README.md)

~~~~~~python
"""Fiscal dimensions are checked separately from the movement code.
A call to this module on its own is a counterfactual, not an award."""
from h9base import *
def horizons9():
    cam=cert('cam9')
    v=cam['barrier']['need']
    need(len(v)==33 and all(a>=b for a,b in zip(v,v[1:])),'terminal barrier')
    need(v[12]>=2135 and v[9]>=2147 and v[32]>2042 and v[13]>2130 and v[29]>2064,'after a rebuild')
    need(cam['reset']['initial']==[3608,-2040] and cam['reset']['changes']==[[3872,-2128],[3608,-2040]]
          and cam['reset']['locations']==7904,'reset points')
    need(cam['other']['retake'][-1]==2032 and cam['other']['retake'][19]==2027,'low recrossing')
    # R: no motor displacement for eighteen reads; plateau 1928.
    R=[1930+5*d for d in range(19)]
    need(R[-2]<2032 and R[-2]<2019 and R[-1]<2032 and 24+19==43,'R')
    # Stronger clock prior to passenger, over rounded vertical potential.
    tight=[1930*1000+4001*d for d in range(19)]
    need(tight[-1]<2019000 and R[-2]<2032,'dormant')
    q=source9()
    need(q['prices']==[191,191,218,218,255,222]and q['local']==111,'prices')
    need(q['word']==b9t.first9()and cert('shuttle10')['allReturns']==199,'guard')
    return dict(cross=q['word'],R=R,apron=tight,barrier=v)
def cost9(direct=123,paid=14):
    parent=predecessor9()
    q=source9();basis=horizons9()
    other=q['word']['charges']
    # In a direct word with two resets, take the last west 9 and rebuild
    # time again; an origin change caused by a transfer must still be paid.
    reset=[69+26+33,69+paid+26+14,92+26+8]
    first=min(direct,min(reset))+80
    cold=4*37+(12-2)+(21-2)+min(26,30-2)
    lifted=40+(min(69,26+51)-2)
    lower=[first,cold,lifted+3*37+(16-2),lifted+3*37+(12-2),
           lifted+4*37,6*37+min(12-2,69-2)]
    old=q['prices']
    need(all(p>=r for p,r in zip(lower,old,strict=True)),'do not lose old tenders')
    tail=[199 if k in ('direct','cold')else 174 for k,v in other]
    both=[p+u for p,u in zip(lower,tail,strict=True)]
    gain=min(both)-min(q['through11'])
    need(gain==min(lower)-min(old),'charge')
    arms=[row[:] for row in parent['arms']]
    # Only change the undisputed ordinary column; do not infer exemptions elsewhere.
    tailRest=169+288+47
    need(arms==[[894,939,1044,1079,1050,1229,1032],[962,1007,1112,1015,986,1165,968]]
         and arms[0][0]==min(q['through11'])+tailRest,'old split')
    arms[0][0]+=gain
    t=parent['bill'];start=t['first9']
    f=[min(lower),t['segment'][1]]
    fork=[start+j for j in f]
    low,west=[start+min(j) for j in arms]
    need(low==t['lower']+gain and low==start+min(both)+tailRest and west==2613,'minimum')
    tx=dict(t,segment=f,fork=fork,after9=list(map(min,arms)),lower=low,ms=17*low,gap=2887-low)
    off=[[a,b,p+gain*int(a=='9'),r,d-gain*int(a=='9')]for a,b,p,r,d in parent['official']]
    need([sum(t[k] for t in off)for k in (2,3,4)]==[low,2887,2887-low],'reference')
    return dict(basis=basis,reset=reset,lower=lower,tail=tail,to11=both,delta=gain,
        prior=t,arms=arms,bill=tx,official=off,recorded=parent['recorded'],gameAdvanced=False)
if __name__=='__main__':
    print('sensitivity only')
    for n in range(120,126):
        try:v=cost9(n);print(n,v['delta'],v['lower'],v['to11'])
        except Exception as ex:print(type(ex),str(ex)[:120]);raise
~~~~~~

<a id="src-h9focus-py"></a>
## h9focus.py

[回到本节](README.md)

~~~~~~python
"""Spend resolution at the mouth of the moving column, not at every coordinate."""
from h9shift import *
def stair9(s,group):
    c=chan.inject
    if group&1:s=c(s,'    return key;',r'''    if(x>=181&&y<=92){
        key|=K(min(11,int(a.clk)))<<38;
        key|=K(min(22,max(0,int(a.r)+239)/240))<<42;
        key|=K(a.i1+2*a.leg)<<55;
    }
    return key;''')
    if group&2:s=c(s,'    return key;',r'''    if(x<181||y>92){
        key|=K(min(5,int(a.clk)/2))<<39;
        key|=K(min(5,max(0,int(a.r)+359)/360))<<42;
    }
    return key;''')
    if group&4:s=c(s,'    return key;',r'''    if(x>=125&&y<=115){
        key|=K(bool(a.grace))<<48;
        key|=K(bool(a.jump))<<37;
        key|=K(a.d>=0)<<47;
        key|=K(a.i1+2*a.leg)<<55;
    }
    return key;''')
    if group&8:s=c(s,'    return key;',r'''    if(x>=77&&x<=230){
        key|=K(bool(a.refund))<<52;
        key|=K(a.high>0)<<60;
        key|=K(bool(a.attack))<<61;
        key|=K(min(5,max(0,int(a.r)+359)/360))<<42;
    }
    return key;''')
    return s
def focus9(plan):
    k,p=plan.split('-',1)
    n,m,s,w,z=small9(p)
    return n,m,stair9(s,int(k)),w,z
def sell9(plan):
    k,p=plan.split('-',1)
    n,m,s,w,z=trim9(p)
    return n,m,stair9(s,int(k)),w,z
if __name__=='__main__':
    for k in sys.argv[1:]:
        if k.startswith('!'):tap9(k[1:],focus9,k.split(':')[0][-1])
        else:pilot9(k,sell9);offerings(k.split(':')[0])
~~~~~~

<a id="src-h9invoice-py"></a>
## h9invoice.py

[回到本节](README.md)

~~~~~~python
"""Date-indexed deliveries into a single backwards price. Input time
pins the day of birth, not a demand for equal-value tails."""
from h9pocket import *
def inject9(s):
    s=between(s,'void launch(string path){','#ifndef PROFILE',r'''struct Cargo { int x,y,q; Sky a; };
vector<Cargo> delivered[66];
int lastBirth=0;
void launch(string path){
    ifstream f(path,ios::binary);req(f.good(),"priming");
    unsigned count=0;
    int t;K key;Sky z{};
    while(f.read((char*)&t,4)){
        f.read((char*)&key,8);f.read((char*)&z,48);req(f.good(),"wire");
        req(t>=69&&t<=81&&z.charged&&z.ax==1800&&z.ay==1800&&!z.heat&&!z.fuel&&!z.peg,"ticket");
        int x=X(key),y=Y(key),q=phase(key);
        req(x>=36&&x<=71&&y>=160&&y<=196,"reservation");
        use(z);req(!rock(x,y),"terrain");
        int j=t-68;
        delivered[j].push_back({x,y,q,z});lastBirth=max(lastBirth,j);
        count++;
    }
    req(f.eof()&&count,"passengers");
    cout<<"Seeds "<<count<<endl;
}
void introduce(){
    for(auto &unit:delivered[day]){
        inlet=0;
        src->put(address(unit.x,unit.y,unit.q,unit.a,0),unit.a,0);
    }
}
''')
    a=s.index('struct Cargo {')
    d=s.index('void launch(string path){',a)
    p=s.index('void settle(')
    s=s[:p]+s[a:d]+s[p:a]+s[d:]
    s=chan.inject(s,'        if(history)record();','        introduce();\n        if(history)record();')
    # In proof runs insertion of later independent input sources never
    # needs a predecessor address. The first packet may be later than 1.
    s=chan.inject(s,'        if(dst->z.empty()&&!recordArcs)break;',
               '        if(day>=lastBirth&&dst->z.empty()&&!recordArcs)break;')
    return s
def paired9(plan):
    source,fee,flags,*more=plan.split('.')
    n=int(fee)-68
    n,m,s,w,_=funnel9(str(n)+'.0.'+flags)
    s=inject9(s)
    return n,int(more[0]) if more else m,s,w,source
def upper9(plan):
    name,n,f,*rest=plan.split('.')
    n,m,s,w,_=funnel9(n+'.0.'+f)
    return n,int(rest[0]) if rest else m,s,w,name
if __name__=='__main__':
    for t in sys.argv[1:]:
        if ':'in t:
            name=t.split(':')[0]
            tap9(t,upper9 if t.startswith('u')else paired9,name[-1])
        else:name=t
        a=report9(name)
        print(name,len(a),max((r[0]for r in a),default=0),sorted(set(r[1]for r in a)),[max((r[j]for r in a),default=0)for j in [3,5,6,9,13,15]])
~~~~~~

<a id="src-h9joint-py"></a>
## h9joint.py

[回到本节](README.md)

~~~~~~python
"""Verify that no budget gap was created at any interface."""
from h9audit import *
def priceLadder9(d):
    votes=[]
    for day,v in enumerate(SLAB9,73):
        name='g'+str([1,7,2,6,5,3][day-73])
        spec=str(122-day)+'.'+str(v)+'.32'
        body=d[name]
        need(body['n']+day==122 and body['spec']==spec and not body['summary']['terminal']
             and not body['prior'] and body['ancestor']==d['extend']['wire'],'admission')
        votes.append([day,v,name,body['n']+1])
    for name,low,high,n,arm in [('uproof',79,80,43,'bridge'),('g10',81,91,41,'extend')]:
        v=d[name]
        need(v['n']==n and v['ancestor']==d[arm]['wire'] and not v['summary']['terminal']
             and not v['prior'] and high-43<=d[arm]['n'] and n+low==122,'late')
        votes.append([low,0,name,n+1])
    need(cert('cam9')['receivers'][6][:5]==[35,3868,2063,32767,3109]and 92+36>=123,'old')
    # The credited speed is the positive projected part only.
    # A real post-camera velocity is at most rho+1/2. Lowering
    # the date and then granting the old slab cannot exclude a success.
    need(all(v<=w for v,w in zip(SLAB9,SLAB9[1:])),'monotone')
    need(all(day+n==123 for day,v,k,n in votes),'day cover')
    return votes
def support9(d):
    out=[];tail=set();stamps=set()
    for k,v in d.items():
        f=(HA9/(k+'.cpp')).read_text(encoding='utf8')
        stamps.add(between9(f,'unsigned stamp(','bool permitted('))
        if not v.get('prior'):continue
        p=v['prior']
        need(p in d and p!=k,'source')
        a=d[p]
        need(a['summary']['terminal'] and a['summary']['red'] and a['world']==v['world'] and
             a['summary']['support']==a['masks'][p][2] and a['n']>=v['n'],'working projection')
        if 'stages' in v:
            need(a['masks'][p][1]==v['priorMask'],'staged colors')
        else:need(v['masks'][p]==a['masks'][p],'color mask')
        out.append([p,k,a['n'],v['n'],a['summary']['support'],a['summary']['terminal']])
        tail.add(p)
    need(len(stamps)==1 and tail=={k for k,v in d.items() if v['summary']['terminal']},'observations')
    for k in d:
        seen={k}
        while (k:=d[k]['prior']):
            need(k not in seen,'circular mask')
            seen.add(k)
    return out
def between9(doc,start,stop):
    i=doc.index(start)
    return doc[i:doc.index(stop,i)]

def auction9(d,groups):
    # calendar identity checked on generated machine. Each last-stage export
    # either meets the six monotone thresholds or goes to an actual buyer.
    dateTag='constexpr int capR[]={'+','.join(map(str,SLAB9))+'};'
    def rate(name,lo,hi,origin,extra,store):
        f=(HA9/(name+'.cpp')).read_text()
        q=d[name];v=extra+lo
        need(q['n']==78-v and f.count(dateTag)==1 and f'int j=day+{v}-73;' in f and
            f'if(j<0||speed>6*capR[j])' in f,'prices '+name)
        if origin:
            need(f'constexpr int origin={lo},latest={hi},pathB[]'in f and
                 q['ancestor'][0]==origin,'time class '+name)
            source=roster9(origin,b9.BA if origin in ('coldR','coldI')else HA9)
            num=sum(lo<=t<=hi for t,*_ in label9(source))
            r=(HA9/(name+(f"-{q['stages'][0]['hi']}"if 'stages'in q else'')+'.out')).read_text().splitlines()[0].split()
            need(num and r[:2]==['Seeds',str(num)],'actual census '+name)
        else:
            need(q['ancestor'] is None,'cold')
            num=0
        if store:
            need(q['wire']and not q['summary']['terminal']and f'int t=max(69,day+{v});'in f,'full exports')
        else:need(q['wire']==None and not q['summary']['terminal'],'no exceptional transfer')
        return [name,num,v,q['n']]
    cold=[rate('cf2b',0,0,None,0,False),rate('wR',0,0,None,24,False)]
    ordinary=[];after=[];rows=[]
    for l,h,_ in ORIGINS9:
        name,inp,buyers=groups[l]
        v=rate(name,l,h,inp,0,True)
        ordinary.extend(range(l,h+1));q=d[name];z=articles9(name)
        need((not buyers)==(not z),'supply and demand '+name)
        for i,k in enumerate(buyers):
            b=d[k];f=(HA9/(k+'.cpp')).read_text()
            j=122-b['n']
            need(b['ancestor']==q['wire']and z[0][0]>j and f'int j=t-{j};'in f and
                 int(seeds9(k)[1])==q['wire'][1]and bool(i)==bool(b['prior']),'consumer '+k)
            need(not b['prior'] or b['prior']==buyers[i-1],'adjacent')
            need((i+1<len(buyers))==bool(b['summary']['terminal']),'last layer')
        rows.append(dict(arm=[l,h,inp],times=v,output=z,steps=buyers))
    for l,h,k in [(17,20,'w17a'),(21,24,'w21a'),(25,33,'w25'),(34,44,'w34')]:
        after.extend(range(l,h+1))
        cold.append(rate(k,l,h,'coldR',24,False))
    need(ordinary==list(range(23,78-10+1))and after==list(range(17,54-10+1)),'all activation dates')
    return dict(groups=rows,staticAndR=cold)
def primary9(d,groups):
    main=list('g1 g2 g3 g4 g5 g6 g7 g10 uproof'.split())+[bid[0]for _,_,bid in groups.values()if bid]
    for name in main:
        f=(HA9/(name+'.cpp')).read_text()
        n=d[name]['n']
        need(f'bool pocket=(rider&&day<={n-23})||(chip&&day<={n-20}&&g==2136)' in f and
            f'||(chip&&day<={n-23});' in f and f'if(day>={n-11})'in f and
            'if(!has)continue;' in f and 'if(x==44||x==76)s.peg=13;' in f and
            'x<=84?min(g+1,2126):g+1'in f,'eligibility '+name)
    witness=shadows9(main)
    for name,t,w,*_ in witness:
        p=('tray'if w==3 else 'car')+str(t)
        v=d[p]
        need(v['n']==t and not v['summary']['terminal']and not v['prior']and v['world']==d[name]['world'],'secondary')
    hist=[]
    for w in (0,1,3):
        for t in sorted({x[1]for x in witness if x[2]==w}):
            lines=[v[3:]for v in witness if v[1:3]==[t,w]]
            hist.append([w,t,len(lines),sum(x[0]for x in lines),*list(map(max,zip(*lines)))[1:]])
    return dict(summary=hist,sensors=witness,fresh=main)
~~~~~~

<a id="src-h9launch-py"></a>
## h9launch.py

[回到本节](README.md)

~~~~~~python
"""A/B response. Isolating a latching velocity before mixing kinematics.
A stripe without a sign keeps an independent floor possibility for every
quick ascent. Does resolving the pay/stop distinction actually delay contact?"""
from h9base import *
def physical9(s,flags):
    if flags&1:s=safeW(tiltL(zeroF(s,3)))
    if flags&2:s=standC(s)
    return s
def scope9(s,key,stop=40):
    r=''
    if key&1:r+='''        key|=K(a.d>=0)<<47;
        key|=K(bool(a.leg))<<54;\n'''
    if key&2:r+='''        if(!dash(q))key|=K(min(15,(max(0,-int(a.d))+899)/900))<<42;
        key|=K(a.high)<<58;\n'''
    if key&4:r+='''        key|=K(bool(a.wr[0]))<<32;
        key|=K(bool(a.wl[0]))<<33;
        key|=K(bool(a.refund))<<52;
        key|=K(min(15,(max(0,int(a.r))+179)/180))<<38;\n'''
    if key&8:r+='''        key|=K(a.hop>0)<<55;
        key|=K(a.jump)<<34;
        key|=K(a.attack>0)<<48;\n'''
    return chan.inject(s,'    return key;',f'''    if(day<={stop}&&x<=124&&y>=68){{
{r}    }}
    return key;''') if r else s
def early9(plan):
    arm,n,f,key,*args=plan.split('.');n=int(n)
    drop=arm.endswith('d')
    if drop:arm=arm[0]
    m=0 if not args else int(args[0])
    s=b9.slideB(b9.coldB('C',arm))
    s=scope9(physical9(s,int(f)),int(key),int(args[1])if len(args)>1 else n)
    if drop:
        s=chan.inject(s,'    if(y>=230)return;',r'''    if(y>196&&x>=164)return;
    if(y>=230)return;''')
        s=chan.inject(s,'    if(x>=333||(false)){early(x,y,q,a);return;}',r'''    if(x>=333)return;''')
    return n,m,s,b9.tilesB(),None
def stats9(tag):
    z=list(label9((HT9/(tag+'.arm')).read_bytes()))
    def cost(f):return min((t for t,x,y,q,v in z if f(x,y,q,v)),default=0)
    print(tag,len(z),max(t for t,*a in z),min(t for t,*a in z),
          cost(lambda x,y,q,v:q==0),cost(lambda x,y,q,v:v[26]),
          cost(lambda x,y,q,v:x==116),cost(lambda x,y,q,v:x==116 and v[26]),
          cost(lambda x,y,q,v:y<=100),cost(lambda x,y,q,v:x>=115 and y<=101))
if __name__=='__main__':
    for j in sys.argv[1:]:
        if ':'in j:tap9(j,early9,'o')
        stats9(j.split(':')[0])
~~~~~~

<a id="src-h9ledger-py"></a>
## h9ledger.py

[回到本节](README.md)

~~~~~~python
"""Each dependence in the harbor DAG is either a colored necessary
history or a complete byte-sorted transmission, never a good example."""
from h9elbow import *
from h9spur import *
from h9shift import *
from h9invoice import *
from h9false import *
def slot9(q):
    return baseBook9()[q]
def baseBook9():
    q={}
    def sides(job,k,v,stamp,typ='arm',back=None):
        q[job]=(k,v,stamp,back,typ)
    for name,k in [('j7','I.30.3.7'),('dispatch','Id.68.3.0')]:
        sides(name,early9,k,None)
    sides('extend',cap9,'48.0.3',None)
    sides('bridge',elbow9,'37.3.37',None)
    for j,(n,v) in enumerate(((49,740),(47,820),(44,1020),(40,0),(45,930),(46,880),(48,780)),1):
        sides('g'+str(j),funnel9,f'{n}.{v}.32',None,None)
    sides('g10',funnel9,'41.0.32',None,None)
    sides('uproof',upper9,'bridge.43.32',None,None)
    for d in range(23,28):
        sides('car'+str(d),car9,f'{d}.130.2117',None,None)
    a='I.78.'
    for k,j,p in [('fixcoldb',0,None),('cf1b',1,'fixcoldb'),('cf2b',2,'cf1b')]:
        sides(k,small9,'old/0/'+a+f'{j}.3.0~1',k if j<2 else None,None,p)
    for k,j,p in [('rev22b',0,None),('hot22b',1,'rev22b'),('hot22zb',2,'hot22b')]:
        sides(k,small9,'old/0/'+a+f'{j}.3.0.22.24~'+('3' if j==0 else '7'),k,None,p)
    sides('issue23',trim9,'j7/2/I.78.2.3.0.23.24~7',None,'sale','hot22zb')
    sides('claim23',paired9,'issue23.122.40',None,None)
    for n in range(23,27):sides('tray'+str(n),tray9,str(n),None,None)
    sides('wR',small9,'old/0/R.54.0.3.0~1',None,None)
    for lo,hi,i,t in [(17,20,1,'w17a'),(21,24,0,'w21a'),(25,33,0,'w25'),(34,44,0,'w34')]:
        sides(t,small9,f'old/0/R.54.{i}.3.0.{lo}.{hi}~3',None,None)
    return q
def sort9(b):
    need(not len(b)%60,'wire width')
    return b''.join(sorted(b[i:i+60]for i in range(0,len(b),60)))
def check9(key,act='read',fn=slot9,timeout=526):
    need(act in ('test','mark','read'),'mode')
    engine,spec,tag,prev,send=fn(key)
    n,m,s,g,arm=engine(spec)
    red=yl.redH(s)
    # Static cuts and priced releases entering at different times use
    # different address representations. Earlier timed masks never
    # go on independent, late arrival inventories.
    stamp=HA9/(key+'.entry.json')
    save=act=='mark'
    need(not save or not stamp.exists(),'sealed '+key)
    path=HA9/(key+'.cpp');desc=HA9/(key+'.out')
    yl.depositH(path,red.encode(),save)
    masks={};new=old=None
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=HT9)as temp:
        d=Path(temp);f=d/'g';f.write_bytes(g.encode())
        def mask(k):
            if not k:return '-'
            file=HA9/(k+'.gz');copy=d/(k+'.label')
            if save and k==key and not file.exists():
                b=(HT9/(tag+'.bin')).read_bytes()
                file.write_bytes(gzip.compress(b,compresslevel=3,mtime=0))
            b=gzip.decompress(file.read_bytes())
            pages=list(yl.pagesH(b))
            need(len(pages)>=n and pages[-1][0]==0,'dimension')
            copy.write_bytes(b)
            masks[k]=[sh(file),sh(copy),sum(t for t,*_ in pages)]
            if k!=key:
                h=read(HA9/(k+'.entry.json'))
                need(h['masks'][k]==masks[k]and h['summary']['terminal']>0 and
                     h['world']==sh(f) and h['n']==len(pages),'prior')
            return copy
        params=[f,str(n),str(m),'0',mask(key if tag else None),mask(prev)]
        feed=d/'g.arm'
        if arm:
            base=b9.BA if arm in ('coldR','coldI')else HA9
            b=roster9(arm,base)
            old=[arm,len(b)//60,yl.digestH(b)]
            feed.write_bytes(b)
        if act=='read':
            out=desc.read_bytes().decode()
        else:
            try:
                exe=chan.hall.compile(d,red)
                out=wsl(exe,*params,timeout=timeout)
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
                path0=HT9/f'failed-{key}-{time.time_ns()}.log'
                path0.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
                print(path0.name,str(exc.stderr)[:300],str(exc.stdout)[-156:]);raise
        if send:
            book=HA9/(key+'.arm.gz')
            if act!='read':
                data=sort9((d/'g.sold'if send=='sale'else feed).read_bytes())
                if save:
                    need(data==sort9((HT9/(key+'.arm')).read_bytes()),'wire order '+key)
                    if not book.exists():book.write_bytes(gzip.compress(data,compresslevel=5,mtime=0))
                need(gzip.decompress(book.read_bytes())==data,'table '+key)
            b=gzip.decompress(book.read_bytes())
            need(b==sort9(b),'order')
            new=[key,len(b)//60,yl.digestH(b)]
    obj=b9.decodeP(key,n,s,m,prev,masks,red,g,out,bool(tag))
    if save and tag:
        need(b9.stripH(key,out)==b9.stripH(tag,(HT9/(tag+'.out')).read_text()),'reversed')
    need(obj['peak']and (obj['summary']['terminal']>0)==bool(tag),'result')
    obj.update(wire=new,ancestor=old,spec=spec)
    yl.depositH(desc,out.encode(),save)
    yl.keep(stamp,obj,save)
    if act!='read':print(key,round(time.monotonic()-start,2),obj['summary']['Cleared'],obj['summary']['terminal'],0 if not new else new[1],flush=True)
    return obj
def payer9(argv,fn=slot9):
    act,*names=argv
    for k in names:check9(k,act,fn)
if __name__=='__main__':payer9(sys.argv[1:])
~~~~~~

<a id="src-h9motor-py"></a>
## h9motor.py

[回到本节](README.md)

~~~~~~python
"""Experiment on a *necessary* contact: touching the destination face
is not enough. Keep the source side separate from the displacement paid."""
from h9bar import *
def right9(s,laws):
    c=chan.inject
    if laws&1:
        s=c(s,'    if(y>=230)return;',r'''    if(y>196&&x>=164)return;
    if(y>=230)return;''')
    if laws&2:
        s=c(s,'    if(!hit&&!poke&&!(tow&&dx)){',r'''    if(y>74){
        if(x==motor+28)hit=false;
        if(x==former-4&&q!=C&&q!=N)hit=false;
        if(y>=118&&!p.leg)hit=false;
    }
    if(!hit&&!poke&&!(tow&&dx)){''')
        s=c(s,'    int direct=hit?dx:0;',r'''    int direct=hit?dx:0;
    if(y>74&&x>=former+28&&hit)direct=motor+28-x;''')
    if laws&4:
        s=c(s,'    return key;',r'''    if(x>=140&&y>=40&&y<=116){
        key|=K(bool(a.heat))<<58;
        key|=K(bool(a.peg))<<59;
        key|=K(a.d>=0)<<47;
        key|=K(bool(a.wr[0]))<<32;
    }
    return key;''')
    if laws&8:
        s=c(s,'    return key;',r'''    if(x>=175&&y>=27&&y<=88){
        key|=K(min(5,max(0,int(a.r)+149)/900))<<49;
        key|=K(bool(a.high))<<60;
        key|=K(a.d>=0)<<47;
    }
    return key;''')
    if laws&16:
        s=c(s,'    return key;',r'''    if(x>=77&&y>=50&&y<=122){
        key|=K(min(11,int(a.clk)))<<38;
        key|=K(bool(a.jump))<<37;
        key|=K(bool(a.high))<<60;
    }
    return key;''')
    return s
def ask9(plan):
    a,k=plan.split('~');f=int(k)
    n,m,s,w,wire=cheap9(a)
    if wire:s=right9(s,f)
    elif f&1:s=right9(s,1)
    return n,m,s,w,wire
def prices9(plan):
    p,goal=plan.split('=')
    n,m,s,w,z=ask9(p)
    ns=p.split('~')[0].split('.')
    offset=(int(ns[5])if z else 0)+(24 if ns[0]=='R'else 0)
    price=list(map(int,goal.split('_')))
    t,*speeds=price
    need(n+offset<=t+len(speeds)-1,'all slots')
    h=','.join(str(x)for x in speeds)
    s=chan.inject(s,'    if(x>=333||(false)){early(x,y,q,a);return;}',r'''    if(x>=333){
        int j=day+OFFSET-TZERO;
        constexpr int capR[]={PRICES};
        int speed=max(int(a.r),int(a.wr[0]));
        if(j<0||speed>6*capR[j])early(x,y,q,a);
        return;
    }'''.replace('OFFSET',str(offset)).replace('TZERO',str(t)).replace('PRICES',h))
    return n,m,s,w,z
if __name__=='__main__':
    for k in sys.argv[1:]:tap9(k,prices9 if '='in k else ask9,k.split(':')[0][-1])
~~~~~~

<a id="src-h9offer-py"></a>
## h9offer.py

[回到本节](README.md)

~~~~~~python
"""Send whole terminal bundles at their actual relative price; no speed
limits are used on the supply below, except as a proven alternative acceptance."""
from h9motor import *
SLAB9=[740,780,820,880,930,1020]
def port9(k,scope=0):
    spec,law=k.split('~')
    seed=spec.split('.')
    start=int(seed[5]) if len(seed)>5 else 0
    if seed[0]=='R':start+=24
    b,m,s,w,z=prices9(k+'=73_'+'_'.join(map(str,SLAB9)))
    # No classifier on exit articles: emit raw until last join.
    s=chan.inject(s,'    if(x>=405){early(x,y,q,a);return;}\n    if(y>196',r'''    if(x>=405){early(x,y,q,a);return;}
    if(y>196''')
    s=chan.inject(s,'void settle(int x,int y,int q,Sky a){',r'''struct Item{int first;Sky cap;};
unordered_map<K,Item> sold;
void offers(string path){
    ofstream file(path,ios::binary);req(file.good(),"before cut");
    for(auto &p:sold){
        auto &z=p.second;
        file.write((char*)&z.first,4);
        file.write((char*)&p.first,8);
        file.write((char*)&z.cap,48);
    }
    req(file.good(),"offers");
}
void emit9(int x,int y,int q,Sky a){
    int t=max(69,day+BASE9);
    req(x>=333,"range");
    census(0,x);census(1,2088-y);census(2,max(int(a.r),int(a.wr[0])));
    if(a.heat)census(3,a.heat);
    if(a.wr[0]||a.wl[0])census(4,1);
    if(y<27||y>48||x>370)return; // separate universal cover
    x=max(36,x-304);y+=136;
    a.r=cap(a.r+3);a.l=cap(a.l+3);
    a.u=min<int>(14400,a.u+30);a.d=min<int>(14400,a.d+30);
    a.zeroX();a.zeroY();a.either();a.zap();
    a.kick&=127;a.charged=1;a.grace=0;
    K k=x+(K(y)<<9)+(K(q)<<17)+(K(a.clk)<<21)+(K(a.mark)<<25)+(K(t)<<26)
        +(K(a.high)<<33)+(K(a.attack>0)<<37)+(K(bool(a.jump))<<38);
    auto [it,newest]=sold.emplace(k,Item{t,a});
    if(!newest){
        auto &z=it->second.cap;
        req(it->second.first==t&&z.mark==a.mark&&z.clk==a.clk,"time projection");
        z.join(a);
    }
}
void settle(int x,int y,int q,Sky a){'''.replace('BASE9',str(start)))
    s=between(s,'    if(sensor(x,y,q,a))census(0,x);','    if(!permitted(',r'''    K key=address(x,y,q,a,0);
    if(x>=333){
        int j=day+BASE9-73;
        constexpr int capR[]={BIDS};
        int speed=max(int(a.r),int(a.wr[0]));
        if(j<0||speed>6*capR[j])emit9(x,y,q,a);
        return;
    }
'''.replace('BASE9',str(start)).replace('BIDS',','.join(map(str,SLAB9))))
    s=chan.inject(s,'    if(recordArcs)finishArcs',r'''    offers(string(argv[1])+".sold");
    if(recordArcs)finishArcs''')
    # submit sold to pilot and leave the origin unchanged upstream
    if '#include <unordered_map>'not in s:s='#include <unordered_map>\n'+s
    return b,m,s,w,z
def pilot9(label,make=port9):
    # Output path differs from input stem; the scratch source may be large.
    def simulate(plan):
        n,m,s,w,a=make(plan)
        s=chan.inject(s,'    offers(string(argv[1])+".sold");','    offers(string(argv[1])+".arm");')
        return n,m,s,w,a
    tap9(label,simulate,'o')
def offerings(k,where=HT9):
    wire=(where/(k+'.arm')).read_bytes()
    if not wire:return
    data=list(label9(wire))
    for t in sorted(set(a[0]for a in data)):
        row=[(x,2224-y,v[0],v[2],v[22],v[19])for l,x,y,q,v in data if l==t]
        print(t,len(row),*view9(row,range(6)),flush=True)
if __name__=='__main__':
    for k in sys.argv[1:]:
        if ':'in k:pilot9(k)
        offerings(k.split(':')[0])
~~~~~~

<a id="src-h9order-py"></a>
## h9order.py

[回到本节](README.md)

~~~~~~python
"""The exported tickets need an actual buyer. This file admits
exactly the intended routes. Other schemes in the folder are experiments."""
from h9joint import *
from h9bids import choice9,CUTS9A
RUNS9={31:'sail31',35:'sail35',40:'slim40'}
def routes9():
    return {23:('issue23','j7',['claim23']),
            25:('issue25','j7',['pc25arcb','pc25xb']),
            28:('issue28','j7',['claim28']),
            31:('sail31','extra39',['pc31ab','pc31qb']),
            35:('sail35','extra39',['take35']),
            40:('slim40','dispatch',['take40']),
            47:('issue47','dispatch',[])}
def catalog9():
    a=booksets9()
    for n,key in RUNS9.items():
        a.pop(f'issue{n}')
        a.pop(f'claim{n}')
    a['car28']=car9,'28.130.2117',None,None,None
    a['extra39']=choice9('extra39')
    a['extra46']=choice9('extra46')
    for n,key in RUNS9.items():
        a[key]=choice9(key)
        a[f'take{n}']=(paired9,key+'.122.32',None,None,None)
    del a['take31']
    a['pc31ab']=after9,'sail31.70.122.32.0','pc31ab',None,None
    a['pc31qb']=after9,'sail31.70.122.40.3',None,'pc31ab',None
    return a
def object9(k):return catalog9()[k]
def job9(k,act='read'):
    if k in RUNS9.values():
        return blocks9(k,act,CUTS9A[int(k[-2:])],object9)
    return check9(k,act,object9)
def books9(act):
    jobs={}
    src={}
    for k in catalog9():
        v=jobs[k]=job9(k,act)
        a=v['ancestor']
        if a:
            if a[0]in ('coldR','coldI'):p=read(b9.BA/(a[0]+'.entry.json'))
            else:p=jobs[a[0]]
            need(p['wire']==a,'source '+k)
        if v['wire']:
            src[k]=v['wire'][1]
    return dict(jobs=jobs,exported=src)
def verify9sets(d):
    r=routes9()
    x=infra9()
    a=auction9(d,r)
    q=primary9(d,r)
    c=cold9()
    for k,t in [('extra39',39),('extra46',46)]:
        rows=collections.Counter()
        for p,x0,y0,t0,v in label9(roster9(k,HA9)):
            need((x0 in (84,116) and 72<y0<=122 and (t0==1 or (t0==0 and v[28]>=128))) or
                (84<x0<116 and y0==72),'pressure extra')
            rows[p]+=1
        need(min(rows)==23 and max(rows)==t,'extended')
        c[k]=[[p,rows[p]] for p in range(1,t+1)]
    wg=x['maps']
    fc={k:v['world'] for k,v in d.items()}
    need(set(fc.values())=={wg['rideGrid'],wg['targetGrid']},'both grids')
    for k in q['fresh']+['car'+str(t)for t in range(23,29)]+['tray'+str(t)for t in range(23,27)]+['born']:
        need(fc[k]==wg['targetGrid'],'delivery')
    for k in c:
        if k in fc:need(fc[k]==wg['rideGrid'],'first grid')
    return dict(data=x,sensors=c,portals=shaft9(),schedule=a,after=q,
            prices=priceLadder9(d),masks=support9(d),birth=bornCost9())
if __name__=='__main__':
    mode,*ks=sys.argv[1:]
    if mode=='offer':
        for k in ks:
            v=read(HA9/(k+'.entry.json'))['wire']
            if v[1]:
                arcs=articles9(k)
                print(k,v[1],arcs)
            else:print(k,0)
    else:
        for k in ks:job9(k,mode)
~~~~~~

<a id="src-h9pocket-py"></a>
## h9pocket.py

[回到本节](README.md)

~~~~~~python
"""Western stub: price by REMAINING time on an early activation rather
than turning the single earliest activation into a full-room failure."""
from h9price import *
def funnel9(plan):
    # fixed full upper sale; finite v cuts are conditional
    n,v,*cfg=map(int,plan.split('.'));flag,top=(cfg+[0,0])[:2]
    n,m,s,w,a=visor9(f'{n}.0.{3+(flag&4)}.0')
    c=chan.inject
    if v:
        s=c(s,'        inlet=0;\n        src->put',f'''        z.r=min<int>(z.r,{6*v});
        if(z.r+z.l<0)continue;
        inlet=0;
        src->put''')
    # No position cut here. In particular a fast arrival braking on
    # its last contact is not assumed to land close to the seam.
    s=c(s,'void settle(int x,int y,int q,Sky a){',r'''int ask[60][6][15];
void settle(int x,int y,int q,Sky a){''')
    s=c(s,'    if(event||pocket){early(x,y,q,a);return;}',r'''    if(pocket){
        int type=chip?5:x==76?(q==C?1:0):x==44?2:3;
        auto &z=ask[n][type];
        z[0]++;z[1]=max(z[1],g);z[2]=max(z[2],2224-g);
        z[3]=max<int>(z[3],a.r);z[4]=max<int>(z[4],a.wr[0]);
        z[5]=max<int>(z[5],a.charged);z[6]=max<int>(z[6],a.mark);
        z[7]=max<int>(z[7],a.grace);z[8]=max<int>(z[8],a.attack);
        z[9]=max<int>(z[9],a.high);z[10]=max<int>(z[10],a.clk);
        z[11]=max<int>(z[11],a.u);z[12]=max<int>(z[12],a.refund);
        z[13]=max<int>(z[13],a.heat);z[14]=max<int>(z[14],a.d);
    }
    if(event){early(x,y,q,a);return;}''')
    s=c(s,'        if(victory>=0){goal();',r'''        int rem=stopAt-day;
        for(int q=0;q<6;q++)if(ask[rem][q][0]){
            cout<<"Post "<<rem<<" "<<q;
            for(int f:ask[rem][q])cout<<" "<<f;
            cout<<endl;
        }
        if(victory>=0){goal();''')
    if flag&8:
        s=c(s,'    return key;',r'''    if(x>=196&&y>=52&&y<=165){
        key|=K(a.leg)<<54;
        key|=K(a.i1)<<55;
        key|=K(a.jump)<<38;
        key|=K(bool(a.wr[0]))<<32;
        key|=K(min(7,(a.ay+63)/512))<<42;
    }
    return key;''')
    if flag&16:
        # Illustrative bound. No far tow unless genuinely authorized.
        s=c(s,'            req(y<=90,"below the high price");',r'''            if(x>231)continue;
            req(y<=90,"below the high price");''')
    if flag&32:
        s=c(s,'if((x==motor-4||x==motor+28)&&y>72&&y<=78)s.peg=13;',
              'if(x==44||x==76)s.peg=13;')
        s=c(s,'        auto b=z.a;\n        if(!b.fuel)','        auto b=z.a;bool has=b.peg;b.peg=dec(b.peg);\n        if(!b.fuel)')
        s=c(s,'            req(y<=90,"below the high price");','''            if(!has)continue;
            req(y<=90,"below the high price");''')
        s=c(s,'    return key;','    key|=K(bool(a.peg))<<53;\n    return key;')
    if top:s=c(s,'        use(z);req(!rock(x,y),"terrain");',f'''        if(x>{top})continue;
        use(z);req(!rock(x,y),"terrain");''')
    return n,m,s,w,a
def report9(k):
    return [list(map(int,l.split()[1:]))for l in (HT9/(k+'.out')).read_text().splitlines()if l.startswith('Post ')]
if __name__=='__main__':
    for a in sys.argv[1:]:
        if ':'in a:tap9(a,funnel9,a.split(':')[0][-1])
        print(a.split(':')[0],report9(a.split(':')[0])[:2],flush=True)
~~~~~~

<a id="src-h9price-py"></a>
## h9price.py

[回到本节](README.md)

~~~~~~python
"""Near-door and horizon prices as a function of eastward velocity.
These are screen experiments, not a universal cap on a physical release."""
from h9cap import *
def book9(plan):
    n,v,i,*rest=map(int,plan.split('.'))
    k=int(rest[0])if rest else 0
    m=int(rest[1])if len(rest)>1 else 0
    n,m,s,w,a=visor9(f'{n}.{m}.{3+(i&4)+8}.{k}')
    c=chan.inject
    s=c(s,'        inlet=0;\n        src->put',f'''        z.r=min<int>(z.r,{6*v});
        if(z.r+z.l<0)continue;
        if(x>max(36,29+(({6*v}+219)/360)))continue;
        inlet=0;
        src->put''') if v else s
    if i&1:
        s=c(s,'            req(y<=90,"below the high price");',r'''            if(x>152||x<32)continue;
            req(y<=90,"below the high price");''')
    if i&2:
        s=c(s,'    return key;',r'''    if(x>=180&&y>=65&&y<=174){
        key|=K(bool(a.wr[0]))<<32;
        key|=K(a.leg)<<54;
        key|=K(a.i1)<<55;
        key|=K(a.u>0&&a.d>=0)<<53;
        key|=K(a.jump)<<38;
    }
    return key;''')
    return n,m,s,w,a
if __name__=='__main__':batch9(sys.argv[1:],book9)
~~~~~~

<a id="src-h9reset-py"></a>
## h9reset.py

[回到本节](README.md)

~~~~~~python
"""Rebuild the diagnostic relay (2.4 GB) from the first 22 layers.
It is not a premise of the proof. Run only to replay the old timeout case."""
from h9divide import *
def revive9():
    fn,spec,_,prev,_=qbins9('issue40')
    n,m,s,w,seed=program9block(fn(spec))
    boot=HT9/'h40022.relay'
    need(not boot.exists(),'already restored')
    old='bff691b56974800de9359d9aace0cabadf1c780cd612ac90de882236895c513f'
    need(s.encode()==(HA9/'issue40.cpp').read_bytes(),'original program')
    with tempfile.TemporaryDirectory(dir=HT9)as u:
        p=Path(u);f=p/'g';z=p/'lens'
        f.write_bytes(w.encode());z.write_bytes(loadMask9(prev));(p/'g.arm').write_bytes(roster9(seed,HA9))
        exe=chan.hall.compile(p,s)
        for a,b in [(1,10),(11,16),(17,22)]:
            step=p/f'page{b}'
            out=wsl(exe,f,str(n),str(m),'0','-',z,str(a),str(b),p/f'page{a-1}',step,timeout=512)
            need(out.encode()==(HA9/f'issue40-{b}.out').read_bytes()and not (p/'g.sold').read_bytes(),'days')
        need(step9(step,22,30455854)==old,'index')
        step.rename(boot)
        return old
if __name__=='__main__':print(revive9())
~~~~~~

<a id="src-h9roof-py"></a>
## h9roof.py

[回到本节](README.md)

~~~~~~python
"""When is the latest arbitrary final upload still sufficient to enforce a finite bill?"""
from h9launch import *
def cap9(plan):
    r,*args=map(int,plan.split('.'));n=int(r)
    m,u=(args+[0,0])[:2]
    s=physical9(b9.screenUpperB(1),u)
    return n,m,b9.catalogB(s,n),b9.tilesB(),None
def ledg9(k):
    b=(HT9/(k+'.arm')).read_bytes()
    packs=list(label9(b));print(k,len(packs),max(t for t,*_ in packs))
    for d in (12,17,23,28,33,38,43,48,53,58):
        rows=[(k+3528,2224-y,v[0],v[1],v[22],v[19])for t,k,y,q,v in packs if t<=d]
        if not rows:continue
        print(d,len(rows),view9(rows,range(6)))
if __name__=='__main__':
    for arg in sys.argv[1:]:
        if ':'in arg:tap9(arg,cap9,'o')
        ledg9(arg.split(':')[0])
~~~~~~

<a id="src-h9ruler-py"></a>
## h9ruler.py

[回到本节](README.md)

~~~~~~python
from h9blocks import *
def ruler9(mode):
    m=blocks9('chain47',mode,[10,21],lambda _:qbins9('issue47'))
    orig=read(HA9/'issue47.entry.json')
    need(m['summary']==orig['summary']and m['peak']==orig['peak'] and m['wire'][1:]==orig['wire'][1:],'whole')
    bad=read(HA9/'ruler47.entry.json')
    seeds=int((HA9/'issue47.out').read_text().splitlines()[0].split()[1])
    need(seeds==104179 and bad['summary']['Cleared']-orig['summary']['Cleared']==2*seeds,'retained failure')
    a=b9.stripH('issue47',(HA9/'issue47.out').read_text())
    v=[]
    cumulative=[0]*5
    for j in [10,21,31]:
        text=(HA9/f'chain47-{j}.out').read_text().splitlines()
        if j!=10:need(text[0]=='Seeds 0 0','fresh insertion')
        part=[list(map(int,r.split()))for r in text if r[0].isdigit()]
        for line in part:
            line[15:]=[u+w for u,w in zip(line[15:],cumulative,strict=True)]
        cumulative=part[-1][15:]
        v+=part
    need(len(a)==len(v)and all(l[:15]==r[:15]for l,r in zip(a,v)),'row')
    need(a==v,'all counters')
    return m
if __name__=='__main__':print(ruler9(sys.argv[1])['summary'])
~~~~~~

<a id="src-h9shift-py"></a>
## h9shift.py

[回到本节](README.md)

~~~~~~python
"""Cross-time refinement. The lens remembers time from the car.
A stricter lens at the first contact can be combined at any later
level, independently of which controls were used to suggest the old lens."""
from h9offer import *
def strip9(s,k):
    if k&1:
        s=chan.inject(s,'    return key;',r'''    if(y<=120&&x>=100&&x<=235){
        key|=K(bool(a.jump))<<37;
        key|=K(bool(a.heat))<<58;
        key|=K(bool(a.refund))<<61;
        key|=K(a.d>=0)<<47;
        key|=K(bool(a.grace))<<48;
    }
    return key;''')
    if k&2:
        s=chan.inject(s,'    return key;',r'''    if(x>=196&&y<=76){
        key|=K(min(5,max(0,int(a.r)-3870)/269))<<49;
        key|=K(bool(a.jump))<<37;
    }
    return key;''')
    if k&4:
        s=chan.inject(s,'    return key;',r'''    if(x>=196&&y<=76){
        key|=K(bool(a.wr[1]))<<34;
        key|=K(bool(a.wr[2]))<<35;
        key|=K(bool(a.wr[3]))<<36;
    }
    return key;''')
    return s
def trim9(plan):
    name,key,spec=plan.split('/',2)
    n,m,s,w,q=port9(spec)
    return n,m,strip9(s,int(key)),w,name if name!='old'else q
def small9(plan):
    name,key,spec=plan.split('/',2)
    n,m,s,w,q=prices9(spec+'=73_'+'_'.join(map(str,SLAB9)))
    return n,m,strip9(s,int(key)),w,name if name!='old'else q
if __name__=='__main__':
    for k in sys.argv[1:]:
        if k.startswith('!'):tap9(k[1:],small9,k.split(':')[0][-1])
        elif ':'in k:
            pilot9(k,trim9)
            offerings(k.split(':')[0])
        else:offerings(k)
~~~~~~

<a id="src-h9spawn-py"></a>
## h9spawn.py

[回到本节](README.md)

~~~~~~python
"""First impression prior to any reconstitution. Remove all post-arrival
height screens: before a respawn, matching the old roof price is unnecessary."""
from h9pocket import *
def born9(plan):
    n,b=map(int,plan.split('.'))
    _,m,s,w,a=funnel9('41.0.32')
    s=between(s,'    int n=stopAt-day;','    req(y>=6,"slab");',r'''    int n=stopAt-day;
    (void)n;
''')
    s=between(s,'    bool pocket=', '    if(!permitted(',r'''    if(event||(x>=301&&g>=2102)||(day<=3&&(rider||chip))){early(x,y,q,a);return;}
    if(rider)census(0,g);
    if(chip)census(1,g);
    if(x>=301)census(2,g);
    if(x>=280)census(3,g);
    if(g>=2102)census(4,x);
    if(g>=2117)census(5,x);
''')
    return n,b,s,w,a
if __name__=='__main__':batch9(sys.argv[1:],born9)
~~~~~~

<a id="src-h9spur-py"></a>
## h9spur.py

[回到本节](README.md)

~~~~~~python
"""A rider is not an exit. New independent campaign beginning on the
first rider, with exaggerations for a push from the top of the car."""
from h9pocket import *
def car9(plan):
    k,u,g,*a=map(int,plan.split('.'));flag=(a+[0])[0];n=k
    roof=cert('cam9')['barrier']['need'];need(23<=k<=30,'post period')
    s=b9.eavesB();c=chan.inject;grid=b9.tile(3528,2224)
    s=c(s,'if((x>44&&x<76&&y>104&&y<136+h0)||','if((x>motor-4&&x<motor+28&&y>104&&y<136+h0)||')
    s=c(s,'if(x>44&&x<76&&y==104)a.poison=true;','if(x>motor-4&&x<motor+28&&y==104)a.poison=true;')
    s=c(s,'    bool pocket=g>=2088&&x<=84;',r'''    bool pocket=false;''')
    s=c(s,'bool blank;int motor=48;','bool blank;int motor=48,former=48;')
    s=between(s,'constexpr char entryType=','#ifndef PROFILE',r'''constexpr char entryType='H';
void launch(){
    int x=76;
    for(int y=2224-GMAX;y<=136;y++)for(int q:{N,C})for(int i=0;i<2;i++){
        if(rock(x,y))continue;
        Sky a{};a.either();a.charged=1;a.freeX();a.freeY();
        a.r=MAXX*XS;a.l=HI;
        for(auto &d:a.wl)d=HI;
        a.grace=5;a.jump=a.half=11;a.high=14;a.hop=1;
        a.clk=12;a.refund=12;a.mark=i;a.attack=a.extra=a.i2=18;
        a.u=160*YS;a.d=240*YS;a.kick=11;
        if(q==C){a.vx(0);a.u=45*YS+2;a.d=80*YS+2;}
        src->put(address(x,y,q,a,0),a,0);
    }
}
'''.replace('GMAX',str(g)).replace('MAXX',str(u)))
    path=','.join(str(t[1])for t in cert('cam9')['timing']['motion'])
    s=c(s,'    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){',r'''}
void rail(int t){
    constexpr int path[]={PATH};
    former=motor;motor=48+path[clamp(t-8,0,30)];
    if(t>0&&former==motor)return;
    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){'''.replace('PATH',path))
    s=c(s,'        Meta &a=at(x,y);','        Meta &a=at(x,y);a=Meta{};')
    s=c(s,'Tank u,v;src=&u;dst=&v;launch();','rail(0);Tank u,v;src=&u;dst=&v;launch();')
    s=c(s,'        drive();','        rail(day);drive();')
    s=c(s,'        bank(X(k),Y(k),phase(k),b);',r'''        int x=X(k),y=Y(k),q=phase(k),d=motor-former;
        b.moved=0;
        if(!d){bank(x,y,q,b);continue;}
        use(b);
        bool near=(y>=104&&y<147&&x>=former-4&&x<=motor+28);
        if(!near){
            bank(x,y,q,b);
            b.moved=at(x,y).floor?7:1;
            b.freeX();
            for(int j=x+1;j<=min(x+d,at(x,y).edge[!b.i1][1]);j++){
                auto v=b;
                if(j>at(x,y).edge[1][1])v.leg=0;
                if(v.i1||v.leg)bank(j,y,q,v);
            }
        }else{
            // Over-credit also the top pre-nudge and a possible squish.
            b.freeX();b.freeY();b.moved=7;b.heat=250;b.fuel=9;b.either();
            for(int f=y-5;f<=y+7;f++)for(int j=x-3;j<=max(x+d,motor+28)+3+d;j++){
                if(rock(j,f))continue;
                Sky w=b;if(rock(j,f,1))w.leg=0;
                bank(j,f,q,w);
            }
        }''')
    if flag&1:s=physical9(s,3)
    if flag&2:s=c(s,'b.heat=250;', 'b.heat=130;')
    return n,0,s,grid,None
if __name__=='__main__':batch9(sys.argv[1:],car9)
def tray9(plan):
    n=int(plan)
    k,m,s,w,_=car9(f'{n}.130.2117')
    s=between(s,'    int x=76;\n    for(int y=','\n}\n#ifndef PROFILE',r'''    for(int x=45;x<=75;x++){
        int y=104;
        if(rock(x,y))continue;
        for(int q=N;q<=L;q++)for(int mark=0;mark<2;mark++)
        for(int r=(q<=C?12:q==F?0:1);r<=(q<=C?12:q==F?0:10);r++){
            Sky a{};a.either();a.charged=1;a.freeX();a.freeY();
            a.r=250*XS;a.l=HI;
            for(auto &d:a.wl)d=HI;
            a.grace=5;a.jump=a.half=11;a.high=14;a.hop=1;
            a.clk=r;a.refund=12;a.mark=mark;a.attack=a.extra=a.i2=18;
            a.u=a.d=240*YS;a.kick=11;
            if(q<=C)a.u=170*YS;
            if(q==F||q==R||q==T||q==L)a.vy(0);
            if(q==U||q==D||q==T)a.vx(0);
            if(q==U)a.vy(240*YS);
            if(q==D){a.u=0;a.d=240*YS;}
            if(q==S){a.d=10183;a.u=-10182;}
            if(q==B){a.d=-10182;a.u=10183;}
            src->put(address(x,y,q,a,0),a,0);
        }
    }''')
    return k,m,s,w,None
~~~~~~

<a id="src-h9tail-py"></a>
## h9tail.py

[回到本节](README.md)

~~~~~~python
"""Reverse obligations from a shared calendar with multiple days of supply.
No clipping of the budget is allowed on a new deposit day."""
from h9invoice import *
def after9(plan):
    source,first,fee,flags,bands,*a=plan.split('.')
    first=int(first);fee=int(fee);bands=int(bands)
    n=fee-first+1
    need(69<=first<=78 and 40<=n<=58,'price range')
    n,m,s,w,_=funnel9(str(n)+'.0.'+flags)
    s=inject9(s)
    c=chan.inject
    s=c(s,'int j=t-68;',f'int j=t-{first-1};req(j>=1&&j<=stopAt,"calendar");')
    if bands&1:
        s=c(s,'    return key;',r'''    if(x>=77&&y>=68){
        key|=K(a.d>=0)<<47;
        key|=K(bool(a.wr[0]))<<32;
        key|=K(a.leg)<<54;
        key|=K(a.i1)<<55;
    }
    return key;''')
    if bands&2:
        s=c(s,'    return key;',r'''    if(x>=58&&x<=320&&y>=43){
        key|=K(min(16,max(0,int(a.r)-2400)/240))<<42;
        key|=K(min(6,(a.clk+1)/2))<<49;
        key|=K(a.jump)<<38;
    }
    return key;''')
    if bands&4:
        s=c(s,'    return key;',r'''    if(x>=201&&x<=335&&y>=48&&y<=150){
        key|=K(min(7,int(a.wr[1]>0)+2*int(a.wr[2]>0)+4*int(a.wr[3]>0)))<<34;
        key|=K(bool(a.half))<<52;
        key|=K(a.attack>0)<<48;
        key|=K(a.ay/910)<<56;
        key|=K(bool(a.refund))<<61;
        key|=K(a.d>=0)<<47;
    }
    return key;''')
    if bands&8:
        s=c(s,'    return key;',r'''    if(x>=76&&y>=47&&day>=10){
        key|=K(!!(a.kick&127))<<33;
        key|=K(a.by/910)<<60;
        key|=K(a.ax/910)<<56;
        key|=K(bool(a.grace))<<52;
    }
    return key;''')
    if bands&16:
        s=c(s,'    return key;',r'''    if(x<=184){
        key|=K(min(7,(a.u+3300)/1800+7))<<34;
        key|=K(a.attack>0)<<48;
        key|=K(a.ax/910)<<56;
        key|=K(a.ay/910)<<60;
    }
    return key;'''.replace('min(7,(a.u+3300)/1800+7)','clamp((a.u+3300)/1800,0,7)'))
    return n,int(a[0])if a else m,s,w,source
def buildTail9(x):
    n,m,s,w,d=after9(x)
    # The end of the previous propagation is closed. New roots are not its edges.
    s=chan.inject(s,'        introduce();', '''        {
            bool provenance=recordArcs;
            recordArcs=false;introduce();recordArcs=provenance;
        }''')
    return n,m,s,w,d
if __name__=='__main__':batch9(sys.argv[1:],buildTail9)
~~~~~~

<a id="src-h9true-py"></a>
## h9true.py

[回到本节](README.md)

~~~~~~python
"""Fresh in-game-input probes. Re-execute from the unedited chapter
start and also from the actual recorded entrance. Never mix player snapshots."""
from h9base import *
def real9():
    g=qbase.g
    entry=g.join(g.ROW[:14],enter_after_last=True)
    p=len(g.sim.expand(entry))
    base=['2,R','8,R,J','14,U,X','26,L','8,L','17,L,J']
    roster={
     'right':base+['3,L,U,G','15,R'],
     'right-unarmed':base+['3,L,U','15,R'],
     'up':base+['3,L,U,G','15,L,G,U'],
     'stay':base+['3,L,U,G','15,L,G'],
     'press':base+['3,L,U,G','15,L'],
     'rest':base+['3,L,U,G','15'],
     'release':base+['3,L,U,G','10,R','1,J','4,J'],
     'control':g.ROW[14]}
    for d in range(8,19,2):
        for count in (10,17):
            roster[f'step{d}-{count}']=base[:4]+[str(d)+',L',str(count)+',L,J','22,L,U,G']
    car='Celeste.ZipMover@9b#3'
    local=list(b9.m.bat('9b',[dict(inputs=v,time=True,player=True,track=['ZipMover'])for v in roster.values()]))
    direct=g.runs([dict(inputs=entry+v,time=True,player=True,stop_on_room=False,track=['ZipMover'])for v in roster.values()])
    z={}
    for (name,word),v,mov in zip(roster.items(),local,direct,strict=True):
        f=v['frames'];c=v['tracked'][car]
        need(v['ok']and mov['ok']and not v.get('warnings')and not mov.get('warnings'),'oracle')
        need(len(f)==len(g.sim.expand(word))and mov['frames'][p:]==f and mov['tracked'][car][-len(c):]==c,'unmodified')
        need(mov['times'][p-1]==1968*170000 and mov['times'][p:]==[j+1968*170000 for j in v['times']],'dated')
        need(not any(r[1]in ('death','unsupported','restart')for r in mov['events']),'events')
        s=next((h for h in f if h[5]=='Climb'),None)
        first=next((u for u in c if u[1]!=3576),None)
        a=mov['player']
        if name=='control':
            need(mov['events'][-1][1:]==['room','10a']and mov['times'][-1]==2032*170000,'paid reference')
            continue
        need(len(c)==len(f),'same frames')
        if name=='right-unarmed':need(not first and not s,'never boarded')
        else:
            need(s and first and first[0]==s[0]+10 and first[1]==3577,'paid delay')
            # Initial d,t timing gap measured during actual, nonfrozen updates.
            need(first[0]-f[0][0]+1==sum(r[0]<=first[0]for r in f),'one actor per frame')
            i=s[0]-f[0][0]
            need(v['times'][i+10]-v['times'][i]==10*170000,'P before S')
        z[name]=dict(inputs=word,grip=s,motor=first,final=c[-1],body=f[-1],
                     lease=a['lastLiftSpeed'],latched=a['climbHopSolidPosition'],age=a['forceMoveXTimer'])
    need(local[0]['frames'][:75]==local[1]['frames'][:75]and local[0]['frames'][77]!=local[1]['frames'][77],'pre-control')
    need(z['up']['body']==z['stay']['body']and z['up']['body'][5]=='Climb'and
         all(z[k]['final']==z['up']['final']for k in ('right','press','stay','rest','release')),'same car')
    need(z['up']['lease'][0]>75 and z['press']['lease']==z['up']['lease'] and z['right']['lease']==[0,0],'kinetic')
    need(z['right']['body'][1]>3618 and z['up']['body'][1]<3610 and z['right-unarmed']['final'][1]==3576,'not global')
    need(len({tuple(z[k]['latched'])for k in z})==1,'old pointer coordinate')
    return dict(roots=[sh(g.START),sh(b9.m.game('9b'))],proof=sh(qbase.QT/'z.json'),recipes=z,
               count=len(direct),raw=p,control=direct[7]['events'][-1],firstRoom='9b',gameAdvanced=False)
if __name__=='__main__':
    a=real9();print(a['count'],a['control'])
~~~~~~

<a id="src-verify-harbor9-py"></a>
## verify_harbor9.py

[回到本节](README.md)

~~~~~~python
"""Portable within this offline workspace. See CHECKS.md for replay costs."""
from h9order import *
from h9divide import splitCheck9
def archive9():
    files=[q for q in H9.iterdir()if q.suffix in ('.md','.lean','.py')]
    files+=list(q for q in HA9.iterdir() if q.is_file())
    files+=[HT9/k for k in ('run-g1-1798312990098632400.log','run-pc25b-1798314933401994900.log',
        'wire-date-before.log','slim40-routing-note.log','stage-issue40-1798316517884573900.log',
        'pc25arcb.out','pc25arcb.bin','pc25againb.out','pc25againb.bin','slim40.out','slim40.arm')]
    return {p.relative_to(H9).as_posix():sh(p)for p in sorted(files)}
def alternate9():
    need(sort9((HT9/'slim40.arm').read_bytes())==roster9('slim40',HA9),'complete skim')
    noSplit= b9.stripH('slim40',(HT9/'slim40.out').read_text())
    full=read(HA9/'slim40.entry.json')
    split=[]
    for u in full['stages']:
        rows,count=count9data((HA9/f"slim40-{u['hi']}.out").read_text(),u['lo'],u['hi'])
        need(count==u['hits'],'epoch')
        prev=split[-1][15:] if split else [0]*5
        for row in rows:
            row[15:]=[x+y for x,y in zip(row[15:],prev,strict=True)]
            split.append(row)
    need(split==noSplit,'every paid count')
    control=read(HA9/'issue25.entry.json')
    need(len(split)==38 and full['peak']==14304567 and control['wire'][1]==2000,'phase')
    return dict(peak=full['peak'],days=len(split),ticket=articles9('slim40'))
def timing9():
    q=cost9()
    x=q['bill']
    trace=ROOT/'fork1/race_resume/result.json'
    live=read(trace)
    need(q['recorded']==sh(trace) and live['paid_game_ticks']==2887 and
        live['native_ticks_100ns']==49079*10000 and live['valid'] and live['completed']and
        live['recorded_from_start']and live['slot']==14 and live['map']=='Celeste/1-ForsakenCity'
        and live['side']=='A','feasibility')
    need([x['first9'],x['lower'],x['ms'],x['west'],x['upper'],x['gap'],x['optimal']]==
         [1651,2557,43469,2613,2887,330,False] and q['to11']==[402,402,406,402,429,406] and
        q['reset']==[128,123,126] and q['delta']==12,'cost')
    curve=[[i,min(cost9(i)['to11'])]for i in [111,122,123,124,140]]
    need([x for _,x in curve]==[390,401,402,402,402],'competition')
    return dict(q,curve=curve)
def main9(mode):
    goal=H9/'certificate.json'
    write=mode=='write'
    need(not write or not goal.exists(),'frozen')
    a='test' if mode=='check'else 'read'
    val=timing9()
    d=books9(a);jobs=d['jobs']
    constraints=verify9sets(jobs)
    total=sum(v['summary']['Cleared']for v in jobs.values())
    sent=sum(jobs[k]['wire'][1]for k,_,_ in routes9().values())
    post=constraints['after']['sensors']
    need([len(jobs),total,sent,len(constraints['masks']),len(post),sum(v[3]for v in post)]==
        [64,39024514117,7474,19,74,33854],'report')
    print('calendar',len(jobs),total,sent,flush=True)
    proof=chan.panes.proofs(False,H9,'Gate.lean','Harbor')
    need(len(proof)==35 and not any('sorryAx'in h or 'ofReduceBool'in h for h in proof),'proofs')
    x=experiments9(a)
    need(len(x['changed'])==7 and x['controls']['count']==20,'ablation')
    restart=ruler9(a)
    adj=alternate9()
    checks=splitCheck9('read',0)
    need(checks==splitCheck9('read',1) and checks['stages'][-1][-1]==
         '69c6fb5c6f569ffe8ee17453441ab920a3e2d5b64e8f9bb4d87ded84b8a389fc','engineering repeats')
    raw=dict(regressionDetail=checks,**val,**d,contracts=constraints,tests=x,regression=restart,match=adj,
             lean=proof,files=archive9())
    if mode!='preview':yl.keep(goal,raw,write)
    print(sh(goal)if mode!='preview'else mode,raw['bill'])
    return raw
if __name__=='__main__':
    args=sys.argv[1:]
    if args==['--list']:print(' '.join(catalog9()))
    elif args[:1]==['--job']:
        need(len(args)>1 and set(args[1:])<=set(catalog9()),'unknown')
        for k in args[1:]:job9(k,'test')
    elif args==['--controls']:experiments9('test');print(ruler9('test')['summary'])
    elif args==['--engineering']:
        a,b=(splitCheck9('test',i)for i in (0,1))
        need(a==b,'independent repeats')
    else:
        need(args in ([],['--write'],['--check'],['--preview']),'usage')
        main9(args[0][2:] if args else 'read')
~~~~~~
