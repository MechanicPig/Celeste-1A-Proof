# shuttle10 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Shuttle.lean](Shuttle.lean)

- [Basis.lean](#src-basis-lean)
- [cuff10.py](#src-cuff10-py)
- [lace10.py](#src-lace10-py)
- [loom_cuff.py](#src-loom-cuff-py)
- [shuttle_cut.py](#src-shuttle-cut-py)
- [shuttle_inverse.py](#src-shuttle-inverse-py)
- [shuttle_n.py](#src-shuttle-n-py)
- [shuttle_price.py](#src-shuttle-price-py)
- [shuttle_rows.py](#src-shuttle-rows-py)
- [shuttle_tides.py](#src-shuttle-tides-py)
- [verify_shuttle.py](#src-verify-shuttle-py)
- [weft10.py](#src-weft10-py)

<a id="src-basis-lean"></a>
## Basis.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Shuttle

-- s,h,b are integer milli-pixels. The three pre-motion cases may be
-- chosen independently of the actual character input.
def slab (s h b : Int) : Prop :=
  h ≥ b ∨ (b ≤ s+1000 ∧ h ≥ s-19000 ∧ h+1000 ≥ b) ∨
           (b ≤ s+1000 ∧ h ≥ s-6000 ∧ h+7000 ≥ b)

def back (s b : Int) : Int :=
  if b > s+1000 then b
  else min b (min (max (s-19000) (b-1000)) (max (s-6000) (b-7000)))

theorem exactSlab (s h b : Int) : slab s h b ↔ h ≥ back s b := by
  unfold slab back
  split <;> omega

theorem exactDrop (s h b : Int) :
    (h ≥ b ∨ (h ≥ -s-3000 ∧ b ≤ 1000-s)) ↔
     h ≥ (if b ≤ 1000-s then min b (-s-3000) else b) := by
  split <;> omega

theorem takeAny (xs : List Int) (h b : Int) :
    (xs.foldl min b ≤ h) ↔ (b ≤ h ∨ ∃ a ∈ xs, a ≤ h) := by
  induction xs generalizing b with
  | nil => simp
  | cons y xs ih =>
    simp only [List.foldl_cons,ih,List.mem_cons]
    constructor
    · intro z
      rcases z with m | ⟨a,mem,ge⟩
      · by_cases be : b ≤ h
        · exact Or.inl be
        · exact Or.inr ⟨y,Or.inl rfl,by omega⟩
      · exact Or.inr ⟨a,Or.inr mem,ge⟩
    · intro z
      rcases z with le | ⟨a,mem,ge⟩
      · exact Or.inl (by omega)
      · rcases mem with eq|rest
        · exact Or.inl (by omega)
        · exact Or.inr ⟨a,rest,ge⟩

-- For any real run embedded in a layered controller, a price in the
-- backwards table cannot be avoided. A read may straddle adjacent cuts.
theorem suffix {α : Type} (next : α → α → Prop) (pass : α → Prop)
    (p : Nat → α → Prop)
    (zero : ∀ x, pass x → p 0 x)
    (step : ∀ k x y, next x y → p k y → p (k+1) x)
    (w : Nat → α) (n : Nat) (ok : ∀ j, j<n → next (w j) (w (j+1)))
    (out : pass (w n)) : p n (w 0) := by
  induction n generalizing w with
  | zero => exact zero _ out
  | succ i ih =>
    apply step i (w 0) (w 1) (ok 0 (by omega))
    exact ih (fun k => w (k+1)) (fun j a => ok _ (by omega)) out

theorem itinerary (up drop finish x y n : Nat)
    (east : up ≤ x+1) (overhang : x+drop ≤ y+1) (well : y+finish ≤ n)
    (u : drop ≥ 16) (v : finish ≥ 38) : n ≥ up+52 := by omega

theorem dry (n : Nat) (arrival : n ≥ 159 ∨ n ≥ 26+133) :
    n+40 ≥ 199 := by omega

theorem after9 (a b c : Nat)
    (route : a ≥ 177 ∧ b ≥ 199 ∨ a ≥ 204 ∧ b ≥ 174)
    (later : c ≥ 102+40+211+47 ∨ c ≥ 86+31+40+211+47 ∨ c ≥ 475) :
    a+b+c ≥ 776 := by omega

theorem chapter (n t : Nat) (base : 1531 ≤ n)
    (later : t ≥ 776 ∨ t ≥ 177+623 ∨ t ≥ 791) :
    2307 ≤ n+t := by omega

theorem tally : 2307*17=39219 ∧ 2322*17=39474 ∧ 2887-2307=580 ∧ 2322<2502 := by decide
~~~~~~

<a id="src-cuff10-py"></a>
## cuff10.py

[回到本节](README.md)

~~~~~~python
"""The first shaft cannot carry a large inherited loan past six active updates."""
from shuttle_rows import *
def collar(s,tagged=True):
    if tagged:
        s=chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;', '''    if(day<=6)key|=K(inlet)<<63;
    if(day<=16)key|=K(bool(a.attack))<<57;''')
    # Last active W branch physically has to be near its own wall.
    s=chan.inject(s,'        if(i==1)for(int j=0;j<4;j++)a.wr[j]=a.wl[j]=HI;', '''        if(i==1)for(int j=0;j<4;j++){
            if(x>=158)a.wr[j]=HI;
            if(x<=154)a.wl[j]=HI;
        }''')
    return chan.inject(s,'    if(y>232)return;', '''    if(y>232)return;
    if(day<=6){
        if(x<148||x>164)return;
        if(day>=2){
            a.r=cl(a.r,240*XS);a.l=cl(a.l,240*XS);
            if(a.r+a.l<0)return;
        }
        if(day==6){
            for(int i=0;i<4;i++){
                a.wr[i]=cl(a.wr[i],280*XS);
                a.wl[i]=cl(a.wl[i],280*XS);
            }
        }
    }''')
def book10(n=158,kind=3,mode=64,key=None,shift=0,mut=collar):
    return ascend10(n,kind,mode,key,shift,mut)
def testrun10(k,n):
    z=section10(n)
    return try10(k,Scheme('tight',n,64,collar(z.source)))
if __name__=='__main__':testrun10(sys.argv[1],int(sys.argv[2]))
~~~~~~

<a id="src-lace10-py"></a>
## lace10.py

[回到本节](README.md)

~~~~~~python
"""Make the remaining age, not a filmed position, the disambiguating variable."""
from loom_cuff import *
su.rules['stitch10']=r'''
    flags|=1+2+8+128;
    if(day<=18)flags|=4096+256;
    if(channel>=1100&&x>=179)flags|=16+32;
    if(x>=208&&y<=145)flags|=4+256;
    if(x<160){
        flags|=16+4+256;
        if(day>=105&&y<153)flags|=4096;
        if(x<=84&&a.high)key|=K(a.ay/900)<<49;
    }
    if(a.high)key|=K(a.high)<<58;
    int west=max(int(a.l),int(a.wl[0]));
    if(west>=980)key|=K(min(63,1+(west-980)/80))<<49;
'''
def opening1(k):
    if k=='e':return book10(key='stitch10'),'d'
    return opening(k)
if __name__=='__main__':
    k=sys.argv[1];s,p=opening1(k)
    draw10(k,s,p)
~~~~~~

<a id="src-loom-cuff-py"></a>
## loom_cuff.py

[回到本节](README.md)

~~~~~~python
from cuff10 import *
# Fresh odds for the low vault at 3812…3828 and the two opposing high ledges.
su.rules['loom_d']=r'''
    flags|=1+2;
    if(day<=24)flags|=8+128+256+4096;
    if(day>20&&x>=179){
        if(channel>=700||x>=225)flags|=128+8;
        if(channel>=980)flags|=32;
        if(day<=57&&x>=207)flags|=16;
        if(a.high)key|=K(a.high)<<58;
    }
    if(x<123&&y>=95)flags|=4+8+16;
    if(x<77&&a.high)key|=K(a.high)<<58;
    if(a.l>=1140||a.wl[0]>=1140){
        key|=K(min(31,max(int(a.l),0)/150))<<49;
        if(x>=93&&y>=78)flags|=4;
    }
'''
def opening(k):
    if k=='d':return book10(key='loom_d'),'c'
    return make10(k)
def do10(k,mode='both',san=False):
    s,p=opening(k)
    return draw10(k,s,p,mode,san)
if __name__=='__main__':
    for k in sys.argv[1:]:
        a=do10(k)
        if not a['data']['first']:break
~~~~~~

<a id="src-shuttle-cut-py"></a>
## shuttle_cut.py

[回到本节](README.md)

~~~~~~python
"""Direction-changing cuts are not all required at the end of a tick."""
from loom_cuff import *
from collections import deque,defaultdict
from itertools import groupby
def picture10():
    _,r,v,F=atlas();a=r['10a']
    need([a[i]for i in ['x','y','width','height','spawns']]==[3672,-2416,320,224,[[3824,-2216]]],'bounds')
    need(not v['10a'].get('space',False)and not v['10a']['underwater']and v['10a']['windPattern']=='None'
        and set(t['type']for t in a['triggers'])=={'cameraOffsetTrigger'},'calm')
    kinds=sorted(set(t['type']for t in a['entities']))
    need(kinds==['jumpThru','refill','spikesRight','spikesUp'],'fixed')
    boards=sorted((t['x'],-t['y'],t['width']) for t in a['entities'] if t['type']=='jumpThru')
    need(boards==[(3720,2320,16),(3816,2216,16),(3960,2336,16)],'tops')
    items=[[t['x'],-t['y']]for t in a['entities']if t['type']=='refill']
    need(items==[[3928,2320]],'item')
    def clear(x,g,t=6):
        return all((i,j)not in F for i in range((x-4)//8,(x+3)//8+1)
                   for j in range((-g-t)//8,(-g-1)//8+1))
    pts={(x,g)for x in range(3676,3989)for g in range(2184,2433)if clear(x,g)}
    live={z for z in pts if 2192<=z[1]<=2410}
    need(min(x for x,g in live)==3708 and max(x for x,g in live)==3980,'sides')
    subset=lambda x,g:x>=3829 or (x>=3812 and g<=2242)
    seeds={u for u in live if subset(*u)}
    seen=set(seeds);q=deque(seeds);dropped=set();edges=0
    while q:
        x,g=q.popleft()
        for dy in (-1,0,1):
          for dx in (range(-5,6) if dy!=0 else (-1,1)):
            p=(x+dx,g+dy)
            if p not in pts:continue
            if x>=3829 and p[0]<3829 and g>=2344:
                dropped.add((x,g,*p));continue
            edges+=1
            if p not in seen:seen.add(p);q.append(p)
    need(min(x for x,g in seen)>=3812 and len(seen)==22488 and min(g for x,g,_,_ in dropped)==2344,'front cut')
    need(len(pts)==35497 and len(dropped)==1566,'cut enumeration')
    need(all(g<=2266 for x,g in live if 3733<=x<=3747),'cap')
    # map envelopes should include all supports at the top of a possible fall
    layers=defaultdict(list)
    for x,g in live:
        if not clear(x,g-1) or any(g==h and a-3<=x<=a+w+3 for a,h,w in boards):
            layers[g].append(x)
            need(clear(x,g,11),('stand',x,g))
    high=sorted(h for h in layers if h>=2266)
    need(high==[2296,2320,2328,2336,2344],'drip anchors')
    for x0,b,w in boards:
        for x in range(x0-3,x0+w+4):
            # No upward spikes at a possible drift/snap probe around this slat.
            for t in a['entities']:
                if not t['type'].startswith('spikes'):continue
                pair=t['x'],-t['y']
                need(abs(pair[1]-b)>30 or pair[0]-x>10 or x-pair[0]>t.get('width',4)+10,'drift blocker')
    for h in range(2184,2193):
        need([x for x in range(3676,3989)if clear(x,h)]==list(range(3812,3829)),'down')
    for h in range(2411,2417):
        need([x for x in range(3676,3989)if clear(x,h)]==list(range(3708,3725)),'top')
    # A return: there is one shaft in which a retention can be brought through.
    for t in (6,11):
        for h in range(2182,2216):
            need([x for x in range(3790,3858)if clear(x,h,t)]==list(range(3812,3829)),'both walls')
    need((5*160+6*40)*4473933*100<1734*268435456,'first well')
    return dict(air=len(pts),seed=len(seeds),seen=len(seen),followed=edges,removed=len(dropped),
        supports=[[h,min(xs),max(xs),len(xs)]for h,xs in sorted(layers.items())],
        items=items,boards=boards,types=kinds)
if __name__=='__main__':print(picture10())
~~~~~~

<a id="src-shuttle-inverse-py"></a>
## shuttle_inverse.py

[回到本节](README.md)

~~~~~~python
"""Backwards calculation, in milli-pixels. The max clock is the shortest time,
not a requirement to charge at a prescribed moment."""
from shuttle_cut import *
def slab(goal,s):
    if goal>(s+1)*1000:return goal
    return min(goal,max((s-19)*1000,goal-1000),max((s-6)*1000,goal-7000))
def retreat(goal,bands):
    return min([goal]+[slab(goal,s)for s in bands])
def prior_day(next__,bands,cap=3170):
    r=[retreat(next__[min(11,j+1)]-(4001 if j<10 else cap),bands)for j in range(12)]
    r[-1]=min(r[-1],retreat(next__[0],bands))
    return r
def rates(goal,bands,n):
    h=[[1000*goal]*12]
    for _ in range(n):
        y=prior_day(h[-1],bands)
        for j,b in enumerate(y):
            dest=min(11,j+1);v=4001 if j<10 else 3170
            for x in [b-1,b]:
                a=plus(x,bands)
                ok=a+v>=h[-1][dest]or(j==11 and a>=h[-1][0])
                need(ok==(x>=b),'inverse step')
        h.append(y)
    return h
def audit_pins():
    top=rates(2344,[2216,2336],38)
    crest=rates(2411,[2320],38)
    need(min(crest[37])>2267000>=min(crest[38]),'final shaft')
    chart=phaseChart()
    for i in range(12):
        for h in range(2192,2412):
            k=next(j for j,v in enumerate(top)if v[i]<=1000*(h+1))
            need(chart[i][h-2192]==k,'top')
    fall=[-2266000]
    while fall[-1]>-2410000:
        a=fall[-1]-4001
        b=min([a]+[(-s-3)*1000 for s in [2296,2320,2328,2336,2344]if a<=(1-s)*1000])
        fall.append(b)
    d=[next(j for j,v in enumerate(fall)if v<=(1-h)*1000)for h in range(2192,2412)]
    need(d==lands()[-1]and d[2344-2192]==16,'fall')
    return dict(top=top,crest=crest,fall=fall)
if __name__=='__main__':
    for k,v in audit_pins().items():print(k,v[-2:])
~~~~~~

<a id="src-shuttle-n-py"></a>
## shuttle_n.py

[回到本节](README.md)

~~~~~~python
"""Upper/lower re-entrant shaft. Account for the need to visit both sides."""
from pathlib import Path
import sys
SH=Path(__file__).resolve().parent
sys.path.insert(0,str(SH.parent/'ridge6c'))
from ridge_price import *
slots10=SH/'layers'
def terrain10(tag=None):
    _,r,_,F=atlas()
    gen=[(t['x']-3664,t['y']+2424-3,t['width'],3)for t in r['10a']['entities']if t['type']=='spikesUp']
    return tile(3664,2424,gen)
def core10():
    s=su.contour()
    s=between(s,'inline int boardAt(','inline bool lip(','''inline int boardAt(int x,int){
    if(x>=53&&x<=75)return 104;
    if(x>=149&&x<=171)return 208;
    if(x>=293&&x<=315)return 88;
    return 310;
}
''')
    s=between(s,'    if(y>=240||x<20)','    Meta &m=at(x,y);','''    if(y>232)return;
    req(x>=44&&x<=316&&y>=5,"enclosure");
    if(x>=253&&x<=275&&y>=97&&y<=122)a.charged=1;
''')
    s=between(s,'    if(x>=99)census','    trans[2]++;','''    const int g=2424-y;
    census(0,x);
    if(x>=220)census(1,g-2191);
    if(g>=2344)census(2,x);
    if(x<=164&&g>=2296)census(3,317-x);
    if(x<=80)census(4,g-2191);
    if(x<=92)census(5,g-2191);
    if(x<=68)census(6,g-2191);
''')
    s=su.overlay(s,[('    if(false){','    if(y<=13){'),
                    ('    if(x<14)return;','    if(x<38)return;'),
                    ('if(b<12)continue;','if(b<38)continue;'),
                    ('for(int n:{105*YS,160*YS,3150,120*YS})','for(int n:{105*YS,160*YS,3150,185*YS})')])
    return su.clip(s)
GATE=r'''constexpr char entryType='Z';
void launch(){
    blank=false;
    for(int i=0;i<3;i++)if(KINDS&(1<<i))for(int x=148;x<=164;x++){
        Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();
        if(i==2){
            if(x!=160)continue;
            a.clk=12;
            src->put(address(160,208,N,a,0),a,0);continue;
        }
        a.vx(0);a.vy(105*YS);a.jump=12;
        if(i==1)for(int j=0;j<4;j++)a.wr[j]=a.wl[j]=HI;
        a.attack=i==0?18:0;
        a.extra=a.i2=18;a.hop=1;a.refund=12;
        req(!rock(x,227),"aperture");
        for(int t:{0,1}){
            a.mark=t;src->put(address(x,227,N,a,0),a,0);
        }
    }
}
'''
def bases10(s,kind):
    return between(s,'constexpr char entryType','#ifndef PROFILE',GATE.replace('KINDS',str(kind)))
def section10(n,kind=3,mode=64,rule=None):
    s=bases10(core10(),kind)
    if rule:s=su.pcode(s,rule)
    return Scheme('north10',n,mode,s)
def try10(k,s,h=False,prev=None):
    t=probe(k,s,terrain10,prev,SH,h,345)
    data=[list(map(int,a.split())) for a in t.splitlines() if a and a[0].isdigit()]
    print('gates',[[next((r[0]for r in data if r[5+i]>=h),0),max(r[5+i]for r in data)]
           for i,h in [(1,153),(3,1),(4,1),(6,129),(6,220)]])
if __name__=='__main__':
    try10(sys.argv[1],section10(*map(int,sys.argv[2:])))
~~~~~~

<a id="src-shuttle-price-py"></a>
## shuttle_price.py

[回到本节](README.md)

~~~~~~python
"""All route prices viewed from first receipt of room 9. Flexible payment for later work."""
from shuttle_cut import *
def path0(g,u,v,omit=(),skip=()):
    # Free returns to 1 are zero, including their repeated use
    h={u:(0,[u])}
    for _ in range(len(g)):
        for a,(price,p)in list(h.items()):
            for b in g[a]:
                n=price+int(b!='1')
                if b in omit or(a,b)in skip or b in h and h[b][0]<=n:continue
                h[b]=n,p+[b]
    return h.get(v)
def first9():
    g=cert('bubblegate')['cut']['adj']
    need('9c'in g['9']and ['9','9c']in cert('spindle')['paths']['forbidden'],'side')
    # The last price of each row assumes only the indicated prefix.  Free
    # returns from any room cost another complete access from the start.
    need(path0(g,'1','9')[0]>6,'reset')
    p=[['9']];d=[]
    for i in range(1,6):
        p=[u+[v]for u in p for v in g[u[-1]]
            if v not in ('1','10')and (u[-1],v)!=('9','9c')]
        d+=[u for u in p if u[-1]=='10a']
        p=[u for u in p if u[-1]!='10a']
    need(sorted(u for u in d if len(u)<6)==sorted(cert('cam9')['other']['words']),'cover')
    need([u for u in d if len(u)==6]==[['9','9b','9c','9','9b','10a']],'fifth')
    act=min(55,26+41)-2
    fees=[]
    for u in d:
        if len(u)==3:fees.append(['direct',177]);continue
        if u[1]=='8b':fees.append(['cold',181]);continue
        need(u[1]=='9b','arm')
        fees.append(['other',40+act+37*(len(u)-2)])
    fees.append(['six',6*37])
    need(min(x[1]for x in fees if x[0]in ('other','six'))==204,'circuit')
    # No mandatory time order inside the last 10a. Even going back to the
    # previous aperture and coming in again is allowed.
    need('9b'in g['10a']and '10a'in g['9b']and
      set(x for x,v in g.items()if '10a'in v)-
        {'11:E','12','12z','12a','end'}=={'9b'},'only from below')
    return dict(words=d,charges=fees)
def postZ():
    g=cert('bubblegate')['cut']['adj']
    viaA=path0(g,'10a','11z',('11:E','12'),[('10a','10')])
    need(viaA==(4,['10a','9b','10','11:W','11z']),'early route')
    pre=path0(g,'11:E','11z',['12'],[('11:E','11z')])
    ret=path0(g,'11z','10a',['12','11:E'])
    later=path0(g,'12','11z',['end'])
    post=path0(g,'11z','end')
    preds=lambda y:sorted(x for x in g if y in g[x])
    need([preds(k)for k in ['11:E','12','12z','12a','end']]==[['10a','12','12z'],
          ['11:E','12a','12z'],['12'],['12','end'],['12a']],'return cycle')
    need([v[0]for v in (pre,ret,later,post)]==[3,3,2,7],'tape')
    anywhere=cert('returngate')['bill']
    need([anywhere[k]for k in ('wide','east11','from12ToEnd','universalTerminal')]==[102,57,104,18],'last')
    need(cert('ridge')['bill']['throughEnd']==225,'whole')
    # Invoice AFTER first E if still before 11:E, AFTER first 11:E otherwise.
    early=min(2*37+23+32+80,5*37)+ret[0]*37+102+225
    late0=(pre[0]+ret[0])*37+102+57+104
    late1=min(102+40,86+31+40)+(later[0]+post[0])*37
    need([early,late0,late1]==[623,485,475],'tape branches')
    return dict(edges=[viaA,pre,ret,later,post],early=early,late=[late0,late1])
def bill10(dry=159,respawn=133,front=2286,from12=211,room11=102):
    b=cert('ridge6c')['bill'];p=cert('cam9')['bill'];n=b['first9']
    need(b['lower']==front and p['after9']==b['after9']==[755,791]and
         p['through11']==[355,355]and p['westWays']==[642,628]and
         p['prices11']==[102,110]and p['ordinary']==353 and p['detour']==368,'initial')
    m=first9()
    z=postZ()
    a=min(dry,respawn+26)+40
    v=min(a,80+178,111+102)
    broad=174
    # Ordinary induction: last 10a falls back to a cold case through
    # 9b if the only excursion was 10a -> 9b -> 10a (two side cameras).
    approach=[q+(v if k in ('cold','direct')else broad)for k,q in m['charges']]
    base=min(approach)
    post=[room11+40+from12,86+31+40+from12]
    fees=[base+min(post)+47,base+min(z['late']),177+z['early']]
    e=min(fees);w=791
    L=n+min(e,w);W=n+w
    need(W<cert('fuse')['guard']and L<b['upper'],'time')
    return dict(gates=m,tape=z,firstEntry=a,allReturns=v,through11=approach,
        tail=post,east=fees,prior=front,counter=[min(177+582,fees[0]),min(177+v,181+174)+400],
        bill={**b,'after9':[e,w],'lower':L,'west':W,'ms':17*L,'westMs':17*W,'gap':b['upper']-L})
if __name__=='__main__':
    q=bill10();print(q['gates'],q['tape'],q['bill'])
~~~~~~

<a id="src-shuttle-rows-py"></a>
## shuttle_rows.py

[回到本节](README.md)

~~~~~~python
"""Static colour proofs for the three joined passages."""
from shuttle_tides import *
su.rules['silk10']=r'''
    if(x>=196||channel>=1640)flags|=1+2;
    if(x<=143)flags|=2;
    if(x>=235&&y<=136){
        flags|=128;
        if(a.l>=800||a.wl[0]>=800)flags|=8;
        if(a.l>=1440&&y<=102)flags|=16;
    }
    if(x>=80&&x<=210&&a.l>900)flags|=4;
    if(x<=77&&y<165&&a.high)key|=K(a.high)<<58;
'''
su.rules['rib10']=r'''
    flags|=2;
    if(x>=188){
        flags|=1+128;
        if(y<137)flags|=8+256;
        if(day<=48&&channel>1030)flags|=4;
    }
    if(x<120){
        flags|=1+128+8;
        if(y>94||a.charged)flags|=16;
        if(a.high)key|=K(a.high)<<58;
    }
    if(a.l>=1080)key|=K(min(26,(a.l-1080)/210+1))<<49;
'''
def make10(key):
    if key=='a':return ascend10(158),None
    if key=='b':return ascend10(158,key='silk10'),'a'
    if key=='c':return ascend10(158,key='rib10'),'b'
    if key=='r':return ascend10(132,4),None
    raise ValueError(key)
def ledger10(key,mode='both',san=False):
    s,prev=make10(key)
    return draw10(key,s,prev,mode,san)
if __name__=='__main__':
    for k in sys.argv[1:]:
        a=ledger10(k)
        if not a['data']['first']:break
~~~~~~

<a id="src-shuttle-tides-py"></a>
## shuttle_tides.py

[回到本节](README.md)

~~~~~~python
"""Clock and two physical milestones. Only an endpoint of an outer layer needs to survive."""
from shuttle_n import *
from functools import lru_cache
def plus(y,bands):
    b=[y]
    for s in bands:
        if y>=(s-19)*1000:b.append(min(1000*(s+1),y+1000))
        if y>=(s-6)*1000:b.append(min(1000*(s+1),y+7000))
    return max(b)
def up(start,h,p,phase=None):
    a=[start if phase is None or phase==i else -9999999 for i in range(12)]
    history=[max(a)]
    for i in range(90):
        if max(a)>=h:return history
        a=daily([plus(x,p)for x in a])
        history.append(max(a))
    raise ValueError((start,h,p))
def drip(start,end=-2266000):
    b=start;hist=[b]
    while b<end:
        z=b
        for h in [2344,2336,2328,2320,2296]:
            if b>=(-h-3)*1000:z=max(z,(1-h)*1000)
        b=z+4001
        hist.append(b)
    return hist
@lru_cache(None)
def lands():
    rise=up(2267000,2411000,[2320])
    fall=drip(-2343000)
    pin=up(2193000,2344000,[2216,2336])
    d=[len(drip((1-h)*1000))-1 for h in range(2192,2412)]
    need(len(rise)-1==38 and d==sorted(d),'monotone')
    return rise,fall,pin,d
@lru_cache(None)
def phaseChart():
    m=[]
    for phase in range(12):
        r=[len(up((h+1)*1000,2344000,[2216,2336],phase))-1 for h in range(2192,2412)]
        need(sorted(r,reverse=True)==r,'monotone to first')
        m.append(r)
    return m
def cpp(a):
    return '{'+','.join(map(str,a))+'}'
def reserve10(allow=0):
    rise,fall,pin,d=lands()
    # crossing R either on this read or in the past is handled by the present x;
    # the third curtain debt is not charged twice to a returning player.
    p=phaseChart()
    return f'''    const int n=stopAt-day;
    if(1000*(2410-g)>4001*n+62000)return;
    if(x>=84){{
        constexpr int wet[220]={cpp(d)};
        constexpr int one[12][220]={cpp(list(map(cpp,p)))};
        if(n<{len(rise)-1-allow})return;
        if(n<wet[g-2192]+{len(rise)-2-allow})return;
        if(x>=165||(x>=148&&g<=2242)){{
            int q1=dash(q)?min(int(a.clk),11):11;
            if(n<one[q1][g-2192]+{len(fall)-1+len(rise)-1-2-allow})return;
        }}
        int k=n-{len(rise)-2-allow};
        if(k<=18){{
           int u=max(1950,int(a.l));for(int i:a.wl)u=max(u,i);
           int c=(k<=12?148:179);
           if(u<HI&&(x-83-6*k)*72000LL>1LL*c*k*(2*u+246*(k+1)))return;
        }}
    }}
'''
def ascend10(n,kind=3,mode=64,key=None,shift=0,mut=None):
    z=section10(n,kind,mode,key)
    s=chan.inject(z.source,'    census(0,x);',reserve10(shift)+'    census(0,x);')
    if mut:s=mut(s)
    return Scheme(z.tag,n,mode,s)
def draw10(tag,s,prev=None,mode='both',san=False,timeout=535):
    return go(tag,s,terrain10,prev,slots10,mode,san,timeout=timeout)
if __name__=='__main__':
    print(lands()[:2])
    try10(sys.argv[1],ascend10(*map(int,sys.argv[2:])))
~~~~~~

<a id="src-verify-shuttle-py"></a>
## verify_shuttle.py

[回到本节](README.md)

~~~~~~python
"""Run without flags to verify the sealed price. Use --arcs i j to
recompute that range of paid preimages (order a b c d e r)."""
from shuttle_price import *
from shuttle_inverse import audit_pins
from lace10 import opening1
from weft10 import official10,trial10
import verify_ridge6c as north
import argparse,hashlib
def precedents():
    p='7a3efbbc7c9220f2b20972f6ad576dde1c372d60c9f451934fe3e60c2d28d725'
    need(sh(RG/'certificate.json')==p,'North')
    b=cert('ridge6c')
    need(b['parents']==north.sources186()and b['bill']==new186()['bill'],'trunk')
    for k,w in b['files'].items():need(sh(RG/k)==w,'source '+k)
    prev={k:sh(P/k/'certificate.json')for k in
       'ridge6c cam9 arc12a hem ridge returngate lock12 thimble bubblegate fuse spindle'.split()}
    return prev
def entries10(arcs=None,san=False):
    colors='abcder'
    if arcs:need(0<=arcs[0]<arcs[1]<=len(colors),'limits')
    q={};st={};stats=[];runs=[0]*3
    for i,k in enumerate(colors):
        s,p=opening1(k)
        prev=(slots10/(p+'.bin')) if p else None
        if arcs and arcs[0]<=i<arcs[1]:draw10(k,s,p,'read',san,timeout=550)
        q[k]=v=chan.row(slots10,k,s,prev)
        j=v['entry']['data']
        for suf in ['bin','out','gz','entry.json','checked.json']:
            name=k+'.'+suf;st[name]=sh(slots10/name)
        runs=[v+w for v,w in zip(runs,v['checked']['checks'],strict=True)]
        stats.append([k,s.ticks,j['first'],j['roots'],j['slots']])
        # The first projection aliases attack and storage per x,mark.
        # b/c distinguish them through storage bits, d/e through attack.
        need(j['roots']==[[34,34,34],[68,68,34],[68,68,34],[68,68,34],
              [0,68,0],[0,1,0]][i],'per-row root identities')
    need([m[2]for m in stats]==[143,147,151,158,0,0],'milestones')
    need(all(t[1]==158 for t in stats[:5])and stats[-1][1]==132,'dates')
    need(all(t[3][0]==0 and t[4]==0 for t in stats[4:]),'not a refusal')
    return dict(rows=stats,entries=q,stamps=st,checks=runs,
        map=hashlib.sha256(terrain10().encode()).hexdigest())
def positive10(films=False):
    path=SH/'lens.json';b=read(path)
    if films:keep(path,official10())
    z=Scheme('cuffed',190,64,collar(section10(190).source))
    tests=[trial10(b['samples'],z,loss)for loss in [False,True]]
    need(tests==[[824,0,0],[824,153,0]],'comparison')
    return dict(source=sh(path),film=b['fees'],comparisons=tests,stats=b['stats'])
def verify10(write=False,arcs=None,sanitize=False,films=False):
    f=SH/'certificate.json';need(not write or not f.exists(),'sealed')
    p=precedents()
    t=picture10();a=audit_pins();rows=entries10(arcs,sanitize)
    c=positive10(films)
    ln=chan.panes.proofs(write,SH,'Basis.lean','Shuttle')
    q=bill10();need(q['bill']['lower']==2307 and q['bill']['west']==2322 and q['bill']['gap']==580,'total')
    names='shuttle_n shuttle_tides shuttle_rows cuff10 loom_cuff lace10 shuttle_cut shuttle_price shuttle_inverse weft10 verify_shuttle'.split()
    files={name:sh(SH/name)for name in [n+'.py'for n in names]+['Basis.lean','Shuttle.lean']}
    keep(f,dict(parents=p,files=files,cuts=t,reverse=a,closure=rows,films=c,**q,lean=ln,gameAdvanced=False),write)
    print('Shuttle',q['bill']['lower'],q['bill']['west'],q['bill']['gap'],len(ln),rows['checks'],sh(f))
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for s in ['write','films','sanitize']:parser.add_argument('--'+s,action='store_true')
    parser.add_argument('--arcs',nargs=2,type=int)
    verify10(**vars(parser.parse_args()))
~~~~~~

<a id="src-weft10-py"></a>
## weft10.py

[回到本节](README.md)

~~~~~~python
"""Read only the original chapter-start file and tools' saved room states."""
from shuttle_rows import *
import contact8 as co
def official10():
    g,m=co.g,co.video
    w=g.sim.expand(g.ROW[15])
    words=g.sim.expand(g.join(g.ROW));j=read(m.game('10a'))['frame']-read(g.START)['frame']
    need(len(w)==204 and words[j:j+len(w)]==w,'10a')
    ctrl=dict(inputs=g.sim.compress(w),time=True)
    full=g.runs([dict(inputs=g.sim.compress(words),time=True,stop_on_room=False)])[0]
    local=next(m.bat('10a',[ctrl]))
    need(local['frames']==full['frames'][j:j+len(w)]and local['time']==186*170000 and local['stop']=='room'and
           local['detail']=='11'and full['time']==2887*170000 and full['events'][-1][1:]==['cutscene','end_city'],'state')
    edit=['','R','L','G','U,G','D','R,G','L,G','L,D','R,D','L,G,U','R,J,G','R,K','L,J','J,K','G,J','G,K',
       'U,X','U,Z','R,Z','L,Z','R,D,X','L,D,X','L,U,X','R,U,Z','L,J,X','U,G,J','R,G,K','L,G,K']
    dates=[0]+[a//170000 for a in local['times']]
    arr=[];tasks=[]
    for r,d in enumerate(dates[1:]):
        if d==dates[r]:continue
        for i,b in enumerate(dict.fromkeys([w[r]]+edit)):
            arr.append((d,r,i));tasks.append(dict(inputs=g.sim.compress(w[:r]+[b]),time=True,player=True,rows='last'))
    obs={};pairs={};cnt=Counter()
    journey=[]
    prevSide=False
    for out,(d,r,i)in zip(m.bat('10a',tasks),arr,strict=True):
        need(out['time']==170000*d,'date')
        if out['stop']=='death':
            need(i,'terminal');cnt['death']+=1;continue
        if out['stop']=='room':
            if out['detail']=='9b':cnt['return']+=1;continue
            need(out['detail']=='11','direction')
            cnt['exit']+=1
            if i:continue
            journey.append([d,*out['player']['Position']]);continue
        need(out['stop']=='done','input')
        b=m.S.real(out['player'])
        if not i:
            obs[d]=b;journey.append([d,*b[:2]])
        if d==1:continue
        a=obs[d-1];cnt['paid']+=1
        if a[2]==2:cnt['request']+=1
        if b[29]and not a[29]:cnt['refill']+=1
        if any(a[11:19]):cnt['credit']+=1
        if b[33]:cnt['crouch']+=1
        if b[1]<=-2411:cnt['pass']+=1;continue
        target=tuple([d,0,a[0]-3664,a[1]+2424]+a[2:]+[b[0]-3664,b[1]+2424]+b[2:])
        pairs.setdefault(target,[r,i])
    need(len(journey)==186,'all')
    times=[next(z for z in journey if test(*z))for test in (
        lambda d,x,y:y<=-2344,lambda d,x,y:x<=3828 and y<=-2339,lambda d,x,y:x<=3744,
        lambda d,x,y:x<=3744 and y<=-2320,lambda d,x,y:y<=-2411)]
    return dict(states=[sh(k)for k in (g.EXE,g.START,g.MOVIE,m.game('10a'))],edit=edit,
        fees=times,stats=dict(cnt),journey=journey,samples=list(map(list,pairs)),which=list(pairs.values()))
def trial10(rows,z,loss=False):
    src=z.source
    s=co.video.probe_code(src)
    s=chan.inject(s,'if(w.y<=EV){','if(w.y<=13){')
    if loss:s=chan.inject(s,'    if(a.charged&&a.clk==12){','    if(false&&a.charged&&a.clk==12){')
    with tempfile.TemporaryDirectory(dir=SH)as t:
        d=Path(t);f=d/'map';r=d/'rows'
        f.write_bytes(terrain10().encode())
        r.write_bytes(''.join(' '.join(map(str,[i,*q]))+'\n'for i,q in enumerate(rows)).encode())
        try:y=wsl(chan.hall.compile(d,s),f,r,str(z.mode),'full')
        except subprocess.CalledProcessError as b:
            log=SH/f'review-compile-{time.time_ns()}.log'
            log.write_text(str(b.stderr)+'\n'+str(b.stdout),encoding='utf8')
            print(log.name,str(b.stderr)[:362]);raise
        row=y.strip().splitlines()[-1].split()
        if not(row[:2]==['tested',str(len(rows))] and int(row[3])>=0 and (int(row[3])>0)==loss):
            log=SH/f'review-transition-{time.time_ns()}.log'
            log.write_text(y,encoding='utf8');print(log.name,y[:480]);raise ValueError(row)
        return list(map(int,row[1::2]))
if __name__=='__main__':
    f=SH/'lens.json'
    if not f.exists():keep(f,official10(),True)
    v=read(f)
    print(v['fees'],v['stats'])
    for d in (False,True):print(trial10(v['samples'],section10(190),d))
~~~~~~
