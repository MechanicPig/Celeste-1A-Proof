# strake6a · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Strake.lean](Strake.lean)

- [aisle.py](#src-aisle-py)
- [berth.py](#src-berth-py)
- [couple.py](#src-couple-py)
- [Fares.lean](#src-fares-lean)
- [ivy.py](#src-ivy-py)
- [matched.py](#src-matched-py)
- [micro.py](#src-micro-py)
- [pier.py](#src-pier-py)
- [pilot.cc](#src-pilot-cc)
- [reach.py](#src-reach-py)
- [reflag.py](#src-reflag-py)
- [renewbeam.py](#src-renewbeam-py)
- [skbid.py](#src-skbid-py)
- [skive.py](#src-skive-py)
- [skseal.py](#src-skseal-py)
- [sledger.py](#src-sledger-py)
- [slope.hpp](#src-slope-hpp)
- [spay.py](#src-spay-py)
- [sprung.py](#src-sprung-py)
- [stake.py](#src-stake-py)
- [starboard.py](#src-starboard-py)
- [strake.py](#src-strake-py)
- [totalcut.py](#src-totalcut-py)
- [traceV.py](#src-tracev-py)
- [treatment.py](#src-treatment-py)
- [vein.py](#src-vein-py)
- [verify_strake.py](#src-verify-strake-py)
- [voyage.py](#src-voyage-py)
- [vpilot.cc](#src-vpilot-cc)
- [wakepath.py](#src-wakepath-py)
- [ward.py](#src-ward-py)
- [warp.py](#src-warp-py)
- [yardage.py](#src-yardage-py)
- [yaw.py](#src-yaw-py)

<a id="src-aisle-py"></a>
## aisle.py

[回到本节](README.md)

~~~~~~python
"""Static buyers, distinct predicates for the two west alarms and upper accesses."""
from ivy import *
def staticSK(k):
    who,x,lo,hi,goal,style,step,extra=k.split('_')
    bill=f'{"E" if who=="Z" else who}_{goal}_{x}_{style}_2_7:{lo}:{hi}:{step}/0'
    n,m,s,g=timedF(bill)
    if who=='Z':
        s=mx.overlay(s,[
        ('        if(g<=1210||g>=1296)return;', '''        if(g>=1291){early(x,y,q,a);return;}
        if(g<=1210)return;'''),
        ('if(max(g+1,1137)*1000+4001*(stopAt-day)<1254000)return;', 'if(max(g+1,1137)*1000+4001*(stopAt-day)<1269000)return;'),
        ('census(9,g-1000);early(x,y,q,a);return;', 'census(9,g-1000);return;')])
    s=signedSK(zeroF(s,7),256 if int(extra)&1 else 0)
    return n,m,s,g
def goSK(name,k,parent='year',audit=False,fn=staticSK):
    n,m,s,g=fn(k)
    from voyage import reelsSK
    body=reelsSK(parent)
    if audit:s=rg.mk.redH(s)
    t0=time.monotonic();print(name,k,parent,n,len(body)//64,flush=True)
    out=evalSK((n,m,s,g,'grid.arm',body))
    depositH(STT/(name+'.static'),out.encode(),True)
    goal=next((t for t in out.splitlines()if t.startswith('Goal ')),None)
    print(name,'seconds',round(time.monotonic()-t0,1), 'threshold',int(goal.split()[1])+105 if goal else 106+n,goal,out.splitlines()[-1][:107],flush=True)
def cliSK():
    for z in sys.argv[1:]:
        if ':'in z:goSK(*z.split(':'),fn=sharpAS)
        else:
            k=z.lstrip('!+?')
            if z==k:issueI(k,'draft',fn=staticSK)
            if not z.startswith('?'):issueI(k,'test' if z.startswith('!')else 'mark',fn=staticSK)
            readI(k)

def sharpAS(k):
    parts=k.split('_')
    bits=int(parts[-1]);b=k[:k.rindex('_')+1]+str(bits&1)
    n,m,s,g=staticSK(b)
    return n,m,timedF.__globals__['tuneB'](s.replace('    [[maybe_unused]] int channel=max<int>(a.r,a.wr[0]);\n',''),str(bits>>1)),g
if __name__=='__main__':cliSK()
~~~~~~

<a id="src-berth-py"></a>
## berth.py

[回到本节](README.md)

~~~~~~python
"""Strengthened liveness obligation: encountering a *possible* V after
a history not marked as affected must not kill an unboarded prefix."""
from voyage import *
def anchorSK(*args):
    n,m,s,g,k,d=wetSK(*args)
    # Unmarked V sells no token but retains ALL the normal transitions.
    s=chan.inject(s,'    if(vx){\n        if(day<=8||!inlet)return;',
                    '    if(vx&&day>8&&inlet){')
    return n,m,s,g,k,d
from types import FunctionType
checkAnchor=FunctionType(sailorSK.__code__,dict(sailorSK.__globals__,wetSK=anchorSK),
          'checkAnchor',sailorSK.__defaults__)
from spay import MOTORS
songs={z.split(':')[0]:'float'+z for z in MOTORS+['aft:w:fore:123:124:137:1:4'] if ':w:' in z}
def floatSK(name,act):
    a=checkAnchor(songs[name],act)
    ref=':'.join(songs[name].split(':')[1:])
    n,m,b,g,k,d=wetSK(ref.split(':')[1],*map(int,ref.split(':')[2:]))
    need((STS/(name+'.cc')).read_bytes()==b.encode(),'before arm')
    # Stronger claim of identical flow REFUTED in the two cases below.
    # Keep the extra live states, not the old stopping rule.
    def totals(k):
        lines=(STT/(k+'.wave')).read_text().splitlines()
        need(len(lines)==n+2 and lines[-1].endswith('red 0 tainted 0 support 0 terminal 0'),'final assertion')
        return [int(rows.split()[4]) for rows in lines[1:-1]]
    fee=[v-u for u,v in zip(totals(name),totals('float'+name),strict=True)]
    ref={'quay':[0]*5+[4,430,2991,8690,21595,47523,0],'aft':[0]*11+[56,1430,0]}.get(name,[0]*n)
    need(fee==ref,'newly retained V alternatives')
    need(a['summary'].endswith('terminal 0') and a['raw']==digestH(d) and
        a['summary'].split()[1]==str({'quay':357978092,'aft':40286331}.get(name,int(read(STS/(name+'.bills'))['summary'].split()[1]))),'continued rides')
    a['extra']=fee
    return a
if __name__=='__main__':
    for k in sys.argv[2:]or songs:floatSK(k,sys.argv[1])
~~~~~~

<a id="src-couple-py"></a>
## couple.py

[回到本节](README.md)

~~~~~~python
"""Opposite credit facets, self-contained change to static 6b, the
outlet key and the cold supply coordinates remain unchanged."""
from spay import *
def coupledX(s,mark,bit):
    inc=(ST6/'slope.hpp').read_text(encoding='ascii')
    s=mx.overlay(s,[
        ('    void vx(int n){r=n;l=-n;}',inc+'    void vx(int n){r=n;l=-n;unitX(n);}'),
        ('void fresh(int n){r=l=n;}','void fresh(int n){r=l=n;unitX(n);}'),
        ('void reverse(int n){r=', 'void reverse(int n){optionX(n);r='),
        ('void zeroX(){ax=bx=Q/2;}', 'void zeroX(){ax=bx=Q/2;unitX(r);}'),
        ('void freeX(){ax=bx=Q;}', 'void freeX(){ax=bx=Q;unitX(r);}'),
        ('sizeof(Sky)==48&&','sizeof(Sky)==80&&offsetof(Sky,m)==48&&'),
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
                    h.r=upper;'''),
        ('sizeof(Spot)==64','sizeof(Spot)==96'),
        ('array<uint64_t,6>>(v)==bit_cast<array<uint64_t,6>>','array<uint64_t,10>>(v)==bit_cast<array<uint64_t,10>>'),
        ('    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);', '''    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    if(a.m[0]!=a.I)pos=min(pos,10*int(a.m[0])+1);'''),
        ('sizeof(Receipt)==64','sizeof(Receipt)==96&&offsetof(Receipt,a)==16'),
        ('Receipt z{};', 'Receipt z{};'),
        ('file.read((char*)&z,sizeof(z))','file.read((char*)&z,64)'),
        ('sub.a.l=-low;', 'sub.a.l=-low;'),
        ('dataQ[p.date-104].push_back(sub);','sub.a.unitX(sub.a.r);dataQ[p.date-104].push_back(sub);'),
        ('Sky u{};u.either();src->put(address(6,160,N,u,0)','Sky u{};u.resetX();u.either();src->put(address(6,160,N,u,0)')])
    need(s.count('z.r=add(z.r,240);')==2,'climbing')
    s=s.replace('z.r=add(z.r,240);','z.r=add(z.r,240);z.shiftX(241);')
    if mark:
        s=mx.overlay(s,[
          ('using I=array<int16_t,48/2>;using U=array<uint8_t,48>;', 'using I=array<int16_t,80/2>;using U=array<uint8_t,80>;'),
          ('for(unsigned j=32;j!=x.size();++j)x[j]=max(x[j],y[j]);','''for(unsigned j=32;j!=48;++j)x[j]=max(x[j],y[j]);
        for(int i=0;i<16;i++){
            int j=48+2*i;
            const int value=max(int(m[i]),int(p.m[i]));
            x[j]=value;x[j+1]=value>>8;
        }''')])
    else:
        s=mx.overlay(s,[('struct Triple{__m128i a,b,c;};','struct Triple{__m128i a,b,c,d,e;};'),
           ('_mm_max_epu8(v.c,w.c)', '_mm_max_epu8(v.c,w.c),_mm_max_epu16(v.d,w.d),_mm_max_epu16(v.e,w.e)')])
    if bit&1:
        s=chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;',r'''    if(channel>1700&&x>=52){
        key&=~(K(63)<<42);key|=K(min(63,1+(channel-1700)/94))<<42;
    }
    if(day<=6)key|=K(inlet)<<63;''')
    if bit&2:
        s=chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;',r'''    if(channel>1850&&x>=52){
        key|=K(a.ax/1201)<<34;key|=K(a.clk/4)<<38;
    }
    if(day<=6)key|=K(inlet)<<63;''')
    if bit&4:
        s=chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;',r'''    if(x>=78&&x<=185&&channel>2160&&y>=251){
        key|=K(a.jump)<<48;
        key|=K(a.ay/901)<<59;
        key|=K(bool(a.half))<<54;
        key|=K(a.u>0)<<57;
    }
    if(day<=6)key|=K(inlet)<<63;''')
    if bit&8:
        s=chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;',r'''    if(x>=145&&channel>2310){
        key|=K(a.jump)<<48;
        key|=K(a.ay/901)<<59;
        key|=K(a.u>0)<<57;
        key|=K(a.clk/3)<<38;
    }
    if(day<=6)key|=K(inlet)<<63;''')
    return s
def testX(txt,act):
    name,origin,arg,tag=txt.split(':')
    n,m,s,g=sharpAS(arg)
    check=not name.startswith('try')
    if check:s=rg.mk.redH(s)
    s=coupledX(s,check,int(tag))
    data=reelsSK(origin)
    t0=time.monotonic();p=STT/(name+'.slope')
    if act=='read':q=p.read_bytes()
    else:
        print(txt,len(data)//64,flush=True)
        q=evalSK((n,m,s,g,'grid.arm',data)).encode()
        depositH(p,q,act=='scan')
        print(name,round(time.monotonic()-t0,1),q.splitlines()[-1],flush=True)
    if act!='scan':depositH(STS/(name+'.cc'),s.encode(),act=='mark')
    if check:need(q.splitlines()[-1].endswith(b'terminal 0'),'closure')
    return dict(test=txt,raw=digestH(data),report=digestH(q),src=digestH(s.encode()),grid=digestH(g.encode()),
                result=q.decode().splitlines()[-1])
if __name__=='__main__':
    for z in sys.argv[2:]:testX(z,sys.argv[1])
~~~~~~

<a id="src-fares-lean"></a>
## Fares.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 12000000
namespace Strake

-- All arguments are conditional. This is not a formal interpreter of the game.
-- Charging a duration, not necessarily a fresh date, at a stationary leaf.
theorem booking (realDay offered offset due last : Nat)
    (start : offered ≤ realDay)
    (promise : due ≤ offered + offset)
    (fail : realDay + offset ≤ last) :
    due ≤ last ∧ realDay + due ≤ last + offered := by omega

theorem intersection (a b c : Nat) (p : a ≤ c) (q : b ≤ c) : max a b ≤ c := by omega
theorem jointRate (q : Nat → Nat) (n : Nat)
    (step : ∀ i, i < n → q i ≤ q (i+1)) : q 0 ≤ q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.le_trans (ih (by intro i hi; exact step i (by omega))) (step n (by omega))

theorem successRibbon (tainted : Nat → Prop) (m n : Nat)
    (order : m ≤ n) (c : ¬ tainted n)
    (prop : ∀ i, m ≤ i → i < n → tainted i → tainted (i+1)) :
    ¬ tainted m := by
  induction n with
  | zero =>
    have z : m = 0 := by omega
    exact z.symm ▸ c
  | succ n ih =>
    by_cases last : m=n+1
    · exact last.symm ▸ c
    · exact ih (by omega) (fun t => c (prop n (by omega) (by omega) t))
        (fun i a b => prop i a (by omega))

-- The crop is defined on the physical delivery day, not a virtual boarding date.
theorem window (t : Nat) (lo : 105 ≤ t) :
    (105 ≤ t ∧ t ≤ 110) ∨ (111 ≤ t ∧ t ≤ 114) ∨ (115 ≤ t ∧ t ≤ 120) ∨ 121 ≤ t := by omega
theorem noSecondUse (a b : Nat) (h : a ≤ b) (k : b ≤ 120) : b-a < 150 := by omega
theorem oldLimit (hit : Nat) (h : 116 < hit) : ¬ (hit ≤ 116) := by omega
theorem cleanCut (t : Nat) (h : t ≤ 90) :
    144 - t ≥ 54 ∧ 121+3*8+5*(144-t)>240 ∧ t < 105 := by omega

-- Shift the entire stationary history, never the number of active mover slots.
theorem rebase (h r lo hi : Nat) (pay : lo ≤ h) (range : h ≤ hi)
    (limit : r ≤ 137) (first : h ≤ r) : r-h ≤ 137-lo ∧ lo ≤ hi := by omega
theorem lastDeck (h r : Nat) (rOk : h ≤ r) (late : 128 ≤ h) (early : r ≤ 137) :
    r-h ≤ 9 := by omega
theorem lateDist : 2134 + 3 + 5 < 2212 := by decide
theorem activation (h r : Nat) (clock : 121 ≤ h)
    (static : r < h → 138 ≤ r)
    (a : h = 121 → h ≤ r → r-h ≤ 16 → False)
    (b : h = 122 → h ≤ r → r-h ≤ 15 → False)
    (c : 123 ≤ h → h ≤ 124 → h ≤ r → r-h ≤ 14 → False)
    (d : 125 ≤ h → h ≤ 127 → h ≤ r → r-h ≤ 12 → False)
    (e : 128 ≤ h → h ≤ r → r-h ≤ 9 → False) : 138 ≤ r := by
  by_cases z : 138 ≤ r
  · exact z
  have le : h ≤ r := by
    by_cases x : r < h
    · exact (z (static x)).elim
    · omega
  by_cases x : h = 121
  · exact (a x le (by omega)).elim
  by_cases y : h = 122
  · exact (b y le (by omega)).elim
  by_cases w : h ≤ 124
  · exact (c (by omega) w le (by omega)).elim
  by_cases u : h ≤ 127
  · exact (d (by omega) u le (by omega)).elim
  · exact (e (by omega) le (by omega)).elim

-- A remote hop on S(h+6) attaches only below the deck. Next action is
-- not a directional dash frame. Universal height launch may start one later.
theorem earlyHeight (g v : Nat) (side : g ≤ 1151) (step : v ≤ 3170) :
    (g+1)*1000+2001+v < 1158000 := by omega
theorem cold (h : Nat) (a : 121 ≤ h) :
    167 ≤ h+7+39 ∧ 151 ≤ h+7+23 ∧ 151 ≤ h+7+27 ∧ 151 ≤ h+7+34 := by omega
theorem unclip (p : Nat) (hp : p ≥ 151) : p+16 ≥ 167 := by omega
theorem warm (r d : Nat) (a : 138 ≤ r) (p : d ≥ 9) :
    r+d-1 ≥ 109+d+28 := by omega
theorem noWest (h r : Nat) (a : 121 ≤ h) (b : 138 ≤ r) :
    h+8+29+30 > 187 ∧ r+8+29+30 > 187 := by omega
theorem noShiftExpiry (p expiry extra : Nat) (h : expiry ≤ p) :
    expiry+extra ≤ p+extra := by omega
theorem income (p f k : Nat) (ar : p ≥ f+k)
    (d : f ≥ 148) (x : k ≥ 32) : p ≥ 180 := by omega
theorem tops : 232+32 ≥ 264 ∧ 233+31 ≥ 264 ∧ 235+29 ≥ 264 ∧
    236+28 ≥ 264 ∧ 223+(188-147) ≥ 264 := by decide
theorem reverseDay (t w : Nat) (far : t ≥ 180)
    (early : t+w ≤ 188) : 175 ≤ t-5 ∧ t-5+w ≤ 183 ∧ w ≤ 8 := by omega
theorem reverseSum (p z : Nat) (i : p + z ≥ 189) :
    80+p+z+21 ≥ 261+1+28 := by omega

-- Counterfactual removal of weak obligations is NOT an estimate of the
-- real shortest crossing via any given room.
theorem rebuild : 260+26+29+29 ≥ 344 ∧ 260+26+18 ≥ 304 ∧ 225+80+22+21 ≥ 344 := by decide
theorem lowerTurn : 219-135 ≥ 80 ∧ 220-119 ≥ 80 ∧ 223-147+8 ≥ 80 ∧ 223-150+8 ≥ 80 ∧
    197-150 ≥ 40 ∧ 191-135 ≥ 40 ∧ 26+33+21 ≥ 80 ∧ 26+22+8 ≥ 40 := by decide
theorem payLow : 26+22+29<80 ∧ 26+25+29=80 ∧ 1180000+24*4001+1000=1277024 ∧
   1277024<1304000 ∧ 2016+6*(7+15)<2212 ∧ (325+6*41)*148<15*5900 := by decide
theorem lowerLoop (p q e v w : Nat) (a : p ≥ 106) (b : q ≥ 1)
    (vertical : e+v ≥ 80) (western : e+w ≥ 40) :
    p+q+157+e+v ≥ 344 ∧ p+q+157+e+w ≥ 304 := by omega
theorem highLoop : 127+157+26+5+29 ≥ 344 ∧ 127+157+26+8 ≥ 304 ∧
    146+157+1+40 ≥ 344 ∧ 146+157+1+6+8 ≥ 304 := by decide
theorem detours : 165+157+1+21 ≥ 344 ∧ 151+157+15+21 ≥ 344 ∧
    151+157+7+29 ≥ 344 ∧ 151+40+4*37+15 ≥ 344 ∧
    105+40+5*37+15 ≥ 344 := by decide
theorem chapter (toK bridge after upper : Nat)
    (a : 946 ≤ toK) (b : 748 ≤ bridge) (c : 936 ≤ after)
    (u : upper = 2887) : 2630 ≤ toK+bridge+after ∧ upper-2630=257 := by omega
theorem splitWest (s : Nat) (h : 968 ≤ s) : 946+748+s ≥ 2662 := by omega
theorem notDone : 2630*17=44710 ∧ 2887*17=49079 ∧ 2630 < 2886 := by decide
~~~~~~

<a id="src-ivy-py"></a>
## ivy.py

[回到本节](README.md)

~~~~~~python
"""Reusable absolute-date profiles. Grants from genuine K time letters
are shifted in a stationary room; no claim of simulation after acceleration."""
from skbid import *
import fprice
def titleI(k):
    who,x,lo,hi,g,d,j=k.split('_')
    need(who in ('H','V','A','B','Z','E'),'target')
    return f'{who}_{g}_{x}_0_2_7:{lo}:{hi}:{d}/{j}'
def templateI(k):
    n,m,s,g=timedF(titleI(k))
    return n,m,zeroF(s,7),g
def draftI(s):
    p=chan.inject(fprice.adjointF(s),'Arcs edge[3];vector<unsigned> plane;', 'Arcs edge[3];vector<unsigned> plane;unsigned entries=0;')
    return clipPP(p)
def issueI(k,kind,override=None,fn=templateI):
    n,m,s,g=fn(k)
    check=kind!='draft'
    s=fprice.propagateF(s) if check else draftI(s)
    t0=time.monotonic();q=STT/(k+'.price')
    raw=cargo('year');need(digestH(raw)==read(FS/'year.json')['raw'],'parent')
    data=STT/(k+'.demand')
    print(k,kind,n,m,flush=True)
    with tempfile.TemporaryDirectory(dir=STT)as tmp:
        d=Path(tmp);p=d/'grid';p.write_bytes(g.encode())
        (d/'grid.arm').write_bytes(raw)
        f=d/'grid.price';exe=chan.hall.compile(d,s)
        if check:f.write_bytes(override if override is not None else q.read_bytes())
        try:
            r=wsl('/usr/bin/prlimit','--as=8600000000','--',exe,p,str(n),str(m),'0',d/'graph' if not check else '-','-',timeout=517)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            log=STT/f'{k}-{kind}-{time.time_ns()}.fail'
            log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(log.name,str(ex.stderr)[:299],str(ex.stdout)[-161:],flush=True)
            raise
        value=(d/'grid.demand' if check else f).read_bytes()
        depositH(data if check else q,value,kind!='test')
        depositH(STT/(k+('.max' if check else '.min')),r.encode(),kind!='test')
        print(k,round(time.monotonic()-t0,1),r.splitlines()[-1] if check else len(value),flush=True)
def readI(k):
    e=np.fromfile(STT/(k+'.demand'),dtype=pledge.st.statetypeQ())
    _,_,lo,hi,*_=k.split('_')
    for t in range(int(lo),int(hi)+1):
        a=e[e['t']>=t]
        if not len(a):break
        print(t,len(a),int(min(a['g'])),int(max(a['g'])),int(max(a['x'])),round(-max(a['l'])/6),flush=True)
if __name__=='__main__':
    for z in sys.argv[1:]:
        k=z.lstrip('!+?')
        if z==k:issueI(k,'draft')
        if not z.startswith('?'):issueI(k,'test' if z.startswith('!')else 'mark')
        readI(k)
~~~~~~

<a id="src-matched-py"></a>
## matched.py

[回到本节](README.md)

~~~~~~python
"""Matched old seller/new receiver. A diagnostic under the same scalar
buyer as Vfrost. Its failure must be the intended late trigger."""
from berth import *
from treatment import *
def matchedSK(act):
    n,m,s,g=sharpAS('V_67_115_120_137_0_48_7')
    s=rg.mk.redH(s)
    need(s.encode()==(STS/'Vfrost.cc').read_bytes(),'same receiver')
    path=STT/(STT/'sameObserver.log').read_text().splitlines()[1].split()[0]
    orig=path.read_text().splitlines()
    d=reelsSK('surf')
    need(len(d)==26780*64 and orig[1]=='failed clearance 32 0 1','observed late terminal')
    if act!='read':
        try:evalSK((n,m,s,g,'grid.arm',d))
        except subprocess.CalledProcessError as exc:
            need(exc.returncode==5 and exc.stderr.strip()==orig[1] and
                 [u for u in exc.stdout.splitlines() if u.strip()]==[u for u in orig[2:] if u.strip()],'matched terminal')
        else:raise AssertionError('no observed failure')
    a=dict(file=path.name,fail=sh(path),src=digestH(s.encode()),grid=digestH(g.encode()),n=n,m=m,
        people=len(d)//64,raw=digestH(d),outcome=orig[1])
    b=read(STS/'Vfrost.bills')
    need(a['src']==b['s'] and a['grid']==b['grid'] and a['n']==b['n'] and b['inputs']==3577,'matched')
    p=STS/'matched.json'
    keep(p,a,act=='mark' and not p.exists())
    return a
if __name__=='__main__':print(matchedSK(sys.argv[1]))
~~~~~~

<a id="src-micro-py"></a>
## micro.py

[回到本节](README.md)

~~~~~~python
"""Controlled test: same sender, same duration, same horizontal force;
alter only which prefixes get the conservative nonstatic mark."""
from voyage import *
def microSK(kind,act):
    n,m,s,g,key,d=wetSK('whole',125,127,137,1,kind)
    need(kind in (1,3,4) and n==12 and len(d)==243766*64,'sensor sample')
    same='\n'.join(r for r in s.splitlines() if not r.strip().startswith('key|=K(inlet||'))
    need(len(s.splitlines())==1+len(same.splitlines()),'one-line adjustment')
    first='ocean12' if kind==1 else 'west12' if kind==3 else 'quay'
    if kind!=4:
        f,=list(STT.glob(first+'-*.fail'))
        lines=f.read_text(encoding='utf8').splitlines()
        need('exit status 5'in lines[0],'instrumented control')
        expect=['failed','clearance',str({1:9,3:12}[kind]),'0','1']
        need(lines[1].split()==expect,'unpaid observer')
        rows=[x for x in lines[2:]if x.strip()]
        need(len(rows)==int(expect[2])and rows[0]=='supply 243766','original partial report')
        bill=expect
        if act!='read':
            try:evalSK((n,m,s,g,key,d))
            except subprocess.CalledProcessError as err:
                need(err.returncode==5 and err.stderr.strip().split()==expect and
                   [x for x in err.stdout.splitlines()if x.strip()]==rows,'same failure from replay')
            else:raise AssertionError('missing alarm')
        original=sh(f)
    else:
        need((STS/'quay.cc').read_bytes()==s.encode(),'positive test')
        file=STT/'quay.wave'
        bill=file.read_text().splitlines()[-1].split()
        need(bill[-2:]==['terminal','0'],'clear')
        original=sh(file)
    return dict(meter=kind,original=original,code=digestH(s.encode()),common=digestH(same.encode()),
             input=digestH(d),outcome=bill)
def compareSK(act):
    data=[microSK(i,act)for i in (1,3,4)]
    need(len({(x['input'],x['common'])for x in data})==1,'one treatment')
    p=STS/'stain.json';keep(p,data,act=='mark' and not p.exists())
    return data
if __name__=='__main__':print([v['outcome']for v in compareSK(sys.argv[1])])
~~~~~~

<a id="src-pier-py"></a>
## pier.py

[回到本节](README.md)

~~~~~~python
"""The receipt from K and the static Year order have to admit the same
post-transition state, at the actual paid date. Neither is trusted as a
complete path; this is the meet of two independent necessity statements."""
from spay import *
def joinSK(parent,lo=115,hi=120,discount=1,pref=AWAKE[-1]):
    need(pref=='V_67_114_121_138_60_1'and 114<=lo<=hi<=121,'scope')
    dt=ivy.pledge.st.statetypeQ()
    w=np.frombuffer(reelsSK(parent),dt)
    w=w[(w['t']>=lo)&(w['t']<=hi)]
    a=np.fromfile(STT/(pref+'.demand'),dt)
    need(not (w['high']|w['kick']|w['ra']|w['la']).any() and not (a['ra']|a['la']|a['high']|a['kick']).any(),'cold')
    need(set(a['q'].tolist()+w['q'].tolist())<={0,4,5,6,7},'directions')
    need(all(np.max(np.abs(y[k].astype(np.int32)),initial=0)<=15000 for k in ['r','l','u','d'] for y in (w,a)),'joint signed range')
    need(all(np.max(y['mark'],initial=0)<=1 and np.max(y['clk'],initial=0)<=12 for y in (w,a)),'key widths')
    for k in ['r','l']:w[k]+=6
    for k in ['u','d']:w[k]+=60
    def group(z):
        return ((z['x']*400+z['g']-1000)*10+z['q'])*100+np.where(z['q']==0,0,z['clk']).astype(np.int32)*2+z['mark']
    def rank(z):
        k=group(z)
        order=np.argsort(k)
        return k[order],z[order]
    bills=[];stats=[]
    for t in range(lo,hi+1):
        xs,p=rank(w[w['t']==t]);ys,q=rank(a[a['t']>=t+discount])
        roles,pos,num=np.unique(ys,return_index=True,return_counts=True)
        cuts=np.searchsorted(xs,roles)
        ends=np.searchsorted(xs,roles,side='right')
        pre=contacts=dups=0
        v=[]
        for i,j,b,z in zip(cuts,ends,pos,num):
            if i>=j:continue
            first=p[i:j];second=q[b:b+z]
            # Cartesian product within a single post-door alternative.
            pre+=len(first)*len(second)
            mask=(first['r'][:,None]+second['l']>=0)&(first['l'][:,None]+second['r']>=0)&(
                  first['u'][:,None]+second['d']>=0)&(first['d'][:,None]+second['u']>=0)
            l,h=np.nonzero(mask)
            if not len(l):continue
            contacts+=len(l)
            r=second[h];r['t']=t
            for k in ('r','l','u','d','clk','jump','half','attack','extra','refund','i2'):
                r[k]=np.minimum(r[k],first[k][l])
            v.append(np.unique(r))
        if v:
            allpaid=np.unique(np.concatenate(v));bills.append(allpaid)
            dups=len(allpaid)
        stats.append([t,len(p),len(q),int(pre),contacts,dups])
    out=np.concatenate(bills)
    need(all(np.max(w[k],initial=0)<20000 for k in ['r','l','u','d'])and all(np.max(a[k],initial=0)<15000 for k in ['r','l','u','d']),'integral')
    return stats,out.tobytes()
def fitSK(form,act='scan',direct=False):
    name,parent,low,high,bits=form.split(':')
    lo,hi=int(low),int(high)
    a,data=joinSK(parent,lo,hi)
    n,m,s,g=sharpAS(f'V_67_115_120_137_0_48_{bits}')
    s=between(s,'void loadQ(string path){','void purchase(){',r'''void loadQ(string path){
    ifstream file(path+".arm",ios::binary);req(file.good(),"order");
    Receipt p;
    while(file.read((char*)&p,64)){
        req(p.date>=115&&p.date<=120&&p.xx>=2012&&p.xx<=2023&&p.h>=1128&&p.h<=1210&&p.q<=L,"width");
        dataQ[p.date-104].push_back(p);++countQ;
    }
    req(file.eof()&&!file.gcount()&&countQ>0,"length");
}
''')
    if not direct:s=rg.mk.redH(s)
    input=(n,m,s,g,'grid.arm',data)
    key=STT/(name+'.bump');t0=time.monotonic()
    print(name,form,[u[-1]for u in a],flush=True)
    if act=='read':out=key.read_bytes()
    else:
        out=evalSK(input).encode()
        depositH(key,out,act=='scan')
    if act!='scan':depositH(STS/(name+'.cc'),s.encode(),act=='mark')
    line=out.decode().splitlines()[-1]
    if not direct:need(line.endswith('terminal 0'),'alarm')
    print(name,round(time.monotonic()-t0,1),line,flush=True)
    return dict(spec=form,cohorts=a,count=len(data)//64,cargo=digestH(data),program=digestH(s.encode()),
        grid=digestH(g.encode()),report=digestH(out),result=line)
if __name__=='__main__':
    for x in sys.argv[1:]:fitSK(x.lstrip('?'),direct=x.startswith('?'))
~~~~~~

<a id="src-pilot-cc"></a>
## pilot.cc

[回到本节](README.md)

~~~~~~cpp
// directedL
// Iris, intrinsic array width is *not* the engine's discretisation.
// Controller operates on OUTER bounds. Columns are actual body positions.
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <smmintrin.h>
#include <memory>
#include <vector>
using namespace std;
void req(bool v,const char*m){if(!v){cerr<<m<<'\n';exit(4);}}
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=452, H=244, EV=5;
enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};
constexpr bool dash(int q){return q>=F;}
constexpr bool upward(int q){return q==U||q==B;}
constexpr bool belted(int q){return q==U||q==T;}
constexpr bool scuff(int q){return q==T||q==L;}
struct alignas(16) Sky{
    int16_t r,l,u,d,ax,bx,ay,by;
    int16_t wr[4],wl[4];
    uint8_t clk,grace,mark,attack,jump,half,high,refund,hop,ground,charged,leg,kick,extra,i1,i2;
    // m[k-1] >= k*max(6*Speed.X,0) + 360*(.5-remX)
    // 65535 is unbounded, not an endpoint. F uses BeforeDashSpeed.X.
    static constexpr int I=65535;
    uint16_t m[8];
    static int sat(int x){return x>=I?I:x;}
    int credit()const{return (int(bx)+9)/10;}
    void resetX(){for(auto &v:m)v=I;}
    void unitX(int v){
        int t=credit();
        for(int i=1;i<=8;i++)m[i-1]=v>=HI?I:sat(max(0,v)*i+t);
    }
    void optionX(int v){
        int t=credit();
        for(int i=1;i<=8;i++)m[i-1]=v>=HI?I:sat(max(int(m[i-1]),max(0,v)*i+t));
    }
    void boundX(){
        if(r<=0){unitX(0);return;}
        int t=credit(),v=r;
        for(int i=1;i<=8;i++){
            int z=m[i-1];
            if(z<I)v=min(v,(z+i-1)/i);
        }
        // Don't alter the opposite endpoint on an inconsistent shadow.
        r=max(v,-int(l));
        if(r<HI)for(int i=1;i<=8;i++)m[i-1]=min(int(m[i-1]),i*r+t);
    }
    void shiftX(int v){
        for(int i=1;i<=8;i++)m[i-1]=sat(int(m[i-1])+i*v);
    }
    void amplifyX(){
        for(int i=1;i<=8;i++)m[i-1]=sat((1201*int(m[i-1])+999)/1000+i);
    }
    void brakeX(){
        int t=credit();
        for(int i=1;i<=8;i++)if(m[i-1]<I)
            m[i-1]=max(int(m[i-1])-25*i,91*XS*i+t);
    }
    void advanceX(const Sky &a,int d){
        if(d<0){unitX(0);return;}
        for(int i=1;i<=8;i++){
            int z=i==1?a.credit():a.m[i-2];
            m[i-1]=sat(max(360,z+360*d+1));
        }
        boundX();
    }
    void vx(int n){r=n;l=-n;unitX(n);}
    void vy(int n){u=n;d=-n;}
    void zap(){for(int i=0;i<4;i++)wr[i]=wl[i]=0;}
    void nojump(){jump=half=high=0;kick&=128;}
    void ageJump(){if(jump)jump--;if(half)half--;if(high)high--;if(kick&127)kick--;}
    void tall(){leg=1;i1=0;}
    void shortOnly(){leg=0;i1=1;}
    void either(){leg=i1=1;}
    bool allows(int h)const{return h?leg:i1;}
    void choose(int h){if(h)tall();else shortOnly();}
    void fresh(int n){r=l=n;unitX(n);}
    void reverse(int n){optionX(n);r=max(int(r),n);l=max(int(l),n);}
    void freeX(){ax=bx=Q;resetX();}
    void freeY(){ay=by=Q;}
    void zeroX(){ax=bx=Q/2;resetX();}
    void zeroY(){ay=by=Q/2;}
    void save(int sign){
        int v=sign>0?r:l;
        auto a=sign>0?wr:wl;
        for(int i=0;i<4;i++)a[i]=max(v,int(a[i]));
    }
    void drop(int s){auto a=s>0?wr:wl;for(int i=0;i<4;i++)a[i]=0;}
    void join(const Sky&p){
        struct Triple{__m128i a,b,c,d;};
        auto v=bit_cast<Triple>(*this),w=bit_cast<Triple>(p);
        *this=bit_cast<Sky>(Triple{_mm_max_epi16(v.a,w.a),_mm_max_epi16(v.b,w.b),_mm_max_epu8(v.c,w.c),_mm_max_epu16(v.d,w.d)});
    }
    bool covers(const Sky &b)const{
        auto v=*this;v.join(b);
        return bit_cast<array<uint64_t,8>>(v)==bit_cast<array<uint64_t,8>>(*this);
    }
};
static_assert(sizeof(Sky)==64&&offsetof(Sky,m)==48&&offsetof(Sky,clk)==32&&offsetof(Sky,wr)==16);
using K=uint64_t;
int mode,stopAt,day;
long long trans[5];
int cap(int n){return clamp(n,-HI+1,HI);}
struct XSlope{int16_t air,floor,quiet,plus,minus,ultra;};
XSlope xslope[2*HI+1];
static_assert(numeric_limits<float>::is_iec559&&numeric_limits<float>::digits==24);
void xcurve(){
    constexpr float dt=0.0166667f;
    static_assert(dt*268435456.0f==4473933.0f);
    auto c=[](float x){return int16_t(cap(int(ceil(double(x)*XS))));};
    for(int i=-HI;i<HI;i++){
        float v=float(i)/XS;
        if(double(v)*XS>i)v=nextafterf(v,-INFINITY);
        req(double(v)*XS<=i&&double(nextafterf(v,INFINITY))*XS>i,"grid");
        auto go=[&](float m){
            float up=(1000.f*m)*dt,brake=(400.f*m)*dt;
            return c(v>90?max(90.f,v-brake):min(90.f,v+up));
        };
        float u=(1000.f*.65f)*dt;
        xslope[i+HI]={go(.65f),go(1.f),c(v>0?max(0.f,v-u):min(0.f,v+u)),c(v+40.f),c(v-40.f),c(v*1.2f)};
    }
    xslope[2*HI]={HI,HI,HI,HI,HI,HI};
}
int add(int a,int b){return b>0?xslope[HI+a].plus:xslope[HI+a].minus;}
int mul(int n){return xslope[HI+n].ultra;}
int delta(int n){return n>=HI?W*Q+Q*2:10*n+1;}
int horiz(int v,int n){return cap(min(v,360*(n+1)+1));}
int digit(int n){return !!n;}
int cl(int n,int m){return min(n,m);}
const int NPH=0;
int inlet=0;
K address(int x,int y,int q,Sky a,int ph){
    K key=x+(K(y)<<9)+(K(q)<<17)+(K(a.charged)<<21);
    if(dash(q))key+=K(a.clk)<<22;
    else{
        key+=(K(a.u>0?min(15,(a.u+899)/900):0)<<22);
        key+=K(bool(a.grace))<<26;
        key+=K(bool(a.high))<<27;
    }
    key|=K(bool(a.mark))<<28;
    if(ph==1)key|=K(bool(a.ground))<<29;
    int flags=mode;int channel=max(int(a.r),int(a.wr[0]));
if(channel>=1160 && x>=130)flags|=1;
    if(x>=100&&x<=256&&y<=205){
        if(a.u>0&&q==N)flags|=8;
        if(q==N&&y>=114){
            key|=K(bool(a.attack))<<48;
            key|=K(a.high>6)<<49;
            key|=K(a.u>105*YS)<<52;
        }
        if(q==N&&a.r>500&&y<160)key|=K(min(31,(a.r-490)/96))<<42;
    }
    if(x>=202&&y<=131&&channel>=1030){
        flags|=1+2+8+16;
        key|=K(a.wr[2]>0)<<34;
        key|=K(a.d>=0)<<35;
        key|=K(a.u>0)<<36;
        key|=K(a.jump)<<48;
        key|=K(a.ay/1280)<<52;
        key|=K(a.leg+2*a.i1)<<55;
        key|=K(min(63,1+(channel-1030)/78))<<42;
    }
    if(x>=146&&x<=252&&y<=138){
        flags|=1+2+8+16;
        key|=K(a.d>=0)<<35;
        key|=K(bool(a.high))<<36;
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(a.attack>0)<<61;
        if(channel>630)key|=K(1+min(62,(channel-630)/124))<<42;
    }
    if(x>=252&&channel>1240){
        flags|=1+2+8+16;
        key|=K(a.ax/1201)<<52;
        key|=K(a.ay/1201)<<55;
        key|=K(min(63,1+max(0,channel-1420)/36))<<42;
        key|=K(a.d>0)<<54;
        key|=K(a.jump)<<48;
    }
    if((flags&1)||ph==1)key|=K(a.r<0?2:a.l<0?1:0)<<30;
    if(flags&2)key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<32;
    if(flags&4)key|=K(a.d<=0?0:min(7,(a.d-1)/1800+1))<<34;
    if(flags&8)key|=K(bool(a.jump||a.half))<<37;
    if(flags&16)key|=K(min(11,int(a.clk)))<<38;
    if(flags&32)key|=K(min(31,max(0,int(a.r)+149)/150))<<42;
    if(flags&128)key|=K(a.d>=0&&a.u>0)<<47;
    if(flags&256)key|=K(bool(a.attack))<<48;
    if(flags&512)key|=K(min(6,(a.clk+1)/2))<<49;
    if(flags&1024)key|=K(bool(a.refund))<<52;
    if(flags&2048)key|=K((a.r>=0&&a.wr[0]>0)+(a.l>=0&&a.wl[0]>0)*2)<<53;
    if(flags&4096)key|=K(a.i1+2*a.leg)<<55;
    if(ph==1&&day<=28)key|=K(bool(a.wr[0]||a.wl[0]))<<61;
    key|=K(a.grace)<<57;
    key|=K(a.refund==12)<<60;
    if(x>=183&&y<=126&&channel>1200){
        key|=K(1+min(63,(channel-1200)/148))<<42;
        key|=K(a.clk)<<38;
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(bool(a.jump))<<48;
        key|=K(a.wr[1]>1220)<<52;
    }
    if(x>=185&&y<=148&&x<=256){
        key|=K(a.jump)<<48;
        key|=K(a.high)<<52;
        key|=K((a.wr[2]>0)+(a.wr[1]>0)+(a.wr[3]>0))<<34;
        key|=K(a.ay/1230)<<36;
        key|=K(a.clk)<<38;
        key|=K(min(63,max(0,channel-800)/92))<<42;
    }
    key|=K(inlet)<<63;
    key=(key&~(K(1)<<62))|(K(a.kick>=128)<<62);
    return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
struct Lists{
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
constexpr int floorSize=1<<24; // x 9, y 8, observed movement tag 7
unsigned stamp(int x,int y,int q,Sky a){
    req(q<=L&&x>=4&&x<=404&&y>=6&&y<=239,"stamp fields");
    if(q==F)req(a.clk==0,"initial charge");
    if(q>F)req(a.clk>=1&&a.clk<=10,"clock");
    int k=q<=F?q:3+(q-U)*10+a.clk-1;
    if(q<=C&&a.mark)k+=73;
    return x+(y<<9)+(k<<17);
}
// Public proof object: an integer cell plus upper bounds shared by all
// alternative envelopes. Round credits outward only.
struct StampL {
    uint32_t word;
    int16_t right,left,up,down,east,west;
    uint8_t ax,bx,ay,by,clk,grace,attack,jump,half,high,refund,hop,charged,shape,kick,wsr;
    static uint8_t outer(int v){return (v+14)/15;}
    static StampL take(int x,int y,int q,const Sky&a,unsigned label){
        unsigned cell=stamp(x,y,q,a);
        req(cell<(1u<<24)&&label<256&&a.kick<16,"stamp layout");
        uint8_t w=0;
        for(int i=0;i<4;i++){
            w|=unsigned(!!a.wr[i])<<i;
            w|=unsigned(!!a.wl[i])<<(4+i);
            req(a.wr[i]<=a.wr[0]&&a.wl[i]<=a.wl[0],"order");
        }
        return {cell+(label<<24),a.r,a.l,a.u,a.d,a.wr[0],a.wl[0],
              outer(a.ax),outer(a.bx),outer(a.ay),outer(a.by),
              a.clk,a.grace,a.attack,a.jump,a.half,a.high,a.refund,uint8_t(a.hop>1),a.charged,
              uint8_t(a.leg+2*a.i1),a.kick,w};
    }
    uint32_t id()const{return word&0xffffff;}
    void combined(const StampL& p){
        req(word==p.word,"same page");
        auto a=bit_cast<array<int16_t,16>>(*this),b=bit_cast<array<int16_t,16>>(p);
        for(unsigned j=2;j<8;j++)a[j]=max(a[j],b[j]);
        auto u=bit_cast<array<uint8_t,32>>(a),v=bit_cast<array<uint8_t,32>>(b);
        for(unsigned j=16;j<32;j++)u[j]=(j==29||j==31)?(u[j]|v[j]):max(u[j],v[j]);
        *this=bit_cast<StampL>(u);
    }
    bool covers(const Sky& a)const{
        if(right<a.r||left<a.l||up<a.u||down<a.d||a.ax>ax*15||a.bx>bx*15||
           a.ay>ay*15||a.by>by*15||a.clk>clk||a.grace>grace||a.attack>attack||
           a.jump>jump||a.half>half||a.high>high||a.refund>refund||
           (a.hop>1&&!hop)||a.charged>charged||a.kick>kick||
           (a.leg&&!(shape&1))||(a.i1&&!(shape&2)))return false;
        for(int i=0;i<4;i++){
            if(a.wr[i]>(wsr&(1<<i)?east:0))return false;
            if(a.wl[i]>(wsr&(16<<i)?west:0))return false;
        }
        return true;
    }
    Sky box()const{
        Sky b{};
        b.r=right;b.l=left;b.u=up;b.d=down;
        b.ax=ax*15;b.bx=bx*15;b.ay=ay*15;b.by=by*15;
        b.clk=clk;b.grace=grace;b.attack=attack;b.jump=jump;b.half=half;
        b.high=high;b.refund=refund;b.hop=hop?2:1;b.charged=charged;b.leg=shape&1;b.i1=shape>>1;b.kick=kick;
        b.ground=b.extra=b.i2=b.mark=255;
        for(int i=0;i<4;i++){
            if(wsr&(1<<i))b.wr[i]=east;
            if(wsr&(16<<i))b.wl[i]=west;
        }
        return b;
    }
};
static_assert(sizeof(StampL)==32&&offsetof(StampL,shape)==29&&offsetof(StampL,wsr)==31);
struct AtlasL {
    static constexpr unsigned slots=1<<24;
    struct Index{int from,to;};
    vector<Index> index;
    vector<StampL> raw;vector<Sky> v;
    bool active=false;ifstream input;
    void init(const char*path){
        active=true;input.open(path,ios::binary);req(input.good(),"required atlas");
        index.resize(slots);
    }
    void load(){
        if(!active)return;
        for(auto&r:raw)index[r.id()]={0,0};
        int count=0;input.read((char*)&count,4);
        req(input.good()&&0<=count&&count<30000000,"page header");
        raw.resize(count);v.resize(count);
        input.read((char*)raw.data(),count*32);req(input.good(),"page length");
        for(int i=0;i<count;i++){
            auto&w=raw[i];auto&o=index[w.id()];
            if(!i||w.id()!=raw[i-1].id()){
                req(!o.to,"nonconsecutive");
                o.from=i;
            }
            o.to=i+1;
            v[i]=w.box();
        }
    }
    bool includes(unsigned label,const Sky&a)const{
        auto o=index.at(label);
        for(int i=o.from;i<o.to;i++)if(raw[i].covers(a))return true;
        return false;
    }
    static inline bool intersect(Sky&a,const Sky&b){
        struct Triple{__m128i a,b,c,d;};
        auto v=bit_cast<Triple>(a),w=bit_cast<Triple>(b);
        a=bit_cast<Sky>(Triple{_mm_min_epi16(v.a,w.a),_mm_min_epi16(v.b,w.b),_mm_min_epu8(v.c,w.c),v.d});
        return a.r+a.l>=0&&a.u+a.d>=0&&a.ax+a.bx>=Q&&a.ay+a.by>=Q&&(a.leg||a.i1);
    }
    bool allowed(int x,int y,int q,const Sky&a)const{
        return !active||index[stamp(x,y,q,a)].to;
    }
    // No choice is made between two price bands. The union of all
    // nonempty intersections is enclosed before control is re-expanded.
    bool limit(int x,int y,int q,Sky&a)const{
        if(!active)return true;
        auto h=index.at(stamp(x,y,q,a));
        bool set=false;Sky out{};
        for(int i=h.from;i<h.to;i++){
            Sky u=a;
            if(intersect(u,v[i])){
                if(!set){out=u;set=true;}else out.join(u);
            }
        }
        if(set){
            req(!dash(q)||a.clk==out.clk,"age");
            a=out;
        }
        return set;
    }
};
AtlasL inL,warrant;
AtlasL bidPP;
bool screen(int t){return t%6==0;}
long long unchangedL=0,strictL=0,dropL=0;
template<class T>void restrictL(T &src){
    if(day!=1&&(day-1)%1==0&&inL.active){
        for(auto&z:src.z){
            auto k=z.id;auto b=z.a;
            if(!inL.limit(X(k),Y(k),phase(k),z.a)){
                z.a.leg=z.a.i1=0;
                ++dropL;
            }else if(z.a.covers(b))++unchangedL;
            else ++strictL;
        }
    }
    inL.load();
}
struct Layer{
    Arcs edge[3];vector<StampL> plane;size_t entries=0;
};
vector<unsigned> liveMask;
bool recordArcs=false;vector<Layer> dag;
Layer *here;int stage=0;
void hit(unsigned to){
    if(recordArcs)here->edge[stage].link.push_back(to);
}
bool permitted(int x,int y,int q,Sky a){
    return (a.kick&128)||liveMask.empty()||liveMask[stamp(x,y,q,a)]==unsigned(day);
}
ofstream storeLens;ifstream readLens;
void selectDay(){
    if(liveMask.empty())return;
    unsigned n;readLens.read((char*)&n,4);
    req(n<8000000&&readLens.good(),"field");
    vector<unsigned> k(n);readLens.read((char*)k.data(),4*n);
    req(readLens.good(),"mask");
    for(unsigned u:k)liveMask.at(u)=day;
}
template<class T>void openDay(T& s){
    selectDay();if(!recordArcs)return;
    here=&dag[day];here->entries=s.z.size();
    if(!(true))return;
    auto&v=here->plane;v.reserve(s.z.size());
    for(auto&z:s.z){
        auto k=z.id; int x=X(k),y=Y(k),q=phase(k);
        Sky a=z.a;
        unsigned i=a.charged;
        if(1>=1){
            i|=unsigned(bool(a.wr[0]))<<1;
            i|=unsigned(bool(a.high))<<2;
            i|=unsigned(bool(a.half))<<3;
            i|=unsigned(bool(a.attack))<<4;
            i|=unsigned(bool(a.jump))<<5;
        }
        if(1==2)i|=unsigned(cl(max(0,int(a.r))/722,3))<<6;
        if(1==3)i|=unsigned(a.leg+a.i1*2)<<6;
        v.push_back(StampL::take(x,y,q,a,i));
    }
}
void cutDay(int t){if(recordArcs){stage=t;here->edge[stage].open();}}
string diskPP;
template<class T>void archiveP(ofstream&f,const T&v){
    uint64_t n=v.size();f.write((char*)&n,8);f.write((char*)v.data(),n*sizeof(typename T::value_type));
}
template<class T>void produceP(ifstream&f,T&v){
    uint64_t n=0;f.read((char*)&n,8);req(n<(1ull<<32),"slice");
    v.resize(n);f.read((char*)v.data(),n*sizeof(typename T::value_type));req(f.good(),"slice read");
}
void stashP(int t){
    auto &q=dag[t];ofstream f(diskPP+to_string(t),ios::binary);req(f.good(),"spill");
    uint64_t n=q.entries;f.write((char*)&n,8);archiveP(f,q.plane);
    for(auto &v:q.edge){archiveP(f,v.start);archiveP(f,v.wide);archiveP(f,v.link.v);}
    f.close();req(f.good(),"written");q=Layer{};
}
void pullP(int t){
    auto&q=dag[t];ifstream f(diskPP+to_string(t),ios::binary);
    uint64_t n=0;f.read((char*)&n,8);q.entries=n;produceP(f,q.plane);
    for(auto &v:q.edge){produceP(f,v.start);produceP(f,v.wide);produceP(f,v.link.v);}
    req(f.peek()==EOF,"wire");
}
void finishArcs(size_t end){
    if(!recordArcs)return;
    vector<char> yes(end);
    vector<vector<StampL>> kept(stopAt+1);
    for(int t=stopAt;t>0;t--){
        pullP(t);auto &z=dag[t];
        int sizes[3];
        for(int j=2;j>=0;j--){
            yes=z.edge[j].back(yes);
            sizes[j]=count(yes.begin(),yes.end(),1);
        }
        req(yes.size()==z.entries,"input");
        if((t-1)%1!=0){z=Layer{};continue;}
        req(yes.size()==z.plane.size(),"printed");
        auto&v=kept[t-1];
        for(size_t i=0;i<yes.size();i++)if(yes[i])v.push_back(z.plane[i]);
        sort(v.begin(),v.end(),[](auto&l,auto&r){
            return l.id()!=r.id()?l.id()<r.id():l.word<r.word;
        });
        size_t live=0;
        for(auto&u:v){
            if(live&&v[live-1].word==u.word)v[live-1].combined(u);
            else v[live++]=u;
        }
        v.resize(live);v.shrink_to_fit();
        cout<<"V "<<t-1<<" "<<yes.size()<<" "<<v.size()<<" "<<sizes[0]<<" "<<sizes[1]<<" "<<sizes[2]<<'\n';
        z=Layer{};
    }
    req(!yes.empty(),"origin");
    cout<<"root "<<count(yes.begin(),yes.end(),1)<<" "<<yes.size()<<endl;
    for(int t=0;t<=stopAt;t++){
        auto&v=kept[t];unsigned n=v.size();
        storeLens.write((char*)&n,4);storeLens.write((char*)v.data(),n*sizeof(StampL));
    }
    req(storeLens.good(),"write");
}
struct Spot{K id;uint32_t prev;int score;Sky a;};
static_assert(sizeof(Spot)==80);
struct Tank{
    vector<Spot> z;
    vector<uint32_t> order;
    vector<uint32_t> head;
    int mask=0;
    Tank(){init(1<<13);}
    static uint64_t mix(K x){
        x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;x^=x>>31;return x;
    }
    void init(int n){
        req(n<=1<<26,"storage bound");
        head.assign(n,0);mask=n-1;order.clear();
        for(size_t j=0;j<z.size();j++){
            int i=mix(z[j].id)&mask;
            while(head[i])i=(i+1)&mask;
            head[i]=j+1;order.push_back(i);
        }
    }
    void wipe(){
        if(order.size()*24>head.size())fill(head.begin(),head.end(),0);
        else for(unsigned i:order)head[i]=0;
        order.clear();z.clear();
    }
    void put(K key,const Sky &a,unsigned prev){
        req(a.r>=-HI&&a.l>=-HI&&a.r<=HI&&a.l<=HI&&a.u>=-14400&&a.u<=14400&&a.d<=14400&&a.d>=-14400,"enclosure width");
        req(a.ax>=0&&a.bx>=0&&a.ay>=0&&a.by>=0&&a.ax<=Q&&a.bx<=Q&&a.ay<=Q&&a.by<=Q,"credit");
        req(a.i1+a.leg>0,"posture");
        if(z.size()*3>head.size()*2)init(head.size()*2);
        int i=mix(key)&mask;
        for(;head[i];i=(i+1)&mask){
            auto &b=z[head[i]-1];
            if(b.id==key){
                req(b.a.mark==a.mark&&(!dash(phase(key))||b.a.clk==a.clk),"projection");
                if(a.r+a.wr[0]/2+a.ay/10+a.u/10>b.score){
                    b.prev=prev;b.score=a.r+a.wr[0]/2+a.ay/10+a.u/10;
                }
                b.a.join(a);hit(head[i]-1);return;
            }
        }
        if(here)hit(z.size());
        z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});
        head[i]=z.size();order.push_back(i);
    }
};

constexpr int levelId=6,exitWest=0,zone=0;
inline int boardAt(int x,int y){
    if(x>=37&&x<=67&&y<=149)return 120;
    if(x>=61&&x<=99)return 168;
    if(x>=213&&x<=259)return 112;
    return 310;
}
inline bool lip(int x,int y){return boardAt(x,y)==y;}
inline bool overlay(int x,int y,int tall){int py=boardAt(x,y);return y>py&&y<py+5+(tall?11:6);}
inline bool bouncing(int,int){return false;}
struct Meta{
    bool in[2],floor,poison,can1[2],can3[2],can5[2];
    int snap,edge[2][2],side[2][2],nudge[2][2],drop[2];
    bool leap[2];
};
Meta rooms[2][H+4][W];
bool blank;
inline void use(Sky a){blank=a.kick>=128;}
bool solid[39][62];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
inline Meta &at(int x,int y){return rooms[blank][y][x];}
bool rock(int x,int y,int h=0){
    int h0=h?11:6;

    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
        for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}
void make_board(ifstream &f){
    xcurve();
    int n;f>>n;spikes.resize(n);
    for(auto &p:spikes)f>>p.x>>p.y>>p.w>>p.h;
    for(auto &r:solid){string s;f>>s;req(s.size()==62,"row");for(int i=0;i<62;i++)r[i]=s[i]=='1';}
    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        blank=b;
        Meta &a=at(x,y);
        a.floor=rock(x,y+1)||lip(x,y);
        for(auto b:spikes)if(x+4>b.x&&x-4<b.x+b.w&&y==b.y+3)a.poison=true;
        for(int h=0;h<2;h++){
            a.in[h]=rock(x,y,h);
            for(int k:{0,1}){
                int d=k?1:-1;
                for(int u=1;u<=5;u++){
                    if(!a.in[h]&&rock(x+d*u,y,h)){
                        if(u==1)a.can1[k]=true;
                        if(u<=3)a.can3[k]=true;
                        a.can5[k]=true;
                    }
                    if(!a.in[h]&&rock(x,y-1,h)&&!a.nudge[h][k]&&!rock(x+d*u,y-1,h))a.nudge[h][k]=d*u;
                }
                int j=x;
                while(!rock(j+d,y,h)&&j+d>=4&&j+d<=W-4)j+=d;
                a.edge[h][k]=j;
                // Horizontal corner: only first adjacent legal height in an axis direction.
                if(!a.in[h]&&j==x)for(int i=1;i<=4&&!a.side[h][k];i++){
                    for(int v:{1,-1}){
                        if(!rock(x+d,y+v*i,h)&&rock(x+d,y+v*(i-1),h)){
                            a.side[h][k]=v*i;
                            break;
                        }
                    }
                }
                if(!a.in[h]&&a.floor){
                    for(int i=1;i<=4;i++)if(!rock(x+i*d,y+1)&&!lip(x+i*d,y)){a.drop[k]=i;break;}
                }
            }
        }
        for(int i=1;i<=3;i++)if(!a.snap&&(rock(x,y+i)||lip(x,y+i-1)))a.snap=1;
    }
}
void print(K id,Sky a){
    cout<<X(id)<<' '<<Y(id)<<' '<<phase(id)<<' '<<int(a.charged)<<' '
        <<int(a.clk)<<' '<<a.r<<' '<<a.l<<' '<<a.u<<' '<<a.d<<' '
        <<a.wr[0]<<' '<<a.wl[0]<<' '<<int(a.grace)<<' '<<int(a.attack)<<' '
        <<a.ax<<' '<<a.ay<<' '<<int(a.mark)<<' '<<int(a.jump)<<' '<<int(a.half);
}

Tank *src,*dst,firstTab,lastTab;
unsigned parent;int victory=-1;K finalKey;Sky finalA;
bool history=false;
vector<vector<uint64_t>> story;
int gauge[10];
void terminal(){hit(~0u);}
void early(int x,int y,int q,Sky a){
    if(y>120||day+66<105)return;
    const int t=day+66,h=1248-y,u=max(2012,1600+x);
    constexpr int bill[][5]={{105,1128,1135,2012,510},{105,1128,1135,2014,620},{106,1128,1135,2015,650},{109,1128,1135,2016,705},{105,1136,1169,2013,465},{107,1136,1169,2014,512},{105,1170,1189,2013,415},{107,1190,1199,2012,375},{109,1200,1210,2012,325},{109,1170,1199,2013,438},{106,1136,1141,2013,509},{106,1188,1195,2012,371},{110,1128,1137,2020,917},{110,1138,1157,2017,766},{110,1158,1187,2015,626},{110,1188,1197,2014,600},{110,1198,1207,2012,433},{110,1208,1210,2012,365},{111,1128,1137,2020,961},{111,1138,1157,2017,773},{111,1158,1187,2015,630},{111,1188,1197,2014,600},{111,1198,1207,2012,433},{111,1208,1210,2012,365},{113,1128,1137,2022,1046},{113,1138,1157,2018,822},{113,1158,1187,2015,634},{113,1188,1197,2014,600},{113,1198,1207,2012,433},{113,1208,1210,2012,365},{115,1128,1137,2023,1120},{115,1138,1157,2019,878},{115,1158,1187,2016,677},{115,1188,1197,2014,600},{115,1198,1207,2012,456},{115,1208,1210,2012,365},{119,1128,1137,2023,1124},{119,1138,1157,2023,1084},{119,1158,1167,2020,936},{119,1168,1177,2019,878},{119,1178,1187,2018,791},{119,1188,1197,2015,658},{119,1198,1207,2014,567},{119,1208,1210,2013,501},};
    int xx=0;
    for(auto& a:bill)if(t>=a[0]&&h>=a[1]&&h<=a[2]&&u<=a[3])xx=max(xx,a[4]);
    if(!xx||int(a.l)+XS*(xx+1)<0)return;
    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}

void census(int key,int x){gauge[key]=max(gauge[key],x);}
void settle(int x,int y,int q,Sky a){
    if(x>=405){
        req(x<=435&&y>5,"endpoint");
        if(y>=38)early(x,y,q,a);
        if(y>=43)return;
        // EnforceBounds: possible over-height; cancel X (F0
        // retains beforeDashSpeed), zero X not implied for X credit.
        x=404;a.freeX();if(q!=F)a.vx(0);
    }
    if(y>=240||x<20)return;
    req(y>=6,"vertical margin");
    if(x<99&&y<=124)return;
    if(!inlet&&x>=157&&x<=179&&y>=99&&y<=(a.leg?122:117)){
        int orig=inlet;inlet=1;
        Sky w=a;w.charged=1;
        settle(x,y,q,w);
        inlet=orig;
    }
    if(y<19){
        auto stopped=[&](int f,int h){
            Sky w=a;w.choose(h);w.vy(0);
            settle(x,f,q==U?T:q==B?L:q,w);
        };
        if(a.leg)stopped(19,1);
        if(!a.i1)return;
        a.shortOnly();
        if(y<14){stopped(14,0);return;}
    }
    Meta &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison||(x>=61&&x<=99&&y>=169&&y<=170)){if(a.u<=0)return;a.d=cl(a.d,0);}
    K key=address(x,y,q,a,0);
    if(false){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }
    int n=stopAt-day;
    if(x<99&&n<16)return;
    // generously allow an extra sweep past each of three support bands
    if(y>121+3*8+5*n)return;

    if(n<=18){
        int u=max(325*XS,int(a.r));
        for(auto z:a.wr)u=max(u,int(z));
        int k=n<=12?148:179;
        if(u<HI&&(405-x-6*n)*72000LL>1LL*k*n*(2*u+246*(n+1)))return;
    }
    if(!permitted(x,y,q,a)||(day%1==0&&!inL.allowed(x,y,q,a)))return;
    if(x>=99)census(0,x);
    if(x>=99)census(1,248-y);
    if(x>=99&&a.charged)census(2,248-y);
    if(x>=157&&x<=179&&y>=97&&y<=122)census(3,1);
    if(x>=213&&y<=128)census(4,1);
    if(x>244)census(5,248-y);
    if(x>=141&&a.charged)census(6,248-y);
    if(x>=253)census(7,a.r);
    if(a.charged||m.floor)census(8,x);
    census(9,int(a.r));
    trans[2]++;
    dst->put(key,a,parent);
}
// Maximal integer step from each one-sided interval, credits already enclose 1/2.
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

int down(int v){return v>=0?v/Q:-((-v+Q-1)/Q);}
void land(int x,int f,int q,Sky p,int n,int h){
    auto &a=at(x,f);
    Sky s=p;
    s.choose(h);
    s.zeroY();
    if(n>0){
        // The next pixel was blocked. Only the first opening per sign is eligible.
        for(int k:{0,1})if(int d=a.nudge[h][k]){
            if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;
            if(s.u<=0|| (abs(d)==5&&(s.r<-1||s.l<-1)))continue;
            if((k?s.r:s.l)<-1)continue;
            emit(x+d,f-1,q,s);
        }
        s.attack=s.extra=s.i2=0;
        if(q==U)q=T;
        if(q==B)q=L;
    }else{
        if(dash(q)&&q!=F){
            for(int k:{0,1})if(a.drop[k]){
                if((k?s.r:s.l)<-1)continue;
                Sky m=s;m.freeX();
                for(int j=1;j<=a.drop[k];j++){
                    int z=x+(k?j:-j);
                    if(at(z,f).in[h])break;
                    if(!at(z,f+1).in[h]&&!lip(z,f))emit(z,f+1,q,m);
                    else emit(z,f,q,m);
                }
            }
        }
        if(s.mark){
            s.amplifyX();s.r=mul(s.r);s.l=mul(s.l);s.mark=0;s.shortOnly();
            if(q==S)q=R;
        }
        s.attack=s.extra=s.i2=0;
    }
    s.vy(0);
    emit(x,f,q,s);
}
void vertical(int x,int f,int q,Sky a){
    use(a);
    int up=a.ay+a.u+1,dn=a.by+a.d+1;
    int lo=-down(dn),hi=down(up);
    if(a.d<=0)lo=max(lo,0);
    if(a.u<=0)hi=min(hi,0);
    int z0=f,z1=f;
    int small=!a.i1;
    while(f-z0<hi&&!at(x,z0-1).in[small])z0--;
    while(f-z1>lo&&!at(x,z1+1).in[small]&&!lip(x,z1))z1++;
    for(int n=max(lo,f-z1);n<=min(hi,f-z0);n++){
        Sky w=a;
        w.ay=cl(up-Q*n,Q);w.by=cl(dn+Q*n,Q);
        w.u=cl(w.u,Q*(n+1)+1);w.d=cl(w.d,Q*(1-n)+1);
        w.u=cl(w.u,Q*n+a.by+1);w.d=cl(w.d,-Q*n+a.ay+1);
        if(n<0)w.u=cl(w.u,0);
        if((n<0&&a.d<0)||(n>0&&a.u<0))continue;
        if(n>0)w.d=cl(w.d,0);
        emit(x,f-n,q,w);
    }
    for(int h=small;h<=int(a.leg);h++){
        if(hi>0){
            int i=f;
            while(f-i<hi&&!at(x,i-1).in[h])i--;
            if(f-i<hi)land(x,i,q,a,1,h);
        }
        if(lo<0){
            int i=f;
            while(f-i>lo&&!at(x,i+1).in[h]&&!lip(x,i))i++;
            if(f-i>lo)land(x,i,q,a,-1,h);
        }
    }
}
void swept(int x,int y,int q,Sky a){
    trans[1]++;
    req(x<431,"before vertical");
    if(x<14)return;
    lastTab.put(address(x,y,q,a,2),a,parent);
}
void side(int x,int y,int q,int s,Sky a){
    a.zeroX();auto&t=at(x,y);
    // A real obstruction can make the returned deposit; exact free steps cannot.
    if(a.leg&&!t.in[1]&&rock(x+s,y,1)&&!rock(x+s,y)&&dash(q)&&a.ground){
        Sky w=a;w.shortOnly();swept(x,y,q,w);
    }
    if(dash(q)&&q!=F&&a.u>=0&&a.d>=0){
        for(int h=0;h<=1;h++)if(a.allows(h)&&!t.in[h]&&rock(x+s,y,h)){
            for(int v:{1,-1})for(int j=1;j<=4;j++){
                int b=y+j*v;
                if(rock(x+s,b,h)||!rock(x+s,b-v,h))continue;
                int i=y;
                while(i!=b&&!at(x,i+v).in[h]&&!(v>0&&lip(x,i)))i+=v;
                Sky w=a;w.zap();w.vy(0);w.choose(h);
                if(i!=b)w.zeroY();
                int xp=at(x+s,i).in[h]?x:x+s;
                swept(xp,i,q,w);
            }
        }
    }
    a.save(s);a.vx(0);a.attack=a.extra=a.i2=0;
    swept(x,y,q,a);
}
void horizontal(int x,int y,int q,Sky a){
    use(a);
    auto& p=at(x,y);
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    if(a.l<=0)lo=max(lo,0);
    if(a.r<=0)hi=min(hi,0);
    int h0=!a.i1;
    req(x+hi<431||p.edge[h0][1]<431,"long transfer");
    for(int j=max(x+lo,p.edge[h0][0]);j<=min({430,x+hi,p.edge[h0][1]});j++){
        int d=j-x;
        Sky b=a;
        if(j<p.edge[1][0]||j>p.edge[1][1])b.leg=0;
        b.ax=cl(pos-d*Q,Q);b.bx=cl(neg+d*Q,Q);
        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        b.r=cap(cl(b.r,(Q*d+a.bx+5)/10));b.l=cap(cl(b.l,(-Q*d+a.ax+5)/10));
        if(d<0)b.r=cl(b.r,0);
        if(d>0)b.l=cl(b.l,0);
        // Free move, exact sign nonzero even if the interval end
        // rounds to zero. Do not offer opposite big loans for use.
        if((mode&8192)&&d&&!a.refund){
            b.drop(d<0?1:-1);
        }else if((mode&64)&&d&&day>4&&(levelId!=2||j<104||j>136)){
            auto ww=d<0?b.wr:b.wl;
            for(int k=0;k<4;k++)ww[k]=cl(ww[k],abs(d)>6?0:170*XS);
        }
        b.advanceX(a,d);swept(j,y,q,b);
    }
    for(int k:{0,1}){
        for(int h=h0;h<=int(a.leg);h++){
            int b=p.edge[h][k];
            if(h&&a.i1&&b==p.edge[0][k])continue;
            if(k?b>=x+hi:b<=x+lo)continue;
            if(b<12)continue;
            req(b<431,"approach hit");
            Sky v=a;
            if(day>4&&abs(b-x)>6)v.drop(k?-1:1);
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
bool graceNow;
void pose(int x,int f,int q,Sky a){
    a.boundX();
    if(min(f,zone)>EV+1+4*(stopAt-day+1)||at(x,f).in[0])return;
    if(at(x,f).in[1])a.leg=0;
    else if(a.d>0&&!a.ground){
        a.leg=1;
        if(a.u<0&&!graceNow)a.tall();
    }
    if(!a.i1&&!a.leg)return;
    firstTab.put(address(x,f,q,a,1),a,parent);
}
void settleSnap(int x,int f,int q,Sky a){
    req(x<405,"initial x");
    trans[0]++;
    pose(x,f,q,a);
    if((q==F||a.extra||q==R)&&!a.ground&&at(x,f).snap){
        for(int h=0;h<=int(!at(x,f).in[1]);h++)if(a.allows(h)){
            int y=f;
            while(y<f+3&&!at(x,y+1).in[h]&&!lip(x,y))y++;
            Sky b=a;b.choose(h);
            if(y!=f+3)b.zeroY();
            pose(x,y,q,b);
        }
    }
}

void prepare(int x,int f,int q,Sky a){
    if(a.ground||a.u<0||!overlay(x,f,1)){
        settleSnap(x,f,q,a);return;
    }
    // If climbing up is not certain, explicitly allow a frame without drift.
    if(q==C)settleSnap(x,f,q,a);
    for(int h=0;h<=1;h++)if(a.allows(h)){
        Sky m=a;m.choose(h);
        if(x>=61&&x<=99&&f>168&&f<=183)settleSnap(x,f,q,m);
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
            if(rise&&rock(x,f-1,h)){
                s.zeroY();settleSnap(x,f,q,s);
            }else settleSnap(x,f-rise,q,s);
        }
    }
}

// Unknown directional input is an interval; chronology and surface predicates
// are applied before joining alternatives.
int friction(int v,bool floor){
    return floor?xslope[HI+v].floor:xslope[HI+v].air;
}
void after(int x,int y,Sky p,int i,bool fromGrip=false){
    p.attack=p.extra=p.i2=p.grace=0;p.refund=fromGrip?12:0;if(fromGrip&&!p.hop)p.hop=1;p.nojump();
    if(i==0){p.jump=11;p.vy(105*YS);}
    if(i==1){p.half=11;p.vy(3150);p.tall();}
    if(i==2){p.high=14;p.vy(160*YS);p.tall();}
    prepare(x,y,N,p);
}
void airborne(int x,int y,Sky p){
    // This room has no wind, water, or vertical LiftBoost.
    Sky b=p;b.nojump();
    if(!b.ground){
        // Approach, including weak gravity on a held apex and optional wall slide.
        const auto&m=at(x,y);
        const int v=m.can1[0]||m.can1[1]?20:160;
        b.u=max(min(-v*YS+1,int(p.u)+901),int(p.u)-899);
        if(p.u>=-2401&&p.d>=-2401)b.u=max(int(b.u),min(2401,int(p.u))-449);
        b.d=min(240*YS,int(p.d)+901);
    }
    if(p.jump||p.high||p.half||(p.kick&127)){
        for(int n:{105*YS,160*YS,3150,120*YS}){
            int count=n==105*YS?p.jump:n==160*YS?p.high:n==3150?p.half:(p.kick&127);
            if(!count)continue;
            Sky c=b;c.u=max(int(b.u),n);c.d=min(int(b.d),-n);
            (n==105*YS?c.jump:n==160*YS?c.high:n==3150?c.half:c.kick)=count-1;
            c.kick|=p.kick&128;
            prepare(x,y,N,c);
        }
    }
    prepare(x,y,N,b);
}
void groundedClimb(int x,int y,Sky v){
    Sky s=v;s.vx(0);s.zap();s.ageJump();
    s.u=45*YS+2;s.d=80*YS+1;
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    prepare(x,y,N,s);
    // A hop does not erase a stronger previous vertical lease.
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=2;
    prepare(x,y,N,s);
}
void normal(int x,int y,Sky a,int q,bool grace){
    auto &cell=at(x,y);
    if(a.charged&&a.clk==12){
        Sky w=a;w.attack=w.i2=0;w.extra=18;w.clk=w.charged=w.refund=w.hop=w.mark=0;
        w.ageJump();w.either();
        w.vy(0);w.zap();prepare(x,y,F,w);
    }
    // Release and climb. If Climb has lost its wall then a no-grab jump
    // can still fire; a full rider cannot accelerate in this chamber.
    if(q==C){
        groundedClimb(x,y,a);
        a.fresh(130*XS);a.zap();a.leg=1;
        after(x,y,a,0,true);
        return;
    }
    if(a.d>=0&&a.leg){
        for(int i=0;i<=2;i++){
            if(rock(x,y-i,1))break;
            for(int k:{0,1}){
                int d=k?1:-1;
                if(!rock(x+d*2,y-i,1))continue;
                int pos=x;while(pos!=x+2*d&&!rock(pos+d,y-i,1))pos+=d;
                if(rock(pos,y-i,1))continue;
                Sky w=a;w.vx(0);w.u=0;w.d=min(48*YS+1,(a.d+4)/5+int(a.d>0));
                w.tall();w.ageJump();w.zap();w.refund=w.hop=0;
                prepare(pos,y-i,C,w);
            }
        }
    }
    Sky b=a;
    b.l=friction(a.l,a.ground);b.r=friction(a.r,a.ground);b.brakeX();
    if(a.ground){
        b.i1=1;
        if(!cell.in[1])b.leg=1;
        else if(a.r>=0&&a.l>=0)b.freeX();
    }else if(a.d>=0&&(cell.can1[0]||cell.can1[1])&&!cell.in[1])b.leg=1;
    airborne(x,y,b);
    if(grace){
        Sky z=b;
        z.l=add(b.l,240);z.r=add(b.r,240);z.shiftX(241);
        after(x,y,z,0);
    }
    if(!cell.in[1]&&!(day>6?grace:a.ground))for(int k:{0,1}){
        int sign=k?-1:1;
        bool acc=a.attack&&cell.can5[k];
        bool shortWall=b.i1&&(rock(x-3*sign,y)||(acc&&rock(x-5*sign,y)));
        if(!b.leg&&!shortWall)continue;
        if(acc){
            Sky z=a;z.vx(sign*170*XS);z.zap();
            after(x,y,z,2);
        }
        if(!cell.can3[k]&&!acc)continue;
        Sky z=b;
        z.vx(sign*130*XS);z.tall();after(x,y,z,0);
        // A neutral CJ creates a possible refund, but consumes no +40.
        z=b;z.i1=shortWall;z.refund=12;z.hop=max<int>(z.hop,k);z.grace=z.attack=z.extra=z.i2=0;z.nojump();
        z.r=xslope[HI+a.r].quiet;z.l=xslope[HI+a.l].quiet;
        z.vy(105*YS);z.jump=11;
        prepare(x,y,N,z);
        z=b;z.i1=shortWall;
        if(k){z.r=add(z.r,240);z.shiftX(241);z.l=add(z.l,-240);}
        else {z.l=add(z.l,240);z.r=add(z.r,-240);}
        after(x,y,z,0);
    }
    if(a.ground&&cell.in[1]&&a.r>=0&&a.l>=0){
        for(int d:{-1,1}){
            bool clear=false;
            for(int i=1;i<=4;i++)clear|=!rock(x+i*d,y,1);
            if(clear&&!rock(x+d,y)){
                Sky w=a;w.freeX();w.fresh(170*XS);w.either();
                airborne(x+d,y,w);after(x+d,y,w,0);
            }
        }
    }
}
void inDash(int x,int y,Sky a,int q,bool grace){
    auto &t=at(x,y);
    // DashUpdate precedes this tick's coroutine; a request can be
    // cancelled even prior to receiving its first full velocity.
    Sky active=a;
    if(q==F)active.vx(0);
    if(!t.in[1]){
        if((q==F||q==R)&&grace){
            Sky z=active;z.tall();
            for(int s:{1,-1}){
                if(active.leg){z.vx(s*260*XS);after(x,y,z,0);}
                if(active.i1){z.vx(s*325*XS);after(x,y,z,1);}
            }
        }
        for(int k:{0,1}){
            if((day>6?grace:a.ground)&&(q==F||q==R))break;
            int sign=k?-1:1;
            if(belted(q)){
                if(t.can5[k]&&(active.leg||rock(x-sign*5,y))){
                    Sky z=a;z.zap();z.vx(sign*170*XS);
                    after(x,y,z,2);
                }
                continue;
            }
            bool shortWall=active.i1&&rock(x-sign*3,y);
            if(!t.can3[k]||(!active.leg&&!shortWall))continue;
            Sky z=active;z.tall();z.vx(sign*130*XS);
            after(x,y,z,0);
            z=active;z.i1=shortWall;z.refund=12;z.hop=max<int>(z.hop,k);z.grace=z.attack=z.extra=z.i2=0;z.nojump();
            z.vy(105*YS);z.jump=11;
            prepare(x,y,N,z);
            z=active;z.i1=shortWall;
            if(k){z.r=add(z.r,240);z.shiftX(241);z.l=add(z.l,-240);}
            else {z.l=add(z.l,240);z.r=add(z.r,-240);}
            after(x,y,z,0);
        }
    }
    a.ageJump();
    if(q==F){
        // Direction is freely selectable. No holdable or dream actions.
        Sky z=a;z.vx(0);z.vy(240*YS);z.attack=17;z.extra=0;
        prepare(x,y,U,z);
        z.vy(-240*YS);z.attack=0;z.i2=17;prepare(x,y,D,z);
        for(int sign:{1,-1}){
            int mx=sign>0?a.r:a.l;
            auto speed=[&](Sky& h,int upper,int lower){
                if(sign>0){
                    if(lower==1221){h.optionX(1019);h.amplifyX();}
                    else h.optionX(lower==1440?1440:1019);
                    h.r=upper;h.l=-lower;}
                else {h.l=upper;h.r=-lower;}
            };
            Sky v=a;v.extra=v.attack=0;v.i2=17;
            speed(v,max(1019,mx),1018);
            v.u=10183;v.d=-10182;prepare(x,y,B,v);
            v.u=-10182;v.d=10183;v.mark=1;
            if(!v.ground)prepare(x,y,S,v);
            v.vy(0);v.mark=v.i2=0;v.extra=17;
            if(v.ground){
                speed(v,mul(max(1019,mx)),1221);
                Sky g=v;g.shortOnly();prepare(x,y,R,g);
            }
            speed(v,max(1440,mx),1440);
            prepare(x,y,R,v);
        }
        return;
    }
    if(a.clk<11){
        prepare(x,y,q,a);
        return;
    }
    if(belted(q)){a.vx(0);a.vy(120*YS);}
    if(q==B||q==L){
        a.unitX(679);a.r=679;a.l=-678;a.u=5092;a.d=-5091;
        prepare(x,y,N,a);swap(a.r,a.l);
    }
    if(q==R){
        a.vx(160*XS);a.vy(0);prepare(x,y,N,a);a.vx(-160*XS);
    }
    prepare(x,y,N,a);
}
uint8_t dec(int n){return n?uint8_t(n-1):0;}
void bank(int x,int y,int q,Sky b){
    use(b);
    auto &t=at(x,y);
    if(b.refund&&(day==1||b.refund!=12)){
        b.optionX(130*XS);b.r=max<int>(b.r,130*XS);
        b.l=max<int>(b.l,b.hop?130*XS:-130*XS);
        }
    b.refund=dec(b.refund);
    for(int s:{-1,1}){
        int16_t& val=s==1?b.r:b.l;
        int16_t *w=s==1?b.wr:b.wl;
        if(val<0){b.drop(s);continue;}
        if(w[0]&&!rock(x+s,y,!b.i1)){
            if(s==1){b.optionX(w[0]);}val=max(val,w[0]);
            int16_t& opp=s==1?b.l:b.r;
            opp=max<int>(0,opp);
        }
        if(t.can1[s==1]&&(b.leg||rock(x+s,y))){
            for(int k=0;k<3;k++)w[k]=w[k+1];
            w[3]=0;
        }else b.drop(s);
    }
    if(b.hop==2){
        b.reverse(100*XS);if(!t.can1[0]&&!t.can1[1])b.hop=1;
    }
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);b.i2=dec(b.i2);
    for(int gr=0;gr<=1;gr++){
        Sky a=b;
        if(gr){
            if(!t.floor||a.d<0||t.poison)continue;
            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;
            if(!t.poison&&b.clk>=6)a.charged=1;
        }else{
            if(t.floor&&a.u<=0)continue;
            a.ground=0;a.grace=dec(b.grace);
        }
        bool grace=gr||b.grace;graceNow=grace;
        if(dash(q)){
            // DashUpdate aligns BEFORE checking super/wall taps or changing angle.
            int py=boardAt(x,y);
            if((q==F||q==R)&&y>py&&y<=py+6&&py!=168){
                inDash(x,py,a,q,grace);
            }else inDash(x,y,a,q,grace);
        }else normal(x,y,a,q,grace);
    }
}

void drive(){
    fill(begin(gauge),end(gauge),0);
    firstTab.wipe();lastTab.wipe();dst->wipe();
    openDay(*src);
    for(unsigned i=0;i<src->z.size();i++){
        cutDay(0);
        auto &z=src->z[i];K k=z.id;
        if(!z.a.i1&&!z.a.leg)continue;
        parent=i;inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);
    }
    cutDay(0);
    for(auto &z:firstTab.z){
        cutDay(1);
        K k=z.id;parent=z.prev;inlet=k>>63;
        horizontal(X(k),Y(k),phase(k),z.a);
    }
    cutDay(1);
    for(auto &z:lastTab.z){
        cutDay(2);
        K k=z.id;parent=z.prev;inlet=k>>63;
        vertical(X(k),Y(k),phase(k),z.a);
    }
    cutDay(2);
    if(recordArcs)for(auto &z:here->edge)z.seal();
}
void record(){
    vector<uint64_t> h;h.reserve(src->z.size());
    for(auto &z:src->z)h.push_back(((K)z.prev<<32)|(z.id&0xffffffff));
    story.push_back(move(h));
}
void goal(){
    cout<<"Goal "<<day<<" ";print(finalKey,finalA);cout<<endl;
    if(!history)return;
    unsigned j=victory;
    for(int k=day-1;k>=0;k--){
        uint64_t i=story[k].at(j);
        cout<<"s "<<k<<' '<<X(i)<<' '<<Y(i)<<' '<<phase(i)<<' '<<(i>>21&1)<<' '<<(i>>22&15)<<' '<<(i>>26&63)<<'\n';
        j=i>>32;
    }
}

constexpr char entryType='K';
string depositF;
struct CutF{K id;Sky a;};
void launch(){
    ifstream in(depositF,ios::binary);
    req(in.good(),"cut origin");
    K k;Sky a;long cnt=0;
    while(in.read((char*)&k,8)){
        in.read((char*)&a,48);a.resetX();
        req(in.good()&&a.kick<16&&a.grace<=5&&(a.i1||a.leg),"cut row");
        inlet=k>>63;
        int x=X(k),y=Y(k),q=phase(k);
        req(x>=20&&x<=404&&y>=6&&y<=239&&q<=L,"location");
        if(bidPP.limit(x,y,q,a))src->put(address(x,y,q,a,0),a,0);
        cnt++;
    }
    req(!in.gcount()&&in.eof()&&cnt==447853,"start count");
    cout<<"Initial "<<66<<" "<<cnt<<endl;
}
#ifndef PROFILE
int main(int argc,char **argv){
    req(argc>=4,"arg");ifstream f(argv[1]);make_board(f);
    diskPP=string(argv[1])+".row";stopAt=atoi(argv[2]);mode=atoi(argv[3]);history=argc>4&&atoi(argv[4]);
    req(stopAt>1&&stopAt<=200,"time");
    bidPP.init(argv[8]);bidPP.load();
    depositF=string(argv[1])+".origin";Tank u,v;src=&u;dst=&v;launch();
    if(argc>5&&string(argv[5])!="-"){
        storeLens.open(argv[5],ios::binary);
        recordArcs=true;dag.resize(stopAt+1);
        req(!history&&storeLens.good(),"create lens");
    }
    if(argc>6&&string(argv[6])!="-"){
        readLens.open(argv[6],ios::binary);req(readLens.good(),"input lens");
        liveMask.resize(floorSize);
    }
    if(argc>7&&string(argv[7])!="-")inL.init(argv[7]);
    for(day=1;day<=stopAt;day++){
        restrictL(*src);
        if(history)record();
        drive();if(recordArcs)stashP(day);
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size()<<' ';
        for(auto j:gauge)cout<<j<<' ';
        for(auto j:trans)cout<<j<<' ';
        cout<<unchangedL<<' '<<strictL<<' '<<dropL;
        cout<<endl;
        if(victory>=0){goal();if(!recordArcs)return 0;victory=-1;}
        if(dst->z.empty()&&!recordArcs)break;
        swap(src,dst);
    }
    if(recordArcs)finishArcs(src->z.size());
    else cout<<"excluded "<<stopAt<<endl;
}
#endif
~~~~~~

<a id="src-reach-py"></a>
## reach.py

[回到本节](README.md)

~~~~~~python
"""Expanded duration loans from a freshly unrestricted cut.
The 116-day legacy appointment, not a general operator, stays immutable."""
from skive import *
def extentSK(z,n,raw,branch):
    if n<=116:return epochPP(z,n,raw,branch)
    need(48<=z<=96 and 116<n<=126 and z%6==0,'new extent')
    # Verify the physical board, prices, code and mode are horizon independent;
    # stopAt is a run-time value, not a substitution in the generated stage.
    left=rollF(116,3,64,2,3)
    right=rollF(n,3,64,2,3)
    need(left[1:]==right[1:] and right[0]==n,'unparameterized motion')
    _,m,s,g=epochPP(z,116,raw,branch)
    need('day+'+str(z)+'<105'in s and 'stopAt<=200'in s,'physical interval')
    return n-z,m,s,g
def loadSK(cfg,ck,settle=termsC):
    z,n,prev,step,rate,style,branch,claim,end,supplier,bits=cfg
    if end>116:
        need(z>0 and supplier and supplier not in paudit.PROGS and supplier!='panel6b','long-window origin')
        if prev:
            need(prev not in paudit.PROGS and prev not in BOOK,'long-window prior')
    f=FunctionType(corePP.__code__,dict(corePP.__globals__,PT6=PT6 if supplier in paudit.PROGS else STT,tapePP=lensSK,ordersPP=orderSK,
        atOrigin=beginSK,termsC=settle,epochPP=extentSK))
    def make(c,ck):return f(c,ck)
    return FunctionType(boatSK.__code__,dict(boatSK.__globals__,bulkSK=make))(cfg,ck)
if __name__=='__main__':
    for a in sys.argv[1:]:sendSK(*parsePP(a),fn=loadSK)
~~~~~~

<a id="src-reflag-py"></a>
## reflag.py

[回到本节](README.md)

~~~~~~python
"""Export an additional receipt when the original proof used a silent
collector. Check the motion code and the days are identical; never substitute
a different price tape under a reused name."""
from stake import *
def addSK(root,dest,fn=wardSK):
    a=read(STT/(root+'.json'))
    cfg=a['cfg']
    new=cfg[:-1]+[cfg[-1]+32];need(cfg[7].startswith('w.')and not cfg[-1]&32,'new exporter')
    p=STT/(root+'.dat')
    v=fn(cfg,False);u=fn(new,False)
    need(u==v and sh(p)==a['sha'],'exactly the same price and proposal')
    for ext,data in (('.dat',p.read_bytes()),('.json',(json.dumps(dict(a,cfg=new),indent=1,ensure_ascii=False)+'\n').encode())):
        f=STT/(dest+ext)
        depositH(f,data,not f.exists())
    need(not (STT/(dest+'.chk')).exists(),'new checker')
    sendSK(dest,new,True,fn=fn)
    if (STT/(root+'.chk')).exists():need(sh(STT/(root+'.chk'))==sh(STT/(dest+'.chk')),'exact motion')
if __name__=='__main__':addSK(*sys.argv[1:])
~~~~~~

<a id="src-renewbeam-py"></a>
## renewbeam.py

[回到本节](README.md)

~~~~~~python
"""Request an actual handoff after a no-export audit. Check the
old audit text byte-for-byte and preserve both versions."""
from strake import *
cfg=(54,66,'dive',3,1,10,0,'t110',110,'panel6b',85)
before=read(STT/'beam.json')
need(before['cfg']==list(cfg[:-1])+[69],'same motion')
depositH(STT/'beamt.dat',(STT/'beam.dat').read_bytes(),True)
keep(STT/'beamt.json',dict(before,cfg=list(cfg)),True)
startSK('beamt',cfg,True)
need((STT/'beamt.chk').read_bytes()==(STT/'beam.chk').read_bytes(),'exact transfer')
depositH(STT/'beam.outgoing',(STT/'beamt.outgoing').read_bytes(),True)
startSK('head',(66,110,'wake',1,1,7,3,'',110,'beam',69))
~~~~~~

<a id="src-skbid-py"></a>
## skbid.py

[回到本节](README.md)

~~~~~~python
"""Diagnostic: literal chart against the real west entry. No static dates
are assumed transferable to an already accelerated moving actor."""
from skive import *
import pregatta as rg
import pledge
def cargo(k):
    if k=='year':return gzip.decompress((FS/'year.gz').read_bytes())
    t=STT/(k+'.port')
    return pledge.buyF(k,t).tobytes()
def termSK(k,mode,lo,hi,goal,step=48,level=3,style=67):
    nm=f'{mode}_{goal}_{style}_0_2_7:{lo}:{hi}:{step}/{level}'
    n,m,s,g=timedF(nm)
    return n,m,zeroF(s,7),g,'grid.arm',cargo(k)
def evalSK(pay,lim=491,*args):
    n,m,s,g,key,body=pay
    with tempfile.TemporaryDirectory(dir=STT)as root:
        p=Path(root);f=p/'grid';f.write_bytes(g.encode());(p/key).write_bytes(body)
        b=chan.hall.compile(p,s)
        try:return wsl('/usr/bin/prlimit','--as=8000000000','--',b,f,str(n),str(m),'0','-','-',*args,timeout=lim)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            log=STT/f'direct-{time.time_ns()}.fail'
            log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(log.name,str(ex.stderr)[:269],str(ex.stdout)[-172:],flush=True)
            raise
def probeSK(name,k,mode,*x):
    t0=time.monotonic()
    n,m,s,g,key,d=termSK(k,mode,*x)
    print(name,len(d)//64,n,m,flush=True)
    out=evalSK((n,m,s,g,key,d))
    depositH(STT/(name+'.trips'),out.encode(),True)
    goal=next((t for t in out.splitlines()if t.startswith('Goal ')),None)
    print(name,'seconds',round(time.monotonic()-t0,1), 'threshold',int(goal.split()[1])+105 if goal else x[2]+1,goal,flush=True)
if __name__=='__main__':
    for z in sys.argv[1:]:
        k,x,m,*a=z.split(':');probeSK(k,x,m,*map(int,a))
~~~~~~

<a id="src-skive-py"></a>
## skive.py

[回到本节](README.md)

~~~~~~python
"""Additional control proof questions. '128' exports every direct door,
not just those satisfying the conditional Parapet 'ta' request."""
from strake import *
def writePort(s):
    c=chan.inject
    s=c(s,'void early(int x,int y,int q,Sky a){','''ofstream EastF;uint64_t movedF;
void early(int x,int y,int q,Sky a){''')
    s=c(s,'    if(!xx||int(a.l)+XS*(xx+1)<0)return;', '''    if(!xx||int(a.l)+XS*(xx+1)<0)return;
    int hdr[]={t,u,h,q};
    EastF.write((char*)hdr,16);EastF.write((char*)&a,48);movedF++;''')
    s=c(s,'    req(argc>=4,"arg");','''    EastF.open(string(argv[1])+".port",ios::binary);
    req(EastF.good(),"port output");
    req(argc>=4,"arg");''')
    return c(s,'    cout<<"Cleared "', '''    EastF.close();
    req(EastF.good()&&movedF==exits,"export");
    cout<<"Cleared "''')
def signedSK(s,mask):
    c=chan.inject
    if mask&256:
        s=c(s,'b.clk>=6)a.charged=1;', 'b.clk>=7)a.charged=1;')
        s=c(s,'int mx=sign>0?a.r:a.l;',r'''int mx=sign>0?a.r:a.l;
            int lowSK=max(0,-int(sign>0?a.l:a.r));''')
        # Keep the nominal argument to the shape function. Its amplitude
        # entry and whether the curve multiplies still depend on it.
        s=c(s,'h.r=upper;h.l=-lower;}',r'''h.r=upper;h.l=-max(lower,lower==1221?-mul(-lowSK):lowSK);}''')
        s=c(s,'else {h.l=upper;h.r=-lower;}',r'''else {h.l=upper;h.r=-max(lower,lower==1221?-mul(-lowSK):lowSK);}''')
    return s
def sharpSK(s,z,mask):
    c=chan.inject
    if mask&512:
        s=c(s,'    key|=K(inlet)<<63;',r'''    if((x>=192&&y<=127&&channel>=1190)||(x>=250&&channel>=1430)){
        K v=a.clk;
        v=v*12+a.jump;
        v=v*5+((a.leg+2*a.i1));
        v=v*7+(a.wr[3]?4:a.wr[2]?3:a.wr[1]?2:a.wr[0]?1:0);
        v=v*3+(a.r<0?1:a.l<0?2:0);
        v=v*4+a.ax/901;
        v=v*4+a.ay/901;
        v=v*200+min(199,max(0,channel-1050)/39);
        v=v*4+(a.d>=0)+2*(a.u>0);
        v*=0x9e3779b97f4a7c15ULL;
        key=(key&(((K(1)<<30)-1)|(~K(0)<<56)))|((v>>38)<<30);
    }
    key|=K(inlet)<<63;''')
    return s
def boatSK(cfg,ck):
    a,b,s,g,raw,mask,ask=bulkSK(cfg,ck)
    z,n,prev,step,rate,style,branch,claim,shift,supplier,bits=cfg
    s=signedSK(s,bits)
    s=sharpSK(s,z,bits)
    if bits&128 and ck:
        need(z and not claim and not bits&32 and bits&4,'portal')
        s=writePort(s)
    return a,b,s,g,raw,mask,ask
def sendSK(tag,cfg,ck=False,fn=boatSK,timeout=515):
    f=FunctionType(trial2PP.__code__,dict(trial2PP.__globals__,PT6=STT,tapePP=lensSK),
        'sendSK',trial2PP.__defaults__)
    f(tag,cfg,ck,fn,['port']if ck and cfg[-1]&128 else None,timeout)
if __name__=='__main__':
    for z in sys.argv[1:]:sendSK(*parsePP(z))
~~~~~~

<a id="src-skseal-py"></a>
## skseal.py

[回到本节](README.md)

~~~~~~python
"""Formal interfaces for combining the three calendar crops; all key
thresholds are recomputed from the paid cohorts and the old DAG."""
import strake
import pseal
from sledger import *
from starboard import calendarSK,turnsSK,grafSK,chapterSK
from berth import songs,floatSK
from treatment import trialsSK
from matched import matchedSK
import collections
def inheritedSK():
    paid=pseal.sourcesPP()
    z=cert('parapet6a')
    need(z['parents']==paid,'same survey')
    folder=P/'parapet6a'
    for k,r in z['files'].items():
        need(sh(folder/k)==r,'replacement '+k)
    for k in ('arbor6','derrick7'):
        for t,r in cert(k)['files'].items():need(sh(P/k/t)==r,'graph '+k+'/'+t)
    need(json.loads(json.dumps(pseal.prePP()))==z['pre'],'old prerequisites')
    need(z['bill']['lower']==2625 and z['bill']['upper']==2887,'prior')
    for k in ('dive','zap','t110'):
        need(k in paudit.PROGS and paudit.issuedPP(k,'read')==z['transfers'][k],'basis '+k)
    return {**paid,'parapet6a':sh(folder/'certificate.json')}
def launchSK(act):
    table=base|bounds
    domains=scopeSK(table)
    initial=unionProofSK(act)
    prices={k:claim for k in AWAKE for claim in [cohortSK(k,act)]}
    # Each calendar travels either all of its possible exits, or just
    # the relevant priced ones (or the region spending that contract).
    priceF=specsSK(3)
    for k in AWAKE:
        need(prices[k]['cutoff']==dict(A=166,B=150,V=137,H=124)[k[0]],'sale on last possible date')
    books={}
    for k in table:
        v=allSK(act,k,table)
        books[k]=v
        spec=v['cfg'];support=spec[7]
        if support.startswith(('w.','v.')):
            _,lo,hi,z=support.split('.')
            which=priceF if _=='w'else {AWAKE[-1]:1}
            need(v['ask']==digestH(paperSK(which,int(lo),int(hi)).tobytes()),'crop')
        if spec[10]&64:need(spec[2]and v['first']==digestH(lensSK(spec[2],spec[0])[spec[0]]),'entry stripe')
        need(('a.hop=a.hop?2:1;' in (STS/(k+'.cc')).read_text())==(spec[9]=='panel6b'),'fresh seller')
    names=('sea','watch','surf','glint','frost')
    stats={}
    for k in names:
        v=books[k]
        data=reelsSK(k);states=np.frombuffer(data,dtype=ivy.pledge.st.statetypeQ())
        t=states['t'];bins=collections.Counter(t.tolist())
        stats[k]=[v['fields'][4],len(states),sorted(bins.items()),digestH(data)]
        need(v['ports']['port']==sh(STT/(k+'.port')),'ordered handoff')
    need([a[:2]for a in stats.values()]==[[1199164,843027],[820534,549116],[50553,26780],[64281,38917],[9212,3577]],'accepted')
    return dict(domains=domains,products=books,stats=stats,alias=aliasSK(),prices=prices,unrestricted=initial)
def paymentSK(act,a):
    forms=STATIC+extraPr
    stat={k.split(':')[0]:cohortSK(k,act,forms,MOTORS+extraMo)for k in forms}
    motors={k.split(':')[0]:cohortSK(k,act,forms,MOTORS+extraMo)for k in MOTORS+extraMo}
    # Calendar terminal checks are first contact, NOT a natural excursion.
    claim={}
    for k,z in stat.items():
        name,word,origin=z['spec'].split(':')
        tag,_,lo,hi,due,*_=word.split('_')
        need(k==name and z['origin']==origin and z['n']==int(due)-105,'cost')
        if origin!='year':need(z['cargo']==a['stats'][origin][-1],'no substitution')
        for j in range(int(lo),int(hi)+1):claim.setdefault((tag,j),[]).append((k,int(due),origin))
    def owner(t):return 'sea' if t<=110 else 'watch' if t<=114 else 'frost' if t<=120 else 'year'
    need(a['domains']['sea'][-1]=='*'and a['domains']['watch'][-1]=='w.111.114.3' and
         a['domains']['frost'][-1]=='v.115.120.137','origin mask')
    checks={}
    for who,due in [('A',166),('B',150),('E',151),('Z',150),('V',137),('H',124)]:
        rows=[]
        for t in range(105,due):
            if who=='H'and t<=121:continue
            ok=[k for k,u,o in claim.get((who,t),[])if u>=due and o in {'year',owner(t)}]
            need(ok,'unpaid '+str((who,t)))
            seller=stat[ok[0]]['origin']
            if seller in ('watch','frost'):
                need(any(v['cutoff']>=due and k[0]==who and t in dict(v['open'])for k,v in a['prices'].items()),'booking date')
            rows.append(ok[0])
        checks[who]=sorted(collections.Counter(rows).items())
    # The first real H carrier may also have declined every earlier offer.
    covers={}
    for k in ('ship','wout','fore','whole'):
        m=motors[k]
        _,_,bank,lo,hi,limit,*_=m['form'].split(':')
        amount={int(h):cnt for h,cnt in m['arrivals'].items()}
        if bank!='year':need(m['raw']==a['stats'][bank][-1],'first motor')
        need(max(amount)<=int(limit)and sum(amount.values())==int(m['summary'].split()[-1]),'all riders')
        if k=='whole':
            need([int(lo),int(hi),int(limit)]==[105,126,127]and sum(amount.values())==243766,'wide')
        else:
            need(121<=min(amount)and int(limit)>=124,'h')
            for t in range(int(lo),int(hi)+1):
                need(bank in ('year',owner(t))and t not in covers,'prefix date')
                if bank=='watch':
                    need(111<=t<=114 and a['prices'][AWAKE[2]]['cutoff']>=124,'membership')
                covers[t]=k
    need(sorted(covers)==list(range(105,122)),'first H')
    prices={}
    for h in range(121,128):
        src=sorted(set(covers.values()))if h<=124 else ['whole']
        chosen=[]
        for k in src:
            if h<=124 and str(h)not in motors[k]['arrivals']:continue
            handlers=[]
            for label in songs:
                obs=motors[label];_,_,v,lo,hi,last,_,_=obs['form'].split(':')
                if v!=k or int(lo)>h or int(hi)<h:continue
                need(int(last)>=137 and obs['raw']==motors[k]['tape'] and obs['summary'].endswith('terminal 0'),'receiver')
                handlers.append(label)
            need(handlers,'unpaid deck')
            chosen.append([k,handlers])
        prices[str(h)]=chosen
    replay={name:floatSK(name,act) for name in songs}
    return dict(arms=stat,h=motors,wet=replay,charges=checks,tags=prices)
def stressSK(act):
    controls=controlSK(act)
    need(len(controls)==3 and controls[0]['error']=='scope early panel6b' and
        controls[1]['error'][1:]==[14,15,1]and controls[2]['error'][1:3]==[12,1],'tamper')
    mask=compareSK(act);probe=trialsSK(act)
    return dict(controls=controls,changed=mask,race=probe,receiver=matchedSK(act))
~~~~~~

<a id="src-sledger-py"></a>
## sledger.py

[回到本节](README.md)

~~~~~~python
"""On the uncontracted tail: verify the direct-only counterfactual with
all six necessary scopes and the union of those scopes on shared labels."""
from yaw import *
from spay import *
from sprung import controlSK
from micro import compareSK
from totalcut import issueHF,planHF
bounds={
    'bay':(90,120,'',6,6,0,0,'w.115.120.3',120,'union90',257),
    'redcape':(90,120,'bay',6,3,0,1,'w.115.120.3',120,'union90',357),
    'jetty':(66,90,'',6,4,0,0,'bay',120,'union66',273),
    'tide':(90,120,'redcape',3,1,0,0,'v.115.120.137',120,'union90',357),
    'surf':(90,120,'tide',1,1,0,0,'v.115.120.137',120,'jetty',2405),
    'eddy':(66,90,'jetty',4,2,0,0,'tide',120,'union66',341),
    'glint':(90,120,'surf',1,1,0,0,'v.115.120.137',120,'eddy',1381),
    'foam':(66,90,'eddy',2,1,0,0,'tide',120,'union66',4437),
    'frost':(90,120,'glint',1,1,0,0,'v.115.120.137',120,'foam',11621)}
extraPr=['Aco:A_67_115_118_166_1_72_1:year','Bco:B_67_115_117_150_1_60_1:year','Vfrost:V_67_115_120_137_0_48_7:frost']
extraMo=['fore:d:year:115:121:124:3:48','aft:w:fore:123:124:137:1:4']
def allSK(act,k,table):
    if k in table:
        r=entrySK(k,act,table,yawSK if k in bounds else wardSK)
        if k=='bay':
            need(sh(STT/'bay.dat')==sh(STT/'redbay.dat') and sh(STT/'bay.chk')==sh(STT/'redbay.chk'),'audit export')
        return r
    return cohortSK(k,act,STATIC+extraPr,MOTORS+extraMo)
def unionProofSK(act):
    # A frozen raw unconditional cut is available at each requested day,
    # irrespective of which row of a conditional wake was red.
    if act=='test':issueHF(90,'test')
    n,m,s,g=planHF(90)
    need(s.encode()==(STS/'union90.cc').read_bytes() and 'int n=144-day;'in s,'unconditional')
    r=STT/'union90.chk'
    lines=r.read_text().splitlines()
    need(len(lines)==91 and lines[-1].startswith('Cleared ') and lines[-1].endswith('red 0 tainted 0 support 0 terminal 0'),'whole cut')
    counts={}
    for j,l in enumerate(lines[:-1],1):
        parts=list(map(int,l.split()))
        need(parts[0]==j,'score date')
        if j in (66,90):
            f=STT/('union'+str(j)+'.outgoing')
            need(f.stat().st_size==56*parts[4],'supply size')
            counts[str(j)]=[parts[4],sh(f)]
    need([c[0]for c in counts.values()]==[2254755,4481378],'complete')
    return dict(hi=n,mode=m,grid=digestH(g.encode()),s=digestH(s.encode()),counts=counts,result=lines[-1],trace=sh(r))
if __name__=='__main__':
    table=base|bounds
    scopeSK(table)
    for k in sys.argv[2:]:
        if k=='union':print(unionProofSK(sys.argv[1]),flush=True)
        else:
            v=allSK(sys.argv[1],k,table);print(k,v.get('fields',v.get('last','')),flush=True)
~~~~~~

<a id="src-slope-hpp"></a>
## slope.hpp

[回到本节](README.md)

~~~~~~cpp
    // First 8:   max(6*vx,0)*i + 360*(.5+remX)
    // Next  8:   max(6*vx,0)*i + 360*(.5-remX)
    // +infinity, never used as a bound. Unsigned lanes including in
    // scalar mode. Bits at and above 48 never serialized.
    static constexpr int I=65535;
    uint16_t m[16];
    static int sat(int v){return v>=I?I:max(v,0);}
    int credit(int j)const{return ((j<8?ax:bx)+9)/10;}
    void resetX(){for(auto&z:m)z=I;}
    void unitX(int v){
        for(int j=0;j<16;j++)m[j]=v>=HI?I:sat(credit(j)+(1+(j&7))*max(v,0));
    }
    void optionX(int v){
        for(int j=0;j<16;j++)m[j]=v>=HI?I:sat(max(int(m[j]),credit(j)+(1+(j&7))*max(0,v)));
    }
    void boundX(){
        if(r<=0){unitX(0);return;}
        int vr=r;
        const int loP=360-credit(8),loN=360-credit(0);
        for(int j=0;j<16;j++){
            int i=1+(j&7),z=m[j];
            if(z<I)vr=min(vr,(z+i-1-(j<8?loP:loN))/i);
        }
        r=max(vr,-int(l));
        if(r<HI){
            for(int j=0;j<16;j++){
                int i=1+(j&7);
                m[j]=min(int(m[j]),credit(j)+i*max(0,int(r)));
            }
        }
    }
    void shiftX(int v){for(int j=0;j<16;j++)m[j]=sat(int(m[j])+v*(1+(j&7)));}
    void amplifyX(){for(int j=0;j<16;j++)m[j]=sat((1201*int(m[j])+999)/1000+1+(j&7));}
    void brakeX(){
        for(int j=0;j<16;j++)if(m[j]<I){
            int i=1+(j&7);
            m[j]=max(m[j]-25*i,91*XS*i+credit(j));
        }
    }
    void advanceX(const Sky &a,int d){
        if(d<0){unitX(0);return;}
        for(int j=0;j<8;j++){
            int z=a.m[min(j+1,7)];
            if(z==I||(j==7&&a.r==HI))m[j]=I;
            else m[j]=sat(z+(j==7?max(0,int(a.r)):0)-360*d+1);
            int w=j?a.m[j+7]:a.credit(8);
            m[j+8]=sat(max(360,w+360*d+1));
        }
        boundX();
    }
~~~~~~

<a id="src-spay-py"></a>
## spay.py

[回到本节](README.md)

~~~~~~python
"""Check order disjunctions from the verified year roll and the subsequent
stationary and moving responses. A profile can quote any conservative
integer vector; its independent challenge is authoritative."""
from stake import *
from aisle import sharpAS,staticSK,templateI
from voyage import sailorSK,reelsSK,evalSK,rg
STATIC=[
    'Es:E_67_105_150_151_2_0_1:year',
    'Zs:Z_67_105_149_150_1_0_1:year',
    'As:A_67_119_166_167_0_0_1:year',
    'Bs:B_67_118_150_151_0_0_1:year',
    'Hs:H_67_122_125_126_0_48_1:year',
    'Vs:V_67_121_136_137_0_48_1:year',
    'Ae:A_67_105_110_167_1_0_1:sea',
    'Be:B_67_105_110_151_1_0_1:sea',
    'Ve3:V_67_105_110_137_0_48_7:sea',
    'Aw0:A_67_111_114_166_1_0_1:watch',
    'Bw0:B_67_111_114_150_1_0_1:watch',
    'Vw0:V_67_111_114_137_0_48_7:watch']
MOTORS=[
    'whole:d:year:105:126:127:0:0',
    'ship:d:sea:105:110:126:3:48',
    'wout:d:watch:111:114:124:3:48',
    'quay:w:whole:125:127:137:1:4',
    'topsail:w:ship:121:121:137:1:3',
    'yard:w:ship:122:122:137:1:3',
    'gib:w:ship:123:124:137:1:4',
    'rook:w:wout:122:124:137:1:4']
def claimSK(k,act='read',discount=None):
    if discount is None:discount=specsSK(3)[k]
    fn=templateI if k[0]in 'HV' else staticSK
    n,m,s,g=fn(k)
    src=ivy.fprice.propagateF(s)
    writ,resp,note=[(STT/(k+ext)).read_bytes()for ext in ('.price','.demand','.max')]
    if act=='test':ivy.issueI(k,act,fn=fn)
    lines=note.decode().splitlines()
    need(len(lines)==n+2 and lines[-2].startswith('Bills ')and lines[-1].startswith('Cleared '),'payment')
    paid,late,reached=map(int,lines[-2].split()[1:])
    need(paid==len(writ) and late==paid-writ.count(n+1) and min(writ)>=1 and max(writ)<=n+1 and
         len(resp)==64*late and reached==int(lines[-1].split()[-1]),'forward payment')
    lo,hi,day=map(int,k.split('_')[2:5])
    sellers=postF([(k,lo,hi,discount)],STT)
    need(len(sellers)>0 and min(sellers['t'])>=lo and max(sellers['t'])<=hi,'invoice')
    valid=[[t,int((sellers['t']>=t).sum())]for t in range(lo,hi+1)]
    depositH(STS/(k+'.cc'),src.encode(),act=='mark')
    need(n+105==day,'period')
    return dict(task=k,cutoff=day-discount,book=digestH(writ),orders=digestH(resp),paid=paid,late=late,
        open=valid,s=digestH(src.encode()),grid=digestH(g.encode()),result=digestH(note),last=lines[-1],
        load=digestH(sellers.tobytes()))
def staticCheckSK(sign,act):
    name,k,origin=sign.split(':')
    n,m,s,g=sharpAS(k)
    data=reelsSK(origin);s=rg.mk.redH(s)
    if act=='test':raw=evalSK((n,m,s,g,'grid.arm',data)).encode()
    else:raw=(STT/(name+'.static')).read_bytes()
    depositH(STT/(name+'.static'),raw,False)
    depositH(STS/(name+'.cc'),s.encode(),act=='mark')
    title=raw.decode().splitlines()
    need(len(title)==n+1 and [int(x.split()[0]) for x in title[:-1]]==list(range(1,n+1)) and title[-1].startswith('Cleared ') and title[-1].endswith('red 0 tainted 0 support 0 terminal 0'),'no anomaly '+name)
    return dict(spec=sign,s=digestH(s.encode()),grid=digestH(g.encode()),n=n,origin=origin,inputs=len(data)//64,
        cargo=digestH(data),last=title[-1],report=digestH(raw))
def cohortSK(name,act,static=STATIC,motors=MOTORS):
    prefix=name.split(':')[0]
    forms={s.split(':')[0]:s for s in static+motors}
    if name in AWAKE:r=claimSK(name,act)
    elif forms[prefix]in static:r=staticCheckSK(forms[prefix],act)
    else:
        r=sailorSK(forms[prefix],act)
        need(r['summary'].startswith('Cleared ') and (r['arrivals']or r['summary'].endswith('terminal 0')),'activation')
        r=json.loads(json.dumps(r))
    record=STS/(prefix+'.bills')
    keep(record,r,act=='mark' and not record.exists())
    return r
if __name__=='__main__':
    for k in sys.argv[2:]or list(AWAKE)+STATIC+MOTORS:
        print(k,cohortSK(k,sys.argv[1]).get('last',''),flush=True)
~~~~~~

<a id="src-sprung-py"></a>
## sprung.py

[回到本节](README.md)

~~~~~~python
"""Negative controls strike the certificates, not the user or the game.
Rejection needs a specific semantic error; a crash, timeout or missing row
is not a witness of rejection."""
from spay import *
def rejectSK(place,binary,p,n,m,test,timeout=329):
    try:wsl('/usr/bin/prlimit','--as=7000000000','--',binary,p,str(n),str(m),'0',*test,timeout=timeout)
    except subprocess.CalledProcessError as e:
        a=e.stderr.strip().split()
        need(e.returncode==5 and a[:2]==['failed','clearance']and len(a)==5,'expected rejection')
        t=e.stdout.strip().splitlines()
        need(int(a[2])>=2 and t[-1].split()[0]==str(int(a[2])-1),'last clean date')
        return [place,*map(int,a[2:])]
    raise ValueError('accepted '+place)
def challengeSK(name):
    if name=='burn':
        k=AWAKE[2];n,m,s,g=templateI(k);s=ivy.fprice.propagateF(s)
        source=(STT/(k+'.price')).read_bytes()
        v=min(source)
        need(v+1<=n,'nontrivial')
        changed=source.replace(bytes([v]),bytes([v+1]))
        with tempfile.TemporaryDirectory(dir=STT)as tmp:
            d=Path(tmp);p=d/'grid';p.write_bytes(g.encode());(d/'grid.arm').write_bytes(reelsSK('year'))
            (d/'grid.price').write_bytes(changed)
            b=chan.hall.compile(d,s)
            r=rejectSK(k,b,p,n,m,['-','-'])
            need(r[1]==v and r[2]==v+1,'first violation')
        print(k,v,source.count(v),r,flush=True)
        return dict(case=name,k=k,amount=source.count(v),sha=digestH(changed),error=r)
    if name=='splice':
        p=dict(base)
        # Directly test cross-scope admission, not an incidental loader error.
        # Use a real but underqualified 66-day cut and matching leg.
        p['early']=(66,120,'',6,6,0,0,'w.115.120.3',120,'panel6b',257)
        try:scopeSK(p)
        except ValueError as x:
            need(str(x)=='scope early panel6b','scope')
            return dict(case=name,k='panel6b',amount=1,error=str(x))
        raise ValueError('scope accepted')
    if name=='wakepage':
        # Strip just the first page. Date count and order unchanged.
        k='oar';cfg=early[k];n,m,s,g,r,mask,ask=wardSK(cfg,True)
        pages=list(rowsF((STT/(k+'.dat')).read_bytes()))
        need(len(pages[0])>4,'positive page')
        damaged=bytes(4)+b''.join(pages[1:])
        with tempfile.TemporaryDirectory(dir=STT)as tmp:
            d=Path(tmp);p=d/'ground';p.write_bytes(g.encode())
            (d/'ground.origin').write_bytes(r);(d/'ground.ask').write_bytes(ask)
            (d/'mask').write_bytes(mask);(d/'bad').write_bytes(damaged)
            (d/'first').write_bytes(lensSK(cfg[2],cfg[0])[cfg[0]])
            b=chan.hall.compile(d,s)
            row=rejectSK(k,b,p,n,m,[d/'bad','-',d/'mask',d/'first'])
            need(row[1]==n and row[2]==1,'wrong date/colour')
        print(k,row,flush=True)
        return dict(case=name,k=k,amount=len(pages[0])//32,sha=digestH(damaged),error=row)
    raise ValueError(name)
def controlSK(act):
    ans=STS/'rejections.json'
    if act=='read':return read(ans)
    data=[challengeSK(k)for k in ('splice','burn','wakepage')]
    keep(ans,data,act=='mark' and not ans.exists())
    return data
if __name__=='__main__':print(controlSK(sys.argv[1]))
~~~~~~

<a id="src-stake-py"></a>
## stake.py

[回到本节](README.md)

~~~~~~python
"""Branch/domain checker. All bounds are in days since K. A budget at
the requested cut is not a budget at the physical door. No inherited
2016-style hop code is accepted; fresh directed wires have no 2:1 remap."""
from ward import *
import inspect
early={'wake':(66,110,'t110',2,1,7,0,'',110,'dive',69),
    'beamt':(54,66,'dive',3,1,10,0,'t110',110,'panel6b',85),
    'head':(66,110,'wake',1,1,7,3,'',110,'beam',69),
    'north':(0,54,'dive',3,2,0,3,'beam',110,'',23),
    'pulse':(54,66,'beam',1,1,10,2,'head',110,'north',85),
    'jet':(66,110,'head',1,1,7,3,'',110,'pulse',69),
    'k7':(0,54,'north',2,2,0,7,'pulse',110,'',23),
    'oar':(54,66,'pulse',1,1,10,6,'jet',110,'k7',85),
    'sea':(66,110,'jet',1,1,7,3,'',110,'oar',965)}
middle={'harp':(66,114,'zap',3,2,3,0,'',114,'dive',325),
    'watch':(66,114,'harp',2,1,7,1,'w.111.114.3',114,'dive',357)}
def aliasSK():
    # Only the bit requesting emission differs. Both appointment AND
    # forward validation bytes must agree before using the alias.
    need(read(STT/'beam.json')['cfg']==list(early['beamt'][:-1])+[69],'old draft')
    equal={}
    for ext in ('.dat','.chk','.outgoing'):
        a,b=map(sh,(STT/('beam'+ext),STT/('beamt'+ext)))
        need(a==b,'publication '+ext)
        equal[ext]=a
    return equal
def verifyBaseSK(src):
    # Same scalar arena as Parapet; namespaced records, separate export
    # bit for unconditionally priced doors, and guards in scopeSK.
    text=inspect.getsource(src).replace('def issuedPP(', 'def issuedSK(')
    a=text.index('    need(prior==')
    b=text.index('    days,m,s,g,raw',a)
    text=text[:a]+text[b:]
    text=text.replace('if bits&bit:', 'if bits&bit or bit==32 and bits&128:')
    env=dict(src.__globals__,PT6=STT,PS6=STS,tapePP=lensSK)
    exec(text,env)
    return env['issuedSK']
issuedSK=verifyBaseSK(paudit.issuedPP)
def scopeSK(table):
    # Name each accepted set by (start, last covered, period, export day,
    # horizon, domain). '*' covers all direct arrivals in that horizon.
    booked={'panel6b':(0,115,6,(54,66),116,'*'),'dive':(0,65,3,(66,),114,'*'),
            't110':(66,109,2,(),110,'*'),'zap':(66,113,3,(),114,'*')}
    for t in (48,54,66,90):booked['union'+str(t)]=(0,-1,0,(t,),144,'*')
    def derive(k):
        z,n,p,step,gap,_,_,want,last,sup,bits=table[k]
        need(0<=z<n<=last and step>=1 and gap>=1 and (z==0)==(not sup),'horizon')
        if not want or want.startswith(('w.','v.')):
            need(last==n,'terminal')
            dom=want or '*'
        else:
            need(n<105 and want in booked and n==booked[want][0],'delivery')
            dom=booked[want][-1]
        for label in (p,want if not want.startswith(('w.','v.')) else '',sup):
            if not label:continue
            l,r,d,starts,c,kind=booked[label]
            subset=kind=='w.115.120.3' and dom=='v.115.120.137'
            need(last<=c and (kind=='*' or kind==dom or subset),'scope '+k+' '+label)
        if sup:need(z in booked[sup][3],'not an origin')
        if bits&64:need(p,'inlet mask')
        if p:
            l,r,d=booked[p][:3]
            for i in range(z if bits&64 else z+step,n,step):
                need(l<=i<=r and d and (i-l)%d==0,'unpublished '+str((k,i,p)))
        if want and want.startswith('v.'):need(want=='v.115.120.137','V late')
        if want and want.startswith('w.'):
            need(want=='w.111.114.3' or want=='w.115.120.3','unverified rate')
        receipt=(n,)if bits&16 else ()
        booked[k]=(z,n-1,gap,receipt,last,dom)
        if k=='beamt':aliasSK();booked['beam']=booked[k]
    for k in table:derive(k)
    return booked
def entrySK(k,act,table,fn=wardSK):
    cfg=table[k]
    need(read(STT/(k+'.json'))['cfg']==list(cfg),'recipe '+k)
    return issuedSK(k,act,cfg,fn)
base=early|middle
if __name__=='__main__':
    scopeSK(base)
    for k in sys.argv[2:] or base:
        r=entrySK(k,sys.argv[1],base)
        print(k,r['fields'],flush=True)
~~~~~~

<a id="src-starboard-py"></a>
## starboard.py

[回到本节](README.md)

~~~~~~python
"""Calendar and graph recomputation. No use of the old conditional rider
shipments, and no pricing in terms of the number of control intervals."""
from strake import *
import fnumber as fn
from fractions import Fraction as R
import math
sys.path.insert(0,str(P/'derrick7'))
import dbill as D
need(Path(D.__file__).resolve()==P/'derrick7/dbill.py','correct ledger')
def calendarSK():
    line=fn.programClockF()
    prev=cert('foundry6')['conditions']
    need(json.loads(json.dumps(line))==prev['clock'],'moving clock')
    # H movement relative to P(h+i) sees the slot S(h+i-1).
    ramp=[0]*7+[k for t,k,w in line['first']]
    rate=[0]*8+line['rate']
    cum=[0]*8+[j[1]for j in line['first']]
    give=[0]*9+line['gift']+[103]
    need(cum==[0]*11+[1,1,2,3,4,6] and len(give)==17 and all(
        4*give[j]>=rate[j-1]*5+2 and 0<=cum[j]-cum[j-1]<=2 for j in range(9,17)),'gift')
    need(147>41+103 and 11>=5+2+2*2 and 148*10**4>1201**2,'obstacle')
    need(2134+3+5<2212 and 2132+6+4<2212,'late')
    # The final climbHop may be written early, but needs a strict
    # overlap in y, and a directional acceleration cannot follow it
    # on the very next main move.
    climb=(1151+1)*1000+2001+3170
    need(climb<1158000 and 121+7==128,'plate shift')
    z=fn.scheduleF(1158,38)
    need(z==prev['rise']['full'],'old ascent')
    targets=[(1243,22),(1254,26),(1291,33),(1307,38)]
    table=[]
    for g,n in targets:
        height=max(max(v)for v in z[:n+1])
        need(height<1000*g,'before ascent')
        table.append([g,128+n+1,height])
    need([a for _,a,_ in table]==[151,155,162,167],'cold')
    # No useful moving V yet, or a reboot at the low station.
    back=[]
    for t,h in [(138,1180),(131,1129)]:
        for deadline,goal in [(151,1243),(151,1254),(151,1291),(167,1307)]:
            end=fn.fq.waveZ(h,deadline-1-t,4001)[-1]
            need(end<goal*1000,'no hot contribution')
            back.append([t,h,deadline,goal,end])
    arms=fn.fq.cc.bill_gate6()['arms']
    need([d for d,*_ in arms]==list(range(9,30))and all(t==109+d and
         h%1000==0 and 138+d-1==t+28 for d,t,h,*_ in arms),'V ages')
    western=cert('arbor6')['returns']['western']
    late=[]
    for q in range(151,165):
        y=max(fn.fq.waveZ(h//1000,q-(137+d),5000)[-1]for d,t,h,*_ in arms if 137+d<=q)
        need(y<1291000 and western['s0'][q-151]==[q-5,y],'s0 exit')
        late.append([q,y])
    need(121+8+29+30>187 and 138+8+29+30>187 and 138+8==146,'outbound')
    # Non-reset late immediate exit; first e can be 22 as in low-return rule.
    lateEast=fn.fq.waveZ(1211,21,4001)[-1]
    new=max(fn.fq.waveZ(h//1000,32-(d-1),5000)[-1] for d,t,h,*_ in arms if d<=33)
    need(lateEast<1304000 and new<1304000 and 1180+4001*21/1000<1304,'no short east')
    # At a high respawn grant 1312 then the full plate (1329) outright.
    need(1329+2+5*4<1371 and 1337+4*5<1371,'high point')
    return dict(lift=give,positions=cum,hop=climb,fromH=table,reset=back,earlyV=late,lateEast=lateEast,newV=new)
def turnsSK():
    old=cert('arbor6')['returns']
    need(old['station']['rows']==214021 and old['station']['X']<=2104 and old['station']['margin']>0,'early reload')
    # Until 126 the H integer clock is shifted by at least four; cannot
    # have more car grants than in the old (unconditional) proof.
    need(121+8>126,'no early supply')
    west=old['western']
    need(west['new']<1304000 and west['sprint']<1371 and west['V']<1304000,'short corridor')
    early=old['low']['paid']
    later=[[d+5,*rest]for d,*rest in early]
    need(len(early)==9 and all(n==188-t and max(u,v)<1371 and g+3+5*n==u
            for t,g,n,u,v in later),'loop prefix')
    need(80+189+21==261+1+28,'accounting')
    # First 6c, upstairs, east-to-6b, west-side exit. The quoted prices
    # exclude the last exit's transition and include all preceding ones.
    def fee(p,a=21,w=8):return [p,p+a,p+1,p+w]
    p=106; turn=p+157+1
    costs={
      'coldA':[165+32+80,232+32+80,165+32+81,192+32+80],
      'coldB':[148+32+80,232+32+80,148+32+81,192+32+80],
      'hotA':[171+31+80,233+31+80,171+31+81,197+28+80],
      'early':[153+29+80,235+29+80,153+29+81,197+28+80],
      'live':[158+28+80,236+28+80,158+28+81,197+28+80],
      'lateHot':[188+1+80,223+(188-147)+80,188+1+81,197+28+80],
      'late':fee(225+80+22),
      'station':fee(180+80+26,29+29,18),
      's0far':fee(165+157+1),
      's0long':fee(151+157+15),
      's0short':fee(151+157+1,6+29),
      'turn6a':fee(turn+22,80-22,40-22),
      'otherStation':fee(127+157+26,5+29),
      'armed6a':fee(146+157+1+6,40-6),
      'fourth':fee(151+40+4*37,15),
      'fifth':fee(105+40+5*37,15)}
    # A reset of 6c, or fresh V in the second 6b, cannot inherit a
    # warm unspent pointer. For hot reentry price *at least* eight
    # actual reads before the first useful V displacement.
    small=[219-135,220-119,223-147+8,223-150+8]
    # After a <=126 low restart we cannot reuse a high-respawn rate.
    other=fn.fq.waveZ(1180,24,4001)[-1]
    need(other<1304000 and 1129<1180 and 1158<1180,'24 still low')
    # Earliest first-6b restart 105+26=131; excludes V even if the first
    # six moves could be made at the high ordinary rate.
    six=2016+6*(7+math.ceil((325+6*41)*1.48/59))
    need(six<2212 and 131+7==138,'fresh V')
    coldReset=[26+25+29,26+33+21,22+26+29+29]
    sWest=[191-135,191-119,197-150,197-147,26+22+8,22+26]
    need(min(small+coldReset)>=80 and min(sWest)>=40 and 26+33+21>=60 and 26+5+29>=60,'resale')
    mins=[min(c)for c in zip(*costs.values())]
    need(mins==[260,344,261,304]and min(a[0]for a in list(costs.values())[6:])>=286,'loop')
    return dict(grid=costs,minima=mins,pricing=later,low=small+coldReset,west=sWest,low24=other,freshX=six)
def grafSK():
    b,_=D.arbill.ffare.graphF()
    def reprice(nums):
        plan=D.arbill.ffare.proposeF(tuple(nums),D.arbill.turnsAR)
        return plan+[(tuple(t.split()),'derrick'+str(j),v) for j,(t,v) in enumerate(D.prefixD)]
    need(json.loads(json.dumps(b.duel(reprice(D.arbill.payAR))['proof']))==cert('derrick7')['monitor']['dfa']['proof'],'old graph')
    p=turnsSK()['minima'];fees=(p[1],p[3],p[2])
    vec=b.duel(reprice(fees));proof=vec['proof']
    old=cert('derrick7')['monitor']['dfa']['proof']
    changes=[(a,c)for a,c in zip(proof['edges'],old['edges'],strict=True)if a!=c]
    need(json.loads(json.dumps(proof['states']))==old['states'] and changes==
         [([0,i,x+5],[0,i,x])for i,x in [(2,296),(3,379),(4,339)]],'all other arcs retained')
    need(old['stats']==[85,435,2,98]and list(b.check_turn(proof))==proof['stats']==[85,435,2,94] and proof['term']==[[56,4],[80,-1]]
        and proof['result']==[748]*3,'full')
    survey=[]
    for mask in range(8):
        r=reprice([v if mask>>j&1 else v-5 for j,v in enumerate(fees)])
        survey.append(b.sweep(b.build(r))[b.START][0])
    need(survey[0]==743 and survey[-1]==748 and all(survey[i]<=survey[i|1<<j] for i in range(8)for j in range(3)),'ablation')
    return dict(tariffs=list(fees),dfa=vec,ablation=survey)
def chapterSK(graph):
    file=P/'parapet6a/certificate.json'
    need(sh(file)=='8008ed4f41aa0ac85ffbeb3337db5f482abee0194f47756ee083868a5a247aaa','repair')
    d=read(file);b=d['bill'];w=graph['dfa']['proof']['result'][0]
    need(b['lower']==2625 and b['firstK']==946 and b['K9']==743 and b['first5']==627 and
         list(map(min,d['arms']))==[936,968]and b['after9']==[936,968],'starting')
    n=b['firstK']+w;lo,west=[n+j for j in b['after9']]
    need(n==1694 and lo==2630 and west==2662,'combined')
    r=dict(b,first9=n,K9=w,mid=b['mid']+5,fork=[n+j for j in b['segment']],
        lower=lo,ms=17*lo,west=west,westMs=17*west,gap=2887-lo)
    fee=[[a,z,c+5*(a=='5'),y,g-5*(a=='5')] for a,z,c,y,g in d['official']]
    need([sum(t[j]for t in fee)for j in (2,3,4)]==[2630,2887,257],'gap')
    f=ROOT/'fork1/race_resume/result.json';j=read(f)
    need(sh(f)==d['recorded'] and all(j[k] for k in ('valid','recorded_from_start','completed')) and
        [j[k]for k in ('map','side','slot','native_ticks_100ns','paid_game_ticks')]==
        ['Celeste/1-ForsakenCity','A',14,490790000,2887],'unchanged upper')
    return dict(bill=r,prior=b,official=fee,arms=d['arms'],recorded=d['recorded'],joint=d['joint'],gameAdvanced=False)
if __name__=='__main__':
    print(calendarSK()['fromH'])
    z=grafSK()
    print(z['ablation'],chapterSK(z)['bill'])
~~~~~~

<a id="src-strake-py"></a>
## strake.py

[回到本节](README.md)

~~~~~~python
"""Sole input from Parapet is its untainted chain. Different directory
even before publishing so that all terminal and negative cases survive."""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'parapet6a'))
import parapet
import pbridge,paudit
from pbridge import *
ST6=Path(__file__).resolve().parent;STT=ST6/'trial';STS=ST6/'checks'
def lensSK(k,start):
    if k in paudit.PROGS or k in BOOK:return tapePP(k,start)
    return FunctionType(tapePP.__code__,dict(tapePP.__globals__,PT6=STT))(k,start)
feeSK=FunctionType(ordersPP.__code__,dict(ordersPP.__globals__,PT6=STT,tapePP=lensSK))
def orderSK(prev,*arg):
    # The schedule on verified, imported parents is still read from their own file.
    return (ordersPP if prev in paudit.PROGS or prev in BOOK else feeSK)(prev,*arg)
def beginSK(s):
    if 'AtlasL inL,warrant,nextF;'in s:
        s=chan.inject(s,'AtlasL inL,warrant,nextF;','AtlasL inL,warrant;\nAtlasL nextF;')
    return atOrigin(s)
def bulkSK(cfg,ck):
    root=PT6 if cfg[9]in paudit.PROGS or not cfg[9]else STT
    f=FunctionType(corePP.__code__,dict(corePP.__globals__,PT6=root,tapePP=lensSK,ordersPP=orderSK,atOrigin=beginSK))
    return f(cfg,ck)
def startSK(tag,cfg,check=False,fn=bulkSK,timeout=520):
    f=FunctionType(trial2PP.__code__,dict(trial2PP.__globals__,PT6=STT,tapePP=lensSK),
        'actSK',trial2PP.__defaults__)
    f(tag,cfg,check,fn,timeout=timeout)
if __name__=='__main__':
    for z in sys.argv[1:]:startSK(*parsePP(z))
~~~~~~

<a id="src-totalcut-py"></a>
## totalcut.py

[回到本节](README.md)

~~~~~~python
"""Unconditional supplier. No receipt from a shorter deadline can pay for
a visit in a longer window. In particular no red mark from panel6b is used."""
from skive import *
def planHF(z,bits=259):
    need(z in (48,54,66,72,78,84,90,96),'slice')
    cfg=(0,z,'',1,1,0,0,'',144,'',bits)
    n,m,s,g,raw,mask,ask=boatSK(cfg,True)
    need(not raw and not mask and not ask and n==z,'free')
    c=chan.inject
    s=c(s,'    int n=stopAt-day;', f'    int n=144-day;')
    s=c(s,'        swap(src,dst);',r'''        swap(src,dst);
        if(day%6==0&&day>=48){
            ofstream f(string(argv[1])+to_string(day),ios::binary);
            uint64_t count=0;
            for(auto &b:src->z){
                req(!b.prev,"no colour");
                f.write((char*)&b.id,8);f.write((char*)&b.a,48);count++;
            }
            f.close();req(f.good()&&count==src->z.size(),"cut size");
        }''')
    # 144-day >=48 so all early steps are outside end prunes.
    return n,m,s,g
def issueHF(z,act,typ='union',fn=planHF):
    n,m,s,g=fn(z)
    t0=time.monotonic();need(act in ('test','mark','scan'),'job')
    print('Unconditional',z,act,flush=True)
    with tempfile.TemporaryDirectory(dir=STT)as tmp:
        d=Path(tmp);p=d/'grid';p.write_bytes(g.encode());exe=chan.hall.compile(d,s)
        try:r=wsl('/usr/bin/prlimit','--as=8000000000','--',exe,p,str(n),str(m),'0','-','-',timeout=522)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as ex:
            log=STT/f'{typ}{z}-{act}-{time.time_ns()}.fail'
            log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(log.name,str(ex.stderr)[:344],str(ex.stdout)[-210:],flush=True)
            raise
        need(r.splitlines()[-1].startswith('Cleared ')and r.splitlines()[-1].endswith('terminal 0'),'before any door')
        issued={}
        for j in (48,54,66,z):
            if j>z or j in issued:continue
            data=(d/('grid'+str(j))).read_bytes()
            need(len(data)==56*int(r.splitlines()[j-1].split()[4])>0,'payment')
            path=STT/(typ+str(j)+'.outgoing')
            depositH(path,data,act=='scan')
            issued[j]=[len(data)//56,digestH(data)]
        depositH(STT/(typ+str(z)+'.chk'),r.encode(),act=='scan')
        print(typ,z,round(time.monotonic()-t0,2),{k:y[0]for k,y in issued.items()},r.splitlines()[-1],flush=True)
        if act!='scan':depositH(STS/(typ+str(z)+'.cc'),s.encode(),act=='mark')
        return dict(through=n,mode=m,raw=issued,s=digestH(s.encode()),grid=digestH(g.encode()),log=digestH(r.encode()))
if __name__=='__main__':
    issueHF(int(sys.argv[2]),sys.argv[1])
~~~~~~

<a id="src-tracev-py"></a>
## traceV.py

[回到本节](README.md)

~~~~~~python
"""Locate possible merges in a *relaxed* west-door passage. Not a proof
and not a usable input. The displayed parent is not uniquely determined."""
from spay import *
from wakepath import storySK
def seek(k,parent,lo=115,hi=120,budget=137,lev=7):
    n,m,s,g=sharpAS(f'V_67_{lo}_{hi}_{budget}_0_48_{lev}')
    s=storySK(s)
    c=chan.inject
    s=c(s,'        bank(x,y,p.q,p.a);','''        parent=0x40000000u+unsigned(&p-&dataQ[day][0]);
        bank(x,y,p.q,p.a);''')
    s=c(s,'void goal(){','void startV(int,unsigned);\nvoid goal(){')
    s=c(s,'        uint64_t i=story[k].at(j);','        if(j>=0x40000000u){startV(k+1,j-0x40000000u);break;}\n        uint64_t i=story[k].at(j);')
    s=c(s,'unsigned countQ=0;',r'''unsigned countQ=0;
void startV(int d,unsigned i){
    auto &r=dataQ[d].at(i);
    auto a=r.a;
    cout<<"FROM "<<d<<' '<<r.xx<<' '<<r.h<<' '<<r.q<<" u "<<a.r<<' '<<a.l<<' '<<a.u<<' '<<a.d<<" age "<<int(a.clk)<<endl;
}''')
    with tempfile.TemporaryDirectory(dir=STT)as tmp:
        p=Path(tmp);f=p/'grid';f.write_bytes(g.encode());(p/'grid.arm').write_bytes(reelsSK(parent))
        b=chan.hall.compile(p,s)
        r=wsl('/usr/bin/prlimit','--as=7800000000','--',b,f,str(n),str(m),'1','-','-',timeout=505)
    depositH(STT/(k+'.path'),r.encode(),True)
    print([i[:120]for i in r.splitlines() if i.startswith(('Goal','FROM','excluded'))])
if __name__=='__main__':seek(sys.argv[1],sys.argv[2],*map(int,sys.argv[3:]))
~~~~~~

<a id="src-treatment-py"></a>
## treatment.py

[回到本节](README.md)

~~~~~~python
"""Velocity/residue refinement in the receiving room versus refining the
room of origin. Neither failed control has *any* part in the proof."""
from couple import *
def trialsSK(act):
    n,m,s,g=sharpAS('V_67_115_120_137_0_48_7')
    need(n==32 and m==67,'observer')
    s=rg.mk.redH(s)
    need((STS/'Vfrost.cc').read_bytes()==s.encode(),'buyer not fixed')
    clean=read(STS/'Vfrost.bills')
    need(clean['s']==digestH(s.encode()) and clean['inputs']==3577,'answer')
    out=[]
    for k,h,j in [('glint','glintV',0),('surf','heel4',5)]:
        code=s if not j else coupledX(s,True,j)
        panels=(STT/(h+'.log')).read_text().splitlines()
        path=STT/panels[1].split()[0]
        need(path.name.startswith('direct-')and path.name.endswith('.fail'),'first observation')
        lines=path.read_text().splitlines()
        need('exit status 5'in lines[0]and lines[1]=='failed clearance 32 0 1','record')
        rows=[r for r in lines[2:] if r.strip()]
        need([int(r.split()[0])for r in rows]==list(range(1,n)),'prefix')
        d=reelsSK(k)
        need(len(d)==64*(38917 if j==0 else 26780),'observer cohort')
        if act!='read':
            try:evalSK((n,m,code,g,'grid.arm',d))
            except subprocess.CalledProcessError as err:
                need(err.returncode==5 and err.stderr.strip()==lines[1]and
                     rows==[r for r in err.stdout.splitlines() if r.strip()],'matched alarm')
            else:raise AssertionError('control lost')
        out.append(dict(sale=k,n=len(d)//64,src=digestH(code.encode()),rows=sh(path),original=path.name,
                 data=digestH(d),error=lines[1]))
    p=STS/'treatment.json'
    keep(p,out,act=='mark' and not p.exists())
    return out
if __name__=='__main__':print(trialsSK(sys.argv[1]))
~~~~~~

<a id="src-vein-py"></a>
## vein.py

[回到本节](README.md)

~~~~~~python
"""Disjoint late-boarding refinement. Direct V only; for any contact that
needed a moved H the rider calculation applies instead."""
from ward import *
def veinSK(cfg,ck,fn=loadSK):
    z,n,prev,step,rate,style,branch,claim,end,supplier,bits=cfg
    if not claim.startswith('v.'):return wardSK(cfg,ck,fn)
    _,lo,hi,goal=claim.split('.')
    lo,hi,goal=map(int,(lo,hi,goal))
    need(z and n==hi==end and 115<=lo<=hi<=120 and 133<=goal<=137,'v scope')
    k=list(cfg);k[7]='ta'
    return fn(tuple(k),ck,wardTerms({AWAKE[-1]:138-goal},lo,hi))
if __name__=='__main__':
    for z in sys.argv[1:]:sendSK(*parsePP(z),fn=veinSK)
~~~~~~

<a id="src-verify-strake-py"></a>
## verify_strake.py

[回到本节](README.md)

~~~~~~python
"""No argument: validate frozen digests, build the graph and joint ledger,
replay symbolic arithmetic. --check: also recompile and run ALL acceptance,
continuation, comparison and corruption tests; do not regenerate the guesses."""
from skseal import *
def inputsSK():
    docs=[p for p in ST6.iterdir()if p.is_file()and p.suffix in ('.md','.py','.hpp','.lean')]
    docs.append(ST6/'lean-1798367980590685800.log')
    docs.extend(sorted(STS.iterdir()))
    def keepk(k,*ext):docs.extend(STT/(k+'.'+f)for f in ext)
    for k,cfg in (base|bounds).items():
        keepk(k,'dat','json','chk')
        if cfg[-1]&16:keepk(k,'outgoing')
        if cfg[-1]&(32|128):keepk(k,'port')
    keepk('beam','json','dat','chk','outgoing')
    keepk('redbay','dat','chk')
    keepk('union90','chk')
    for j in [48,54,66,90]:keepk('union'+str(j),'outgoing')
    for k in AWAKE:keepk(k,'price','max','demand')
    for k in STATIC+extraPr:keepk(k.split(':')[0],'static')
    for k in MOTORS+extraMo:
        name,kind,*_=k.split(':')
        keepk(name,'wave')
        if kind=='d':keepk(name,'rides')
        else:keepk('float'+name,'wave')
    for k in ('ocean12','west12'):docs.extend(STT.glob(k+'-*.fail'))
    for v in read(STS/'treatment.json'):docs.append(STT/v['original'])
    docs.append(STT/read(STS/'matched.json')['file'])
    logs='twin2 sameObserver markbase markspay markspay2 pbookA pbookB pst1 repBaseA repBaseB repBaseC uni3 lateMark late1 late2 late3 late4 late5 late6 late7 neg1 surfp glintV heel4 veil1 veil2 veil3 rates1 float1 float2 float3 float4'
    for k in logs.split():keepk(k,'log')
    return {p.relative_to(ST6).as_posix():sh(p)for p in sorted(set(docs))}
def runSK(mode):
    need(mode in ('read','write','preview','check'),'mode')
    act='test' if mode=='check'else 'read'
    p=ST6/'certificate.json'
    need(mode!='write' or not p.exists(),'immutable')
    files=inputsSK()
    if mode in ('read','check'):need(files==read(p)['files'],'local identity')
    parents=inheritedSK()
    logic=chan.panes.proofs(False,ST6,'Fares.lean','Strake')
    need(len(logic)==31,'arithmetic')
    print('old',parents['parapet6a'],'conditional',len(logic),flush=True)
    a=launchSK(act)
    print('charts',len(a['products']),[v[1]for v in a['stats'].values()],flush=True)
    b=paymentSK(act,a)
    print('checks',len(b['arms']),len(b['h']),len(b['wet']),b['tags'],flush=True)
    neg=stressSK(act)
    d=calendarSK()
    r=turnsSK()
    f=grafSK()
    cost=chapterSK(f)
    print('DAG',f['ablation'],cost['bill'],flush=True)
    need(files==inputsSK() and all(sh(P/k/'certificate.json')==v for k,v in parents.items()),'immutability')
    data=dict(parents=parents,files=files,**cost,passage=a,motion=b,tests=neg,clock=d,returns=r,monitor=f,logic=logic)
    if mode!='preview':
        keep(p,data,mode=='write')
        print(sh(p),flush=True)
if __name__=='__main__':
    need(sys.argv[1:] in ([],['--write'],['--check'],['--preview']),'command')
    runSK(sys.argv[1][2:]if len(sys.argv)>1 else 'read')
~~~~~~

<a id="src-voyage-py"></a>
## voyage.py

[回到本节](README.md)

~~~~~~python
"""Rebase at a real H passenger, not the earliest possible trigger.
Only check deviations from the static prefix licensed by a separate V proof."""
from skbid import *
from functools import lru_cache
def reelsSK(parent):
    if (STT/(parent+'.port')).exists():
        if parent=='sea':return cargo(parent)
        return liftWest(parent)
    need(parent=='year','parent')
    return cargo('year')
def liftWest(parent):
    a=np.fromfile(STT/(parent+'.port'),dtype=pledge.st.statetypeQ())
    # The modes and no-live wall debt are invariants at this east opening.
    need(len(a) and min(a['t'])>=105 and max(a['t'])<=127,'days')
    need(min(a['x'])>=2012 and max(a['x'])<=2023 and min(a['g'])>=1128 and max(a['g'])<=1210,'aperture')
    need(set(a['q']).issubset({0,4,5,6,7}) and max(a['l'])<=0 and max(a['ra'])==max(a['la'])==0,'horizontal')
    need(max(a['kick'])==max(a['high'])==0 and max(a['refund'])<12,'motion')
    for k in ('rd','rc','rb','ld','lc','lb'):need(not a[k].any(),'reset')
    return np.unique(a).tobytes()
def deckSK(parent,lo,hi,budget,lev=1,step=0):
    n,m,s,g=timedF(f'H_{budget}_67_0_2_7:{lo}:{hi}:{step}/{lev}')
    s=rg.ffull.allRidesF(rg.mk.redH(signedSK(zeroF(s,7),256)))
    return n,m,s,g,'grid.arm',reelsSK(parent)
def wetSK(base,lo,hi,goal=137,mode=0,stain=1):
    # Use an immutable h=117 warm model, shifting ALL the clock together.
    n=goal-lo;need(0<n<=16 and lo<=hi<goal,'h range')
    _,m,s,g=rg.ti.wetF(117,mode,132)
    c=chan.inject
    # If an activation time is merely bounded, preserve the entire prefix.
    paid=0 if 'whole'in base else lo
    s=mx.overlay(s,[
        ('hdr[0]>=117&&hdr[0]<=120','hdr[0]>=105&&hdr[0]<=144'),
        ('if(hdr[0]!=117)continue;',f'if(hdr[0]<{paid}||hdr[0]>{hi})continue;'),
        ('        req(dtH>=0&&dtH<=1,"step");','        req(dtH>=0&&dtH<=2,"step");'),
        ('0,0,0,1,1,2,3,4};','0,0,0,1,1,2,3,4,6};'),
        ('11,24,38,51,64,76,89};','11,24,38,51,64,76,89,103};'),
        ('252-x-9*n','252-x-11*n'),('(w+6*132*n)','(w+6*147*n)'),
        ('x<=179&&y>=237','x<=182&&y>=237')])
    if stain:
        need(not mode&2,'independent')
        s=c(s,'if(day<=6)key|=K(inlet)<<63;', 'key|=K(inlet||q==C||(day>=8&&x<=186))<<63;')
        if stain>=2:
            # Climb anywhere in 6b is too generous: a remote hop must be
            # written at H. The last charge-only slot is before P9.
            test='q==C&&x<=180'
            if stain>=3:test+='&&day>=5'
            s=c(s,'inlet||q==C||(day>=8&&x<=186)','inlet||('+test+')||(day>=8&&x<=186)')
        if stain>=4:
            # There is zero integer movement thru S9. Only after P8 could
            # the eastbound departure have been affected by S8. The
            # earlier tag was inadvertently applied to both inner sweeps.
            s=c(s,'(day>=8&&x<=186)','(ph==0&&((day>=8&&day<10&&x<=175)||(day>=10&&x<=185)))')
        s=c(s,'    if(vx){','    if(vx){\n        if(day<=8||!inlet)return;')
    raw=(STT/(base+'.rides')).read_bytes()
    return n,m,s,g,'grid.riders',raw
def sailorSK(form,act='scan'):
    t0=time.monotonic()
    name,kind,tag,*x=form.split(':')
    n,m,s,g,field,data=(deckSK if kind=='d' else wetSK)(tag,*map(int,x))
    print(name,kind,n,len(data)//64,flush=True)
    with tempfile.TemporaryDirectory(dir=STT)as tmp:
        p=Path(tmp);f=p/'grid';f.write_bytes(g.encode());(p/field).write_bytes(data)
        out=STT/(name+'.wave')
        if act=='read':r=out.read_bytes()
        else:
            exe=chan.hall.compile(p,s)
            try:r=wsl('/usr/bin/prlimit','--as=6800000000','--',exe,f,str(n),str(m),'0','-','-',timeout=498).encode()
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as ex:
                note=STT/f'{name}-{time.time_ns()}.fail'
                note.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
                print(note.name,str(ex.stderr)[:240],str(ex.stdout)[-115:],flush=True)
                raise
            if kind=='d':depositH(STT/(name+'.rides'),(p/'grid.riders').read_bytes(),act=='scan')
            depositH(out,r,act=='scan')
        mark=r.decode().splitlines()[-1]
        card={}
        if kind=='d':
            a=np.fromfile(STT/(name+'.rides'),dtype=pledge.st.statetypeQ())
            vals,num=np.unique(a['t'],return_counts=True);card=dict(zip(vals.tolist(),num.tolist()))
            need(int(mark.split()[-1])==len(a),'riders')
        print(name,round(time.monotonic()-t0,1),mark,card,flush=True)
        if act!='scan':depositH(STS/(name+'.cc'),s.encode(),act=='mark')
        return dict(form=form,raw=digestH(data),summary=mark,s=digestH(s.encode()),log=digestH(r),
            arrivals=card,tape=sh(STT/(name+'.rides'))if kind=='d'else'',board=digestH(g.encode()))
if __name__=='__main__':
    for v in sys.argv[1:]:sailorSK(v)
~~~~~~

<a id="src-vpilot-cc"></a>
## vpilot.cc

[回到本节](README.md)

~~~~~~cpp
// Iris, intrinsic array width is *not* the engine's discretisation.
// Controller operates on OUTER bounds. Columns are actual body positions.
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <smmintrin.h>
#include <memory>
#include <vector>
using namespace std;
void req(bool v,const char*m){if(!v){cerr<<m<<'\n';exit(4);}}
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=432, H=330, EV=5;
enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};
constexpr bool dash(int q){return q>=F;}
constexpr bool upward(int q){return q==U||q==B;}
constexpr bool belted(int q){return q==U||q==T;}
constexpr bool scuff(int q){return q==T||q==L;}
struct alignas(16) Sky{
    int16_t r,l,u,d,ax,bx,ay,by;
    int16_t wr[4],wl[4];
    uint8_t clk,grace,mark,attack,jump,half,high,refund,hop,ground,charged,leg,kick,extra,i1,i2;
    void vx(int n){r=n;l=-n;}
    void vy(int n){u=n;d=-n;}
    void zap(){for(int i=0;i<4;i++)wr[i]=wl[i]=0;}
    void nojump(){jump=half=high=0;kick&=128;}
    void ageJump(){if(jump)jump--;if(half)half--;if(high)high--;if(kick&127)kick--;}
    void tall(){leg=1;i1=0;}
    void shortOnly(){leg=0;i1=1;}
    void either(){leg=i1=1;}
    bool allows(int h)const{return h?leg:i1;}
    void choose(int h){if(h)tall();else shortOnly();}
    void fresh(int n){r=l=n;}
    void reverse(int n){r=max(int(r),n);l=max(int(l),n);}
    void freeX(){ax=bx=Q;}
    void freeY(){ay=by=Q;}
    void zeroX(){ax=bx=Q/2;}
    void zeroY(){ay=by=Q/2;}
    void save(int sign){
        int v=sign>0?r:l;
        auto a=sign>0?wr:wl;
        for(int i=0;i<4;i++)a[i]=max(v,int(a[i]));
    }
    void drop(int s){auto a=s>0?wr:wl;for(int i=0;i<4;i++)a[i]=0;}
    void join(const Sky&p){
        struct Triple{__m128i a,b,c;};
        auto v=bit_cast<Triple>(*this),w=bit_cast<Triple>(p);
        *this=bit_cast<Sky>(Triple{_mm_max_epi16(v.a,w.a),_mm_max_epi16(v.b,w.b),_mm_max_epu8(v.c,w.c)});
    }
    bool covers(const Sky &b)const{
        auto v=*this;v.join(b);
        return bit_cast<array<uint64_t,6>>(v)==bit_cast<array<uint64_t,6>>(*this);
    }
};
static_assert(sizeof(Sky)==48&&offsetof(Sky,clk)==32&&offsetof(Sky,wr)==16);
using K=uint64_t;
int mode,stopAt,day;
long long trans[5];
int cap(int n){return clamp(n,-HI+1,HI);}
struct XSlope{int16_t air,floor,quiet,plus,minus,ultra;};
XSlope xslope[2*HI+1];
static_assert(numeric_limits<float>::is_iec559&&numeric_limits<float>::digits==24);
void xcurve(){
    constexpr float dt=0.0166667f;
    static_assert(dt*268435456.0f==4473933.0f);
    auto c=[](float x){return int16_t(cap(int(ceil(double(x)*XS))));};
    for(int i=-HI;i<HI;i++){
        float v=float(i)/XS;
        if(double(v)*XS>i)v=nextafterf(v,-INFINITY);
        req(double(v)*XS<=i&&double(nextafterf(v,INFINITY))*XS>i,"grid");
        auto go=[&](float m){
            float up=(1000.f*m)*dt,brake=(400.f*m)*dt;
            return c(v>90?max(90.f,v-brake):min(90.f,v+up));
        };
        float u=(1000.f*.65f)*dt;
        xslope[i+HI]={go(.65f),go(1.f),c(v>0?max(0.f,v-u):min(0.f,v+u)),c(v+40.f),c(v-40.f),c(v*1.2f)};
    }
    xslope[2*HI]={HI,HI,HI,HI,HI,HI};
}
int add(int a,int b){return b>0?xslope[HI+a].plus:xslope[HI+a].minus;}
int mul(int n){return xslope[HI+n].ultra;}
int delta(int n){return n>=HI?W*Q+Q*2:10*n+1;}
int horiz(int v,int n){return cap(min(v,360*(n+1)+1));}
int digit(int n){return !!n;}
int cl(int n,int m){return min(n,m);}
const int NPH=0;
int inlet=0;
K address(int x,int y,int q,Sky a,int ph){
    K key=x+K(y)*405+(K(q)<<17)+(K(a.charged)<<21);
    if(dash(q))key+=K(a.clk)<<22;
    else{
        key+=(K(a.u>0?min(15,(a.u+899)/900):0)<<22);
        key+=K(bool(a.grace))<<26;
        key+=K(bool(a.high))<<27;
    }
    key|=K(bool(a.mark))<<28;
    if(ph==1)key|=K(bool(a.ground))<<29;
    if((mode&1)||ph==1)key|=K(a.r<0?2:a.l<0?1:0)<<30;
    if(mode&2)key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<32;
    if(mode&4)key|=K(a.d<=0?0:min(7,(a.d-1)/1800+1))<<34;
    if(mode&8)key|=K(bool(a.jump||a.half))<<37;
    if(mode&16)key|=K(min(11,int(a.clk)))<<38;
    if(mode&32)key|=K(min(31,max(0,int(a.r)+149)/150))<<42;
    if(mode&128)key|=K(a.d>=0&&a.u>0)<<47;
    if(mode&256)key|=K(bool(a.attack))<<48;
    if(mode&512)key|=K(min(6,(a.clk+1)/2))<<49;
    if(mode&1024)key|=K(bool(a.refund))<<52;
    if(mode&2048)key|=K((a.r>=0&&a.wr[0]>0)+(a.l>=0&&a.wl[0]>0)*2)<<53;
    if(mode&4096)key|=K(a.i1+2*a.leg)<<55;
    if(ph==1&&day<=28)key|=K(bool(a.wr[0]||a.wl[0]))<<57;

    [[maybe_unused]] int channel=max<int>(a.r,a.wr[0]);
    if(channel>1110&&x>=52){
        key|=K(min(63,1+(channel-1110)/184))<<42;
        key|=K(bool(a.half||a.jump))<<37;
        if(x<136)key|=K(a.clk/4)<<38;
    }
    if(channel>1360){
        key|=K(a.half>0)<<52;
        key|=K(a.leg+2*a.i1)<<55;
        key|=K(a.u>=0)<<58;
        if(x<=144)key|=K(a.ay/1120)<<49;
    }
    if(day<=6)key|=K(inlet)<<63;
    key|=K(a.kick>=128)<<62;
    return key;
}
int X(K k){return (k&131071)%405;}
int Y(K k){return (k&131071)/405;}
int phase(K k){return k>>17&15;}
struct Lists{
    vector<unsigned char> v;
    unsigned pos=0,tally=0;
    void push_back(unsigned k){
        req(k<0xffffffu||k==~0u,"index too wide");
        tally++;
        if(k==~0u){v.push_back(0);return;}
        const int delta=int(k)-int(pos); pos=k;
        unsigned b=unsigned(delta>=0?2*delta+1:-2*delta);
        while(b>=128){v.push_back(128+(b&127u)); b>>=7;}
        v.push_back(b);
    }
    unsigned take(size_t &at,unsigned &previous){
        unsigned b=v.at(at++);
        if(!b)return ~0u;
        unsigned k=b&127u,capacity=7;
        while(b>=128){req(capacity<=21,"width");
            b=v.at(at++);k|=(b&127u)<<capacity; capacity+=7;
        }
        previous=(k&1)?previous+(k/2):previous-k/2;
        req(previous<0xffffffu,"destination");
        return previous;
    }
};
struct Arcs{
    vector<unsigned char> start;vector<unsigned> wide;
    Lists link;unsigned last=0;bool started=false;
    void open(){
        if(!started){started=true;return;}
        req(link.v.size()<uint64_t(~0u),"overflow");
        unsigned count=link.tally-last;last=link.tally;
        if(count>=255){wide.push_back(count);count=255;}
        start.push_back(count);
    }
    void seal(){start.shrink_to_fit();link.v.shrink_to_fit();}
    vector<char> back(const vector<char>& live){
        vector<char> cold(start.size());
        size_t wi=0,j=0;unsigned previous=0;
        for(unsigned i=0;i<start.size();i++){
            unsigned n=start[i];if(n==255)n=wide.at(wi++);
            for(unsigned u=0;u<n;u++){
                auto k=link.take(j,previous);
                if(k==~0u||live.at(k)){cold[i]=1;}
            }

        }
        req(wi==wide.size()&&j==link.v.size(),"arity");
        return cold;
    }
};
struct Layer{
    Arcs edge[3];vector<unsigned> plane;
};
constexpr int floorSize=1<<24; // x 9, y 8, observed movement tag 7
unsigned stamp(int x,int y,int q,Sky a){
    req(q<=L&&x>=4&&x<=404&&y>=6&&y<=311,"stamp fields");
    if(q==F)req(a.clk==0,"initial charge");
    if(q>F)req(a.clk>=1&&a.clk<=10,"clock");
    int k=q<=F?q:3+(q-U)*10+a.clk-1;
    if(q<=C&&a.mark)k+=73;
    return x+y*405+(k<<17);
}
vector<unsigned> liveMask;
bool recordArcs=false;vector<Layer> dag;
Layer *here;int stage=0;
void hit(unsigned to){
    if(recordArcs)here->edge[stage].link.push_back(to);
}
bool permitted(int x,int y,int q,Sky a){
    return liveMask.empty()||liveMask[stamp(x,y,q,a)]==unsigned(day);
}
ofstream storeLens;ifstream readLens;
void selectDay(){
    if(liveMask.empty())return;
    unsigned n;readLens.read((char*)&n,4);
    req(n<8000000&&readLens.good(),"field");
    vector<unsigned> k(n);readLens.read((char*)k.data(),4*n);
    req(readLens.good(),"mask");
    for(unsigned u:k)liveMask.at(u)=day;
}
template<class T>void openDay(T& s){
    selectDay();if(!recordArcs)return;
    here=&dag[day];auto&v=here->plane;v.reserve(s.z.size());
    for(auto&z:s.z)v.push_back(stamp(X(z.id),Y(z.id),phase(z.id),z.a));
}
void cutDay(int t){if(recordArcs){stage=t;here->edge[stage].open();}}
void finishArcs(size_t end){
    if(!recordArcs)return;
    vector<char> yes(end);
    vector<vector<unsigned>> kept(stopAt+1);
    for(int t=stopAt;t>0;t--){
        auto &z=dag[t];
        int sizes[3];
        for(int j=2;j>=0;j--){
            yes=z.edge[j].back(yes);
            sizes[j]=count(yes.begin(),yes.end(),1);
        }
        req(yes.size()==z.plane.size(),"input");
        auto&v=kept[t-1];
        for(size_t i=0;i<yes.size();i++)if(yes[i])v.push_back(z.plane[i]);
        sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
        cout<<"V "<<t-1<<" "<<yes.size()<<" "<<v.size()<<" "<<sizes[0]<<" "<<sizes[1]<<" "<<sizes[2]<<'\n';
        z=Layer{};
    }
    req(!yes.empty(),"origin");
    cout<<"root "<<count(yes.begin(),yes.end(),1)<<" "<<yes.size()<<endl;
    for(int t=1;t<=stopAt;t++){
        auto&v=kept[t];unsigned n=v.size();
        storeLens.write((char*)&n,4);storeLens.write((char*)v.data(),n*4);
    }
    req(storeLens.good(),"write");
}
struct Spot{K id;uint32_t prev;int score;Sky a;};
static_assert(sizeof(Spot)==64);
struct Tank{
    vector<Spot> z;
    vector<uint32_t> order;
    vector<uint32_t> head;
    int mask=0;
    Tank(){init(1<<13);}
    static uint64_t mix(K x){
        x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;x^=x>>31;return x;
    }
    void init(int n){
        req(n<=1<<26,"storage bound");
        head.assign(n,0);mask=n-1;order.clear();
        for(size_t j=0;j<z.size();j++){
            int i=mix(z[j].id)&mask;
            while(head[i])i=(i+1)&mask;
            head[i]=j+1;order.push_back(i);
        }
    }
    void wipe(){
        if(order.size()*24>head.size())fill(head.begin(),head.end(),0);
        else for(unsigned i:order)head[i]=0;
        order.clear();z.clear();
    }
    void put(K key,const Sky &a,unsigned prev){
        req(a.r>=-HI&&a.l>=-HI&&a.r<=HI&&a.l<=HI&&a.u>=-14400&&a.u<=14400&&a.d<=14400&&a.d>=-14400,"enclosure width");
        req(a.ax>=0&&a.bx>=0&&a.ay>=0&&a.by>=0&&a.ax<=Q&&a.bx<=Q&&a.ay<=Q&&a.by<=Q,"credit");
        req(a.i1+a.leg>0,"posture");
        if(z.size()*3>head.size()*2)init(head.size()*2);
        int i=mix(key)&mask;
        for(;head[i];i=(i+1)&mask){
            auto &b=z[head[i]-1];
            if(b.id==key){
                req(b.a.mark==a.mark&&(!dash(phase(key))||b.a.clk==a.clk),"projection");
                if(a.r+a.wr[0]/2+a.ay/10+a.u/10>b.score){
                    b.prev=prev;b.score=a.r+a.wr[0]/2+a.ay/10+a.u/10;
                }
                b.a.join(a);hit(head[i]-1);return;
            }
        }
        if(here)hit(z.size());
        z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});
        head[i]=z.size();order.push_back(i);
    }
};

constexpr int levelId=6,exitWest=0,zone=0;
inline int boardAt(int x,int y){
    if(x>=69&&x<=107&&y>=204)return 264;
    if(x>=61&&x<=83)return 104;
    if(x>=189&&x<=211&&y>=90)return 104;
    if(x>=197&&x<=219)return 64;
    return 390;
}
inline bool lip(int x,int y){return boardAt(x,y)==y;}
inline bool overlay(int x,int y,int tall){int py=boardAt(x,y);return y>py&&y<py+5+(tall?11:6);}
inline bool bouncing(int,int){return false;}
struct Meta{
    bool in[2],floor,poison,can1[2],can3[2],can5[2];
    int snap,edge[2][2],side[2][2],nudge[2][2],drop[2];
    bool leap[2];
};
Meta rooms[2][H+4][W];
bool blank;
inline void use(Sky a){blank=a.kick>=128;}
bool solid[46][62];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
inline Meta &at(int x,int y){return rooms[blank][y][x];}
bool rock(int x,int y,int h=0){
    int h0=h?11:6;

    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
        for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}
void make_board(ifstream &f){
    xcurve();
    int n;f>>n;spikes.resize(n);
    for(auto &p:spikes)f>>p.x>>p.y>>p.w>>p.h;
    for(auto &r:solid){string s;f>>s;req(s.size()==62,"row");for(int i=0;i<62;i++)r[i]=s[i]=='1';}
    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        blank=b;
        Meta &a=at(x,y);
        a.floor=rock(x,y+1)||lip(x,y);
        for(auto b:spikes)if(x+4>b.x&&x-4<b.x+b.w&&y==b.y+3)a.poison=true;
        for(int h=0;h<2;h++){
            a.in[h]=rock(x,y,h);
            for(int k:{0,1}){
                int d=k?1:-1;
                for(int u=1;u<=5;u++){
                    if(!a.in[h]&&rock(x+d*u,y,h)){
                        if(u==1)a.can1[k]=true;
                        if(u<=3)a.can3[k]=true;
                        int w=x+5*d;
                    bool covered=k?((w>=146&&w<=155&&y>=201&&y<=221)||(w>=210&&w<=219&&y>=233&&y<=245)):
                             ((w>=157&&w<=166&&y>=201&&y<=221)||(w>=229&&w<=238&&y>=233&&y<=245));
                    if(!covered||u<=3)a.can5[k]=true;
                    }
                    if(!a.in[h]&&rock(x,y-1,h)&&!a.nudge[h][k]&&!rock(x+d*u,y-1,h))a.nudge[h][k]=d*u;
                }
                int j=x;
                while(!rock(j+d,y,h)&&j+d>=4&&j+d<=W-4)j+=d;
                a.edge[h][k]=j;
                // Horizontal corner: only first adjacent legal height in an axis direction.
                if(!a.in[h]&&j==x)for(int i=1;i<=4&&!a.side[h][k];i++){
                    for(int v:{1,-1}){
                        if(!rock(x+d,y+v*i,h)&&rock(x+d,y+v*(i-1),h)){
                            a.side[h][k]=v*i;
                            break;
                        }
                    }
                }
                if(!a.in[h]&&a.floor){
                    for(int i=1;i<=4;i++)if(!rock(x+i*d,y+1)&&!lip(x+i*d,y)){a.drop[k]=i;break;}
                }
            }
        }
        for(int i=1;i<=3;i++)if(!a.snap&&(rock(x,y+i)||lip(x,y+i-1)))a.snap=1;
    }
}
void print(K id,Sky a){
    cout<<X(id)<<' '<<Y(id)<<' '<<phase(id)<<' '<<int(a.charged)<<' '
        <<int(a.clk)<<' '<<a.r<<' '<<a.l<<' '<<a.u<<' '<<a.d<<' '
        <<a.wr[0]<<' '<<a.wl[0]<<' '<<int(a.grace)<<' '<<int(a.attack)<<' '
        <<a.ax<<' '<<a.ay<<' '<<int(a.mark)<<' '<<int(a.jump)<<' '<<int(a.half);
}

Tank *src,*dst,firstTab,lastTab;
unsigned parent;int victory=-1;K finalKey;Sky finalA;
bool history=false;
vector<vector<uint64_t>> story;
int gauge[10];
void terminal(){hit(~0u);}
void early(int x,int y,int q,Sky a){
    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}

void census(int key,int x){gauge[key]=max(gauge[key],x);}
void settle(int x,int y,int q,Sky a){
    if(x>=405){early(x,y,q,a);return;}
    if(y>311)return;
    req(y>=6,"vertical margin");
    int g=1392-y;
    if(x<52){
        census(8,g-1000);
        // through Transient: any west transit actually leading away is irrelevant here.
        if(g<=1210||g>=1296)return;
        if((a.leg&&!at(x,y).in[1]&&at(52,y).in[1])||(a.i1&&!at(x,y).in[0]&&at(52,y).in[0])){
            req(x<=44,"bypass");
            // keep visible as a separate initial cost.

            census(9,g-1000);
        }
        if(at(x,y).in[1])a.leg=0;
        if(at(x,y).in[0])return;
        x=52;a.freeX();if(q!=F)a.vx(0);
    }
    Meta &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}    // downward spike
    if(x>=149&&x<=163&&y>=219&&y<230){
        if(a.d<=0){a.leg=0;if(y<225)a.i1=0;}
        else if(!a.i1||y<225)a.u=cl(a.u,0);
        if(!a.i1&&!a.leg)return;
    }
    // (2109,-1192), (2120,-1192), (2173,-1160), (2192,-1160)
    if((x>=146&&x<=155&&y>=203&&y<=221)||(x>=210&&x<=219&&y>=235&&y<=245)){
        if(a.l<=0)return;
        a.r=cl(a.r,0);
    }
    if((x>=157&&x<=166&&y>=203&&y<=221)||(x>=229&&x<=238&&y>=235&&y<=245)){
        if(a.r<=0)return;
        a.l=cl(a.l,0);
    }
    K key=address(x,y,q,a,0);
    bool test=q==C||(q==N&&(a.kick&128));
    bool hx=(x>132&&x<172&&g==1152)||(test&&(x==132||x==172)&&g>=1126&&g<=1152);
    bool vx=(x>252&&x<300&&g==1160)||(test&&(x==252||x==300)&&g>=1134&&g<=1160);
    bool bc=x>=252&&g>=1243;
    bool ac=(x>=204&&x<=212&&g>=1307&&g<=1311);
    if(hx)census(0,x);
    if(vx)census(1,x);
    if(ac)census(2,g-1000);
    if(bc)census(3,g-1000);
    if(x>=149)census(4,g-1000);
    if(g>=1211)census(5,x);
    if(g>=1211)census(6,int(max(a.r,a.wr[0])));
    census(7,g-1000);
    if(vx){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }
    if(!permitted(x,y,q,a))return;
    if(x>=365)return;

    trans[2]++;
    dst->put(key,a,parent);
}
// Maximal integer step from each one-sided interval, credits already enclose 1/2.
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

int down(int v){return v>=0?v/Q:-((-v+Q-1)/Q);}
void land(int x,int f,int q,Sky p,int n,int h){
    auto &a=at(x,f);
    Sky s=p;
    s.choose(h);
    s.zeroY();
    if(n>0){
        // The next pixel was blocked. Only the first opening per sign is eligible.
        for(int k:{0,1})if(int d=a.nudge[h][k]){
            if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;
            if(s.u<=0|| (abs(d)==5&&(s.r<-1||s.l<-1)))continue;
            if((k?s.r:s.l)<-1)continue;
            emit(x+d,f-1,q,s);
        }
        s.attack=s.extra=s.i2=0;
        if(q==U)q=T;
        if(q==B)q=L;
    }else{
        if(dash(q)&&q!=F){
            for(int k:{0,1})if(a.drop[k]){
                if((k?s.r:s.l)<-1)continue;
                Sky m=s;m.freeX();
                for(int j=1;j<=a.drop[k];j++){
                    int z=x+(k?j:-j);
                    if(at(z,f).in[h])break;
                    if(!at(z,f+1).in[h]&&!lip(z,f))emit(z,f+1,q,m);
                    else emit(z,f,q,m);
                }
            }
        }
        if(s.mark){
            s.r=mul(s.r);s.l=mul(s.l);s.mark=0;s.shortOnly();
            if(q==S)q=R;
        }
        s.attack=s.extra=s.i2=0;
    }
    s.vy(0);
    emit(x,f,q,s);
}
void vertical(int x,int f,int q,Sky a){
    if(x==6){dst->put(address(x,f,q,a,0),a,parent);return;}
    use(a);
    int up=a.ay+a.u+1,dn=a.by+a.d+1;
    int lo=-down(dn),hi=down(up);
    if(a.d<=0)lo=max(lo,0);
    if(a.u<=0)hi=min(hi,0);
    int z0=f,z1=f;
    int small=!a.i1;
    while(f-z0<hi&&!at(x,z0-1).in[small])z0--;
    while(f-z1>lo&&!at(x,z1+1).in[small]&&!lip(x,z1))z1++;
    for(int n=max(lo,f-z1);n<=min(hi,f-z0);n++){
        Sky w=a;
        w.ay=cl(up-Q*n,Q);w.by=cl(dn+Q*n,Q);
        w.u=cl(w.u,Q*(n+1)+1);w.d=cl(w.d,Q*(1-n)+1);
        w.u=cl(w.u,Q*n+a.by+1);w.d=cl(w.d,-Q*n+a.ay+1);
        if(n<0)w.u=cl(w.u,0);
        if((n<0&&a.d<0)||(n>0&&a.u<0))continue;
        if(n>0)w.d=cl(w.d,0);
        emit(x,f-n,q,w);
    }
    for(int h=small;h<=int(a.leg);h++){
        if(hi>0){
            int i=f;
            while(f-i<hi&&!at(x,i-1).in[h])i--;
            if(f-i<hi)land(x,i,q,a,1,h);
        }
        if(lo<0){
            int i=f;
            while(f-i>lo&&!at(x,i+1).in[h]&&!lip(x,i))i++;
            if(f-i>lo)land(x,i,q,a,-1,h);
        }
    }
}
void swept(int x,int y,int q,Sky a){
    trans[1]++;
    if(x>=405){early(x,y,q,a);return;}
    req(x>=10,"west sweep");
    lastTab.put(address(x,y,q,a,2),a,parent);
}
void side(int x,int y,int q,int s,Sky a){
    a.zeroX();auto&t=at(x,y);
    // A real obstruction can make the returned deposit; exact free steps cannot.
    if(a.leg&&!t.in[1]&&rock(x+s,y,1)&&!rock(x+s,y)&&dash(q)&&a.ground){
        Sky w=a;w.shortOnly();swept(x,y,q,w);
    }
    if(dash(q)&&q!=F&&a.u>=0&&a.d>=0){
        for(int h=0;h<=1;h++)if(a.allows(h)&&!t.in[h]&&rock(x+s,y,h)){
            for(int v:{1,-1})for(int j=1;j<=4;j++){
                int b=y+j*v;
                if(rock(x+s,b,h)||!rock(x+s,b-v,h))continue;
                int i=y;
                while(i!=b&&!at(x,i+v).in[h]&&!(v>0&&lip(x,i)))i+=v;
                Sky w=a;w.zap();w.vy(0);w.choose(h);
                if(i!=b)w.zeroY();
                int xp=at(x+s,i).in[h]?x:x+s;
                swept(xp,i,q,w);
            }
        }
    }
    a.save(s);a.vx(0);a.attack=a.extra=a.i2=0;
    swept(x,y,q,a);
}
void horizontal(int x,int y,int q,Sky a){
    if(x==6){lastTab.put(address(x,y,q,a,2),a,parent);return;}
    use(a);
    auto& p=at(x,y);
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    if(a.l<=0)lo=max(lo,0);
    if(a.r<=0)hi=min(hi,0);
    int h0=!a.i1;
    req(x+lo>=9||p.edge[h0][0]>=9,"west frame");
    if(x+hi>=405&&p.edge[h0][1]>=405)early(405,y,q,a);
    for(int j=max(x+lo,p.edge[h0][0]);j<=min({404,x+hi,p.edge[h0][1]});j++){
        int d=j-x;
        Sky b=a;
        if(j<p.edge[1][0]||j>p.edge[1][1])b.leg=0;
        b.ax=cl(pos-d*Q,Q);b.bx=cl(neg+d*Q,Q);
        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        b.r=cap(cl(b.r,(Q*d+a.bx+5)/10));b.l=cap(cl(b.l,(-Q*d+a.ax+5)/10));
        if(d<0)b.r=cl(b.r,0);
        if(d>0)b.l=cl(b.l,0);
        // Free move, exact sign nonzero even if the interval end
        // rounds to zero. Do not offer opposite big loans for use.
        if((mode&8192)&&d&&!a.refund){
            b.drop(d<0?1:-1);
        }else if((mode&64)&&d&&day>500&&(levelId!=2||j<104||j>136)){
            auto ww=d<0?b.wr:b.wl;
            for(int k=0;k<4;k++)ww[k]=cl(ww[k],abs(d)>6?0:170*XS);
        }
        swept(j,y,q,b);
    }
    for(int k:{0,1}){
        for(int h=h0;h<=int(a.leg);h++){
            int b=p.edge[h][k];
            if(h&&a.i1&&b==p.edge[0][k])continue;
            if(k?b>=x+hi:b<=x+lo)continue;
            req(b>=10,"west collision");
            if(b>=405){early(405,y,q,a);continue;}
            Sky v=a;
            if(day>500&&abs(b-x)>6)v.drop(k?-1:1);
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
bool graceNow;
void pose(int x,int f,int q,Sky a){
    if(min(f,zone)>EV+1+4*(stopAt-day+1)||at(x,f).in[0])return;
    if(at(x,f).in[1])a.leg=0;
    else if(a.d>0&&!a.ground){
        a.leg=1;
        if(a.u<0&&!graceNow)a.tall();
    }
    if(!a.i1&&!a.leg)return;
    firstTab.put(address(x,f,q,a,1),a,parent);
}
void settleSnap(int x,int f,int q,Sky a){
    if(x>=405){early(x,f,q,a);return;}
    trans[0]++;
    pose(x,f,q,a);
    if((q==F||a.extra||q==R)&&!a.ground&&at(x,f).snap){
        for(int h=0;h<=int(!at(x,f).in[1]);h++)if(a.allows(h)){
            int y=f;
            while(y<f+3&&!at(x,y+1).in[h]&&!lip(x,y))y++;
            Sky b=a;b.choose(h);
            if(y!=f+3)b.zeroY();
            pose(x,y,q,b);
        }
    }
}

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
            if(rise&&rock(x,f-1,h)){
                s.zeroY();settleSnap(x,f,q,s);
            }else settleSnap(x,f-rise,q,s);
        }
    }
}

// Unknown directional input is an interval; chronology and surface predicates
// are applied before joining alternatives.
int friction(int v,bool floor){
    return floor?xslope[HI+v].floor:xslope[HI+v].air;
}
void after(int x,int y,Sky p,int i,bool fromGrip=false){
    p.attack=p.extra=p.i2=p.grace=0;p.refund=fromGrip?12:0;p.nojump();
    if(i==0){p.jump=11;p.vy(105*YS);}
    if(i==1){p.half=11;p.vy(3150);p.tall();}
    if(i==2){p.high=14;p.vy(160*YS);p.tall();}
    prepare(x,y,N,p);
}
void airborne(int x,int y,Sky p){
    // This room has no wind, water, or vertical LiftBoost.
    Sky b=p;b.nojump();
    if(!b.ground){
        // Approach, including weak gravity on a held apex and optional wall slide.
        const auto&m=at(x,y);
        const int v=m.can1[0]||m.can1[1]?20:160;
        b.u=max(min(-v*YS+1,int(p.u)+901),int(p.u)-899);
        if(p.u>=-2401&&p.d>=-2401)b.u=max(int(b.u),min(2401,int(p.u))-449);
        b.d=min(240*YS,int(p.d)+901);
    }
    if(p.jump||p.high||p.half||(p.kick&127)){
        for(int n:{105*YS,160*YS,3150,120*YS}){
            int count=n==105*YS?p.jump:n==160*YS?p.high:n==3150?p.half:(p.kick&127);
            if(!count)continue;
            Sky c=b;c.u=max(int(b.u),n);c.d=min(int(b.d),-n);
            (n==105*YS?c.jump:n==160*YS?c.high:n==3150?c.half:c.kick)=count-1;
            c.kick|=p.kick&128;
            prepare(x,y,N,c);
        }
    }
    prepare(x,y,N,b);
}
void groundedClimb(int x,int y,Sky v){
    Sky s=v;s.vx(0);s.zap();s.ageJump();
    s.u=45*YS+2;s.d=80*YS+1;
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    prepare(x,y,N,s);
    // A hop does not erase a stronger previous vertical lease.
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;
    prepare(x,y,N,s);
}
void normal(int x,int y,Sky a,int q,bool grace){
    auto &cell=at(x,y);
    if(a.charged&&a.clk==12){
        Sky w=a;w.attack=w.i2=0;w.extra=18;w.clk=w.charged=w.refund=w.hop=w.mark=0;
        w.ageJump();w.either();
        w.vy(0);w.zap();prepare(x,y,F,w);
    }
    // Release and climb. If Climb has lost its wall then a no-grab jump
    // can still fire; a full rider cannot accelerate in this chamber.
    if(q==C){
        groundedClimb(x,y,a);
        a.fresh(130*XS);a.zap();a.leg=1;
        after(x,y,a,0,true);
        return;
    }
    if(a.d>=0&&a.leg){
        for(int i=0;i<=2;i++){
            if(rock(x,y-i,1))break;
            for(int k:{0,1}){
                int d=k?1:-1;
                if(!rock(x+d*2,y-i,1))continue;
                int pos=x;while(pos!=x+2*d&&!rock(pos+d,y-i,1))pos+=d;
                if(rock(pos,y-i,1))continue;
                Sky w=a;w.vx(0);w.u=0;w.d=min(48*YS+1,(a.d+4)/5+int(a.d>0));
                w.tall();w.ageJump();w.zap();w.refund=w.hop=0;
                prepare(pos,y-i,C,w);
            }
        }
    }
    Sky b=a;
    b.l=friction(a.l,a.ground);b.r=friction(a.r,a.ground);
    if(a.ground){
        b.i1=1;
        if(!cell.in[1])b.leg=1;
        else if(a.r>=0&&a.l>=0)b.freeX();
    }else if(a.d>=0&&(cell.can1[0]||cell.can1[1])&&!cell.in[1])b.leg=1;
    airborne(x,y,b);
    if(grace){
        Sky z=b;
        z.l=add(b.l,240);z.r=add(b.r,240);
        after(x,y,z,0);
    }
    if(!cell.in[1]&&!a.ground)for(int k:{0,1}){
        int sign=k?-1:1;
        bool acc=a.attack&&cell.can5[k];
        bool shortWall=b.i1&&(rock(x-3*sign,y)||(acc&&rock(x-5*sign,y)));
        if(!b.leg&&!shortWall)continue;
        if(acc){
            Sky z=a;z.vx(sign*170*XS);z.zap();
            after(x,y,z,2);
        }
        if(!cell.can3[k]&&!acc)continue;
        Sky z=b;
        z.vx(sign*130*XS);z.tall();after(x,y,z,0);
        // A neutral CJ creates a possible refund, but consumes no +40.
        z=b;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=z.i2=0;z.nojump();
        z.r=xslope[HI+a.r].quiet;z.l=xslope[HI+a.l].quiet;
        z.vy(105*YS);z.jump=11;
        prepare(x,y,N,z);
        z=b;z.i1=shortWall;
        if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
        else {z.l=add(z.l,240);z.r=add(z.r,-240);}
        after(x,y,z,0);
    }
    if(a.ground&&cell.in[1]&&a.r>=0&&a.l>=0){
        for(int d:{-1,1}){
            bool clear=false;
            for(int i=1;i<=4;i++)clear|=!rock(x+i*d,y,1);
            if(clear&&!rock(x+d,y)){
                Sky w=a;w.freeX();w.fresh(170*XS);w.either();
                airborne(x+d,y,w);after(x+d,y,w,0);
            }
        }
    }
}
void inDash(int x,int y,Sky a,int q,bool grace){
    auto &t=at(x,y);
    // DashUpdate precedes this tick's coroutine; a request can be
    // cancelled even prior to receiving its first full velocity.
    Sky active=a;
    if(q==F)active.vx(0);
    if(!t.in[1]){
        if((q==F||q==R)&&grace){
            Sky z=active;z.tall();
            for(int s:{1,-1}){
                if(active.leg){z.vx(s*260*XS);after(x,y,z,0);}
                if(active.i1){z.vx(s*325*XS);after(x,y,z,1);}
            }
        }
        for(int k:{0,1}){
            if(a.ground&&(q==F||q==R))break;
            int sign=k?-1:1;
            if(belted(q)){
                if(t.can5[k]&&(active.leg||rock(x-sign*5,y))){
                    Sky z=a;z.zap();z.vx(sign*170*XS);
                    after(x,y,z,2);
                }
                continue;
            }
            bool shortWall=active.i1&&rock(x-sign*3,y);
            if(!t.can3[k]||(!active.leg&&!shortWall))continue;
            Sky z=active;z.tall();z.vx(sign*130*XS);
            after(x,y,z,0);
            z=active;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=z.i2=0;z.nojump();
            z.vy(105*YS);z.jump=11;
            prepare(x,y,N,z);
            z=active;z.i1=shortWall;
            if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
            else {z.l=add(z.l,240);z.r=add(z.r,-240);}
            after(x,y,z,0);
        }
    }
    a.ageJump();
    if(q==F){
        // Direction is freely selectable. No holdable or dream actions.
        Sky z=a;z.vx(0);z.vy(240*YS);z.attack=17;z.extra=0;
        prepare(x,y,U,z);
        z.vy(-240*YS);z.attack=0;z.i2=17;prepare(x,y,D,z);
        for(int sign:{1,-1}){
            int mx=sign>0?a.r:a.l;
            int lowSK=max(0,-int(sign>0?a.l:a.r));
            auto speed=[&](Sky& h,int upper,int lower){
                if(sign>0){h.r=upper;h.l=-max(lower,lower==1221?-mul(-lowSK):lowSK);}
                else {h.l=upper;h.r=-max(lower,lower==1221?-mul(-lowSK):lowSK);}
            };
            Sky v=a;v.extra=v.attack=0;v.i2=17;
            speed(v,max(1019,mx),1018);
            v.u=10183;v.d=-10182;prepare(x,y,B,v);
            v.u=-10182;v.d=10183;v.mark=1;
            if(!v.ground)prepare(x,y,S,v);
            v.vy(0);v.mark=v.i2=0;v.extra=17;
            if(v.ground){
                speed(v,mul(max(1019,mx)),1221);
                Sky g=v;g.shortOnly();prepare(x,y,R,g);
            }
            speed(v,max(1440,mx),1440);
            prepare(x,y,R,v);
        }
        return;
    }
    if(a.clk<11){
        prepare(x,y,q,a);
        return;
    }
    if(belted(q)){a.vx(0);a.vy(120*YS);}
    if(q==B||q==L){
        a.r=679;a.l=-678;a.u=5092;a.d=-5091;
        prepare(x,y,N,a);swap(a.r,a.l);
    }
    if(q==R){
        a.vx(160*XS);a.vy(0);prepare(x,y,N,a);a.vx(-160*XS);
    }
    prepare(x,y,N,a);
}
uint8_t dec(int n){return n?uint8_t(n-1):0;}
void purchase();
void bank(int x,int y,int q,Sky b){
    if(x==6){
        if(day<32)firstTab.put(address(6,160,N,b,1),b,parent);
        purchase();return;
    }
    use(b);
    auto &t=at(x,y);
    b.kick&=127;
    if(q==N&&b.d>=0&&(t.can1[0]||t.can1[1]))b.kick|=128;
    if(b.refund)b.reverse(130*XS);
    b.refund=dec(b.refund);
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
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);b.i2=dec(b.i2);
    for(int gr=0;gr<=1;gr++){
        Sky a=b;
        if(gr){
            if(!t.floor||a.d<0||t.poison)continue;
            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;
            if(!t.poison&&b.clk>=7)a.charged=1;
        }else{
            if(t.floor&&a.u<=0)continue;
            a.ground=0;a.grace=dec(b.grace);
        }
        bool grace=gr||b.grace;graceNow=grace;
        if(dash(q)){
            // DashUpdate aligns BEFORE checking super/wall taps or changing angle.
            int py=boardAt(x,y);
            if((q==F||q==R)&&y>py&&y<=py+6){
                inDash(x,py,a,q,grace);
            }else inDash(x,y,a,q,grace);
        }else normal(x,y,a,q,grace);
    }
}

void drive(){
    fill(begin(gauge),end(gauge),0);
    firstTab.wipe();lastTab.wipe();dst->wipe();
    openDay(*src);
    for(unsigned i=0;i<src->z.size();i++){
        cutDay(0);
        auto &z=src->z[i];K k=z.id;
        parent=i;inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);
    }
    cutDay(0);
    for(auto &z:firstTab.z){
        cutDay(1);
        K k=z.id;parent=z.prev;inlet=k>>63;
        horizontal(X(k),Y(k),phase(k),z.a);
    }
    cutDay(1);
    for(auto &z:lastTab.z){
        cutDay(2);
        K k=z.id;parent=z.prev;inlet=k>>63;
        vertical(X(k),Y(k),phase(k),z.a);
    }
    cutDay(2);
    if(recordArcs)for(auto &z:here->edge)z.seal();
}
void record(){
    vector<uint64_t> h;h.reserve(src->z.size());
    for(auto &z:src->z)h.push_back(((K)z.prev<<32)|(z.id&0xffffffff));
    story.push_back(move(h));
}
void goal(){
    cout<<"Goal "<<day<<" ";print(finalKey,finalA);cout<<endl;
    if(!history)return;
    unsigned j=victory;
    for(int k=day-1;k>=0;k--){
        uint64_t i=story[k].at(j);
        cout<<"s "<<k<<' '<<X(i)<<' '<<Y(i)<<' '<<phase(i)<<' '<<(i>>21&1)<<' '<<(i>>22&15)<<' '<<(i>>26&63)<<'\n';
        j=i>>32;
    }
}

constexpr char entryType='P';
void launch(){
    Sky u{};u.either();src->put(address(6,160,N,u,0),u,0);
}
struct Receipt{int date,xx,h,q;Sky a;};
static_assert(sizeof(Receipt)==64);
vector<Receipt> dataQ[160];
unsigned countQ=0;
void loadQ(string path){
    ifstream file(path+".arm",ios::binary);req(file.good(),"missing");
    constexpr int before[][5]={
    {105,1128,1135,2012,510},
    {105,1128,1135,2014,620},
    {106,1128,1135,2015,650},
    {109,1128,1135,2016,705},
    {105,1136,1169,2013,465},
    {107,1136,1169,2014,512},
    {105,1170,1189,2013,415},
    {107,1190,1199,2012,375},
    {109,1200,1210,2012,325},
    {109,1170,1199,2013,438},
    {106,1136,1141,2013,509},
    {106,1188,1195,2012,371},
    {110,1128,1137,2020,917},
    {110,1138,1157,2017,766},
    {110,1158,1187,2015,626},
    {110,1188,1197,2014,600},
    {110,1198,1207,2012,433},
    {110,1208,1210,2012,365},
    {111,1128,1137,2020,961},
    {111,1138,1157,2017,773},
    {111,1158,1187,2015,630},
    {111,1188,1197,2014,600},
    {111,1198,1207,2012,433},
    {111,1208,1210,2012,365},
    {113,1128,1137,2022,1046},
    {113,1138,1157,2018,822},
    {113,1158,1187,2015,634},
    {113,1188,1197,2014,600},
    {113,1198,1207,2012,433},
    {113,1208,1210,2012,365},
    {115,1128,1137,2023,1120},
    {115,1138,1157,2019,878},
    {115,1158,1187,2016,677},
    {115,1188,1197,2014,600},
    {115,1198,1207,2012,456},
    {115,1208,1210,2012,365},
    {137,1128,1210,2023,1132},
    {119,1128,1137,2023,1124},
    {119,1138,1157,2023,1084},
    {119,1158,1167,2020,936},
    {119,1168,1177,2019,878},
    {119,1178,1187,2018,791},
    {119,1188,1197,2015,658},
    {119,1198,1207,2014,567},
    {119,1208,1210,2013,501}};
    Receipt z{};
    while(file.read((char*)&z,sizeof(z))){
        const int h=z.h,xx=z.xx,q=z.q;
        req(z.date>0&&z.date<179&&h>=1128&&h<=1210&&xx>=2012&&xx<=2035&&q>=0&&q<=L,"field");
        req(!z.a.wr[0],"audit");if(z.date>=137)continue;
        req(q==N||q==B||q==R||q==S||q==D,"mode");
        const Sky a=z.a;
        int16_t keep[200];fill(begin(keep),end(keep),-1);
        for(auto &offer:before){
            if(h<offer[1]||h>offer[2]||xx>offer[3])continue;
            int t=max(offer[0],z.date);
            int m=min(offer[4]*XS,int(a.r)+XS);
            keep[t]=max<int>(keep[t],m);
        }
        int already=-1;
        for(int t=max(105,z.date);t<min(179,137);++t)if(keep[t]>already){
            Receipt p=z;p.date=t;
            Sky &b=p.a;
            b.r=keep[t];b.l=min(0,int(b.l)+XS);
            if(b.r+b.l<0)continue;
            already=keep[t];
            b.zap();b.zeroX();b.zeroY();b.grace=b.ground=b.kick=0;
            b.charged=1;b.hop=1;b.either();if(h>1205)b.shortOnly();
            req(!b.high,"no supers");
            int rise=q==N?120:q==B?170:0;
            b.u=cl(int(b.u)+YS,rise*YS);
            b.d=cl(int(b.d)+YS,240*YS);
            if(q==B)b.d=cl(b.d,-169*YS);
            if(q==S)b.u=cl(b.u,-169*YS);
            if(b.u+b.d<0)continue;
            if(0>=1){
                b.attack=b.extra=b.i2=18;b.jump=b.half=11;b.refund=12;
                if(q==N)b.clk=12;
            }
            if(t<=120){
                p.date=max(t,115);
                for(int low=max(0,-int(b.l));low<=int(b.r);low+=288){
                    auto sub=p;
                    sub.a.l=-low;sub.a.r=min(int(b.r),low+288);
                    dataQ[p.date-104].push_back(sub);
                    ++countQ;
                }
            }
        }
    }
    req(file.eof()&&!file.gcount()&&countQ>0,"length");
}
void purchase(){
    for(const auto &p:dataQ[day]){
        blank=false;
        const int x=p.xx-1960,y=1392-p.h;
        req(!rock(x,y),"arrival");
        req(p.date==int(day)+104,"payment date");
        bank(x,y,p.q,p.a);
    }

}
#ifndef PROFILE
int main(int argc,char **argv){
    req(argc>=4,"arg");ifstream f(argv[1]);make_board(f);
    stopAt=atoi(argv[2]);mode=atoi(argv[3]);history=argc>4&&atoi(argv[4]);
    req(stopAt>1&&stopAt<=200,"time");
    loadQ(argv[1]);
    Tank u,v;src=&u;dst=&v;launch();
    if(argc>5&&string(argv[5])!="-"){
        storeLens.open(argv[5],ios::binary);
        recordArcs=true;dag.resize(stopAt+1);
        req(!history&&storeLens.good(),"create lens");
    }
    if(argc>6&&string(argv[6])!="-"){
        readLens.open(argv[6],ios::binary);req(readLens.good(),"input lens");
        liveMask.resize(floorSize);
    }
    for(day=1;day<=stopAt;day++){
        if(history)record();
        drive();
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size()<<' ';
        for(auto j:gauge)cout<<j<<' ';
        for(auto j:trans)cout<<j<<' ';
        cout<<endl;
        if(victory>=0){goal();if(!recordArcs)return 0;victory=-1;}
        if(dst->z.empty()&&!recordArcs)break;
        swap(src,dst);
    }
    if(recordArcs)finishArcs(src->z.size());
    else cout<<"excluded "<<stopAt<<endl;
}
#endif
~~~~~~

<a id="src-wakepath-py"></a>
## wakepath.py

[回到本节](README.md)

~~~~~~python
"""Counterexample sketches ONLY. A row represents a box with many possible
parents; the debug parent index does not certify that the box is reachable."""
from strake import *
def storySK(s):
    c=chan.inject
    s=c(s,'void record(){',r'''using ShSK=array<int16_t,26>;
vector<vector<ShSK>> storySK;
void record(){
    auto& row=storySK.emplace_back();
    row.reserve(src->z.size());
    for(auto &z:src->z){
        const Sky&a=z.a;K k=z.id;
        row.push_back({int16_t(X(k)),int16_t(Y(k)),int16_t(phase(k)),a.clk,a.charged,a.grace,a.mark,a.jump,a.half,a.high,a.attack,a.refund,a.hop,a.leg,a.i1,int16_t(k>>63),a.r,a.l,a.u,a.d,a.ax,a.bx,a.ay,a.by,a.wr[0],a.wr[3]});
    }''')
    return c(s,'        j=i>>32;',r'''        cout<<"v "<<k;for(auto u:storySK[k][j])cout<<" "<<u;cout<<endl;
        j=i>>32;''')
def pathSK(k,tag=None,fn=bulkSK,timeout=475,filter=None):
    cfg=read(STT/(k+'.json'))['cfg']
    n,m,s,g,raw,mask,ask=fn(cfg,False)
    s=storySK(s)
    if filter:s=filter(s)
    with tempfile.TemporaryDirectory(dir=STT)as root:
        d=Path(root);f=d/'ground';f.write_bytes(g.encode())
        if raw:(d/'ground.origin').write_bytes(raw)
        if ask:(d/'ground.ask').write_bytes(ask)
        if mask:(d/'prior').write_bytes(mask)
        if cfg[-1]&64:(d/'init').write_bytes(lensSK(cfg[2],cfg[0])[cfg[0]])
        b=chan.hall.compile(d,s)
        r=wsl('/usr/bin/prlimit','--as=8400000000','--',b,f,str(n),str(m),'1','-','-',d/'prior' if mask else '-',d/'init',timeout=timeout)
        t=STT/((tag or k)+'.path')
        depositH(t,r.encode(),True)
        print(k,next((x for x in r.splitlines()if x.startswith(('Goal ','excluded'))),'-'))
def historySK(k,z=66):
    for r in reversed((STT/(k+'.path')).read_text().splitlines()):
        if r.startswith('v '):
            i,x,y,q,clk,d,g,m,j,b,h,a,r,p,t,l,u,R,L,U,D,ax,bx,ay,by,wr,w3=map(int,r.split()[1:])
            print('%d %d %d %s%2d%s%s%s%s %.1f..%.1f %.1f..%.1f x%d/%d y%d/%d j%d/%d^%d p%d/%d w%d/%d'%(
                i+z,1600+x,1248-y,'NCFUBRSDTL'[q],clk,'*'if d else'-','c'if u else'-',str(g)if g else'-','+'if m else'-',
                -L/6,R/6,-D/60,U/60,ax//36,bx//36,ay//36,by//36,j,b,h,p,r,wr//6,w3//6))
if __name__=='__main__':
    for k in sys.argv[1:]:pathSK(k)
~~~~~~

<a id="src-ward-py"></a>
## ward.py

[回到本节](README.md)

~~~~~~python
"""Single disjunction of door orders for the unaccelerated part.
A clean emission may need multiple price profiles, but is delivered once.
Two valid crops, [111,114] and [115,120], are deliberately separated."""
from reach import *
import ivy
AWAKE=('A_67_111_118_167_1_96_1','B_67_111_117_151_1_84_1',
       'H_67_111_114_127_48_3','H_67_115_121_127_48_3',
       'V_67_111_113_138_60_1','V_67_114_121_138_60_1')
def specsSK(waiver):
    # A<=166 B<=150 H<=127-waiver V<=137
    return {name:waiver if name[0]=='H'else 1 for name in AWAKE}
def paperSK(buy,lo,hi):
    bills=[]
    for name,discount in buy.items():
        t=tuple(map(int,name.split('_')[2:4]))
        low=max(lo,t[0]);high=min(hi,t[1])
        if low<=high:bills.append((name,low,high,discount))
    return postF(bills,STT)
def wardTerms(buy,lo,hi):
    def wire(s,_):
        orders=paperSK(buy,lo,hi)
        r=matchF(s,len(orders),0,105)
        # Guard the discarded early days *after* appointment, never during
        # motion: a rejected top side transition is not an early day exit.
        r=chan.inject(r,'    if(!Future::owes(u,h,q,a,t))return;',f'''    if(t<{lo}||t>{hi})return;
    if(!Future::owes(u,h,q,a,t))return;''')
        return r,orders.tobytes()
    return wire
def wardSK(cfg,ck,fn=loadSK):
    z,n,prev,step,rate,style,branch,claim,end,supplier,bits=cfg
    if not claim.startswith('w.'):return fn(cfg,ck)
    _,lo,hi,bill=claim.split('.')
    lo,hi,bill=map(int,(lo,hi,bill))
    need(z and n==hi==end and 111<=lo<=hi<=120 and 0<=bill<=7,'appointment')
    k=list(cfg);k[7]='ta'
    return fn(tuple(k),ck,wardTerms(specsSK(bill),lo,hi))
if __name__=='__main__':
    for a in sys.argv[1:]:sendSK(*parsePP(a),fn=wardSK)
~~~~~~

<a id="src-warp-py"></a>
## warp.py

[回到本节](README.md)

~~~~~~python
"""Information audit for K→D: clock discontinuity and wall-return alias.
Bits 1024+ affect only non-mandatory partitions, not control eligibility."""
from skive import *
def lockSK(s,mask):
    c=chan.inject
    opts=''
    if mask&1024:
        opts+=r'''    if(x>=52 && x<=165 && y>=156){
        key=(key&~(K(15)<<38))|(K(a.clk)<<38);
    }
'''
    if mask&2048:
        opts+=r'''    if(x>=58 && x<=150 && y>=176 && y<=226 && channel>550){
        // Preserve charge, grace, F0, mark, grip status, day, mark, kick flag.
        K h=a.leg+2*a.i1;
        h=3*h+(a.r<0)+2*(a.l<0);
        h=5*h+(a.wr[3]?4:a.wr[2]?3:a.wr[1]?2:a.wr[0]?1:0);
        h=5*h+(a.d>0)+2*(a.u>0);
        h=12*h+max(a.half,a.jump);
        h=2*h+bool(a.half);
        h=6*h+a.ay/601;
        h=3*h+a.ax/1201;
        h=112*h+min(111,max(0,channel-530)/56);
        h=22*h+clamp((a.d+7000)/731,0,21);
        h*=0x9e3779b97f4a7c15ULL;
        key=(key&(((K(1)<<30)-1)|(~K(0)<<56)))|((h>>42)<<30)|((h&15)<<52);
        key=(key&~(K(15)<<38))|(K(a.clk)<<38);
    }
'''
    if mask&4096:
        opts+=r'''    if(x>=100 && x<=189 && y<=198 && y>=118 && a.u>5200){
        K h=a.leg+2*a.i1;
        h=4*h+(a.d>=0)+2*(a.u>0);
        h=15*h+a.high;
        h=12*h+max(a.half,a.jump);
        h=5*h+a.ay/721;
        h=3*h+a.ax/1201;
        h=56*h+min(55,max(0,channel-530)/39);
        h=4*h+clamp((a.d+10200)/1350,0,3);
        h*=0x9e3779b97f4a7c15ULL;
        key=(key&(((K(1)<<30)-1)|(~K(0)<<56)))|((h>>38)<<30);
        key=(key&~(K(15)<<38))|(K(a.clk)<<38);
    }
'''
    if mask&8192:
        opts+=r'''    if(x>=92 && x<=159 && y>=160){
        key=(key&~(K(1)<<54))|(K(!!a.half)<<54);
        key=(key&~(K(1)<<55))|(K(!!a.attack)<<55);
    }
'''
    return c(s,'    key|=K(inlet)<<63;',opts+'    key|=K(inlet)<<63;')
def windSK(cfg,ck):
    n,m,s,g,raw,mask,ask=boatSK(cfg,ck)
    return n,m,lockSK(s,cfg[-1]),g,raw,mask,ask
if __name__=='__main__':
    for a in sys.argv[1:]:sendSK(*parsePP(a),fn=windSK)
~~~~~~

<a id="src-yardage-py"></a>
## yardage.py

[回到本节](README.md)

~~~~~~python
from spay import *
from aisle import goSK
broadSK=FunctionType(goSK.__code__,dict(goSK.__globals__,cargo=reelsSK),'broadSK',goSK.__defaults__)
if __name__=='__main__':
    for v in sys.argv[1:]:broadSK(*v.split(':'),fn=sharpAS)
~~~~~~

<a id="src-yaw-py"></a>
## yaw.py

[回到本节](README.md)

~~~~~~python
"""Direction and launch age are more useful than assigning high entropy
to every late impulse. Keep the number of bins bounded near the last floor."""
from vein import *
def slimSK(s,bits):
    t=[]
    if bits&1024:t.append(r'''    if(x>=202&&channel>1310&&y<=132){
        key=(key&~(K(63)<<42))|(K(min(63,1+max(0,channel-1380)/62))<<42);
    }''')
    if bits&2048:t.append(r'''    if(x>=245&&channel>1370&&y<=142){
        key=(key&~(K(63)<<42))|(K(min(63,1+max(0,channel-1620)/135))<<42);
        key=(key&~(K(3)<<38))|(K(a.clk/4)<<38);
        key|=K(a.d>0)<<36;
    }''')
    if bits&4096:t.append(r'''    if(x>=173&&x<=296&&channel>=1110&&y<=152){
        key|=K(a.clk)<<38;
        key|=K(bool(a.half))<<53;
        key|=K(a.d>0)<<34;
        key|=K(min(31,max(0,channel-1130)/99))<<43;
    }''')
    if bits&8192:t.append(r'''    if(x>=160&&channel>1200&&y<=140){
        key|=K(bool(a.wr[0]))<<34;
        key|=K(a.u>0)<<36;
        key|=K(a.ay/1801)<<55;
    }''')
    return chan.inject(s,'    key|=K(inlet)<<63;', '\n'.join(t)+'\n    key|=K(inlet)<<63;')
def yawSK(cfg,ck):
    n,m,s,g,raw,mask,ask=veinSK(cfg,ck)
    if cfg[-1]&~1023:s=slimSK(s,cfg[-1])
    return n,m,s,g,raw,mask,ask
if __name__=='__main__':
    for z in sys.argv[1:]:sendSK(*parsePP(z),fn=yawSK)
~~~~~~
