# knot9 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Knot.lean](Knot.lean)

- [cutbill.py](#src-cutbill-py)
- [Fees.lean](#src-fees-lean)
- [knot.py](#src-knot-py)
- [verify_knot.py](#src-verify-knot-py)
- [words.py](#src-words-py)

<a id="src-cutbill-py"></a>
## cutbill.py

[回到本节](README.md)

~~~~~~python
"""Conditional tariff, not actual play. The first seven classes are
E-first, the other seven W-first. Each class is a separate universal bound."""
from knot import *
def chargesK():
    p=parentK();x=cert('delta12');z=cert('archway10')
    a=cert('harbor9');n=cert('needle12a')
    need(cert('flintlock')['goal']==2886,'range')
    # 1. Universal prefixes. Do NOT use the reduced WSR entries if W is first.
    need(a['lower']==[203,203,232,228,255,232]and z['rates']==[170,144],'rates')
    last=min(40+min(z['rates'][0],z['rates'][1]+26),80+178,3*37+102)
    need(z['schedule']['through']==[u+last for u in a['lower']],'six prices')
    forks=p['bill']['segment']
    need(min(a['lower'])==forks[0] and cert('hem')['bill']['prices'][-1]==174 and x['first']==[376,458],'prefix')
    first=[min(z['schedule']['through']),forks[1]+121+174]
    early=[forks[0]+min(2*37+23+32+80,5*37),163+min(135,121+185)]
    need(x['early']==[362,298]and early==[388,298],'early first Z')
    second=[v+3*37+102 for v in early]
    need(x['second']==[575,511]and second==[601,511] and first==[413,458],'via Z')
    need(cert('isthmus')['bill']['upper']==2887 and cert('returngate')['bill']['wide']==102 and
         cert('ridge')['bill']['throughEnd']==225,'inexact tail')
    # 2. First ordinary 11:E → 12. First 12 → D condition: no F through
    # arrival in 12, no Z afterwards. Once 12 has been visited, later Z is
    # priced from it via the wide (not the ordinary) tail.
    need(n['loops']['cost']==297 and cert('vernier11')['rewind']==[139,166,142],'upper first visits')
    chamber=40+min(139,166,142)
    final=297+47
    need([chamber,297,47]==[v[2]for v in p['official'][-3:]],'same bill')
    return dict(first=first,early=early,second=second,chamber=chamber,finish=final,crystal=last)

def feeK(h,flight=278,e=0,m=0):
    # e, m are counterfactual prices, not assertions.
    a,b=h['first'];w=h['second']
    ask=h['chamber']+h['finish']+m
    afterPay=3*37+102
    # Already into A, possibly for the nth time, B not yet reached.
    viaF=flight+225+18
    # After a visit to Z between first A and first B: it takes at least
    # three cameras from next A to D. If Z is visited again after B, price
    # the later visit separately. Do not assume first-ever A again.
    viaAgain=37+2*37+7*37+18
    clear=37+h['finish']+m
    waiting=min(flight+3*37,viaAgain,clear)
    need(37+2*37+afterPay+225==549,'old second cost')
    # Late: A -> B, then (at least) two doors to Z, then back. If
    # nonintegral, give every room for free and only price the cameras.
    late=h['chamber']+2*37+min(flight+7*37,afterPay+71+2*37+47)
    before=3*37+afterPay+waiting
    revisit=37+afterPay+waiting
    return [[x+ask,x+before,x+late,y+ask,y+revisit,y+late,y+viaF]
           for x,y in zip([a+e,b],w,strict=True)]

def headK():
    p=parentK()
    h=chargesK()
    clock=tapeK()
    d=feeK(h,clock['bill'])
    expected=[[936,1118,1071,1124,1232,1259,1122],[981,1163,1116,1034,1142,1169,1032]]
    need(d==expected and all(i<=j for r,s in zip(p['arms'],d,strict=True)for i,j in zip(r,s,strict=True)),'every alternative')
    # Original weak ledger is reconstructed, not a general tariff for
    # choosing the Z arm. In particular its cheap dates were NOT witnesses.
    lose=[v[:]for v in p['arms']]
    for i in (0,1):
        lose[i][1]=h['first'][i]+549
        lose[i][2]=h['first'][i]+654
    need(lose[0][1]==962 and min(lose[1])==968,'stale and other bottle')
    caps=[]
    for i in range(100):
        prior=[r[:]for r in p['arms']]
        for r in prior:r[0]+=i;r[3]+=i
        fresh=feeK(h,clock['bill'],m=i)
        east=feeK(h,clock['bill'],e=i)
        def amt(w):return min(map(min,w))-936
        caps.append([i,amt(prior),amt(fresh),amt(east)])
    need(all(q==[i,min(i,3),min(i,96),min(i,45)]for i,q in enumerate(caps)),'sensitivity')
    # Counterfactual: what gets shadowed first if we only pay the two
    # most common E prefixes or just one tail gate?
    cases={}
    p12=cert('needle12a')['loops'];c12=collections.Counter(v for w,v,j in p12['doors']if v is not None)
    screen={'E10a':cert('archway10')['schedule']['through'][:],
            'reentry10a':[170+40,80+178,111+102],
            'reentry11':[139,80+28+31,80+86,3*37+31],
            'rebuild12':[p12['straight'],p12['rebuild'],min(c12),9*37]}
    for key,q in screen.items():
        n=len(q)
        heat=[]
        for mask in range(1<<n):
            heat.append(min(t+30*int(mask>>j&1)for j,t in enumerate(q))-min(q))
        cases[key]=[q,heat]
    counts=sorted([[k,j]for k,j in c12.items()])
    need(sum(c12.values())==90 and c12[297]==3 and cases['reentry11'][1][1]==cases['rebuild12'][1][1]==0,'local blockers')
    b=p['bill']
    lows=list(map(min,d));lo,west=[b['first9']+p for p in lows]
    fitted=dict(b,after9=lows,west=west,westMs=west*17,ms=17*lo,lower=lo,gap=b['upper']-lo)
    need(lows==[936,981] and west==2675 and lo==2630 and b['west']==2662,'ordinary unmodified')
    cap=2886-b['first9']
    need(cap==1192,'numeric guard')
    dead=[[i,x]for i,r in enumerate(d)for x,v in enumerate(r)if v>cap]
    raw=ROOT/'fork1/race_resume/result.json';game=read(raw)
    need(sh(raw)==p['recorded'] and game['completed']and game['valid'] and game['recorded_from_start']and
        [game[k]for k in ('slot','map','side','native_ticks_100ns','paid_game_ticks')]==
        [14,'Celeste/1-ForsakenCity','A',490790000,2887],'upper')
    return dict(arms=d,prior=b,bill=fitted,official=p['official'],recorded=p['recorded'],joint=p['joint'],
       gameAdvanced=False,gate=h,timing=clock,before=p['arms'],once=lose,
       outsideClock=dead,sensitivity=caps,limits=cases,quotes=counts,available=cap)
if __name__=='__main__':
    g=choicesK();x=headK()
    print(x['arms'],x['bill'],x['limits']['reentry11'])
~~~~~~

<a id="src-fees-lean"></a>
## Fees.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 1000000
namespace Knot

-- The graph has a zero-price arc to 1, not a free arc to its
-- former position. Bound all finite walks using a potential.
theorem walks (fee pot : Nat → Nat) (n : Nat)
    (ok : ∀ i, i < n → pot i ≤ fee i + pot (i+1)) :
    ∀ f : Nat → Nat, f 0 = 0 →
      (∀ i, i < n → f (i+1) = f i + fee i) →
      pot 0 ≤ f n + pot n := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro f z add
    have a := ih (fun t h => ok t (by omega)) f z (fun t h => add t (by omega))
    have b := ok n (by omega)
    have c := add n (by omega)
    omega

theorem travel (f n : Nat) (cam : f ≥ 37*n) (enough : n≥3) : f≥111 := by omega
theorem timeline (a b c d e f g : Nat)
    (ha : a≥90) (hb : b≥15) (hc : c≥24) (hd : d≥29) (he : e≥90) (hf : f≥29)
    (hg : g≥15) : a+b+c+d+e+f+g-14 ≥ 278 := by omega

theorem east : min (203+210) (min (203+210) (min (232+210)
    (min (228+210) (min (255+210) (232+210))))) = 413 := by decide
theorem west : 163+121+174=458 := by decide
theorem early : 203+185+111+102=601 ∧ 163+135+111+102=511 := by decide
theorem cassette (n : Nat)
    (h : n≥278+111 ∨ n≥37+74+259+18 ∨ n≥37+297+47) :
    n≥381 := by omega
theorem afterFirst (n : Nat)
    (h : n≥278+259 ∨ n≥111+102+71+74+47) :
    179+74+n≥658 := by omega
theorem firstFlight (f tail final : Nat) (a : f≥278) (b : tail≥225)
    (c : final≥18) : f+tail+final≥521 := by omega

-- s early Z suppressed, T ordinary first 11:E. Cases are logical,
-- not statements that any of these lower bounds can be achieved.
def paid (n a b : Nat) : Prop :=
    n≥a+523 ∨ n≥a+705 ∨ n≥a+658 ∨
    n≥b+523 ∨ n≥b+631 ∨ n≥b+658 ∨ n≥b+521
theorem eastern (n a b : Nat)
    (e : a≥413) (z : b≥601) (p : paid n a b) : n≥936 := by
  unfold paid at p
  omega
theorem western (n a b : Nat)
    (e : a≥458) (z : b≥511) (p : paid n a b) : n≥981 := by
  unfold paid at p
  omega
theorem chapter (before after : Nat) (h : before≥1694)
    (f : after≥936 ∨ after≥981) : before+after≥2630 := by omega
theorem margin (before after : Nat) (h : before≥1694) (v : after≥981) :
    before+after≥2675 ∧ 2675*17=45475 := by omega
theorem dead (before rest : Nat) (p : before≥1694) (h : rest>1192) :
    before+rest>2886 := by omega
theorem opportunity (m : Nat) :
    min (936+m) 1032-936=min m 96 ∧ min (936+m) 939-936=min m 3 := by omega
theorem ordinary : 936+257=1193 ∧ 1694+1193=2887 := by decide
~~~~~~

<a id="src-knot-py"></a>
## knot.py

[回到本节](README.md)

~~~~~~python
"""Door labels (E,W are the first east/west forks, A the first 11:E,
B the first 12, D the first end). Resetting the prefix is not a route
through the room graph; free *edges* to 1 are kept."""
import sys
from pathlib import Path
K9=Path(__file__).resolve().parent
sys.path.insert(0,str(K9.parent/'strake6a'))
from strake import ROOT,KB,P,cert,read,sh,keep,need,chan
import json,collections,math,struct
from fractions import Fraction as F
SREF='d81ff017c5a65d44d86f725b93a2f7a7f225aa2429e6da57d6f842e274edba23'
def parentK():
    need(sh(P/'strake6a/certificate.json')==SREF,'origin')
    z=cert('strake6a')
    need(z['bill']['first9']==1694 and z['bill']['segment']==[203,163]and
         z['arms']==[[936,939,1044,1098,1050,1229,1032],[981,1007,1112,1034,986,1165,968]],'14 branches')
    return z
def sourcesK():
    keys='strake6a parapet6a flintlock vernier11 harp11 delta12 terrace12 cleft12 needle12a archway10 harbor9 bubblegate lock12 forkcut spindle hem returngate ridge shuttle10 balcony9 cleft11'.split()
    src={k:sh(P/k/'certificate.json')for k in keys}
    z=parentK()
    for k in keys:
        d=cert(k)
        for t,v in d.get('parents',{}).items():
            if t in src:need(src[t]==v,k+'→'+t)
        if k in ['delta12','archway10','vernier11','needle12a']:
            for t,v in d['files'].items():need(sh(P/k/t)==v,'prior '+t)
    need(z['arms']==cert('vernier11')['arms'],'tail')
    return src
A='11:E';B='12';D='end';E='10a';W='10';Z='11z';G='9'
def graphK():
    a=cert('bubblegate')['cut']['adj']
    return {k:sorted(set(v))if k!=D else []for k,v in a.items()}
def paidK(g,u,t,omit=(),skip=()):
    # Bellman potential certificate on ALL reachable vertices. Costs in
    # camera units (0/1). Cross-check by an explicit shortest word.
    live={u:(0,[u])}
    for _ in range(len(g)):
        for v,(p,path)in list(live.items()):
            for w in g[v]:
                if w in omit or (v,w)in skip:continue
                q=p+(w!='1')
                if w not in live or q<live[w][0]:live[w]=(q,path+[w])
    for v,(p,path) in live.items():
        need(path[0]==u and path[-1]==v and p==sum(w!='1' for w in path[1:]),'path')
        for w in g[v]:
            if w not in omit and (v,w)not in skip:need(w in live and live[w][0]<=p+(w!='1'),'outgoing')
    return dict(src=u,dst=t,value=live[t][0]if t in live else None,
        word=live[t][1]if t in live else [],pot={v:p for v,(p,_)in sorted(live.items())})
def choicesK():
    g=graphK()
    preds=lambda k:sorted(x for x in g if k in g[x])
    sources={k:preds(k)for k in [A,B,'12a','12z',D,Z,E]}
    need([sources[k]for k in [A,B,'12z','12a',D]]==[[E,B,'12z'],[A,'12a','12z'],[B],[B],['12a']],'gates')
    need(sources[Z]==[A,'11:W','12z']and set(sources[E])=={'9b',B,'12a',A},'back through lower east')
    # These statements hold even after a visit to Z and a reset to 1.
    plan=dict(
        reach=paidK(g,G,D,[E,W]),west=paidK(g,W,D,[E]),
        z=paidK(g,Z,D,[E]),upper=paidK(g,E,D,[A]),out=paidK(g,A,D,[B]),
        postZ=paidK(g,Z,E),zA=paidK(g,Z,A),lateZ=paidK(g,B,Z),
        earlyZ=paidK(g,A,Z,[B],[(A,Z)]),secondZ=paidK(g,A,Z,[B]),
        shortFirst=paidK(g,W,Z,[A,B]),cheap=paidK(g,E,Z,[A,B],[(E,W)]),
        door=paidK(g,A,B),reset=paidK(g,'1',G),
        remaining=paidK(g,Z,D),afterB=paidK(g,B,D),postA=paidK(g,A,D))
    need([i['value']for i in list(plan.values())[:5]]==[None]*5,'domination')
    need([q['value']for q in list(plan.values())[5:13]]==[3,4,2,3,1,2,4,1],'Z cuts')
    need(plan['reset']['value']>6,'long prefix')
    need([plan[k]['value']for k in ['remaining','afterB','postA']]==[7,2,3],'ceilings')
    pools=[['9']]
    terms=collections.defaultdict(list)
    for t in range(1,6):
        nxt=[]
        for r in pools:
            for v in g[r[-1]]:
                if v in (W,'1')or (r[-1],v)==(G,'9c'):continue
                if v==E:terms[t].append(r+[v])
                else:nxt.append(r+[v])
        pools=nxt
    need([G,'9c']in cert('spindle')['paths']['forbidden'],'prior wall')
    short=sorted(x for v in terms.values() for x in v)
    need(short==sorted([['9','9b','10a'],['9','8b','9','9b','10a'],['9','9b','9','9b','10a'],
        ['9','9b','9c','9b','10a'],['9','9b','9c','9','9b','10a']]),'early alternatives')
    need(set(plan['reach']['pot']).isdisjoint([A,B,Z,D,E,W]),'before choice')
    # All histories at Z must re-use 10a and A, even if 12 was previously reached.
    return dict(paths=plan,first=short,edges=sum(map(len,g.values())),preds=sources)

def lines(f,words):
    s=f.read_text(encoding='utf-8-sig')
    a=[];i=0
    for w in words:
        j=s.index(w,i)
        a.append(s.count('\n',0,j)+1);i=j+len(w)
    return [f.name,sh(f),a]
def flt(x):return struct.unpack('<f',struct.pack('<f',x))[0]
def tapeK():
    d=cert('delta12')['tape'];got=d['sources']
    for f,h,_ in got:need(sh(KB/(f+'.cs'))==h,'code')
    sources=[
        lines(KB/'Cassette.cs',['IEnumerator EaseIn()', 'alpha += Engine.DeltaTime / 0.5f',
            'yield return null;','yield return 1.5f;', 'IEnumerator EaseOut()', 'alpha -= Engine.DeltaTime / 0.5f',
            'yield return null;', 'Add(new Coroutine(CollectRoutine(player)))','private IEnumerator CollectRoutine',
            'level.PauseLock = true;', 'level.Frozen = true;', 'Tag = Tags.FrozenUpdate;',
            'p < 1.5f; p += Engine.DeltaTime', 'yield return null;', 'yield return 0.25f;', 'float duration = 0.4f;',
            'p < 1f; p += Engine.DeltaTime / duration', 'yield return null;','yield return message.EaseIn();',
            'yield return message.EaseOut();','duration = 0.25f;', 'p < 1f; p += Engine.DeltaTime / duration',
            'yield return null;','player.StartCassetteFly', 'level.Frozen = false;']),
        lines(KB.parent/'Monocle/Coroutine.cs',['public override void Update()', 'if (waitTimer > 0f)',
            'Engine.RawDeltaTime : Engine.DeltaTime', 'else','enumerator.MoveNext()', 'enumerator.Current is float',
            'waitTimer = (float)enumerator.Current','enumerator.Current is IEnumerator','enumerators.Push(']),
        lines(KB/'Level.cs',['public void UpdateTime()', 'if (!Completed && TimerStarted)','Session.Time += ticks;',
            'wasPausedTimer += Engine.DeltaTime;', 'UpdateTime();','else if (FrozenOrPaused)',
            'foreach (Entity item in base[Tags.FrozenUpdate])','item.Update();'])]
    dt=4473933/268435456;need(dt==flt(dt)==flt(.0166667),'engine')
    def schedule(x,divide=False,down=False,pre=False):
        k=flt(x);a=flt(dt/k)if divide else dt
        v=(1 if divide else k)if down else 0.
        n=0;lst=[]
        while (v>0 if down else v<(1 if divide else k)):
            lst.append(v);n+=1
            v=flt(v-a if down else v+a)
            need(n<=100,'finite')
        # A preincrement while-loop does NOT yield at the threshold.
        return [n-int(pre),list(map(float.hex,[float(lst[-1]),v]))]
    trace=[schedule(1.5),schedule(.25,False,True),schedule(.4,True),
           schedule(.5,True,False,True),schedule(1.5,False,True),schedule(.5,True,True,True),schedule(.25,True)]
    true=[q[0]for q in trace]
    need(true==[90,15,24,29,90,29,15]and [v+int(j in (3,5))for j,v in enumerate(true)]==d['waits'],'audit')
    # Independent rational check: for these segments every binary32 step
    # is shorter than dt+.000001 or dt/duration+.000001, including addition rounding.
    upper=[16668,16668,41668,33335,16668,33335,66668]
    unit=[1500000,250000,1000000,1000000,1500000,1000000,1000000]
    need(all((t-1+int(i in (3,5)))*s<w for i,(t,s,w)in enumerate(zip(true,upper,unit,strict=True))),'premium')
    # Credit all possible boundaries; spend no time from the old tail
    # price or the F trajectory after the actual StartCassetteFly.
    bill=sum(true)-2*len(true)
    need(bill==278 and d['charge']==232 and bill>232,'uplift')
    return dict(source=sources,trace=trace,intervals=upper,updates=true,bill=bill,discount=sum(true)-bill)
if __name__=='__main__':
    print(len(sourcesK()))
    print({k:y['value']for k,y in choicesK()['paths'].items()})
    print(tapeK()['updates'])
~~~~~~

<a id="src-verify-knot-py"></a>
## verify_knot.py

[回到本节](README.md)

~~~~~~python
"""Reconstruct the suffix classifier, every tariff and the old prefix.
The verification does not use the order of the BFS as a proof of optimality."""
from words import *
def testsK(b,d):
    v=b['automaton']
    a=graphK()
    # Reinsert one fictitious fast way from Z to the east chamber.
    a[Z].append(A)
    bypass=paidK(a,Z,D,[E])
    need(bypass['word']==[Z,A,B,'12a',D] and bypass['value']==4,'witness')
    raw=[x for w in b['assessment']for x in w]
    raw.sort(key=lambda y:y[1])
    need(len(raw)==54 and len(v['states'])==2942 and len(v['edges'])==16512,'finite control product')
    critical=[]
    # Every cell has a matching elemental valuation. Inflating just
    # that cell leaves a demonstrably unpaid assignment, not a game TAS.
    for i,c in enumerate(d['arms']):
        row=[]
        for j,target in enumerate(c):
            bad=[p for fee,p,k in b['assessment'][i]if j==k and fee<target+1]
            need(bad,'not tight');row.append(bad)
        critical.append(row)
    # Dropping the flight bit is not neutral. A status that actually
    # used F before A can have a cheaper BROAD continuation.
    pairs=[]
    for u,w in enumerate(v['states']):
        k,p,j,mask=w
        if k!=D or mask!=9:continue
        alt=v['states'].index([D,p,2,1])
        v0,v1=[b['individual'][str(t)][2]for t in (u,alt)]
        need(v0<v1 and v1-v0==2,'danger merging away F')
        pairs.append([u,alt,v0,v1])
    need(len(pairs)==2,'both orders')
    return dict(cheap=bypass['word'],essential=critical,collapsed=pairs)
def booksK():
    fs=[f for f in K9.iterdir()if f.is_file()and f.suffix in ('.py','.lean','.md','.log')]
    return {p.name:sh(p)for p in sorted(fs)}
def runK(write=False,preview=False):
    f=K9/'certificate.json'
    need(not write or not f.exists(),'immutable')
    docs=booksK();parents=sourcesK()
    proof=chan.panes.proofs(False,K9,'Fees.lean','Knot')
    need(len(proof)==16,'proof count')
    pair=verifierK();h=headK()
    negative=testsK(pair,h)
    final=dict(**h,product=pair,tests=negative,logic=proof,parents=parents,files=docs)
    need(booksK()==docs,'no writes')
    if not preview:
        keep(f,final,write)
        print('sha',sh(f))
    print('after',h['bill']['after9'],'west',h['bill']['west'],'lower',h['bill']['lower'],h['bill']['ms'],
        'gap',h['bill']['gap'],'cases',len(pair['individual']),'outside',h['outsideClock'],'evidence',negative['collapsed'])
if __name__=='__main__':
    need(sys.argv[1:]in ([],['--write'],['--preview']),'command')
    runK('--write'in sys.argv,'--preview'in sys.argv)
~~~~~~

<a id="src-words-py"></a>
## words.py

[回到本节](README.md)

~~~~~~python
"""Small finite automaton: every prefix, including revisits, has a
continuation label. No ordering between W and E is presumed."""
from cutbill import *
from collections import deque
def advanceK(z,u,v,f):
    # p=first fork, stage=before A / before B / before D.
    # bit s: a Z seen in stage s; bits 3..5: at least one flight then.
    p,j,b=z
    need(not f or u==Z,'not a Z departure')
    if f:b|=8<<j
    if v==Z:b|=1<<j
    if not p and v in (E,W):
        need(u=='9b','nonstandard first fork')
        p=1 if v==E else 2
    if v==A and j==0:j=1
    if v==B and j==1:j=2
    need(v not in (A,B,D,Z)or p,'order')
    need(v!=B or j==2,'B before A')
    need(v!=D or j==2,'D before B')
    return p,j,b
def labelK(b):
    need(b>>3 & ~(b&7)==0,'flight without Z')
    if b&8:return 6
    return int(bool(b&1))*3+(1 if b&2 else 2 if b&4 else 0)
def automatonK():
    g=graphK()
    pad=(G,(0,0,0))
    active=deque([pad]);ix={pad:0};edges=[];root=[]
    seen=collections.defaultdict(list)
    book=choicesK()
    while active:
        u,z=active.popleft()
        key=ix[u,z];p,j,b=z
        root.append([u,p,j,b]);need(len(root)==key+1,'bfs')
        if u==D:
            seen[p-1,labelK(b)].append([key,b]);continue
        for v in g[u]:
            for f in range(1+int(u==Z)):
                target=v,advanceK(z,u,v,f)
                if target not in ix:
                    ix[target]=len(ix);active.append(target)
                edges.append([key,ix[target],f])
    need(len(seen)==14,'hidden case')
    # Independent inductive statement on all reachable graph states.
    for x,w,m in edges:
        k,p,j,q=root[x];t,z,a,r=root[w]
        need(p in (0,z)and j<=a<=j+1 and q&r==q and (not m or k==Z and q&(1<<j)),'inconsistency')
        need((a==j)or (a==1 and t==A and k==E)or(a==2 and t==B and k==A),'milestone')
        need(t!=D or k=='12a','end')
    # Reverse check the potentials of the prices with no excluded edge/vertex.
    prices={}
    for k,c in book['paths'].items():
        if k not in ('remaining','postZ','postA','zA','afterB','lateZ','reset'):continue
        tail={c['dst']:0}
        for _ in range(len(g)):
            for v in g:
                score=min([tail[t]+int(t!='1')for t in g[v]if t in tail]+[tail.get(v,10**9)])
                if score<10**9:tail[v]=score
        for v in g:
            for t in g[v]:
                if t in tail:need(tail[v]<=tail[t]+int(t!='1'),'foreign transfer')
        need(tail[c['src']]==c['value'],'dual price');prices[k]=dict(sorted(tail.items()))
    return dict(states=root,edges=edges,groups=[[u,v,sorted(t)]for (u,v),t in sorted(seen.items())],
        graph=book,reversed=prices)
def verifierK():
    a=automatonK();cost=headK()
    p=cost['gate'];toll=cost['timing']['bill']
    fees=cost['arms'];fwd=[[],[]]
    branches={}
    for g,k,words in a['groups']:
        for i,t in words:
            # Independent elemental charges. No sums between two branches.
            early,late,later=bool(t&1),bool(t&2),bool(t&4)
            first=t&8;other=t&48
            t0=p['second'][g] if early else p['first'][g]
            if first:
                t1=[toll,225,18]
            elif late:
                t1=[37 if early else 3*37,3*37,102]
                if other:t1+=[toll,3*37]
                elif later:t1+=[37,2*37,7*37,18]
                else:t1+=[37,297,47]
            elif later:
                t1=[179,2*37]
                if other:t1+=[toll,7*37]
                else:t1+=[3*37,102,71,2*37,47]
            else:t1=[179,297,47]
            total=t0+sum(t1)
            need(total>=fees[g][k],'lost word')
            branches[str(i)]=[t0,t1,total]
            fwd[g].append([total,i,k])
    for w,k in zip(fwd,fees,strict=True):
        need([min(v for v,i,j in w if j==u)for u in range(7)]==k,'word assessment')
    need(len(branches)==54 and min(u[0]for u in fwd[1])==981,'all observables')
    return dict(automaton=a,individual=branches,assessment=fwd)
if __name__=='__main__':
    v=verifierK()
    print([len(t)for t in v['automaton'].values()])
~~~~~~
