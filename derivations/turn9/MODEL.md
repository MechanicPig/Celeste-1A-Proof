# turn9 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Turn.lean](Turn.lean)

- [All.lean](#src-all-lean)
- [Basis.lean](#src-basis-lean)
- [cover.py](#src-cover-py)
- [grounds.py](#src-grounds-py)
- [turn.py](#src-turn-py)
- [verify_turn.py](#src-verify-turn-py)

<a id="src-all-lean"></a>
## All.lean

[回到本节](README.md)

~~~~~~lean
import Init

namespace Turn

-- One predicate set per vertex. No bound on the length of the walk.
abbrev Edge := Nat × Nat × Nat

inductive Walk (es : List Edge) : Nat → Nat → Prop where
  | start : Walk es 0 0
  | snoc {i j c t u : Nat} (pre : Walk es i t) (edge : (i,j,c) ∈ es) (pay : t+c ≤ u) :
      Walk es j u

def Good (h : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (h e.2.1 ≤ h e.1 + e.2.2)

theorem bound (h : Nat → Nat) (es : List Edge) (z : h 0 = 0) (ok : Good h es = true)
    {i t : Nat} (w : Walk es i t) : h i ≤ t := by
  unfold Good at ok
  induction w with
  | start => exact Nat.le_of_eq z
  | @snoc i j c t u _ edge pay prev =>
    have q : h j ≤ h i + c := of_decide_eq_true (List.all_eq_true.mp ok (i,j,c) edge)
    omega

theorem first (t u v : Int) (J : t+u+min v 40 ≥ 181) :
    t+u+80+v ≥ 261 ∧ t+u+80 ≥ 221 := by omega

theorem west (t u v : Int) (J : t+u+min (v+10) 40 ≥ 181) :
    t+u+80+v ≥ 251 := by omega

theorem spring (j n : Int) (k : j ≥ 0)
    (a : n ≥ 1) (b : n < 2 → j ≥ 1322) (c : n < 3 → j ≥ 1317) :
    (n+23+10 ≥ 36 ∨ (j ≥ 1317 ∧ n+23+10 ≥ 35)
                    ∨ (j ≥ 1322 ∧ n+23+10 ≥ 34)) := by omega

theorem clock (h f : Int) (a : h ≥ 1416000) (b : f ≥ 35178) :
    h+f ≥ 1451000 := by omega

theorem hot (h f : Int) (a : h ≥ 1415000) (b : f ≥ 35178) :
    h+f ≥ 1450000 := by omega

theorem bypass (t b n : Int) (a : t ≥ 101) (c : b ≥ n*37) (e : n ≥ 3) :
    t+40+b ≥ 252 ∧ t+40+b+15 ≥ 261 ∧ t+40+b+8 ≥ 251 := by omega

theorem high (j v : Int) (a : j ≤ 1378) (c : 1451 ≤ j+1+5*v) : v ≥ 15 := by omega

theorem highWest (j v : Int) (a : j ≤ 1378) (c : 1416 ≤ j+1+5*v) : v ≥ 8 := by omega

theorem reverse (h : Int) (a : h ≤ 1370) : h+5+6 < 1384 := by omega

theorem bill (a b c : Int) (e : a ≥ 738) (f : b ≥ 148) (m : c ≥ 589) :
    a+b+c ≥ 1475 ∧ a+b+c+755 ≥ 2230 ∧ a+b+c+791 ≥ 2266 := by omega

theorem lift (gain : Int) (b : gain ≥ 0) :
    min (589+gain) 611 = 589+min gain 22 := by omega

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
(12,32,96),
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
  | 32 => 506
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
  | 46 => 589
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

theorem at46 (t : Nat) (w : Walk edges 46 t) : 589 ≤ t := by
  exact bound money edges rfl valid w

theorem at54 (t : Nat) (w : Walk edges 54 t) : 611 ≤ t := by
  exact bound money edges rfl valid w
~~~~~~

<a id="src-basis-lean"></a>
## Basis.lean

[回到本节](README.md)

~~~~~~lean
import Init

namespace Turn

-- One predicate set per vertex. No bound on the length of the walk.
abbrev Edge := Nat × Nat × Nat

inductive Walk (es : List Edge) : Nat → Nat → Prop where
  | start : Walk es 0 0
  | snoc {i j c t u : Nat} (pre : Walk es i t) (edge : (i,j,c) ∈ es) (pay : t+c ≤ u) :
      Walk es j u

def Good (h : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (h e.2.1 ≤ h e.1 + e.2.2)

theorem bound (h : Nat → Nat) (es : List Edge) (z : h 0 = 0) (ok : Good h es = true)
    {i t : Nat} (w : Walk es i t) : h i ≤ t := by
  unfold Good at ok
  induction w with
  | start => exact Nat.le_of_eq z
  | @snoc i j c t u _ edge pay prev =>
    have q : h j ≤ h i + c := of_decide_eq_true (List.all_eq_true.mp ok (i,j,c) edge)
    omega

theorem first (t u v : Int) (J : t+u+min v 40 ≥ 181) :
    t+u+80+v ≥ 261 ∧ t+u+80 ≥ 221 := by omega

theorem west (t u v : Int) (J : t+u+min (v+10) 40 ≥ 181) :
    t+u+80+v ≥ 251 := by omega

theorem spring (j n : Int) (k : j ≥ 0)
    (a : n ≥ 1) (b : n < 2 → j ≥ 1322) (c : n < 3 → j ≥ 1317) :
    (n+23+10 ≥ 36 ∨ (j ≥ 1317 ∧ n+23+10 ≥ 35)
                    ∨ (j ≥ 1322 ∧ n+23+10 ≥ 34)) := by omega

theorem clock (h f : Int) (a : h ≥ 1416000) (b : f ≥ 35178) :
    h+f ≥ 1451000 := by omega

theorem hot (h f : Int) (a : h ≥ 1415000) (b : f ≥ 35178) :
    h+f ≥ 1450000 := by omega

theorem bypass (t b n : Int) (a : t ≥ 101) (c : b ≥ n*37) (e : n ≥ 3) :
    t+40+b ≥ 252 ∧ t+40+b+15 ≥ 261 ∧ t+40+b+8 ≥ 251 := by omega

theorem high (j v : Int) (a : j ≤ 1378) (c : 1451 ≤ j+1+5*v) : v ≥ 15 := by omega

theorem highWest (j v : Int) (a : j ≤ 1378) (c : 1416 ≤ j+1+5*v) : v ≥ 8 := by omega

theorem reverse (h : Int) (a : h ≤ 1370) : h+5+6 < 1384 := by omega

theorem bill (a b c : Int) (e : a ≥ 738) (f : b ≥ 148) (m : c ≥ 589) :
    a+b+c ≥ 1475 ∧ a+b+c+755 ≥ 2230 ∧ a+b+c+791 ≥ 2266 := by omega

theorem lift (gain : Int) (b : gain ≥ 0) :
    min (589+gain) 611 = 589+min gain 22 := by omega
~~~~~~

<a id="src-cover-py"></a>
## cover.py

[回到本节](README.md)

~~~~~~python
"""Independent set-of-matching-prefixes verifier. No cap on visits or number of doors."""
from turn import *
from collections import defaultdict
def expand(spec,extra=()):
    adj=cert('landmarks')['projection']
    words=[a for a,k,c in spec]
    defs=MAIN.split()
    start=('@',tuple((i,1)for i,w in enumerate(words)if w[0]=='@'),0)
    states=[start];ids={start:0}
    moves=[];terms=[]
    for i,(u,patterns,tape)in enumerate(states):
        if u=='9':
            terms.append([i,tape])
            continue
        x='6c' if u=='@' else u
        for y in sorted(set(adj[x]+['1'])):
            if (x,y)in chain.last or (x,y)in extra:continue
            match=[];flags=[]
            for j,k in patterns:
                w=words[j]
                if y!=w[k]:continue
                if k+1==len(w):flags.append(spec[j][2])
                else:match.append((j,k+1))
            for j,w in enumerate(words):
                if w[0]==y:match.append((j,1))
            match=tuple(sorted(match))
            active=(x in ordinary and y!='1')
            cost=max([int(active)]+flags)+(0 if y=='1' else (40 if active else 37))
            p=tape+1 if 0<=tape<len(defs) and y==defs[tape] else -1
            nxt=(y,match,p)
            if nxt not in ids:
                ids[nxt]=len(states);states.append(nxt)
            moves.append([i,ids[nxt],cost])
    return states,moves,terms
def check_turn(d):
    s,m,t=d['states'],d['edges'],d['term']
    need(s[0][0]=='@' and not any(x[0]=='@'for x in s[1:]),'start')
    out={i for i,j,k in m}
    need(out==set(range(len(s)))-{i for i,x in t},'total')
    p=d['pay']
    need(len(p)==len(s) and p[0]==0,'potential 0')
    for i,j,c in m:need(p[j]<=p[i]+c,'bad potential at '+str([i,j]))
    via=min(p[i]for i,x in t if x==4)
    side=min(p[i]for i,x in t if x==-1)
    need(all(x in (-1,4)for i,x in t)and (min(via,side),via,side)==tuple(d['result']),'end')
    return [len(s),len(m),len(t),sum(p[j]==p[i]+c for i,j,c in m)]
def receipt(spec,extra=()):
    s,m,t=expand(spec,extra);out=defaultdict(list)
    for u,v,c in m:out[u].append((v,c))
    # build a forward potential using a different extraction algorithm
    q=[(0,0)]
    p=[INF]*len(s)
    while q:
        a,u=heapq.heappop(q)
        if a>=p[u]:continue
        p[u]=a
        for v,c in out[u]:
            if a+c<p[v]:heapq.heappush(q,(a+c,v))
    need(max(p)<INF,'coverage')
    d=dict(states=s,edges=m,term=t,pay=p,result=[min(p[i]for i,x in t),
        min(p[i]for i,x in t if x==4),min(p[i]for i,x in t if x==-1)])
    d['stats']=check_turn(d)
    return d
def audit_turn(d,spec,extra=()):
    s,m,t=expand(spec,extra)
    need((d['states'],d['edges'],d['term'])==(s,m,t),'coverage mismatch')
    return check_turn(d)
def duel(spec,extra=()):
    g=build(spec,skip=extra)
    d=sweep(g)
    a=menu(g)
    proof=receipt(spec,extra)
    need(proof['result']==[d[START][0],min(n for n,s,k in a if s==MAIN),
                            min(n for n,s,k in a if s!=MAIN)],'duality')
    for n,s,k in a:
        w=tight(g,d,s)
        need(n==sum(c+f for k,c,f,t in w),'witness')
    return dict(rules=spec,quotes=render(g,d),root=a,proof=proof)
def reject_turn(d,spec):
    import copy
    bad=[]
    for k in ('dropReset','dropLoop','riseCost','bendPotential','terminal'):
        s=copy.deepcopy(d)
        if k=='dropReset':
            i=next(i for i,(a,b,c)in enumerate(s['edges']) if s['states'][b][0]=='1' and a and a!=b)
            s['edges'].pop(i)
        if k=='dropLoop':
            i=next(i for i,(a,b,c)in enumerate(s['edges']) if s['states'][a][0]=='8b' and s['states'][b][0]=='8')
            s['edges'].pop(i)
        if k=='riseCost':s['edges'][0][2]+=1
        if k=='bendPotential':
            i=next(a for a,t in s['term']if t==-1 and s['pay'][a]==s['result'][2])
            s['pay'][i]+=1
        if k=='terminal':s['result'][0]+=1
        try:audit_turn(s,spec)
        except ValueError as e:bad.append([k,str(e)])
        else:raise ValueError('accepted '+k)
    return bad
def bump(rules,changes):return [(a,k,changes.get(k,c))for a,k,c in rules]
def pressure(rules,names):
    # Body names occur on different edges. A parameter never adds to another
    # matched toll on the same edge. These are NOT physical proof premises.
    base=cases(rules)[0]
    y={k:c for a,k,c in rules}
    proof={}
    for k in names:
        changes={k:y[k]+100}
        a=duel(bump(rules,changes))
        u,v,f=a['root'][0]
        cap=u-base
        need(0<=cap<=100,'unit sensitivity')
        q=min(100,cap+1)
        m=cases(rules,{k:y[k]+q})
        need(m[0]==base+cap,'local check')
        proof[k]=dict(increment=cap,limiter=v)
    return proof
if __name__=='__main__':
    sp=goods()
    a=duel(sp)
    print(a['proof']['stats'],a['proof']['result'])
    print(reject_turn(a['proof'],sp))
    print(pressure(sp,['seven','eight','final','upper']))
~~~~~~

<a id="src-grounds-py"></a>
## grounds.py

[回到本节](README.md)

~~~~~~python
"""The clock interface between Summit and the door graph. Offline only."""
from pathlib import Path
import sys
TURN=Path(__file__).resolve().parent
sys.path.insert(0,str(TURN.parent/'summit6b'))
import verify_summit as parent
from verify_summit import *
import chain
from collections import defaultdict,Counter,deque
from functools import lru_cache
import hashlib,itertools
bind={
'summit6b':'12e85f58ebe25d92146f860d1a090814469334a90f80c74fa7ebe25579ee36f0',
'arcade6':'72450db6b49281cc96c627a004314c08b88669770fe138366e78203830d6da4f',
'aqueduct':'41488fea662339359b60dbbb4c87fe63a323d7180ebcf4070b2b0b7b166a8ae3',
'capstan':'c8e340c5c1733f5067d7b3236226594b88f286cf97f069394635537dd5da86f0',
'keel8':'e032ba3d8a246fd03c67900fcae86d8a768fb9f4be841f359bff4f3d18148e50',
'spindle':'700c7a6fdc5e6c85e6c4ff1533e42a8f789af28c05f3d4944352bda0c64d4059',
'flume':'8a6d5951bb8157243bec1ad5b258e2427397e0915a8d9b8906886d9e1dec52a9',
'isthmus':'c4e1cd001478d4f98f7953d695ba2d3a70af4e54d1a315340394ffb80acfc206',
'landmarks':'3e3bec9b3c9d24f4e9018c83ee3b2234333a4b417bc267e44eeebc46f5ee60d9',
'tumbler':'5178eeba9a9960572d9f7c1a2cdf681825cc4e18f4cac667637aa922f4db419e',
'siphon':'c98f59f8f905e9a6cfb3fb66e50ac8eeab9982f97fadee966a3acc2e9f76b36d',
'tunnel6a':'2e981727cc5e53a0fa659348d65759741333a739a58747d2f50db2babcbae3a6',
'portcullis':'2c11dd92070fc7d7de26cf8e9bc3b9ea2f0c09afce9ca7b95d545e65c8d9e0c1'}
def parents_turn():
    need(all(sh(P/k/'certificate.json')==u for k,u in bind.items()),'parents')
    parent.bond()
    need(parent.receipts()==cert('summit6b')['bill'],'before')
    c=cert('capstan');a=cert('aqueduct');k=cert('keel8')
    need(c['seven']['body']==69 and c['bill']['body']==[69,42,35]and
        a['fees']['price']==56 and a['bill']['body']==[69,56,35] and
        a['red']['price']==44 and k['routes']['rate']==288 and k['routes']['detours']['cut']==368,'bodies')
    return bind
def clear_at(F,x,g,h=6):
    return not any((i,j)in F for i in range((x-4)//8,(x+3)//8+1)for j in range((-g-h)//8,(-g-1)//8+1))
def band(F,x0,x1,g0,g1):
    return sorted(set(g for g in range(g0,g1+1)for x in range(x0,x1+1)if clear_at(F,x,g)))
ordinary=set('6b 6c 7 7z 7a 8z 8zb 8 8b 9z'.split())
def geometry_turn():
    _,r,A,F=atlas()
    ents={}
    for n in sorted(ordinary):
        ts=sorted(i['type']for i in r[n]['triggers'])
        need(ts==(['cameraTargetTrigger'] if n=='8zb'else []),'ordinary '+n)
        ents[n]=sorted(set(i['type']for i in r[n]['entities']))
        need(set(ents[n])<=set('fakeWall jumpThru zipMover dashBlock spring fallingBlock coverupWall refill crumbleBlock strawberry wire spikesUp spikesLeft spikesRight spikesDown'.split()),'actuator')
    west=band(F,2326,2331,1276,1455)
    need(west==[*range(1304,1371),*range(1416,1435)],'west band')
    need(r['7z']['y']+r['7z']['height']==-1384 and r['7z']['x']+r['7z']['width']==2328 and
         r['6c']['x']==2328 and r['6c']['y']==-1456 and r['6c']['spawns']==[[2336,-1304]],'start')
    need(1370+5+6<1384 and 1434+5+1==1440,'west split')
    need([i['y'] for i in r['6c']['entities']if i['type']=='spring']==[-1328,-1312],'springs')
    return dict(ordinary=ents,western=west)
def daily(a,cap=3170,can=True):
    b=[-10**9]*12
    for i,u in enumerate(a):
        k=min(11,i+1);b[k]=max(b[k],u+(4001 if i<10 else cap))
        if i==11 and can:b[0]=max(b[0],u)
    return b
def extensions():
    pay=[]
    for i in range(12):
        a=[-10**9]*12;a[i]=0;p=[0]
        for j in range(40):
            a=daily(a);p.append(max(a))
        pay.append(p)
    need(min(v[10]for v in pay)==35178 and min(v[9]for v in pay)<35000,'extension')
    r=cert('arcade6')['movement']
    need([max(v[n]for v in pay)for n in range(41)]==r['clock'][:41],'calendar')
    spring=[]
    for z,west,east in ((1336,23,33),(1320,28,37)):
        need(west+10>=east,'simulated finish')
        for target,n in ((1416,west),(1451,east)):
            need(z*1000+pay[11][n-1]<target*1000<=z*1000+pay[11][n],'jump rate')
        spring.append([z,west,east,pay[11][west-1]])
    # Cold controller at each of the actual 6c entry heights.
    def date(j,h):return next(i for i,u in enumerate(r['clock'])if u+j*1000>=h*1000)
    cold=[]
    for j in range(1277,1379):
        x=date(j,1416);y=date(j,1451)
        b=24+(j<1323)
        need(x+10>=y and b+10>=34+(j<1323),'compatibility')
        cold.append([j,x,y,b])
    heat=[]
    for z in r['lift']:
        for u in z['rows']:
            # Re-evaluate the full two-room stopping test, keeping the same bill dates.
            p=u['reach']
            f=next(i for i,h in enumerate(p) if h>=1415000)
            end=u['dates'][3]
            need(f+10>=end and all(v>=4001 for v in z['rate']),'two-room clock')
            prices=u['price']
            need(len(prices)==5 and prices[-1]==end+z['fee'],'hot dates')
            fee=max(106,104+z['day'])
            red=[x-z['fee']+fee-10 for x in prices[:-1]]+[f+fee]
            need(min(red)>=171,'west motion')
            heat.append([z['day'],u['route'],f,end,red])
    # West bound for reloading in 6c itself, even if the 1304 spawn were
    # allowed to jump to the highest spring before its first free movement.
    need(26+15>=40 and 1340+15*5<1416,'reload')
    return dict(last=pay,springs=spring,cold=cold,hot=heat,
                old=cert('summit6b')['bill']['terms'])
if __name__=='__main__':
    parents_turn();print(geometry_turn()['ordinary'].keys());q=extensions();print(q['springs'])
~~~~~~

<a id="src-turn-py"></a>
## turn.py

[回到本节](README.md)

~~~~~~python
"""Min-plus composition with overlapping observations, not a route population.
A label is a predicate on room *history*. At most one toll per transition.
The potential inequalities are the authority; the extractor may be replaced.
"""
from grounds import *
import heapq
TOPO=cert('landmarks')['projection']
OMIT={('7','7a'),('7','8z'),('7','8zb'),('8z','7'),('8zb','8b'),('7a','8b'),('9z','8b')}
need(OMIT==chain.last,'map removals')
START=('@',)
END=('9',)
MAIN='7 8 8b 9'
INF=10**8
def who(q):return '6c' if q==START else q[-1]
def nexts(q,extra=()):
    if q==END:return []
    u=who(q)
    return sorted({'1'}|{v for v in TOPO[u]if(u,v)not in OMIT and(u,v)not in extra})
def ends(a,b):return len(b)<=len(a) and a[-len(b):]==b
def goods():
    # Each rule is [word ending HERE, predicate, contribution on this move].
    z=[]
    def put(s,name,cost):
        w=tuple(s.split())
        need(len(w)>=2 and cost>=0 and all(u in TOPO or u=='@'for u in w),'rule')
        z.append((w,name,cost))
    # Initial price covers K -> ... -> first 6c -> first successor.
    # Cameras are added *outside* this first field, except 80 for K -> 6c.
    for v,n,d in [('7','upper',181),('7z','western',171),('6b','reverse',142),('1','freeInitial',141)]:
        put('@ '+v,n,80+d)
    # Local arrivals, including repetitions. No height given for non-6b -> 6c.
    put('6b 6c 7','up',15)
    put('6b 6c 7z','side',8)
    put('6c 7 8','wide7',36)
    put('6c 7 8 8b','washed',42)
    put('6c 7 8 8b 9','washedB',43)
    put('8 8b 9','late',23)
    # Gate prefixes are qualified only when actually purchased.
    for s in ('@','@ 6b 6c'):
        word='' if s=='@' else 'back'
        put(s+' 7 8',word+'seven',69)
        put(s+' 7 8 8b',word+'eight',56)
        put(s+' 7 8 8b 9',word+'final',43)
    for v,c in [('8zb',24),('7a',21),('9z',24),('7',1)]:put('@ 7 8 '+v,'from8to'+v,c)
    put('7a 8 8b','lift7a',3)
    put('@ 7 8 7 8 8b','second8',28)
    for s in ('@','6b','6c'):
        put(s+' 7z 8z','small' if s!='6b' else 'low',23 if s!='6b' else 20)
        put(s+' 7z 8z 8zb','red',44)
    put('s0 7z 8z','cool11',11)
    put('s0 7z 8z 8zb','cool21',21)
    put('7z 8z 8zb 8','drop',15)
    put('7z 8z 8zb 8 8b','slot',9)
    put('7z 8z 8zb 8 8b 9','redB',29)
    return z
def prefix(rules):
    p={(k,)for k in TOPO}|{START}
    for w,k,n in rules:
        for i in range(1,len(w)):
            p.add(w[:i])
    return p
def price(a,rules,changes):
    x,v=a[-2:]
    x='6c'if x=='@'else x
    free=v=='1'
    rate=0 if free else (40 if x in ordinary else 37)
    n,name= (1,'read')if rate==40 else (0,'loose')
    for w,k,c in rules:
        if ends(a,w):
            d=changes.get(k,c)
            if n<=d:n,name=d,k
    return rate,n,name
def build(rules,changes=None,skip=()):
    p=prefix(rules)
    ans={};seen={START};q=[START]
    for u in q:
        ans[u]=[]
        for v in nexts(u,skip):
            a=u+(v,)
            b=next(a[i:]for i in range(len(a))if a[i:]in p)
            if b not in seen:seen.add(b);q.append(b)
            f,c,k=price(a,rules,changes or {})
            ans[u].append((b,f,c,k))
    return ans
def sweep(g):
    # arbitrary extraction, including zero-cost free loops
    d={q:(INF,()) for q in g};d[END]=(0,())
    for j in range(len(g)+1):
        n=0
        for u,v in g.items():
            for z,f,c,_ in v:
                if c+f+d[z][0]<d[u][0]:
                    d[u]=(c+f+d[z][0],(z[-1],)+d[z][1])
                    n+=1
        if not n:break
    need(n==0 and all(i<INF for i,_ in d.values()),'fixed point')
    return d
def render(g,d):
    return [[' '.join(u),i,' '.join(w),
             [[' '.join(z),c,f,k,d[z][0]+f+c-i]for z,f,c,k in g[u]]]
            for u,(i,w)in sorted(d.items())]
def tight(g,d,path):
    u=START;r=[]
    for v in path.split():
        a=next(s for s in g[u]if s[0][-1]==v)
        z,f,c,k=a
        r.append([k,c,f,f+c+d[z][0]-d[u][0]])
        u=z
    need(u==END,'not done')
    return r
def menu(g):
    # lower prices of first deviations, without fixing any later history
    d=sweep(g);u=START;rows=[];x=0;p=()
    for v in MAIN.split():
        for z,f,n,k in g[u]:
            h,q=d[z]
            if z[-1]!=v or v=='9':
                rows.append([x+f+n+h,' '.join(p+(z[-1],)+q),k])
        u,f,n,k=next(i for i in g[u]if i[0][-1]==v)
        x+=f+n;p+=(v,)
    return sorted(rows)
def cases(r,rates=None):
    g=build(r,rates);d=sweep(g);m=menu(g);p=d[START][0]
    need(m[0][0]==p,'alternative')
    return p,min(q[0] for q in m if q[1]!=MAIN),m
if __name__=='__main__':
    t=goods()
    g=build(t);p=sweep(g)
    print(len(g),sum(map(len,g.values())))
    for n,s,k in menu(g):
        if n<900:print(n,s,' '.join(f'{j}:{v}'for j,v,f,b in tight(g,p,s)))
~~~~~~

<a id="src-verify-turn-py"></a>
## verify_turn.py

[回到本节](README.md)

~~~~~~python
"""Turn: verify the labelled lower-bound graph and the C# interface claims."""
from cover import *
def leangen(T,title,prefix,d,write):
    # Named finite graph and potential literals are tied byte-for-byte
    # to the independently rebuilt monitor.
    a=(T/prefix).read_text(encoding='utf8')+'\n'
    fmt=lambda xs:'['+',\n'.join('('+','.join(map(str,z))+')' for z in xs)+']'
    a+='def edges : List Edge :=\n'+fmt(d['edges'])+'\n'
    a+='def money : Nat → Nat\n'+''.join('  | '+str(i)+' => '+str(p)+'\n'for i,p in enumerate(d['pay']))+'  | _ => 0\n'
    a+='\nset_option maxRecDepth 4096\nset_option maxHeartbeats 5000000\n'
    a+='theorem valid : Good money edges = true := by decide\n\n'
    for i,j in d['term']:
        a+='theorem at'+str(i)+' (t : Nat) (w : Walk edges '+str(i)+' t) : '+str(d['pay'][i])+' ≤ t := by\n'
        a+='  exact bound money edges rfl valid w\n\n'
    f=T/'All.lean'
    if write:f.write_bytes(a.encode())
    need(f.read_bytes()==a.encode(),'generated')
    return panes.proofs(write,T,'All.lean',title)
def tolls_turn():
    g=TOPO
    # This filter only holds BEFORE first 6c.
    need(chain.middle=={('6b','7z'),('s0','7z'),('s0','6c')},'predecessors')
    p=chain.short(g,'6b','6c',3,chain.middle)
    need(p==[['6c'],['6a','6b','6c'],['7zb','6b','6c'],['s0','6b','6c']],'first 6c')
    def pre(cut):
        a={'6b','1'}
        while True:
            b=a|{v for u in a for v in g[u]if(u,v)not in cut and v!='6c'}
            if b==a:return a
            a=b
    a=pre(chain.middle)
    need(not a&{'7','7a','7z','8','8z','8zb','8b','9z','9'} and
         {u for u in a if '6c'in g[u]and (u,'6c')not in chain.middle}=={'6b'},'pre graph')
    need('7z'in pre(set()),'unfiltered')
    wall=cert('summit6b')['bill']
    need(wall['joint']==181 and wall['fromK']==[589,593],'old bill')
    return dict(short=p,shore=sorted(a),bypass=101+40+3*37,paid=[181+80,181+80-10,181+80-40])
def effects(sp):
    z=duel(sp)
    d=z['proof']
    need(d['result']==[589,589,611] and d['stats']==[55,273,2,56],'output')
    n=reject_turn(d,sp)
    effect=pressure(sp,['upper','seven','eight','final'])
    prior=duel(bump(sp,dict(western=221+8)))
    need(prior['proof']['result']==[589,589,589],'old truncation')
    for k,u in effect.items():need(u==dict(increment=22,limiter='7z 8z 8zb 8 8b 9'),k)
    return dict(negative=n,impact=effect,truncated=prior['root'])
def verify(write=False):
    a=TURN/'certificate.json'
    need(not write or not a.exists(),'sealed')
    sp=goods()
    pa=parents_turn();g=geometry_turn();f=extensions();p=tolls_turn();z=duel(sp)
    e=effects(sp)
    logs=leangen(TURN,'Turn','Basis.lean',z['proof'],write)
    files={k:sh(TURN/k)for k in ('grounds.py','turn.py','cover.py','verify_turn.py',
                            'Basis.lean','All.lean','Turn.lean')}
    ret=dict(parents=pa,files=files,geography=g,price=f,prefix=p,dfa=z,
             forces=e,lean=logs,bill=parent.receipts(),liveGameAdvanced=False)
    keep(a,ret,write)
    print('Turn',z['proof']['result'],z['proof']['stats'],len(logs),sh(a))
if __name__=='__main__':verify('--write'in sys.argv)
~~~~~~
