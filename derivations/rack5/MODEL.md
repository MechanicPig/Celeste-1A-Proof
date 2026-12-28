# rack5 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Rack.lean](Rack.lean)

- [attic.py](#src-attic-py)
- [doorfilm.py](#src-doorfilm-py)
- [hoist.py](#src-hoist-py)
- [rack_kernel.py](#src-rack-kernel-py)
- [Shelf.lean](#src-shelf-lean)
- [verify_rack.py](#src-verify-rack-py)

<a id="src-attic-py"></a>
## attic.py

[回到本节](README.md)

~~~~~~python
"""Experimental continuation of Pulley5, not a certified price.
Crossing the last low door at d=c. Grant g=899 and every age and
charge, even grant every ascent as-if pure U in the first active window.
Re-inject a fresh low source at *every* subsequent date."""
from pathlib import Path
import sys
R5=Path(__file__).resolve().parent
sys.path.insert(0,str(R5.parent/'pulley5'))
from prices5 import *
from collections import Counter
@memo(None)
def delta(i,d,r):
    u=speed(i,d)
    if d>r:u=min(u,240)
    return (1000*u+59)//60+1
@memo(None)
def east(i,r,c,t,mode=1):
    L={}
    full=[]
    for d in range(c,t+1):
        f=delta(i,d,r)
        for q in fountain.keys:L[q]=max(899000,L.get(q,0))
        nxt={}
        for q,x in L.items():
            ag,stock=q
            for op,w in fountain.choices(q):
                if op%2 and x<935500:continue
                h=min(936500,x)if op%2 else x
                h=max(h,936000 if h>=935500 else 0)
                if op<2:
                    y=h+f
                    if ag<10:
                        pure=not w[1] or d-c<10 or not mode
                        y=max(y,h+(4001 if pure else 2830),min(936500,h+4001))
                    h=max(y,966000 if y>=965500 else 0,971000 if y>=970500 else 0)
                nxt[w]=max(nxt.get(w,0),h)
        full.append(max(nxt.values()))
        L=nxt
    return max(full,default=0)
def review(n=86,mode=1):
    z=sweep(n);left=[]
    for s in z['unresolved']:
        _,j,i,p,r,a,c,day,k,kind,H,D=s
        y=east(i,r,c,n+1-j,mode)
        if y>=1018500:left.append(s+[y])
    return left
def show(v):
    print(len(v),'by day',Counter(s[7]for s in v),'by class',Counter(s[9]for s in v))
    for k in sorted(set(s[9]for s in v)):
        z=[s for s in v if s[9]==k]
        print(k,len(z),min(z,key=lambda s:s[7]),max(z,key=lambda s:s[1]))
if __name__=='__main__':show(review())
~~~~~~

<a id="src-doorfilm-py"></a>
## doorfilm.py

[回到本节](README.md)

~~~~~~python
"""Off-line falsification: one-update continuations at the actual crossing
and the later climb. No synthetic player states and no bounds from samples."""
from hoist import *
import sample5,math
def body(p):
    x,y=p['Position']
    a=min(11,12-round(max(0,p['dashCooldownTimer'])*60))
    return [x,-y,math.ceil(1000*(-y-p['movementCounter'][1])),2*a+p['Dashes']]
def shelf(dat,base):
    # Drive the original spring into the high support. Vary the lead-in
    # by one active read on either side. Retain the spike deaths, too.
    s=sample5
    _,_,state,main,raw=dat
    cut=next(i for i,u in enumerate(main['times'])if u==84*170000)
    need(cut==92,'raw spring end')
    req=[];ends={}
    for n in range(15,20):
        plan=['L']*n+['D,X']*5+['']*12
        for t in range(1,len(plan)+1):
            req.append(dict(inputs=s.films.sim.compress(raw[:cut]+plan[:t]),rows='last',player=True,time=True,stop_on_room=False))
        ends[n]=len(req)
    for j in (12,14,16):
        req.append(dict(inputs=s.films.sim.compress(raw[:cut])+[str(j),'4,L,X','27,L'],
                 rows='last',player=True,time=True,stop_on_room=False))
    replies=s.films.runs([dict(state=s.wslpath(state))]+[dict(batch=req[i:i+75])for i in range(0,len(req),75)])[1:]
    cars=[z for b in replies for z in b['results']]
    need(len(cars)==len(req)and all(v['ok']and not v.get('warnings') for v in cars),'rollouts')
    deaths=[q['frames'][-1]for q in cars[-3:]]
    need(all(q['stop']=='death' for q in cars[-3:]),'spike control')
    paid=[];fills=[];slip=[];end=[];i=0
    for n,last in ends.items():
        prev=body(base);date=83
        for q in cars[i:last]:
            if q['stop']=='death':
                need(n==19,'spike date')
                break
            d=q['time']//170000
            now=body(q['player'])
            if d==date:
                need(now==prev,'freeze');continue
            need(d==date+1 and not q['transitioning'] and q['stop']=='done','paid motion')
            code=inc(185 if d<=97 else 160)
            targets=[p for k,p in moves(prev[-2],code,prev[-1]) if k==now[-1]]
            need(targets and now[-2]<=max(targets),('shelf',d,prev,now,targets))
            row=[n,d,prev,now,max(targets)]
            if now[-1]%2>prev[-1]%2:fills.append(row)
            if n==17 and now[0]-prev[0]==3 and now[1]==935:slip.append(row)
            paid.append(row);prev=now;date=d
        end.append([n,cars[last-1]['stop'],prev])
        i=last
    need(len(fills)==1 and fills[0][0]==18 and fills[0][2][1]==936 and fills[0][3][1]==936,'charge control')
    need(len(slip)==1 and end[-1][1]=='death','slide control')
    return dict(steps=len(paid),hash=sha(json.dumps(paid)),fill=fills,slip=slip,spikes=deaths,final=end)
def test():
    need(Path(sample5.__file__).resolve().parent==W5,'source')
    dat=sample5.rightful.local('5',sample5.rightful.chapter())
    tape,rows,_,n,skips=sample5.endpoints(dat)
    need([dat[0],n,skips]==[read(Q5/'certificate.json')['controls']['film'],748,13],'tape')
    need(next(i for i,p in enumerate(tape)if p['Position'][0]>=1284)==79,'gate')
    f=pages()
    checked=[];skew=[];spring=[];states=set();counts=Counter()
    for t,j,p in rows:
        if not 79<=t<=120:continue
        x0,g0,h,k=body(tape[t-1]);x,g,y,b=body(p)
        if p['Speed'][1]==-185 and p['varJumpTimer']==.2:
            spring.append([t,j,x,g,y,b])
            continue
        if t<=83:
            path=0
            if t==79:need(h<=899000,'entry threshold')
            v=inc(160)
            for q in f:
                need(y<=q['front'][t-78][b],('entry rate',t,j,b,y))
        else:
            # Original has a spring at 83. Only check local physics,
            # giving the spring's full speed hold through its 14th day.
            path=1
            v=inc(185 if t<=97 else 160)
        targets=[z for code,z in moves(h,v,k)if code==b]
        need(targets and y<=max(targets),('motion',t,j,h,k,y,b,v,targets))
        counts['high' if path else 'door']+=1
        counts['fill']+=int((b%2>k%2)or(k==22 and b==0))
        counts['request']+=int(b==0)
        states.add((t,k,b,h,y))
        checked.append([t,j,x0,g0,h,k,x,g,y,b,max(targets)])
        if k>=22 and b==0:skew.append(checked[-1])
    need(len(checked)>500 and len(skew)>0 and spring and counts['door']>50,'controls')
    need([len(checked),len(states),counts['fill'],counts['door']]==[742,93,0,86],'fixed probes')
    return dict(file=sh(Path(__file__)),source=sh(Path(sample5.__file__)),rack=sh(R5/'certificate.json'),shelf=shelf(dat,tape[83]),
         count=dict(counts),different=len(states),total=len(checked),spring=len(spring),sample=[checked[0],skew[0],checked[-1]],
         digest=sha(json.dumps(checked)),springDigest=sha(json.dumps(spring)))
if __name__=='__main__':
    z=test();record(R5/'film.json',z,'--write'in sys.argv)
    print(z['count'],z['different'],z['total'],z['spring'],z['digest'])
~~~~~~

<a id="src-hoist-py"></a>
## hoist.py

[回到本节](README.md)

~~~~~~python
"""Door in the east of 5. P = g - vertical remainder. Absolute prices
in 1/1000 pixel. Permit pure U even when carrying stock. A *new*
F0 still consumes it, and the only high recharge is the 936 shelf."""
from pathlib import Path
import sys
R5=Path(__file__).resolve().parent
sys.path.insert(0,str(R5.parent/'pulley5'))
from prices5 import *
from collections import Counter
def V(d,r):
    cap=290 if d<=r else 240
    return min(cap,max(160,290-14*max(0,d-24)))
def inc(u):return (u*1000+59)//60+1
def pre(x):
    return max(x,899000,936000 if x>=935500 else 0)
def post(y):
    return max(y,966000 if y>=965500 else 0,971000 if y>=970500 else 0)
def rise(h,v,a):return post(pre(h)+(max(4001,v)if a<10 else v))
def moves(h,v,k):
    a,s=divmod(k,2)
    for b in range(2 if not s and a>=5 and h>=935500 else 1):
        x=min(h,936500)if b else h
        yield min(11,a+1)*2+s+b,rise(x,v,a)
        if a==11 and s+b:yield 0,pre(x)
def advance(rates):
    rows=[[899000]*24]
    for f in rates:
        nxt=[899000]*24
        for k,x in enumerate(rows[-1]):
            for b,y in moves(x,f,k):nxt[b]=max(nxt[b],y)
        rows.append(nxt)
    return rows
def rewind(rates):
    # First height from which a path can reach P=1018.500 or more.
    def back(x,p):
        for y in p:
            if y-500<x<=y:x=y-500
        return x
    req=[[1018500]*24]
    for v in reversed(rates):
        r=req[-1];s=[]
        for k in range(24):
            A=k//2
            def target(charged):
                y=back(r[min(k//2+1,11)*2+charged],(971000,966000))
                m=y-v
                if A<10:m=min(m,y-4001)
                if k>=22 and charged:m=min(m,r[0])
                m=back(m,(936000,))
                return 0 if m<=899000 else m
            m=target(k%2)
            if k%2==0 and k>=10 and target(1)<=936500:
                m=min(m,max(935500,target(1)))
            s.append(min(1018500,m))
        req.append(s)
    return req[::-1]

def page(c,t,r):
    rates=[inc(V(d,r))for d in range(c,c+t)]
    forward=advance(rates)
    backward=rewind(rates)
    need(len(forward)==len(backward)==t+1,'duration')
    for l,(hi,lo)in enumerate(zip(forward,backward,strict=True)):
        need(all(x<y for x,y in zip(hi,lo,strict=True)),'barrier')
        if l==t:continue
        n=backward[l+1]
        for k,y in enumerate(lo):
            def ok(x):
                return any(s>=n[i] for i,s in moves(x,rates[l],k))
            need(not ok(y-1) and ok(y),'inverse')
    return dict(c=c,t=t,r=r,rates=rates,front=forward,back=backward,
                best=max(map(max,forward)),required=min(backward[0]))
def pages():
    data=[page(20,35,0),page(18,34,0),page(15,29,27)]
    need([x['best']for x in data]==[1018039,1018017,1017637],'maxima')
    return data

def charge(f):
    margin=1018500
    for q in f:
        for n in q['front']:margin=min(margin,1018500-max(n))
    return margin

def geometryEast(F):
    need(co5.cuts()==cert('winch')['geometry'],'prior geometry')
    def solid(x,g,h):return bool(box(x-4,-g-h,8,h)&F)
    need(all(solid(1333,g,6) for g in range(899,1021)),'right wall')
    need(all(solid(x,g,6)for x in range(1269,1284)for g in range(899,1021)),'inner wall')
    need(all(solid(x,1020,6)for x in range(1284,1333)if not 1308<=x<=1324),'lintel')
    ground=set();lips=set()
    for x in range(1284,1333):
        for g in range(899,1020):
            if not solid(x,g,6)and solid(x,g-1,6):ground.add(g)
            for h in (6,11):
                if solid(x,g,h)and not solid(x,g-1,h)and any(not solid(x+j,g,h)for j in range(-5,6)):
                    lips.add(g)
    need(ground=={936} and lips=={899,966,971},'P jumps')
    # Mandatory portion beyond 1284 for the first spring after j.
    # Inspect even the full height, both sides of the dividing column.
    free=set()
    for x in range(1279,1309):
        for g in range(700,1051):
            for h in (6,11):
                if solid(x,g,h):continue
                for v,k in ((1,5),(-1,4)):
                    if solid(x,g+v,h):
                        z=next((j for j in range(1,k+1) if not solid(x+j,g+v,h)),0)
                        free.update(range(max(x,1284),min(x+z,1309)))
    need(free==set(range(1287,1292))|set(range(1303,1308)),'extra sweep')
    dt=Fraction(cert('switchback')['physics']['dt'])
    spare=min(inc(u)*Fraction(1,1000)-Fraction(co5.portals.f32(u*dt))-Fraction(1,2**18)
              for u in range(160,291))
    need(spare>0,'continuous step')
    return dict(ground=sorted(ground),lips=sorted(lips),free=sorted(free),extra=25-len(free),spare=str(spare))

def blank(q):
    # Remaining long late-U schedules. The forced F0 AND actual U
    # direction move are inside paid columns, and neither pays any.
    diff,j,i,p,r,a,c,day,k,kind,H,D=q
    need(kind=='late' and p in (11,12) and r>=c>=13 and a==1 and k==0,'last type')
    # Directly reprice each possible request. On d<=10 even permit
    # the whole room if e>24; afterwards the last WB caps at 5.
    w=[]
    for d in range(1,c+1):
        e=p+d-1
        u=lower5.lens(e,max(0,min(d,10)+p-13),0)
        w.append(min(5,u)if d>=10 else u)
    need(sum(w)-min(w)==diff+D,'crosscheck')
    res=[[u,sum(w)-w[u-1]-w[u]]for u in range(14-p,9)]
    need(res and max(x for _,x in res)<D,'U motion')
    return dict(core=q,width=w,trials=res)

def forward(n=86):
    need(n==86,'budget')
    z=sweep(n);b=lower5.reverse(n)
    need([z[k]for k in ('offers','kept','dates','count','dead','latest')]==
         [b[k]for k in ('offers','kept','dates','cases','dead','latest')]==
         [8905,1806,20615,461466,33601,60],'extended calendar')
    need(len(z['lateOrders'])==len(b['second'])==161 and
         sorted(x[1:7]for x,t in z['lateOrders'])==b['second']and
         sum(len(t)for x,t in z['lateOrders'])==b['remainders']==1820,'split')
    A=z['unresolved'];B=b['unresolved']
    need(len(A)==1000 and len(B)==1006 and len({tuple(x[1:7]+[x[9]])for x in A})==1000
         and {tuple(x[1:7]+[x[9]])for x in A}=={tuple(x[:7])for x in B},'same frontier')
    tabs=pages()
    # r may run to the cold/hot transition on a different date.
    # Compare every single vertical fee, not merely the amount at c.
    which=Counter();trial=[];tags=[]
    for s in A:
        _,j,i,p,r,a,c,day,k,kind,H,D=s
        rate=[inc(min(speed(i,d),290 if d<=r else 240))for d in range(c,88-j)]
        need(len(rate)==87-day,'inclusive crossing')
        code=next((idx for idx,t in enumerate(tabs) if len(rate)<=t['t']
             and all(m<=w for m,w in zip(rate,t['rates']))),3)
        which[code]+=1
        tags.append([s,code])
        if code==3:trial.append(blank(s))
    need(len(tags)==1000,'count')
    return dict(counts=[which[k]for k in range(4)],H=sha(json.dumps(z,sort_keys=True)),
          reversed=sha(json.dumps(b,sort_keys=True)),cases=z['count'],plans=b['remainders'],
          sortedIndex=sha(json.dumps(tags)),U=trial,pages=tabs,margin=charge(tabs))
if __name__=='__main__':
    print(geometryEast(atlas()[3]))
    print([(q['best'],q['required'])for q in pages()])
    a=forward()
    print(a['counts'],len(a['U']),a['margin'])
~~~~~~

<a id="src-rack-kernel-py"></a>
## rack_kernel.py

[回到本节](README.md)

~~~~~~python
from hoist import *
import re
def source(p):
    s=[(R5/'Shelf.lean').read_text(encoding='utf8').split('end Rack')[0]]
    for k,q in enumerate(p):
        s+=[f'def schedule{k} : List Nat := '+str(q['rates']),
            f'def grid{k} : Rows := [\n'+',\n'.join(map(str,q['front']))+']',
            f'theorem grid{k}Check : check schedule{k} grid{k} = true := by decide',
            f'theorem reject{k} '+'{t k x : Nat} (v : Visit schedule'+str(k)+' t k x)',
            f'    (h : 1018500 ≤ x) : {q["t"]} < t := miss grid{k}Check v h']
    names=re.findall(r'^theorem (\w+)','\n'.join(s),re.M)
    s+=['#print axioms '+n for n in names]+['end Rack','']
    return '\n'.join(s),names
def run(write=False):
    s,names=source(pages())
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    f=R5/'Rack.lean'
    if write:f.write_bytes(s.encode())
    need(f.read_bytes()==s.encode() and len(names)==12,'source')
    res=subprocess.run([exe,'-DwarningAsError=true','-j3',f],capture_output=True,encoding='utf8',timeout=360)
    z=res.stdout.strip().splitlines()
    if res.returncode or res.stderr or len(z)!=len(names):
        print(res.stdout[:970],res.stderr[:320])
        raise ValueError('Lean')
    n=0
    for key,line in zip(names,z,strict=True):
        need(line.startswith("'Rack."+key+"'") and 'sorryAx'not in line and 'ofReduceBool'not in line,'axioms')
        if key.endswith('Check'):
            need('does not depend on any axioms'in line,'kernel')
            n+=1
    need(n==3,'proof pages')
    return dict(src=sh(f),bin=sh(exe),names=len(names),checks=n,log=z)
if __name__=='__main__':
    a=run('--write'in sys.argv)
    print(a['names'],a['checks'],a['src'])
~~~~~~

<a id="src-shelf-lean"></a>
## Shelf.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 80000000
set_option maxRecDepth 16384
namespace Rack
abbrev Rows := List (List Nat)
-- k=2*age+charge. 1 is fill, 2 is request, 3 is both.
def edges (k : Nat) : List (Nat × Nat) :=
  if k=23 then [(23,0),(0,2)] else
  if k=22 then [(22,0),(23,1),(0,3)] else
  if 10 ≤ k ∧ k%2=0 then [(k+2,0),(k+3,1)] else [(k+2,0)]
def pre (x : Nat) := max 899000 (if x ≥ 935500 then max x 936000 else x)
def post (x : Nat) :=
  if x ≥ 970500 then max x 971000 else
  if x ≥ 965500 then max x 966000 else x
def move (v k i x : Nat) :=
  if i ≥ 2 then pre x else post (pre x + if k < 20 then max 4001 v else v)
def pay (v k i x : Nat) :=
  if i%2=1 then (if x ≥ 935500 then move v k i (min x 936500) else 0)
  else move v k i x
theorem mono {x y u v : Nat} (a : x ≤ y) (b : u ≤ v) (k i : Nat) :
    move u k i x ≤ move v k i y := by
  have z : pre x ≤ pre y := by unfold pre; split <;> split <;> omega
  have t {m n : Nat} (p : m ≤ n) : post m ≤ post n := by
    unfold post; repeat' first | split | omega
  unfold move
  split
  · exact z
  · apply t; split <;> omega
theorem upper {x y u v : Nat} (a : x ≤ y) (b : u ≤ v) (k i : Nat) :
    pay u k i x ≤ pay v k i y := by
  unfold pay
  split
  · split
    · rw [if_pos (by omega)]; exact mono (by omega) b k i
    · exact Nat.zero_le _
  · exact mono a b k i

def entry (r : Rows) (d k : Nat) := (r.getD d []).getD k 0
def check (vs : List Nat) (r : Rows) :=
  (List.range (vs.length+1)).all fun t => (List.range 24).all fun k =>
    let y := entry r t k
    decide (899000 ≤ y ∧ y < 1018500) &&
    (if t=vs.length then true else (edges k).all fun e =>
       decide (e.1 < 24 ∧ pay (vs.getD t 0) k e.2 y ≤ entry r (t+1) e.1))

inductive Visit (vs : List Nat) : Nat → Nat → Nat → Prop where
  | low {d k x} : k < 24 → x ≤ 899000 → Visit vs d k x
  | step {d k i j x y v} : Visit vs d k x → (j,i) ∈ edges k →
      v ≤ vs.getD d 0 → y ≤ pay v k i x → Visit vs (d+1) j y

theorem envelope {r : Rows} {vs : List Nat} {t k x : Nat}
    (ok : check vs r = true) (p : Visit vs t k x) (u : t ≤ vs.length) :
    k < 24 ∧ x ≤ entry r t k ∧ entry r t k < 1018500 := by
  have test (d j : Nat) (a : d ≤ vs.length) (b : j < 24) :=
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp
      (List.all_eq_true.mp ok d (List.mem_range.mpr (by omega))) j (List.mem_range.mpr b))
  induction p with
  | @low d j x b h =>
    have m := of_decide_eq_true (test d j u b).1
    exact ⟨b, Nat.le_trans h m.1, m.2⟩
  | @step d k i j x y v _ edge sm h ih =>
    have z := ih (by omega)
    have e := (test d k (by omega) z.1).2
    rw [if_neg (by omega)] at e
    have m := of_decide_eq_true (List.all_eq_true.mp e (j,i) edge)
    exact ⟨m.1,Nat.le_trans h (Nat.le_trans (upper z.2.1 sm k i) m.2),
           (of_decide_eq_true (test _ _ u m.1).1).2⟩

theorem miss {r : Rows} {vs : List Nat} {t k x : Nat}
    (ok : check vs r = true) (p : Visit vs t k x) (h : 1018500 ≤ x) :
    vs.length < t := by
  by_cases a : t ≤ vs.length
  · have b := envelope ok p a; omega
  · omega

theorem pairCost (all d cheapest f0 direct : Nat) (slack : all ≤ d+cheapest+3)
    (price : cheapest ≤ f0) (lost : 5 ≤ direct) : all < d+f0+direct := by omega
theorem combined (pre5 t mid post9 : Nat)
    (startup : 535 ≤ pre5) (room : 87+40 ≤ t ∨ 26+61+40 ≤ t ∨ 127 ≤ t)
    (center : 691 ≤ mid) (remaining : 710 ≤ post9) :
    2063 ≤ pre5+t+mid+post9 ∧ (791 ≤ post9 → 2144 ≤ pre5+t+mid+post9) := by omega
end Rack
~~~~~~

<a id="src-verify-rack-py"></a>
## verify_rack.py

[回到本节](README.md)

~~~~~~python
"""One further paid tick. Default: check the sealed primary tables and
regenerate the two search directions and all pages, running the Lean kernel."""
from hoist import *
import rack_kernel,verify_pulley
def pinned(live):
    f=Q5/'certificate.json';a=read(f)
    need(sh(f)=='ea6e3605a1f1fbb363939b86ea72c5eec98a4f011e40e80d7977642ff3d8ec8d','Pulley')
    need(all(sh(Q5/k)==v for k,v in a['files'].items()),'primary files')
    if live:
        b=verify_pulley.verify()
        need(json.loads(json.dumps(b))==a,'physical and kernel replay')
    else:
        need(history()==a['parents'] and refs()==a['sources'] and clock()==a['clocks']and
             geometry(atlas()[3])==a['terrain'] and staticbook(raw())==a['cold'],'primary cuts')
    need(a['bill']['terms5']==[126,126,127] and a['bill']['lower']==2062 and a['bill']['west']==2143,'bill before')
    return a,dict(**a['parents'],pulley5=sh(f))

def side(oldA,east):
    ctr=cliffs()
    need(ctr==oldA['cliffs'] and ctr['last'][0]+17+24*5<TARGET//1000,'expired')
    need(max([motor(j,i,p,64-j)+sky(i,64-j,27),j,i,p]for j,i,p in families5(86))==[977000,39,19,1],
         'one more gate day')
    for d,y in ((57,947000),(59,957000)):
        need(max(motor(j,i,p,d-j+1)+sky(i,d-j+1,27)for j,i,p in families5(86)if j<=d)==y,'same cut')
    # Direct contact with NO outstanding pointer. One day of slack.
    loose=[]
    for j in range(21,64):
        for i in range(1,min(31,j-19)):
            m=win.base(i)+tail(i,1,87-j,27)
            need(m==lower5.cash(i)+TARGET-lower5.due(i,27,1,87-j),'untethered')
            loose.append([m,j,i])
    need(max(loose)==[1016013,49,29],'late direct')
    # If the exceptional moving car slip was used, gift the earliest
    # possible day and most favorable phase and arbitrary *first* age.
    ride=oldA['terrain']['car']
    y=1000*ride['roof']+tail(30,2,40,27)
    need(ride['first']==47 and ride['roof']==841 and 86-47==39
         and y==841000+TARGET-lower5.due(30,27,2,40)==1018013,'car tail')
    # First subsequent spring must pay horizontal crossings to 1309
    # and not just the old 1284 endpoint. Ignore all car slip tolls.
    v=[];eligible=[]
    for j,i,p in families5(86):
        if j>57:continue
        a=earliest(j,i,p,87-j,27)
        for d in range(1,59-j):
            if a>d or motor(j,i,p,d)+sky(i,d,27)<886000:continue
            lhs=win.span(p+a-1,d-a+1)
            bill=108+(6 if a>1 else 0)
            v.append([j+d-1,d,j,i,p,a,lhs-bill])
            if lhs-bill>=east['extra']:eligible.append(v[-1])
    need(east['extra']==15 and min(eligible)[0]==50 and min(a[1]for a in eligible)==12 and
         len(eligible)==2519 and sum(x[-1]>=0 for x in v)==3275 and max(x[-1]for x in v if x[0]<=49)==7,
         'extra gate')
    b=bounce()
    need(b==oldA['bounce']and b['noGrip']['first'][0]==52 and b['noGrip']['lag'][:2]==[57,8]
         and 50+37==87,'spring cases')
    hot=903000+28*4001+win.slope(185)
    need(hot==1018196 and 903000+29*4001==1019029 and 8+3>10 and 2+12+4<29 and 235-14*4<=185,
         'no second hot')
    need(recovery(60)==oldA['oldRange'] and circles()==oldA['detour'],'exit options')
    return dict(untethered=win.norm(loose),car=y,coarse=841000+sky(30,40,27)-sky(30,1,27),
         spring=dict(offers=len(v),eligible=len(eligible),first=min(eligible),lag=min(q[1]for q in eligible),
         digest=sha(json.dumps(eligible)),hot=hot),restart=recovery(60)['cost'],other=min(circles()['price']))

def free(v):
    # Deliberately WRONG ablation: every F0 ignores stock.
    h=[899000]*12
    for y in v:
        h=[pre(h[11])]+[rise(x,y,k) for k,x in enumerate(h[:10])]+[rise(max(h[-2:]),y,11)]
    return max(h)

def controls(z):
    need(z['counts']==[926,39,20,15]and z['margin']==461,'ordering')
    gaps=[a['core'][-1]-max(x for _,x in a['trials'])for a in z['U']]
    lost=[min(a['width'][u]for u,_ in a['trials'])for a in z['U']]
    need(min(lost)>=5 and min(gaps)>0 and max(a['core'][0]for a in z['U'])==3,'pulse')
    relaxed=[free(b['rates'])for b in z['pages']]
    need(relaxed==[1028683,1025681,1017637],'missing stock')
    last=[max(advance(b['rates']+[2668])[-1])for b in z['pages']]
    need(min(last)>=1018500,'loose one more')
    need([t['required']for t in z['pages']]==[899461,899491,899863],'inverse threshold')
    return dict(gaps=gaps,lost=lost,free=relaxed,longer=last)

def seal(a,z,b):
    need(z['counts']==[926,39,20,15] and all(t['best']<1018500 for t in z['pages'])
         and len(z['U'])==15 and all(q['trials']and max(x for _,x in q['trials'])<q['core'][-1]for q in z['U']),'body')
    need(b['car']<TARGET and b['spring']['hot']<TARGET and b['spring']['first'][0]>=50
         and b['untethered'][1][0]<TARGET,'special')
    bill=a['bill'].copy()
    term=[87+40,b['restart'],b['other']]
    need(term==[127,127,127],'fee')
    bill['terms5']=term
    bill['first6']=535+min(term)
    bill['first9']=bill['first6']+bill['mid']
    bill['fork']=[bill['first9']+q for q in bill['segment']]
    bill['lower']=bill['first9']+min(bill['after9'])
    bill['west']=bill['first9']+bill['after9'][1]
    bill.update(ms=17*bill['lower'],westMs=17*bill['west'],gap=2887-bill['lower'])
    need([bill[q]for q in ('first6','first9','lower','west','ms','westMs','gap','upper','optimal')]==
         [662,1353,2063,2144,35071,36448,824,2887,False],'total')
    return bill
def test(a,z,b,f):
    import copy
    neg={}
    def catch(k,fn,want):
        try:fn()
        except ValueError as u:
            need(str(u)==want,(k,u))
            neg[k]=want;return
        raise ValueError('not rejected '+k)
    for tag,pair in [('right wall',(167,-117)),('inner wall',(159,-119))]:
        need(pair in f,'tile')
        catch('gap '+tag,lambda:geometryEast(f-{pair}),tag)
    for n in range(3):
        u=copy.deepcopy(z);u['pages'][n]['best']=1018500
        catch('reach '+str(n),lambda:seal(a,u,b),'body')
    u=copy.deepcopy(z);u['U'][0]['trials'][0][1]=108
    catch('unpaid U',lambda:seal(a,u,b),'body')
    for item in ('hot','first'):
        u=copy.deepcopy(b);u['spring'][item]=1019029 if item=='hot' else[49]
        catch('spring '+item,lambda:seal(a,z,u),'special')
    catch('coarse slip',lambda:seal(a,z,{**b,'car':b['coarse']}),'special')
    catch('old fee',lambda:seal(a,z,{**b,'restart':126}),'fee')
    return neg
def verify(write=False,live=False):
    a,par=pinned(live)
    F=atlas()[3];e=geometryEast(F);b=side(a,e);z=forward()
    tests=controls(z)
    w=seal(a,z,b);security=old.security(w)
    neg=test(a,z,b,F)
    # Recheck the formal incumbent, not any explorer's end event.
    f=ROOT/'fork1/race_resume/result.json';u=read(f)
    need(sh(f)==security['official']and u['recorded_from_start']and u['completed']and u['valid']
         and [u[x]for x in ('slot','map','side','paid_game_ticks','native_ticks_100ns')]==
         [14,'Celeste/1-ForsakenCity','A',2887,2887*170000],'film')
    print('crossing',z['counts'],min(tests['gaps']),len(neg),flush=True)
    h=rack_kernel.run(write)
    return dict(files={k:sh(R5/k)for k in ['hoist.py','Shelf.lean','rack_kernel.py','Rack.lean','verify_rack.py']},
           parents=par,terrain=e,other=b,main=z,controls=tests,rejected=neg,logic=h,security=security,
           bill=w,liveGameAdvanced=False)
if __name__=='__main__':
    mk='--write'in sys.argv
    a=verify(mk,'--full'in sys.argv)
    f=R5/'certificate.json'
    data=(json.dumps(a,ensure_ascii=False,indent=1)+'\n').encode()
    if mk:f.write_bytes(data)
    need(f.read_bytes()==data,'rack seal')
    print('verified',a['bill']['ms'],a['bill']['westMs'],sh(f))
~~~~~~
