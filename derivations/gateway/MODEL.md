# gateway · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Gateway.lean](Gateway.lean)

- [check.py](#src-check-py)
- [gategeom.py](#src-gategeom-py)
- [graph.py](#src-graph-py)
- [mapaudit.py](#src-mapaudit-py)
- [motion.py](#src-motion-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Rebuild the relaxation and verify a dual inequality for *every* edge."""
import argparse,functools,json,os,sys,tempfile
from collections import defaultdict
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from mapaudit import HERE,ROOT,KB,atlas,verify,read,need,sh
from motion import source_basis,loaded_spawns
from graph import Arena,measure,bfs
from gategeom import socket,scoped_arena,terminal_price
def mod(n,p):
    s=spec_from_file_location(n,p);q=module_from_spec(s);s.loader.exec_module(q);return q
def compress_dual(d,rs,rules):
    # Deliberately independent of Arena.ray, its branch generator and its
    # Dijkstra. Invert a scalar monotone map by bisection (integer feet).
    blocks=[];ids={};es=set()
    for n in sorted(rs):
        for l,h,p in d['backward'][n]:
            v=len(blocks);blocks.append([n,l,h,p])
            for f in range(l,h+1):
                need((n,f) not in ids,'overlapping cover');ids[n,f]=v
    def bounds(n):
        r=rs[n];return r['y']-24,r['y']+r['height']+32
    def cl(n,q):
        l,h=bounds(n);return max(l,min(h,q))
    spawn={n:min(y for _,y in r['spawns']) for n,r in rs.items()}
    @functools.lru_cache(None)
    def ray(n,f):
        q=rules[n]
        if q['relaxedScript']:return -10**7
        def u(y):return y-sum(max(0,min(y,b)-a) for a,b in q['liftBands'])
        target=u(f)-q['budget'];l,h=-10**7,f
        while h-l>1:
            t=(h+l)//2
            if u(t)>=target:h=t
            else:l=t
        return h
    def into(n,f):return cl(n,ray(n,min(f,spawn[n])))
    cases=0
    for n,a in rs.items():
        x,y=a['x'],a['y'];right,bottom=x+a['width'],y+a['height']
        low,high=bounds(n)
        for f in range(low,high+1):
            src=ids[n,f]
            if n=='end':continue
            out={(n,into(n,spawn[n]),0),('1',bounds('1')[0],0)}
            if f<high:out.add((n,f+1,0))
            u=ray(n,f);out.add((n,cl(n,u),1))
            for nn,b in rs.items():
                if n==nn:continue
                X,Y=b['x'],b['y'];R,H=X+b['width'],Y+b['height']
                if min(bottom,H)>max(y,Y) and max(u,y,Y)<=min(bottom,H+8):
                    out.add((nn,into(nn,min(max(u,y,Y),H-2)),37))
                if min(right,R)<=max(x,X):continue
                if H>bottom:out.add((nn,into(nn,max(bottom,Y+12)),37))
                if Y<y and max(u,Y+12)<=min(y+8,H+20):
                    if nn=='end':
                        need(n=='12a','unexpected final source')
                        if u<=-3019:out.add((nn,into(nn,-3033),37))
                    else:out.add((nn,into(nn,min(max(u,Y+12),H-6)),37))
            cases+=len(out)
            for nn,ff,c in out:
                dst=ids[nn,ff];need(blocks[src][3]<=c+blocks[dst][3],('bad price',n,f,nn,ff,c))
                es.add((src,dst,c))
    return blocks,sorted(es),cases
def lean_src(B,E,start,end,total):
    groups=defaultdict(list)
    for a,b,c in E:groups[a].append((b,c))
    rows=[','.join('('+str(b)+','+str(c)+')' for b,c in groups[a]) for a in range(len(B))]
    return '''/- Offline height-block relaxation. A path may stitch together different
   physical states. The checked inequality is a LOWER bound, not equivalence
   of optimal physical futures. Python independently constructs each edge. -/
import Init
namespace Gateway
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
abbrev B := Fin '''+str(len(B))+'''
def values : Array Nat := #['''+','.join(str(b[-1]) for b in B)+''']
def edges : Array (List (B × Nat)) := #[
'''+',\n'.join('['+r+']' for r in rows)+'''
]
def p (v : B) : Nat := values[v.val]'(by decide +revert)
def out (v : B) : List (B × Nat) := edges[v.val]'(by decide +revert)
def checked (v : B) : Bool := (out v).all (fun e => decide (p v ≤ e.2+p e.1))
theorem everyRow : ∀ v : B, checked v = true := by decide
theorem one (v w : B) (c : Nat) (mem : (w,c) ∈ out v) : p v ≤ c+p w := by
  have h := everyRow v
  unfold checked at h
  have z := List.all_eq_true.mp h (w,c) mem
  simpa using z
inductive Path : B → B → Nat → Prop where
  | nil (v : B) : Path v v 0
  | step {v w t : B} {c q : Nat} : (w,c) ∈ out v → Path w t q → Path v t (c+q)
theorem dual {v w : B} {cost : Nat} (h : Path v w cost) : p v ≤ cost+p w := by
  induction h with
  | nil => simp
  | step m _ ih =>
    have k := one _ _ _ m
    omega
def start : B := '''+str(start)+'''
def last : B := '''+str(end)+'''
theorem ends : p start = '''+str(B[start][-1])+''' ∧ p last = 0 := by decide
theorem firstDoor {c : Nat} (film : Path start last c) : '''+str(B[start][-1])+''' ≤ c := by
  have h := dual film
  rw [ends.1,ends.2] at h
  omega
-- Checked induction for the extra terminal body cost (whole feet rounded down).
def generous (y : Int) : Int := min y (max (-3049) (y-1)) - 5
def height : Nat → Int
  | 0 => -3033
  | n+1 => generous (height n)
theorem mono (x y : Int) (h : x ≤ y) : generous x ≤ generous y := by
  unfold generous
  omega
theorem miss : ∀ j : Fin 9, -3080 < height j.val := by decide
theorem anyHill (y : Nat → Int) (seed : height 0 ≤ y 0)
    (adv : ∀ i, i<8 → generous (y i) ≤ y (i+1)) (j : Fin 9) : -3080 < y j.val := by
  have q : ∀ n, n ≤ 8 → height n ≤ y n := by
    intro n
    induction n with
    | zero => intro _; exact seed
    | succ n ih =>
      intro h
      exact Int.le_trans (mono _ _ (ih (by omega))) (adv n (by omega))
  exact Int.lt_of_lt_of_le (miss j) (q _ (by omega))
theorem whole {c before after paid : Nat} (film : Path start last c) (h : c≤before)
    (terminal : 9≤after) (disjoint : before+after≤paid) : '''+str(total)+''' ≤ paid := by
  have h' := firstDoor film
  omega
end Gateway
#print axioms Gateway.everyRow
#print axioms Gateway.whole
#print axioms Gateway.anyHill
'''
def controls(go):
    r=ROOT/'fork1/race_resume';p=read(r/'12a.plan')['inputs'];q=read(r/'end.plan')['inputs']
    file=read(r/'result.json')
    need(file['native_ticks_100ns']==490790000,'different original race')
    if go:
        sys.path.insert(0,str(ROOT/'optimality/upseam'));from upseam import runs,wslpath
        a,b=runs([{'state':wslpath(r/'12a.state')},dict(inputs=p+['40'],stop_on_room=False,rows='last',player=True),
                  {'state':wslpath(r/'end.state')},dict(inputs=q+['1,R'],stop_on_room=False,rows='last',player=True)])[1::2]
        need(a['frames'][-1][1:5]==[3897,-3033,0,-105] and [3958,'entered','end'] in a['events'],
             'official entrance positive failed')
        need(b['stop']=='cutscene' and [4020,'cutscene','end_city'] in b['events'],'official finish positive failed')
    return {n:sh(r/n) for n in ('12a.state','12a.plan','end.state','end.plan','result.json')}
def build(replay):
    m,rs,at,F=atlas();st=verify(m,at,F);orig=source_basis()
    c0=mod('chaptercut',ROOT/'optimality/chaptercut/check.py')
    old=read(ROOT/'optimality/chaptercut/certificate.json')
    need(st['mapSHA']==old['mapSHA'] and c0.source_basis()==old['sourceBasis'],'initial timing/door audit drift')
    need(not any(at[n].get('disableDownTransition') for n in rs),'down exit disabled')
    need([n for n,r in rs.items() for e in r['entities'] if e['type']=='goldenBerry']==['1'],'unexpected golden origin')
    # Even if cassette-flight state 21 ever survives a *side* transfer, both
    # side neighbours with matching Y are deliberately completely opaque.
    cam={'11','11z'}
    for n in cam:
        r=rs[n]
        need({nn for nn,s in rs.items() if max(r['y'],s['y'])<min(r['y']+r['height'],s['y']+s['height'])}==cam,'cassette side closure')
    geo=socket(rs,F);ar=scoped_arena(rs,geo);d=measure(ar);ter=terminal_price()
    B,E,cases=compress_dual(d,rs,ar.rules)
    nodes,_,full,_=ar.graph()
    look={(n,f):i for i,(n,l,h,p) in enumerate(B) for f in range(l,h+1)}
    need(cases==d['heightEdges'] and set(E)=={(look[nodes[i]],look[nodes[j]],c)
         for i,links in enumerate(full) for j,c in links},'independent edge generator differs')
    t0=next(i for i,b in enumerate(B) if b[0]=='1' and b[1]==ar.lo('1'))
    t1=next(i for i,b in enumerate(B) if b[0]=='end')
    need(sum(int(b[0]=='end') for b in B)==1 and B[t1][-1]==0,'nonabsorbing end')
    unrestricted=Arena(rs,rs).room_graph();lo,_=bfs(unrestricted)
    need(lo['end']==8 and all('end' in unrestricted[n] for n in ('10a','9b','9c','12a')),'missing negative control')
    need(d['firstEndSources']==['12a'] and d['firstDiscoveries']==15,'unexpected first-door result')
    total=d['firstEndLower']+ter['leastUpdates']
    report=dict(geometry=st,source=orig,initialCutSourceSHA=sh(ROOT/'optimality/chaptercut/certificate.json'),
       respawnAudit=loaded_spawns(rs,F),rules=ar.rules,socket=geo,doorDP=d,terminal=ter,
       dual=dict(blocks=B,edges=E,integerChecks=cases,start=t0,finish=t1),
       positive=controls(replay),unboundedNegativeControlDoors=lo['end'],chapterLower=total)
    return json.loads(json.dumps(report)),lean_src(B,E,t0,t1,total)
def check(write=False,replay=True):
    d,code=build(replay);c=HERE/'certificate.json';l=HERE/'Gateway.lean'
    L=mod('leancheck',ROOT/'optimality/endvalue/check.py')
    with tempfile.TemporaryDirectory(dir=HERE) as name:
        p=Path(name)/'Gateway.lean';p.write_text(code,encoding='utf-8')
        print(L.lean([p],dict(os.environ,PYTHONUTF8='1')),end='')
    if write:
        c.write_text(json.dumps(d,ensure_ascii=False,indent=1)+'\n',encoding='utf-8')
        l.write_text(code,encoding='utf-8')
    need(read(c)==d and l.read_text(encoding='utf-8')==code,'saved certificate drift')
    print('rooms',len(d['rules']),'footLabels',d['doorDP']['heightLabels'],'dual blocks/edges',
          len(d['dual']['blocks']),len(d['dual']['edges']),'first end',d['doorDP']['firstEndLower'],
          'plus terminal',d['terminal']['leastUpdates'],'global',d['chapterLower'])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--no-replay',action='store_true')
    a=p.parse_args();check(a.write,not a.no_replay)
~~~~~~

<a id="src-gategeom-py"></a>
## gategeom.py

[回到本节](README.md)

~~~~~~python
"""Independent geometry checks for the last UP, first DOWN and final hill."""
import json,math,subprocess,struct
from fractions import Fraction as Q
from mapaudit import HERE,ROOT,need,read
from graph import Arena
def f32(x):return struct.unpack('f',struct.pack('f',x))[0]
def zipmotion(rs):
    e=next(e for e in rs['12a']['entities'] if e['type']=='zipMover' and e['nodes'][0][1]!=e['y'])
    y,yy=e['y'],e['nodes'][0][1]
    need((y,yy)==(-2840,-2904),'different final moving zip')
    for s in (ROOT/'fork1/race_resume').glob('*.state'):
        eng=read(s)['engine'];need(f32(eng['rawDeltaTime'])==f32(.0166667),'native rate mismatch')
    cp=subprocess.run(['pwsh','-NoProfile','-File',str(HERE/'zipaudit.ps1')],
       capture_output=True,text=True,check=True,timeout=20)
    rows=json.loads(cp.stdout);out=[];worst=0
    for rate in (2.0,.5):
        rr=[r for r in rows if r['s']==rate];v=f32(0);intpos=[]
        for i,r in enumerate(rr):
            need(r['t']==v and (v!=1 or i==len(rr)-1),'zip phase enumeration')
            z=Q(r['a']);need(Q(f32(f32(math.pi/2)*v))==z,'angle rounding')
            terms=[(-1)**k*z**(2*k)/math.factorial(2*k) for k in range(10)]
            s8=sum(terms[:9]);s9=s8+terms[9]
            h=Q(r['e'])
            # Exact rational true-cosine enclosure plus two f32 roundings;
            # also explicitly check the actual platform cosine at each angle.
            eps=Q(1,2**18)
            need(1-s8-eps<=h<=1-s9+eps,'cosine/float discrepancy')
            a,b=(y,yy) if rate==2 else (yy,y)
            dest=Q(a)+(b-a)*h
            # Either tie, and generous room for vector Lerp, ExactPosition
            # and movementCounter rounding at this map's coordinate scale.
            drift=Q(1,64)
            intpos.append((math.ceil(dest-Q(1,2)-drift),math.floor(dest+Q(1,2)+drift)))
            v=min(1.,f32(v+f32(rate*f32(.0166667))))
        need(v==1 and rr[-1]['t']==1 and rr[0]['t']==0,'incomplete phase')
        out.append(intpos)
    # Holds may repeat any position. Endpoints are identical across phases.
    seq=out[0]+out[1]+out[0][:3]
    for i,(lo,hi) in enumerate(seq):
        for L,H in seq[i:i+3]:worst=max(worst,hi-L,H-lo)
    need(worst<=7,'two mover updates too large')
    return dict(atSamples=list(map(len,out)),maxTwoUpdates=worst,targetYs=[y,yy])
def cells(x,y):return x//8,y//8
def rectfree(F,x,y,w,h):
    return all((i,j) not in F for i in range(x//8,(x+w-1)//8+1) for j in range(y//8,(y+h-1)//8+1))
def socket(rs,F):
    ar=Arena(rs);cup={'12','12z','12a'}
    entry=sorted((n,nn,k) for n in rs if n not in cup|{'end'} for nn,k,_ in ar.portals(n,ar.lo(n)) if nn in cup)
    need(all(k=='U' for _,_,k in entry),'un-normalised upper component inlet')
    from12=sorted((n,k,v) for n in rs if n not in ('end','12a') for nn,k,v in ar.portals(n,ar.lo(n)) if nn=='12a')
    need(from12==[('12','S',-2912),('12z','S',-3008)],'another first entrance to 12a')
    need(all(yy>=-3008 for xx,yy in rs['12a']['spawns']),'new high spawn')
    must={'zipMover','fallingBlock','spring','jumpThru','spikesUp','spikesDown','spikesLeft','spikesRight',
          'strawberry','refill','crumbleBlock','dashBlock','wire','lightbeam','fakeWall','coverupWall',
          'flutterbird','checkpoint'}
    need(all(e['type'] in must for n in cup for e in rs[n]['entities']),'new upper-component controller')
    slats=[e['y'] for e in rs['12a']['entities'] if e['type']=='jumpThru']
    need(min(slats)==-2992 and min(p[0] for p in ar.rules['12a']['liftBands'])>=-2916,'higher reset source')
    z=zipmotion(rs);rise=5+z['maxTwoUpdates']
    need(rise<=12,'last ordinary update too large')
    # Integerized columns used by Grid.Collide(hitbox.Bounds):
    # X positive => left=floor(X)-4; Y negative => bottom=ceil(F).
    # Check a curtain thicker than *all* non-swept X corner corrections.
    tests=0
    # Original proposed wider curtain was false at this precise tile. Its
    # verified 24-pixel inner part still exceeds every unswept X correction.
    need(cells(3808,-3056) not in F and cells(3816,-3056) in F,'outer-curtain canary')
    for y in range(-3056,-2992):
        for left,right in ((3816,3840),(4128,4160)):
            for x in range(left,right):
                need(cells(x,y) in F,('12a side curtain',x,y));tests+=1
    cols=set()
    for ceilF in range(-3033,-3017):
        good=[x for x in range(3824,4145) if rectfree(F,x-4,ceilF-1,8,1)]
        need(good==list(range(3892,3909)),('different real socket',ceilF));cols.update(good)
    # End's first attempted DOWN (not the generic false 'always dies at
    # bottom+4'). Include even more pre/post heights than necessary.
    for y in range(-3052,-3015):
        for left,right in ((3824,3856),(4144,4176)):
            for x in range(left,right):
                need(cells(x,y) in F,('end side curtain',x,y));tests+=1
    down=0
    need(not any(e['type'] not in ('memorial','bonfire','memorialTextController','jumpThru') for e in rs['end']['entities']),
         'new solid in end')
    for bottom in range(-3027,-3015):
        for x in range(3840,4161):
            if not rectfree(F,x-4,bottom-1,8,1):continue
            need(x in cols,'end lower opening not aligned')
            for h in (6,11):
                need(rectfree(F,x-4,bottom+4-h,8,h),'blocked down probe')
                down+=1
    for y in range(-3080,-3016):
        for x in range(3984,4016):need(cells(x,y) in F,'hole in final hill')
    return dict(upperComponentInlets=entry,first12aInlets=from12,zip=z,localUnanchoredRise=rise,
               worstFootBeforeUP=-3021-rise,physicalExitFloorXCells=sorted(cols),
               firstEndXLowerInclusive=3892,firstEndXUpperExclusive=3909,
               firstEndReadyFootLowerInclusive=-3033,firstEndReadyFootUpperExclusive=-3032,
               checkedCurtainPixels=tests,downProbeCases=down,hill=[3984,4016,-3080,-3016])
def scoped_arena(rs,geom):
    class UpperArena(Arena):
        def portals(self,n,f):
            for nn,k,v in super().portals(n,f):
                if nn=='end':
                    need(n=='12a' and k=='U','not the proven last gate')
                    if self.ray(n,f)>-3019:continue
                    yield nn,k,-3033
                else:yield nn,k,v
    ar=UpperArena(rs)
    for n in ('12','12z','12a'):
        q=ar.rules[n]
        q['body']=5
        q['budget']=5+(geom['zip']['maxTwoUpdates'] if n=='12a' else 0)
        need(n=='12a' or q['trackY']==0,'unpriced upward tracked mover')
        # Grant every slat an entire free lift over all feet capable of
        # touching it, including the drift/align and either standing height.
        seg=q['liftBands']+[[e['y']-2,e['y']+18] for e in rs[n]['entities'] if e['type']=='jumpThru']
        united=[]
        for l,h in sorted(seg):
            if united and l<=united[-1][1]:united[-1][1]=max(h,united[-1][1])
            else:united.append([l,h])
        q['liftBands']=united
    return ar

def terminal_price():
    # No new dash before the 12th unit-rate update. Give ANY old attack or
    # lift, ANY vx, fresh choice of upward controller impulse at every step.
    # Put the slat boost before the main upward allowance: this is favourable
    # even if a small preparatory climb move in the real order happens first.
    y=-3033;foot=[y]
    while y>-3080:
        y=min(y,max(-3049,y-1))-5;foot.append(y)
    need(len(foot)-1<12,'new dash might reach the early branch')
    return dict(optimisticFoot=foot,leastUpdates=len(foot)-1)
~~~~~~

<a id="src-graph-py"></a>
## graph.py

[回到本节](README.md)

~~~~~~python
"""Bellman inequalities on an outward foot-height projection, not a TAS search."""
from collections import deque
from heapq import heappush,heappop
from mapaudit import need
from motion import budget
INF=10**7
class Arena:
    def __init__(self,rs,unbounded=()):
        self.rs=rs;self.rooms=sorted(rs);self.rules={n:budget(r) for n,r in rs.items()}
        for n in unbounded:self.rules[n]=dict(self.rules[n],relaxedScript=True)
        self.sp={n:min(y for _,y in r['spawns']) for n,r in rs.items()}
    def lo(self,n):return self.rs[n]['y']-24
    def hi(self,n):
        r=self.rs[n];return r['y']+r['height']+32
    def bind(self,n,f):
        # At a continuing, bound-checked frame the true foot cannot be higher
        # than top-24. Grant arbitrarily deep falls the last height bucket.
        return min(self.hi(n),max(f,self.lo(n)))
    def ray(self,n,f):
        q=self.rules[n]
        if q['relaxedScript']:return -INF
        # Distance on the vertical line after collapsing lift bands to points.
        # Within each one we grant arbitrary instantaneous *upward* movement;
        # X and downward movement are always free. Y outside the bands costs
        # one pixel from the common per-update allowance each.
        rem=q['budget']
        for a,b in reversed(q['liftBands']):
            if f<=a:continue
            gap=max(0,f-b)
            if gap>rem:break
            rem-=gap;f=a
        return f-rem
    def arrival(self,n,f):
        # Donate a whole free native motion on entry. Also permit freely
        # choosing the highest original respawn and one free recovery update.
        return self.bind(n,self.ray(n,min(f,self.sp[n])))
    def portals(self,n,f):
        a=self.rs[n];ax,ay,aw,ah=[a[k] for k in ('x','y','width','height')]
        q=self.ray(n,f) # donate the update that requests the door too
        for nn in self.rooms:
            if nn==n:continue
            b=self.rs[nn];bx,by,bw,bh=[b[k] for k in ('x','y','width','height')]
            if ay<by+bh and by<ay+ah:
                v=max(q,ay,by)
                if v<=min(ay+ah,by+bh+8):
                    yield nn,'S',min(v,by+bh-2)
            if ax>=bx+bw or bx>=ax+aw:continue
            # Include both endpoints, and give a spare couple of pixels in
            # the target. h/2<=5.5. The lookup lies in B's half-open rectangle.
            v=max(q,by+12)
            if by<ay and v<=min(ay+8,by+bh+20):
                yield nn,'U',min(v,by+bh-6)
            if ay+ah<by+bh:
                yield nn,'D',max(ay+ah,by+12)
    def room_graph(self):
        return {n:sorted({nn for nn,_,_ in self.portals(n,self.lo(n))}) for n in self.rooms}
    def graph(self):
        nodes=[(n,f) for n in self.rooms for f in range(self.lo(n),self.hi(n)+1)]
        ix={s:i for i,s in enumerate(nodes)};edges=[None]*len(nodes);rev=[[] for s in nodes]
        for v,(n,f) in enumerate(nodes):
            # Stop at the first entry, not the chapter event. Positive-priced
            # motion and zero-priced downward closure are deliberately distinct.
            E=set()
            if n!='end':
                if f<self.hi(n):E.add((ix[n,f+1],0))
                E.add((ix[n,self.arrival(n,self.sp[n])],0))
                E.add((ix['1',self.lo('1')],0))
                E.add((ix[n,self.bind(n,self.ray(n,f))],1))
                for nn,_,vmin in self.portals(n,f):
                    E.add((ix[nn,self.arrival(nn,vmin)],37))
            edges[v]=sorted(E)
            for u,c in E:rev[u].append((v,c))
        return nodes,ix,edges,rev
def bfs(adj):
    d={'1':0};par={};q=deque(['1'])
    while q:
        v=q.popleft()
        for u in adj[v]:
            if u not in d:d[u]=d[v]+1;par[u]=v;q.append(u)
    seq=['end']
    while seq[-1]!='1':seq.append(par[seq[-1]])
    return d,seq[::-1]
def shortest(G,roots):
    d=[INF]*len(G);pq=[]
    for r in roots:d[r]=0;heappush(pq,(0,r))
    while pq:
        p,v=heappop(pq)
        if d[v]!=p:continue
        for u,c in G[v]:
            if p+c<d[u]:d[u]=p+c;heappush(pq,(p+c,u))
    return d
def bands(nodes,v):
    z={}
    for (n,f),a in zip(nodes,v,strict=True):
        s=z.setdefault(n,[])
        if s and s[-1][1]==f-1 and s[-1][2]==a:s[-1][1]=f
        else:s.append([f,f,a])
    return z
def measure(ar):
    adj=ar.room_graph();rd,path=bfs(adj)
    nodes,ix,E,R=ar.graph();start=ix['1',ar.lo('1')];ends=[i for i,(n,_) in enumerate(nodes) if n=='end']
    fw=shortest(E,[start]);bw=shortest(R,ends)
    lb=min(fw[i] for i in ends);need(lb==bw[start],'forward/backward mismatch')
    # Independently usable dual certificate, no optimal-suffix equality assumed.
    for v,es in enumerate(E):
        for u,c in es:
            need(fw[u]<=fw[v]+c and bw[v]<=bw[u]+c,'Bellman violation')
    d=dict(start=['1',ar.lo('1')],absorb='first entry into end',roomEdges=adj,
           firstDiscoveries=rd['end'],discoveryWitness=path,roomPotential=rd,
           firstEndSources=[n for n in ar.rooms if n!='end' and 'end' in adj[n]],
           pureDoorLower=37*rd['end'],heightLabels=len(E),heightEdges=sum(map(len,E)),
           forward=bands(nodes,fw),backward=bands(nodes,bw),firstEndLower=lb)
    return d
~~~~~~

<a id="src-mapaudit-py"></a>
## mapaudit.py

[回到本节](README.md)

~~~~~~python
"""Original 1A pack, static collision atlas, and motion-source inventory.
Read-only; the binary pack supplies optional attributes not in the JSON
export, and its real level order. No file from a prewritten TAS is used."""
import hashlib,json,struct,sys
from collections import Counter
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
KB=ROOT.parents[1]/'local/kb_views/<local-view>/reference/celeste-source/Celeste'
MAP=ROOT.parents[2]/'simulator/maps/1-ForsakenCity.bin'
SAVED=ROOT/'game/map/Celeste_1-ForsakenCity_A.json'
def need(b,msg):
    if not b:raise ValueError(msg)
def sh(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text(encoding='utf-8-sig'))
def pack():
    buf=MAP.read_bytes();i=0;table=[]
    def take(n):
        nonlocal i
        need(n>=0 and i+n<=len(buf),'truncated 1A pack');q=buf[i:i+n];i+=n;return q
    def byte():return take(1)[0]
    def i16():return struct.unpack('<h',take(2))[0]
    def txt():
        n=0
        for j in range(5):
            q=byte();n|=(q&127)<<(7*j)
            if q<128:return take(n).decode('utf-8')
        raise ValueError('bad .NET text length')
    def name():
        j=i16();need(0<=j<len(table),'unknown pack string');return table[j]
    def elem():
        t=name();a={}
        for _ in range(byte()):
            k=name();v=byte()
            if v==0:w=bool(byte())
            elif v==1:w=byte()
            elif v==2:w=i16()
            elif v==3:w=struct.unpack('<i',take(4))[0]
            elif v==4:w=struct.unpack('<f',take(4))[0]
            elif v==5:w=name()
            elif v==6:w=txt()
            elif v==7:
                b=take(i16());need(len(b)%2==0,'invalid tile runs')
                w=''.join(chr(c)*n for n,c in zip(b[::2],b[1::2],strict=True))
            else:raise ValueError('unknown field type')
            a[k]=w
        n=i16();need(n>=0,'bad children');return t,a,[elem() for _ in range(n)]
    hdr,pkg=txt(),txt();table=[txt() for _ in range(i16())];tree=elem()
    need(i==len(buf) and hdr=='CELESTE MAP' and pkg=='1-ForsakenCity','different original pack')
    return tree
def atlas():
    m=read(SAVED);by={r['name']:r for r in m['rooms']}
    tree=pack();ls=next(e for e in tree[2] if e[0]=='levels')[2]
    order=[];attrs={};F=set();V=set()
    for tag,a,ch in ls:
        # LevelData strips an editor prefix before exposing the session name.
        need(a['name'].startswith('lvl_'),'unexpected source room name')
        n=a['name'][4:];r=by[n];order.append(n);attrs[n]=a
        need(tag=='level' and (a['x'],a['y'],a['width'],180 if a['height']==184 else a['height'])==
             tuple(r[k] for k in ('x','y','width','height')),'mismatching room bounds')
        need(a['x']%8==a['y']%8==0,'use original signed tile division')
        for field in ('entities','triggers'):
            children=next(k[2] for k in ch if k[0]==field)
            def record(t,b,kids):
                return (t,b['id'],a['x']+b['x'],a['y']+b['y'],b.get('width',0),b.get('height',0),
                        tuple((a['x']+node['x'],a['y']+node['y']) for _,node,_ in kids))
            got=sorted(record(t,b,kids) for t,b,kids in children if t!='player')
            want=sorted((e['type'],e['id'],e['x'],e['y'],e.get('width',0),e.get('height',0),
                         tuple(map(tuple,e.get('nodes',[])))) for e in r[field])
            need(got==want,('object mismatch',n,field))
            if field=='entities':
                pp=sorted((a['x']+b['x'],a['y']+b['y']) for t,b,_ in children if t=='player')
                need(pp==sorted(map(tuple,r['spawns'])),('spawn mismatch',n))
        w,h=(a['width']+7)//8,(a['height']+7)//8;x,y=a['x']//8,a['y']//8
        raw=next(c[1].get('innerText','') for c in ch if c[0]=='solids').splitlines()
        for j in range(h):
            for i in range(w):
                v=(j<len(raw) and i<len(raw[j]) and raw[j][i]!='0')
                need(v==(r['solids'][j][i]!='.'),'tile export differs from pack')
                if v:F.add((x+i,y+j))
                elif j<len(raw) and i<len(raw[j]):F.discard((x+i,y+j))
                V.add((x+i,y+j))
    need(len(set(order))==len(order)==len(by)==38,'bad room set')
    # These flags are relevant to the bound and controller audit.
    for n,a in attrs.items():
        need(a.get('windPattern','None')=='None' and not a.get('underwater',False) and
             not a.get('space',False) and not a.get('dummy',False),'unexpected physics: '+n)
    filler=[tuple(8*b[k] for k in ('x','y','w','h'))
            for _,b,_ in next(e[2] for e in tree[2] if e[0]=='Filler')]
    need(filler==list(map(tuple,m['filler'])),'filler mismatch')
    for x,y,w,h in filler:
        for i in range(x//8,(x+w+7)//8):
            for j in range(y//8,(y+h+7)//8):V.add((i,j));F.add((i,j))
    for n in order:
        r=by[n];x,y=r['x']//8,r['y']//8;w,h=(r['width']+7)//8,(r['height']+7)//8
        for i in range(x,x+w):
            for j,d in ((y,-1),(y+h-1,1)):
                if (i,j) not in F:V.update((i,j+d*k) for k in range(1,8))
    def side(i,j,di,dj):
        solid=(i,j) in F
        for k in (1,2,3):
            z=(i+k*di,j+k*dj)
            if z in V:break
            if solid:F.add(z)
            else:F.discard(z)
    for n in order:
        r=by[n];x,y=r['x']//8,r['y']//8;w,h=(r['width']+7)//8,(r['height']+7)//8
        for i in range(x,x+w):side(i,y,0,-1);side(i,y+h-1,0,1)
        for j in range(y-4,y+h+4):side(x,j,-1,0);side(x+w-1,j,1,0)
    return m,by,attrs,F
def verify(M,attrs,F):
    count=0;rooms=[]
    for p in sorted((ROOT/'fork1/race_resume').glob('*.state')):
        g=read(p).get('solids')
        if not g:continue
        ox,oy=g['origin']
        need(g['cellWidth']==g['cellHeight']==8 and ox%8==oy%8==0,'unaligned raw grid')
        for j,row in enumerate(g['rows']):
            for i,v in enumerate(row):
                q=(ox//8+i,oy//8+j)
                need(((q in F)==(v=='1')),('solid atlas mismatch',p.name,q))
                count+=1
        rooms.append(p.stem)
    need(len(rooms)==20 and count==34399,'native grid coverage changed')
    return dict(packSHA=sh(MAP),mapSHA=sh(SAVED),nativeSnapshots=rooms,nativeTileChecks=count,
                verifiedPhysicsFlags=len(attrs),staticSolidCells=len(F),
                entityTypes=sorted({e['type'] for r in M['rooms'] for e in r['entities']}))
if __name__=='__main__':
    m,rs,at,f=atlas();print(verify(m,at,f))
~~~~~~

<a id="src-motion-py"></a>
## motion.py

[回到本节](README.md)

~~~~~~python
"""One-sided enclosure at the next native bounds query (no bound on vx).
The price graph is deliberately more capable than a player; see README."""
from mapaudit import KB,ROOT,need,sh
SPECIAL={'1','6zb','11z','11','s1'}
BODY=32  # 10 primary +2 grab +1 slat drift +4 side-corner +1 roof, rounded up
def budget(r):
    es=r['entities'];n=r['name']
    zz=[e for e in es if e['type']=='zipMover'];ss=[e for e in es if e['type']=='spring']
    falls=[e for e in es if e['type']=='fallingBlock']
    need(all(len(e.get('nodes',[]))==1 for e in zz),'expected one-endpoint zip')
    dy=max([0]+[abs(e['nodes'][0][1]-e['y']) for e in zz])
    slatYs=[e['y'] for e in es if e['type']=='jumpThru'];slats=len(slatYs)
    need(all(y%8==0 for y in slatYs),'a second rising slat snap might now fit')
    # A spring can ride an upward zip. A falling block cannot take it higher.
    # On any positional upward push, current and requested feet are near the
    # solid or above its *lower* face, not an arbitrary stored velocity.
    zband=[(min(e['y'],e['nodes'][0][1])-12,max(e['y'],e['nodes'][0][1])+e['height']+20) for e in zz]
    fband=[(e['y']-12,10**7) for e in falls]
    sband=[(e['y']-dy-12,10**7 if falls else e['y']+dy+20) for e in ss]
    spans=[]
    for lo,hi in sorted(zband+fband+sband):
        if spans and lo<=spans[-1][1]:spans[-1][1]=max(hi,spans[-1][1])
        else:spans.append([lo,hi])
    # Remembered ClimbHop solid can move a detached player one more time.
    # Use its ENTIRE excursion, not an estimate of the velocity of the zip.
    # All the static tops are on the eight-pixel lattice. Aligning up by <=6
    # cannot then align to another top eight pixels higher in the same loop.
    a=BODY+6*bool(slats)+(dy+2 if dy else 0)
    return dict(relaxedScript=n in SPECIAL,body=BODY,slats=slats,trackY=dy,
                budget=a,liftBands=spans)
def loaded_spawns(rs,F):
    count=0;over=0
    def near(x1,y1,w1,h1,x2,y2,w2,h2):
        return x1<x2+w2 and x2<x1+w1 and y1<y2+h2 and y2<y1+h1
    for n,r in rs.items():
        if n in SPECIAL:continue
        for x,y in r['spawns']:
            count+=1
            need(r['y']+11<=y<r['y']+r['height'] and
                 r['x']+4<=x<=r['x']+r['width']-4,'spawn outside')
            for j in range((y-11)//8,(y-1)//8+1):
                for i in range((x-4)//8,(x+3)//8+1):
                    need((i,j) not in F,('embedded spawn',n,x,y))
            for e in r['entities']:
                t=e['type'];xx,yy=e['x'],e['y'];w,h=e.get('width',0),e.get('height',0)
                if t in ('zipMover','fallingBlock'):
                    # Union of physical body and its one-pixel rider probes.
                    need(not near(x-5,y-11,10,12,xx,yy,w,h),('spawn mover',n,x,y,t))
                if t=='spring':need(not near(x-4,y-11,8,11,xx-8,yy-6,16,6),('spawn spring',n))
                if t=='jumpThru':
                    need(not near(x-4,y-11,8,11,xx,yy,w,8),('spawn inside slat',n))
                    over+=int(near(x-4,y-10,8,11,xx,yy,w,8))
    return dict(spawns=count,restingOnSlat=over)
def source_basis():
    # Pin the ORIGINAL implementation used for the paper-to-game part.
    # These are tripwires for code drift, not an automatically extracted model.
    fs={
    'LevelData':['Bounds.Height == 184','Bounds.Height = 180','Substring(4)'],
    'LevelLoader':['virtualMap2','Level.SolidsData = virtualMap2;', "c = '1';"],
    'Player':['Engine.DeltaTime, onCollideV','liftSpeed.Y = -130f','Speed.Y *= 0.2f;',
       'Speed.Y = Math.Min(Speed.Y, varJumpSpeed)','Speed.Y = -160f;','Speed.Y = -105f;',
       'Speed += LiftBoost;','Speed.Y = Calc.Approach(Speed.Y, num','speed.X = beforeDashSpeed.X;',
       'MoveVExact((int)vector.Y)','forceMoveXTimer = 0f;','climbHopSolid = null;',
       'MoveV(-40f * Engine.DeltaTime)','MoveVExact(-i)','Bottom - entity.Top <= 6f',
       'TrySquishWiggle(data, 3, 5)','MoveV(fromY - Bottom)','MoveVExact(i * num)',
       'Position = cassetteFlyCurve.End','deadOffset = Vector2.Lerp(from, Vector2.Zero',
       'new Hitbox(8f, 11f','StateMachine.State = 21;'],
    'Actor':['Vector2 targetPosition = Position + Vector2.UnitY * moveV;',
       'Position = data.TargetPosition + vector2;','(int)Math.Round(movementCounter.Y)'],
    'Solid':['entity.MoveVExact(moveV, entity.SquishCallback, this)','player.MoveV(1f);','GetRiders();'],
    'FallingBlock':['MoveVCollideSolids(speed * Engine.DeltaTime','PlayerFallCheck()'],
    'Platform':['MoveToX(position.X);','MoveToY(position.Y);'],
    'ZipMover':['Vector2.Lerp(start, target, percent)','Vector2.Lerp(target, start, Ease.SineIn(at))',
       'if (!HasPlayerRider())'],
    'Spring':['player.SuperBounce(Top);','new Hitbox(16f, 6f, -8f, -6f)'],
    'NPC':['player.StateMachine.State = 11;'],
    'Cassette':['player.StartCassetteFly(nodes[1], nodes[0])'],
    'HeartGem':['player.PointBounce(Center)','Engine.TimeRate = 0.5f;'],
    'Level':['while (direction.X != 0f && playerTo.Y >= (float)Bounds.Bottom)',
       'dirPad = direction * 12f;','player.Top = bounds.Top - 24;',
       'player.Position + Vector2.UnitY * 4f','if (!Completed && TimerStarted)',
       'Session.LevelData.Spawns.ClosestTo(to)']}
    result={}
    for n,keys in fs.items():
        p=KB/(n+'.cs');s=p.read_text(encoding='utf-8-sig')
        need(all(k in s for k in keys),('source changed',n,[k for k in keys if k not in s]));result[n]=sh(p)
    for n in ('Monocle/Engine','Monocle/EntityList','Monocle/Ease','Monocle/Grid','Monocle/Collider',
              'Celeste/JumpThruPlatform','Celeste/JumpThru','Celeste/CrumblePlatform','Celeste/SolidTiles',
              'Celeste/DashBlock','Celeste/Input'):
        result[n]=sh(KB.parent/(n+'.cs'))
    ep=ROOT.parents[2]/'Everest/Celeste.Mod.mm/Patches'
    for n in ('Player','Level','LevelData','LevelLoader','MapData','Solid','Platform','Actor'):
        result['Everest/'+n]=sh(ep/(n+'.cs'))
    need('Session.Area.GetLevelSet() == "Celeste"' in (ep/'Level.cs').read_text() and
         '((double) toY - Position.Y - movementCounter.Y)' in (ep/'Platform.cs').read_text(),
         'review vanilla transition or FNA MoveTo differences')
    return result
~~~~~~
