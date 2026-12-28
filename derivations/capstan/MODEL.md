# capstan · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Capstan.lean](Capstan.lean)

- [Bounds.lean](#src-bounds-lean)
- [caproot.py](#src-caproot-py)
- [check_capstan.py](#src-check-capstan-py)
- [drum.cpp](#src-drum-cpp)
- [framebook.py](#src-framebook-py)
- [leads.py](#src-leads-py)
- [portals.py](#src-portals-py)
- [pulley.py](#src-pulley-py)
- [rightful.py](#src-rightful-py)
- [shaftlaw.py](#src-shaftlaw-py)
- [turns.py](#src-turns-py)

<a id="src-bounds-lean"></a>
## Bounds.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
namespace Capstan
abbrev Grid := List (List Nat)
def cell (r : Grid) (b k : Nat) := (r.getD b []).getD k 0
-- true = the banks of 8b; false = 7.
def goal (w : Bool) := if w then 1898500 else 1666500
def pay (w : Bool) (h : Nat) :=
  if w then (if 1871500 ≤ h then min h 1872500 else 0) else min h 1592500
def quant (m h : Nat) := max h (min m (((h+500)/1000)*1000))
def snap (w : Bool) (h : Nat) :=
  if w then (if 1871500 ≤ h then max h 1872000 else h) else quant 1592000 h
def pad (w : Bool) (h : Nat) :=
  if w then (if 1867500 ≤ h then min (h+4001) 1872500 else 0)
  else min (h+4001) 1592500
def gift (s h : Nat) := if s ≤ h+500 then s else 0
def ribs (h : Nat) : List Nat → Nat
  | [] => h
  | s :: l => max (gift s h) (ribs h l)
def bump (w : Bool) (h : Nat) :=
  if w then ribs h [1798000,1803000,1806000,1811000,1838000,1843000,1846000,1851000,1854000,1859000]
  else max (quant 1555000 h) (ribs h [1582000,1587000,1590000,1595000,1598000,1603000,1606000,1611000,1614000,1619000])
def body (w : Bool) (k i h : Nat) :=
  let u := snap w h
  if 2 ≤ i then u else
    if 20 ≤ k then bump w (u+2667) else
      max (pad w u) (bump w (u + if k%2=1 ∨ i%2=1 then 2830 else 4001))
def takeoff (w : Bool) (k i h : Nat) :=
  let u := if i%2=1 then pay w h else h
  if u=0 then 0 else body w k i u
-- code 2*age + stock. Operation bit 0 buys a charge, bit 1 fires.
def edges (k : Nat) : List (Nat × Nat) :=
  if k=23 then [(23,0),(0,2)] else
  if k=22 then [(22,0),(23,1),(0,3)] else
  if 10 ≤ k ∧ k%2 = 0 then [(k+2,0),(k+3,1)] else [(k+2,0)]
theorem quantMono {x y : Nat} (h : x ≤ y) (m : Nat) : quant m x ≤ quant m y := by
  unfold quant; omega
theorem snapMono {x y : Nat} (h : x ≤ y) (w : Bool) : snap w x ≤ snap w y := by
  cases w
  · exact quantMono h _
  · simp only [snap, if_true]; split <;> split <;> omega
theorem padMono {x y : Nat} (h : x ≤ y) (w : Bool) : pad w x ≤ pad w y := by
  unfold pad; split
  · split <;> split <;> omega
  · omega
theorem ribMono {x y : Nat} (h : x ≤ y) (a : List Nat) : ribs x a ≤ ribs y a := by
  induction a with
  | nil => exact h
  | cons p a ih =>
    rw [ribs,ribs]
    unfold gift; split <;> split <;> omega
theorem joinMono {a b c d : Nat} (h : a ≤ b) (s : c ≤ d) : max a c ≤ max b d := by omega
theorem bumpMono {x y : Nat} (h : x ≤ y) (w : Bool) : bump w x ≤ bump w y := by
  unfold bump; split
  · exact ribMono h _
  · exact joinMono (quantMono h _) (ribMono h _)
theorem bodyMono {x y : Nat} (h : x ≤ y) (w : Bool) (k i : Nat) :
    body w k i x ≤ body w k i y := by
  have u := snapMono h w
  unfold body; dsimp only
  split
  · exact u
  split
  · exact bumpMono (Nat.add_le_add_right u _) w
  · exact joinMono (padMono u w) (bumpMono (Nat.add_le_add_right u _) w)
theorem monotone {x y : Nat} (h : x ≤ y) (w : Bool) (k i : Nat) :
    takeoff w k i x ≤ takeoff w k i y := by
  have h₀ : pay w x ≤ pay w y := by
    unfold pay; split
    · split <;> split <;> omega
    · omega
  have u : (if i%2=1 then pay w x else x) ≤ (if i%2=1 then pay w y else y) := by split <;> omega
  unfold takeoff; dsimp only
  by_cases t : (if i%2=1 then pay w x else x) = 0
  · rw [if_pos t]; omega
  have q : (if i%2=1 then pay w y else y) ≠ 0 := by omega
  rw [if_neg t,if_neg q]
  exact bodyMono u w k i
inductive Can (w : Bool) : Nat → Nat → Nat → Prop where
  | done {k h : Nat} : goal w ≤ h → Can w 0 k h
  | more {k h i j u n : Nat} : (j,i) ∈ edges k → u ≤ takeoff w k i h →
        Can w n j u → Can w (n+1) k h

def check (w : Bool) (r : Grid) (d : Nat) :=
  (List.range (d+1)).all fun b => (List.range 24).all fun k =>
    decide (cell r b k ≤ goal w) &&
    (if b=0 then true else (edges k).all fun e =>
      decide (e.1 < 24 ∧ takeoff w k e.2 (cell r b k - 1) < cell r (b-1) e.1))
theorem backward {w : Bool} {r : Grid} {d n k h : Nat}
    (verified : check w r d = true) (p : Can w n k h)
    (valid : k < 24) {b : Nat} (s : n ≤ b) (lim : b ≤ d) : cell r b k ≤ h := by
  have test (t j : Nat) (a : t ≤ d) (e : j < 24) :=
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp
      (List.all_eq_true.mp verified t (List.mem_range.mpr (by omega))) j (List.mem_range.mpr e))
  induction p generalizing b with
  | done f => exact Nat.le_trans (of_decide_eq_true (test b _ lim valid).1) f
  | @more k h i j u n mem small _ ih =>
    have pass := (test b k lim valid).2
    rw [if_neg (by omega)] at pass
    have step := of_decide_eq_true (List.all_eq_true.mp pass (j,i) mem)
    have q := ih step.1 (b:=b-1) (by omega) (by omega)
    apply Nat.le_of_not_lt
    intro bad
    have a : h ≤ cell r b k - 1 := by omega
    exact Nat.not_le_of_lt step.2 (Nat.le_trans q (Nat.le_trans small (monotone a w k i)))

def above (r : Grid) (n x : Nat) :=
  (List.range 24).all fun k => decide (x < cell r n k)
theorem reject {w : Bool} {r : Grid} {d k h n x t : Nat}
    (ok : check w r d = true) (p : Can w t k h) (j : k < 24) (u : h ≤ x)
    (g : n ≤ d) (v : above r n x = true) : n < t := by
  have m := of_decide_eq_true (List.all_eq_true.mp v k (List.mem_range.mpr j))
  by_cases b : t ≤ n
  · exact False.elim (Nat.not_le_of_lt m (Nat.le_trans (backward ok p j b g) u))
  · omega
end Capstan
~~~~~~

<a id="src-caproot-py"></a>
## caproot.py

[回到本节](README.md)

~~~~~~python
"""Static first-disagreement clocks. Only immutable terrain and proofs as inputs."""
from pathlib import Path
import sys
M=Path(__file__).resolve().parent
sys.path.insert(0,str(M.parent/'gantry'))
from quay import *
def grid7(folder):
    _,r,a,F=atlas()
    z=r['7'];x,y=2536,-1672
    need([z[p] for p in ('x','y','width','height','spawns')]==[x,y,320,216,[[2600,-1480]]],'7 world')
    need(not z['triggers'] and a['7']['windPattern']=='None' and not a['7'].get('space',False),'7 fields')
    need(all(e['type'] in ('wire','strawberry','jumpThru','fallingBlock') or e['type'].startswith('spikes')
             for e in z['entities']),'7 mechanics')
    b=[[e['x']-x,e['y']-y,e['width'],5] for e in z['entities'] if e['type']=='jumpThru']
    rocks=[[e['x']-x,e['y']-y,e['width'],e['height']] for e in z['entities'] if e['type']=='fallingBlock']
    need(b==[[56,192,24,5],[120,184,8,5]]and rocks==[[152,160,32,24],[184,80,16,32]],'7 devices')
    def st(v):return str(len(v))+' '+' '.join(str(k)for row in v for k in row)
    a=['1 2536 -1672 60 76 211 64 192 0 0',st(b),'0','0','0']
    U=set(F)
    for i,j,w,h in rocks:U|=box(x+i,y+j,w,h)
    need(len(U-F)==20,'rock tiles')
    for j in range(-3,34):a.append(''.join('1' if (x//8+i,y//8+j)in U else '0' for i in range(-3,43)))
    p=folder/'seven';p.write_bytes(('\n'.join(a)+'\n').encode())
    return p
def code7():
    s=monitor();s=s[:s.index('    void probes(')]+'};\n'
    for a,b in [('Y=216','Y=248'),('string,33','string,37'),('if(f>195||','if(f>231||')]:
        need(s.count(a)==1,('seven anchor',a))
        s=s.replace(a,b)
    return s
def make(p):
    inc=p/'seven.inc';inc.write_bytes(code7().encode());e=p/'drum'
    g=grid7(p);f=M/'drum.cpp'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,f,'-o',e,capture=False)
    return e,g,[sh(q)for q in (inc,g,f)]
def sample(a,s):
    now=time.monotonic()
    try:z=wsl(a[0],a[1],*s.split(','))
    except subprocess.CalledProcessError as e:
        print(e.stdout,e.stderr,flush=True);raise
    rows=[list(map(int,q.split()))for q in z.splitlines()]
    h=rows.pop(0)
    print(s,h,rows[-1],round(time.monotonic()-now,2),flush=True)
    return dict(key=s,source=a[2],header=h,rows=rows)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=M)as tmp:
        a=make(Path(tmp))
        for s in sys.argv[1:]:
            u=sample(a,s)
            for z in u['rows']:
                if not z[0]%10:print(z,flush=True)
~~~~~~

<a id="src-check-capstan-py"></a>
## check_capstan.py

[回到本节](README.md)

~~~~~~python
"""Read-only verifier by default. Run framebook.py first to recompute the large grid searches."""
from caproot import *
import leads,portals,pulley,framebook,turns,shaftlaw,rightful
import argparse,copy
for mod in leads,portals,pulley,framebook,turns,shaftlaw,rightful:
    need(Path(mod.__file__).resolve().parent==M,'shadowed module')
def parents():
    g=cert('gantry')
    links=dict(**g['parents'],gantry=sh(T/'certificate.json'))
    for k,t in links.items():need(sh(P/k/'certificate.json')==t,('ancestor',k))
    for group,key in [('gantry','files'),('thimble','files'),('runnel','files'),('reed','files'),
                      ('portcullis','files'),('flume','files'),('portico','sources'),('baton','code')]:
        for k,t in cert(group)[key].items():need(sh(P/group/k)==t,('ancestor code',group,k))
    need(g['bill']['lower']==1857 and g['bill']['west']==1980 and g['bill']['first9']==1213,'predecessor')
    return links
def tests(s,book,c,h,side,arms,b):
    bad={}
    def trap(k,t,f):
        try:f()
        except ValueError as e:
            need(t in str(e),('different rejection',k,str(e)));bad[k]=str(e)[:100];return
        raise ValueError('accepted '+k)
    for name,i,j,v,expected in [('east',68,9,1,'earlier roof'),('wall',21,1,0,'earlier sensor'),
                 ('east',18,11,1506,'hop gate'),('cold',46,12,0,'hop gate')]:
        w=copy.deepcopy(book);w[name]['rows'][i][j]=v
        trap(name+':'+str(i+1),expected,lambda: leads.inventory(s,w))
    u=copy.deepcopy(book)
    u['east']['source'][1]='external'
    trap('map','command',lambda:leads.inventory(s,u))
    z=copy.deepcopy(arms);z['minOther']-=1
    trap('cheaper loop','truncation',lambda:turns.charge(h,z))
    z=copy.deepcopy(b);z['west']=2193
    trap('late truncation','ordinary',lambda:turns.signatures(z))
    alt=copy.deepcopy(side);alt['total']-=1
    trap('red underestimate','shorter circuit',lambda:turns.orbits(h,alt))
    alt=[h[0]-1]+h[1:]
    trap('cheap 7','shorter circuit',lambda:turns.orbits(alt,side))
    nohold=leads.marked(c,book,14)['body']
    both=copy.deepcopy(c)
    # Just change its sensor. Avoid using shorter control runs to certify a roof.
    both['east']=list(c['east']);both['east'][2]=c['joint'][2]
    joint=leads.marked(both,book,15)['body']
    q=[pulley.verify(7,1510000)[0],pulley.verify(7,1510000,True)[0],
       pulley.verify(7,1597152)[0],pulley.verify(7,1597153)[0],
       leads.eight(1796818)['body'],leads.eight(1796819)['body'],leads.rail(35)['peak']]
    need(nohold==68 and joint==68 and q==[46,47,22,21,35,34,1901],'sensitivity')
    return dict(caught=bad,shortWait=nohold,earlySecond=joint,edge=q)
def verify(write=False):
    links=parents();tm=portals.timer();cuts=portals.geom()
    book={k:read(framebook.dest(k))for k in framebook.jobs}
    with tempfile.TemporaryDirectory(dir=M)as d:
        p=Path(d);s=make(p)[-1]
        c=leads.inventory(s,book)
        x=leads.marked(c,book,tm['firstMove']);y=leads.eight()
        h=[x['body'],42,y['body']]
        side=turns.red();arms=turns.orbits(h,side);b=turns.charge(h,arms)
        bounds=turns.signatures(b)
        bad=tests(s,book,c,h,side,arms,b)
        print('local',h,b['mid'],b['lower'],b['west'],len(bad['caught']),flush=True)
        q=rightful.chapter();j=rightful.local('7',q)
        r=rightful.checks(p,j)
        extra=rightful.local('8b',q)[0]
        src=cert('gantry')['checks']['sources']
        need([src[2],src[0],src[3]]==j[0]['src'][:3]and
             j[0]['fee']==94 and list(j[0]['motors'].values())==[44,83]and
             [r[k]for k in ['pairs','distinct','counts','main']]==[986,180,[1664,1135,31,484,0],94],'real data')
        print('contrast',r['pairs'],r['counts'],flush=True)
    logic=shaftlaw.check(write)
    files='caproot.py drum.cpp framebook.py portals.py pulley.py leads.py turns.py rightful.py shaftlaw.py Bounds.lean Capstan.lean check_capstan.py'.split()
    files.extend(framebook.dest(k).name for k in framebook.jobs)
    return dict(files={k:sh(M/k)for k in files},parents=links,logic=logic,fields=cuts,physics=tm,
       calendar=c,seven=x,zipper=y,westPath=side,detours=arms,bill=b,strict=bounds,adverse=bad,
       comparisons=[j[0],extra,r],advancedGame=False)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--write',action='store_true')
    q=a.parse_args();v=verify(q.write)
    out=(json.dumps(v,ensure_ascii=False,indent=1)+'\n').encode()
    path=M/'certificate.json'
    if q.write:path.write_bytes(out)
    need(path.read_bytes()==out,'certificate mismatch')
    print('verified',v['bill']['ms'],v['bill']['westMs'],len(v['logic']),len(v['adverse']['caught']))
~~~~~~

<a id="src-drum-cpp"></a>
## drum.cpp

[回到本节](README.md)

~~~~~~cpp
#include "seven.inc"
struct Meter{
    int t=0,r=0,s=0,north=0,east=0,first=0,crest=0,well=0,front=0;
    long long events=0;
    int hop1=0,hop2=0,ok1=0,ok2=0;
    int heights[2]={};
} g;
static bool hit(int stage,int key,A){
    if(stage||!g.t)return false;
    int x=key%W+2536,h=1672-key/W%Y;
    int q=key/N;
    {
        if(!g.hop1&&(x==2684||x==2724)&&h>=1506&&h<1512)g.hop1=g.t;
        if(!g.hop2&&(x==2716||x==2740)&&h>=1586&&h<1592)g.hop2=g.t;
        if(normal(q)&&rate(q)<=3){
            if((x==2684||x==2724)&&h>=1506&&h<1512){
                if(!g.ok1)g.ok1=g.t;
                g.heights[0]=max(g.heights[0],h);
            }
            if((x==2716||x==2740)&&h>=1586&&h<1592){
                if(!g.ok2)g.ok2=g.t;
                g.heights[1]=max(g.heights[1],h);
            }
        }
    }
    g.north=max(g.north,h);
    g.east=max(g.east,x);
    g.events++;
    if(!g.r&&(((x==2684||x==2724)&&1478<=h&&h<1512)||(x>=2685&&x<=2723&&h==1512)))g.r=g.t;
    if(!g.s&&(((x==2716||x==2740)&&1550<=h&&h<1592)||(x>=2717&&x<=2739&&h==1592)))g.s=g.t;
    if(!g.first&&x>=2684&&x<=2724&&h==1512)g.first=g.t;
    if(!g.crest&&x>=2716&&x<=2740&&h==1592)g.crest=g.t;
    if(x>=2716&&x<=2732)g.well=max(g.well,h);
    if(x>=2684)g.front=max(g.front,h);
    return false;
}
int main(int argc,char**argv){
    require(argc==5,"map class n mode");ifstream src(argv[1]);Map m;m.read(src);
    int n=atoi(argv[3]),mode=atoi(argv[4]);char lane=argv[2][0];
    require(m.bx==2536&&m.by==-1672&&n<=108&&mode>=0,"map");
    auto ptr=make_unique<Game>(m,n,mode);Game& a=*ptr;
    a.start.exact=a.prepared.exact=a.swept.exact=(mode&262144);
    a.prepared.stage=1;a.swept.stage=2;
    A z{};z.clk=1;z.rx=z.lx=z.cred=500;z.lease=12;
    if(lane=='R'){
        z.clk=12;a.start.add(adr(m.sx,m.sy,1),z);
    }else{
        if(lane!='W')z.attack=18;
        if(lane!='A'){z.saveL(INF);z.saveR(INF);}
        for(int i=m.left;i<=m.right;i++)a.start.add(adr(i,m.foot,36),z);
    }
    vector<array<int,13>> out;
    while(a.tick<n&&!a.won){
        g.t=a.tick+1;
        a.advance();
        out.push_back({g.t,g.r,g.s,g.north,g.east,g.first,g.crest,g.well,g.front,a.won,int(a.start.list.size()),g.heights[0],g.heights[1]});
    }
    cout<<int(lane)<<" "<<n<<" "<<mode<<" "<<a.rows<<" "<<g.events<<" "<<g.hop1<<" "<<g.hop2<<" "<<g.ok1<<" "<<g.ok2<<endl;
    for(auto &v:out){for(int k:v)cout<<k<<' ';cout<<endl;}
}
~~~~~~

<a id="src-framebook-py"></a>
## framebook.py

[回到本节](README.md)

~~~~~~python
"""Regenerate the physical prefixes. Default: compare and do not replace."""
from caproot import *
import argparse
jobs={'east':'A,76,393248','wall':'W,76,393248','cold':'R,48,393248',
      'joint':'B,56,393248','wide':'A,50,32'}
def dest(k):return M/('scan-'+k+'.json')
def run(tags,write=False):
    with tempfile.TemporaryDirectory(dir=M)as tmp:
        a=make(Path(tmp))
        for tag in tags:
            z=sample(a,jobs[tag])
            raw=(json.dumps(z,indent=1)+'\n').encode()
            if write:dest(tag).write_bytes(raw)
            else:need(dest(tag).read_bytes()==raw,('reproduction',tag))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('names',nargs='*')
    t=p.parse_args();run(t.names or list(jobs),t.write)
~~~~~~

<a id="src-leads-py"></a>
## leads.py

[回到本节](README.md)

~~~~~~python
"""Price every first difference with the 7 static body, and both 8b routes."""
from caproot import *
import framebook,pulley
from functools import lru_cache
def inventory(sources,records):
    need(set(records)==set(framebook.jobs),'ledger missing')
    observed={}
    for k,v in records.items():
        lane,h,mode=v['key'].split(',')
        head=v['header'];q=v['rows']
        need(v['source']==sources and framebook.jobs[k]==v['key'] and
             head[:3]==[ord(lane),int(h),int(mode)],'command')
        need([r[0] for r in q]==list(range(1,len(q)+1)) and
             all(len(r)==13 and not r[9]for r in q[:-1]),'earlier roof')
        a=q[-1]
        need(len(q)==int(h) or len(q)<int(h)and a[9],'short scan')
        for i in [1,2,5,6]:
            need(all(r[i]==(0 if r[0]<a[i] else a[i]) for r in q),'earlier sensor')
        for i in (11,12):
            need([r[i]for r in q]==sorted(r[i]for r in q)and head[i-4]==next(
                r[0]for r in q if r[i]),'hop gate')
        observed[k]=a[:3]+[a[9]]+head[5:]
    need(observed=={'east':[74,18,33,1,19,45,21,47], 'wall':[76,14,33,1,19,46,22,48],
       'cold':[48,12,28,0,14,40,15,42], 'wide':[50,18,34,0,20,45,21,48],
       'joint':[56,12,32,0,17,44,20,47]},'scan contract')
    return observed
@lru_cache(None)
def suffix(h,normal=False):return pulley.verify(7,h,normal)
def marked(seen,records,delay):
    # Static room to first marked edge. A pointer is marked on creation,
    # not when it first moves someone. A newly occupied or vacated volume
    # marks a four-pixel strip before OR after the potentially affected read.
    work={}
    for k in ('east','wall','cold'):
        last,a,b,win,*_=seen[k]
        rows=records[k]['rows']
        visits=[['still',last+1-win,0,last+1-win]]
        for i,(base,t)in enumerate(((1512,a),(1592,b))):
            high=1000*(base+4)+500
            v=suffix(high)
            visits.append(['strip'+str(i),t+delay-1,high,t+delay-1+v[0],v])
            old=0
            for r in rows:
                h=r[11+i]
                if h==old:continue
                old=h
                # From the latest possible slip height, give the hop
                # two pixels plus the full half and then round up.
                y=(h+3)*1000
                u=suffix(y,True)
                visits.append(['hop'+str(i),r[0]+1,y,r[0]+1+u[0],u])
        price=min(z[3]for z in visits)
        work[k]=dict(first=price,visits=visits,charged=price+(28-2 if k=='cold'else 0))
    cost=min(v['charged']for v in work.values())
    return dict(scopes=work,body=cost)
def rail(n):
    from80=cert('baton')['rails']['phases']['80'][1]
    need(len(from80)==31 and from80==sorted(from80) and from80[0]==0,'rail')
    x=[]
    for j in range(10,n+1):
        a=from80[max(0,j-15)];b=from80[max(0,min(j+12,n)-15)]
        x.append([j,a,b,5*(n+1-j),1766+a+b+5*(n+1-j)])
    return dict(days=x,peak=max(r[-1]for r in x))
def eight(height=1794500):
    u=rail(34)
    need(u['peak']==1896 and u['peak']<1899,'rider')
    p=pulley.verify(88,height)
    return dict(car=u,dry=p,returning=28-2+21,body=min(3+p[0],35,28-2+21))
if __name__=='__main__':
    y={k:read(framebook.dest(k))for k in framebook.jobs}
    a=inventory(y['east']['source'],y)
    for d in (15,14):
        b=marked(a,y,d)
        for k,q in b['scopes'].items():print(d,k,q['charged'],[x[3]for x in q['visits']])
    p=eight();print(p['dry'],p['body'])
~~~~~~

<a id="src-portals-py"></a>
## portals.py

[回到本节](README.md)

~~~~~~python
"""Surface and timing preconditions; nothing is sampled from a solution."""
from caproot import *
from fractions import Fraction as Rat
import physical,rails,struct,pulley
def f32(n):return struct.unpack('f',struct.pack('f',float(n)))[0]
def timer():
    src=physical.anchors()
    need(src==cert('gantry')['physical']['anchors'],'controller')
    t=cert('spindle')
    need(t['timing']['waits']==[6,9,10,12,30],'clock')
    dt=f32(Rat(cert('switchback')['physics']['dt']))
    need(dt==t['timing']['dt'],'tick unit')
    a=f32(.2);rem=[a]
    while a>0:
        a=f32(a-dt);rem.append(a)
    speed=0;shift=0;top=[]
    for i in range(3):
        speed=f32(speed+f32(500*dt))
        shift=f32(shift+f32(speed*dt))
        top.append([speed,shift,round(shift)])
    need(len(rem)==13 and [z[-1]for z in top]==[0,0,1],'first movement')
    # Sum with the Y residual and rounding of a single float update.
    prices=[]
    for u,d in [(120,2001),(160,2667),(170,2834),(240,4001)]:
        pay=Rat(f32(u*dt))+Rat(1,2**18)
        need(pay<=Rat(d,1000),'rounding budget')
        prices.append([u,str(pay),d])
    need(Rat(f32(169.706*dt))+Rat(1,2**18)<Rat(2830,1000),'diagonal')
    rx={
     'FallingBlock':['private bool PlayerFallCheck()', 'HasPlayerRider()', 'while (!Triggered && (finalBoss || !PlayerFallCheck()))',
       'yield return 0.2f;', 'float speed = 0f;', '500f * Engine.DeltaTime', 'MoveVCollideSolids('],
     'Platform':['public bool MoveVCollideSolids(', 'movementCounter.Y += moveV;', 'Math.Round(movementCounter.Y)','if (num != 0)'],
     'Player':['private void ClimbBegin()', 'climbNoMoveTimer = 0.1f;', 'private int ClimbUpdate()',
       'if (!CollideCheck<Solid>(Position + Vector2.UnitX * (float)Facing))','ClimbHop();',
       'else if (SlipCheck())','ClimbHop();','private void ClimbHop()','climbHopSolid = CollideFirst<Solid>',
       'Speed.Y = Math.Min(Speed.Y, -120f);','private bool SlipCheck('],
     'Actor':['public bool MoveV(float','movementCounter.Y += moveV;', 'MidpointRounding.ToEven','movementCounter.Y -= num;',
       'public bool MoveVExact(', 'movementCounter.Y = 0f;','onCollide?.Invoke('],
     'Solid':['public override void MoveVExact(', 'Y += move;', 'entity.MoveVExact(moveV, entity.SquishCallback, this);', 'entity.MoveVExact(move);'],
     'DashBlock':['private DashCollisionResults OnDashed','Break(player.Center, direction);','return DashCollisionResults.Rebound;']}
    links={}
    for key,a in rx.items():
        p=rails.KB/(key+'.cs');s=p.read_text(encoding='utf-8-sig');i=-1;loc=[]
        for v in a:
            need(s.find(v,i+1)>i,('anchor',key,v))
            i=s.index(v,i+1);loc.append(1+s.count('\n',0,i))
        if key!='DashBlock':need(sh(p)==cert('portcullis')['source'][key],('physics changed',key))
        links[key]=[sh(p),loc]
    # Initial yield is at time zero. The 1st speed update is at +13.
    first=(len(rem)-1)+next(i for i,row in enumerate(top,1)if row[-1])
    need(first==15,'shake duration')
    return dict(timer=rem,motion=top,debit=prices,refs=links,firstMove=first)
def geom():
    _,r,a,F=atlas()
    pc=cert('portcullis')['geometry']
    need(pc['support']['7']=={'-1488':[2629,2659],'-1480':[2613,2628]} and
         pc['support']['8b']=={'-1872':[3285,3300]},'payments')
    s=cert('spindle')
    for k in ['7','8','8b','8z','7z','8zb']:
        need(not a[k].get('space',False)and a[k]['windPattern']=='None' and
             not [z for z in r[k]['triggers']if z['type']!='cameraTargetTrigger'],'fields')
    fixtures=[(o['type'],o['x'],o['y'],o.get('width'),o.get('height'),o.get('nodes',[]),
               o.get('attrs',{}).get('winged'))for o in r['8b']['entities']
               if not o['type'].startswith('spikes') and o['type']!='wire']
    need(r['8b']['spawns']==[[3024,-1808]] and fixtures==[
        ('zipMover',3152,-1760,32,16,[[3152,-1808]],None),
        ('strawberry',3208,-1880,None,None,[],False),
        ('zipMover',3240,-1752,48,16,[[3240,-1808]],None)],'zip room')
    ceilings=[pulley.shoulders(F,k)for k in (7,88)]
    need(ceilings==[[1518,1523,1582,1587,1590,1595,1598,1603,1606,1611,1614,1619],
                    [1798,1803,1806,1811,1838,1843,1846,1851,1854,1859]],'roofs')
    # Sides trapped through both useful high-altitude slabs.
    for x,y,w,h in [(2536,-1672,8,216),(2848,-1672,8,216),(3328,-1904,8,176),
                    (2696,-1704,16,32),(2736,-1704,16,32),(3096,-1904,8,104)]:
        need(box(x,y,w,h)<=F,('barrier',x,y))
    cuts=cert('landmarks')['conditionedRoof']
    for n,b in [('6c',[2596,2612]),('7',[2716,2732]),('8b',[3276,3300])]:
        need(cuts[n]['upFloorXRanges']==[b]and cuts[n]['ok'],'old inlet')
    need(s['fall'][2]<-1794000 and s['fall'][9]<-1760000 and
         s['sections']['dropSurfaces']==[-1792],'descent')
    # A displacement of three only tests the next THREE rows.
    # Touching the support exactly at the new foot is not overlap.
    third=[]
    for x in range(3020,3093):
        for y in range(-1797,-1793):
            if box(x-4,y-6,8,6)&F or not box(x-4,y,8,3)&F:continue
            below=next(k for k in range(y,y+3)if box(x-4,k,8,1)&F)
            third.append([x,y,below])
    need(third==[[i,-1794,-1792]for i in range(3052,3076)],'third snap')
    # No high eastern floor after the drop except 1872. Record the
    # intermediate shelves of the independent red bank as well.
    red={}
    for y in range(-1856,-1768,8):
        xs=[x for x in range(2380,2689) if not box(x-4,y-6,8,6)&F and box(x-4,y,8,1)&F]
        if xs:red[str(y)]=[min(xs),max(xs),len(xs)]
    need(list(red)==['-1856','-1784','-1776'],'red support')
    titles={k:sorted([o['type'],o['x'],o['y']]for o in r[k]['entities'] if not
                     o['type'].startswith('spikes') and o['type'] not in ('strawberry','wire'))for k in ['7z','8zb']}
    need(titles=={'7z':[['dashBlock',2160,-1592],['jumpThru',2232,-1520],['jumpThru',2272,-1416],
                        ['refill',2128,-1464],['refill',2184,-1448]],
                  '8zb':[['jumpThru',2496,-1856],['refill',2584,-1792]]},'side route')
    return dict(ceilings=ceilings,snap=third,shelves=red,banks=titles)
if __name__=='__main__':print(timer()['firstMove'],geom()['shelves'])
~~~~~~

<a id="src-pulley-py"></a>
## pulley.py

[回到本节](README.md)

~~~~~~python
"""One-sided range transformer for the suffixes above the ledges.
L= -F-r, in millipixels. We also account for round-to-nearest at
a successful ceiling correction or a hit against a nearby support.
"""
from caproot import *
from functools import lru_cache
from bisect import bisect_right
S=1000
def shoulders(F,bank):
    z=bank==7
    a,b=(2540,2852) if z else (3108,3332)
    hi=1667 if z else 1899
    # The obstructed pixel would have been the first at this height.
    # A correction at a previous pixel also terminates the main axis.
    heights=set()
    for h in range(1500 if z else 1794,hi+2):
        for size in (6,11):
            if (h+size-1)%8:continue
            for x in range(a,b+1):
                if not box(x-4,-h-size,8,size)&F or box(x-4,1-h-size,8,size)&F:continue
                if any(not box(x-4+i,-h-size,8,size)&F for i in range(-5,6)):
                    heights.add(h);break
    return sorted(heights)
# Static ceiling plus the undersides of either sliding stone.
@lru_cache(None)
def rims(k):
    h=shoulders(atlas()[3],k)
    if k==7:h=[x for x in h if x>1555]
    return [x*S for x in h]
goal={7:1666500,88:1898500}
# Captures a clearing of fractional residue by a ground snap. Generous
# for 7: allow any solid below the second stone. No such floor in 8b.
def reset(h,k):
    if k==7:
        return max(h,min(1592000,((h+500)//1000)*1000))
    return max(h,1872000) if h>=1871500 else h
def pay(h,k):
    if k==7:return min(h,1592500)
    return min(h,1872500) if h>=1871500 else 0
def ceilstep(h,k):
    a=rims(k)
    i=bisect_right(a,h+500)
    rounded=max(h,min(1555000,((h+500)//1000)*1000)) if k==7 else h
    return max(rounded,a[i-1]) if i else rounded
def corner(h,k):
    top=1592000 if k==7 else 1872000
    if k==88 and h<top-4500:return 0
    return min(top+500,h+4001)
def nextval(h,k,phase,stock):
    a=reset(h,k)
    if phase>=10:return ceilstep(a+2667,k)
    u=max(corner(a,k),ceilstep(a+(2830 if stock else 4001),k))
    return u
states=tuple((p,c)for p in range(12)for c in range(2))
def edges(v,k):
    p,c=v
    for refill in range(1 if c or p<5 else 2):
        new=c or refill
        yield (min(11,p+1),new),refill,0
        if new and p==11:yield (0,0),refill,1
def step(h,k,v,refill,cast):
    if refill:h=pay(h,k)
    if h<=0:return 0
    if cast:return reset(h,k)
    return nextval(h,k,v[0],v[1] or refill)
def sweep(k,h,entry=states):
    u={v:h for v in entry}
    heights=[h]
    while max(u.values())<goal[k]:
        dst={}
        for v,m in u.items():
            for w,j,d in edges(v,k):
                y=step(m,k,v,j,d)
                if y>dst.get(w,0):dst[w]=y
        u=dst
        heights.append(max(u.values()))
        need(len(heights)<96,'calendar')
    return len(heights)-1,heights
@lru_cache(None)
def inverse(k,n):
    if n==0:return {v:goal[k]for v in states}
    child=inverse(k,n-1)
    payback={}
    for v in states:
        r=goal[k]
        for w,j,d in edges(v,k):
            lo,hi=0,r
            while lo<hi:
                mid=(lo+hi)//2
                if step(mid,k,v,j,d)>=child[w]:hi=mid
                else:lo=mid+1
            r=min(r,lo)
        payback[v]=r
    return payback
def verify(k,h,ready=False):
    a=((11,1),)if ready else states
    n,v=sweep(k,h,a)
    lo,hi=[min(inverse(k,n-x)[y]for y in a) for x in [0,1]]
    need(lo<=h<hi and v[-2]<goal[k]<=v[-1],('inverse',k,h))
    return [n,v[-2],v[-1],lo,hi,hi-h]
if __name__=='__main__':
    for k,h,e in [(7,1513500,[(11,1)]),(7,1515500,states),(7,1595500,states),
                  (7,1592500,states),(7,1591500,states),(88,1794500,states)]:
        t,v=sweep(k,h,e)
        print(h,t,v[-4:])
~~~~~~

<a id="src-rightful-py"></a>
## rightful.py

[回到本节](README.md)

~~~~~~python
"""Falsification checks. These samples are *not* seeds of the lower bound."""
from caproot import *
import recheck,pulley
from run_reed import wslpath
films=recheck.films
def still(p):
    a=monitor()
    tail=a[a.index('    void probes('):a.index('        cout<<m.room<<" tested "')]+'''        cout<<"pairs "<<checks<<endl;
    }
};
static bool hit(int,int,A){return false;}
int main(int argc,char**argv){
    require(argc==3,"grid records");ifstream grid(argv[1]),records(argv[2]);
    Map m;m.read(grid);auto e=make_unique<Game>(m,74,393248);
    e->start.exact=e->prepared.exact=e->swept.exact=true;
    e->probes(records);
}
'''
    need(tail.count('y<196')==1,'probe height')
    src=p/'probe.cpp';src.write_bytes((code7()[:-3]+tail.replace('y<196','y<232')).encode())
    exe=p/'probe'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',src,'-o',exe,capture=False)
    return exe,grid7(p),sh(src)
def chapter():
    d=films.D;r=read(d/'result.json');movie=ROOT/r['source']
    rows=films.rows_from_receipt(movie)
    q,=films.runs([dict(inputs=films.join(rows),time=True,stop_on_room=False,track=['FallingBlock','ZipMover'])])
    need(q['stop']=='cutscene'and q['events'][-1][1:]==['cutscene','end_city']and q['time']==2887*170000,'film')
    return d,q,rows,[sh(movie),sh(films.START),sh(films.EXE)]
def local(k,pair):
    d,chapter,rows,src=pair
    state=d/(k+'.state');snap=read(state)
    raw=read(d/(k+'.plan'))['inputs']
    need(raw in rows,'private movie')
    start=snap['frame'];offset=start-read(films.START)['frame'];fee=chapter['times'][offset-1]//170000
    need([t for t,ev,w in chapter['events']if ev=='entered'and w==k]==[start],'start index')
    cmd=dict(inputs=raw,track=['FallingBlock' if k=='7'else 'ZipMover'],time=True,stop_on_room=False)
    _,main=films.runs([dict(state=wslpath(state)),cmd])
    end=main['time']//170000
    need(main['transitioning'] and main['frames']==chapter['frames'][offset:offset+len(main['frames'])]and
         main['times']==[t-fee*170000 for t in chapter['times'][offset:offset+len(main['frames'])]],'mainline')
    moved={}
    for name,v in main['tracked'].items():
        dif=[main['times'][f-start-1]//170000 for f,x,y in v if (x,y)!=tuple(v[0][1:])]
        moved[name]=min(dif)if dif else 0
    print(k,fee,end,moved,flush=True)
    ref=next(e for e in snap['entities']if e['type']=='Celeste.Player')
    kind,=[e['f']['state']for e in ref['c']if e['type']=='Monocle.StateMachine']
    initial={**ref['f'],'StateMachine.State':kind}
    return dict(room=k,motors=moved,start=fee,fee=end,src=src+[sh(state),sh(d/(k+'.plan'))]),initial,state,main,films.sim.expand(raw)
def checks(p,cal,show=False):
    meta,initial,state,main,raw=cal
    m=min([t for t in meta['motors'].values() if t>0]+[meta['fee']])
    need(m>=29,'early motion')
    batch=[];orders=[]
    for i,b in enumerate(raw):
        t=main['times'][i]//170000
        if t==0 or (i and main['times'][i-1]==main['times'][i]):continue
        choices=['','R','L','U','D','R,G','L,G','J,K','R,J,K','L,J,K','G,J,K','R,G,J,K','L,G,J,K',
                  'D,R,X','U,R,Z','L,D,X,J','R,G,U,X','R,Z,J','U,X','L,U,X','L,G,U','R,G,U']
        for j,e in enumerate(dict.fromkeys([b]+choices)):
            batch.append(dict(inputs=films.sim.compress(raw[:i]+[e]),rows='last',player=True,time=True,stop_on_room=False))
            orders.append((i,t,j))
    replies=films.runs([dict(state=wslpath(state))]+[dict(batch=batch[i:i+88])for i in range(0,len(batch),88)])[1:]
    points=[initial];hist=[recheck.state(initial,0)];pairs=[];counts=[0,0,0,0,0]
    for (i,t,j),v in zip(orders,(k for a in replies for k in a['results']),strict=True):
        need(v['ok'] and not v.get('warnings'),('test',i,t,j))
        if not j:need(v['frames'][-1]==main['frames'][i]and v['time']==t*170000,'spine')
        if v['transitioning']or v['stop']=='death':continue
        need(v['stop']=='done'and v['time']==t*170000,'sample date')
        q=v['player'];o=points[t-1];pre=hist[t-1]
        a=recheck.state(q,1,pre)
        if not j:
            need(len(points)==t,'missing frame')
            points.append(q);hist.append(a)
        if t<m:
            pairs.append(([0]+pre[1:],a))
        if -o['Position'][1]<1500:continue
        ph=(pre[8]&15)-1;d=o['Dashes']
        h=math.ceil(1000*(-o['Position'][1]-o['movementCounter'][1]))
        after=1000*(-q['Position'][1]-q['movementCounter'][1])
        limit=0
        for dest,r,cast in pulley.edges((ph,d),7):
            if cast!=(q['StateMachine.State']==2 and q['StartedDashing']):continue
            if dest[1]<q['Dashes']:continue
            limit=max(limit,pulley.step(h,7,(ph,d),r,cast))
        need(after<=limit,('ceiling',t,j,h,after,limit,ph,d,o['Position'],q['Position']))
        counts[0]+=1
        counts[1]+=int(t>=m);counts[2]+=int(q['Dashes']>d)
        counts[3]+=int(q['StateMachine.State']==2)
        counts[4]+=int(q['StateMachine.State']==1)
    tests=p/'pairs';tests.write_bytes((''.join(' '.join(map(str,row))+'\n' for pair in pairs for row in pair)).encode())
    x,y,d=still(p)
    try:u=wsl(x,y,tests).strip()
    except subprocess.CalledProcessError as e:
        print(e.stderr[:600]);raise
    need(u=='pairs '+str(len(pairs)),'probes')
    return dict(pairs=len(pairs),distinct=len(set(tuple(a+b)for a,b in pairs)),counts=counts,
                src=d,records=sh(tests),main=len(points))
if __name__=='__main__':
    a=chapter();r=local('7',a)
    with tempfile.TemporaryDirectory(dir=M)as t:print(checks(Path(t),r))
~~~~~~

<a id="src-shaftlaw-py"></a>
## shaftlaw.py

[回到本节](README.md)

~~~~~~python
"""Independent kernel verification of the interval cuts, with no simulator import."""
from caproot import *
import pulley
def module():
    ns=['quantMono','snapMono','padMono','ribMono','joinMono','bumpMono','bodyMono','monotone','backward','reject']
    s=[(M/'Bounds.lean').read_text(encoding='utf8'),'namespace Capstan']
    def proof(n,v):
        ns.append(n);s.append('theorem '+n+' '+v)
    for k,w,name,m in [(7,'false','stone',46),(88,'true','lip',31)]:
        row=[list(pulley.inverse(k,i).values())for i in range(m+1)]
        data=',\n  '.join(json.dumps(x,separators=(',',':'))for x in row)
        s.append(f'def {name} : Grid := [\n  {data}]')
        proof(name+'Test',f': check {w} {name} {m} = true := by decide')
    for name,h,t in [('low',1516500,43),('high',1596500,21),('dry',1794500,31)]:
        data,bank=('lip','true')if name=='dry'else('stone','false')
        proof(name+'Door',f': above {data} {t} {h} = true := by decide')
        proof(name+'Reject',f'{{n k h : Nat}} (p : Can {bank} n k h) (q : k < 24) (a : h ≤ {h}) : {t} < n :=\n  reject {data}Test p q a (by decide) {name}Door')
    for name,h,t in [('early',1510000,46),('usual',1514000,45),('upper',1594000,23)]:
        proof(name+'Hanger',f': {h} < cell stone {t} 23 := by decide')
        proof(name+'Bound',f'''{{n h : Nat}} (p : Can false n 23 h) (a : h ≤ {h}) : {t} < n := by
  by_cases d : n ≤ {t}
  · have b := backward stoneTest p (by decide) d (by decide)
    exact False.elim (Nat.not_le_of_lt {name}Hanger (Nat.le_trans b a))
  · omega''')
    proof('firstMark','''{n k h d : Nat} (p : Can false n k h) (v : k < 24)
    (u : (28 ≤ d ∧ h ≤ 1516500) ∨ (47 ≤ d ∧ h ≤ 1596500) ∨
      (22 ≤ d ∧ k = 23 ∧ h ≤ 1510000) ∨ (23 ≤ d ∧ k = 23 ∧ h ≤ 1514000) ∨
      (48 ≤ d ∧ k = 23 ∧ h ≤ 1594000)) : 69 ≤ n+d := by
  rcases u with ⟨_,z⟩|⟨_,z⟩|⟨_,rfl,z⟩|⟨_,rfl,z⟩|⟨_,rfl,z⟩
  · have := lowReject p v z; omega
  · have := highReject p v z; omega
  · have := earlyBound p z; omega
  · have := usualBound p z; omega
  · have := upperBound p z; omega''')
    proof('zipOrFresh','(n : Nat) (h : 35 ≤ n ∨ 28-2+21 ≤ n ∨ 32+3 ≤ n) : 35 ≤ n := by omega')
    proof('bodies','(a b c : Nat) (h : 69 ≤ a) (u : 42 ≤ b) (f : 35 ≤ c) : 266 ≤ a+b+c+120 := by omega')
    proof('junction','''(u v after : Nat) (p : 124 ≤ u+min v 40)
    (q : 40+v+266 ≤ after ∨ 346 ≤ after) :
    614 ≤ 64+40+u+80+after := by omega''')
    proof('total','''(head mid east west : Nat) (h : 610 ≤ head) (m : 614 ≤ mid)
    (e : head+mid+157+487 ≤ east) (u : head+mid+159+608 ≤ west) :
    1868 ≤ min east west ∧ 1991 ≤ west ∧ 31756 ≤ 17 * min east west ∧ 33847 ≤ 17*west := by omega''')
    proof('conditional','''(t a d : Nat) (h : 1206 ≤ t) (s : t + 614 + 159 + 121 ≤ a) (m : d ≤ 2099) :
    d < a := by omega''')
    s+=['#print axioms '+n for n in ns]+['end Capstan','']
    return '\n'.join(s),ns
def check(write=False):
    body,ns=module()
    runner=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    with tempfile.TemporaryDirectory(dir=M)as tmp:
        q=Path(tmp)/'Capstan.lean';q.write_bytes(body.encode())
        a=subprocess.run([runner,'-DwarningAsError=true',q],text=True,capture_output=True,encoding='utf8',timeout=215)
    if a.returncode or a.stderr:print(a.stdout[:1100],a.stderr[:400],flush=True)
    u=a.stdout.splitlines()
    need(a.returncode==0 and not a.stderr and len(u)==len(ns) and
        all(line.startswith("'Capstan."+k+"'")for k,line in zip(ns,u)) and
        not any(t in a.stdout for t in ('sorryAx','ofReduceBool')),'kernel verification')
    z=M/'Capstan.lean'
    if write:z.write_bytes(body.encode())
    need(z.read_bytes()==body.encode(),'source mismatch')
    return u
if __name__=='__main__':
    a=check('--write'in sys.argv);print(len(a),a[-1])
~~~~~~

<a id="src-turns-py"></a>
## turns.py

[回到本节](README.md)

~~~~~~python
"""Whole-price insertion. No change of timing conventions in ancestors."""
from caproot import *
import tally as gt
from collections import Counter
sys.path.insert(0,str(P/'isthmus'))
import chain
need(Path(chain.__file__).resolve()==P/'isthmus/chain.py','walks')
def red():
    pc=cert('portcullis')['red']
    need(pc['fees']==[20,28,8,8,23]and pc['rise'][-2:]==[1804000,1809000],'red base')
    # upper bill for 7z. Vertical dash speed cap 240 and possible WB
    # with old lift, even though a new lift is absent.
    hi=[1451000]
    while hi[-1]<1579000:
        h=hi[-1]
        if h>=1501000:h=max(h,min(1522000,h+7000))
        hi.append(h+5000)
    down=[-1843000]
    while down[-1]<-1786000:
        q=down[-1]
        need(q<-1787000 or len(down)==15,'red snap date')
        if q>=-1787000:q=max(q,-1783000)
        down.append(q+4001)
    # A eastward door needs one read after reaching height 1808.
    costs=[min(len(hi)-1,26),28,min(len(down)-1,26),min(len(pc['rise']),26),23]
    need(costs==[23,28,15,9,23],'red payable')
    return dict(hi=hi,down=down,costs=costs,total=240+8+sum(costs))
def orbits(prices,side):
    f=cert('flume')['detours'];old=cert('portcullis')['orbits']
    g=cert('landmarks')['projection']
    p=chain.short(g,'6c','9',8,chain.last)
    mid=chain.short(g,'6b','6c',4,chain.middle)
    need(len(p)==124 and p[0]==['7','8','8b','9'] and
        [w[0]for w in f['after']]==p[1:]and[w[0]for w in old['nonstandard']]==p[1:],'enumeration')
    need(len(mid)==8 and mid[:4]==old['three']and all(w[-2:]==['6b','6c']and len(w)==4 for w in mid[4:]),'reentry')
    need(chain.short(g,'6','6b',5,chain.early)==f['before']and len(f['before'])==9,'access')
    table=[]
    for (w,b,tag,fee),(_,name,v) in zip(f['after'],old['nonstandard'],strict=True):
        need(v==b and w[-3:]==['8','8b','9'],'history')
        n=len(w);a=['6c']+w
        over7=any(a[i:i+3]==['6c','7','8']for i in range(n-1))
        overz=any(a[i:i+3]in (['6c','7z','8z'],['6b','7z','8z'])for i in range(n-1))
        tail=a[-5:]==['6c','7','8','8b','9']
        if n==6:
            if name=='red':
                need(w==['7z','8z','8zb','8','8b','9'],'red order')
                charge=side['total'];label='red'
            elif name=='begin':
                need(tag=='full seven' and fee==335 and w[:2]==['7','8'],'head')
                charge=6*40+12+prices[0]+2+23;label='head'
            else:
                need(name=='return' and tail and fee>=335,'return')
                charge=fee+prices[2]-23;label='return'
        elif n==7:
            if w[:2]==['7','8']:
                need(name=='7 via 7','head over seven')
                charge=7*40+prices[0]+23;label='head'
            elif tail:
                need(name=='7 via 7','last over seven')
                charge=7*40+36+prices[2];label='return'
            else:
                need(name=='7 via 7z' and overz,'side over seven')
                charge=7*40+20+28+23;label='red'
        else:
            need(n==8 and name=='8','long')
            charge=fee;label='other'
            if fee<346:
                need(tag not in ('red 8z','broad seven'),'double cost')
                if over7:charge+=36;label='via 7'
                elif overz:charge+=20;label='via 7z'
                else:
                    need(any(a[i:i+3]==['7z','8z','8zb']for i in range(n-1)),'no ascent')
                    charge+=21;label='via 8z'
        need(charge>=346,('shorter circuit',w,charge))
        table.append([w,fee,label,charge])
    rules=Counter((len(w),u)for w,b,u,c in table)
    summary=[[n,k,rules[n,k],min(t[-1]for t in table if (len(t[0]),t[2])==(n,k))]
             for n,k in sorted(rules)]
    return dict(before=f['before'],into6c=mid,paths=table,cases=summary,
       minOther=min(37*9+23,min(r[-1]for r in table)),long=37*9+23)
def charge(parts,ways):
    pc=cert('portcullis');old=cert('viaduct');f=cert('flume')
    need(pc['bill']['body']==[60,42,33] and [pc['lanes'][k]['body'] for k in ('A','W')]==[42,43]and
         pc['lanes']['R']['withMask']==42 and parts==[69,42,35],'body')
    through7=120+sum(parts);cap=ways['minOther']-40-through7
    need(through7==266 and cap>=40 and f['detours']['cap']==40,'truncation')
    # Keep the very same upper truncation, even if revisits get dearer.
    first=min(x[-1]for x in f['first'])
    pair=min([r[9]for r in f['joint']['landings']]+[f['joint']['after64']])
    need(first==64 and pair==124 and f['joint']['total']==124,'linked date')
    core=first+40+pair+120+through7
    late=ways['minOther']
    row=[]
    for j,a,b,c,x,y,*_ in old['bridge']['rows']:
        row.append([j]+[u+40+min(late,min(v,31)+40+through7) for u,v in [(a,x),(b,y),(c,y)]])
    need(len(row)==102 and [v[0]for v in row]==list(range(1277,1379)),'height census')
    legs=[min(v[i]for v in row)for i in (1,2,3)]
    # ordinary first 6c after three or four doors; retain old 259 for five+
    direct=min(late,12+40+through7)
    extra=[3*37+direct,4*37+direct,5*37+259]
    spine=min(legs+extra)
    oldhead=[60+40+28-2+16+37+40,18+3*37-2+16+37+40,4*37-2+16+37+40,5*37-2+19+40]
    alternate=[v+spine for v in oldhead]+[64+40+55+40+v for v in extra]
    mid=min([core]+alternate)
    q=cert('gantry')['bill']
    pre=q['first6'];fork=[pre+mid+x for x in q['segment']]
    E,W=[a+b for a,b in zip(fork,q['tail'],strict=True)]
    need([q['segment'],q['tail'],pre,core,mid,E,W]==[[157,159],[487,608],610,614,614,1868,1991],
         ('chapter',pre,core,legs,extra,alternate,E,W))
    return dict(body=parts,from7=through7,cap=cap,first6=pre,after6a=mid-first-40,core=core,
            spine=spine,oldCensus=row,legs=legs,other6b=extra,other=alternate,mid=mid,first9=pre+mid,
            fork=fork,segment=q['segment'],tail=q['tail'],after9=q['after9'],lower=E,west=W,
            ms=17*E,westMs=17*W,upper=2887,gap=2887-E,optimal=False)
def signatures(b):
    g=cert('gantry');q=g['prior']
    w=gt.windows(b)
    need(q['matchedOnly'][0][:3]==['first9',1820,159] and q['history'] and b['after9']==[644,767],'tail')
    proofs=[]
    for name,p,d in [('first6',b['mid'],9),('atDrop',b['after6a'],8),('first9',0,2)]:
        day=1979-p-b['segment'][1]
        safe=gt.sealclock.peak(1201000,2099-day-37*d+20)
        need(safe[-1]>0,'prefix domain')
        proofs.append([name,day,p+159,safe])
    return dict(signed=w,condition=q['history'],onlyMatched=proofs,counts=1450)
if __name__=='__main__':
    side=red();p=[69,42,35];w=orbits(p,side);b=charge(p,w)
    print(w['cases']);print({k:v for k,v in b.items()if k!='oldCensus'})
    print(signatures(b)['onlyMatched'])
~~~~~~
