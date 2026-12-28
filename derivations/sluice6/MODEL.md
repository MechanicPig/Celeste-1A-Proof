# sluice6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Sluice.lean](Sluice.lean)

- [alloy.py](#src-alloy-py)
- [binding.py](#src-binding-py)
- [bulb6.py](#src-bulb6-py)
- [bulkhead.py](#src-bulkhead-py)
- [canopy6.py](#src-canopy6-py)
- [checkgeo.py](#src-checkgeo-py)
- [Chord.lean](#src-chord-lean)
- [close116.py](#src-close116-py)
- [closer6.py](#src-closer6-py)
- [dome6.py](#src-dome6-py)
- [finish6.py](#src-finish6-py)
- [hitch6.py](#src-hitch6-py)
- [integral6.py](#src-integral6-py)
- [lastnine.py](#src-lastnine-py)
- [late6.py](#src-late6-py)
- [mast6.py](#src-mast6-py)
- [paid6.py](#src-paid6-py)
- [panorama.py](#src-panorama-py)
- [payout.py](#src-payout-py)
- [receipts6.py](#src-receipts6-py)
- [reeve.py](#src-reeve-py)
- [runway6.py](#src-runway6-py)
- [stairwell.py](#src-stairwell-py)
- [stitch6.py](#src-stitch6-py)
- [sums6.py](#src-sums6-py)
- [tandem6.py](#src-tandem6-py)
- [touchdown.py](#src-touchdown-py)
- [verify_sluice.py](#src-verify-sluice-py)

<a id="src-alloy-py"></a>
## alloy.py

[回到本节](README.md)

~~~~~~python
"""Triangulate the forward and reverse viability cuts."""
from stitch6 import *
parts['minute']=r'''
    flags |= 1|2|4|8|16|32|128|256|1024;
    if(a.high)key|=K(a.high)<<57;
    if(channel>=820)key|=K(min(63,(channel-820)/36))<<48;
'''
def narrow80(n=113,law='minute',plain=True):
    return [(80,113),None,('bind80','chain80'),quote(n,law,plain)]
def share(tag,spec,write,variant='boxes'):
    left,right,origin,after,s=spec
    endpoint,window=rebase(origin,after,write)
    original=prevFile(tag,left,right,window,write)
    middle=dateboard(s,right,left,s.ticks)
    z=touch(middle,endpoint.stat().st_size//56,variant)
    wire=grid(left)(z.tag)
    prefix,shape=wire.split('\n',1)
    return original,z,lambda tag:prefix+'\n'+west(endpoint)+'\n'+shape
def shareRun(name,spec,mode='both',san=False,variant='boxes'):
    w=mode in ('make','both')
    e,r,c=share(name,spec,w,variant)
    with tempfile.TemporaryDirectory(dir=SW)as ch:
        return chan.hall.ledger(bucket,name,r,e,make=w,review=mode!='make',no_sanitize=not san,
            at=None if w else Path(ch),certify=not w and mode=='check',timeout=270,grid=c)
def offerings():
    return {'bridge70':(70,80,'bind80','chain80',mast())}
if __name__=='__main__':
    key=sys.argv[1]
    if key=='fine80':smith(key,narrow80(),*sys.argv[2:])
    else:shareRun(key,offerings()[key],*sys.argv[2:])
~~~~~~

<a id="src-binding-py"></a>
## binding.py

[回到本节](README.md)

~~~~~~python
"""Test intersection of two independently relaxed bodies at the same exact instant.
Does not assume two cells are interchangeable even if they score identically.
"""
from panorama import *
def filt(day,k):
    size=read(bucket/'bridge.json')['data'][str(day)][1]
    root=gzip.decompress((bucket/(k+'.gz')).read_bytes())[-((size+7)//8+4):]
    need(struct.unpack_from('<I',root)[0]==size,'tail')
    m=np.unpackbits(np.frombuffer(root,dtype='u1',offset=4),bitorder='little')[:size]
    need(m.sum()==read(bucket/(k+'.entry.json'))['data']['roots'][0],'load')
    return m.astype(bool)
def ending(day,source,write=False):
    # Each K is exported by the independent replay of the pre-existing proof.
    m=filt(day,source)
    h=bucket/f'plane{day}'
    root=read(bucket/'bridge.json')['data'][str(day)]
    need(h.stat().st_size==56*len(m) and sh(h)==root[-1],'checkpoint')
    y=np.memmap(h,mode='r',dtype='u1',shape=(len(m),56))
    e=bucket/(source+'.endpoint')
    q=y[m].tobytes()
    if write:
        need(not e.exists()or e.read_bytes()==q,'sealed')
        if not e.exists():e.write_bytes(q)
    need(e.read_bytes()==q,'predicate')
    return e
HEADS='''
struct Meet {
    Sky a;
    unsigned idx;
};
vector<Meet> blue;vector<unsigned> leap;
void intersection(ifstream &f){
    string end;f>>end;ifstream in(end,ios::binary);
    req(in.good(),"end-file");leap.assign(floorSize,0);
    blue.push_back(Meet{Sky{},0});
    for(unsigned i=0;i<CAPCOUNT;i++){
        K k;Sky a{};
        in.read((char*)&k,8);in.read((char*)&a,48);
        req(in.good(),"end entry");
        auto& j=leap[stamp(X(k),Y(k),phase(k),a)];
        blue.push_back(Meet{a,j});j=blue.size()-1;
    }
    req(in.peek()==EOF,"tail");
}
bool meets(int x,int y,int q,const Sky& b){
    for(unsigned j=leap[stamp(x,y,q,b)];j;j=blue[j].idx){
        const auto& a=blue[j].a;
        if((a.kick>=128)!=(b.kick>=128))continue;
        if(!(a.leg&&b.leg)&&!(a.i1&&b.i1))continue;
        if(a.r+b.l<0||a.l+b.r<0)continue;
        if(a.u+b.d<0||a.d+b.u<0)continue;
        if(a.ax+b.bx<Q||a.bx+b.ax<Q||a.ay+b.by<Q||a.by+b.ay<Q)continue;
        return true;
    }
    return false;
}
'''
def touch(s,volume,variant='boxes'):
    code=HEADS.replace("CAPCOUNT",str(volume))
    if variant=='symbols':
        code=code.replace('        if(a.r+b.l<0||a.l+b.r<0)continue;','')
        code=code.replace('        if(a.u+b.d<0||a.d+b.u<0)continue;','')
        code=code.replace('        if(a.ax+b.bx<Q||a.bx+b.ax<Q||a.ay+b.by<Q||a.by+b.ay<Q)continue;','')
    x=s.source
    x=chan.inject(x,'bool solid[35][50];int room;',code+'bool solid[35][50];int room;')
    q='    int n;f>>n;spikes.resize(n);'
    x=chan.inject(x,q,'    intersection(f);\n'+q)
    x=chan.inject(x,'    if(day==stopAt){\n        terminal();','''    if(day==stopAt){
        if(!meets(x,y,q,a))return;
        terminal();''')
    return Scheme(s.tag+':'+variant,s.ticks,s.mode,x)
def pairing(left,right,s,after,write=False,variant='boxes'):
    need(left!=0,'R6 layer')
    z=dateboard(s,right,left,s.ticks)
    e=ending(right,after,write)
    n=e.stat().st_size//56;need(n>0,'fold')
    f=grid(left)
    wire=f(z.tag)
    origin,shape=wire.split('\n',1)
    gridEnd=lambda tag:origin+'\n'+west(e)+'\n'+shape
    return touch(z,n,variant),gridEnd
def joint(name,spec,kind='both',san=False,variant='boxes'):
    s,left,right,previous=spec
    write=kind in ('both','make')
    with tempfile.TemporaryDirectory(dir=SW)as tmp:
        window=keyink(right,previous)
        inp=prevFile(name,left,right,window,write)
        z,imp=pairing(left,right,s,previous,write,variant)
        return chan.hall.ledger(bucket,name,z,inp,make=write,review=kind!='make',
                    no_sanitize=not san,at=None if write else Path(tmp),certify=not write and kind=='check',
                    timeout=267,grid=imp)
if __name__=='__main__':
    joint('bind89',hallways()['peel89'],*sys.argv[1:])
~~~~~~

<a id="src-bulb6-py"></a>
## bulb6.py

[回到本节](README.md)

~~~~~~python
from late6 import *
def bx(n,day):
    v=str(n)
    spec=stage(n)
    cols={99:'x',89:'y',80:'b',70:'c',60:'d',50:'e'}
    mix={89:'z',80:'v',70:'w',60:'m',50:'n'}
    nxt=89 if day==80 else day+10
    prior=v+cols[nxt];after=v+mix[nxt]
    middle=(day,nxt,prior,after,mast(n))
    chain=[(day,nxt),v+cols[day],(prior,after),newcost(n,'brake')]
    return {v+cols[day]:middle,v+mix[day]:chain}
def formFor(k):
    n=int(k[:3])
    if k[-1]in'xyz':return stage(n)[k]
    return next(d[k]for d in (bx(n,j)for j in(80,70,60,50))if k in d)
def submit(k,mode='both'):
    if k[-1]in'xyz':investigate(k,mode)
    elif k[-1]in'bcde':shareRun(k,formFor(k),mode)
    else:smith(k,formFor(k),mode)
if __name__=='__main__':submit(*sys.argv[1:])
~~~~~~

<a id="src-bulkhead-py"></a>
## bulkhead.py

[回到本节](README.md)

~~~~~~python
"""Certified shooting checkpoints in the relaxed day graph only. Not game states."""
from runway6 import *
import gzip,hashlib,subprocess,struct
cuts=(50,60,70,80,89,94,99,103)
def cards(s,slices=cuts):
    creator=chan.hall.reviewer(s.source)
    creator=chan.overlay(creator,[
      ('    req(argc==7,"args");','    req(argc==8,"args");'),
      ('        playerDay();swap(src,dst);','''        if('''+'||'.join('day=='+str(i+1)for i in slices)+'''){
            ofstream out(string(argv[7])+to_string(day-1),ios::binary);
            req(out.good(),"endpoint");
            uint32_t n=src->z.size(),size=0;auto&flag=route[day].open;
            req(n==flag.n,"shape");
            static_assert(sizeof(Sky)==48 && sizeof(K)==8);
            for(uint32_t i=0;i<n;i++)if(flag.live(i)){
                auto&item=src->z[i];
                out.write((char*)&item.id,8);
                out.write((char*)&item.a,48);size++;
            }
            out.flush();req(out.good()&&size,"landing");
            cout<<"Bridge "<<day-1<<" "<<n<<" "<<size<<endl;
        }
        playerDay();swap(src,dst);''')])
    return creator
def extract(write=False,last=True):
    # Run the already-checked exact same arc test and emit the requested cut boxes.
    tag='j'
    _,s,prev=next(item for item in plan()if item[0]==tag)
    meta=chan.row(bucket,tag,s,bucket/(prev+'.bin'))
    a=meta['entry']
    if write:need(not (bucket/'bridge.json').exists(),'new')
    source=cards(s)
    start=time.time()
    with tempfile.TemporaryDirectory(dir=SW)as temp:
        d=Path(temp);m=d/'level';m.write_bytes(chan.sixgrid().encode())
        tint=d/'tint';tint.write_bytes(gzip.decompress((bucket/'j.gz').read_bytes()))
        need(sh(tint)==a['plain'],'labels')
        check=d/'mask'
        try:
            y=wsl(chan.hall.compile(d,source),m,str(s.ticks),str(s.mode),check,
                bucket/(prev+'.bin'),tint,d/'plane',timeout=478)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            problem=SW/f'slice{time.time_ns()}.log'
            problem.write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print(problem.name,str(err.stderr)[0:480],flush=True);raise
        need(sh(check)==a['projection'] and chan.hall.lens(y,s.ticks,True)==(a['data'],meta['checked']['checks']),'consistency')
        trace=[tuple(map(int,t.split()[1:]))for t in y.splitlines()if t.startswith('Bridge ')]
        need(tuple(k[0]for k in trace)==cuts,'dates')
        old=[tuple(map(int,z.split()[1:]))for z in (bucket/'j.out').read_text().splitlines()if z.startswith('V ')]
        entries={}
        for day,count,bright in trace:
            f=d/f'plane{day}';dest=bucket/f'plane{day}';n=f.stat().st_size
            ref=next(j for j in old if j[0]==day)
            need((ref[1],ref[3])==(count,bright)and n==56*bright,'multiplicity')
            finger=sh(f)
            if write:
                need(not dest.exists(),'new plane')
                f.rename(dest)
            need(sh(dest)==finger,'file')
            entries[str(day)]=[count,bright,ref[2],finger]
        package=dict(previous=sh(bucket/'j.entry.json'),source=hashlib.sha256(source.encode()).hexdigest(),data=entries)
        keep(bucket/'bridge.json',package,write)
        print('checkpoints',round(time.time()-start,1),[k[2]for k in trace],sh(bucket/'bridge.json'))
        return package
if __name__=='__main__':extract('--write'in sys.argv)
~~~~~~

<a id="src-canopy6-py"></a>
## canopy6.py

[回到本节](README.md)

~~~~~~python
from paid6 import *
def under(sc,variant=0):
    # Real descent to K needs at least one below-1128 position.
    # A short cheap try may not be able even to get east of the board.
    v=debt6(sc,1)
    s=chan.inject(v.source,'    terminal();\n    if(victory<0)', '''    if(n<=6&&x<359&&u<1200*XS){
        int start=max(340,max(x,334+(max(0,int(a.r))+358)/359));
        int speed=max(325*XS,u)+6,distance=0;
        for(int k=1;k<=n;k++)
            distance+=(148*(speed+246*k)+35899)/35900;
        if(start+5<364 && start+distance+7<388)return;
    }
    terminal();
    if(victory<0)''')
    return Scheme(v.tag,v.ticks,v.mode,s)
parts['cropx']=r'''
    if(y<=127||x>=160)flags|=2;
    if(y<=116&&x>=106){
        flags|=1+8+128;
        if(channel>=697)flags|=32;
        if(channel>967&&x>=147)flags|=4;
        if(channel>=1010&&x>=167)flags|=16;
    }
'''
def newplan():
    return plan()[:-1]+[
        ('p',under(chan.gale(116,rule='cropx')),'j')]
def work(k,kind='both'):
    _,sc,t=next(a for a in newplan()if a[0]==k)
    eye(sc,k,t,kind)
if __name__=='__main__':work(*sys.argv[1:])
~~~~~~

<a id="src-checkgeo-py"></a>
## checkgeo.py

[回到本节](README.md)

~~~~~~python
from runway6 import *
import inspect
def runwaygeo():
    _,r,A,F=atlas()
    need(r['6']['x']+r['6']['width']==r['6a']['x']==1616,'seam')
    parties={}
    for k in ('6','6a'):
        q=read(video.game(k));e=q['solids']
        need(not A[k]['underwater']and not A[k]['space']and A[k]['windPattern']=='None','air')
        i,j=e['origin'];need(i%8==j%8==0,'grid')
        amt=0
        for b,line in enumerate(e['rows']):
            for a,c in enumerate(line):
                need((c=='1')==((i//8+a,j//8+b)in F),'front')
                amt+=1
        contacts=[]
        for z in q['entities']:
            if z['type'].endswith('JumpthruPlatform'):
                d=z['f'];p=d['collider']
                need(d['Collidable']and p['$col']=='Hitbox'and p['pos']==[0,0],'board')
                contacts.append(d['Position']+[p['w'],p['h']])
        types=sorted(set(v['type']for v in r[k]['entities']))
        parties[k]=dict(states=amt,boards=contacts,types=types,path=sh(video.game(k)))
        need(not(set(types)-set('wire refill fakeWall dashBlock checkpoint spikesUp spikesRight jumpThru strawberry'.split())),'stationary')
    b=parties['6a']['boards']
    need(b==[[1640,-1128,24,5],[1664,-1080,32,5],[1816,-1136,40,5]],'shelf')
    cold=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    need(cold.count('IgnoreJumpThrus = true;')==1 and
        'ReflectionFallBegin()'in cold.split('IgnoreJumpThrus = true;')[0][-64:],'drop guard')
    def landing(x,g):
        return not clear_at(F,x,g-1)or any(i-3<=x<i+w+4 and g==-y for i,y,w,h in b)
    west=[[x,g]for x in range(1620,1693)for g in range(1124,1236)if clear_at(F,x,g)and landing(x,g)]
    need(west==[[i,1128]for i in range(1620,1668)],'one straight platform')
    need(not band(F,1693,1700,1123,1236),'chute right')
    need(not band(F,1597,1643,1008,1127),'chute floor')
    for x in range(1610,1645):
        need(all(clear_at(F,x,g,11)for g in range(1128,1205)),'left')
    for x in range(1612,1668):
        need(all(clear_at(F,x,g,11)for g in range(1128,1158)),'tall')
    for x in range(1620,1693):
        need(clear_at(F,x,1128,11),'horizontal correction')
    walls=[]
    for x in range(652,665):
        need(not band(F,x,x,1112,1205),'stop')
        walls.append(x)
    overlap=[(r[k]['x'],r[k]['x']+r[k]['width'],r[k]['y'],r[k]['y']+r[k]['height'])for k in ('6zb','6z','6')]
    need(overlap==[(656+320*j,976+320*j,-1208,-1028)for j in range(3)],'west')
    return dict(actors=parties,support=[min(west),max(west)],seal=walls,overlap=[list(q)for q in overlap])
if __name__=='__main__':print(runwaygeo())
~~~~~~

<a id="src-chord-lean"></a>
## Chord.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Sluice

-- A symbolic cut and four opposing credits at a common instant.
-- vx/vy are endpoints after clipping in the observation domain,
-- not equality tests on the simulator's displayed coordinates.
structure Section where
  symbol : Nat
  wall : Bool
  r : Int
  l : Int
  u : Int
  d : Int
  a : Int
  b : Int
  c : Int
  e : Int
  leg : Bool
  small : Bool

structure Finger where
  symbol : Nat
  wall : Bool
  x : Int
  y : Int
  i : Int
  j : Int
  tall : Bool

def sees (p : Section) (q : Finger) : Prop :=
  p.symbol = q.symbol ∧ p.wall = q.wall ∧
  (-p.l ≤ q.x ∧ q.x ≤ p.r) ∧ (-p.d ≤ q.y ∧ q.y ≤ p.u) ∧
  (3600-p.b ≤ q.i ∧ q.i ≤ p.a) ∧ (3600-p.e ≤ q.j ∧ q.j ≤ p.c) ∧
  (if q.tall then p.leg else p.small) = true

def across (p w : Section) : Prop :=
  p.symbol = w.symbol ∧ p.wall = w.wall ∧
  (p.leg && w.leg || p.small && w.small) = true ∧
  0 ≤ p.r+w.l ∧ 0 ≤ p.l+w.r ∧ 0 ≤ p.u+w.d ∧ 0 ≤ p.d+w.u ∧
  3600 ≤ p.a+w.b ∧ 3600 ≤ p.b+w.a ∧ 3600 ≤ p.c+w.e ∧ 3600 ≤ p.e+w.c

theorem needed {p w : Section} {q : Finger}
    (l : sees p q) (r : sees w q) : across p w := by
  unfold sees at l r; unfold across
  rcases l with ⟨a,b,⟨x,y⟩,⟨z,u⟩,⟨i,j⟩,⟨s,t⟩,f⟩
  rcases r with ⟨aa,bb,⟨xx,yy⟩,⟨zz,uu⟩,⟨ii,jj⟩,⟨ss,tt⟩,ff⟩
  refine ⟨a.trans aa.symm,b.trans bb.symm,?_,?_⟩
  · cases h : q.tall <;> simp [h] at f ff <;> simp [f,ff]
  · omega

-- Per-slice induction starts with *all* productive old boxes, not a
-- canonical representative. An overlap condition is never sufficient.
theorem bridge {X : Type} (prev cut allowed : X → Prop) (edge : X → X → Prop)
    (earlier : ∀ x, prev x → ∃ y, edge x y ∧ cut y)
    (later : ∀ y, cut y → allowed y)
    (reject : ∀ x y, edge x y → allowed y → ¬ prev x) :
    ∀ x, ¬prev x := by
  intro x a
  obtain ⟨y,w,u⟩ := earlier x a
  exact reject x y w (later y u) a

theorem splice {X : Type} {n : Nat} (trajectory : Nat → X)
    (ok : Nat → X → Prop) (endOK : ok n (trajectory n))
    (back : ∀ i, i < n → ok (i+1) (trajectory (i+1)) → ok i (trajectory i)) :
    ok 0 (trajectory 0) := by
  have all : ∀ k, k ≤ n → ok (n-k) (trajectory (n-k)) := by
    intro k
    induction k with
    | zero => simpa using fun _ : 0 ≤ n => endOK
    | succ k ih =>
      intro a
      apply back (n-(k+1)) (by omega)
      rw [show n-(k+1)+1=n-k by omega]
      exact ih (by omega)
  simpa using all n (Nat.le_refl _)

theorem wall (x e d : Int) (u : 1300 ≤ x) (a : 0 ≤ e ∧ e ≤ 2)
    (v : d ≤ 308) : 976 ≤ x-e-d-5-8 := by omega

theorem slide (i b n x endx : Int)
    (p : x+b < 1668) (q : x+n < 1664)
    (t : endx ≤ x+b ∨ (endx ≤ x+n+4 ∧ 1 ≤ i)) :
    endx < 1668 := by omega

theorem aperture (x top low : Int) (a : x ≤ 1638)
    (b : top ≤ x+5) (c : low ≤ max 1620 top) : low < 1644 := by omega
theorem overhead (n r g : Int) (hx : 0 ≤ n ∧ n ≤ 6) (hr : 0 ≤ r ∧ r ≤ n)
    (h : g ≤ 1123+5*r) : g+3 < 1157 := by omega
theorem reenter (door foot : Int) (a : 38 ≤ foot) (b : 3*40 ≤ door) :
    157 ≤ foot + door + 1 - 2 := by omega
theorem coldExit (door foot : Int) (a : 47 ≤ foot) (b : 3*37 ≤ door) :
    157 ≤ foot + door + 1 - 2 := by omega

-- A date is not a choice of an extremal X or a phase on the other date.
theorem fall5 (y m k : Int) (n : 0 ≤ k ∧ k ≤ m)
    (j : min y 1221 - 5*k ≤ 1123) (b : m ≤ 14) :
    y ≤ 1123+5*m := by omega
theorem row5 (y h : Int) (u : y ≤ 1123+5*h) (s : h ≤ 9) :
    y ≤ 1168 := by omega
theorem grant (u n : Nat) :
    1201^2*(u+41*n)*100 ≤ 148*1000^2*(u+41*n) := by omega

-- The n=8 or 9 plain arrival. If the floor-edge slide was used
-- it costs a nonempty further day; charging its 4 twice is not allowed.
theorem noCast (speed : Nat → Nat)
    (bound : ∀ i, 1 ≤ i → i ≤ 9 → speed i ≤ 329-4*i) :
    speed 1 + speed 2 + speed 3 + speed 4 + speed 5 + speed 6 +
    speed 7 + speed 8 + speed 9 ≤ 2781 := by
  have a := bound 1 (by decide) (by decide)
  have b := bound 2 (by decide) (by decide)
  have c := bound 3 (by decide) (by decide)
  have d := bound 4 (by decide) (by decide)
  have e := bound 5 (by decide) (by decide)
  have f := bound 6 (by decide) (by decide)
  have g := bound 7 (by decide) (by decide)
  have h := bound 8 (by decide) (by decide)
  have j := bound 9 (by decide) (by decide)
  omega
theorem corridorFacts :
    2*2781*1001 < 95*60000 ∧
    2*(2781-293)*1001 < 87*60000 ∧
    2*(329*8)*1001 < 95*60000 ∧
    2*(329*7)*1001 < 87*60000 ∧
    2*(370*7)*1001 < 87*60000 := by decide
theorem totalMotion (s total x : Int)
    (u : s ≤ 2781) (c : total ≤ s*1001) (q : 120000*x ≤ 2*total+60000) :
    x < 48 := by omega
theorem priorDay (s total x : Int)
    (u : s ≤ 2590) (c : total ≤ s*1001) (q : 120000*x ≤ 2*total+60000) :
    x < 44 := by omega
theorem freshDrop (s : Int) (wall : 1128 ≤ s) : 1123 < s-3 ∧ 1123 < s-1 := by omega
theorem age (n : Nat) (t : n ≤ 9) : n < 12 := by omega
theorem door (u left right : Int) (a : u ≤ 328)
    (x : left ≤ 1614) (m : (right-left-1)*60000 ≤ 1001*u) :
    max 1620 right ≤ 1620 := by omega
theorem wallClip (d h : Int)
    (w : d ≤ 2) (up : h ≤ 1638) : h+d+3+4 < 1648 := by omega

theorem tenNoCast (u : Nat → Nat)
    (bound : ∀ i, 1 ≤ i → i ≤ 10 → u i ≤ 300-4*i) :
    u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 ≤ 2520 ∧
    u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 10 ≤ 2780 := by
  have a := bound 1 (by decide) (by decide)
  have b := bound 2 (by decide) (by decide)
  have c := bound 3 (by decide) (by decide)
  have d := bound 4 (by decide) (by decide)
  have e := bound 5 (by decide) (by decide)
  have f := bound 6 (by decide) (by decide)
  have g := bound 7 (by decide) (by decide)
  have h := bound 8 (by decide) (by decide)
  have i := bound 9 (by decide) (by decide)
  have j := bound 10 (by decide) (by decide)
  omega
theorem tenFacts :
    2*2780*1001 < 95*60000 ∧
    2*2520*1001 < 87*60000 ∧
    2*(300*9)*1001 < 95*60000 ∧
    2*(300*8)*1001 < 87*60000 ∧
    2*(341*8)*1001 < 95*60000 ∧
    2*(341*7)*1001 < 87*60000 := by decide
theorem slideTime (n i g : Int) (t : n ≤ 10)
    (atSlide : g ≥ 1127) (bound : g-(n-i)*3 ≤ 1123) : i ≤ 8 := by omega
theorem flatStart (ageNow available : Nat) (t : available ≤ 8)
    (h : ageNow ≤ 3) : ageNow + available < 12 := by omega
theorem price (cost : Nat) (br :
    117+40 ≤ cost ∨ 26+91+40 ≤ cost ∨ 25+26+66+40 ≤ cost ∨
    104+40+26 ≤ cost ∨ 3*40+38+1-2 ≤ cost ∨ 3*37+47+1-2 ≤ cost ∨
    4*40-2 ≤ cost ∨ 4*37+38-2 ≤ cost ∨ 5*37-2 ≤ cost) :
    2265 ≤ 738+cost+615+755 ∧ 2301 ≤ 738+cost+615+791 := by omega

-- Slicing before any possible terminal. Excluding one fortunate exit
-- through an individual class is NOT enough: all origins must be covered.
theorem firstSlice (i j n : Nat) (a : i ≤ 99) (h : 104 ≤ j) (z : j ≤ n) :
    i < j ∧ i < n := by omega
theorem pullback {X Y : Type} (real : X → Y → Prop)
    (preimage : X → Prop) (sell : Y → Prop) (can : X → Y → Prop)
    (post : X → Prop)
    (arc : ∀ x y, real x y → can x y)
    (hit : ∀ x, preimage x → ∃ y, real x y ∧ sell y)
    (keep : ∀ x y, can x y → sell y → post x) :
    ∀ x, preimage x → post x := by
  intro x h
  obtain ⟨y,f,b⟩ := hit x h
  exact keep x y (arc x y f) b
~~~~~~

<a id="src-close116-py"></a>
## close116.py

[回到本节](README.md)

~~~~~~python
from receipts6 import *
from payout import look,stats
def again116(n=116,day=80,law='minute'):
    orig={80:('116b','116v'),70:('116c','116w'),60:('116d','116m')}[day]
    return [(day,116),None,orig,newcost(n,law)]
def run(n=116,day=80,mode='both'):
    key='fine'+str(n)+'d'+str(day)
    spec=again116(n,day)
    if mode=='look':
        r=look(spec,key);np.save(SW/(key+'.npy'),r);stats(r)
        return
    smith(key,spec,mode)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),*sys.argv[3:])
~~~~~~

<a id="src-closer6-py"></a>
## closer6.py

[回到本节](README.md)

~~~~~~python
from hitch6 import *
def earlypath(t,old,after):
    u=t+10
    return {f'bridge{t}':(t,u,old,after,mast()),
             f'chain{t}':[(t,u),f'bridge{t}',(old,after),quote(113,'brake',True)]}
def pair(t=60):
    return earlypath(t,'bridge'+str(t+10),'chain'+str(t+10))
def do1(k,how='both'):
    t=int(k[-2:])
    (shareRun if k.startswith('bridge')else smith)(k,pair(t)[k],how)
if __name__=='__main__':do1(*sys.argv[1:])
~~~~~~

<a id="src-dome6-py"></a>
## dome6.py

[回到本节](README.md)

~~~~~~python
from finish6 import *
def withDoor(sc,age=3):
    s=chan.inject(sc.source,'    terminal();\n    if(victory<0)', '''    if(x==333&&a.wr[0]==0){
        if(n<=10&&q==N&&!a.mark&&a.r<=299*XS)return;
        if(n<=8&&(q==B||q==R||q==S)&&a.clk<=AGE&&a.r<=362*XS&&y>=107&&y<=112)return;
    }
    terminal();
    if(victory<0)'''.replace('AGE',str(age)))
    return Scheme(sc.tag,sc.ticks,sc.mode,s)
def angle(n=114):
    a=again116(n,70)
    a[-1]=withDoor(a[-1]);return a
if __name__=='__main__':smith('ten70',angle(),*sys.argv[1:])
~~~~~~

<a id="src-finish6-py"></a>
## finish6.py

[回到本节](README.md)

~~~~~~python
from close116 import *
def prefixMask(k,tail,left,T,put=False):
    # Full take, never warm-start at a real-world position.
    f,x=rebase(*tail,put)
    a=layerkeys(left-1,'j',116)
    days=layerkeys(116-left,tail[1],116-left)
    if T<116:days=days[:T-left-1]+[bytes(4)]
    need(len(a)+len(days)+1==T,'span')
    out=bucket/(k+'In.bin')
    packet=b''.join(a+[x]+days)
    if put:
        need(not out.exists()or out.read_bytes()==packet,'same')
        if not out.exists():out.write_bytes(packet)
    need(out.read_bytes()==packet,'budget')
    return out
parts['full6']=r'''
    if(y<=160||x>=68)flags|=1+2;
    if(y<160){
        if(channel>=680)flags|=32;
        if(channel>=906||x>=100)flags|=4+8+128;
        if(channel>=1420||x>=160)flags|=16;
        if(channel>=1620)key|=K(min(31,(channel-1610)/60))<<57;
    }
'''
def completeSpec(k,rule='full6',n=116,w=False):
    q=prefixMask(k,('116e','116n'),50,n,w)
    return newcost(n,rule),q,chan.sixgrid
def redo(k,v,mode='both'):
    s,y,t=v
    w=mode in ('both','make')
    with tempfile.TemporaryDirectory(dir=SW)as tmp:
        return chan.hall.ledger(bucket,k,s,y,make=w,review=mode!='make',at=None if w else Path(tmp),
                          certify=not w and mode=='check',timeout=280,grid=t)
if __name__=='__main__':
    k=sys.argv[1];mode=sys.argv[2]if len(sys.argv)>2 else 'both'
    redo(k,completeSpec(k,w=mode in('make','both')),mode)
~~~~~~

<a id="src-hitch6-py"></a>
## hitch6.py

[回到本节](README.md)

~~~~~~python
from alloy import *
def offers():
    return {'chain70':[(70,80),'bridge70',('bind80','chain80'),quote(113,'brake',True)],
            'boost70':[(70,80),'bridge70',('bind80','chain80'),quote(113,'minute',True)]}
def hang(k,how='both'):smith(k,offers()[k],how)
if __name__=='__main__': hang(*sys.argv[1:])
~~~~~~

<a id="src-integral6-py"></a>
## integral6.py

[回到本节](README.md)

~~~~~~python
from dome6 import *
def one(n=116,law='minute'):
    return withDoor(newcost(n,law)),bucket/'alld.bin',chan.sixgrid
def checkFull(n,mode='both'):
    k='all'+str(n)
    s,f,g=one(n)
    need(f==bucket/'alld.bin' and n==116,'horizon')
    redo(k,(s,f,g),mode)
if __name__=='__main__':checkFull(116,*sys.argv[1:])
~~~~~~

<a id="src-lastnine-py"></a>
## lastnine.py

[回到本节](README.md)

~~~~~~python
from alloy import *
def nine(sc):
    active=chan.inject(sc.source,'    terminal();\n    if(victory<0)', '''    if(n<=9&&q==N&&x==333&&!a.mark&&a.r<=328*XS&&a.wr[0]==0)return;
    terminal();
    if(victory<0)''')
    return Scheme(sc.tag,sc.ticks,sc.mode,active)
def term(n=113,law='minute'):
    return [(80,113),None,('bind80','chain80'),nine(quote(n,law,True))]
if __name__=='__main__':smith('nine80',term(),*sys.argv[1:])
~~~~~~

<a id="src-late6-py"></a>
## late6.py

[回到本节](README.md)

~~~~~~python
from lastnine import *
def newcost(n,law='spar'):
    return nine(quote(n,law,True))
def stage(n=116):
    v=str(n)
    return {v+'x':(newcost(n),99,n,None),
            v+'y':(mast(n),89,99,v+'x'),
            v+'z':(89,n,newcost(n,'brake'),[(89,v+'y',99),(99,v+'x',n)],v+'y',n)}
def investigate(k,mode='both'):
    v=stage(int(k[:3]))[k]
    if k.endswith('x'):shoot(k,v,mode)
    elif k.endswith('y'):joint(k,v,mode)
    elif k.endswith('z'):shawl(k,v,mode)
    else:raise ValueError(k)
if __name__=='__main__':investigate(*sys.argv[1:])
~~~~~~

<a id="src-mast6-py"></a>
## mast6.py

[回到本节](README.md)

~~~~~~python
from canopy6 import *
def shorten(k,n,put=False):
    f=k+str(n);p=bucket/(f+'.bin')
    z=chan.crop(bucket/(k+'.bin'),n)
    if put:
        need(not p.exists(),'new short');p.write_bytes(z)
    need(p.read_bytes()==z,'crop')
    return f
def mast(n=113,law='spar'):
    return under(chan.gale(n,rule=law))
def strat(k='sp113',how='make'):
    n=int(k[2:])
    s=mast(n)
    eye(s,k,shorten('j',n,how=='make'),how)
if __name__=='__main__':strat(*sys.argv[1:])
~~~~~~

<a id="src-paid6-py"></a>
## paid6.py

[回到本节](README.md)

~~~~~~python
from stairwell import *
def debt6(sc,effort=0):
    # First event at the east side, not necessarily a transition.
    s=sc.source
    code='''    const int n = stopAt-day;
    if (n<=13 && 1240-y>1123+5*(n+1)+3) return;
'''
    if effort>=1:
        code+='''
    int u=max(0,int(a.r));for(auto q0:a.wr)u=max(u,int(q0));
    if(n<=5 && u<1200*XS && x<359){
        int start=max(340,max(x,334+int((max(0,int(a.r))+358)/359)));
        int speed=max(325*XS,u)+6,distance=0;
        for(int k=1;k<=n;k++)
            distance+=(148*(speed+246*k)+35899)/35900;
        if(start+distance+5 < 364) return;
    }
'''
    s=chan.inject(s,'    terminal();\n    if(victory<0)',code+'    terminal();\n    if(victory<0)')
    return Scheme(sc.tag,sc.ticks,sc.mode,s)
def plan():
    return casesSW()+[
        ('hq',debt6(scanner('h',65,'H')),'h'),
        ('h1',debt6(scanner('h',65,'H'),1),'hq'),
        ('j',debt6(chan.jet(116)),'d'),
        ('sp',debt6(chan.spar(116),1),'j')]
def lane(tag,mode='both'):
    k,s,t=next(r for r in plan()if r[0]==tag)
    eye(s,k,t,mode)
if __name__=='__main__':lane(*sys.argv[1:])
~~~~~~

<a id="src-panorama-py"></a>
## panorama.py

[回到本节](README.md)

~~~~~~python
"""Regional viability: use an obligatory DATE, not a guessed movement sequence.
An internal endpoint is a set of colours at exactly one ordinal.
"""
from bulkhead import *
import numpy as np
west=chan.hall.wsl.__globals__['wslpath']
def layerkeys(slotN,out,count,extension=''):
    if not slotN:return []
    f=bucket/(out+extension+'.bin')
    data=f.read_bytes()
    vals=[];p=0
    for i in range(slotN):
        n=struct.unpack_from('<I',data,p)[0]
        need(n<8000000 and p+n*4+4<=len(data),'mask length')
        vals.append(data[p:p+n*4+4]);p+=n*4+4
    if slotN==count:need(p==len(data) and n==0,'horizon')
    return vals
def prevFile(name,left,right,paint=None,write=False,base='j'):
    f=bucket/(name+'Input.bin')
    rows=layerkeys(116,base,116)
    last=paint if paint is not None else bytes(4)
    data=b''.join(rows[left:right-1]+[last])
    if write:
        need(not f.exists()or f.read_bytes()==data,'input')
        if not f.exists():f.write_bytes(data)
    need(f.read_bytes()==data,'curve')
    return f
def gift(s,left,count):
    if not left:return s
    s=chan.inject(s,'void make_board(ifstream &f){', '''string setPath;
void make_board(ifstream &f){ f>>setPath;
''')
    a=s.index("constexpr char entryType")
    b=s.index('#ifndef PROFILE',a)
    beam='''
constexpr char entryType='P';
void launch(){
    static_assert(sizeof(Sky)==48 && sizeof(K)==8);
    ifstream inp(setPath,ios::binary);
    req(inp.good(),"wire file");
    for(unsigned i=0;i<COUNT;i++){
        Sky a{};K k;
        inp.read((char*)&k,8);
        inp.read((char*)&a,48);
        req(inp.good(),"input");
        req(!a.ground||a.ground==1,"packed");
        req(X(k)>=20&&X(k)<=332&&Y(k)>=6&&Y(k)<=227,"position");
        src->put(k,a,0);
    }
    req(inp.peek()==EOF&&src->z.size()==COUNT,"fibre");
}
'''.replace('COUNT',str(count))
    return s[:a]+beam+s[b:]
def keyink(day,spec):
    # Read only *the colours of starts*. Public symbols are independent
    # of the position of objects in the hash table.
    f=bucket/f'plane{day}';bright=read(bucket/'bridge.json')['data'][str(day)]
    need(sh(f)==bright[-1],'source integrity')
    k=bright[1];need(k*56==f.stat().st_size,'rows')
    bits=gzip.decompress((bucket/(spec+'.gz')).read_bytes())
    root=bits[-((k+7)//8+4):]
    need(struct.unpack_from('<I',root,0)[0]==k,'arrival count')
    mask=np.unpackbits(np.frombuffer(root,dtype=np.uint8,offset=4),bitorder='little')[:k].astype(bool)
    need(int(mask.sum())==read(bucket/(spec+'.entry.json'))['data']['roots'][0],'source labels')
    z=np.memmap(f,dtype='u1',mode='r',shape=(k,56))
    p0=z[:,:8].copy().view('<u8').reshape(-1)
    v=p0&131071;q=(p0>>17)&15
    a=z[:,40].astype(np.int32);md=z[:,42].astype(np.int32)
    p=np.where(q<=2,q.astype(np.int32),3+(q.astype(np.int32)-3)*10+a-1)
    p+=73*((q<=1)&(md>0))
    y=v.astype(np.uint32)+(p.astype(np.uint32)<<17)
    raw=np.unique(y)
    prior=layerkeys(day,'j',116)[-1]
    need(raw.size==bright[2] and struct.pack('<I',raw.size)+raw.astype('<u4').tobytes()==prior,'exact public projection')
    words=np.unique(y[mask])
    return struct.pack('<I',words.size)+words.astype('<u4').tobytes()
def dateboard(s,right,left,deadline=113,seal=True):
    # Origin after left active reads. right same convention.
    need((left==0 or left in cuts)and(left+2<=right<=deadline<=116),'interval')
    v=s.source
    args=read(bucket/'bridge.json')['data'].get(str(left))
    v=gift(v,left,args[1]if left else None)
    if right<deadline:
        need(right<104,'early acceptances')
        i=v.index('void early(')
        j=v.index('void census(',i)
        v=v[:i]+'''void early(int,int,int,Sky){}\n'''+v[j:]
        v=v.replace('stopAt-day;',f'stopAt-day+{deadline-right};')
        v=chan.inject(v,'    if(!permitted(x,y,q,a))return;', '''    if(!permitted(x,y,q,a))return;
    if(day==stopAt){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }''')
    return Scheme('D'+str(left),right-left,s.mode,v)
def grid(left):
    if left:
        f=bucket/f'plane{left}'
        m=read(bucket/'bridge.json')['data'][str(left)]
        need(f.stat().st_size==56*m[1]and sh(f)==m[-1],'source')
        return lambda tag:west(f)+'\n'+chan.sixgrid()
    return chan.sixgrid
def shoot(name,spec,kind='both',san=False):
    s,left,right,previous=spec
    write=kind in ('both','make')
    with tempfile.TemporaryDirectory(dir=SW)as tmp:
        if right<s.ticks:window=keyink(right,previous)
        else:window=None
        inp=prevFile(name,left,right,window,write)
        z=dateboard(s,right,left,s.ticks)
        return chan.hall.ledger(bucket,name,z,inp,make=write,review=kind!='make',
                    no_sanitize=not san,at=None if write else Path(tmp),certify=not write and kind=='check',
                    timeout=267,grid=grid(left))
def hallways(n=113):
    return {'peel99':(quote(n,'spar',True),99,n,None),
            'peel89':(mast(n,'spar'),89,99,'peel99')}
if __name__=='__main__':
    tag=sys.argv[1]
    shoot(tag,hallways()[tag],*sys.argv[2:])
~~~~~~

<a id="src-payout-py"></a>
## payout.py

[回到本节](README.md)

~~~~~~python
"""Inspect only accepted edges, no cost assignments."""
from alloy import *
def look(spec,why,source=whole):
    e,s,g=source(why,spec,False)
    t=chan.inject(s.source,'    terminal();\n    if(victory<0)',r'''    cout<<"Z "<<day<<' '<<x<<' '<<y<<' '<<q<<' '<<a.r<<' '<<a.u<<' '<<a.d<<' '<<int(a.charged)<<' '<<int(a.clk)<<' '<<int(a.mark)<<' '<<a.wr[0]<<' '<<a.ax<<' '<<a.ay<<' '<<a.by<<' '<<int(a.grace)<<'\n';
    terminal();
    if(victory<0)''')
    with tempfile.TemporaryDirectory(dir=SW)as tmp:
        d=Path(tmp);m=d/'m';m.write_bytes(g(s.tag).encode())
        v=wsl(chan.hall.compile(d,t),m,str(s.ticks),str(s.mode),'0',d/'all',e,timeout=175)
        need(sh(d/'all')==sh(bucket/(why+'.bin')),'marked run')
    a=np.array([list(map(int,q.split()[1:]))for q in v.splitlines()if q.startswith('Z ')])
    if len(a)==0:return a
    expected=read(bucket/(why+'.checked.json'))['checks'][-1]
    if len(a)!=expected:
        failed=SW/('pay-'+why+'-'+str(time.time_ns())+'.log')
        failed.write_text(v,encoding='utf8')
        print(failed.name,len(a),expected,[q[:70]for q in v.splitlines()if 'Z 'in q and not q.startswith('Z ')][:4])
    need(len(a)==expected,'analysis')
    return np.unique(a,axis=0)
def stats(z):
    if len(z):
        for t in np.unique(z[:,0]):
            r=z[z[:,0]==t]
            print(t,r.shape,len(set(r[:,1])),r.min(0),r.max(0))
            clear=((r[:,3]==2)|(r[:,3]==6)|(r[:,9]>0))*1
            u=np.maximum(r[:,4],r[:,10])
            print('hot',clear.sum(),'top',r[(u*(10+2*clear)).argmax()])
    else:print('empty')
if __name__=='__main__':
    for key in sys.argv[1:]:
        z=look({'down80':narrow80(113,'minute',False),'early80':narrow80(111),'fine80':narrow80()}[key],key)
        np.save(SW/(key+'.npy'),z);stats(z)
~~~~~~

<a id="src-receipts6-py"></a>
## receipts6.py

[回到本节](README.md)

~~~~~~python
"""Read-only validators for the temporal interface."""
from bulb6 import *
import touchdown as realEdge
from checkgeo import runwaygeo
import bulkhead,copy
def upstream():
    links={'chute7':'6ab27cdd348141bee7ddca8572addfa5069529d7c189ab3ea5667828c1c96c05',
           'fuse':'460408b496b7f2a4307a2cb10f0c3666a9ca7e4d1ea43dbffd20a4b4053b46e1',
           'channel6':'44aa203dedaab53bd07c861ed0342670413e9c151d4cf92204e7e3582a66a42f'}
    for k,h in links.items():
        need(sh(P/k/'certificate.json')==h,k)
        a=cert(k)
        for n,v in a['files'].items():need(sh(P/k/n)==v,k+'/'+n)
    need(before.ties7()==cert('chute7')['parents']and before.bill7()['bill']==cert('chute7')['bill'],'door price')
    need(chan.around()==cert('channel6')['proof']['ports'],'transitions')
    old=chan.validate(chan.base6,chan.lineup())
    old['pins']['spara107.bin']=sh(chan.base6/'spara107.bin')
    need(old==cert('channel6')['closure']and chan.prices(old)==cert('channel6')['bill'],'old rate')
    return links
def prepaid(spec):
    n,sc,p=spec
    return sc,bucket/(p+'.bin')if p else None,chan.sixgrid
def atday(n,v):
    s,l,r,_=v
    z=dateboard(s,r,int(l),s.ticks)
    return z,prevFile(n,int(l),r),grid(l)
def brought(n,v):
    s,l,r,prev=v;l=int(l)
    inp=prevFile(n,l,r,keyink(r,prev))
    z,g=pairing(l,r,s,prev)
    return z,inp,g
def playbill(inputs):
    dst=[]
    for n,(sc,inp,gg)in inputs:
        dst.append((n,sc,inp,gg))
    return dst
def wrapped(q):
    e,s,g=q
    return s,e,g
def baseline():
    return [(q[0],prepaid(q))for q in plan()[:-1]]
def small():
    q=pairs6()
    return playbill(baseline()+[
        ('peel99',atday('peel99',q['peel99'])),
        ('bind89',brought('bind89',q['bind89'])),
        ('chain89',wrapped(lacing('chain89',looms()['chain89'],False))),
        ('bind80',brought('bind80',q['bind80'])),
        ('chain80',wrapped(whole('chain80',rates6()['chain80'],False))),
        ('nine80',wrapped(whole('nine80',term(),False)))])
def large(keys):
    result=baseline()
    for mark in keys:
        k='116'+mark
        v=formFor(k)
        if mark=='x':s=atday(k,v)
        elif mark=='y':s=brought(k,v)
        elif mark=='z':s=wrapped(lacing(k,v,False))
        elif mark in 'bcde':s=wrapped(share(k,v,False))
        else:s=wrapped(whole(k,v,False))
        result.append((k,s))
    return result
def catalogue(plan):
    x={};pins={}
    for k,s,inc,g0 in plan:
        x[k]=chan.row(bucket,k,s,inc)
        for e in ['.entry.json','.checked.json','.bin','.gz','.out']:
            pins[k+e]=sh(bucket/(k+e))
        if inc:pins[inc.name]=sh(inc)
    n=[sum(a['checked']['checks'][q]for a in x.values())for q in range(3)]
    return dict(stamps=pins,tests=x,roll=n)
def auditrows(sub,san=False):
    for k,s,inc,g0 in sub:
        with tempfile.TemporaryDirectory(dir=SW)as tmp:
            a=chan.hall.ledger(bucket,k,s,inc,at=Path(tmp),no_sanitize=not san,timeout=480,grid=g0)
            need(a['projection']==sh(bucket/(k+'.bin'))==sh(Path(tmp)/(k+'.bin')),'ledger')
def witness():
    p=read(bucket/'bridge.json')
    need(p['previous']==sh(bucket/'j.entry.json')and
         p['source']==hashlib.sha256(bulkhead.cards(plan()[-2][1]).encode()).hexdigest(),'exporter')
    need(set(p['data'])==set(map(str,cuts)),'days')
    rows=[list(map(int,q.split()[1:]))for q in (bucket/'j.out').read_text().splitlines()if q.startswith('V ')]
    for i in cuts:
        z=next(r for r in rows if r[0]==i)
        f=bucket/f'plane{i}';a=p['data'][str(i)]
        need(a==[z[1],z[3],z[2],sh(f)]and f.stat().st_size==56*z[3],'plane')
    return p
if __name__=='__main__':
    t=small();print([k[0]for k in t]);print(witness()['source'])
    print(catalogue(t)['roll'])
    print(upstream())
~~~~~~

<a id="src-reeve-py"></a>
## reeve.py

[回到本节](README.md)

~~~~~~python
"""Re-open contiguous multi-slice intervals on only certified preimages.
The old label is neither treated as a reachable state nor as an equivalence class.
"""
from tandem6 import *
def curtain(left,words,to=113):
    a=[]
    for p,key,target in words:
        need(p==left and 2<=target-p,'consecutive')
        if a:a.append(keyink(p,key))
        a+=layerkeys(target-p,key,target-p)[:-1]
        left=target
    a.append(bytes(4));need(left==to,'endpoint')
    return a
def lacing(name,spec,write):
    left,right,s,words,root,horizon=spec
    data=curtain(left,words,horizon)
    n=right-left
    need(2<=n<=horizon-left and len(data)==horizon-left,'windows')
    if s.ticks!=n:s=Scheme(s.tag,n,s.mode,s.source)
    data=data[:n-1]+[bytes(4)]
    end=bucket/(name+'In.bin')
    q=b''.join(data)
    if write:
        need(not end.exists()or end.read_bytes()==q,'old input')
        if not end.exists():end.write_bytes(q)
    need(end.read_bytes()==q,'inputs')
    f=ending(left,root,write)
    size=f.stat().st_size//56;need(size>0,'extinguished')
    launch=Scheme('L'+str(left),n,s.mode,gift(s.source,left,size))
    return end,launch,lambda tag:west(f)+'\n'+chan.sixgrid()
def shawl(name,spec,mode='both',san=False):
    w=mode in ('both','make')
    b,s,g=lacing(name,spec,w)
    with tempfile.TemporaryDirectory(dir=SW)as t:
        return chan.hall.ledger(bucket,name,s,b,make=w,review=mode!='make',at=None if w else Path(t),
                certify=not w and mode=='check',no_sanitize=not san,timeout=270,grid=g)
def looms():
    pair=[(89,'bind89',99),(99,'peel99',113)]
    return {'chain89':(89,113,quote(113,'brake',True),pair,'bind89',113)}
if __name__=='__main__':
    n=sys.argv[1];shawl(n,looms()[n],*sys.argv[2:])
~~~~~~

<a id="src-runway6-py"></a>
## runway6.py

[回到本节](README.md)

~~~~~~python
"""A joint positional/time cut in the receiving hallway. No caps taken from a replay."""
from mast6 import *
def narrow(s,hot=7):
    # P includes one transition rounding and one unspent pending multiplier.
    # n <=7. Need 1668 (or 1664 + down slide; never on final step).
    # No speed-increasing normal jump unless before a new launch.
    return chan.inject(s,'    terminal();\n    if(victory<0)', '''
    if(n<=HOT&&u<1200*XS){
        int start=max(340,max(x,334+(max(0,int(a.r))+358)/359));
        if(start+5<364){
            bool mark=a.mark||q==F||q==S;
            auto mul1=[](int i){return (1201*i+999)/1000;};
            int v0=u+6;
            int v=max(325*XS,mark?mul1(v0):v0);
            int b=v+(mark?296:246);
            auto maxDist=[&](int t){
                int points=max(t*v,(t-1)*mul1(v));
                if(t>=2)points=max(points,b+(t-2)*mul1(b));
                return (2*points+359)/718;
            };
            if(start+maxDist(n)<388&&(!n||start+maxDist(n-1)<384))return;
        }
    }
    terminal();
    if(victory<0)'''.replace('HOT',str(hot)))
def down(s):
    return chan.inject(s,'    terminal();\n    if(victory<0)', '''    if(n<=13 && 1240-y>1123+4*(n+1)+3)return;
    terminal();
    if(victory<0)''')
def rating(sc,plain=False,hot=7):
    v=narrow(sc.source,hot)
    if not plain:v=down(v)
    return Scheme(sc.tag,sc.ticks,sc.mode,v)
def quote(n=113,law='brake',plain=False,hot=7):
    return rating(mast(n,law),plain,hot)
if __name__=='__main__':eye(quote(),*sys.argv[1:])
~~~~~~

<a id="src-stairwell-py"></a>
## stairwell.py

[回到本节](README.md)

~~~~~~python
"""First 6 to last western descent on 6a: 2-room impulse."""
from pathlib import Path
import sys
SW=Path(__file__).resolve().parent
sys.path.insert(0,str(SW.parent/'chute7'))
from verify_chute import *
import verify_chute as before
import verify_channel as chan
import time,tempfile
bucket=SW/'ink'
parts=chan.rules
def scanner(tag,n,k='D',law=None,mode=320):
    a=chan.make(k,n,mode,rule=law)
    s=a.source
    return Scheme(a.tag,n,mode,s)
def eye(sc,name,prev=None,kind='both',san=False):
    m=kind in ('make','both')
    with tempfile.TemporaryDirectory(dir=SW)as tmp:
        d=bucket/(prev+'.bin')if prev else None
        return chan.hall.ledger(bucket,name,sc,d,make=m,review=kind!='make',
                    no_sanitize=not san,at=None if m else Path(tmp),certify=not m and kind=='check',
                    grid=chan.sixgrid)
def casesSW():
    return [('d',scanner('d',116),None),('l',scanner('l',90,'L'),None),
            ('h',scanner('h',65,'H'),None)]
def do(k,kind='both'):
    for key,sc,mask in casesSW():
        if k==key:eye(sc,k,mask,kind);return
    raise ValueError(k)
if __name__=='__main__':do(*sys.argv[1:])
~~~~~~

<a id="src-stitch6-py"></a>
## stitch6.py

[回到本节](README.md)

~~~~~~python
from reeve import *
def rebase(source,target,write):
    e=bucket/(source+'.endpoint')
    f=bucket/(target+'.endpoint')
    records=read(bucket/(target+'.entry.json'))['data']['roots']
    k=records[1];need(e.stat().st_size==56*k,'source count')
    raw=gzip.decompress((bucket/(target+'.gz')).read_bytes())
    b=raw[-(4+(k+7)//8):]
    need(struct.unpack_from('<I',b)[0]==k,'colour count')
    u=np.unpackbits(np.frombuffer(b,dtype=np.uint8,offset=4),bitorder='little')[:k].astype(bool)
    need(u.sum()==records[0]and u.any(),'filtered count')
    d=np.memmap(e,mode='r',dtype='u1',shape=(k,56))[u]
    idx=d[:,:8].copy().view('<u8').reshape(-1)
    stamp=idx&131071;q=((idx>>17)&15).astype(np.int32)
    j=q.copy()
    j[q>2]=(3+10*(q-3)+d[:,40].astype(np.int32)-1)[q>2]
    j+=73*((q<=1)&(d[:,42]>0))
    keys=np.unique(stamp.astype(np.uint32)+(j.astype(np.uint32)<<17))
    need(keys.size==records[2],'public markers')
    if write:
        need(not f.exists()or f.read_bytes()==d.tobytes(),'file')
        if not f.exists():f.write_bytes(d.tobytes())
    need(f.read_bytes()==d.tobytes(),'endpoint')
    return f,struct.pack('<I',keys.size)+keys.astype('<u4').tobytes()
def whole(name,setup,write):
    src,previous,old,body=setup
    left=src[0];n=body.ticks
    if previous:
        start,span=src
        q=keyink(left,previous)
        seq=layerkeys(span-left,previous,span-left)[:-1]
        proof=ending(left,previous,write)
        _,a=rebase(*old,write)
        trail=layerkeys(n-span,old[1],n-span)
        data=b''.join(seq+[a]+trail)
    else:
        # Re-issue (earlier or equal deadline) using a subset at origin.
        start,earlier=src
        proof,_=rebase(*old,write)
        days=layerkeys(earlier-left,old[1],earlier-left)
        data=b''.join(days[:n-left-1]+[bytes(4)])
    f=bucket/(name+'In.bin')
    if write:
        need(not f.exists()or f.read_bytes()==data,'immutable')
        if not f.exists():f.write_bytes(data)
    need(f.read_bytes()==data,'mask')
    size=proof.stat().st_size//56
    evt=Scheme('L'+str(left),n-left,body.mode,gift(body.source,left,size))
    return f,evt,lambda tag:west(proof)+'\n'+chan.sixgrid()
def rates6():
    return {'chain80':[(80,89),'bind80',('bind89','chain89'),quote(113,'brake',True)]}
def smith(name,setup,mode='both',san=False):
    w=mode in ('make','both')
    e,r,c=whole(name,setup,w)
    with tempfile.TemporaryDirectory(dir=SW)as ch:
        return chan.hall.ledger(bucket,name,r,e,make=w,review=mode!='make',no_sanitize=not san,
            at=None if w else Path(ch),certify=not w and mode=='check',timeout=274,grid=c)
if __name__=='__main__':
    key=sys.argv[1]
    smith(key,rates6()[key],*sys.argv[2:])
~~~~~~

<a id="src-sums6-py"></a>
## sums6.py

[回到本节](README.md)

~~~~~~python
from receipts6 import *
from fractions import Fraction as Q
import math
def ledgerWest():
    q=cert('channel6')
    paths=q['proof']['ports']['paths'];three=[p for p in paths if len(p)==4];four=[p for p in paths if len(p)==5]
    need(three==[[v,'6','6a','6b']for v in ('5','6a','6z','6zb')] and
         len(four)==4 and all(v[0]in('5a','6z','6zb')for v in four),'short returns')
    _,r,_,_=atlas()
    clean=sorted({'6','6a','6z','5','5a'})
    typ={n:sorted(set(a['type']for a in r[n]['entities']+r[n]['triggers']))for n in clean}
    need(not set(sum(typ.values(),[]))-set('spikesUp spikesRight spikesLeft spikesDown wire dashBlock checkpoint jumpThru spring zipMover refill lightbeam strawberry changeRespawnTrigger fakeWall cameraTargetTrigger'.split()),'camera')
    need([a['type']for a in r['6a']['triggers']]==['cameraTargetTrigger'] and
        'NextTransitionDuration'not in (KB/'CameraTargetTrigger.cs').read_text(encoding='utf-8-sig'),'look only')
    # Sieve upper 7000 before 6 clips and the cold growth part of Fuse.
    z=[7000]
    for t in range(1,47):
        v=z[max(0,t-12)]
        for _ in range(min(12,t)):v=(100001*v+99999)//100000+52
        z.append(max((z[-1]*100001+99999)//100000+52,(1201*v+999)//1000))
    need(z[46]==18451 and Q(z[46]*4473933,268435456)+Q(1,1000)<308 and
         1300-308-5-2-8>=976,'non-skip')
    need(r['6zb']['x']+r['6zb']['width']==976 and r['6']['x']+4==1300,'west')
    west=cert('siphon')['layers']
    need([west[i]['touch']for i in ('A','W','low')]==[38,42,40],'first west')
    return dict(three=three,four=four,cameras=typ,speeds=z,
        fees={'threeOrdinary':3*40-2+38+1,'threeFar':3*37-2+47+1,
               'fourOrdinary':4*40-2,'fourWest':4*37-2+38,'other':5*37-2})
def split6(q,after):
    rows=q['tests']
    for label in ['h1','l',after]:
        a=rows[label]
        need(a['entry']['data']['roots'][0]==a['checked']['checks'][-1]==0,'exclusion')
    def limit(k):
        # A rejected horizon supplies at least one more read.
        a=rows[k]['entry'];need(a['data']['first']==0,'not through timer')
        return a['scenario'][1]+1
    need(limit('l')==91 and limit('h1')==66 and rows['j']['entry']['data']['first']==104,'reconstruct')
    initial=cert('channel6')['bill']['options']
    need(initial['lower'][0]==26 and initial['high'][:2]==[25,26]and initial['rebuilt in 6a']==[104,40,26],'reserve')
    return [26+limit('l')+40,25+26+limit('h1')+40,104+40+26]
def wallet(q,after,base,dead):
    west=ledgerWest();costs=split6(q,after)
    need(q['tests'][after]['entry']['scenario'][1]+base==dead,'suffix date')
    lc=min(dead+1+40,*costs,*west['fees'].values())
    a=cert('chute7')['bill'];need(a['toK']==148 and a['mid']==763 and a['first6']==738,'last')
    d=before.duel(before.prices7())['proof']['result']
    need(d==[615,615,615],'rebuild graph')
    H=lc+d[0]+738;x,y=[H+v for v in a['after9']]
    need(y<=cert('fuse')['guard'],'arithmetic')
    b={**a,'toK':lc,'mid':lc+d[0],'first9':H,'lower':x,'west':y,
       'fork':[H+u for u in a['segment']],'ms':17*x,'westMs':17*y,'gap':a['upper']-x}
    return dict(west=west,reset=costs,direct=dead+41,bill=b)
def cylinder():
    # Independent arithmetic checks for the small hallway.
    dt=Q(4473933,268435456)
    need(60*dt< Q(1001,1000)and dt/6<Q(1,359),'horizontal dt')
    need(Q(1201,1000)**2<Q(148,100)and Q(1201,1000)*246<296,'paid')
    need(9*4+Q(1,10)<105 and 9<12,'lock')
    need(105-6*16>0 and 2*Q(16,60)+Q(1,2)<5,'gravity')
    need((max(169707,170000)*dt)/1000+Q(1,1000)<3 and
         Q(901*7,60)*dt<2 and Q(49)*dt<1,'snap')
    totals=[]
    for n in range(1,10):
        coast=sum(329-4*j for j in range(1,n+1))
        rates=[coast,329*(n-1),370*max(n-2,0)]
        dist=[math.floor(Q(1,2)+Q(u*1001,60000))for u in rates]
        need(max(dist)<48 and (n==9 or max(dist)<44)and dist[2]<44,'distance')
        totals.append([rates,dist])
    # The cones used at each threshold, independently in rational arithmetic.
    per=[]
    for n in range(8):
        row=[]
        for marked in (0,1):
            def quote(speed,t):
                h=math.ceil(Q(1201,1000)*(speed+6)) if marked else speed+6
                v=max(h,1950);b=v+(296 if marked else 246)
                p=max(t*v,(t-1)*math.ceil(Q(1201,1000)*v))
                if t>=2:p=max(p,b+(t-2)*math.ceil(Q(1201,1000)*b))
                return math.floor(Q(p,359)+Q(1,2))
            def fits(speed):
                return quote(speed,n)<48 and (n==0 or quote(speed,n-1)<44)
            lo=-1;hi=7200
            while hi-lo>1:
                t=(lo+hi)//2
                if fits(t):lo=t
                else:hi=t
            need((lo<0 or fits(lo))and (hi==7200 or not fits(hi)),'threshold')
            row.append(lo)
        per.append(row)
    need(per[7][0]>=1950,'seventh')
    return dict(free=totals,limitsAt1620=per)
if __name__=='__main__':
    print(ledgerWest()['fees'],cylinder())
~~~~~~

<a id="src-tandem6-py"></a>
## tandem6.py

[回到本节](README.md)

~~~~~~python
from binding import *
def pairs6():
    return {**hallways(),
       'bind89':hallways()['peel89'],
       'bind80':(mast(),'80',89,'bind89'),
       'bind70':(mast(),70,80,'bind80'),
       'bind60':(mast(),60,70,'bind70'),
       'bind50':(mast(),50,60,'bind60')}
def duo6(tag,kind='both'):
    a,left,b,c=pairs6()[tag];joint(tag,(a,int(left),b,c),kind)
if __name__=='__main__':duo6(*sys.argv[1:])
~~~~~~

<a id="src-touchdown-py"></a>
## touchdown.py

[回到本节](README.md)

~~~~~~python
"""Real chapter-start tests for the 6a support and box meeting tests."""
from checkgeo import *
def plate6():
    tape=g.join(g.ROW)
    raw=g.sim.expand(tape)
    full,=g.runs([dict(inputs=tape,time=True,stop_on_room=False)])
    need(full['time']==2887*170000 and full['events'][-1][1:]==['cutscene','end_city'],'chapter')
    start=read(g.START)['frame']
    first=next(i-start for i,k,t in full['events']if k=='entered'and t=='6a')
    need(full['times'][first-1]//170000==973 and first==read(video.game('6a'))['frame']-start,'seam')
    check=[['3','5,R','15,L'],['4','4,R','15,L']]
    root=g.sim.expand(g.ROW[7])[:23]
    need(root==g.sim.expand(check[0])and sum(p!=q for p,q in zip(root,g.sim.expand(check[1])))==1,'change')
    def ask(y):return dict(inputs=g.sim.compress(y),time=True,player=True,rows='last',stop_on_room=False)
    keys=[(i,k)for i in (0,1)for k in (21,22,23)]
    incoming={q:g.sim.expand(seq)for q,seq in enumerate(check)}
    batch=[ask(incoming[i][:k])for i,k in keys]
    comparisons=g.runs([ask(raw[:first]+incoming[i][:k])for i,k in keys])
    matches=[]
    tokens=['Position','movementCounter','Speed','wallSpeedRetentionTimer','dashAttackTimer','Dashes']
    for (i,k),game,row in zip(keys,comparisons,video.bat('6a',batch),strict=True):
        p=game['player']
        need(game['time']==(973+k-3)*170000 and row['time']==(k-3)*170000,'tick')
        need(all(p[n]==row['player'][n]for n in tokens),'original input')
        matches.append([i,k,game['time']//170000,*[p[n]for n in tokens]])
    need(matches[0][3]==[1667,-1128]and matches[1][3]==[1668,-1125] and
        matches[1][5][1]==160 and matches[2][3]==[1668,-1123]and
        matches[4][3]==[1667,-1128]and matches[4][5][1]==0,'one input')
    return dict(first=first,original=sh(g.START),incoming=sh(video.game('6a')),moves=check,rows=matches)
if __name__=='__main__':print(plate6())
~~~~~~

<a id="src-verify-sluice-py"></a>
## verify_sluice.py

[回到本节](README.md)

~~~~~~python
"""No scores or saved player states used as an exclusion premise."""
from integral6 import *
from sums6 import wallet,cylinder
import argparse
def form6():
    seq=playbill(large('xyzbvcwdmen')+[('alld',completeSpec('alld')),('all116',one())])
    need([x[0]for x in seq]=='d l h hq h1 j 116x 116y 116z 116b 116v 116c 116w 116d 116m 116e 116n alld all116'.split(),'plan')
    return seq
def data6(seq):
    a=catalogue(seq)
    rows=a['tests']
    trace=[]
    for tag,s,inc,_ in seq:
        d=rows[tag]['entry']['data']
        need('1240-y>1123+4*'not in s.source,'not stronger')
        trace.append([tag,s.ticks,d['first'],*d['roots'][:2],d['slots']])
    need(trace[-1]==['all116',116,0,0,51,0] and trace[-2][2]==106,'new')
    need(trace[5][2]==104 and trace[6][4]==2191134 and trace[12][3]==25728,'window')
    need([q[2]for q in trace[:6]]==[92,0,64,64,0,104],'calendar')
    for i in 'xyzbvcwdmen':
        name=f'116{i}.endpoint'
        a['stamps'][name]=sh(bucket/name)
    a['stamps']['bridge.json']=sh(bucket/'bridge.json')
    return a,trace
def arithmetic6():
    a=cylinder();n=10
    # The ten-read arrival after the lower-speed class; the second item in
    # each line is the separate maximum before a possible four-column slip.
    table=[[sum(300-4*j for j in range(1,n+1)),sum(300-4*j for j in range(1,n))],
           [300*(n-1),300*(n-2)],[341*(n-2),341*(n-3)]]
    need(all(x*2002<95*60000 and y*2002<87*60000 for x,y in table),'10')
    need(1133+8*5<1205 and 3+8<12 and 1614+7<=1621 and 1621+2*8<1664,'flat')
    need(max(sum((-105+16*i)for i in range(j))for j in range(1,11))<0,'up')
    need(max(sum((-52+16*i)for i in range(j))for j in range(1,10))*1001<4*60000,'short')
    return dict(corridor=a,ten=table)
def films6():
    sample=chan.test6.sample(False,True);v=sample['cases']['values']+sample['early']['rows']
    full=chan.test6.breadth(v)
    need(len(v)==805 and len(full)==4025,'test corpus')
    stats={}
    for p in ['minute','full6']:
        # Body only: a single real step is not a proof that a suffix can be bought.
        m=chan.gale(116,rule=p)
        stats[p]=chan.test6.check(m,full,p)
        need(stats[p]=='tested 4025 miss 0 terminal 0',p)
    return dict(inlets=stats,door=realEdge.plate6())
def verify(write=False,films=False,planes=False,arcs=None,sanitize=False):
    end=SW/'certificate.json';need(not write or not end.exists(),'new file')
    old=upstream()
    port=runwaygeo()
    lift=witness()
    if planes:need(bulkhead.extract(False)==lift,'bridge')
    p=form6()
    if arcs:
        i,j=arcs;need(0<=i<j<=len(p),'range')
        auditrows(p[i:j],sanitize)
    c,t=data6(p)
    fee=wallet(c,'all116',0,116)
    need([fee['bill'][i] for i in 'toK lower west ms westMs gap'.split()]==[157,2265,2301,38505,39117,622],'bill')
    z=arithmetic6()
    tests=SW/'checkpoints.json'
    if films or write:keep(tests,films6(),write)
    recorded=read(tests)
    need(len(recorded['door']['rows'])==6 and len(recorded['inlets'])==2,'seeds')
    v=chan.panes.proofs(write,SW,'Chord.lean','Sluice')
    files='verify_sluice integral6 dome6 sums6 close116 finish6 receipts6 touchdown checkgeo late6 bulb6 lastnine alloy stitch6 reeve tandem6 binding panorama bulkhead runway6 mast6 canopy6 paid6 stairwell payout'.split()
    pins={f:sh(SW/f)for f in [z+'.py' for z in files]+['Chord.lean','Sluice.lean',tests.name,'lean-1797838868117396900.log','pay-down80-1797838349612357600.log']}
    pins['lean-1797840378702668500.log']=sh(SW/'lean-1797840378702668500.log')
    keep(end,dict(parents=old,files=pins,physical=port,planes=lift,closure=c,rows=t,calculations=z,lean=v,
           **fee,liveGameAdvanced=False,scope='First 6 to last K. Fixed map, ordinary 1A.'),write)
    print('Sluice',fee['bill']['lower'],fee['bill']['west'],fee['bill']['gap'],len(v),c['roll'],sh(end))
if __name__=='__main__':
    z=argparse.ArgumentParser()
    for k in ('write','films','planes','sanitize'):z.add_argument('--'+k,action='store_true')
    z.add_argument('--arcs',type=int,nargs=2)
    verify(**vars(z.parse_args()))
~~~~~~
