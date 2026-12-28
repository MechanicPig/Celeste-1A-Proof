# gondola8 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Gondola.lean](Gondola.lean)

- [billGD.py](#src-billgd-py)
- [cancelGD.py](#src-cancelgd-py)
- [cartGD.py](#src-cartgd-py)
- [checksGD.py](#src-checksgd-py)
- [counterGD.py](#src-countergd-py)
- [Docket.lean](#src-docket-lean)
- [Expenses.lean](#src-expenses-lean)
- [geometryGD.py](#src-geometrygd-py)
- [gondola.py](#src-gondola-py)
- [guardGD.py](#src-guardgd-py)
- [kernelGD.py](#src-kernelgd-py)
- [lanesGD.py](#src-lanesgd-py)
- [originGD.py](#src-origingd-py)
- [portGD.py](#src-portgd-py)
- [receiptGD.py](#src-receiptgd-py)
- [relaysGD.py](#src-relaysgd-py)
- [resetGD.py](#src-resetgd-py)
- [rideGD.py](#src-ridegd-py)
- [settleGD.py](#src-settlegd-py)
- [signGD.py](#src-signgd-py)
- [spurGD.py](#src-spurgd-py)
- [tailGD.py](#src-tailgd-py)
- [testGD.py](#src-testgd-py)
- [trailGD.py](#src-trailgd-py)
- [verify_gondola.py](#src-verify-gondola-py)

<a id="src-billgd-py"></a>
## billGD.py

[回到本节](README.md)

~~~~~~python
"""Price an exit cohort as a set. Include every read, every member of both V histories."""
from gondola import *
from lanesGD import *
from portGD import storyGD
from collections import Counter
def inputGD(name,t1,t2,root=GDQ):
    v=np.concatenate([np.fromfile(root/(name+k+'.bin'),dtype=wp.grainG)for k in 'AW'])
    v=v[(v['t']>=t1)&(v['t']<=t2)]
    need(len(v)>0,'inputs')
    need(np.all((v['y']<=80)&(v['y']>=54)&(v['x']>=341)&(v['x']<=352)),'mouth')
    need(np.all(v['band']==0),'kick') # only None or low residuals in the deliveries used
    z=np.empty(len(v),dtype=np.dtype([('id','<u8'),*wp.grainG.descr[4:]]))
    need(z.dtype.itemsize==56,'camera')
    z['id']=v['x']-168+(v['y']<<9)+(v['q']<<17)
    for k in v.dtype.names[4:]:z[k]=v[k]
    # Do not import Viaduct's fastfall axis as an attack timer.
    z['i2']=18
    return z.tobytes()
def buyerGD(path,n,t,cut=0,fn=None):
    # n=receiver deadline, t=last early sensor date
    u,m,s,g=wspike.thornW(n,31,67,'arcA')
    need(u==n and 0<=t<n,'horizon')
    N=path.stat().st_size//56
    s=chan.inject(s,'i<41316;',f'i<{N};')
    s=tilesGD(s)
    if cut:
        # onsetW partition, no arc lost
        s=chan.inject(s,'    if(day<=6)key', '''    if(max(int(a.r),int(a.wr[0]))>=1280){
        key|=K(1)<<54;
        key|=K(min(63,max(0,int(a.r)-1260)/60))<<47;
        key|=K(a.i1+2*a.leg)<<55;
    }
    if(day<=6)key''')
    s=chan.inject(s,'    int cap=0;',f'    int cap={t};')
    s=chan.inject(s,'void settle(int x,int y,int q,Sky a){',r'''struct Item{int t,x,y,q;Sky a;};
static_assert(sizeof(Item)==64);vector<Item> sale[LANES];ofstream out;
void settle(int x,int y,int q,Sky a){''')
    s=chan.inject(s,'    if(A)census(2,x);',f'''    if((A||B)&&day<={t})sale[who].push_back({{day,x,y,q,a}});
    if(A)census(2,x);''')
    s=chan.inject(s,'    for(day=1;day<=stopAt;day++){\n        drive();if(outcome())break;',r'''    out.open(argv[5],ios::binary);req(out.good(),"open");
    for(day=1;day<=stopAt;day++){
        drive();
        for(auto &v:sale){
            if(!v.empty())out.write((char*)v.data(),v.size()*sizeof(Item));
            req(out.good(),"tickets");v.clear();
        }
        if(outcome())break;''')
    if fn:s=fn(s)
    return s,wp.r8.city8(origin=path),m
def receiptGD(a):
    def stats(q):
        if not len(q):return []
        return [int(min(q['t'])),int(max(q['t'])),len(q),int(max(q['r'])),int(max(q['wr']))]
    return [stats(a[a['x']<=188]),stats(a[a['x']>=236])]
def seeGD(tag,k,n,t=None,cut=0,th=10,fn=None,data=None):
    if t is None:t=n-40
    if data is None:data=(WT/'arcA.clean').read_bytes()if k=='arc'else inputGD(k[:-2],int(k[-2:]),int(k[-2:]))
    with tempfile.TemporaryDirectory(dir=GDQ)as q:
        path=Path(q)/'input';path.write_bytes(data)
        s,g,m=buyerGD(path,n,t,cut,fn)
        target=GDQ/(tag+'.rider')
        need(not target.exists(),'used')
        y=runGD(tag,s,g,[n,m,0,target],flags=(*TFLAGS,'-DLANES='+str(th)),mem=15100000000)
        a=np.fromfile(target,dtype=wp.grainG)
        print(tag,len(data)//56,receiptGD(a),y.splitlines()[-2],flush=True)
    return a
if __name__=='__main__':
    for z in sys.argv[1:]:
        tag,k,*t=z.split(':')
        seeGD(tag,k,*map(int,t))
~~~~~~

<a id="src-cancelgd-py"></a>
## cancelGD.py

[回到本节](README.md)

~~~~~~python
"""Negative / ablation tests. Never claim a faster run from an alarm."""
from counterGD import *
def pairedGD(mode='pay',end=169):
    c=residentsGD(end)
    if mode=='free':
        c=[(89,'any',c[-1][2])]+c[1:]
    if mode=='all':
        c=[(89,'early',c[0][2]+c[-1][2])]+c[1:]
    if mode=='downgrade':
        c=[(d,m,inputGD('high',d,d))if d==89 else (d,m,r) for d,m,r in c]
    if mode=='tick':
        c=[(d,m,r+c[-1][2])if d==93 else (d,m,r) for d,m,r in c]
    return pasteGD(c,end-90,2)
def challengeGD(tag,option):
    pack,data,fn=pairedGD(option)
    def census(s):
        s=fn(s)
        # Do not serialize these alternative trigger records.
        a=s.index('sale[who].push_back')
        b=s.index(';',a)
        return s[:a]+'''(void)0'''+s[b:]
    a=seeGD(tag,'all',79,39,1,9,census,data)
if __name__=='__main__':
    for p in sys.argv[1:]:challengeGD(*p.split(':'))
~~~~~~

<a id="src-cartgd-py"></a>
## cartGD.py

[回到本节](README.md)

~~~~~~python
"""Partition by the interval of first contact with the secondary motor.
Each possible launch day, including never, is in a branch. No earlier
clasp or ride is assumed unless this branch elects that sensor."""
from gondola import *
from spurGD import *
def rowsGD(tag):
    a=[int(u)for u in tag.split('_')]
    need(len(a)==6,'terms')
    k,r,b,lo,hi,bits=a
    return k,r,b,lo,hi,bits
def exactSignGD(s):
    # Outward cell calculation uses +-1 on the numerator; it can include
    # an impossible integer step of the opposite sign. The sign guard is
    # prior to intersection. Keep the original width assertion.
    s=chan.inject(s,'    for(int n=max(lo,f-z1);n<=min(hi,f-z0);n++){', '''    for(int n=max(lo,f-z1);n<=min(hi,f-z0);n++){
        if((n<0&&a.d<0)||(n>0&&a.u<0))continue;''')
    return chan.inject(s,"exit(4);","fflush(stderr);_Exit(4);")
def vehicleGD(tag,review=False):
    k,r,b,lo,hi,bits=rowsGD(tag)
    need(1<=lo<=hi<=60 and k in (0,1)and 40<=b<=r<=60,'fares')
    s=stageGD(review,1)
    if k:s=eastGD(s)
    s=tilesGD(s,True)
    s=spurGD(s,bits)
    # bit 16 only changes grouping in the thin corridor
    if bits&16:
        s=chan.inject(s,'    int band=max(int(a.r),int(a.wr[0]));',r'''    if(x>=260&&y<=149&&ph==2){
        key|=K(a.r>0)<<62;
        key|=K(a.l>0)<<33;
    }
    int band=max(int(a.r),int(a.wr[0]));''')
    if bits&32:s=exactSignGD(s)
    c=chan.inject
    s=c(s,'    if(!bAge&&x>=',f'    if(!bAge&&day>={lo}&&day<={hi}&&x>=')
    if hi<60:
        s=c(s,'    if(bAge)census(3,bAge);', f'''    if(!bAge&&day>={hi})return;
    if(bAge)census(3,bAge);''')
    return s
def vehicleRunGD(name,plan,tape='lens16979',th=11,audit=False):
    k,r,b,lo,hi,bits=rowsGD(plan)
    lot=lotsGD([(tape[:-2],int(tape[-2:]))],r,b,k)
    print(name,plan,len(lot),flush=True)
    need(len(lot)>0,'lot')
    run=vehicleGD(plan,audit)
    with tempfile.TemporaryDirectory(dir=GDQ)as d:
        inp=Path(d)/'root';inp.write_bytes(lot.tobytes())
        u=runGD(name,run,wp.sceneW(),['-',inp,61-r,61-b,61,0,0,1],
                flags=(*TFLAGS,'-DLANES='+str(th)),mem=15000000000,ttl=500)
    rows=[list(map(int,l.split()))for l in u.splitlines()if l and l[0].isdigit()]
    print(name,u.splitlines()[-2],max(max(r[1:5])for r in rows),flush=True)
    return u
if __name__=='__main__':
    for z in sys.argv[1:]:
        name,p,*extra=z.split(':')
        vehicleRunGD(name,p,*extra)
~~~~~~

<a id="src-checksgd-py"></a>
## checksGD.py

[回到本节](README.md)

~~~~~~python
"""Positive pressure tests, legacy controls, and exact domain accounting."""
from gondola import *
from settleGD import *
from originGD import tapGD,dryPairGD,pairedGD
def oldTablesGD():
    root=cert('windlass8')
    need(sh(WI/'certificate.json')==oldGD()['parents']['windlass8'],'clock')
    a,b=root['handoff']['static'];c=root['handoff']['mobile'][0]
    r0,r1=WT/'arcKh.out',WT/'rigA.dyn'
    need(sh(r0)in b['data'] and sh(r1)==c['log'],'tables')
    def rows(p):
        return [list(map(int,t.split()))for t in p.read_text().splitlines()if t and t[0].isdigit()]
    i0,i1=GDQ/'iceCon.txt',GDQ/'rigCon.txt'
    x0,x1,y0,y1=map(rows,[r0,r1,i0,i1])
    need(len(x0)==len(y0)==72 and [x[:20]for x in x0]==y0,'static legacy')
    need(len(x1)==len(y1)==48 and [x[:15]for x in x1]==[q[:15]for q in y1],'vehicles legacy')
    issued=[int(z.split()[2])for z in i1.read_text().splitlines()if z.startswith('F ')]
    for t,u,h in zip(x1,y1,issued,strict=True):
        need(t[15:]==[329,h,u[19]],'motor purchase')
    return [sh(i0),sh(i1),len(y0),len(y1)]
def boxesGD(v):
    hist=v['hist']
    need([[j for j,w in enumerate(a)if w]for a in hist]==[list(range(24,40)),list(range(36,40))],'launch range')
    claims={};plans={}
    n=v['n']
    total=0
    for name,tag in fixtures.items():
        a=saleGD(name)
        k,r,b,lo,hi,bits=rowsGD(tag)
        need(a['size']==sum(hist[k][n-r:n-b+1])>0,'batch size')
        plans[name]=a
        total+=a['report']['cleared']
        for t in range(n-r,n-b+1):
            for h in range(lo,hi+1):
                key=(k,t,h)
                need(key not in claims,'partition')
                claims[key]=name
    universe={(k,t,h)for k,b in enumerate(hist)for t,v in enumerate(b)if v for h in range(1,61)}
    need(set(claims)==universe,'missing')
    need(sum(hist[0])==2445190 and sum(hist[1])==17812,'volume')
    return dict(parts=plans,domain=len(universe),possible=sum(map(sum,hist)),writes=total)
def compareGD():
    x=tapGD()
    a,b=dryPairGD()
    need(a[2]==b[2]and a[-1]==57 and a[5]==18 and b[5]==0 and b[-1]==55,'earliest')
    # Static profiles through an identical horizon; all rows in the receiver
    # are identical C++ except the counters, the sizes of age 0, and output.
    p=(GDQ/'unpaid.txt').read_bytes()
    free=acceptGD(p.decode(),79);paid=read(pathGD('core.json'))['report']
    r=[]
    for tab in (free,paid):
        r.append([next(i[0]for i in tab['table']if i[k])for k in [7,8,9,10]])
    need(r==[[20,32,33,35],[24,36,38,40]],'intake')
    no=pairedGD('all')[0]
    yes=pairedGD('pay')[0]
    need(no[1:]==yes[1:]and no[0][2]-yes[0][2]==yes[-1][2]==41316,'intervention')
    return dict(premature=x,uncharged=a,paid=b,marks=r,free=yl.digestH(p),changed=[no[0],yes[0]])
def regressGD():
    trials=['error-'+i+'-*.log'for i in ('buyhighW','spur54','probe-earliest','explain','emission')]
    def betweenRows(n):
        p,=GDQ.glob(trials[n])
        s=p.read_text()
        a=[list(map(int,l.split()))for l in s.splitlines()if l and l[0].isdigit()]
        return p,s,a
    p,s,_=betweenRows(0)
    need('has no member named'in s and 'static_assert(sizeof(Sky)==48);'in (GDC/'highW.cpp').read_text(),'carrier')
    p,s,r=betweenRows(1)
    need('bad_alloc'in s and len(r)==35 and r==yl.stripH('row54',(GDQ/'row54.txt').read_text())[:35],'trace')
    rows=yl.stripH('reset',(GDC/'probe-earliest.log').read_text())
    for i,w in enumerate(('enclosure width','u,d=0,-1','old u,d=1805,-1'),2):
        p,s,r=betweenRows(i)
        need(w in s and len(r)==31 and r==rows[:31],'fault receipt')
    need('n=-1 up/dn=5406/3600'in s and 3600-1+1==3600,'empty')
    fault,=GDQ.glob('foot-signal-*.log')
    trace=yl.stripH('joint',fault.read_text())
    a=yl.stripH('early',(GDC/'flare.log').read_text())
    b=yl.stripH('exact',(GDC/'fast.log').read_text())
    need(trace[-1][18]==32 and len(trace)==52 and a[-1][4]==0 and len(a)==7 and b[-1][4]==0 and len(b)<=50,'split')
    return dict(traceCompare=[35,31,31,31],foot=[52,32,len(a),len(b)])
if __name__=='__main__':
    print('legacy',oldTablesGD());print(compareGD()['marks']);print(regressGD())
~~~~~~

<a id="src-countergd-py"></a>
## counterGD.py

[回到本节](README.md)

~~~~~~python
"""Clock on the sum of the two rooms, not the sum of two independent minima.
A test tagged 165 asks for a completion by 164 with the camera left out."""
from gondola import *
from billGD import *
def residentsGD(v,root=GDQ):
    return [(day,k,inputGD(k,day,day,root))for day,k in
            [(89,'neck'),(90,'press'),(91,'high'),(92,'high'),(93,'high')] if day<v-72]+([(94,'any',(WT/'arcA.clean').read_bytes())] if v>166 else [])
def pasteGD(cabin,clock,twice=False):
    group=[]
    for day,k,a in cabin:
        group.append([day,k,len(a)//56,yl.digestH(a)])
    phase=cabin[-1][0]-89
    need(0<=phase<=5 and phase+1==len(group) and all(x[0]==89+j and x[2]>0 for j,x in enumerate(group)), 'intakes')
    def paste(s):
        c=chan.inject
        h=blockGD(s,'void launch(){','int main(int argc')
        cutter=h.index('#ifndef PROFILE')
        h=h[:cutter]
        h=c(h,'void launch(){',r'''void enter(int age){
    constexpr int partial[]={PART};
    if(age>=WIDTH)return;
'''.replace('PART',','.join(str(z[2])for z in group)).replace('WIDTH',str(len(group))))
        h=c(h,'    req(inp.good(),"input");','''    req(inp.good(),"input");
    long long off=0;for(int j=0;j<age;j++)off+=partial[j];
    inp.seekg(off*56,ios::beg);''')
        h=c(h,f'i<{sum(x[2]for x in group)};', 'i<partial[age];')
        h=c(h,'    req(inp.peek()==EOF,"extra bytes");','''    if(age==END_AGE)req(inp.peek()==EOF,"extra bytes");'''.replace('END_AGE',str(phase)))
        s=between(s,'void launch(){','#ifndef PROFILE',h)
        s=c(s,'dst=&v;launch();','dst=&v;')
        s=c(s,'        drive();','''        enter(day-1);
        drive();''')
        need(s.count('day>4')==2,'fence')
        s=s.replace('day>4',f'day>{4+phase}')
        s=c(s,'day==1||b.refund!=12',f'day<={1+phase}||b.refund!=12')
        # Diagnostics only, distinguish late settlements for measuring source losses.
        if twice:
            s=c(s,'    return key;',r'''    if(x>=255&&y<=147){
        key|=K(min(11,int(a.clk)))<<44;
        key|=K(bool(a.attack))<<48;
        key|=K(a.u>0&&a.d>=0)<<49;
        key|=K(bool(a.high))<<50;
        key|=K(a.d>0)<<51;
        key|=K(a.leg+2*a.i1)<<52;
        key|=K(min(7,int(a.high)/2))<<54;
    }
    return key;''')
        return s
    return group,b''.join(r[2]for r in cabin),paste
def sideGD(label,target,mod=0,th=10):
    n=target-1-89
    pack,data,fn=pasteGD(residentsGD(target),n,mod&2)
    print(label,[(k,c)for k,_,c,_ in pack],flush=True)
    return seeGD(label,'all',n,n-40,mod&1,th,fn,data)
if __name__=='__main__':
    for w in sys.argv[1:]:
        tag,*args=w.split(':')
        sideGD(tag,*map(int,args))
~~~~~~

<a id="src-docket-lean"></a>
## Docket.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192
namespace Gondola

-- Domination on one cut. A value functional on the entire input space
-- is NOT required; the related post-cuts need not be identical states.
theorem appraise {A B : Type} (p : A → Nat) (q : B → Nat)
    (f : A → B) (entry : ∀ a, q (f a) ≤ p a)
    (legal : A → Nat → Prop) (sim : B → Nat → Prop)
    (cont : ∀ a c, legal a c → sim (f a) c)
    (k : Nat) (neg : ∀ b c, q b + c < k → ¬sim b c) :
    ∀ a c, legal a c → k ≤ p a + c := by
  intro a c w
  have h := entry a
  have y := cont a c w
  have z : ¬ q (f a) + c < k := fun u => neg _ c u y
  omega
theorem universalTail (t y k a : Nat) (e : a ≤ t) (p : t + y < k) :
    a+y < k := by omega
theorem cone (a b : Nat) (ha : 89 ≤ a) (cheap : a+b < 169) :
    min a 94 - 89 + b ≤ 79 := by omega
theorem actorClock (a b t r : Nat) (ha : 89 ≤ a)
    (cheap : a + b < 169) (load : t + r ≤ b) :
    min a 94 - 89 + t ≤ 79 ∧
    r ≤ 79 - (min a 94 - 89 + t) := by omega
theorem ceilingAtRebuild (a b c : Nat) (ha : 89 ≤ a)
    (cheap : a+b < 169) (cost : 26+c ≤ b) : c ≤ 53 := by omega
theorem late (u n : Nat) (h : 40 ≤ u) (close : u+n ≤ 79) : n ≤ 39 := by omega
theorem crown (q : Nat) (h : q ≤ 1898000) : q < 1899000 := by omega
theorem split (s n : Nat) (cheap : s+n ≤ 79) (now : s ≤ 39) :
    40 ≤ 79-s ∧ n ≤ 79-s := by omega
theorem timelock (n t r : Nat) (sale : t+r ≤ n) (early : t ≥ 24) (cap : n ≤ 79) :
    r ≤ 55 := by omega

-- A crouched body may survive a step that a standing body could not.
-- Its next test does not acquire the reach of a standing body for free.
theorem band (y h : Int) (b : 134 ≤ y ∧ y ≤ 138) (body : h=6 ∨ h=11) :
    (1936-y+h > 1808 ↔ h=11) := by omega
theorem deathRight (y : Int) : (1936-y+2 < 1864 ↔ 75 ≤ y) := by omega
theorem deathLeft (y : Int) : (1936-y+2 < 1856 ↔ 83 ≤ y) := by omega
theorem touchRight (y : Int) : (1936-y < 1864 ↔ 73 ≤ y) := by omega
theorem touchLeft (y : Int) : (1936-y < 1856 ↔ 81 ≤ y) := by omega
theorem towers (x : Int) :
    (x+4 > 264 ∧ x-4 < 267 ↔ 261 ≤ x ∧ x ≤ 270) ∧
    (x+4 > 293 ∧ x-4 < 296 ↔ 290 ≤ x ∧ x ≤ 299) := by omega
theorem impossibleDown (d v : Int) (b : v ≤ d) (rise : d < 0)
    (move : 0 ≤ v) : False := by omega
theorem impossibleUp (u v : Int) (b : v ≤ u) (fall : u < 0)
    (move : 0 ≤ v) : False := by omega
theorem indexZero (x : Nat) (p : 3013 ≤ x ∧ x ≤ 3024) :
    max 3020 x = 3000 + max 20 ((x-2672)-168-160) := by omega
theorem wall (x : Int) (p : 3013 ≤ x ∧ x ≤ 3024) :
    2997 ≤ x-5 ∧ x+5 ≤ 3035 := by omega

abbrev Part := Nat × Nat × Nat × Nat × Nat
def Covers (p : Part) (side r d : Nat) : Bool :=
  decide (side=p.1 ∧ p.2.2.1 ≤ r ∧ r ≤ p.2.1 ∧ p.2.2.2.1 ≤ d ∧ d ≤ p.2.2.2.2)
def Entire (ps : List Part) : Bool :=
  (List.range 2).all fun k =>
    (List.range' 40 16).all fun r =>
      if k=1 ∧ r>43 then true else
        (List.range' 1 60).all fun d =>
          ps.any fun p => Covers p k r d
theorem application (ps : List Part) (check : Entire ps = true)
    (r k d : Nat) (side : k<2) (range : 40 ≤ r ∧ r ≤ 55)
    (smaller : k=1 → r ≤ 43) (scope : 1 ≤ d ∧ d ≤ 60) :
    ∃ p ∈ ps, Covers p k r d = true := by
  have h := List.all_eq_true.mp check k (List.mem_range.mpr side)
  have hr : r ∈ List.range' 40 16 := by
    simp only [List.mem_range'_1]; omega
  have hd : d ∈ List.range' 1 60 := by
    simp only [List.mem_range'_1]; omega
  have v := List.all_eq_true.mp h r hr
  have a : ¬(k = 1 ∧ r > 43) := by omega
  rw [if_neg a] at v
  exact List.any_eq_true.mp (List.all_eq_true.mp v d hd)
theorem splitFee (a b : Nat) (ha : 89 ≤ a)
    (early : min a 94 - 89 + b ≤ 79 → False) :
    89+80 ≤ a+b := by
  exact Nat.le_of_not_lt (fun low => early (cone a b ha low))
theorem reserve (a b : Nat) (joint : 169 ≤ a+b) :
    (89+40)+(80+40) ≤ (a+40)+(b+40) := by omega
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

-- Both orderings of the first motor, all second-contact days. 60 means no second contact.
def windows : List Part := [
  (0, 55, 55, 1, 16),
  (0, 55, 55, 17, 22),
  (0, 55, 55, 23, 60),
  (0, 54, 53, 1, 15),
  (0, 54, 53, 16, 21),
  (0, 54, 53, 22, 60),
  (0, 52, 51, 1, 7),
  (0, 50, 50, 1, 7),
  (0, 52, 50, 8, 15),
  (0, 52, 50, 16, 60),
  (0, 49, 46, 1, 5),
  (0, 49, 46, 6, 60),
  (0, 45, 40, 1, 60),
  (1, 43, 40, 1, 60)]

theorem wholeSplit : Entire windows = true := by decide +kernel
theorem audited (r k d : Nat) (side : k<2) (range : 40 ≤ r ∧ r ≤ 55)
    (smaller : k=1 → r ≤ 43) (scope : 1 ≤ d ∧ d ≤ 60) :
    ∃ p ∈ windows, Covers p k r d = true :=
  application windows wholeSplit r k d side range smaller scope
def arrival : List Nat := [0, 226, 301, 384, 344, 263, 342, 342, 420, 379, 342, 425, 514, 379, 385, 414, 416, 300, 379, 379, 410, 390, 431, 480, 374, 337, 411, 416, 416, 416, 453, 379, 466, 426, 555, 575, 643, 578, 617, 420, 446, 455, 519, 540, 460, 472, 564, 504, 596, 489, 596, 637, 616, 658, 678, 658, 763, 637, 619, 619, 658, 576, 496, 606, 560, 581, 601, 669, 604, 548, 651, 725, 637, 718, 637, 673, 678, 719, 680, 660, 699, 705, 667, 601, 622, 642, 772, 645, 677, 700, 699, 706]
def toll (i : Nat) : Nat := arrival.getD i 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 301),
  (0, 3, 384),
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
theorem normal {t : Nat} (h : Travel routes 56 t) : 763 ≤ t :=
  paid toll (by rfl) fixed h
theorem other {t : Nat} (h : Travel routes 86 t) : 772 ≤ t :=
  paid toll (by rfl) fixed h
theorem bridge {v t : Nat} (h : Travel routes v t) (j : v=56 ∨ v=86) :
    763 ≤ t := by
  rcases j with rfl|rfl
  · exact normal h
  · have := other h
    omega
theorem chapter (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i=56 ∨ i=86) (east : b ≥ 944) :
    2653 ≤ k+a+b := by
  have := bridge walk last
  omega
theorem westBound (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i=56 ∨ i=86) (west : b ≥ 989) :
    2698 ≤ k+a+b := by
  have := bridge walk last
  omega
theorem clock : 2653*17=45101 ∧ 2698*17=45866 ∧
    2887*17=49079 ∧ 2887-2653=234 := by decide
~~~~~~

<a id="src-expenses-lean"></a>
## Expenses.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192
namespace Gondola

-- Domination on one cut. A value functional on the entire input space
-- is NOT required; the related post-cuts need not be identical states.
theorem appraise {A B : Type} (p : A → Nat) (q : B → Nat)
    (f : A → B) (entry : ∀ a, q (f a) ≤ p a)
    (legal : A → Nat → Prop) (sim : B → Nat → Prop)
    (cont : ∀ a c, legal a c → sim (f a) c)
    (k : Nat) (neg : ∀ b c, q b + c < k → ¬sim b c) :
    ∀ a c, legal a c → k ≤ p a + c := by
  intro a c w
  have h := entry a
  have y := cont a c w
  have z : ¬ q (f a) + c < k := fun u => neg _ c u y
  omega
theorem universalTail (t y k a : Nat) (e : a ≤ t) (p : t + y < k) :
    a+y < k := by omega
theorem cone (a b : Nat) (ha : 89 ≤ a) (cheap : a+b < 169) :
    min a 94 - 89 + b ≤ 79 := by omega
theorem actorClock (a b t r : Nat) (ha : 89 ≤ a)
    (cheap : a + b < 169) (load : t + r ≤ b) :
    min a 94 - 89 + t ≤ 79 ∧
    r ≤ 79 - (min a 94 - 89 + t) := by omega
theorem ceilingAtRebuild (a b c : Nat) (ha : 89 ≤ a)
    (cheap : a+b < 169) (cost : 26+c ≤ b) : c ≤ 53 := by omega
theorem late (u n : Nat) (h : 40 ≤ u) (close : u+n ≤ 79) : n ≤ 39 := by omega
theorem crown (q : Nat) (h : q ≤ 1898000) : q < 1899000 := by omega
theorem split (s n : Nat) (cheap : s+n ≤ 79) (now : s ≤ 39) :
    40 ≤ 79-s ∧ n ≤ 79-s := by omega
theorem timelock (n t r : Nat) (sale : t+r ≤ n) (early : t ≥ 24) (cap : n ≤ 79) :
    r ≤ 55 := by omega

-- A crouched body may survive a step that a standing body could not.
-- Its next test does not acquire the reach of a standing body for free.
theorem band (y h : Int) (b : 134 ≤ y ∧ y ≤ 138) (body : h=6 ∨ h=11) :
    (1936-y+h > 1808 ↔ h=11) := by omega
theorem deathRight (y : Int) : (1936-y+2 < 1864 ↔ 75 ≤ y) := by omega
theorem deathLeft (y : Int) : (1936-y+2 < 1856 ↔ 83 ≤ y) := by omega
theorem touchRight (y : Int) : (1936-y < 1864 ↔ 73 ≤ y) := by omega
theorem touchLeft (y : Int) : (1936-y < 1856 ↔ 81 ≤ y) := by omega
theorem towers (x : Int) :
    (x+4 > 264 ∧ x-4 < 267 ↔ 261 ≤ x ∧ x ≤ 270) ∧
    (x+4 > 293 ∧ x-4 < 296 ↔ 290 ≤ x ∧ x ≤ 299) := by omega
theorem impossibleDown (d v : Int) (b : v ≤ d) (rise : d < 0)
    (move : 0 ≤ v) : False := by omega
theorem impossibleUp (u v : Int) (b : v ≤ u) (fall : u < 0)
    (move : 0 ≤ v) : False := by omega
theorem indexZero (x : Nat) (p : 3013 ≤ x ∧ x ≤ 3024) :
    max 3020 x = 3000 + max 20 ((x-2672)-168-160) := by omega
theorem wall (x : Int) (p : 3013 ≤ x ∧ x ≤ 3024) :
    2997 ≤ x-5 ∧ x+5 ≤ 3035 := by omega

abbrev Part := Nat × Nat × Nat × Nat × Nat
def Covers (p : Part) (side r d : Nat) : Bool :=
  decide (side=p.1 ∧ p.2.2.1 ≤ r ∧ r ≤ p.2.1 ∧ p.2.2.2.1 ≤ d ∧ d ≤ p.2.2.2.2)
def Entire (ps : List Part) : Bool :=
  (List.range 2).all fun k =>
    (List.range' 40 16).all fun r =>
      if k=1 ∧ r>43 then true else
        (List.range' 1 60).all fun d =>
          ps.any fun p => Covers p k r d
theorem application (ps : List Part) (check : Entire ps = true)
    (r k d : Nat) (side : k<2) (range : 40 ≤ r ∧ r ≤ 55)
    (smaller : k=1 → r ≤ 43) (scope : 1 ≤ d ∧ d ≤ 60) :
    ∃ p ∈ ps, Covers p k r d = true := by
  have h := List.all_eq_true.mp check k (List.mem_range.mpr side)
  have hr : r ∈ List.range' 40 16 := by
    simp only [List.mem_range'_1]; omega
  have hd : d ∈ List.range' 1 60 := by
    simp only [List.mem_range'_1]; omega
  have v := List.all_eq_true.mp h r hr
  have a : ¬(k = 1 ∧ r > 43) := by omega
  rw [if_neg a] at v
  exact List.any_eq_true.mp (List.all_eq_true.mp v d hd)
theorem splitFee (a b : Nat) (ha : 89 ≤ a)
    (early : min a 94 - 89 + b ≤ 79 → False) :
    89+80 ≤ a+b := by
  exact Nat.le_of_not_lt (fun low => early (cone a b ha low))
theorem reserve (a b : Nat) (joint : 169 ≤ a+b) :
    (89+40)+(80+40) ≤ (a+40)+(b+40) := by omega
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

<a id="src-geometrygd-py"></a>
## geometryGD.py

[回到本节](README.md)

~~~~~~python
"""Check the exact coordinates where the new carrier and summit guards apply."""
from gondola import *
from relaysGD import *
import wfacts
def fixedGD():
    k=qbase.KB
    p=wp.checklines
    b=[p('Player','private readonly Hitbox normalHurtbox = new Hitbox(8f, 9f, -4f, -11f);',
         'private readonly Hitbox duckHurtbox = new Hitbox(8f, 4f, -4f, -6f);',
         'public bool CanUnDuck','Collider = normalHitbox;','Collider = collider;',
         'if (dashRefillCooldownTimer > 0f)','dashRefillCooldownTimer -= Engine.DeltaTime;',
         'Collider = hurtbox;','foreach (PlayerCollider component2','level.EnforceBounds(this);',
         'public void OnTransition()','jumpGraceTimer = 0f;','RefillDash();',
         'public bool TransitionTo(','ZeroRemainderX();','ZeroRemainderY();',
         'private bool WallJumpCheck(int dir)','int num = 3;',
         'CollideCheck(entity, Position + Vector2.UnitX * dir * 5f)','flag = false;','num = 5;',
         'dashRefillCooldownTimer = 0.1f;'),
       p('Spikes','case Directions.Left:', 'Collider = new Hitbox(3f, size, -3f);',
           'case Directions.Right:', 'Collider = new Hitbox(3f, size);',
           'case Directions.Left:', 'if (player.Speed.X >= 0f)', 'case Directions.Right:',
           'if (player.Speed.X <= 0f)')]
    for j,v,seq in cert('windlass8')['programs']:need(sh(k/(j+'.cs'))==v,'parent program')
    return b
def tunnelGD():
    out=[]
    for h in [6,11]:
        for x in range(2997,3036):
            row=qbase.rangesW([g for g in range(1640,1890)if qbase.atW(x,g,h)])
            span=1808,1840-h
            # The original assertion improperly treated tiles below the
            # 8 -> 7a transition as part of the same corridor.
            lower=([[1640,1656-h]] if x<=3012 else [[1640,1642]] if h==6 and x<=3020 else [])
            need(row==lower+[list(span)] and all(b<1661 for a,b in lower),'inside the domain')
            out.append([h,x,*span,lower])
    # From the first step with x>=3013, the complete body is in the
    # aperture. A new vertical adjustment can't find a column with a
    # different roof or floor. Keep a surplus across each side.
    need(3013-5>=2997 and 3024+5<=3035,'separation')
    d=[z for z in qbase.city['8']['entities']if 2997<=z['x']<=3035]
    return dict(strip=out,actors=sorted([x['type'],x['x'],-x['y']]for x in d))
def pointsGD():
    rays=[]
    for direction,x0,x1,g0,g1 in [('Right',264,267,1808,1864),('Left',293,296,1808,1856)]:
        z,=[v for v in qbase.case('8b','spikes'+direction)if abs(v['x']-3000-x0)<=3]
        loc=z['x']-3000
        need((loc,-z['y'],z['height'])==(x0 if direction=='Right' else x1,g1,g1-g0),'side spike')
        hb=[]
        for x in range(240,326):
            for y in range(60,150):
                for h in (6,11):
                    g=1936-y
                    side=x-4<x1 and x+4>x0
                    low=x0-3;high=x1+3
                    weak=side and g+h>g0 and g+2<g1
                    probe=side and g+h>g0 and g<g1
                    need(weak==(low<=x<=high and 1939-g1<=y<=127+h),'injury')
                    need(probe==(low<=x<=high and 1937-g1<=y<=127+h),'range')
                    if weak:hb.append([x,y,h])
        need(len([v for v in hb if v[1]>=134])==50,'tall extension')
        rays.append([direction,len(hb),hb[0],hb[-1]])
    # Existing A and B sides; no permanent spike mover passes here.
    need([(u['x']-3000,-u['y'],u['width'],u['height'])for u in qbase.case('8b','zipMover')]
        ==[(152,1760,32,16),(240,1752,48,16)],'motors')
    # Trigger reset decrements only in the positive branch, never refills in it.
    start=np.float32(.1);t=np.float32(.0166667);h=[]
    while start>0:h.append(int(start.view('I')));start=np.float32(start-t)
    need(len(h)==6 and 6+1==7,'charge')
    return dict(rays=rays,timer=h,terminal=int(start.view('I')))
def calendarGD(n,primary):
    # Explicitly enumerate each physical secondary launch at relative offset
    # b (n+1 means none), every later contact, and each permissible pointer write.
    # Decode the result back by day, observed age, absence of a current pointer,
    # and physical motor sought. An over-grant before the write is harmless.
    m=wp.motorsW()
    k0=primary;k1=1-primary
    use=[[[[0,0] for c in range(2)]for age in range(t+1)]for t in range(n+1)]
    for b in range(1,n+2):
        z=[0,0];z[k1]=b
        y=[[1936-v[min(30,max(0,j-8-s))][1] for j in range(n+1)]for v,s in zip(m,z)]
        for car in (0,1):
            for j in range(1,n+1):
                high=y[car][j]
                water=high+1+int(high>1797)*5+5*(n+1-j)
                last=n+7 if water>=1899 else -1
                if last<0:
                    for owner in (0,1):
                        for w in range(max(0,j-12),j+1):
                            if owner!=car and w+3>j:continue
                            credit=y[owner][min(w+12,n)]-y[owner][j-1]
                            if water+credit>=1899:last=max(last,w)
                if last<0:continue
                for t in range(j):
                    age=max(0,t-b+1)
                    for c in (0,1):
                        if c and t+7>last:continue
                        use[t][age][c][car]=max(use[t][age][c][car],j-t)
    return np.asarray([z for a in use for d in a for pair in d for z in pair],dtype=np.int32)
def watchGD(k,active):
    terms=sorted(set(rowsGD(v)[1]for v in fixtures_all(active)if rowsGD(v)[0]==k))
    plans=[v for v in fixtures_all(active)if rowsGD(v)[0]==k]
    code=[checkGD(vehicleGD(v,True))for v in plans]
    need(terms and len({blockGD(s,'int gate[','inline bool buy')for s in code})==1,'one calendar')
    s=code[0].split('int main(')[0]+r'''int main(){
        for(int n:{DUE}){
            for(auto&r:gate)for(auto&f:r)for(auto&v:f)v[0]=v[1]=0;
            stopAt=n;allowance();
            for(int t=0;t<=n;t++)for(int a=0;a<=t;a++)
                for(int c=0;c<2;c++)for(int k=0;k<2;k++)cout<<gate[t][a][c][k]<<' ';
            cout<<endl;
        }
    }
'''.replace('DUE',','.join(map(str,terms)))
    with tempfile.TemporaryDirectory(dir=GDQ) as body:
        a=chan.hall.compile(Path(body),s,flags=(*TFLAGS,'-DLANES=3'))
        pages=wp.wsl(a).splitlines()
    counts=[]
    for n,r in zip(terms,pages,strict=True):
        actual=np.fromstring(r,sep=' ',dtype=np.int32)
        expected=calendarGD(n,k)
        need(np.array_equal(actual,expected),'calendar '+str([k,n]))
        counts.append([k,n,len(expected),int(np.count_nonzero(expected)),yl.digestH(expected.tobytes())])
    return dict(program=yl.digestH(s.encode()),table=counts)
def fixtures_all(active):return sorted(active.values())
def geometryGD(active):
    a=fixedGD();b=tunnelGD();c=pointsGD()
    return dict(sources=a,tunnel=b,spikes=c,clocks=[watchGD(k,active)for k in (0,1)])
if __name__=='__main__':
    from settleGD import fixtures
    print(fixedGD()[-1]);print(tunnelGD()['actors']);print(pointsGD())
    for k in [0,1]:print(watchGD(k,fixtures)['table'][-1])
~~~~~~

<a id="src-gondola-py"></a>
## gondola.py

[回到本节](README.md)

~~~~~~python
"""Method check: which parts of the standalone 8b entrance are affordable?"""
import sys,importlib.util
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'viaduct8'))
from viaduct import *
from invoiceVT import *
from tollVT import *
import wbase
from types import FunctionType
GD=Path(__file__).resolve().parent
GDQ=GD/'trial';GDC=GD/'checks'
WI=wbase.WI;WT=wbase.WT
VIADUCT='387e47ea9b7beaf2b1b1d0dfe94b35d4df23328d058ed4ce807ad5eb01bc82f1'
def oldGD():
    need(sh(VT/'certificate.json')==VIADUCT,'parent')
    return cert('viaduct8')
# Private import. The global name warp names a different, older stage
# in strake6a; don't reuse its symbols for this one.
def westGD(name):
    spec=importlib.util.spec_from_file_location('gdw_'+name,WI/(name+'.py'))
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
wp=westGD('warp')
ws=westGD('wsail')
import wspike,warc
def stageGD(review=False,level=1):
    import wclock
    fn=wclock.stageW
    return FunctionType(fn.__code__,dict(vars(wp),__name__=__name__),'stepGD')(review,level)
def captureGD(name,s):
    f=GDQ/(name+'.txt')
    if not f.exists():f.write_bytes(s.encode())
    need(f.read_bytes()==s.encode(),'recreate')
if __name__=='__main__':
    report=oldGD()
    s=stageGD(False);captureGD('body',s)
    n,m,r,g=wspike.thornW(72,31,67,'arcA')
    captureGD('ice',r)
    print(len(s),len(r),len(g),report['bill']['lower'])
~~~~~~

<a id="src-guardgd-py"></a>
## guardGD.py

[回到本节](README.md)

~~~~~~python
from gondola import *
from originGD import *
def widthGD(s):
    return chan.inject(s,'        req(a.r>=-HI&&a.l>=-HI&&a.r<=HI&&a.l<=HI&&a.u>=-14400&&a.u<=17401&&a.d<=14400&&a.d>=-a.u,"enclosure width");',r'''        if(!(a.r>=-HI&&a.l>=-HI&&a.r<=HI&&a.l<=HI&&a.u>=-14400&&a.u<=17401&&a.d<=14400&&a.d>=-a.u)){
           fprintf(stderr,"Width at day %d x%d y%d q%d id=%llu r,l=%d,%d u,d=%d,%d posture %d/%d, lease %d, source %d, ext1 %d, clk %d jump %d high %d atk %d\n",day,X(key),Y(key),phase(key),(unsigned long long)key,a.r,a.l,a.u,a.d,a.i1,a.leg,a.lease,a.source,a.ext[1],a.clk,a.jump,a.high,a.attack);
           fflush(stderr);
           _Exit(4);
        }''')
def inspectGD(label,fn=None,sanitize=0):
    data=pathGD('earliest.bin')
    v=np.fromfile(data,wp.grainG)
    v['t']=2
    s=widthGD(dryGD(checkGD(vehicleGD('0_59_59_1_60_31',True))))
    if fn:s=fn(s)
    with tempfile.TemporaryDirectory(dir=GDQ)as d:
        p=Path(d)/'gate';p.write_bytes(v.tobytes())
        flags=('-fsanitize=undefined','-fno-sanitize-recover=all') if sanitize else ()
        u=runGD(label,s,wp.sceneW(),['-',p,2,2,61,0,0,1],flags=(*TFLAGS,'-DLANES=9',*flags),ttl=490,mem=14900000000)
    return u
if __name__=='__main__':inspectGD(sys.argv[1])
~~~~~~

<a id="src-kernelgd-py"></a>
## kernelGD.py

[回到本节](README.md)

~~~~~~python
from gondola import *
from receiptGD import *
from settleGD import *
def generateGD():
    a=accountGD();p=a['monitor']['proof']
    b=a['bill']
    need(b['K9']==763 and b['lower']==2653 and RATE==169,'dates')
    s=(GD/'Expenses.lean').read_text()
    s+='\n-- Both orderings of the first motor, all second-contact days. 60 means no second contact.\n'
    s+='def windows : List Part := [\n  '+',\n  '.join(str(tuple(rowsGD(x)[:5]))for x in fixtures.values())+']\n'
    s+='''
theorem wholeSplit : Entire windows = true := by decide +kernel
theorem audited (r k d : Nat) (side : k<2) (range : 40 ≤ r ∧ r ≤ 55)
    (smaller : k=1 → r ≤ 43) (scope : 1 ≤ d ∧ d ≤ 60) :
    ∃ p ∈ windows, Covers p k r d = true :=
  application windows wholeSplit r k d side range smaller scope
'''
    s+='def arrival : List Nat := '+str(p['pay'])+'\n'
    s+='def toll (i : Nat) : Nat := arrival.getD i 0\n'
    s+='def routes : List Edge := [\n  '+',\n  '.join(str(tuple(a))for a in p['edges'])+']\n'
    s+='''
theorem fixed : Prices toll routes = true := by decide +kernel
theorem normal {t : Nat} (h : Travel routes 56 t) : 763 ≤ t :=
  paid toll (by rfl) fixed h
theorem other {t : Nat} (h : Travel routes 86 t) : 772 ≤ t :=
  paid toll (by rfl) fixed h
theorem bridge {v t : Nat} (h : Travel routes v t) (j : v=56 ∨ v=86) :
    763 ≤ t := by
  rcases j with rfl|rfl
  · exact normal h
  · have := other h
    omega
theorem chapter (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i=56 ∨ i=86) (east : b ≥ 944) :
    2653 ≤ k+a+b := by
  have := bridge walk last
  omega
theorem westBound (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i=56 ∨ i=86) (west : b ≥ 989) :
    2698 ≤ k+a+b := by
  have := bridge walk last
  omega
theorem clock : 2653*17=45101 ∧ 2698*17=45866 ∧
    2887*17=49079 ∧ 2887-2653=234 := by decide
'''
    return s
def kernelGD(mode):
    s=generateGD();run=mode!='read'
    def work(p):
        path=p/'Docket.lean'
        if run:
            need(not path.exists()and not (p/'Gondola.lean').exists(),'frozen')
            path.write_bytes(s.encode())
        need(path.read_bytes()==s.encode(),'concrete')
        return chan.panes.proofs(run,p,'Docket.lean','Gondola')
    if mode=='probe':
        with tempfile.TemporaryDirectory(dir=GDQ)as d:return work(Path(d))
    return work(GD)
if __name__=='__main__':print(len(kernelGD(sys.argv[1])))
~~~~~~

<a id="src-lanesgd-py"></a>
## lanesGD.py

[回到本节](README.md)

~~~~~~python
"""Multicore version of both inherited receivers. Private reductions.
Equivalence test on the previous public non-trigger and triggered cases."""
from gondola import *
from testGD import runGD
def blockGD(s,u,v):return s[s.index(u):s.index(v,s.index(u))]
def tilesGD(s,hot=False,wide=0):
    p=(VTC/'neckA.cpp').read_text()
    c=chan.inject
    s='#include <omp.h>\n'+s
    s=c(s,'long long trans[5];',blockGD(p,'struct alignas(64) Subtotals','int cap('))
    s=c(s,'bool graceNow;','thread_local bool graceNow;')
    s=c(s,'int inlet=0;','thread_local int inlet=0;')
    r=blockGD(p,'void tally(unsigned red)','constexpr int levelId=')
    r=c(r,'sizeof(Spot)==80','sizeof(Spot)=='+str(80 if hot or wide else 64))
    r=c(r,'a.u<=14400&&a.d<=14400&&a.d>=-14400',
        'a.u<=17401&&a.d<=14400&&a.d>=-a.u'if hot else 'a.u<=14400&&a.d<=14400&&a.d>=-14400')
    if hot:
        r=c(r,'req(b.a.mark==a.mark', 'req(b.a.ext[2]==a.ext[2]&&(b.a.kick&15)==(a.kick&15)&&b.a.mark==a.mark')
    s=between(s,'long long writes,'if hot else 'struct Lists{','constexpr int levelId=',r)
    s=between(s,'unsigned parent;int victory=', 'void census(','''thread_local unsigned parent;
int firstDay;
'''if hot else '''thread_local unsigned parent;
void terminal(){exits++;}
void early(int,int,int,Sky){req(false,"no east");}
''')
    if hot:
        s=c(s,'int bAge,bPhase;','thread_local int bAge,bPhase;')
        # motor is common across a day and is read-only in worker code.
        s=c(s,'    motor=phaseLimit;','')
        s=c(s,'        phaseLimit=clamp(day-8,0,30);','        motor=phaseLimit=clamp(day-8,0,30);')
        s=between(s,'void early(int x,int y,int q,Sky a){','void purchase(','''void early(int,int,int,Sky){exits++;trans[3]++;}
''')
    else:
        s=c(s,'        if(victory<0){victory=parent;finalKey=key;finalA=a;}','')
        s=c(s,'    if(!permitted(x,y,q,a))return;','')
    # We don't use any parent history in these direct rejections.
    driver='''void drive(){
    daystart();firstTab.wipe();lastTab.wipe();dst->wipe();
    act(*src,firstTab,[](Spot &z){
        auto k=z.id;parent=0;inlet=k>>63;
        bank(X(k),Y(k),phase(k),z.a$AGE);
    });
    act(firstTab,lastTab,[](Spot &z){
        auto k=z.id;parent=0;inlet=k>>63;$WARM
        horizontal(X(k),Y(k),phase(k),z.a);
    });
    act(lastTab,*dst,[](Spot &z){
        auto k=z.id;parent=0;inlet=k>>63;$WARM
        vertical(X(k),Y(k),phase(k),z.a);
    });
}
bool outcome(){
    report(*src,firstTab,lastTab,*dst);
    uint64_t cost=0,count=0;
    for(auto &r:laneStat){cost+=r.cleared;count+=r.terminalCount;}
    cout<<"F "<<day<<" "<<cost<<" "<<count<<endl;
    return count||dst->size()==0;
}
'''.replace('$WARM','lightB(when(k));'if hot else '').replace('$AGE',',when(k)'if hot else'')
    if not hot:
        s=between(s,'void drive(){','constexpr char entryType=',driver)
        s=c(s,'history=argc>4&&atoi(argv[4]);','')
        s=s[:s.index('    if(argc>5&&string(argv[5])')]+'''    for(day=1;day<=stopAt;day++){
        drive();if(outcome())break;
        swap(src,dst);
    }
    closeBooks();
    cout<<"OK "<<probed<<" "<<exits<<endl;
}
#endif
'''
    else:
        s=between(s,'struct LogG','int main(',driver)
        s=c(s,'    history=atoi(argv[7]);mode=0;','    mode=0;')
        s=c(s,'src->put(address(p.x,p.y,p.q,w,0),w,~0u);','src->put(address(p.x,p.y,p.q,w,0),w,0);')
        s=between(s,'    while(day<stopAt&&!src->z.empty())','        ++day;','''    req(src->size()>0,"empty");
    while(day<stopAt){
''')
        s=s[:s.index('        cout<<day')]+'''        if(outcome())break;
        swap(src,dst);
    }
    closeBooks();
    cout<<"OK "<<input<<" "<<chosen<<" "<<selected<<" "<<hot<<" "<<probed<<" "<<exits<<endl;
}
'''
    return s
def testIceGD(label,n,limit=520,t=0,th=10):
    from testGD import coldGD,GATES
    n,m,s,g=coldGD(n,limit,GATES[t],False)
    return runGD(label,tilesGD(s),g,[n,m,0],flags=(*TFLAGS,'-DLANES='+str(th)))
def testHotGD(label,n,j=20,k=21,th=10):
    s=tilesGD(stageGD(),True)
    return runGD(label,s,wp.sceneW(),['-',WT/'earlyQ.rider',j,k,n,0,0,1],flags=(*TFLAGS,'-DLANES='+str(th)))
if __name__=='__main__':
    for w in sys.argv[1:]:
        k,u,*a=w.split(':')
        x=(testIceGD if k=='i'else testHotGD)(u,*map(int,a));print(x.splitlines()[-2],flush=True)
~~~~~~

<a id="src-origingd-py"></a>
## originGD.py

[回到本节](README.md)

~~~~~~python
"""Matched no-credit counterfactual. Store only the earliest two activation rows.
These are meant to FAIL the early-energy rejection, not to prove a bill."""
from cancelGD import *
from relaysGD import *
from tailGD import dryGD
def tapGD(mode='read'):
    tag='earliest';pack,data,p=pairedGD('all')
    fresh=mode=='bind'
    with tempfile.TemporaryDirectory(dir=GDQ)as d:
        root=Path(d)/'mouth';root.write_bytes(data)
        s,g,m=buyerGD(root,79,39,1,p)
        s=chan.inject(s,'if((A||B)&&day<=39)sale','if(A&&day==20)sale')
        s=chan.inject(s,'for(day=1;day<=stopAt;day++){','for(day=1;day<=20;day++){')
        if mode!='read':
            x=Path(d)/'riders'
            u=runGD(tag,s,g,[79,m,0,x],flags=(*TFLAGS,'-DLANES=8'),keep=False)
            raw=orderedGD(x.read_bytes())
            print('riders',len(raw)//64,flush=True)
        else:raw=pathGD(tag+'.bin').read_bytes();u=pathGD(tag+'.log').read_text()
    need(len(raw)>0,'contrast')
    p=(GDQ/'unpaid.txt').read_text().splitlines()
    need(u.splitlines()[:-1]==p[:40]and u.splitlines()[-1].startswith('OK '),'same checks')
    putGD(tag+'.bin',raw,fresh)
    putGD(tag+'.log',u.encode(),fresh)
    putGD(tag+'.cpp',s.encode(),fresh)
    return [yl.digestH(raw),yl.digestH(s.encode()),len(raw)//64]
def dryPairGD(mode='read'):
    rows=[]
    for label,k in [('earliest',59),('funded',55)]:
        if k==59:
            v=np.fromfile(GDC/'earliest.bin',wp.grainG)
            need(np.all(v['t']==20),'intake')
            v['t']=2
        else:v=lotsGD([(LABEL,RATE-90)],55,55)
        name='probe-'+label
        spec=f'0_{k}_{k}_1_60_63'
        s=dryGD(checkGD(vehicleGD(spec,True)))
        fresh=mode=='bind'
        if mode!='read':
            with tempfile.TemporaryDirectory(dir=GDQ)as q:
                a=Path(q)/'root';a.write_bytes(v.tobytes())
                u=runGD(name,s,wp.sceneW(),['-',a,61-k,61-k,61,0,0,1],
                      flags=(*TFLAGS,'-DLANES=9'),ttl=490,mem=14900000000,keep=False)
        else:u=pathGD(name+'.log').read_text()
        x=list(map(int,u.splitlines()[-1].split()[1:]))
        track=yl.stripH(name,u);peak=max(max(t[1:5])for t in track)
        rows.append([k,len(v),yl.digestH(s.encode()),yl.digestH(u.encode()),x[-2],x[-1],peak,len(track)])
        putGD(name+'.log',u.encode(),fresh)
        putGD(name+'.cpp',s.encode(),fresh)
        print(label,x[-1],len(track),flush=True)
    return rows
if __name__=='__main__':
    a,b=sys.argv[1:];print((tapGD if a=='tap'else dryPairGD)(b))
~~~~~~

<a id="src-portgd-py"></a>
## portGD.py

[回到本节](README.md)

~~~~~~python
"""Retain last door exposures; do not replace the actor by an x maximum
at the start of a camera. Same first-paid history and all retained loans."""
from gondola import *
from testGD import runGD
def portGD(tag):
    p,parent,bill=entriesVT()[tag]
    need(bill and p[0]=='c'and parent,'inlet')
    n,m,s,g=codeVT(p)
    c=chan.inject
    s=c(s,'void swept(int x,int y,int q,Sky a){\n    trans[1]++;\n    if(x>=341){early(x,y,q,a);return;}','''void swept(int x,int y,int q,Sky a){
    trans[1]++;
    req(x<365,"pre-sweep");''')
    s=c(s,'    if(x+hi>=341&&p.edge[h0][1]>=341)early(341,y,q,a);','')
    s=c(s,'min({340,x+hi,p.edge[h0][1]})','min({364,x+hi,p.edge[h0][1]})')
    s=c(s,'            if(b>=341){early(341,y,q,a);continue;}','            req(b<365,"guard");')
    s=c(s,'    if(x>=341){early(x,f,q,a);return;}','    req(x<341,"pre-bank");')
    s=c(s,'void early(int x,int y,int q,Sky a){',r'''struct Ticket{int32_t t,x,y,q; int16_t a[16]; uint8_t b[16];};
static_assert(sizeof(Ticket)==64);
vector<Ticket> depot[LANES];ofstream wb;
void early(int x,int y,int q,Sky a){
    req(x<=363&&y>=54&&y<=80,"portal");
    auto &ticket=depot[mine-laneStat].emplace_back();
    ticket.t=day;ticket.x=x;ticket.y=y;ticket.q=q;
    static_assert(offsetof(Sky,m)==48);
    __builtin_memcpy(reinterpret_cast<char*>(&ticket)+16,&a,48);
''')
    if 'sizeof(Sky)==48&&offsetof(Sky,clk)==32' in s:
        s=c(s,'static_assert(offsetof(Sky,m)==48);','static_assert(sizeof(Sky)==48);')
    s=c(s,'    for(day=1;day<=stopAt;day++){','''    wb.open(argv[7],ios::binary);req(wb.good(),"paper");
    for(day=1;day<=stopAt;day++){''')
    s=c(s,'        swap(src,dst);','''        for(auto &a:depot){
            if(!a.empty())wb.write((char*)a.data(),sizeof(Ticket)*a.size());
            req(wb.good(),"depot");a.clear();
        }
        swap(src,dst);''')
    return n,m,s,g,parent
def cargoGD(tag,mode='trial',th=10):
    n,m,s,g,prev=portGD(tag)
    with tempfile.TemporaryDirectory(dir=GDQ)as z:
        d=Path(z);fr=d/'prior';to=d/'own';out=d/'data'
        lensVT(prev,dest=fr);lensVT(tag,dest=to)
        c=runGD('buy'+tag,s,g,[n,m,0,to,fr,out],flags=(*TFLAGS,'-DLANES='+str(th)),keep=False,mem=15900000000)
        need(out.stat().st_size%64==0 and c.strip().endswith('terminal '+str(out.stat().st_size//64)),'count')
        x=np.fromfile(out,dtype=wp.grainG)
        raw=np.sort(x).tobytes()
    fresh=mode in ('trial','stamp')
    h=GDQ if mode=='trial'else GDC
    ib=h/(tag+'.bin');rb=h/(tag+'.log')
    if fresh:need(not ib.exists()and not rb.exists(),'exists')
    yl.depositH(ib,raw,fresh)
    yl.depositH(rb,c.encode(),fresh)
    print(storyGD(tag,x),flush=True)
    return x
def storyGD(tag,x):
    rep=[]
    for j in range(max(87,int(x['t'].min())),int(x['t'].max())+1):
        z=x[x['t']==j]
        if not len(z):continue
        rep.append([j,len(z),int(max(z['r'])),int(min(z['y'])),int(max(z['y'])),int(max(z['x'])),int(max(z['wr']))])
    return [tag,rep]
if __name__=='__main__':
    for k in sys.argv[1:]:cargoGD(*k.split(':'))
~~~~~~

<a id="src-receiptgd-py"></a>
## receiptGD.py

[回到本节](README.md)

~~~~~~python
"""Retire an incoming rebate only at a terminal edge with a fixed predecessor."""
from gondola import *
from relaysGD import RATE
def accountGD():
    base=oldGD()
    b,parent=foundationVT()
    plans=parent+rulesVT(89,RATE-89)
    q=b.receipt(plans)
    ref=base['monitor']['proof']
    need(json.loads(json.dumps(b.receipt(parent+rulesVT(89))))==ref,'reproduce')
    need(json.loads(json.dumps(q['states']))==ref['states']and q['term']==ref['term'],'partition')
    delta=[[a,z]for a,z in zip(ref['edges'],q['edges'],strict=True)if a!=z]
    need(delta==[[[36,56,112],[36,56,RATE-49]]],'one changed debit')
    need([e for e in q['edges']if e[1]==36]==[[12,36,129]]and
         [e for e in q['edges']if e[1]==56]==[[36,56,RATE-49]],'reserve')
    need(any((plans[k][0]==tuple('@ 7 8 8b 9'.split()) and n==4 and plans[k][2]==RATE-89)
        for k,n in q['states'][36][1]),'word')
    need(q['term']==[[56,4],[86,-1]]and list(b.check_turn(q))==q['stats'],'closing')
    projected=[b.receipt(parent+rulesVT(89,72+j))['result']for j in range(25)]
    need(all(x==[min(772,755+j),755+j,772]for j,x in enumerate(projected)),'limits')
    fee=q['result'][0]
    gain=fee-ref['result'][0]
    need(gain==RATE-161 and fee<772,'alternative')
    caps=base['bill'].copy()
    labels=[u.copy() for u in base['official']]
    i,=[j for j,v in enumerate(labels)if v[:2]==['7','9']]
    labels[i][2]+=gain;labels[i][4]-=gain
    first9=caps['firstK']+fee
    a,w=[first9+x for x in caps['after9']]
    caps.update(K9=fee,first9=first9,mid=caps['mid']+gain,fork=[first9+u for u in caps['segment']],
         lower=a,west=w,gap=2887-a,ms=17*a,westMs=17*w)
    need([sum(u[j]for u in labels)for j in (2,3,4)]==[a,2887,2887-a] and w==a+45 and not caps['optimal'],'total')
    rec=ROOT/'fork1/race_resume/result.json'
    need(sh(rec)==base['recorded']and read(rec)['paid_game_ticks']==2887,'run')
    return dict(monitor=dict(orders=plans,proof=q,projection=projected,delta=delta),
               prior=base['bill'],bill=caps,gain=gain,official=labels,recorded=base['recorded'],gameAdvanced=False,
               arms=base['arms'],joint=base['joint'],gross=RATE,invoice=RATE-89)
if __name__=='__main__':print(accountGD()['bill'])
~~~~~~

<a id="src-relaysgd-py"></a>
## relaysGD.py

[回到本节](README.md)

~~~~~~python
"""Canonical, executable receipts at the two interfaces."""
from gondola import *
from counterGD import *
from cartGD import *
from portGD import portGD,cargoGD
from pathlib import Path
import gzip
RATE=169
LABEL='lens169'
def checkGD(s):
    # We never join exact ages across a hash coarsening. Check required fields
    # explicitly, in addition to their non-overlapping assignments.
    s=chan.inject(s,'                b.prev|=prev;',r'''                req(b.a.grace==a.grace&&(b.a.refund==12)==(a.refund==12)
                    &&b.a.charged==a.charged&&b.a.ext[0]==a.ext[0]
                    &&(phase(key)!=C||b.a.kick==a.kick),"required fields");
                b.prev|=prev;''')
    return s
def pathGD(key):return GDC/key
def putGD(k,x,fresh):
    p=pathGD(k);need(not fresh or not p.exists(),k+' first')
    yl.depositH(p,x,fresh)
def endGD(k,d,fresh):
    f=k+'.json';p=pathGD(f)
    need(not fresh or not p.exists(),k+' fresh')
    yl.keep(p,d,fresh)
    return d
def orderedGD(raw):
    # Compare every byte of every item, including repeated ones.
    v=np.frombuffer(raw,dtype='V64')
    return np.sort(v).tobytes()
def transferGD(tag,mode='read',th=11):
    n,m,s,g,prev=portGD(tag)
    up=oldGD()['layers']['runs'][tag]
    need(n==up['n']and prev==up['prev']and yl.digestH(g.encode())==up['world'],'body')
    a=(GDQ/(tag+'.bin')).read_bytes()
    u=(GDQ/(tag+'.log')).read_bytes()
    if mode=='rerun':
        samples=cargoGD(tag,'check',th)
        need(np.sort(samples).tobytes()==a,'identical freight')
    r=np.frombuffer(a,dtype=wp.grainG)
    days=yl.stripH(tag,u.decode())
    table=yl.stripH(tag,(VTC/(tag+'.out')).read_text())
    need(len(days)==len(table)==n and all(y[4]==z[1]for y,z in zip(days,days[1:])),'depth')
    cols=[i for i in range(20)if any(x[i]!=y[i]for x,y in zip(days,table))]
    need(cols==[3,16] and all(y[3]>=x[3]and y[16]>=x[16]for x,y in zip(table,days)),'exit only')
    stats=dict(zip(u.decode().splitlines()[-1].split()[::2],map(int,u.decode().splitlines()[-1].split()[1::2])))
    need(stats['terminal']==len(r)>0 and all(stats[j]==up['stats'][j]for j in ['support','red','tainted']),'only terminals')
    need(np.all((r['x']>=341)&(r['x']<=352)&(r['y']>=54)&(r['y']<=80)&(r['q']>=0)&(r['q']<=9)),'location')
    need(all(not np.any(r[k])for k in ('wr','er','fr','gr','wl','el','fl','gl','band')),'no residuals')
    need(np.all((r['r']>=0)&(r['r']<=3029)) and np.array_equal(r,np.sort(r)),'full delivery')
    hist=np.bincount(r['t'],minlength=n+1)
    if 'first'in up:
        need(int(np.flatnonzero(hist)[0])>=up['first'],'impossible shortening')
    marks=[list(map(int,z.split()[1:])) for z in u.decode().splitlines()if z.startswith('All ')]
    if marks:need(marks==[[i,int(c)]for i,c in enumerate(hist.cumsum())if i],'freight')
    f=mode=='bind'
    putGD(tag+'.cpp',s.encode(),f)
    return endGD(tag,dict(world=up['world'],program=yl.digestH(s.encode()),parent=prev,
      audit=yl.digestH(u),stream=yl.digestH(a),hist=hist.tolist(),status=stats,prices=storyGD(tag,r)),f)
def coastGD(mode='read',th=10):
    n=RATE-90;t=n-40
    pack,data,paste=pasteGD(residentsGD(RATE),n,2)
    need(sh(WT/'arcA.clean')==cert('windlass8')['handoff']['aperture']['arcA']['bytes'][-1],'all')
    trial=(GDQ/(LABEL+'.txt')).read_bytes()
    raw=(GDQ/(LABEL+'.rider')).read_bytes()
    with tempfile.TemporaryDirectory(dir=GDQ)as d:
        p=Path(d)/'door';p.write_bytes(data)
        s,g,m=buyerGD(p,n,t,1,paste)
        if mode=='rerun':
            q=Path(d)/'test'
            u=runGD('core',s,g,[n,m,0,q],flags=(*TFLAGS,'-DLANES='+str(th)),mem=15100000000,keep=False)
            need(u.encode()==trial and orderedGD(q.read_bytes())==orderedGD(raw),'ledger')
    f=mode=='bind'
    putGD('core.cpp',s.encode(),f)
    count=len(data)//56
    need(count==sum(b[2]for b in pack)and len(data)==56*count,'launch')
    a=np.frombuffer(raw,dtype=wp.grainG)
    need(len(a)>0 and np.all((a['t']>=1)&(a['t']<=t)&(a['q']>=0)&(a['q']<=9)&(a['band']==0)),'rider')
    A=(a['x']>=148)&(a['x']<=188)&(a['y']>=176)&(a['y']<=202)
    B=(a['x']>=236)&(a['x']<=292)&(a['y']>=184)&(a['y']<=210)
    need(np.all(A^B),'boxes')
    hist=[np.bincount(a['t'][b],minlength=t+1).tolist()for b in [A,B]]
    checks=acceptGD(trial.decode(),n)
    need(checks['length']>=t+1 and t>=len(pack),'clock')
    for j,x in enumerate(checks['table'][:t],1):
        for k in range(2):need(bool(x[7+k])==bool(hist[k][j]),'action')
    return endGD('core',dict(pack=pack,feed=yl.digestH(data),sector=yl.digestH(g.split('\n',1)[1].encode()),
         n=n,cut=t,program=yl.digestH(s.encode()),digest=yl.digestH(trial),source=yl.digestH(raw),
         records=receiptGD(a),hist=hist,report=checks),f)
def acceptGD(text,n,size=0):
    rows=yl.stripH('lane',text)
    row2=[list(map(int,y.split()[1:]))for y in text.splitlines()if y.startswith('F ')]
    charge=list(map(int,text.splitlines()[-1].split()[1:]))
    paid=[size]*4 if size else []
    need(text.splitlines()[-1].startswith('OK ')and
        charge==paid+[row2[-1][1],0]and all(t==j and c>0 and not x for j,(t,c,x)in enumerate(row2,1)),'no sale')
    need(len(rows)==len(row2) and 1<=len(rows)<=n and (len(rows)==n or rows[-1][4]==0),'time')
    need(all(row2[j][1]>row2[j-1][1]or not rows[j][4]for j in range(1,len(row2))),'charge')
    need(all(z[18]==0 for z in rows),'reach')
    return dict(length=len(rows),states=sum(i[1]for i in rows),cleared=charge[-2],peak=max(max(i[1:5])for i in rows),
                table=rows)
def main():
    mode,*args=sys.argv[1:]
    need(mode in ('read','check','bind','rerun'),'operation')
    if mode=='check':mode='read'
    for tag in args:
        a=coastGD(mode)if tag=='core'else transferGD(tag,mode)
        print(tag,a.get('records',a.get('hist')[-4:]),flush=True)
if __name__=='__main__':main()
~~~~~~

<a id="src-resetgd-py"></a>
## resetGD.py

[回到本节](README.md)

~~~~~~python
"""A rebirth can ignore the crossing evidence, not the clock."""
from relaysGD import *
import wreset,wfacts
def lateGD(n,t):
    fn=wfacts.lateW
    return FunctionType(fn.__code__,dict(vars(wfacts),motorsW=wp.motorsW),'clockGD')(n,t)
def resetGD(mode='read'):
    n,m,s,g=wreset.resetW(RATE-90-26)
    t='reset'
    fresh=mode=='seal'
    p=pathGD(t+'.log')
    if mode=='read':u=p.read_bytes().decode()
    else:
        u=runGD(t,s,g,[n,m,0],keep=False)
    need('Goal 'not in u and u.strip().endswith('excluded '+str(n)),'not closed')
    r=yl.stripH('reset',u)
    need(len(r)>=22 and len(r)<=n and r[-1][4]==0 and all(not z[7]for z in r[:17])and all(not z[8]for z in r[:22]),'early cars')
    putGD(t+'.log',u.encode(),fresh);putGD(t+'.cpp',s.encode(),fresh)
    z=lateGD(n,18)
    a=lateGD(RATE-90,RATE-90-39)
    if mode!='read':print(n,len(r),z['cap'],a['cap'],flush=True)
    return endGD(t,dict(firstA=18,firstB=23,cold=n,body=yl.digestH(s.encode()),grid=yl.digestH(g.split('\n',1)[1].encode()),
       data=yl.digestH(u.encode()),vacant=r[-1][0],restart=z,late=a),fresh)
if __name__=='__main__':resetGD(sys.argv[1])
~~~~~~

<a id="src-ridegd-py"></a>
## rideGD.py

[回到本节](README.md)

~~~~~~python
"""Sensor calendar: normalize each sale to (which car, days remaining).
Time since announcement, not the room day, determines the next motion."""
from gondola import *
from lanesGD import *
from billGD import receiptGD
def eastGD(s):
    # motor is still the primary calendar, bAge is the secondary one.
    for a,b in [
      ('return k?bPhase:motor;', 'return k?motor:bPhase;'),
      ('i&&(k?bAge<=39:day<=38)', 'i&&(!k?bAge<=39:day<=38)'),
      ('build:x>211?31+bPhase:motor','build:x>211?31+motor:bPhase'),
      ('blocks(1,bPhase,237,y,h)','blocks(1,motor,237,y,h)'),
      ('blocks(0,motor,187,y,h)','blocks(0,bPhase,187,y,h)'),
      ('int old[2]={clamp(day-9,0,30),agePhase(lastAge)};', 'int old[2]={agePhase(lastAge),clamp(day-9,0,30)};'),
      ('clamp(j-(k?b:0)-8,0,30)','clamp(j-(!k?b:0)-8,0,30)'),
      ('if(i&&!bAge&&n)bonus=3*n;', 'if(!i&&!bAge&&n)bonus=3*n;'),
      ('if(!bAge&&x>=236&&x<=292&&y>=184&&y<=210)','if(!bAge&&x>=148&&x<=188&&y>=176&&y<=202)'),
      ('p.y>=176&&p.y<=202&&p.x>=148&&p.x<=188','p.y>=184&&p.y<=210&&p.x>=236&&p.x<=292')]:
        s=chan.inject(s,a,b)
    return s
def sellGD(log,upto,dir=GDQ):
    # A detection at T counts in the static prefix; only n-T remain.
    a=np.fromfile(dir/(log+'.rider'),wp.grainG)
    a=a[a['t']<=upto-40].copy()
    a['t']=61-(upto-a['t'])
    need(np.all((1<=a['t'])&(a['t']<=21)),'calendar')
    return a
def lotsGD(sellers,top,low,k=0,where=GDQ):
    a=np.concatenate([sellGD(tag,upto,where)for tag,upto in sellers])
    b=a[(a['t']>=61-top)&(a['t']<=61-low)&((a['x']>211)==bool(k))]
    return b
def submitGD(tag,b,top,low,k,fn=None,th=10,review=False,special=''):
    need(len(b)>0,'nonempty')
    s=stageGD(review,1)
    if k:s=eastGD(s)
    s=tilesGD(s,True)
    if fn:s=fn(s)
    with tempfile.TemporaryDirectory(dir=GDQ)as d:
        inp=Path(d)/'roots';inp.write_bytes(b.tobytes())
        u=runGD(tag,s,wp.sceneW(),['-',inp,61-top,61-low,61,0,0,1],
                 flags=(*TFLAGS,'-DLANES='+str(th)),mem=15100000000)
    print(tag,k,len(b),u.splitlines()[-2],flush=True)
    return u
if __name__=='__main__':
    for z in sys.argv[1:]:
        tag,f,e,h,*a=z.split(':')
        d,j,k=map(int,(f,e,h))
        v=lotsGD([(u[:-2],int(u[-2:]))for u in a],d,j,k)
        print(tag,receiptGD(v),flush=True)
        if len(v):submitGD(tag,v,d,j,k)
~~~~~~

<a id="src-settlegd-py"></a>
## settleGD.py

[回到本节](README.md)

~~~~~~python
"""Reproducible motion partitions on top of an arbitrary launch stream."""
from relaysGD import *
fixtures={
    'arch':'0_55_55_1_16_7',
    'bend':'0_55_55_17_22_7',
    'deck':'0_55_55_23_60_31',
    'eagle':'0_54_53_1_15_7',
    'ebony':'0_54_53_16_21_7',
    'even':'0_54_53_22_60_31',
    'flare':'0_52_51_1_7_39',
    'fast':'0_50_50_1_7_39',
    'fork':'0_52_50_8_15_39',
    'firs':'0_52_50_16_60_39',
    'gill':'0_49_46_1_5_39',
    'glade':'0_49_46_6_60_39',
    'home':'0_45_40_1_60_39',
    'island':'1_43_40_1_60_39',
}
def saleGD(name,mode='read',th=12):
    tag=fixtures[name];k,r,b,lo,hi,bits=rowsGD(tag)
    s=checkGD(vehicleGD(tag,True))
    v=lotsGD([(LABEL,RATE-90)],r,b,k)
    need(len(v)>0,'intake')
    data=v.tobytes()
    u=pathGD(name+'.log')
    fresh=mode=='seal'
    need(not fresh or not u.exists(),'done')
    if mode!='read':
        with tempfile.TemporaryDirectory(dir=GDQ)as d:
            inp=Path(d)/'file';inp.write_bytes(data)
            spec=['-',inp,61-r,61-b,61,0,0,1]
            print(name,tag,len(v),flush=True)
            z=runGD(name,s,wp.sceneW(),spec,flags=(*TFLAGS,'-DLANES='+str(th)),
                mem=15100000000,keep=False,ttl=505)
            if int(z.splitlines()[-1].split()[-1]):
                log=GDQ/(name+'-signal-'+str(time.time_ns())+'.log')
                log.write_bytes(z.encode())
                print('signal',log.name,z.splitlines()[-2:],flush=True)
                raise ValueError('unresolved')
    else:z=u.read_bytes().decode()
    a=acceptGD(z,r,len(v))
    need(all(y[4]==x[1]for y,x in zip(a['table'],a['table'][1:])),'continuity')
    if mode!='read':print(name,a['length'],a['peak'],flush=True)
    putGD(name+'.log',z.encode(),fresh)
    putGD(name+'.cpp',s.encode(),fresh)
    return endGD(name,dict(key=tag,size=len(v),stream=yl.digestH(data),motion=yl.digestH(s.encode()),
        map=yl.digestH(wp.sceneW().encode()),response=yl.digestH(z.encode()),report=a),fresh)
if __name__=='__main__':
    mode,*names=sys.argv[1:]
    need(mode in ('seal','rerun','read'),'operation')
    for k in names:saleGD(k,mode)
~~~~~~

<a id="src-signgd-py"></a>
## signGD.py

[回到本节](README.md)

~~~~~~python
from gondola import *
from guardGD import *
def whereGD(s):
    return chan.inject(s,'        emit(x,f-n,q,w);',r'''        if(w.u+w.d<0){
            fprintf(stderr,"At emission day %d x%d oldY=%d q%d n=%d up/dn=%d/%d old u,d=%d,%d ay,by=%d,%d new u,d=%d,%d\n",day,x,f,q,n,up,dn,a.u,a.d,a.ay,a.by,w.u,w.d);
            fflush(stderr);_Exit(6);
        }
        emit(x,f-n,q,w);''')
if __name__=='__main__':inspectGD('emission',whereGD)
~~~~~~

<a id="src-spurgd-py"></a>
## spurGD.py

[回到本节](README.md)

~~~~~~python
"""Price the tall-only contact in the last five rows. Extend neither
the short collider nor WallJumpCheck's leniency through a directional spike."""
from gondola import *
from lanesGD import *
from rideGD import *
from tailGD import exampleGD,dryGD
def spurGD(s,level):
    c=chan.inject
    need(s.count('if(x>=261&&x<=270&&y>=75&&y<=133)')==1,'throat')
    if level&1:
        s=c(s,'    if(x>=261&&x<=270&&y>=75&&y<=133){',r'''    if(y>=134&&y<=138){
        if((x>=261&&x<=270&&a.r<=0)||(x>=290&&x<=299&&a.l<=0)){
            a.leg=0;if(!a.i1)return;
        }
    }
    if(x>=261&&x<=270&&y>=75&&y<=133){''')
    if level&2:
        s=c(s,'if(u<=3||!clipped)a.can5[k]=true;',r'''if(h&&y>=134&&y<=138&&((k==0&&x-5>=261&&x-5<=270)||(k==1&&x+5>=290&&x+5<=299)))clipped=true;
                    if(u<=3||!clipped)a.can5[k]=true;''')
    if level&4:
        s=c(s,'b.clk>=6)a.charged=1;', 'b.clk>=7)a.charged=1;')
    if level&8:
        s=c(s,'    int band=max(int(a.r),int(a.wr[0]));',r'''    if(x>=260&&y<=152){
        key|=K(a.leg+2*a.i1)<<52;
        key|=K(a.high)<<29;
        key|=K((a.lease/12)&7)<<54;
        key|=K(a.lease>=96)<<58;
    }
    int band=max(int(a.r),int(a.wr[0]));''')
    return s
def agendaGD(tag,bits,supplier,top,low,k=0,th=10,mode='use'):
    n=int(supplier[-2:])
    lot=lotsGD([(supplier[:-2],n)],top,low,k)
    need(len(lot)>0,'buyers')
    def rewrite(s):
        s=spurGD(s,bits)
        if mode=='trace':return exampleGD(s)
        if mode=='dry':return dryGD(s)
        return s
    print(tag,len(lot),receiptGD(lot),flush=True)
    submitGD(tag,lot,top,low,k,rewrite,th)
if __name__=='__main__':
    for s in sys.argv[1:]:
        tag,level,f,g,l,d,h,mode=s.split(':')
        agendaGD(tag,int(level),f,int(g),int(l),int(d),int(h),mode)
~~~~~~

<a id="src-tailgd-py"></a>
## tailGD.py

[回到本节](README.md)

~~~~~~python
"""A coarse predecessor through an A-only upper exposure; never a witness."""
from rideGD import *
def dryGD(s):
    return chan.inject(s,'        lightB(1);purchase(x,y,q,a);lightB(0);','')
def exampleGD(s):
    s=dryGD(s);c=chan.inject
    s=c(s,'    req(red<=1,"indicator");','')
    s=c(s,'b.prev|=prev;b.a.join(a);tally(prev);return;',r'''int test=a.r+2*a.wr[0]+a.ay+8*a.u+7000*a.charged+60*a.source+20*a.lease;
                if(test>b.score){b.prev=prev;b.score=test;}
                b.a.join(a);tally(0);return;''')
    s=c(s,'z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});',
         'z.push_back({key,prev,a.r+2*a.wr[0]+a.ay+8*a.u+7000*a.charged+60*a.source+20*a.lease,a});')
    s=s.replace('auto k=z.id;parent=0;', 'auto k=z.id;parent=z.prev;')
    s=c(s,'void early(int,int,int,Sky){exits++;trans[3]++;}', r'''struct Link{K id;unsigned prev;int t;Sky a;};vector<Link> trace;
K cut{};Sky hit{};unsigned leader=~0u;
void early(int x,int y,int q,Sky a){
    exits++;trans[3]++;
    #pragma omp critical
    {
        if(leader==~0u&&parent!=~0u){hit=a;cut=address(x,y,q,a,0);leader=parent;}
    }
}''')
    s=c(s,'        drive();',r'''        src->each([](Spot &z){
            if(day<24||X(z.id)<206||Y(z.id)>184){z.prev=~0u;return;}
            auto p=z.prev;z.prev=trace.size();
            if(day==1)p=~0u;
            trace.push_back({z.id,p,day-1,z.a});
        });
        drive();''')
    s=c(s,'    closeBooks();',r'''    if(leader!=~0u){
        cout<<"Exit "<<day<<" ";print(cut,hit);cout<<'\n';
        while(leader!=~0u){
            const auto &w=trace.at(leader);
            cout<<"At "<<w.t<<" ";print(w.id,w.a);
            cout<<' '<<int(w.a.high)<<' '<<int(w.a.i1)<<' '<<int(w.a.leg)<<' '<<int(w.a.refund)<<' '<<int(w.a.hop)
             <<' '<<int(w.a.source)<<' '<<int(w.a.lease)<<' '<<int(w.a.kick)<<' '<<int(w.a.i2)<<'\n';
            leader=w.prev;
        }
    }
    closeBooks();''')
    return s
if __name__=='__main__':
    for z in sys.argv[1:]:
        tag,f,e,*a=z.split(':')
        d,j=map(int,(f,e))
        v=lotsGD([(u[:-2],int(u[-2:]))for u in a],d,j)
        print(tag,receiptGD(v),flush=True)
        if len(v):submitGD(tag,v,d,j,0,exampleGD,8)
~~~~~~

<a id="src-testgd-py"></a>
## testGD.py

[回到本节](README.md)

~~~~~~python
"""No claim. Measure intercepts conditional on reduced door ranges."""
from gondola import *
import subprocess
def runGD(label,s,g,argv,ttl=470,flags=(),home=GDQ,suffix='txt',mem=12300000000,keep=True):
    stamp=time.perf_counter()
    val=home/(label+'.'+suffix)
    if keep:need(not val.exists(),'published')
    with tempfile.TemporaryDirectory(dir=GDQ)as d:
        folder=Path(d);f=folder/'terrain';f.write_bytes(g.encode())
        try:
            exe=chan.hall.compile(folder,s,flags)
            u=wp.wsl('/usr/bin/prlimit',f'--as={mem}','--','/usr/bin/env','MALLOC_ARENA_MAX=6',
                    exe,f,*[str(v)if isinstance(v,int)else v for v in argv],timeout=ttl)
        except(subprocess.SubprocessError,TimeoutError)as err:
            u=repr(err)+'\n'+str(getattr(err,'stderr',''))+'\n'+str(getattr(err,'stdout',''))
            f=GDQ/('error-'+label+'-'+str(time.time_ns())+'.log')
            f.write_bytes(u.encode())
            print(f.name,u[:270],u[-196:],flush=True);raise
        if keep:val.write_bytes(u.encode())
    print(label,round(time.perf_counter()-stamp,2),[z for z in u.splitlines()if z.startswith(('OK ','Cleared ','Goal ','excluded ','Riders '))][-2:],flush=True)
    return u
def coldGD(n,limit,gate='1',gmask=True,root='arcA'):
    n,m,s,g=wspike.thornW(n,31,67,root)
    if gmask:
        s=wp.ribbonsL(s,False,1)
    s=chan.inject(s,'        src->put(address(x,y,q,v,0),v,0);',f'''        if({gate}){{
            v.r=min(int(v.r),{limit}*XS);
            if(v.r+v.l>=0)src->put(address(x,y,q,v,0),v,0);
        }}''')
    return n,m,s,g
GATES=['1','q==N && y<=121','q==N && v.u>=0','y<120','q==N && !v.mark && v.clk>=10']
if __name__=='__main__':
    for word in sys.argv[1:]:
        name,b,w,t,c=word.split(':')
        n,m,s,g=coldGD(int(b),int(w),GATES[int(t)],int(c))
        runGD(name,s,g,[n,m,0])
~~~~~~

<a id="src-trailgd-py"></a>
## trailGD.py

[回到本节](README.md)

~~~~~~python
"""Find where an optimistic delivery was last used. Non-proof diagnostics:
scratch predecessors are NOT a physical film and never feed a clearance."""
from gondola import *
from counterGD import *
def traceGD(s,x0=212):
    c=chan.inject
    s=c(s,'    req(red<=1,"indicator");','')
    s=c(s,'b.prev|=prev;b.a.join(a);tally(prev);return;',r'''int test=3*a.r+2*a.wr[0]+a.ay+a.u*2+15000*a.charged;
                if(test>b.score){b.prev=prev;b.score=test;}
                b.a.join(a);tally(0);return;''')
    s=c(s,'z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});',
         'z.push_back({key,prev,3*a.r+2*a.wr[0]+a.ay+a.u*2+15000*a.charged,a});')
    s=s.replace('auto k=z.id;parent=0;', 'auto k=z.id;parent=z.prev;')
    s=c(s,'void terminal(){exits++;}',r'''struct Link{K id;unsigned prev;int t;Sky a;};vector<Link> trace;
K cut{};Sky hit{};unsigned leader=~0u;
void terminal(int x,int y,int q,Sky a){
    exits++;
    #pragma omp critical
    {
        if(leader==~0u&&parent!=~0u){hit=a;cut=address(x,y,q,a,0);leader=parent;}
    }
}''')
    s=c(s,'        terminal();','        terminal(x,y,q,a);')
    s=c(s,'        drive();',r'''        src->each([](Spot &z){
            if(X(z.id)<startX){z.prev=~0u;return;}
            auto p=z.prev;z.prev=trace.size();
            if(day==1)p=~0u;
            trace.push_back({z.id,p,day-1,z.a});
        });
        drive();'''.replace('startX',str(x0)))
    s=c(s,'    closeBooks();',r'''    if(leader!=~0u){
        cout<<"Exit "<<day<<" ";print(cut,hit);cout<<'\n';
        while(leader!=~0u){
            const auto &w=trace.at(leader);
            cout<<"At "<<w.t<<" ";print(w.id,w.a);
            cout<<' '<<int(w.a.high)<<' '<<int(w.a.i1)<<' '<<int(w.a.leg)<<' '<<int(w.a.refund)<<' '<<int(w.a.hop)<<'\n';
            leader=w.prev;
        }
    }
    closeBooks();''')
    return s
def lookGD(tag,t,mod=0,x0=212):
    n=t-90
    pack,data,p=pasteGD(residentsGD(t),n,mod&2)
    def inspect(s):return traceGD(p(s),x0)
    seeGD(tag,'all',n,n-40,mod&1,9,inspect,data)
if __name__=='__main__':
    for q in sys.argv[1:]:
        k,*z=q.split(':')
        lookGD(k,*map(int,z))
~~~~~~

<a id="src-verify-gondola-py"></a>
## verify_gondola.py

[回到本节](README.md)

~~~~~~python
"""Cross-room paid barrier. Recompose all input data and audited forward programs.
--job reruns a specific physical calculation. No movement in the game."""
from gondola import *
from checksGD import *
from geometryGD import *
from resetGD import *
from kernelGD import *
from verify_viaduct import sourcesVT
labels=[z+w for z in ('neck','press','high')for w in 'AW']
def sourcesGD():
    old=oldGD()
    c=sourcesVT()
    need(c==old['parents'],'previous uses')
    for k,v in old['files'].items():need(sh(VT/k)==v,'prior '+k)
    c['viaduct8']=VIADUCT
    return c
def filesGD():
    raw=[GDQ/(name+'.'+ext) for name in labels for ext in ('log','bin')]
    raw+=[GDQ/f for f in ('lens169.txt','lens169.rider','iceCon.txt','rigCon.txt','unpaid.txt','row54.txt','shiftGD.log',
        'geom0.log','compare0.log','compare1.log','width1.log','lean1.log','lean2.log','full52.txt','spur52.txt')]
    raw+=list(GDQ.glob('error-*.log'))+list(GDQ.glob('*-signal-*.log'))
    raw+=list(GDC.iterdir())
    raw+=[p for p in GD.iterdir()if p.suffix in ('.py','.lean','.md','.log','.cc')]
    need(len(list(GDC.iterdir()))==24+3*len(fixtures),'receipts')
    return {f.relative_to(GD).as_posix():sh(f)for f in sorted(raw)}
def normalizeGD(c):
    x={k:transferGD(k)for k in labels}
    core=coastGD()
    need(core['n']==79 and core['cut']==39 and RATE==169,'scope')
    parents=oldGD()['layers']['prices']
    need(parents=={'N':94,'S':98,'A':89,'W':89},'minimum')
    for d,version,m,h in core['pack']:
        if d==94:
            need(version=='any'and m==41316,'all')
            continue
        need(89<=d<94 and all(d<len(x[version+k]['hist'])for k in 'AW'),'phase')
        need(sum(x[version+k]['hist'][d]for k in 'AW')==m>0,'use')
    need([d for d,*_ in core['pack']]==list(range(89,95)),'domains')
    reset=resetGD()
    need((reset['cold'],reset['late']['T'])==(53,40)and
         max(reset['late']['cap'],reset['restart']['cap'])<1899000,'caps')
    motor=boxesGD(core)
    need(motor['possible']==2463002 and motor['domain']==1200,'contact-day products')
    need(c['bill']['K9']==763 and c['prior']['K9']==755 and c['invoice']==80,'one occurrence')
    return dict(doors=x,core=core,calendar=motor,reserve=reset)
def runGDCheck(mode):
    f=GD/'certificate.json'
    need(mode!='write'or not f.exists(),'locked')
    files=filesGD();a=sourcesGD()
    d=accountGD()
    print('charge',d['monitor']['proof']['result'],len(a),flush=True)
    c=dict(legacy=oldTablesGD(),compare=compareGD(),regress=regressGD())
    b=geometryGD(fixtures)
    print('guard',c['compare']['marks'],flush=True)
    u=normalizeGD(d)
    kern=kernelGD('read')
    need(len(kern)==32,'theorems')
    total=sum(x['status']['Cleared']for x in u['doors'].values())
    print('first',total,'cold',u['core']['report']['cleared'],'drive',u['calendar']['writes'],flush=True)
    p=dict(**d,layers=u,parents=a,files=files,lean=kern,cover=b,controls=c)
    need(files==filesGD(),'race')
    print('files',len(files),'ledger',p['bill']['lower'],p['bill']['west'],p['bill']['gap'])
    if mode!='preview':
        yl.keep(f,p,mode=='write')
        print(sh(f))
    return p
def jobGD(j):
    if j in labels:transferGD(j,'rerun')
    elif j=='core':coastGD('rerun',9)
    elif j=='reset':resetGD('rerun')
    elif j in fixtures:saleGD(j,'rerun',10)
    elif j=='control':tapGD('rerun');dryPairGD('rerun')
    else:raise ValueError(j)
if __name__=='__main__':
    r=sys.argv[1:]
    if r in [[],['--preview'],['--write']]:runGDCheck(r[0][2:]if r else'read')
    elif r==['--list']:print(*labels,'core reset',*fixtures,'control')
    else:
        need(r[:1]==['--job']and len(r)>1,'name')
        for j in r[1:]:jobGD(j)
~~~~~~
