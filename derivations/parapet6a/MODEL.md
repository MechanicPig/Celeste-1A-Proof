# parapet6a · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Parapet.lean](Parapet.lean)

- [pactor.py](#src-pactor-py)
- [parapet.py](#src-parapet-py)
- [Pass.lean](#src-pass-lean)
- [paudit.py](#src-paudit-py)
- [pbridge.py](#src-pbridge-py)
- [pcontract.py](#src-pcontract-py)
- [pledge.py](#src-pledge-py)
- [pnegative.py](#src-pnegative-py)
- [porticus.py](#src-porticus-py)
- [pregatta.py](#src-pregatta-py)
- [pseal.py](#src-pseal-py)
- [rescue.py](#src-rescue-py)
- [verify_parapet.py](#src-verify-parapet-py)

<a id="src-pactor-py"></a>
## pactor.py

[回到本节](README.md)

~~~~~~python
"""Conditional prices from previous, untainted K→6b year census.
Question: what fast arrival must actually be excluded to move both motors?"""
import parapet
import ffull
from parapet import *
def actorPP(k,mode,goal,first,last,level=3,step=48,style=67):
    nm=f'{mode}_{goal}_{style}_0_2_7:{first}:{last}:{step}/{level}'
    n,m,s,g=timedF(nm)
    s=zeroF(s,7)
    def put(d):(d/'grid.arm').write_bytes(gzip.decompress((FS/'year.gz').read_bytes()))
    print(k,n,nm,flush=True)
    r=trialsH(k,n,m,s,hist=False,folder=PT6,footprint=g,extra=put,timeout=478)
    first=next((x for x in r.splitlines()if x.startswith('Goal ')),'')
    print(k,int(first.split()[1])+104 if first else 'excluded',first,flush=True)
if __name__=='__main__':
    for x in sys.argv[1:]:
        k,mode,*fees=x.split(':')
        actorPP(k,mode,*map(int,fees))
~~~~~~

<a id="src-parapet-py"></a>
## parapet.py

[回到本节](README.md)

~~~~~~python
"""Reset the balance sheet ONLY at a verified K cut."""
from pathlib import Path
import sys,inspect,time,collections
from types import FunctionType
PP6=Path(__file__).resolve().parent
sys.path.insert(0,str(PP6.parent/'foundry6'))
import fbase
from fcrown import *
PP6=Path(__file__).resolve().parent;PT6=PP6/'trial';PS6=PP6/'checks'
def readF6(tag):
    return keepData(tag,'read')
from functools import lru_cache
@lru_cache(None)
def initialPP(day):
    need(day in (54,66),'real epoch')
    buf=readF6('panel6b-cut-'+str(day));need(len(buf)%56==0,'size');return buf
def basePP(day,n,style=0,branch=0):
    class Supply:
        def stat(self):
            self.st_size=len(initialPP(day))
            return self
    fn=FunctionType(stageF.__code__,dict(stageF.__globals__,startFile=lambda k:Supply()),'open')
    a,m,s,g=fn(n,day,0,branch)
    s=zeroF(s,7)
    if style:s=shapeF(s,style)
    return a,m,s,g
def trialPP(k,t=66,n=114,style=1):
    a,m,s,g=basePP(t,n,style)
    print('base',len(initialPP(t))//56,a,m,len(s),flush=True)
    def deposit(d):(d/'grid.origin').write_bytes(initialPP(t))
    out=trialsH(k,a,m,s,extra=deposit,hist=True,folder=PT6,footprint=g,timeout=380)
    print(next((l for l in out.splitlines()if l.startswith('Goal ')),'no'),flush=True)
if __name__=='__main__':
    for j in sys.argv[1:]:
        k,*a=j.split(':');trialPP(k,*map(int,a))
~~~~~~

<a id="src-pass-lean"></a>
## Pass.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 11000000
namespace Parapet

-- Permissions, not representative histories. pos is a possible delayed
-- impulse, west a possible westward refund if still funded.
structure Latent where
  pos : Nat
  west : Nat
def source (u : Nat) (x : Latent) := x.pos ≤ u ∧ x.west ≤ 1
def target (v : Nat) (x : Latent) :=
  (x.pos = 1 → v = 2) ∧ (x.west = 1 → v ≥ 1)
def convert (u : Nat) := if u = 0 then 1 else 2

theorem liftSound (u : Nat) (x : Latent)
    (h : source u x) : target (convert u) x := by
  unfold source at h
  unfold target convert
  split <;> constructor <;> intro <;> omega
theorem noCopyZero : source 0 ⟨0,1⟩ ∧ ¬target 0 ⟨0,1⟩ := by
  simp [source, target]
theorem noCopyOne : source 1 ⟨1,0⟩ ∧ ¬target 1 ⟨1,0⟩ := by
  simp [source, target]
theorem noNeedMore (u : Nat) (hu : u ≤ 1) (v : Nat)
    (hv : ∀ x, source u x → target v x) : convert u ≤ v := by
  have hw := hv ⟨u,1⟩ (by simp [source])
  simp [target] at hw
  unfold convert
  split <;> omega
theorem staleWidth : (-719 : Int) < 0 ∧ (-719 : Int) < 780 := by decide
theorem propagation (red : Nat → Prop) (n : Nat)
    (s : ∀ j, j < n → red j → red (j+1)) (z : ¬ red n) :
    ∀ j, j ≤ n → ¬red j := by
  induction n with
  | zero =>
    intro j h
    have e : j = 0 := by omega
    rw [e]
    exact z
  | succ n ih =>
    intro j h
    by_cases e : j=n+1
    · rw [e]; exact z
    · exact ih (by intro i hi; exact s i (by omega)) (fun a => z (s n (by omega) a)) j (by omega)
theorem notLate (p d t n : Nat) (e : p ≤ d) (a : d ≤ t) (q : t ≤ n) : p ≤ n := by omega
theorem cutDay (t : Nat) (ht : 105 ≤ t) (u : t ≤ 114) : 66 < t ∧ t ≤ 116 := by omega
theorem firstPrice (h : Nat) (p : h ≤ 112) (x : Nat) (z : x ≤ h) : x ≤ 114 := by omega
theorem secondPrice (h : Nat) (p : h ≤ 114) (x : Nat) (z : x ≤ h) : x ≤ 114 := by omega
theorem afterFailure (t : Nat)
    (h : 117 ≤ t → False) (v : 115 ≤ t → t ≤ 116 → False) :
    t ≤ 114 := by
  by_cases he : 117 ≤ t
  · exact (h he).elim
  by_cases hs : 115 ≤ t
  · exact (v hs (by omega)).elim
  · omega
theorem notTwice (a b : Nat) (h : a ≤ b) (u : b ≤ 114) : b - a < 150 := by omega
theorem lastStatic (t : Nat) (a : 105 ≤ t) (b : t ≤ 114) :
    t ≤ 109 ∨ (110 ≤ t ∧ t ≤ 116) := by omega
theorem newOffer (t a b : Nat) (h : a ≤ t ∧ t ≤ b) : min t b = t := by omega
theorem allH (h : Nat) (k : 120 < h ∨ (h=117 ∨ h=118 ∨ h=119 ∨ h=120)) :
    117 ≤ h := by omega
theorem controls : 78+1893+7479+15889 = 25339 := by decide
theorem clipH (h v : Nat) (a : 117 ≤ h) (e : v ≤ 132) (b : h ≤ v) :
    (h=117 ∧ v-h ≤ 15) ∨ (h=118 ∧ v-h ≤ 14) ∨
    (h=119 ∧ v-h ≤ 13) ∨ (h=120 ∧ v-h ≤ 12) ∨
    (h=121 ∧ v-h ≤ 11) ∨ (122 ≤ h ∧ v-h ≤ 10) := by omega
theorem exclusive (h v : Nat) (a : 117 ≤ h)
    (still : v ≤ h → 133 ≤ v) (p : h < v → h ≤ 120 → 133 ≤ v)
    (q : h < v → h = 121 → 133 ≤ v) (r : h < v → h ≥ 122 → 133 ≤ v) :
    133 ≤ v := by omega
theorem finalSpatial : 2134 + 3 + 5 + 62 + 7 < 2212 := by decide
theorem earlierExit (p q r : Nat) (a : 627 ≤ p) (b : 319 ≤ q)
    (c : 743 ≤ r) : 1689 ≤ p+q+r := by omega
theorem twoArms (p q : Nat) (h : p ≥ 1689) (a : 936 ≤ q ∨ 968 ≤ q) : 2625 ≤ p+q := by omega
theorem westArm (p q : Nat) (h : p ≥ 1689) (a : 968 ≤ q) : 2657 ≤ p+q := by omega
theorem unproven : 2625 < 2887 ∧ 2625*17=44625 ∧ 2887*17=49079 := by decide
~~~~~~

<a id="src-paudit-py"></a>
## paudit.py

[回到本节](README.md)

~~~~~~python
"""An explicit bill of interoperation for each independent calculation.
Old chronological inputs are ONLY from panel6b, never the consumers."""
import parapet
from pbridge import *
from pcontract import legacyPP,homomorphism
PROGS={
 'dawn':(66,114,'panel6b',6,6,0,0,'',114,'panel6b',0),
 'cusp':(66,114,'dawn',6,3,1,1,'',114,'panel6b',0),
 'bar':(0,66,'panel6b',6,3,0,1,'dawn',114,'',16),
 'zap':(66,114,'cusp',3,3,3,0,'',114,'panel6b',69),
 'rose':(66,114,'zap',3,2,1,0,'ta',114,'bar',101),
 'dive':(0,66,'bar',3,3,0,2,'zap',114,'',19),
 'spear':(66,114,'rose',2,1,7,0,'ta',114,'dive',101),
 't110':(66,110,'zap',3,2,3,0,'',110,'dive',69)
}
def issuedPP(k,act,cfg=None,fn=corePP):
    cfg=PROGS[k]if cfg is None else cfg
    z,n,prior,step,rate,style,branch,claim,shift,supplier,bits=cfg
    val=act=='mark';meta=PS6/(k+'.json')
    need(act in ('read','mark','test')and(not val or not meta.exists()),'new report '+k)
    need(prior=='panel6b'or (PS6/(prior+'.json')).exists(),'priced parent')
    if supplier not in ('','panel6b'):need((PS6/(supplier+'.json')).exists(),'source')
    if claim not in ('','ta','t'):need((PS6/(claim+'.json')).exists(),'target')
    days,m,s,g,raw,mask,ask=fn(cfg,True)
    if supplier=='panel6b':
        need('a.hop=a.hop?2:1;'in s and 'if(b.hop==2)'in s,'conversion')
    else:need(not 'a.hop=a.hop?2:1;' in s,'no double conversion')
    front=bytes(tapePP(prior,z)[z])if bits&64 else b''
    source=(PT6/(k+'.dat')).read_bytes();report=(PT6/(k+'.chk')).read_bytes()
    spec=read(PT6/(k+'.json'))
    need(spec['lo']==z and spec['hi']==n and digestH(source)==spec['sha'],'stored clock')
    rows=list(rowsF(source))
    need(len(rows)==days+1 and len(rows[-1])==4 and all(len(row)==4 or i%rate==0 for i,row in enumerate(rows)),'layers')
    rr=report.decode().splitlines()
    if z:need(rr[0]==f'Initial {z} {len(raw)//56}','root')
    need(len(rr)==days+int(bool(z))+1 and [int(l.split()[0])for l in rr[int(bool(z)):-1]]==list(range(1,days+1)),'dates')
    last=rr[-1].split();need(last[::2]==['Cleared','red','tainted','support','terminal'],'scalar rejection')
    fields=list(map(int,last[1::2]))
    need(len(source)==4*(days+1)+fields[3]*32 and fields[4]>0,'published')
    published={}
    for bit,name,bytes_ in ((16,'outgoing',56),(32,'port',64)):
        if bits&bit:
            f=PT6/(k+'.'+name)
            need(f.stat().st_size==fields[4]*bytes_,'handoff')
            published[name]=sh(f)
    if val or act=='read':depositH(PS6/(k+'.cc'),s.encode(),val)
    else:
        need(s.encode()==(PS6/(k+'.cc')).read_bytes(),'compiler')
        clock=time.monotonic()
        with tempfile.TemporaryDirectory(dir=PT6)as tmp:
            d=Path(tmp);p=d/'ground';p.write_bytes(g.encode())
            if raw:(d/'ground.origin').write_bytes(raw)
            if ask:(d/'ground.ask').write_bytes(ask)
            if mask:(d/'prior').write_bytes(mask)
            if front:(d/'init').write_bytes(front)
            binary=chan.hall.compile(d,s)
            try:
                tx=wsl('/usr/bin/prlimit','--as=9400000000','--',binary,p,str(days),str(m),'0',PT6/(k+'.dat'),'-',d/'prior' if mask else '-',d/'init',timeout=535)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as exc:
                fp=PT6/f'audit-{k}-{time.time_ns()}.txt'
                fp.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
                print(fp.name,str(exc.stderr)[:183],str(exc.stdout)[-149:],flush=True);raise
            if tx.encode()!=report:
                (PT6/f'first-{k}-{time.time_ns()}.txt').write_bytes(tx.encode())
                raise AssertionError('replay '+k)
            for key,v in published.items():need(v==sh(d/('ground.'+key)),'packet '+k)
        print(k,round(time.monotonic()-clock,1),fields,flush=True)
    result=dict(k=k,cfg=list(cfg),compile=digestH(s.encode()),prior=digestH(mask),grid=digestH(g.encode()),
        origin=digestH(raw),ask=digestH(ask),first=digestH(front),table=digestH(source),report=digestH(report),
        admissions=len(raw)//56 if z else 18375,fields=fields,ports=published)
    keep(meta,result,val)
    return result
if __name__=='__main__':
    for k in sys.argv[2:]:
        print(k,issuedPP(k,sys.argv[1])['fields'],flush=True)
~~~~~~

<a id="src-pbridge-py"></a>
## pbridge.py

[回到本节](README.md)

~~~~~~python
"""Fresh dated traffic. Raw legacy panels convert exactly once. Wires written
by the directed engine are already in the destination alphabet."""
from porticus import *
from functools import lru_cache
def tapePP(k,start):
    if k in ('panel6b','coin0b','bell2b','tower1b','base1b'):return tableF(k)
    pred=read(PT6/(k+'.json'))
    need(pred['lo']<=start,'schedule')
    return dict(enumerate(rowsF((PT6/(k+'.dat')).read_bytes()),pred['lo']))
def ordersPP(k,lo,hi,step):
    if not k:return b''
    names=k.split('+')
    t={}
    for u in names:
        r=tapePP(u,lo if len(names)==1 else hi)
        start,stop,period=(BOOK[u][0],BOOK[u][1],BOOK[u][5])if u in BOOK else (
            lambda d:(d['lo'],d['hi'],d['cfg'][4]))(read(PT6/(u+'.json')))
        for j,blob in r.items():
            if lo<j<hi and start<=j<stop and (j-start)%period==0:
                # A proven empty page is not an omitted page.
                need(j not in t,'date collision')
                t[j]=blob
    return b''.join((t[j]if (j-lo)%step==0 else bytes(4))for j in range(lo+1,hi))+bytes(4)
def corePP(cfg,ck):
    z,n,prev,step,rate,style,branch,claim,shift,supplier,bits=cfg
    if z:
        raw=initialPP(z)if supplier=='panel6b'else(PT6/(supplier+'.outgoing')).read_bytes()
        need(len(raw)>0 and len(raw)%56==0,'cut size')
        t,m,s,g=epochPP(z,n,raw,branch)
        if supplier=='panel6b':s=loosen(s)
    else:
        raw=b'';t,m,s,g=primaryF(n,0,branch,0)
    s=zeroF(s,7)
    if bits&1:
        # Keep the one-use flag, including the branch that moves on
        # with NO receipt. Reassembled on this fresh push only.
        s=chan.inject(s,'    if(x>=157&&x<=179&&y>=97&&y<=122)a.charged=1;',r'''    if(!inlet&&x>=157&&x<=179&&y>=99&&y<=(a.leg?122:117)){
        int orig=inlet;inlet=1;
        Sky w=a;w.charged=1;
        settle(x,y,q,w);
        inlet=orig;
    }''')
        # inlet for a genuine wire is exact. On a new legacy panel
        # assume an unspent pickup. K roots zero initialized.
        if z and supplier=='panel6b':s=chan.inject(s,'        inlet=k>>63;\n        int x=X(k)','        inlet=0;\n        int x=X(k)')
    if not z and bits&2:s=fallF(s,3)
    if claim in ('ta','t'):
        s,ask=termsC(s,claim)
    elif claim:
        ask=bytes(tapePP(claim,n)[n]);need(len(ask)>4,'claim')
        s=wallF(s,n,shift)
    else:ask=b''
    s=fseal(s,ck,61)
    s=supplyF(publishF(s,ck,rate),step)
    if claim and claim not in ('t','ta'):
        s=chan.inject(s,'AtlasL inL,warrant;','AtlasL inL,warrant,nextF;')
        if ck and bits&16:s=receiptF(s,True)
    if style:s=shapeF(s,style)
    if bits&4:s=curveF(s,ck)
    if ck and bits&32:
        need(claim in ('ta','t'),'buyer')
        s=registerF(s,True)
    if bits&64:
        need(z and prev,'priced')
        s=atOrigin(s)
    if not ck:s=clipPP(s)
    return t,m,s,g,raw,ordersPP(prev,z,n,step),ask
def trial2PP(tag,cfg,ck=False,fn=corePP,picks=None,timeout=518):
    # Move successful receipts out before the private spool is freed.
    n,m,s,g,raw,mask,ask=fn(cfg,ck)
    target=PT6/(tag+('.chk'if ck else'.out'))
    need(not target.exists(),'new tag')
    print(tag,cfg,len(raw)//56,len(mask)//32,len(ask)//32,flush=True)
    if ck and picks is None:picks=[x for i,x in ((16,'outgoing'),(32,'port')) if cfg[10]&i]
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=PT6)as root:
        d=Path(root);f=d/'ground';f.write_bytes(g.encode())
        if raw:(d/'ground.origin').write_bytes(raw)
        if ask:(d/'ground.ask').write_bytes(ask)
        if mask:(d/'prior').write_bytes(mask)
        if cfg[10]&64:(d/'init').write_bytes(tapePP(cfg[2],cfg[0])[cfg[0]])
        b=chan.hall.compile(d,s)
        price=PT6/(tag+'.dat') if ck else d/'release'
        try:
            r=wsl('/usr/bin/prlimit','--as=9400000000','--',b,f,str(n),str(m),'0',price if not(ck and not price.exists()) else '-','-',d/'prior' if mask else '-',d/'init',timeout=timeout)
        except(subprocess.TimeoutExpired,subprocess.CalledProcessError)as exc:
            fp=PT6/f'fail-{tag}-{time.time_ns()}.txt'
            fp.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(fp.name,str(exc.stderr)[:163],str(exc.stdout)[-189:],flush=True);raise
        if ck:
            for x in picks:
                v=d/('ground.'+x);need(v.exists(),'receipt')
                depositH(PT6/(tag+'.'+x),v.read_bytes(),True)
        else:
            depositH(PT6/(tag+'.dat'),price.read_bytes(),True)
            keep(PT6/(tag+'.json'),dict(lo=cfg[0],hi=cfg[1],cfg=list(cfg),sha=sh(price)),True)
        target.write_bytes(r.encode())
    print(tag,round(time.monotonic()-start,1),next((x for x in r.splitlines()if x.startswith('Goal ')),'-'),r.splitlines()[-1],flush=True)
    return r
def parsePP(x):
    tag,b,a,p,step,rate,style,r,q,through,base,mask=x.split(':')
    return tag.lstrip('!'),(int(b),int(a),p,int(step),int(rate),int(style),int(r),q,int(through),base,int(mask)),tag.startswith('!')
def atOrigin(s):
    # Intersect true cut supply with all compatible paid labels even at t=0.
    s=chan.inject(s,'AtlasL inL,warrant;', 'AtlasL inL,warrant;\nAtlasL bidPP;')
    s=chan.inject(s,'depositF=string(argv[1])','bidPP.init(argv[8]);bidPP.load();\n    depositF=string(argv[1])')
    return chan.inject(s,'        src->put(address(x,y,q,a,0),a,0);cnt++;','''        if(bidPP.limit(x,y,q,a))src->put(address(x,y,q,a,0),a,0);
        cnt++;''')
if __name__=='__main__':
    for x in sys.argv[1:]:trial2PP(*parsePP(x))
~~~~~~

<a id="src-pcontract-py"></a>
## pcontract.py

[回到本节](README.md)

~~~~~~python
"""First local counterexample to structural inclusion. This is a schema
counterexample, not an assertion that one of these packets is playable."""
import parapet
from parapet import *
import itertools
def legacyPP():
    root=CR
    panel=(root/'panel6b.cc').read_text()
    need('if(b.refund)b.reverse(130*XS);'in panel and 'if(b.hop){'in panel and 's.hop=1;'in panel,'A')
    older=[]
    for k,issue in BOOK.items():
        if issue[2]!='panel6b':continue
        raw=(root/(k+'.cc')).read_text()
        need('b.hop=hop?2:1;'in raw and 'b.hop?130*XS:-130*XS' in raw and 'if(b.hop==2)'in raw,'B')
        body=raw.split('void launch(){')[1].split('#ifndef PROFILE')[0]
        need('hop'not in body and 'src->put(address(x,y,q,a,0),a,0);'in body,'missing adapter')
        older.append(k)
    q={}
    for t,num in [(54,139047),(66,31206)]:
        buf=initialPP(t)
        a=np.frombuffer(buf,dtype='u1').reshape((-1,56))
        ints=a.view('<u8')[:,0];m=(ints>>17)&15
        pos=a.view('<i2')[:,4:20]
        need((a[:,48]<=1).all() and (a[:,47]<=12).all(),'two states')
        first=(a[:,47]>0)&(a[:,48]==0)
        proof=first&(m==0)&(pos[:,1]<0)&(pos[:,8]==0)&(pos[:,12]==0)
        need(proof[num],'specific')
        prev=int(pos[num,1])
        new=max(780,prev);old=max(-780,prev)
        need(old<0 and new==780,'opposite bound')
        q[t]=dict(source=digestH(buf),count=len(a),hop=int(a[:,48].sum()),other=int(first.sum()),interesting=int(proof.sum()),
            example=[num,int(1600+(ints[num]&511)),int(1248-((ints[num]>>9)&255)),int(a[num,47]),prev,old,new])
    return dict(conversions=older,rows=q)
def homomorphism():
    # old possible directions for refund; old permission to use +100.
    # A = (can use a pending hop, W refund may be useful).
    r=[]
    for upper,pending,west in itertools.product(range(2),repeat=3):
        if pending>upper:continue
        b=2 if upper else 1
        need((b==2 or not pending)and (b>0 or not west),'cover')
        r.append([upper,pending,west,b])
    return r
if __name__=='__main__':
    print(legacyPP());print(homomorphism())
~~~~~~

<a id="src-pledge-py"></a>
## pledge.py

[回到本节](README.md)

~~~~~~python
"""Unconditional delivery on the true dates (candidate verification).
Receipt format stores the source before side-transition outward rounding."""
import parapet
from pactor import *
def portPPData(k):
    return buyF(k,PT6/(k+'.port'))
def statsK(k):
    z=portPPData(k)
    print(k,'total',len(z),collections.Counter(z['t'].tolist()),flush=True)
    for t in range(105,115):
        a=z[z['t']==t]
        if len(a):print(t,len(a),min(a['g']),max(a['g']),round(max(a['r'])/6),round(max(-a['l'])/6))
def targetPP(k,tag,motor,hi,economy=3,step=48):
    n,m,s,g=timedF(f'{motor}_{hi}_67_0_2_7:105:114:{step}/{economy}')
    s=zeroF(s,7)
    def send(d):(d/'grid.arm').write_bytes(portPPData(k).tobytes())
    r=trialsH(tag,n,m,s,folder=PT6,footprint=g,extra=send,timeout=452)
    goal=next((q for q in r.splitlines()if q.startswith('Goal ')),None)
    print(tag,'alarm',int(goal.split()[1])+105 if goal else 0,goal,flush=True)
if __name__=='__main__':
    a=sys.argv[1];statsK(a)
    for b in sys.argv[2:]:
        tag,motor,*other=b.split(':');targetPP(a,tag,motor,*map(int,other))
~~~~~~

<a id="src-pnegative-py"></a>
## pnegative.py

[回到本节](README.md)

~~~~~~python
"""Negative controls. Only an explicit reachability conflict qualifies.
A crash, partial output or memory failure never counts as such a conflict."""
import parapet
from paudit import *
def atFault(code,s,g,n,m,h,origin,prior,first,ask):
    with tempfile.TemporaryDirectory(dir=PT6)as tm:
        d=Path(tm);p=d/'ground';p.write_bytes(g.encode());(d/'ground.origin').write_bytes(origin)
        (d/'mask').write_bytes(prior);(d/'deal').write_bytes(h)
        if first:(d/'entry').write_bytes(first)
        if ask:(d/'ground.ask').write_bytes(ask)
        binary=chan.hall.compile(d,s)
        try:
            wsl('/usr/bin/prlimit','--as=9400000000','--',binary,p,str(n),str(m),'0',d/'deal','-',d/'mask',d/'entry',timeout=522)
        except subprocess.CalledProcessError as ex:
            why=str(ex.stderr).strip().split()
            need(ex.returncode==5 and why[:2]==['failed','clearance'] and len(why)==5 and int(why[3])==1,'numeric fail')
            pr=str(ex.stdout).strip().splitlines()
            need(pr[-1].split()[0]==str(int(why[2])-1),'chronology')
            return [code,*map(int,why[2:])]
        raise ValueError('missing challenge '+code)
def oldPP(tag):
    n,m,s,g,raw,ask,mask=piecesF(tag)
    need(s.encode()==(CR/(tag+'.cc')).read_bytes(),'pin')
    return atFault(tag,loosen(s),g,n,m,readF6(tag+'.dat'),raw,mask,b'',ask)
def lostPP():
    t,m,s,g,r,mask,ask=corePP(PROGS['spear'],True)
    p=PT6/'spear.dat';a=list(rowsF(p.read_bytes()))
    need(len(a)==49 and len(a[0])==4+32*38414,'choice')
    entry=bytes(tapePP('rose',66)[66])
    return atFault('spear',s,g,t,m,bytes(4)+b''.join(a[1:]),r,mask,entry,ask)
def negativePP(act):
    expected=[['coin0b',39,1,1],['arch0b',12,1,1],['spear',39,1,1]]
    for i,word in enumerate(('fullcoin','fullarch')):
        loc=list(PT6.glob('incident-'+word+'-*.txt'));need(len(loc)==1,'first evidence')
        need(('failed clearance '+' '.join(str(x)for x in expected[i][1:]))in loc[0].read_text('utf8'),'initial')
    if act=='test':
        need([oldPP('coin0b'),oldPP('arch0b'),lostPP()]==expected,'detection')
    return expected
if __name__=='__main__':
    for x in sys.argv[1:]:print(lostPP()if x=='spear'else oldPP(x),flush=True)
~~~~~~

<a id="src-porticus-py"></a>
## porticus.py

[回到本节](README.md)

~~~~~~python
"""Direct K approach not importing old 54→66 or 66→114 advice.
References: debit signatures from portico6/vault6, old panel6b ONLY."""
from parapet import *
from rescue import loosen
def clipPP(s):
    # Use a separate, temporary spool for the untrusted reverse algorithm.
    s=chan.inject(s,'void finishArcs(size_t end){',r'''string diskPP;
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
void finishArcs(size_t end){''')
    s=chan.inject(s,'        auto &z=dag[t];','        pullP(t);auto &z=dag[t];')
    s=chan.inject(s,'    stopAt=atoi(argv[2]);','    diskPP=string(argv[1])+".row";stopAt=atoi(argv[2]);')
    s=chan.inject(s,'        drive();','        drive();if(recordArcs)stashP(day);')
    return s
def tablePP(k,lo,hi,skip):
    if not k:return b''
    if k in ('panel6b','coin0b','bell2b','tower1b','base1b'):
        pp=tableF(k)
    else:
        pred=read(PT6/(k+'.json'))
        need(pred['lo']<=lo and pred['hi']>=hi,'schedule')
        pp=dict(enumerate(rowsF((PT6/(k+'.dat')).read_bytes()),pred['lo']))
    def page(t):
        b=pp[t]
        need((t-lo)%skip==0 or len(b)==4,'stride')
        return b
    return b''.join(page(t)for t in range(lo+1,hi))+bytes(4)
def epochPP(z,n,raw,branch=0):
    class Supply:
        def stat(self):self.st_size=len(raw);return self
    return FunctionType(stageF.__code__,dict(stageF.__globals__,startFile=lambda k:Supply()),'gate')(n,z,0,branch)
def clockPP(cfg,ck):
    z,n,prev,step,rate,style,branch,claim,shift=cfg
    if z:
        raw=initialPP(z)
        t,m,s,g=epochPP(z,n,raw,branch);s=loosen(s)
    else:
        raw=b'';t,m,s,g=primaryF(n,0,branch,0)
    s=zeroF(s,7)
    if claim in ('ta','t'):s,ask=termsC(s,claim)
    elif claim:
        ask=bytes(list(rowsF((PT6/(claim+'.dat')).read_bytes()))[0])
        need(len(ask)>4 and n==read(PT6/(claim+'.json'))['lo'],'boundary')
        s=wallF(s,n,shift)
    else:ask=b''
    s=fseal(s,ck,61)
    s=supplyF(publishF(s,ck,rate),step)
    if claim and claim not in ('t','ta'):s=chan.inject(s,'AtlasL inL,warrant;','AtlasL inL,warrant,nextF;')
    if style:s=shapeF(s,style)
    if not ck:s=clipPP(s)
    return t,m,s,g,raw,tablePP(prev,z,n,step),ask
def portPP(name,cfg,check=False,code=clockPP,timeout=495,hist=False):
    suf='.chk'if check else'.out'
    target=PT6/(name+suf);file=PT6/(name+'.dat')
    need(not target.exists()and (check or not file.exists()),'new trial')
    n,m,s,g,raw,mask,ask=code(cfg,check)
    print(name,n,cfg,len(raw)//56,len(mask)//32,len(ask),flush=True)
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=PT6)as root:
        d=Path(root);f=d/'ground';f.write_bytes(g.encode())
        if raw:(d/'ground.origin').write_bytes(raw)
        if ask:(d/'ground.ask').write_bytes(ask)
        if mask:(d/'mask').write_bytes(mask)
        b=chan.hall.compile(d,s)
        try:
            r=wsl('/usr/bin/prlimit','--as=8500000000','--',b,f,str(n),str(m),str(int(hist)),file if not hist else '-','-',d/'mask' if mask else '-',timeout=timeout)
        except(subprocess.TimeoutExpired,subprocess.CalledProcessError)as exc:
            fp=PT6/f'issue-{name}-{time.time_ns()}.log'
            fp.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(fp.name,str(exc.stderr)[:183],str(exc.stdout)[-144:],flush=True);raise
        target.write_bytes(r.encode())
        if not check:
            if not hist:keep(PT6/(name+'.json'),dict(lo=cfg[0],hi=cfg[1],cfg=list(cfg),sha=sh(file)),True)
            print('spool MB',sum(q.stat().st_size for q in d.glob('ground.row*'))//2**20,flush=True)
    print(name,round(time.monotonic()-start,1),next((x for x in r.splitlines()if x.startswith('Goal ')),'-'),r.splitlines()[-1],flush=True)
    return r
def procPP(x):
    tag,b,a,p,step,rate,style,r,q,through=x.split(':')
    code=tag.lstrip('!#')
    cfg=(int(b),int(a),p,int(step),int(rate),int(style),int(r),q,int(through))
    portPP(code,cfg,tag.startswith('!'),hist=tag.startswith('#'))
if __name__=='__main__':
    for x in sys.argv[1:]:procPP(x)
~~~~~~

<a id="src-pregatta-py"></a>
## pregatta.py

[回到本节](README.md)

~~~~~~python
"""Contingent rider ledger on the over-approximate west door receipts.
Same definition of real actor dates as Foundry, but fresh feed only."""
import parapet
from pledge import *
from ffull import ti,mk
def setupRG(k,part,step,econ):
    if part in ('h','v'):
        src='H_120' if part=='h'else 'V_132'
        n,m,s,g=timedF(src+f'_67_0_2_7:105:114:{step}/{econ}')
        s=mk.redH(zeroF(s,7))
        if part=='h':s=ffull.allRidesF(s)
        raw=portPPData(k).tobytes()
        return n,m,s,g,'grid.arm',raw
    hh,mode={'a':(117,1),'b':(117,2),'c':(118,0),'d':(119,0),'e':(120,0)}[part]
    raw=(PT6/(k+f'_{step}_{econ}.visits')).read_bytes()
    n,m,s,g=ti.wetF(hh,mode,132)
    return n,m,s,g,'grid.riders',raw
def datesPP(k,step,econ):
    z=PT6/(k+f'_{step}_{econ}.visits')
    a=np.frombuffer(z.read_bytes(),dtype=st.statetypeQ())
    return [[t,int((a['t']==t).sum())]for t in sorted(set(a['t'].tolist()))]
def racePP(k,part,step=48,econ=3,act='scan'):
    n,m,s,g,field,raw=setupRG(k,part,step,econ)
    tag=k+f'_{step}_{econ}'
    r=PT6/(tag+'_'+part+'.score')
    v=PT6/(tag+'.visits')
    if act=='read':out=r.read_bytes()
    else:
        before=time.monotonic()
        need(act!='scan'or not r.exists(),'new')
        with tempfile.TemporaryDirectory(dir=PT6)as tmp:
            p=Path(tmp);file=p/'grid';file.write_bytes(g.encode());(p/field).write_bytes(raw)
            b=chan.hall.compile(p,s)
            try:
                text=wsl('/usr/bin/prlimit','--as=9700000000','--',b,file,str(n),str(m),'0','-','-',timeout=498)
                out=text.encode()
            except(subprocess.CalledProcessError,subprocess.TimeoutExpired)as er:
                note=PT6/f'flag-{tag}-{part}-{time.time_ns()}.txt'
                note.write_text(str(er)+'\n'+str(er.stderr)+'\n'+str(er.stdout),encoding='utf8')
                print(note.name,str(er.stderr)[:201],str(er.stdout)[-123:],flush=True)
                raise
            if part=='h':depositH(v,(p/'grid.riders').read_bytes(),act=='scan')
            depositH(r,out,act=='scan')
            print(tag,part,round(time.monotonic()-before,1),'rows',len(raw)//64,out.splitlines()[-1],datesPP(k,step,econ) if part=='h' else '',flush=True)
    title=out.decode().splitlines()[-1];need(title.startswith('Cleared '),'all-day')
    if part!='h':need(title.endswith('terminal 0'),'charged')
    elif act!='scan':
        need(all(117<=w<=120 for w,c in datesPP(k,step,econ))and int(title.split()[-1])==v.stat().st_size//64,'dated')
    src=PS6/(tag+'_'+part+'.cc')
    if act!='scan':depositH(src,s.encode(),act=='mark')
    return dict(tag=tag,part=part,src=digestH(s.encode()),raw=digestH(raw),grid=digestH(g.encode()),
        field=field,bill=digestH(out),days=n,observed=sh(v)if part=='h'else None,summary=title)
if __name__=='__main__':
    k,step,econ=sys.argv[2:5];step=int(step);econ=int(econ)
    for part in sys.argv[5]:racePP(k,part,step,econ,sys.argv[1])
~~~~~~

<a id="src-pseal-py"></a>
## pseal.py

[回到本节](README.md)

~~~~~~python
"""A replacement for the 6a→6b transfer in Foundry. Before K and after
the same two motor deadlines no new numerical claim is needed."""
import parapet
from pnegative import *
from pregatta import *
from fnumber import programClockF
ORDER=('dawn','cusp','bar','zap','rose','dive','spear','t110')
BINARIES=('coin0b','coin1b','coin2b','bell0b','bell1b','bell2b','arch0b','arch1b','tower1b')
def oldCA():
    need(sh(P/'casement6/certificate.json')=='794df706d7667ec99ca28e12375d8e88dda073b561a7851c248cee13a82a37c3','chronology')
    return cert('casement6')
def sourcesPP():
    x=oldCA();f=cert('foundry6')
    need(sh(FD/'certificate.json')==x['parents']['foundry6']=='72ae7e50ede3c651f7e1101c6f94786fbc7c2d09cbf8bb9821f9990f97981a68','reference')
    sel=['casement6','foundry6','arbor6','derrick7','dovetail5','vault6','portico6','windlass8','quarry6']
    for k in ('foundry6','casement6'):
        for name,ref in cert(k)['files'].items():need(sh(P/k/name)==ref,'sealed '+name)
    for k,r in f['parents'].items():need(sh(P/k/'certificate.json')==r,'earlier '+k)
    file=ROOT/'fork1/race_resume/result.json';d=read(file)
    need(x['recorded']==sh(file)and d['valid']and d['recorded_from_start']and d['completed']and
         [d[k]for k in ('map','side','slot','native_ticks_100ns','paid_game_ticks')]==
         ['Celeste/1-ForsakenCity','A',14,490790000,2887],'upper')
    return {k:sh(P/k/'certificate.json')for k in sel}
def prePP():
    a=cert('foundry6');p=issuedF('panel6b','read')
    need(p==a['passage']['panel6b']and p['rule']==[0,116,'','',6,6,0,''],'scope')
    schema=legacyPP()
    need(schema['conversions']==list(BINARIES),'receipt processors')
    for t in (54,66):
        need(schema['rows'][t]['source']==p['outputs']['panel6b-cut-'+str(t)],'origin')
    # Year and static invoices were made before the contested transfer.
    yr=gzip.decompress((FS/'year.gz').read_bytes())
    need(len(yr)==633678*64 and a['motion']['north']['source']==digestH(yr),'origin')
    terms={}
    for k in ('tempH0','tempV0','tempH','tempV'):
        v=a['contracts']['probes'][k]
        buf=gzip.decompress((FS/(k+'.demand.gz')).read_bytes())
        need(v['sales']==digestH(yr) and digestH(buf)==v['sketch'] and len(buf)==v['failures']*64,'outstanding')
        z=np.frombuffer(buf,dtype=st.statetypeQ())
        terms[k]=[len(z),int(max(z['t'])),v['formula']]
    need(terms['tempH'][1]==112 and terms['tempV'][1]==114,'coverage 115..116')
    need(a['static']['endH']['summary']['terminal']==a['static']['endV']['summary']['terminal']==0,'117+')
    need(a['motion']['north']['outlets']==145446 and a['motion']['tone']['outlets']==0,'early motor')
    need(json.loads(json.dumps(programClockF()))==a['conditions']['clock'],'timed response')
    # Count all raw states, not only those in a particular first page.
    return dict(panel=p,legacy=schema,orders=terms,interface=homomorphism(),late=a['conditions']['clock'])
def carriedPP(act):
    x={}
    for k in ORDER:
        cfg=PROGS[k];z,n,prior,readrate,out,style,j,claim,absstop,supply,bits=cfg
        need(prior in x or prior=='panel6b','order')
        need(prior not in BINARIES and z in (0,66)and n<=114,'scope')
        if z==0:
            need(n==66 and claim in x and supply==''and absstop==114 and bits&16,'early sale')
        else:
            need(supply=='panel6b'or supply in x,'entry')
            if k in ('rose','spear'):need(claim=='ta'and bits&32 and n==114,'match')
            else:need(claim=='' and n in (110,114),'all')
        if prior!='panel6b':
            v=x[prior]['cfg'];need(readrate%v[4]==0 and z>=v[0]and n<=v[1],'calendar')
        x[k]=issuedPP(k,act)
    need(x['spear']['fields'][-1]==189799 and x['bar']['fields'][-1]==11716656 and x['dive']['fields'][-1]==1290623,'release')
    return x
def motionsPP(act):
    y=portPPData('spear')
    need(len(y)==132937 and min(y['t'])==105 and max(y['t'])==112,'real dates')
    data={k:racePP('spear',k,48,3,act)for k in 'hvabcde'}
    stages=datesPP('spear',48,3)
    need(stages==[[117,78],[118,1893],[119,7479],[120,15889]],'paid first triggers')
    # Links to independently frozen mechanics, not the obsolete inputs.
    for k,b in zip('hvabcde',('relay','silent','vow','echo','d118','d119','d120'),strict=True):
        old=cert('foundry6')['motion'][b];new=data[k]
        need(old['program']==new['src']and old['grid']==new['grid']and old['n']==new['days'],'same rules '+k)
    cost={'h':117,'v':133}
    return dict(reissue=digestH(y.tobytes()),size=len(y),arms=data,visits=stages,minima=cost)
def pricePP():
    x=oldCA();b=x['bill']
    need(b['first5']==627 and b['fiveK']==319 and b['firstK']==946 and b['K9']==743,'inliers')
    need(cert('derrick7')['bill']['K9']==743 and cert('arbor6')['bill']['K9']==735,'gate')
    need(min(x['arms'][0])==936 and min(x['arms'][1])==968 and b['first9']==1689,'relay')
    need(b['lower']==2625 and b['west']==2657 and b['gap']==262 and not b['optimal'],'same charges')
    return dict(prior=b,bill=b,official=x['official'],recorded=x['recorded'],arms=x['arms'],joint=x['joint'],gameAdvanced=False)
if __name__=='__main__':
    print(pricePP()['bill'],len(sourcesPP()),flush=True)
    print(prePP()['orders'],flush=True)
    print(motionsPP('read')['visits'],flush=True)
~~~~~~

<a id="src-rescue-py"></a>
## rescue.py

[回到本节](README.md)

~~~~~~python
"""Audit of Foundry's movement field interchange. Run a supplier
on the broad interpretation. Never change an upstream file."""
from parapet import *
def loosen(s):
    # Unresolved early bit: nonzero may mean a true ClimbHop; even zero
    # could coexist with a left refund from the right wall.
    return chan.inject(s,'        src->put(address(x,y,q,a,0),a,0);cnt++;',r'''        a.hop=a.hop?2:1;
        src->put(address(x,y,q,a,0),a,0);cnt++;''')
def inspectPP(tag,k,fn=loosen,head=(),act='probe',limit=510):
    need(BOOK[k][2]=='panel6b','a relay')
    dat=readF6(k+'.dat')
    n,m,old,g,raw,ask,mask=piecesF(k)
    need(old.encode()==(CR/(k+'.cc')).read_bytes(),'pinned')
    src=fn(old)
    base=PT6 if act=='probe'else PS6
    dst=base/(tag+'.report')
    if act=='read':txt=dst.read_bytes()
    else:
        need(not dst.exists()or act=='test','preserve diagnostic')
        dt=time.monotonic()
        with tempfile.TemporaryDirectory(dir=PT6)as a:
            d=Path(a);p=d/'ground';p.write_bytes(g.encode())
            (d/'ground.origin').write_bytes(raw)
            if ask:(d/'ground.ask').write_bytes(ask)
            if mask:(d/'mask').write_bytes(mask)
            (d/'warrant').write_bytes(dat)
            b=chan.hall.compile(d,src)
            try:
                tx=wsl('/usr/bin/prlimit','--as=10500000000','--',b,p,str(n),str(m),'0',d/'warrant','-',d/'mask'if mask else '-',timeout=limit)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as exc:
                log=PT6/f'incident-{tag}-{time.time_ns()}.txt'
                log.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
                print(log.name,str(exc.stderr)[:304],str(exc.stdout)[-160:],flush=True)
                raise
            txt=tx.encode()
            print(tag,round(time.monotonic()-dt,1),tx.splitlines()[-1],flush=True)
    depositH(dst,txt,act in ('probe','mark'))
    lines=txt.decode().splitlines()
    need(lines[0].startswith('Initial ')and len(lines)==n+2 and lines[-1].startswith('Cleared '),'report')
    if act!='probe':depositH(base/(tag+'.cc'),src.encode(),act=='mark')
    return dict(label=k,src=digestH(src.encode()),raw=digestH(raw),tape=digestH(dat),board=digestH(g.encode()),
        ask=digestH(ask),mask=digestH(mask),report=digestH(txt),count=lines[-1])
if __name__=='__main__':
    for s in sys.argv[2:]:inspectPP(*s.split(':'),act=sys.argv[1])
~~~~~~

<a id="src-verify-parapet-py"></a>
## verify_parapet.py

[回到本节](README.md)

~~~~~~python
"""A non-overwriting erratum. The previous physical include/exclude
interface is replaced; it is NOT made correct by authenticating it."""
import parapet
from pseal import *
def inputsPP():
    docs=[p for p in PP6.iterdir()if p.is_file()and p.suffix in ('.md','.py','.lean','.log')]
    docs.extend(sorted(PS6.iterdir()))
    for k in ORDER:
        docs.extend(PT6/(k+'.'+s)for s in ('dat','json','chk'))
        for bit,ext in [(16,'outgoing'),(32,'port')]:
            if PROGS[k][10]&bit:docs.append(PT6/(k+'.'+ext))
    docs.extend(PT6.glob('spear_48_3*'))
    docs.extend(PT6.glob('incident-*.txt'))
    logs=['restore0','restore1','spear','spear2','rH','rH2','breakPP','check0','check1','check2','check3','check4','checkZ','checkT','checkMo']
    docs.extend(PT6/(k+'.log')for k in logs)
    return {p.relative_to(PP6).as_posix():sh(p)for p in sorted(docs)}
def buildPP(mode):
    act='test' if mode=='check' else 'read'
    path=PP6/'certificate.json'
    need(mode!='write' or not path.exists(),'immutable')
    edges=inputsPP();anc=sourcesPP()
    old=prePP();cost=pricePP()
    logic=chan.panes.proofs(False,PP6,'Pass.lean','Parapet');need(len(logic)==23,'claims')
    print('inherit',cost['bill']['lower'],old['orders']['tempV'],len(logic),flush=True)
    # The contested bridges of Foundry are deliberately NOT run to supply
    # labels. The one valid panel can be regenerated independently.
    if act=='test':need(issuedF('panel6b','check')==old['panel'],'independent origin')
    transfer=carriedPP(act)
    controls=negativePP(act)
    motion=motionsPP(act)
    need(motion['minima']=={'h':117,'v':133} and len(motion['arms'])==7,'replacement obligations')
    print('coverage',sum(t['fields'][0]for t in transfer.values()),motion['size'],motion['visits'],controls,flush=True)
    need(edges==inputsPP()and anc==sourcesPP(),'substantiation')
    data=dict(parents=anc,files=edges,**cost,pre=old,transfers=transfer,controls=controls,motion=motion,logic=logic)
    if mode!='preview':
        keep(path,data,mode=='write');print(sh(path),flush=True)
if __name__=='__main__':
    need(sys.argv[1:] in ([],['--write'],['--preview'],['--check']),'command')
    buildPP('read'if len(sys.argv)==1 else sys.argv[1][2:])
~~~~~~
