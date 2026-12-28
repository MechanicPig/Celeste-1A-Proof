# casement6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Casement.lean](Casement.lean)

- [Bits.lean](#src-bits-lean)
- [cabank.py](#src-cabank-py)
- [cabid.py](#src-cabid-py)
- [cacharge.py](#src-cacharge-py)
- [caclearing.py](#src-caclearing-py)
- [cadive.py](#src-cadive-py)
- [caextra.py](#src-caextra-py)
- [cameo.py](#src-cameo-py)
- [canyon.py](#src-canyon-py)
- [caplate.py](#src-caplate-py)
- [caprice.py](#src-caprice-py)
- [caproof.py](#src-caproof-py)
- [casebill.py](#src-casebill-py)
- [casement.py](#src-casement-py)
- [cashistory.py](#src-cashistory-py)
- [casouq.py](#src-casouq-py)
- [caspeed.py](#src-caspeed-py)
- [casplits.py](#src-casplits-py)
- [castable.py](#src-castable-py)
- [castle.py](#src-castle-py)
- [catap.py](#src-catap-py)
- [catariff.py](#src-catariff-py)
- [cavel.py](#src-cavel-py)
- [verify_casement.py](#src-verify-casement-py)

<a id="src-bits-lean"></a>
## Bits.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 12000000
namespace Casement

-- A terminal label sees the maximum of all offered lower bounds.
-- No equality, or best explanation, of its parents is needed.
theorem merged (a b c : Nat) (h : max a b ≤ c) : a ≤ c ∧ b ≤ c := by omega
theorem carried (due : Nat → Nat) (i n : Nat)
    (s : ∀ j, j < n → due j ≤ due (j+1)) (h : i ≤ n) : due i ≤ due n := by
  induction n with
  | zero =>
    have e : i = 0 := by omega
    rw [e]; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : i = n+1
    · rw [e]; exact Nat.le_refl _
    · have h' : i ≤ n := by omega
      have a := ih (by intro j hj; exact s j (by omega)) h'
      have b := s n (by omega)
      omega
theorem invoice (due estimate : Nat → Nat) (i n cutoff stop : Nat)
    (s : ∀ j, j < n → due j ≤ due (j+1))
    (p : ∀ j, j ≤ n → estimate j ≤ due j)
    (last : due n ≤ stop) (budget : stop ≤ cutoff)
    (h : i ≤ n) : estimate i ≤ stop ∧ estimate i ≠ cutoff+1 := by
  have a := carried due i n s h
  have b := p i h
  omega
theorem noColour (flag : Nat → Prop) (n : Nat)
    (s : ∀ j, j < n → flag j → flag (j+1))
    (z : ¬flag n) : ∀ j, j ≤ n → ¬flag j := by
  induction n with
  | zero =>
    intro i h
    have e : i = 0 := by omega
    rw [e]
    exact z
  | succ n ih =>
    intro i h
    by_cases e : i = n+1
    · rw [e]; exact z
    · exact ih (by intro j hj; exact s j (by omega)) (fun hn => z (s n (by omega) hn)) i (by omega)
theorem window (root alarm n : Nat) (x : n ≤ root) (y : root ≤ alarm)
    (z : alarm ≤ n) : n = alarm := by omega
theorem pureWindow (n : Nat) (h : n = 121 ∨ n = 125) : 69 < n - 14 := by omega
theorem plate (x : Int) (h : 1663 ≤ x) (u : x ≤ 1666) :
    x + 4 > 1640 ∧ x - 4 < 1664 := by omega
theorem noPlate (x : Int) (h : 1668 ≤ x) : x - 4 ≥ 1664 := by omega
theorem atMostEight (k : Nat) (h : k = 10 ∨ k = 11) :
    k - 3 = 7 ∨ k - 3 = 8 := by omega
-- Speeds in 1/1000 player units.  Times 60000 turns displacement
-- into these units; allow 6 on every term for the float computations.
theorem reducedRise (speed : Int)
    (h : speed ≤ -105000 + 8*15001 ∨ speed ≤ -52500 + 7*15001 ∨
       speed ≤ -52500 + 7*15001 + 7501) : speed ≤ 60100 := by omega
theorem nineFloats (v : Nat → Int) (a : -52500 ≤ v 0)
    (h : ∀ i, i < 8 → v i + 14999 ≤ v (i+1)) :
    60000 < v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 - 9*6 := by
  have h0 : v 0 + 14999 ≤ v 1 := h 0 (by decide)
  have h1 : v 1 + 14999 ≤ v 2 := h 1 (by decide)
  have h2 : v 2 + 14999 ≤ v 3 := h 2 (by decide)
  have h3 : v 3 + 14999 ≤ v 4 := h 3 (by decide)
  have h4 : v 4 + 14999 ≤ v 5 := h 4 (by decide)
  have h5 : v 5 + 14999 ≤ v 6 := h 5 (by decide)
  have h6 : v 6 + 14999 ≤ v 7 := h 6 (by decide)
  have h7 : v 7 + 14999 ≤ v 8 := h 7 (by decide)
  omega
theorem twoEnds (a b : Int) (ha : -30000 ≤ a) (hb : b ≤ 30000) :
    b - a ≤ 60000 := by omega
theorem floorDay (u v : Int) (cap : u ≤ 60100)
    (branch : v ≤ 0 ∨ (u < 0 ∧ v ≤ u+15001) ∨ v ≤ u) : v ≤ 60100 := by omega
theorem lastThree (a b c : Int) (h : a ≤ 60100)
    (h' : b ≤ 0 ∨ b ≤ a+15001) (h'' : c ≤ 0 ∨ c ≤ b+15001) :
    a+b+c+3*6 < 240000 := by omega
theorem needFive (origin target : Int)
    (o : origin ≤ 30000) (t : -30000 ≤ target) :
    240000 ≤ 5*60000+target-origin := by omega
theorem noCut (s : Int) (u : s < 240000) (l : 240000 ≤ s) : False := by omega
theorem lostIfGrant : (3*60100+6*15001 : Int) > 240000 := by decide
theorem ticketA (t : Nat) (h : ¬ t ≤ 121) : 162 ≤ t+40 := by omega
theorem ticketW (t : Nat) (h : ¬ t ≤ 125) : 166 ≤ t+40 := by omega
theorem joint (f g : Nat) (h : (157 ≤ f ∧ 162 ≤ g) ∨
    (153 ≤ f ∧ 166 ≤ g) ∨ (153 ≤ f ∧ 170 ≤ g)) : 319 ≤ f+g := by omega
theorem prefixBill (a b c : Nat) (l : 627 ≤ a) (m : 319 ≤ b) (r : 743 ≤ c) :
    946 ≤ a+b ∧ 1689 ≤ a+b+c := by omega
theorem chapter (a b : Nat) (l : 1689 ≤ a) (h : 936 ≤ b ∨ 968 ≤ b) :
    2625 ≤ a+b := by omega
theorem west (a b : Nat) (l : 1689 ≤ a) (h : 968 ≤ b) :
    2657 ≤ a+b := by omega
theorem price : 2625 * 17 = 44625 ∧ 2657*17 = 45169 ∧
    2887*17 = 49079 ∧ 2887 - 2625 = 262 := by decide
~~~~~~

<a id="src-cabank-py"></a>
## cabank.py

[回到本节](README.md)

~~~~~~python
"""Explore suffix with fixed, verified distinct frontiers, under same-date
projection. Neither a hit nor an unguided changed table is a certificate."""
from castable import *
def bankCA(opt):
    ref,ns,tag=opt.split(':');n=int(ns);bits=list(map(int,tag.split('.')))
    d=read(CAC/(ref+'.entry.json'));nn,m,s=cutCA(d['options'])
    need(n<=nn and 1<=n,'budget')
    c=chan.inject
    a,b,l,x0=bits[:4]
    # a 1/6th speed items, b 1/60th vertical speed items, l subtile groups.
    s=c(s,'    return key;',f'''    if(x>={x0}){{
        K k=a.clk;
        k=k*200+clamp((max(int(a.wr[0]),int(a.r))-520)/{a}+1,0,199);
        k=k*4+(a.r<0)+2*(a.l<0);
        k=k*3+bool(a.wr[0])+2*bool(a.wl[0]);
        k=k*4+a.i1+2*a.leg;
        k=k*32+clamp((a.d+2000)/{b}+1,0,31);
        k=k*3+(a.d>=0)+(a.u<=0);
        k=k*3+bool(a.jump)+2*bool(a.half);
        k=k*{l}+a.ay/{3601//l+1};
        k=k*{l}+a.ax/{3601//l+1};
        k=k*5+(a.ground>>1)/4;
        bool corner=(x==92||x==172||x==204);
        if(corner)k=k*4+(a.wr[3]?3:a.wr[2]?2:a.wr[1]?1:0);
        k*=0x9e3779b97f4a7c15ULL;
        key=(key&(((K(1)<<30)-1)|(~K(0)<<56)))|((k>>38)<<30);
    }}
    return key;''')
    if len(bits)>4:s=fixCA(s,bits[4:])
    return n,m,s
def fixCA(s,bits):
    c=chan.inject
    v=bits[0]
    if v&1:
        # Old Speed on F is beforeDashSpeed.X. In a given direction the
        # launched speed cannot be smaller than that positive signed value.
        s=c(s,'int mx=sign>0?a.r:a.l;',r'''int mx=sign>0?a.r:a.l;
            int lower=max(0,-int(sign>0?a.l:a.r));''')
        s=c(s,'speed(v,max(1019,mx),1018);','speed(v,max(1019,mx),max(1018,lower));')
        s=c(s,'speed(v,mul(max(1019,mx)),1221);','speed(v,mul(max(1019,mx)),max(1221,-mul(-lower)));')
        s=c(s,'speed(v,max(1440,mx),1440);','speed(v,max(1440,mx),max(1440,lower));')
    if v&2:
        s=c(s,'if((mode&8192)&&d&&!a.refund){','if(d&&!a.refund){')
    return s
def directCA(k,t,opt,fn=bankCA,plain=False):
    n,m,s=fn(opt);ref=opt.split(':')[0];b=recordsCA(ref,t)
    z=valCA(t,b)
    t0=time.perf_counter();prog=bound10(s,True)
    out=CAT/(k+'.out')
    need(not out.exists(),'occupied')
    prog=chan.inject(prog,'    if(support.empty()||parent){','    if(parent){')
    prog=chan.inject(prog,'    tally(parent);exits++;','    ++gauge[0];gauge[1]=1;tally(parent);exits++;')
    prog=chan.inject(prog,'    census(0,x);','    ;')
    prog=chan.inject(prog,'    if(x>=93)census(1,x);','    ;')
    with tempfile.TemporaryDirectory(dir=CAT)as temp:
        p=Path(temp);grid=p/'g';grid.write_bytes(pinGrid().encode());first=p/'v';first.write_bytes(z)
        lens=p/'prior';lens.write_bytes(cropPin(gzip.decompress((CAC/(ref+'.gz')).read_bytes()),n))
        exe=chan.hall.compile(p,prog)
        try:
            tx=wsl(exe,grid,str(n),str(m),'0','-',('-' if plain else lens),str(t+1),str(n),first,p/'unused',timeout=448)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            (CAT/f'fail-{k}.log').write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print('ERROR',str(err.stderr)[:158],str(err.stdout)[-103:],flush=True);raise
        out.write_bytes(tx.encode())
    r=[list(map(int,l.split()))for l in tx.splitlines()[:-1]]
    print(k,opt,t,len(b),round(time.perf_counter()-t0,2),max(max(a[1:5])for a in r),[(a[0],a[5]) for a in r if a[6]],tx.splitlines()[-1],flush=True)
if __name__=='__main__':
    for x in sys.argv[1:]:
        k,t,opt=x.split(':',2);directCA(k,int(t),opt)
~~~~~~

<a id="src-cabid-py"></a>
## cabid.py

[回到本节](README.md)

~~~~~~python
import casement
from castle import *
def packet(t,opt,lease=leaseCA,fn=beamCA):
    rate,ns,tag=opt.split(':');ref,tar,chart=lease(rate,int(ns),t)
    n,m,s=fn(ref+':'+ns+':'+tag)
    return n,m,s,tar,chart
thebid={'hotA':'rateA:121:12.720.3.3.1540.92.3','hotW':'rateW:125:12.720.3.3.1540.92.3'}
def bidcheck(k,act,bad=0,lease=leaseCA):
    opt=thebid[k]
    return clockcheck(k,69,opt,act,bad=bad,parcel=packet(69,opt,lease))
def rentCA(k,n,t):
    rate,ns,tag=thebid[k].split(':')
    ref,a,z=leaseCA(rate,int(ns),69)
    b=np.frombuffer(a,offset=8,dtype=stride)
    f=(CAT/(k+'.offers')).read_bytes()
    p,d=openprice(f,len(b),int(ns),69)
    need(t==69 and n<=int(ns),'date')
    return ref,valCA(69,b[p<=n]),mapprice(d,n)
if __name__=='__main__':
    for k in sys.argv[2:]:bidcheck(k,sys.argv[1])
~~~~~~

<a id="src-cacharge-py"></a>
## cacharge.py

[回到本节](README.md)

~~~~~~python
"""Price a boundary inside an already proven time budget. The prices are
per incoming row, not per cell, and are charged again by a forward pass."""
from casement import *
from castle import *
def proCA(k,t,opt,fn=beamCA,mode='rate'):
    rate,ns,tag=opt.split(':')
    ref,tar,chart=leaseCA(rate,int(ns),t)
    n,m,s=fn(ref+':'+ns+':'+tag)
    basis='''def f(first,nxt,mk,prog):
    return lambda arg:(first,nxt,mk)'''
    def source(o):return n,m,s
    dat=np.frombuffer(tar,offset=8,dtype=stride)
    # Source substitutions are only for untrusted exploration.
    h=inspect.getsource(vel)
    h=h.replace('bank=recordsCA(ref,t0)','bank=dat').replace('cropPin(gzip.decompress((CAC/(ref+\'.gz\')).read_bytes()),n)','chart')
    dl={**globals(),'dat':dat,'chart':chart}
    exec(h,dl)
    return dl['vel'](k,t,opt,source)
def describeCA(k,rate,t,n):
    ref,tar,chart=leaseCA(rate,n,t)
    b=np.frombuffer(tar,dtype=stride,offset=8)
    p,d=readprice(k,len(b),n,t);x,g,q=uqCA(b);u=np.maximum(b['r'],b['wr'])/6
    for j in range(int(p.min()),n+1):
        a=p<=j
        print(k,j,int(a.sum()),'charged',int(b['charged'][a].sum()),'vel minmax',round(min(u[a]),2),round(max(u[a]),2),'speed/date relation',flush=True)
        for x0 in range(1370,1440,5):
            v=a&(x>=x0)&(x<x0+5)
            if v.any():print(x0,int(v.sum()),min(g[v]),max(g[v]),round(min(u[v]),2),round(max(u[v]),2))
if __name__=='__main__':
    for a in sys.argv[1:]:
        k,t,opt=a.split(':',2);proCA(k,int(t),opt)
        z=opt.split(':');describeCA(k,z[0],int(t),int(z[1]))
~~~~~~

<a id="src-caclearing-py"></a>
## caclearing.py

[回到本节](README.md)

~~~~~~python
import casement
from canyon import *
def loadpay(k):
    return gzip.decompress((CAC/(k+'.quotes.gz')).read_bytes())
def lscan(k,n,t,load=loadpay):
    ref={'rateA':'awake','rateW':'night'}[k]
    N=123 if ref=='awake' else 127
    a=recordsCA(ref,t)
    order=len(recordsCA(ref,51))
    r,d=openprice(load(k),order,N,51)
    need(n<=N and t>=51 and t<n,'epoch')
    mask=mapprice(d,n)
    if t==51:b=a[r<=n]
    else:
        u,p=d[t]
        b=a[selectCA(a,u[p<=n])]
    return ref,valCA(t,b),mask
def oscan(k,n,t,load=loadpay,contract=thebid):
    f=FunctionType(bandCA.__code__,dict(bandCA.__globals__,thebid=contract),bandCA.__name__,bandCA.__defaults__)
    ref,p,b=f(k,n,load)
    need(t in (42,51),'earlier')
    a=recordsCA(ref,t);a=a[selectCA(a,p[t-1])]
    return ref,valCA(t,a),encodedCA(p)
def route(k,v=None,source=loadpay):
    if k.startswith('rate'):
        ref='awake'if k=='rateA'else 'night'
        opt=ref+':'+('123'if k=='rateA'else '127')
        return 51,opt,None
    t=69 if k in thebid or k in extended else 42
    opt={**thebid,**rapid,**extended,**plus}[k]
    if v!=None:
        a=opt.split('.');a[6]=str(v);opt='.'.join(a)
    if t==69:
        lease=lambda *args:lscan(*args,load=source)
        fn=beamCA
    else:
        contract=extended if k in plus else thebid
        lease=lambda *args:oscan(*args,load=source,contract=contract)
        fn=shelfCA if k in plus else floorCA
    return t,opt,packet(t,opt,lease,fn)
def trybank(k,v=None,act='pilot',load=loadpay,bad=0):
    t,opt,p=route(k,v,load)
    return clockcheck(k,t,opt,act,bad=bad,parcel=p)
def simulate(k,v=1):
    # Same data as the baseline, only changing the physical rules being priced.
    t,opt,p=route(k,v,lambda s:(CAT/(s+'.offers')).read_bytes())
    alias=k+'rel'+str(v)
    src=(CAT/(k+'.rate')).read_bytes()
    yl.depositH(CAT/(alias+'.rate'),src,True)
    return clockcheck(alias,t,opt,'pilot',parcel=p)
if __name__=='__main__':
    mode=sys.argv[1]
    for k in sys.argv[2:]:
        if mode=='control':simulate(k)
        else:trybank(k,None if k.startswith('rate')else int(mode.split('.')[1]),mode.split('.')[0])
~~~~~~

<a id="src-cadive-py"></a>
## cadive.py

[回到本节](README.md)

~~~~~~python
"""Same bound passed to the next contact. Start from a paid boundary,
run the same three-phase closure and hand out prices, not trajectories."""
import casement
from cameo import *
import tempfile
def proposeCA(k,t,opt,order):
    n,m,src,tar,chart=order
    program=velCode(src,t);post=CAT/(k+'.out');lens=CAT/(k+'.rate')
    need(not post.exists()and not lens.exists(),'new bid')
    dates=[t,*[x for x in filtersPin(n)if t<x<n],n];now=time.monotonic()
    heads=[];tails=[];rows=[]
    with tempfile.TemporaryDirectory(dir=CAT)as tmp:
        p=Path(tmp);a=p/'g';a.write_bytes(pinGrid().encode());pending=p/'ledger'
        exe=chan.hall.compile(p,program)
        prior=p/'prior';prior.write_bytes(chart);(p/f'x{t}').write_bytes(tar)
        for l,r in zip(dates,dates[1:]):
            need(shutil.disk_usage(tmp).free>4000*2**20,'space')
            try:output=wsl(exe,a,str(n),str(m),'0',pending,prior,str(l+1),str(r),p/f'x{l}',p/f'x{r}',timeout=448)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as ex:
                log=CAT/f'miss-{k}-{time.time_ns()}.log'
                log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
                print(log.name,str(ex.stderr)[:187],str(ex.stdout)[-151:],flush=True)
                raise
            join10(rows,rowset10(output,l,r))
            if r<n:need((p/f'x{r}').stat().st_size==8+64*rows[-1][4],'transfer')
            (p/f'x{l}').unlink()
            for line in output.splitlines():
                if line.startswith('Goal '):heads.append(line)
                if line.startswith(('V ','root ')):tails.append(line)
            tot=sum(q.stat().st_size for q in p.glob('g.shard*'))
            print(k,l+1,r,rows[-1][4],tot//2**20,round(time.monotonic()-now,1),len(heads),flush=True)
        need(len(tails)==n-t+1 and tails[-1].startswith('root '),'all reverse slices')
        packed='\n'.join([' '.join(map(str,r))+' 'for r in rows]+heads+tails)+'\n'
        pending.rename(lens)
        post.write_bytes(packed.encode())
    buf=lens.read_bytes()
    count=struct.unpack_from('<II',tar)[1]
    print('proposal',k,heads[:1],tails[-1],len(buf),collections.Counter(buf[:count]).most_common(14),flush=True)
    need(len(list(yl.pagesH(buf[count:])))==n,'dates')
flts='12.720.3.3.1540.95.3.1.16'
rapid={'specA':'hotA:121:'+flts,'specW':'hotW:125:'+flts}
def scalar(k,act,t=42,lease=issuerCA):
    opt=rapid[k];parcel=packet(t,opt,lease,floorCA)
    if act=='offer':return proposeCA(k,t,opt,parcel)
    return clockcheck(k,t,opt,act,parcel=parcel)
if __name__=='__main__':
    for k in sys.argv[2:]:scalar(k,sys.argv[1])
~~~~~~

<a id="src-caextra-py"></a>
## caextra.py

[回到本节](README.md)

~~~~~~python
import casement
from cadive import *
extended={'moreA':'rateA:122:12.720.3.3.1540.92.3','moreW':'rateW:126:12.720.3.3.1540.92.3'}
def extra(k,op):
    opt=extended[k]
    parcel=packet(69,opt)
    if op=='offer':return proposeCA(k,69,opt,parcel)
    return clockcheck(k,69,opt,op,parcel=parcel)
if __name__=='__main__':
    for k in sys.argv[2:]:extra(k,sys.argv[1])
~~~~~~

<a id="src-cameo-py"></a>
## cameo.py

[回到本节](README.md)

~~~~~~python
"""Reify the payment conditions at active-day cutoffs. Includes optional
early assertions about the first takeoff (see PROOF for the usable ones)."""
import casement
from cabid import *
def code_stamp(b):
    x,g,q=uqCA(b);c=b['clk'].astype('<i4')
    a=np.where(q<=2,q+73*((q<=1)&(b['mark']>0)),3+(q.astype('i4')-3)*10+c-1)
    return (x-1280+((1240-g)<<9)+(a<<17)).astype('<u4')
def bandCA(k,n,load=None):
    def one(label,origin,limit,length):
        return openprice((load or (lambda s:(CAT/(s+'.offers')).read_bytes()))(label),length,limit,origin)
    rate,ns,tag=thebid[k].split(':');ref={'rateA':'awake','rateW':'night'}[rate]
    need(k[-1]==rate[-1] and rate in ('rateA','rateW'),'family mismatch')
    m=123 if ref=='awake'else 127;N=int(ns)
    need(n<=N,'scope')
    public=masksCA(ref)[:n]
    a=recordsCA(ref,51);p,d=one(rate,51,m,len(a))
    public[50]=np.unique(code_stamp(a[p<=n]))
    for j in range(52,n):
        u,fee=d[j]
        public[j-1]=u[fee<=n]
    b=recordsCA(ref,69);b=b[selectCA(b,public[68] if n==N else d[69][0][d[69][1]<=N])]
    price,more=one(k,69,N,len(b))
    # Sufficient through the requested n, which can be below the full priced horizon.
    hot=b[price<=n];public[68]=np.unique(code_stamp(hot))
    for j in range(70,n):
        u,fee=more[j]
        public[j-1]=u[fee<=n]
    public[n-1]=np.empty(0,'<u4')
    return ref,public,hot
def encodedCA(p):
    return b''.join(struct.pack('<I',len(u))+u.astype('<u4').tobytes()for u in p)
def issuerCA(k,n,t):
    ref,p,b=bandCA(k,n)
    need(1<=t<69,'date')
    a=recordsCA(ref,t)
    a=a[selectCA(a,p[t-1])]
    return ref,valCA(t,a),encodedCA(p)
def floorCA(opt):
    ref,ns,tag=opt.split(':')
    # field 8=physical changes, field 9=early grouping
    prm=list(map(int,tag.split('.')))
    n,m,s=beamCA(opt)
    c=chan.inject
    v,h=prm[7:9]
    if v&1:
        s=c(s,'    pose(x,f,q,a);',r'''    // On the way from the shelf to the first tower there is
    // no reachable LedgeBlocker where F would snap to the solid.
    if(q==F&&x>=20&&x<=67&&f>=118&&f<=120&&!(a.ground&1)){
        req(rock(x,f+3)&&at(x,f).snap,"shelf");
    }else pose(x,f,q,a);''')
    if h:
        s=c(s,'    return key;',f'''    if(day<=69&&x<95&&y<=131){{
        const int h={h};
        int v=max(int(a.r),int(a.wr[0]));
        K k=clamp((v-990)/((v>=1520)?h:75)+1,0,1023);
        k=k*4+bool(a.wr[0])+2*bool(a.wl[0]);
        k=k*4+(a.r<0)+2*(a.l<0);
        k=k*13+a.clk;
        k=k*3+(a.d>=0)+(a.u<=0);
        k=k*3+bool(a.jump)+2*bool(a.half);
        k=k*4+a.i1+2*a.leg;
        k=k*2+bool(a.attack);
        if(v>1470){{
            k=k*4+a.ay/901;
            k=k*3+a.ax/1201;
            k=k*4+(a.wr[3]?3:a.wr[2]?2:a.wr[1]?1:0);
        }}
        k*=0x9e3779b97f4a7c15ULL;
        key=(key&(((K(1)<<30)-1)|(~K(0)<<56)))|((k>>38)<<30);
    }}
    return key;''')
    return n,m,s
if __name__=='__main__':
    for x in sys.argv[1:]:
        k,t,opt=x.split(':',2);charged(k,int(t),opt,fn=floorCA,lease=issuerCA,hist=int(k.startswith('h')))
~~~~~~

<a id="src-canyon-py"></a>
## canyon.py

[回到本节](README.md)

~~~~~~python
import casement
from caextra import *
def moreCA(k,n,t):
    prior=FunctionType(bandCA.__code__,dict(bandCA.__globals__,thebid=extended),bandCA.__name__,bandCA.__defaults__)
    ref,p,b=prior(k,n)
    need(1<=t<69,'date')
    a=recordsCA(ref,t)
    a=a[selectCA(a,p[t-1])]
    return ref,valCA(t,a),encodedCA(p)
def shelfCA(opt):
    n,m,s=floorCA(opt)
    c=chan.inject
    # The old room also can have x <=332 and y=112; the condition
    # below is restricted to the new room, on the uninterrupted rock slab.
    s=c(s,'q==F&&x>=20&&x<=67&&f>=118&&f<=120&&!(a.ground&1)',
    'q==F&&((x>=20&&x<=67&&f>=118&&f<=120)||(inlet&&x>=340&&x<=363&&f>=110&&f<=112))&&!(a.ground&1)')
    s=c(s,'    return key;',r'''    if(x>=330){
        K k=a.clk;
        k=k*4+(a.leg*2+a.i1);
        k=k*4+bool(a.jump)+2*bool(a.half);
        k=k*3+(a.u<=0)+(a.d>=0);
        k=k*60+clamp((a.d+7000)/360,0,59);
        k=k*50+clamp((a.r-660)/36,0,49);
        k=k*17+(a.ground>>1);
        k=k*6+a.ay/601;
        k=k*3+a.ax/1201;
        k*=0x9e3779b97f4a7c15ULL;
        key=(key&(((K(1)<<30)-1)|(~K(0)<<56)))|((k>>38)<<30);
    }
    return key;''')
    return n,m,s
plus={'lipA':'moreA:122:'+flts,'lipW':'moreW:126:'+flts}
def firstplus(k,opt=None,t=42,act='offer'):
    opt=opt or plus[k];arg=packet(t,opt,moreCA,shelfCA)
    if act=='offer':return proposeCA(k,t,opt,arg)
    return clockcheck(k,t,opt,act,parcel=arg)
if __name__=='__main__':
    for k in sys.argv[2:]:firstplus(k,act=sys.argv[1])
~~~~~~

<a id="src-caplate-py"></a>
## caplate.py

[回到本节](README.md)

~~~~~~python
"""Common forced 13-update tail. This file checks discrete prerequisites
and rounding slack; the C# containment is set out in CUT.md."""
import casement
from caclearing import *
from fractions import Fraction as R
def geometryCA():
    v=cert('linchpin6')['geometry']
    need(v['grid']==yl.digestH(pinGrid().encode()) and v['plate']==[1620,1667],'western edge')
    _,city,_,_=chan.atlas()
    boxes={};snap={}
    for k in ('6','6a'):
        a=city[k];r=read(b9.m.game(k))
        row=r['tracker']['components']['Celeste.LedgeBlocker']
        labels=[r['entities'][j]['type']for j,_ in row]
        need(labels==['Celeste.Spikes']*(7 if k=='6'else 2),'ledges')
        needle=[(z['x'],z['y'],z['type'])for z in a['entities']if z['type'].startswith('spikes')]
        need(len(needle)==len(row),'spikes')
        m=r['solids'];l,h=m['origin'];layers=m['rows']
        def rock(x,g):
            return layers[(-g-h)//8][(x-l)//8]!='0'
        if k=='6':
            need(all(x>=1376 for x,y,b in needle),'clear at launch')
            need(all(any(rock(x,1120)for x in range(X-4,X+4))for X in range(1300,1348)),'shelf top')
            need(not any(rock(x,g) for x in range(1296,1351)for g in range(1121,1140)),'shelf space')
            need(not any(1296<=j['x']<=1351 and -1145<=j['y']<=-1104 for j in a['entities']if j['type']=='jumpThru'),'shelf slat')
            snap[k]=[1300,1347,1120]
        else:
            need(a['x']==1616 and all(x>=1664 and (x>=1736 or y>=-1080) for x,y,b in needle),'upper spikes')
            boards=[(e['x'],e['width'],-e['y'])for e in a['entities']if e['type']=='jumpThru']
            need(sorted(boards)==[(1640,24,1128),(1664,32,1080),(1816,40,1136)],'boards')
            cells=[X for X in range(1620,1681)if any(rock(x,1128) for x in range(X-4,X+4))]
            over=[X for X in range(1620,1681)if X+4>1640 and X-4<1664]
            need(cells==list(range(1620,1644))and over==list(range(1637,1668))and
                set(cells+over)==set(range(1620,1668)),'exact support')
            # Fall starts on a 24-pixel rock followed by the boarding slat.
            need(not any(rock(x,g) for x in range(1616,1683)for g in range(1129,1144)),'sky')
            need(not any(rock(x,g) for x in range(1640,1683)for g in range(1117,1129)),'chute')
            snap[k]=[cells[0],cells[-1],over[0],over[-1],1128]
        boxes[k]=[len(row),needle,sh(b9.m.game(k))]
    return dict(grid=v['grid'],labels=boxes,snap=snap)
def plateCA(k):
    clock=read(CAC/(k+'.clock'))
    n,t=clock['n'],clock['t']
    need((k,n)in [('specA',121),('specW',125)] and t==42,'label')
    packed=loadpay(k);need(yl.digestH(packed)==clock['costs'],'prices file')
    size=sum(r[1]for r in clock['rates'])
    p,d=openprice(packed,size,n,t)
    need(int(p.min())==n and np.any(p==n),'deadline')
    # Bounds for the joint tail of both arms, latest update first.
    bands=[None,(1671,1676,1125,1125,[0]),(1668,1671,1126,1127,[0]),
        (1663,1666,1128,1128,[0]),(1658,1661,1128,1130,[0]),
        (1653,1656,1129,1130,[0]),(1648,1651,1129,1131,[0]),
        (1644,1646,1130,1131,[0]),(1639,1641,1130,1131,[0]),
        (1634,1636,1129,1130,[0]),(1628,1631,1129,1130,[0]),
        (1623,1625,1128,1129,[0,23]),(1620,1620,1128,1130,[2]),
        (1620,1620,1128,1130,[0]),(1609,1610,1131,1134,[0])]
    out=[]
    for i,(x1,x2,g1,g2,modes)in enumerate(bands[1:],1):
        a,c=d[n-i];x=1280+(a&511);g=1240-((a>>9)&255);q=a>>17
        need(len(x)>0 and (c==n).all() and min(x)>=x1 and max(x)<=x2 and
            min(g)>=g1 and max(g)<=g2 and set(q)<=set(modes),'intersection '+str(i))
        out.append([i,len(a),int(min(x)),int(max(x)),int(min(g)),int(max(g)),sorted(map(int,set(q)))])
    return dict(n=n,pre=size,compatible=int((p==n).sum()),envelope=bands,measured=out)
def dynamicsCA():
    tick=R(4473933,268435456)
    # Check constant and roundoff cushions in absolute player units,
    # not relative to an integer hardware tic.
    d=np.float32(0.0166667)
    need(R(float(d))==tick and tick>R(1,60)and tick<R(166668,10000000),'time')
    acc=np.float32(900)*d
    need(abs(float(acc)-15)<.00004 and R(4,100000)+R(1,2**15)<R(1,1000),'gravity')
    # For |vy|<=240, two rounded operations below 6 pixels.
    need(240*(tick-R(1,60))+R(2,2**21)<R(1,10000),'motion')
    # A late ground jump/reservation cannot increase these upper bounds.
    # 9 motions produce 1.1244 at least if all eight accelerations are full.
    lo=(-52500*9+14999*36)
    need(lo>60000+9*6,'more than a pixel')
    other=max(-105000+8*15001,-52500+7*15001,-52500+7*15001+7501)
    need(other<=60100,'other')
    # At -3 ground if descending. That read costs no gravity at -2.
    ceiling=3*60100+3*15001
    need(ceiling+3*6<4*60000,'last three')
    # Deliberately give gravity on that floor. The inequality ceases to hold.
    free=3*60100+6*15001;need(free>240000,'contrast')
    # A single F at n-12 cannot be followed by another chosen angle by n.
    t=np.float32(.2)
    signs=[]
    for _ in range(12):t-=d;signs.append(int(t>0))
    need(signs==[1]*11+[0],'cooldown')
    return dict(step=[4473933,268435456],maxError=[1,10000],acc=float(acc),rises=lo,late=other,cap=ceiling,unpaid=free,clock=signs)
if __name__=='__main__':
    need(all((CAC/(s+'.clock')).exists() for s in ('specA','specW')),'finish both signed tariff checks before plate check')
    print(geometryCA()['snap'],dynamicsCA())
    for k in ('specA','specW'):print(k,plateCA(k)['compatible'])
~~~~~~

<a id="src-caprice-py"></a>
## caprice.py

[回到本节](README.md)

~~~~~~python
"""Early cut obligations. Every original source gets an absolute date;
so does each individual stamp on EVERY later day. During verification a
joined packet inherits MAX, including shadow arcs into a fatter packet."""
from cavel import *
def readprice(k,order,n,t0):
    blob=(CAT/(k+'.rate')).read_bytes()
    v=np.frombuffer(blob,dtype='u1',count=order)
    need(((v>t0)&((v<=n)|(v==255))).all(),'root day')
    cur=order;d=[None];cells=0
    for j in range(1,n+1):
        a=struct.unpack_from('<I',blob,cur)[0];cur+=4
        u=np.frombuffer(blob,dtype='<u4',offset=cur,count=a)
        need(j>=t0 or not a,'premature')
        tags=u&0xffffff;quote=u>>24
        need(((quote>j)&(quote<=n)).all(),'order')
        names,lookup=np.unique(tags,return_index=True)
        need(np.all(names==tags[lookup]),'table')
        # untrusted construction sorts with date in the more significant bits.
        d.append((names,quote[lookup]));cur+=4*a;cells+=len(names)
    need(cur==len(blob)and not d[-1][0].size,'arity')
    return v,d
def packprice(prices,d,t0,limit):
    # Reader checks closure dates; 255 becomes impossible through limit.
    out=[np.minimum(limit+1,prices).astype('u1').tobytes()]
    for j,(names,fees)in enumerate(d[t0+1:limit],t0+1):
        v=fees<=limit
        out.append(struct.pack('<I',int(v.sum())))
        out.append((names[v]+(fees[v]<<24)).astype('<u4').tobytes())
    return b''.join(out)
def mapprice(d,n):
    a=[]
    for j,(names,fee)in enumerate(d[1:n+1],1):
        tags=names[fee<=n]
        a.append(struct.pack('<I',len(tags))+tags.astype('<u4').tobytes())
    return b''.join(a)
def priced(s,t0):
    s=bound10(s,True)
    c=chan.inject
    s=c(s,'vector<uint8_t> support;',r'''vector<uint8_t> support;
vector<uint8_t> bid;
uint64_t paid=0,absent=0;''')
    s=c(s,'    if(support.empty()||day<=1)return;',f'''    if(support.empty()||day<={t0+1})return;''')
    s=c(s,'    for(auto j:v){',r'''    for(auto z:v){
        auto j=z&0xffffff, value=z>>24;
        req(value>=unsigned(day)&&value<=unsigned(stopAt),"due");
        bid[j]=value;''')
    s=c(s,'    req(red<=1,"indicator");','    req(red>=1&&red<=unsigned(stopAt+1),"indicator");')
    s=c(s,'b.prev|=prev;b.a.join(a);','b.prev=max(prev,b.prev);b.a.join(a);')
    s=c(s,'    if(support.empty()||parent){','    if(!parent||parent>unsigned(day)){')
    s=c(s,'        if(!support.empty()&&day>=2&&support[stamp(X(k),Y(k),phase(k),z.a)]!=day)parent=1;',f'''        if(day>{t0+1}){{
            unsigned slot=stamp(X(k),Y(k),phase(k),z.a);
            bool seen=support.at(slot)==day;
            absent+=!seen; paid++;
            parent=max(parent,seen?unsigned(bid[slot]):unsigned(stopAt+1));
        }}''')
    s=c(s,'    if(atoi(argv[7])==1)launch();','    req(atoi(argv[7])>1,"boundary");')
    s=c(s,'    for(day=1;day<open;day++)masks();',f'''    req(open=={t0+1}&&close==stopAt&&!support.empty(),"period");
    bid.resize(floorSize);
    for(auto &z:src->z){{
        int j=net.get();
        req(z.prev==0&&j>=open&&j<=stopAt+1,"payment");
        z.prev=j;
    }}
    for(day=1;day<open;day++)masks();''')
    s=c(s,'        uint32_t tail=0;net.read((char*)&tail,4);req(net.good()&&tail==0&&net.peek()==EOF,"support end");','        req(net.peek()==EOF,"support end");')
    s=c(s,'    cout<<"Cleared "',r'''    cout<<"Price "<<paid<<" absent "<<absent<<endl;
    cout<<"Cleared "''')
    return s
def readTest(k,t,opt,limit=None):
    ref=opt.split(':')[0];n=int(opt.split(':')[1])
    a=recordsCA(ref,t);p,d=readprice(k,len(a),n,t)
    x,g,q=uqCA(a);u=np.maximum(a['r'],a['wr'])/6
    print(k,len(a),collections.Counter(p.tolist()).most_common(20))
    for j in range(n-8,(limit or n)+1):
        w=p<=j
        if not w.any():continue
        print(j,int(w.sum()),int(min(x[w])),int(max(x[w])),int(min(g[w])),int(max(g[w])),int(max(u[w])),np.bincount(q[w]).tolist(),int(a['charged'][w].sum()),sum(int((y<=j).sum())for _,y in d[t+1:]))
if __name__=='__main__':
    for x in sys.argv[1:]:
        k,t,opt=x.split(':',2);readTest(k,int(t),opt)
~~~~~~

<a id="src-caproof-py"></a>
## caproof.py

[回到本节](README.md)

~~~~~~python
from casement import *
def accessCA(k):
    if k not in ('sead','ascent','wharves'):return
    archiveCA(k)
    for label in (k+'.entry.json',k+'.gz'):
        target=CAC/label
        yl.depositH(target,(PC/label).read_bytes(),not target.exists())
initialCA={'night':('W!11~129.15.3.38%1','wharves',1),
           'awake':('A!8~125.15.5.40%1','sead',1)}
def closeCA(act,book,keys,func=cutCA):
    out={}
    for k in keys:
        opt,prior,pub=book[k]
        if act=='mark':accessCA(prior)
        dates=filtersPin(func(opt)[0])
        out[k]=certCA(k,func,opt,prior,bool(pub),dates,act)
    return out
if __name__=='__main__':closeCA(sys.argv[1],initialCA,sys.argv[2:])
~~~~~~

<a id="src-casebill-py"></a>
## casebill.py

[回到本节](README.md)

~~~~~~python
import casement
from caplate import *
from caproof import closeCA,initialCA
def prevCA():
    need(sh(P/'dovetail5/certificate.json')=='feb2b26c97d265a4b158e3cacee6df8de6c899d47c29c6f82adba8ee74c13c22','Dovetail')
    return cert('dovetail5')
def parentsCA():
    t=prevCA();r={}
    for k in ('dovetail5','linchpin6','vernier11','siphon','channel6','foundry6','beam3','viaduct','archway10'):
        root=P/k
        r[k]=sh(root/'certificate.json')
        if k!='dovetail5' and k in t['parents']:need(r[k]==t['parents'][k],k)
        if k in ('linchpin6','dovetail5','vernier11'):
            for f,v in cert(k)['files'].items():need(sh(root/f)==v,k+' '+f)
    for k in ('Player','Actor'):
        need(sh(KB/(k+'.cs'))==cert('vernier11')['physics']['spring']['code'][k],'physics')
    for k in ('Player','Actor','LedgeBlocker','Level','Spikes'):
        r[k+'.cs']=sh(KB/(k+'.cs'))
    return r
def priceCA():
    t=prevCA();b=t['bill']
    need(t['joint']==[[157,160],[153,164],[153,170]]and
         cert('linchpin6')['other']==[170]*4,'admissions')
    joint=[[157,122+40],[153,126+40],[153,170]]
    fee=min(map(sum,joint));first=b['first5']+fee;down=first+b['K9']
    lo,sw=[down+z for z in b['after9']]
    need([fee,first,down,lo,sw]==[319,946,1689,2625,2657]and
        b['firstK']==944 and b['first6']==780 and b['first5']==627 and b['K9']==743 and
        list(map(min,t['arms']))==[936,968],'chapter')
    v=dict(b,firstK=first,toK=162,mid=162+b['K9'],first9=down,fork=[down+j for j in b['segment']],
        fiveK=fee,lower=lo,west=sw,ms=lo*17,westMs=sw*17,gap=2887-lo)
    need(v['first6']+v['mid']+v['jointBonus']==down,'distinct minima')
    of=[[x,y,c+2*(x=='5'),w,d-2*(x=='5')]for x,y,c,w,d in t['official']]
    need([sum(r[j]for r in of)for j in (2,3,4)]==[2625,2887,262],'table')
    f=ROOT/'fork1/race_resume/result.json';d=read(f)
    need(sh(f)==t['recorded']and all(d[k]for k in ('valid','recorded_from_start','completed'))and
        [d[k]for k in ('map','side','slot','native_ticks_100ns','paid_game_ticks')]==
        ['Celeste/1-ForsakenCity','A',14,490790000,2887],'upper')
    w=read(P/'linchpin6/limit.json')
    need(w['bills']['patch']==[825,973,989,1192,2920,164,203,1931]and
        w['cuts']['patch']['start'][2]==[0,-1] and w['cuts']['patch']['start'][3]>0,'scope')
    return dict(prior=b,joint=joint,bill=v,arms=t['arms'],official=of,recorded=t['recorded'],gameAdvanced=False)
def faultsCA(act):
    k='hotW';a=read(CAC/(k+'.clock'))
    p=np.frombuffer(loadpay(k),count=sum(x[1]for x in a['rates']),dtype='u1')
    j=int(np.flatnonzero(p==124)[0]);need(j==32,'corruption')
    z=[j,-1];ans=['failed clearance 124 126 36','failed clearance 125 126 65']
    if act=='test':
        y=[trybank(k,1,'test',bad=i)for i in z]
        need(y==ans,'not rejected')
    return dict(label=k,price=[124,126],source=j,rejected=ans)
def buildCA(act,kind):
    need(kind in ('A','W') and act in ('test','read'),'dispatch')
    k,old,limit={'A':('awake','sead',121),'W':('night','wharves',125)}[kind]
    archiveCA(old)
    for s in (old+'.gz',old+'.entry.json'):need(sh(CAC/s)==sh(PC/s),'prior identity')
    trial=closeCA(act,initialCA,[k])[k]
    need(trial['world']==yl.digestH(pinGrid().encode())and trial['prior']==old and trial['n']==limit+4 and
        all(q['counts']['terminal']==0 for q in trial['stages'] if q['hi']<=69),'no missed early branch')
    need({42,51,69}<={r['hi']for r in trial['stages']},'critical stages')
    if not all(body(k,t).exists()for t in (42,51,69)):tap(k,69,{42,51,69})
    prices={}
    for q in ('rate','hot','spec'):
        f=q+kind;v=trybank(f,1,act)
        need(v['t']==dict(rate=51,hot=69,spec=42)[q] and v['n']==limit+2*(q=='rate'),'calendar')
        a=loadpay(f);c=sum(x[1]for x in v['rates'])
        p,d=openprice(a,c,v['n'],v['t'])
        need(int(p.min())<=limit and v['rates'][-1][0]==v['n']+1,'cost')
        if q=='spec':need(v['counter'][1].endswith('terminal 34')and int(p.min())==limit,'common read')
        if q=='hot':
            _,_,parcel=route(f,1)
            t=np.frombuffer(parcel[3],dtype=stride,offset=8)[p<=limit]
            x,g,m=uqCA(t)
            need(not m.any() and not t['charged'].any(),'spent family')
        prices[f]=v
    return dict(origin=trial,quotes=prices,plate=plateCA('spec'+kind))
if __name__=='__main__':
    s=sys.argv[1]
    if s=='cost':print(priceCA()['bill'],len(parentsCA()))
    elif s=='bad':print(faultsCA('test'))
    else:
        a=buildCA('read',s);print(a['plate']['compatible'])
~~~~~~

<a id="src-casement-py"></a>
## casement.py

[回到本节](README.md)

~~~~~~python
"""Common incoming relative date after the west drop. Work in CA, using
previous numerical claims only after re-authenticating their scope."""
from pathlib import Path
import sys,time,inspect,collections
from types import FunctionType
CA=Path(__file__).resolve().parent
sys.path.insert(0,str(CA.parent/'linchpin6'))
from pinpay import *
from pinclasses import cropPin
CA=Path(__file__).resolve().parent;CAT=CA/'trial';CAC=CA/'checks'
pilCA=FunctionType(pilotPin.__code__,dict(pilotPin.__globals__,PT=CAT),pilotPin.__name__,pilotPin.__defaults__)
certCA=FunctionType(certifyPin.__code__,dict(certifyPin.__globals__,PT=CAT,PC=CAC),certifyPin.__name__,certifyPin.__defaults__)
def archiveCA(k):
    need(k in ('sead','wharves','ascent'),'archive')
    root=cert('linchpin6')
    for tag in (k+'.entry.json',k+'.gz'):
        key='checks/'+tag
        need(sh(PC/tag)==root['files'][key],'frozen')
    mark=read(PC/(k+'.entry.json'));g=gzip.decompress((PC/(k+'.gz')).read_bytes())
    need(mark['masks'][k][:2]==[sh(PC/(k+'.gz')),yl.digestH(g)],'mask origin')
    return g
def playCA(k,opt,prior,fn=classPin,div=None):
    n,m,s=fn(opt)
    raw=archiveCA(prior)if prior in ('sead','wharves','ascent')else(CAT/(prior+'.bin')).read_bytes()
    j=prior+'-'+str(n)
    path=CAT/(j+'.bin')
    yl.depositH(path,cropPin(raw,n),not path.exists())
    dates=filtersPin(n)if div is None else div
    t=time.monotonic()
    print('run',k,opt,j,list(dates),flush=True)
    pilCA(k,opt,j,fn,dates)
    rows=b9.stripH(k,(CAT/(k+'.out')).read_text())
    print('time',round(time.monotonic()-t,1),sum(u[1]for u in rows),max(max(u[1:5])for u in rows),flush=True)
def signedCA(s):
    c=chan.inject
    s=c(s,'    return key;',r'''    key&=~(K(3)<<56);
    key|=K(a.refund>>4)<<56;
    return key;''')
    s=c(s,'req(b.a.mark==a.mark','req((b.a.refund>>4)==(a.refund>>4)&&a.refund%16<=12,"sign");\n                req(b.a.mark==a.mark')
    need(s.count('z.refund=12;')==2,'neutral')
    s=s.replace('z.refund=12;','z.refund=12+(k?16:32);')
    s=c(s,'void bank(int x,int y,int q,Sky b){','void turnCA(int,int,int,Sky);\nvoid bank(int x,int y,int q,Sky b){')
    s=c(s,'    auto &t=at(x,y);\n    if(b.refund)b.reverse(130*XS);\n    b.refund=dec(b.refund);',r'''    if(b.refund){
        Sky m=b;m.refund=0;
        if(b.refund<16)m.fresh(130*XS);
        else m.vx((b.refund<32?-130:130)*XS);
        turnCA(x,y,q,m);
        b.refund=(b.refund&15)==1?0:b.refund-1;
    }
    turnCA(x,y,q,b);
}
void turnCA(int x,int y,int q,Sky b){
    auto &t=at(x,y);''')
    return s
def cutCA(opt):
    a,v=opt.split('%')
    n,m,s=classPin(a)
    if int(v)&1:s=signedCA(s)
    return n,m,s
if __name__=='__main__':
    for z in sys.argv[1:]:
        k,opt,r=z.split(':')
        playCA(k,opt,r,cutCA)
~~~~~~

<a id="src-cashistory-py"></a>
## cashistory.py

[回到本节](README.md)

~~~~~~python
from casement import *
def viewCA(s):
    c=chan.inject
    s=c(s,'void record(){',r'''using SeenCA=array<int16_t,11>;
vector<vector<SeenCA>> rawCA;
void record(){
    rawCA.emplace_back();
    for(auto &r:src->z){
        auto a=r.a;
        rawCA.back().push_back({a.r,a.l,a.u,a.d,a.ax,a.ay,a.wr[0],int16_t(a.ground>>1),int16_t(a.jump+16*a.high),int16_t(a.half+16*a.grace),int16_t(a.clk)});
    }''')
    s=c(s,'        j=i>>32;',r'''        cout<<"p "<<k;
        for(short v:rawCA[k][j])cout<<' '<<v;
        cout<<endl;
        j=i>>32;''')
    return s
def peekCA(k,opt,prior,fn=cutCA,save=True):
    n,m,s=fn(opt)
    if save:s=viewCA(s)
    r=b9.trialsH(k,n,m,s,hist=True,prior=CAT/(prior+'.bin'),folder=CAT,footprint=pinGrid(),timeout=520)
    print(next((x for x in (CAT/(k+'.out')).read_text().splitlines()if x.startswith(('Goal','excluded'))),'-'),flush=True)
if __name__=='__main__':
    for z in sys.argv[1:]:peekCA(*z.split(':'))
~~~~~~

<a id="src-casouq-py"></a>
## casouq.py

[回到本节](README.md)

~~~~~~python
"""Conditional on an even earlier necessary test. Never restrict pre reset
labels by history unless the exact disposition has already been checked."""
import casement
from cadive import *
def velinfo(k):
    n=int(rapid[k].split(':')[1])
    count=int((CAT/(k+'.out')).read_text().split()[1])
    price,d=readprice(k,count,n,42)
    print(k,int((price<=n).sum()),len(price),flush=True)
    for i in range(68,n):
        u=d[i][0];m=u%512+1280;g=1240-u//512%256;q=u>>17
        if len(m)and(i%7==0 or i>n-17):print(i-n,len(u),min(m),max(m),min(g),max(g),list(map(int,np.unique(q)))[:4])
def obligeCA(k,n,t=69,load=None):
    kind,ns,tag=rapid[k].split(':')
    ref,p,b=bandCA(kind,n,load)
    need(t==69 and n==int(ns),'scope')
    L=recordsCA(ref,42)
    count=len(L[selectCA(L,p[41])])
    price,d=openprice((load or (lambda s:(CAT/(s+'.offers')).read_bytes()))(k),count,n,42)
    return ref,valCA(t,b[selectCA(b,d[t][0])]),mapprice(d,n)
if __name__=='__main__':
    for z in sys.argv[1:]:
        if ':'not in z:velinfo(z)
        else:
            k,opt=z.split(':',1)
            charged(k,69,opt,fn=beamCA,hist=int(k.startswith('h')),lease=obligeCA)
~~~~~~

<a id="src-caspeed-py"></a>
## caspeed.py

[回到本节](README.md)

~~~~~~python
"""Falsification only. Never convert a single suffix into a lower bound."""
from casement import *
from pinlimit import *
def cash():
    u,w=starting()
    tape=b1(u)[34]+['']*2+['R']*11+['R,K']*8+w[1108:]
    need(digest(tape)=='c97dd7bf6211a3f1451ebab0919578a10dd9f024973ece1cab5525b933a57bf7','witness')
    return tape
def browse(used,tail='R,D',hold=10):
    tape=cash()
    return tape[:977+used]+['R']*(986+hold-977-used)+[tail]*121
def compc(b,paths,limit=12):
    for i in range(0,len(paths),limit):
        ss=paths[i:i+limit]
        rs=b.run([dict(inputs=g.sim.compress(a),time=True,rows='all',stop_on_room=False) for a in ss])
        for a,r in zip(ss,rs,strict=True):
            dt={z[2]:(z[0]-fbase-1,r['times'][z[0]-fbase-1]//C)for z in r['events']if z[1]=='entered'}
            if '6a' not in dt:yield None;continue
            j,d=dt['6a'];i0=dt['6'][1]
            k=next((i for i in range(j,len(r['frames']))if 1644<=round(r['frames'][i][1])<=1692 and r['frames'][i][2]>-1123.5),0)
            yield [d-i0-40,r['frames'][j][1:5],r['times'][k]//C-i0-40,r['frames'][k][1:5],j,k]
def check():
    with Batch()as b:
        for i,t in enumerate(compc(b,[browse(i) for i in range(1,14)]),1):print(i,t,flush=True)
if __name__=='__main__':check()
~~~~~~

<a id="src-casplits-py"></a>
## casplits.py

[回到本节](README.md)

~~~~~~python
import casement
from cabid import *
from functools import lru_cache
@lru_cache(None)
def rawsplit(k,n,t):
    return rentCA(k,n,t)
def selected(k,n,t):
    rate=k[:4];pred=k[4:]
    ref,tar,chart=rawsplit(rate,n,t)
    if not pred:return ref,tar,chart
    b=np.frombuffer(tar,dtype=stride,offset=8)
    x,g,q=uqCA(b);u=np.maximum(b['r'],b['wr'])/6
    # Heuristic experiments, cannot be used to prune without full proof.
    if pred=='lo':a=u<=365
    elif pred=='hi':a=u>365
    elif pred=='late':a=u>280
    elif pred=='hip':a=u>331
    elif pred=='lop':a=u<=331
    else:need(False,'predicate')
    return ref,valCA(t,b[a]),chart
if __name__=='__main__':
    for z in sys.argv[1:]:
        k,opt=z.split(':',1)
        charged(k,69,opt,fn=beamCA,hist=int(k.startswith('h')),lease=selected)
~~~~~~

<a id="src-castable-py"></a>
## castable.py

[回到本节](README.md)

~~~~~~python
"""Retain same-date necessary, red-free packets. This is NOT an equivalence
test.  It is valid only after following both parents to their proof."""
from catap import *
from functools import lru_cache
import numpy as np
stride=np.dtype([('key','<u8'),('red','<u4'),('score','<i4')]+[(j,'<i2') for j in 'r l u d ax bx ay by wr w1 w2 w3 wl l1 l2 l3'.split()]+[(j,'u1')for j in 'clk grace mark attack jump half high refund hop ground charged leg kick extra i1 i2'.split()])
assert stride.itemsize==64
@lru_cache(None)
def masksCA(k):
    meta=read(CAC/(k+'.entry.json'))
    z=gzip.decompress((CAC/(k+'.gz')).read_bytes())
    need(yl.digestH(z)==meta['masks'][k][1]and len(list(yl.pagesH(z)))==meta['n'],'reference')
    return [np.frombuffer(z,dtype='<u4',offset=a+4,count=m)for m,a,b in yl.pagesH(z)]
def recordsCA(k,t,ref=None):
    f=body(k,t)
    rec=read(CAC/(k+'.entry.json'));r=next(v for v in rec['stages']if v['hi']==t)
    val=f.read_bytes()
    need(struct.unpack_from('<II',val)==(t,r['last'])and len(val)==8+r['last']*64 and yl.digestH(val)==r['to'],'date')
    data=np.frombuffer(val,dtype=stride,offset=8)
    return data[selectCA(data,masksCA(ref or k)[t-1])]
def uqCA(a):
    i=a['key'].astype('<u4')
    return (i&511).astype('i4')+1280,1240-((i>>9)&255).astype('i4'),(i>>17)&15
def selectCA(d,m):
    x,g,q=uqCA(d);c=d['clk'].astype('<i4')
    a=np.where(q<=2,q+73*((q<=1)&(d['mark']>0)),3+(q.astype('i4')-3)*10+c-1)
    z=x-1280+((1240-g)<<9)+(a<<17)
    return (d['red']==0)&np.isin(z,m)
def valCA(t,a):return struct.pack('<II',t,len(a))+a.tobytes()
def bulkCA(k,t):
    b=recordsCA(k,t)
    x,g,q=uqCA(b);v=np.maximum(b['r'],b['wr'])/6
    return len(b),int(min(x)),int(max(x)),int(min(g)),int(max(g)),round(max(v),1),int((b['wr']>0).sum()),int((b['charged']>0).sum()),int((b['attack']>0).sum())
if __name__=='__main__':
    for k in sys.argv[1:]:
        for r in read(CAC/(k+'.entry.json'))['stages']:
            t=r['hi']
            if body(k,t).exists():print(k,t,r['last'],*bulkCA(k,t))
~~~~~~

<a id="src-castle-py"></a>
## castle.py

[回到本节](README.md)

~~~~~~python
"""A prefix supplies full packets; intersect only with certified projections
for the new budget. Late analyses never assume an exact class representative."""
import casement as _environment
from catariff import *
from cashistory import viewCA
def leaseCA(k,n,t):
    ref={'rateA':'awake','rateW':'night'}[k]
    N=123 if ref=='awake' else 127
    a=recordsCA(ref,t)
    order=int((CAT/(k+'.out')).read_text().split()[1])
    buf=(CAT/(k+'.offers')).read_bytes()
    r,d=openprice(buf,order,N,51)
    need(n<=N and t>=51 and t<n,'epoch')
    mask=mapprice(d,n)
    if t==51:b=a[r<=n]
    else:
        u,p=d[t]
        b=a[selectCA(a,u[p<=n])]
    return ref,valCA(t,b),mask
def beamCA(opt):
    ref,n,xopt=opt.split(':')
    x=list(map(int,xopt.split('.')))
    u,m,s=vanillaCA(ref+':'+n)
    c=chan.inject
    speed,fast,yc,xc,threshold,cut,guard=x[:7]
    # Additional grouping alone, not exact fields nor clipping.
    s=c(s,'    return key;',f'''    if(x>={cut}){{
        int v=max(int(a.wr[0]),int(a.r));
        bool hot=v>={threshold};
        K k=hot;
        k=k*1024+clamp((v-780)/(hot?{speed}:96)+1,0,1023);
        k=k*4+(a.r<0)+2*(a.l<0);
        k=k*4+bool(a.wl[0])+2*bool(a.wr[0]);
        k=k*3+(a.d>=0)+(a.u<=0);
        k=k*3+bool(a.jump)+2*bool(a.half);
        if(hot){{
            k=k*69+clamp((int(a.d)+9600)/{fast},0,68);
            if(a.d>0)k=k*5+(a.ground>>1)/4;
            k=k*{yc}+a.ay/{3600//yc+1};
            k=k*{xc}+a.ax/{3600//xc+1};
            if(a.wr[0])k=k*4+(a.wr[3]?3:a.wr[2]?2:a.wr[1]?1:0);
        }}else k=k*12+clamp((int(a.d)+1200)/1200,0,11);
        k=k*4+a.i1+2*a.leg;
        k=k*13+a.clk;
        k*=0x9e3779b97f4a7c15ULL;
        key=(key&(((K(1)<<30)-1)|(~K(0)<<56)))|((k>>38)<<30);
    }}
    return key;''')
    return u,m,fixCA(s,x[6:])
def charged(k,t,opt,fn=beamCA,hist=0,lease=leaseCA):
    rate,ns,tag=opt.split(':');ref,tar,chart=lease(rate,int(ns),t)
    n,m,s=fn(ref+':'+ns+':'+tag)
    c=chan.inject
    before=time.perf_counter()
    prog=bound10(s,True)
    out=CAT/(k+'.out');need(not out.exists(),'distinct')
    if hist:
        prog=viewCA(s)
        prog=c(prog,'    Tank u,v;src=&u;dst=&v;launch();',r'''    Tank u,v;src=&u;dst=&v;
    int open=atoi(argv[7]);uint32_t x[2];ifstream f0(argv[9],ios::binary);
    f0.read((char*)x,8);
    req(x[0]==unsigned(open-1),"origin");
    src->z.resize(x[1]);f0.read((char*)src->z.data(),64*x[1]);req(f0.good(),"table");''')
        prog=c(prog,'    for(day=1;day<=stopAt;day++){','''    for(day=1;day<open;day++)selectDay();
    for(day=open;day<=stopAt;day++){''')
        prog=c(prog,'    for(int k=day-1;k>=0;k--){',f'''    for(int k=day-1;k>={t};k--){{''')
        prog=c(prog,'story[k]','story[k-'+str(t)+']')
        prog=c(prog,'rawCA[k]','rawCA[k-'+str(t)+']')
    else:
        prog=c(prog,'    if(support.empty()||parent){','    if(parent){')
        prog=c(prog,'    tally(parent);exits++;','    ++gauge[0];gauge[1]=1;tally(parent);exits++;')
        prog=c(prog,'    census(0,x);','    ;')
        prog=c(prog,'    if(x>=93)census(1,x);','    ;')
    with tempfile.TemporaryDirectory(dir=CAT)as temp:
        p=Path(temp);grid=p/'g';grid.write_bytes(pinGrid().encode());first=p/'v';first.write_bytes(tar)
        lens=p/'prior';lens.write_bytes(chart);exe=chan.hall.compile(p,prog)
        try:
            tx=wsl(exe,grid,str(n),str(m),str(hist),'-',lens,str(t+1),str(n),first,p/'unused',timeout=430)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            (CAT/f'fail-{k}.log').write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print('ERROR',str(err.stderr)[:158],str(err.stdout)[-103:],flush=True);raise
        out.write_bytes(tx.encode())
    r=[list(map(int,l.split()))for l in tx.splitlines()if l and l[0].isdigit()]
    print(k,opt,t,round(time.perf_counter()-before,2),max(max(a[1:5])for a in r),[(a[0],a[5]) for a in r if a[6]and not hist],next((l for l in tx.splitlines()if l.startswith('Goal ')),tx.splitlines()[-1]),flush=True)
if __name__=='__main__':
    for x in sys.argv[1:]:
        k,t,opt=x.split(':',2);charged(k,int(t),opt,hist=int(k.startswith('h')))
~~~~~~

<a id="src-catap-py"></a>
## catap.py

[回到本节](README.md)

~~~~~~python
"""Recreate tables strictly on printed replay stage boundaries. No trust in
a forward dream trace, including label ids (the hash includes the key)."""
from casement import *
def body(k,t):return CAT/(k+str(t)+'.body')
def tap(k,until,selected=None):
    d=read(CAC/(k+'.entry.json'));prior=d['prior'];n,m,s=cutCA(d['options'])
    prog=bound10(s,True);clock=time.monotonic()
    need(prog.encode()==(CAC/(k+'.cpp')).read_bytes()and (n,m)==(d['n'],d['m']),'solver')
    need(any(t['hi']==until for t in d['stages'])and until<n,'boundary')
    with tempfile.TemporaryDirectory(dir=CAT)as temp:
        p=Path(temp);grid=p/'g';grid.write_bytes(pinGrid().encode());need(sh(grid)==d['world'],'grid')
        def sheet(r):
            x=CAC/(r+'.gz');f=p/(r+'.bin')
            buf=gzip.decompress(x.read_bytes())
            f.write_bytes(cropPin(buf,n)if len(list(yl.pagesH(buf)))>n else buf)
            need([sh(x),sh(f)]==d['masks'][r][:2],'mask')
            return f
        argv=[grid,str(n),str(m),'0',sheet(k),sheet(prior)]
        exe=chan.hall.compile(p,prog);src=p/'absent'
        for stage in d['stages']:
            l,r=stage['lo'],stage['hi'];dst=body(k,r)if selected is None or r in selected else p/f'step{r}'
            need((l==1 or sh(src)==stage['source'])and r<=until,'start')
            if not dst.exists():
                z=p/f'new{r}'
                tx=wsl(exe,*argv,str(l),str(r),src,z,timeout=452)
                need(yl.digestH(tx.encode())==stage['receipt']and sh(z)==stage['to'],'verified stage')
                need(not dst.exists(),'concurrent')
                z.rename(dst)
            need(sh(dst)==stage['to'],'destination');src=dst
            print(k,r,stage['last'],round(time.monotonic()-clock,1),flush=True)
            if r==until:return
if __name__=='__main__':
    for item in sys.argv[1:]:
        k,t=item.split(':');tap(k,int(t))
~~~~~~

<a id="src-catariff-py"></a>
## catariff.py

[回到本节](README.md)

~~~~~~python
"""Candidate per-date lower envelopes. Preserve separate traces for
a first disagreement, rather than retrying the same experiment."""
from caprice import *
def openprice(blob,count,n,t):
    p=np.frombuffer(blob,count=count,dtype='u1')
    off=count
    need(((p>t)&(p<=n+1)).all(),'legal notices')
    d=[None]+[(np.empty(0,'<u4'),np.empty(0,'<u4'))for _ in range(t)]
    for j in range(t+1,n):
        a=struct.unpack_from('<I',blob,off)[0]
        off+=4;b=np.frombuffer(blob,count=a,dtype='<u4',offset=off);off+=4*a
        ids=b&0xffffff;due=b>>24
        need(((due>j)&(due<=n)).all()and (ids[1:]>ids[:-1]).all(),'finite quotes')
        d.append((ids,due))
    need(off==len(blob),'end')
    d.append((np.empty(0,'<u4'),np.empty(0,'<u4')))
    return p,d
def clockcheck(k,t,opt,act='pilot',fn=vanillaCA,bad=0,parcel=None):
    ref=opt.split(':',1)[0]
    if parcel is None:
        n,m,src=fn(opt);pre=recordsCA(ref,t);tar=valCA(t,pre)
        chart=cropPin(gzip.decompress((CAC/(ref+'.gz')).read_bytes()),n)
    else:
        n,m,src,tar,chart=parcel
        pre=np.frombuffer(tar,dtype=stride,offset=8)
    prog=priced(src,t)
    fd=CAC/(k+'.clock');rawg=CAC/(k+'.quotes.gz');out=CAC/(k+'.out')
    val=act=='mark'
    if act=='pilot' or (val and not rawg.exists()):
        prices,d=readprice(k,len(pre),n,t)
        buf=packprice(prices,d,t,n)
        if val:rawg.write_bytes(gzip.compress(buf,compresslevel=5,mtime=0))
    else:buf=gzip.decompress(rawg.read_bytes())
    prices,d=openprice(buf,len(pre),n,t)
    if bad:
        w=bytearray(buf)
        if bad>0:
            j=bad
            need(prices[j]<=n,'damage')
            w[j]=n+1
        else:
            # Most expensive promise at a place all late buyers must visit.
            for j in range(n-1,t,-1):
                if len(d[j][0]):
                    d[j]=(np.empty(0,'<u4'),np.empty(0,'<u4'));break
            w=packprice(prices,d,t,n)
        buf=bytes(w)
    meta=dict(k=k,t=t,options=opt,n=n,m=m,origin=yl.digestH(tar),prior=yl.digestH(chart),
        costs=yl.digestH(buf),world=yl.digestH(pinGrid().encode()),source=yl.digestH(prog.encode()),
        rates=sorted([a,b]for a,b in collections.Counter(prices.tolist()).items()),
        public=sum(len(h)for h,z in d[t+1:]))
    if act!='pilot' and not bad:yl.depositH(CAC/(k+'.cpp'),prog.encode(),val)
    if act=='read':tx=out.read_bytes()
    else:
        with tempfile.TemporaryDirectory(dir=CAT)as tmp:
            p=Path(tmp);g=p/'g';g.write_bytes(pinGrid().encode());data=p/'money';data.write_bytes(buf)
            bodyfile=p/'a';bodyfile.write_bytes(tar);pr=p/'pr';pr.write_bytes(chart);exe=chan.hall.compile(p,prog)
            start=time.perf_counter()
            try:tx=wsl(exe,g,str(n),str(m),'0',data,pr,str(t+1),str(n),bodyfile,p/'unused',timeout=520).encode()
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
                if bad and isinstance(err,subprocess.CalledProcessError)and err.returncode==5 and 'failed clearance' in str(err.stderr):
                    return str(err.stderr).strip()
                log=CAT/f'fail-{k}-{time.time_ns()}.log'
                log.write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
                print('ERROR',log.name,str(err.stderr)[:158],str(err.stdout)[-103:],flush=True);raise
            print(k,t,opt,round(time.perf_counter()-start,1),meta['rates'],tx.splitlines()[-2:],flush=True)
    need(not bad,'must reject')
    rows=rowset10(tx.decode(),t,n)
    need(len(rows)==n-t and rows[0][1]==len(pre),'coverage')
    tail=tx.decode().splitlines()[-2:];need(tail[0].startswith('Price ')and tail[1].startswith('Cleared '),'log')
    meta.update(report=yl.digestH(tx),counter=tail)
    if act=='pilot':
        # Let later exploratory work use these verified prices without
        # confusing them with signed records.
        yl.depositH(CAT/(k+'.checked'),tx,True);yl.depositH(CAT/(k+'.offers'),buf,True)
    else:
        yl.depositH(out,tx,val);yl.keep(fd,meta,val)
    return meta
if __name__=='__main__':
    for x in sys.argv[2:]:
        k,t,opt=x.split(':',2);clockcheck(k,int(t),opt,sys.argv[1],vanillaCA if opt.count(':')==1 else bankCA)
~~~~~~

<a id="src-cavel-py"></a>
## cavel.py

[回到本节](README.md)

~~~~~~python
"""Untrusted witness. Earn the price at actual labels within a broad
handoff day as well as on the public day-by-day projections."""
from cabank import *
def velCode(src,t0):
    c=chan.inject
    s=bound10(src,False)
    s=c(s,'    vector<char> back(const vector<char>& live){','    vector<uint8_t> back(const vector<uint8_t>& live,int t){')
    s=c(s,'        vector<char> cold(start.size());','        vector<uint8_t> cold(start.size(),255);')
    s=c(s,'                if(k==~0u||live.at(k)){cold[i]=1;break;}','                cold[i]=min(cold[i],k==~0u?uint8_t(t):live.at(k));')
    s=c(s,'    vector<char> yes(end);','    vector<uint8_t> yes(end,255);')
    s=c(s,'    for(int t=stopAt;t>0;t--){','    for(int t=stopAt;t>'+str(t0)+';t--){')
    s=c(s,'            yes=z.edge[j].back(yes);','            yes=z.edge[j].back(yes,t);')
    s=c(s,'            sizes[j]=count(yes.begin(),yes.end(),1);','            sizes[j]=yes.size()-count(yes.begin(),yes.end(),255);')
    s=c(s,'        for(size_t i=0;i<yes.size();i++)if(yes[i])v.push_back(z.plane[i]);',r'''        for(size_t i=0;i<yes.size();i++)if(yes[i]!=255)v.push_back(z.plane[i]+(unsigned(yes[i])<<24));''')
    s=c(s,'    cout<<"root "<<count(yes.begin(),yes.end(),1)<<" "<<yes.size()<<endl;',r'''    cout<<"root "<<yes.size()-count(yes.begin(),yes.end(),255)<<" "<<yes.size()<<endl;
    storeLens.write((char*)yes.data(),yes.size());''')
    return s
def vanillaCA(opt):
    base,num=opt.split(':');d=read(CAC/(base+'.entry.json'))
    n,m,s=cutCA(d['options']);need(int(num)<=n,'time')
    return int(num),m,s
def vel(k,t0,opt,fn=vanillaCA):
    n,m,src=fn(opt)
    ref=opt.split(':')[0]
    b=[t0,*[x for x in filtersPin(n)if t0<x<n],n]
    prog=velCode(src,t0)
    post=CAT/(k+'.out');lens=CAT/(k+'.rate')
    need(not post.exists()and not lens.exists(),'separate output')
    now=time.monotonic();heads=[];tails=[];rows=[];pressure=[]
    with tempfile.TemporaryDirectory(dir=CAT)as tmp:
        p=Path(tmp);a=p/'g';a.write_bytes(pinGrid().encode());pending=p/'ledger'
        exe=chan.hall.compile(p,prog)
        bank=recordsCA(ref,t0)
        (p/f'x{t0}').write_bytes(valCA(t0,bank))
        prior=p/'prior';prior.write_bytes(cropPin(gzip.decompress((CAC/(ref+'.gz')).read_bytes()),n))
        for l,r in zip(b,b[1:]):
            need(shutil.disk_usage(tmp).free>5200*2**20,'space before span')
            try:
                output=wsl(exe,a,str(n),str(m),'0',pending,prior,
                     str(l+1),str(r),p/f'x{l}',p/f'x{r}',timeout=460)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as ex:
                log=CAT/f'err-{k}-{time.time_ns()}.log'
                log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
                print(log.name,str(ex.stderr)[:187],str(ex.stdout)[-151:],flush=True)
                raise
            join10(rows,rowset10(output,l,r))
            if r<n:need((p/f'x{r}').stat().st_size==8+64*rows[-1][4],'relay')
            (p/f'x{l}').unlink()
            for line in output.splitlines():
                if line.startswith('Goal '):heads.append(line)
                if line.startswith(('V ','root ')):tails.append(line)
            tot=sum(q.stat().st_size for q in p.glob('g.shard*'))
            pressure.append([l+1,r,tot])
            print(k,l+1,r,rows[-1][4],tot//2**20,round(time.monotonic()-now,1),len(heads),flush=True)
        need(len(tails)==n-t0+1 and tails[-1].startswith('root '),'all reverse slices')
        packed='\n'.join([' '.join(map(str,r))+' 'for r in rows]+heads+tails)+'\n'
        pending.rename(lens)
        post.write_bytes(packed.encode())
    buf=lens.read_bytes()
    print('proposal',k,heads[:1],tails[-1],len(buf),collections.Counter(buf[:len(bank)]).most_common(14),flush=True)
    need(len(list(yl.pagesH(buf[len(bank):])))==n,'dates')
    return pressure
if __name__=='__main__':
    for x in sys.argv[1:]:
        k,t,opt=x.split(':',2);vel(k,int(t),opt,vanillaCA if opt.count(':')==1 else bankCA)
~~~~~~

<a id="src-verify-casement-py"></a>
## verify_casement.py

[回到本节](README.md)

~~~~~~python
"""Casement finite proof replay. No live actions or external services."""
import casement
from casebill import *
def packageCA():
    files=[f for f in CA.iterdir() if f.suffix in ('.py','.lean','.md','.log')]
    files.extend(sorted(CAC.iterdir()))
    files.extend(CAT/f for f in ('firstA.log','firstW.log','lipA0.log','lipA1.log','lipW0.log','segA.log','segW.log',
        'fineA.log','fineW.log','blindA.log','blindW.log','priceA.log','priceW.log','Aresetcheck.log','Wresetcheck.log',
        'Asecond.log','Wsecond.log','negCase.log','bookA.log','bookW.log','extraA0.log','extraW0.log'))
    return {f.relative_to(CA).as_posix():sh(f)for f in sorted(files)}
def verifyCA(mode):
    path=CA/'certificate.json';write=mode=='write'
    need(not write or not path.exists(),'immutable')
    act='test' if mode=='check'else 'read'
    base=parentsCA();files=packageCA();geometry=geometryCA()
    dynamic=dynamicsCA();b=priceCA()
    lean=chan.panes.proofs(False,CA,'Bits.lean','Casement')
    need(len(lean)==24,'lean')
    print('conditional',b['bill']['lower'],b['bill']['west'],b['bill']['gap'],'lemmas',len(lean),flush=True)
    a,w=[buildCA(act,k)for k in ('A','W')]
    faults=faultsCA(act)
    need(a['plate']['envelope']==w['plate']['envelope'] and
        [a['plate']['compatible'],w['plate']['compatible']]==[22158,74],'gate')
    need(files==packageCA() and parentsCA()==base,'dependencies unchanged')
    result=dict(parents=base,files=files,**b,geometry=geometry,dynamics=dynamic,lean=lean,prices=[a,w],faults=faults)
    print('last',a['plate']['n'],w['plate']['n'],faults['rejected'],flush=True)
    if mode!='preview':
        keep(path,result,write);print(sh(path),flush=True)
if __name__=='__main__':
    opt={'--write':'write','--preview':'preview','--check':'check'}
    verifyCA(opt[sys.argv[1]]if len(sys.argv)>1 else 'read')
~~~~~~
