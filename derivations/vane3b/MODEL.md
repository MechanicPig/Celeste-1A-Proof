# vane3b · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Vane.lean](Vane.lean)

- [Steps.lean](#src-steps-lean)
- [tower.cc](#src-tower-cc)
- [vaging.py](#src-vaging-py)
- [vbase.py](#src-vbase-py)
- [vbreach.py](#src-vbreach-py)
- [vcrest.py](#src-vcrest-py)
- [vcut.py](#src-vcut-py)
- [verify_vane.py](#src-verify-vane-py)
- [vfacts.py](#src-vfacts-py)
- [vgate.py](#src-vgate-py)
- [vhit.py](#src-vhit-py)
- [vindex.py](#src-vindex-py)
- [vlast.py](#src-vlast-py)
- [vledger.py](#src-vledger-py)
- [vline.py](#src-vline-py)
- [vmovie.py](#src-vmovie-py)
- [vport.py](#src-vport-py)
- [vprobe.py](#src-vprobe-py)
- [vraw.py](#src-vraw-py)
- [vrefine.py](#src-vrefine-py)
- [vsky.py](#src-vsky-py)
- [vwing.py](#src-vwing-py)

<a id="src-steps-lean"></a>
## Steps.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 8000000
namespace Vane

/- Select the first point of the LAST uninterrupted suffix in a band.
 No assumption on the number of times the lead has come and gone. -/
inductive Chain {X : Type} (edge : X → X → Prop) : X → X → Prop where
  | zero {x} : Chain edge x x
  | more {x y z} : Chain edge x y → edge y z → Chain edge x z

theorem endBand {X : Type} {edge : X → X → Prop} {good : X → Prop}
    (s : X) (start : ¬good s) {t : X} (path : Chain edge s t) (endok : good t) :
    ∃ p q, Chain edge s p ∧ ¬good p ∧ edge p q ∧ good q ∧
      Chain (fun x y => edge x y ∧ good x ∧ good y) q t := by
  induction path with
  | zero => exact False.elim (start endok)
  | @more b c lead step ih =>
    by_cases h : good b
    · obtain ⟨p,q,l,r,e,g,f⟩ := ih h
      exact ⟨p,q,l,r,e,g,.more f ⟨step,h,endok⟩⟩
    · exact ⟨b,c,lead,h,step,endok,.zero⟩

theorem propagate {X B : Type} {edge : X → X → Prop} {advance : B → B → Prop}
    {hold : X → B → Prop}
    (onestep : ∀ x y b, edge x y → hold x b → ∃ t, advance b t ∧ hold y t)
    {x y b} (init : hold x b) (p : Chain edge x y) :
    ∃ t, Chain advance b t ∧ hold y t := by
  induction p with
  | zero => exact ⟨b,.zero,init⟩
  | more _ e ih =>
    obtain ⟨r,t,g⟩ := ih
    obtain ⟨z,u,v⟩ := onestep _ _ _ e g
    exact ⟨z,.more t u,v⟩

theorem cross (f q : Nat) (old : 45 < f) (new : q ≤ 45) (move : f ≤ q + 7) :
    39 ≤ q ∧ q ≤ 45 := by omega

theorem days (i : Nat) (l : 39≤i) (u : i≤66) :
    (39≤i ∧ i≤41) ∨ (42≤i ∧ i≤44) ∨ (45≤i ∧ i≤47) ∨
    (48≤i ∧ i≤51) ∨ (52≤i ∧ i≤56) ∨ (57≤i ∧ i≤66) := by omega

theorem writeDays (d j : Nat) (j0 : j≤3) (door : d+j≤80) : d≤80 ∧ d+j≤80 := by omega
theorem fourReads (f y : Nat) (a : y≤5) (b : 1000*f≤1000*y+4*4001+1000+3000) :
    f≤25 := by omega

theorem activation (r j : Nat) (h : 0<r) (a : r+j≤10) : j≤9 := by omega
theorem maxGrant (j h : Nat) (a : j≤9) (contact : h≤482000+4001*j) :
    h≤518010 := by omega
theorem throttle (j h : Nat) (a : 1≤j) (board : h≤481000+5000+4001*(j-1)) :
    h≤482000+4001*j := by omega
theorem stillValid (g j r : Nat) (s : 1000*g≤482000+4001*j)
    (u : r+j≤10) : 1000*g≤482000+(10-r)*4001 := by omega

theorem narrow (u v : Nat) (p : 530≤v) (h : v≤u+6) : 523≤u := by omega
theorem offWall (x d : Int) (o : x=932) (r : x+d<932) : d<0 := by omega
theorem eastReset (vx : Int) (c : vx<0) :
    ¬(vx=130 ∨ vx=0) := by omega

theorem loan (f goal carry u w before : Int)
    (h : 3600*(f-goal) ≤ before+u+w+1800)
    (low : goal≤5) (cap : before+1800≤carry) :
    carry+u+w ≥ 3600*(f-5) := by omega
theorem nudge (d : Nat) (h : d≤8) : d+5<24 := by omega
theorem nudgeTimer (x : Int) (h : x≤908+7+8+5) : x<932 := by omega
theorem highTag (n e : Nat) (h : e≤3)
    (reach : 547000 ≤ 518010+3201*n+3201*(e+1)) : 6≤n := by omega
theorem lowTag (n e : Nat) (h : e≤3)
    (reach : 547000 ≤ 518010+3201*n+2001*(e+1)) : 7≤n := by omega

theorem costHigh (u n : Nat) (e : 6≤n) (b : u+12*(n+1) ≤ 9001/n) :
    u≤1416 := by
  have q := Nat.div_le_div_left e (show 0<6 by decide) (a:=9001)
  omega
theorem costKick (u n : Nat) (e : 7≤n) (b : u+12*(n+1) ≤ 9001/n+240) :
    u≤1429 := by
  have q := Nat.div_le_div_left e (show 0<7 by decide) (a:=9001)
  omega

theorem twoPrices (v m k : Nat) (p : v ≤ m) (q : v ≤ k) : v ≤ min m k := by omega
theorem arms (v p q : Nat) (x : v≤p ∨ v≤q) : v≤max p q := by omega
theorem blockedZero (v : Nat) (q : v=0) : v≤1336 := by omega
theorem neutral (x y : Int) (p : x=0 ∧ (y=1 ∨ y= -1)) : x≠y := by omega
theorem rebill (a b c d : Nat) (a0 : 7≤a) (b0 : 7≤b)
    (c0 : 111≤c) (d0 : a+b+c≤d+2) : 123≤d := by omega

theorem joint (p d : Nat) (prior : 75≤p) (alone : 73≤d)
    (first : p≤76 → 78≤d) (second : 77≤p → p≤80 → 76≤d) : 233≤p+d+80 := by
  omega
theorem branch (p d : Nat) (paid : 113≤d)
    (bound : 122≤p ∨ 123≤p ∨ 233≤p+d) : 233≤p+d := by omega
theorem lead (a b c : Nat) (h : 394≤a) (g : 233≤b) (s : 134≤c) :
    761≤a+b+c := by omega
theorem mid (a b : Nat) (h : 761≤a) (s : 854≤b) : 1615≤a+b := by omega
theorem total (a b : Nat) (h : 1615≤a) (s : 882≤b ∨ 950≤b) : 2497≤a+b := by omega
theorem western (a b : Nat) (h : 1615≤a) (s : 950≤b) : 2565≤a+b := by omega
theorem allCosts (t : Nat) (h : t≤2886 → 2497≤t) : 42449≤t*17 := by omega
theorem openness : 2887-2497=390 ∧ 2497*17=42449 ∧ 2565*17=43605 := by decide
~~~~~~

<a id="src-tower-cc"></a>
## tower.cc

[回到本节](README.md)

~~~~~~cpp
struct CutV {uint64_t t,k;Sky a;};
static_assert(sizeof(CutV)==80);
int main(int argc,char**argv){
    req(argc==10,"arguments");mode=0;history=false;
    int start=atoi(argv[4]),end=atoi(argv[5]);stopAt=atoi(argv[6]);
    req(start>=32&&start<=end&&end<=stopAt&&stopAt<=80,"range");
    for(motor=0;motor<=30;motor++){
        ifstream f(argv[1]);make_board(f);
    }
    ifstream fee(argv[2],ios::binary);
    req(fee.read((char*)reachG,sizeof reachG).good()&&fee.peek()==EOF,"tariff");
    ifstream f(argv[3],ios::binary);req(f.good(),"missing");
    unsigned long long given=0,bought=0,put=0;
    Tank u,v;src=&u;dst=&v;
    CutV z{};
    auto next=[&](){return bool(f.read((char*)&z,sizeof(z)));};
    bool seen=next();
    phaseFloor=0;phaseLimit=30;
    for(day=start;day<stopAt;){
        while(seen&&z.t<=(unsigned)day){
            int x=X(z.k),y=Y(z.k),q=phase(z.k);
            req(x>=172&&x<=220&&39<=y&&y<=45&&when(z.k)<=30,"crop");
            given++;
            if(z.t>=(unsigned)start&&z.t<=(unsigned)end){
                req(z.t==(unsigned)day,"time order");
                Sky a=z.a;
                motor=when(z.k);
                bought++;
                // Receiver-specific refinements.
                if(possibleG(stopAt-day,y,q,a)){
                    src->put(address(x,y,q,a,0),a,~0u);put++;
                }
            }
            seen=next();
        }
        if(history)for(auto &a:src->z)ledger[day].push_back({a.id,a.prev,a.a});
        ++day;
        drive();
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size();
        for(int i:gauge)cout<<' '<<i;
        cout<<' '<<put<<' '<<writes<<' '<<trans[4]<<endl;
        req(victory<0,"pilot");
        for(int g=0;g<2;g++)for(int j=0;j<25;j++){
            auto &u=invoiceV[g][j];
            u.report(day,g,j+172);
            u=EmitV{};
        }
        swap(src,dst);
    }
    req(!seen&&f.eof()&&f.gcount()==0,"tail");
    cout<<"OK "<<given<<" "<<bought<<" "<<put<<" "<<writes<<endl;
}
~~~~~~

<a id="src-vaging-py"></a>
## vaging.py

[回到本节](README.md)

~~~~~~python
from vlast import *
def ageV(rule='base',check=False,k=5,mode=0,flags=0,special=0):
    s=chargeV(rule,check,k,mode,flags)
    c=chan.inject
    # Valid grants remaining at this use, after the actor-follow step.
    s=c(s,'    graceNow=grace;',r'''    if(b.i2){
        while(b.i2 && 1000*(552-y)>482000+(10-b.i2)*4001)--b.i2;
        if(!b.i2)b.source=0;
    }
    graceNow=grace;''')
    # The follow lease after a new ClimbHop is bounded by 12. On its
    # first read main motion is -120, thereafter no more than 4.001.
    if int(special)&1:
        s=c(s,'    if(!(b.kick&15))dx=up=0;', r'''    while((b.kick&15) && 1000*(552-y)>482001+(12-(b.kick&15))*4001+2001)--b.kick;
    if(!(b.kick&15))dx=up=0;''')
    return s
if __name__=='__main__':
    for t in sys.argv[1:]:issueV(t,ageV)
~~~~~~

<a id="src-vbase-py"></a>
## vbase.py

[回到本节](README.md)

~~~~~~python
"""Exploit compulsory vertical entrance conditions before committing to
expensive reachability. The physical prior is always the whole chamber."""
from pathlib import Path
import sys
VD=Path(__file__).resolve().parent
sys.path.insert(0,str(VD.parent/'gable4'))
from gfacts import *
import hoist
VT=VD/'work';VT.mkdir(exist_ok=True)
SH=P/'shatter3b'
def oldV():
    need(sh(GD/'certificate.json')=='d2b66d16a146e1e22bfdef9db1a78639dc6f0804980ed4ab5918e132f0a7b6df','Gable')
    return cert('gable4')
def rootV(n):
    need(sh(SH/'certificate.json')==oldV()['parents']['shatter3b'],'Shatter')
    k='g75' if n<=75 else 'b80'
    need(n<=80,'prior dates')
    z=hoist.bounds/(k+'.bin')
    need(digestL(z)==cert('shatter3b')['closure']['pins'][z.name],'raw')
    return z
def injectV(v):
    return mx.overlay(v,[('void settle(int x,int y,int q,Sky a){','void terminal(){hit(~0u);}\nvoid settle(int x,int y,int q,Sky a){'),
      ('        hit(~0u);','        terminal();')])
def autoV(s):
    s=mx.overlay(s,[
      ('a.refund=12;a.hop=1;', 'a.refund=12;a.hop=1;a.extra=18;a.i2=18;'),
      ('if(day<=8)key|=', 'if(day<=6)key|='),
      ('c.extra=18;c.i2=18;c.refund=12;c.hop=1;', 'c.extra=18;c.refund=12;c.hop=1;')])
    s=steamL(s)
    return mx.overlay(s,[
      ('if(day<=6)key|=', 'if(day<=8)key|='),
      ('a.refund=12;a.hop=1;a.extra=18;a.i2=192;', 'a.refund=12;a.hop=1;a.i2=192;')])
def signsV(s):
    c=chan.inject
    s=c(s,'''    if(b.hop){
         b.reverse(100*XS);
         if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }''','    if(b.hop)b.reverse(100*XS);')
    s=directL(s)
    s=c(s,'c.refund=12;c.hop=1;', 'c.refund=12;c.hop=2;')
    s=c(s,'if(b.hop==2)b.reverse(100*XS);','''if(b.hop==2){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=1;
    }''')
    return s
def sharedV(s,level):
    s=injectV(s)
    c=chan.inject
    if level&1:s=tiltL(slopeV(s))
    if level&2:s=autoV(s)
    if level&4:
        s=mx.overlay(s,[
           ('            int sign=k?-1:1;\n            if(belted(q)){',
            '            if(grace&&(q==F||q==R))break;\n            int sign=k?-1:1;\n            if(belted(q)){'),
           ('if(!cell.in[1]&&!a.ground)for(int k:', 'if(!cell.in[1]&&!grace)for(int k:'),
           ('    if(day<=8)key|=', '    key=(key&~(K(7)<<57))|(K(a.grace)<<57);\n    if(day<=8)key|=')])
    if level&8:s=signsV(s)
    if level&16:
        s=c(s,'    if(day<=8)key|=', '    key=(key&~(K(1)<<48))|(K(a.refund==12)<<48);\n    if(day<=8)key|=')
        s=c(s,'if(b.refund){','if(b.refund&&(day==1||b.refund!=12)){')
    return s
def inletV(s,right,left,reach,entry):
    return mx.overlay(s,[('a.wr[i]=x>=54?30000:0;',f'a.wr[i]=x>={60-reach}?{right}:0;'),
        ('a.wl[i]=x<=42?HI:0;',f'a.wl[i]=x<={36+reach}?{left}:0;'),
        ("constexpr char entryType='D';",f"constexpr char entryType='{entry}';")])
def orderV(n=75,scheme='chain',level=31,right=30000,reach=6,left=30000,entry='D'):
    n,level,right,reach,left=map(int,[n,level,right,reach,left])
    u=hoist.run(scheme,n)
    s=sharedV(u.source,level)
    return n,u.mode,inletV(s,right,left,reach,entry),hoist.paper()
def fileV(k,suffix):return VT/(k+'.'+suffix)
def gridV(k):return fileV(k,'dat')
def ledgeV(k,rev=False):return fileV(k,'chk'if rev else'out')
def keysV(spec,fn=orderV,review=False,seal=ribbonsL):
    label,fields,band,prev=spec.split(':')
    n,m,s,g=fn(*fields.split('_'))
    root=rootV(n)if prev.startswith('@')else None
    if root:need(prev=='@'+root.stem,'ancestor')
    atlas=gridV(prev) if prev and not root else None
    return label,n,m,seal(s,review,int(band)),g,root,atlas
def runV(spec,fn=orderV,review=False,patch=None,seal=ribbonsL,cap=520):
    k,n,m,s,g,root,other=keysV(spec,fn,review,seal)
    if patch:s=patch(s)
    aim=gridV(k)if k.endswith('b')else None
    path=ledgeV(k,review)
    if not review:need(not path.exists()and(not aim or not aim.exists()),'exists '+k)
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=VT)as d:
        t=Path(d);q=t/'ground';q.write_bytes(g.encode())
        try:
            run=chan.hall.compile(t,s)
            res=wsl('/usr/bin/prlimit','--as=12965473285','--',run,q,str(n),str(m),
              str(int(k.endswith('h')and not review)),aim or '-',root or '-',other or '-',timeout=cap)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as x:
            j=VT/f'{k}-{time.time_ns()}.log';j.write_text(str(x)+'\n'+str(x.stderr)+'\n'+str(x.stdout),encoding='utf8')
            print(j.name,str(x.stderr)[:565],str(x.stdout)[-130:],flush=True)
            raise
    if path.exists():need(path.read_bytes()==res.encode(),'replayed '+k)
    else:path.write_bytes(res.encode())
    lines,a=samplesL(path)
    print(k,round(time.monotonic()-start,1),max(max(w[1:5])for w in a),round(sum(w[1] for w in a)/1e6,3),
       [int(w.split()[1])for w in lines if w.startswith('Goal ')][:4],
       lines[-1]if review else aim.stat().st_size if aim else lines[-1][:60],flush=True)
    return res
def multiV(arg,fn=orderV,**kw):
    spec=arg.lstrip('+!')
    if not arg.startswith('!'):runV(spec,fn,**kw)
    if arg[0]in '+!':runV(spec,fn,True,**kw)
if __name__=='__main__':
    for arg in sys.argv[1:]:multiV(arg)
~~~~~~

<a id="src-vbreach-py"></a>
## vbreach.py

[回到本节](README.md)

~~~~~~python
from vsky import *
def hostedV(n,style='chain',near='1020',end='1294',lo=0,hi=0,g=0,f=0,fee=1):
    near,end=map(int,(near,end))
    n,m,s,w=jacketV(n,style,31,end,3,30000,'D',lo,hi,g,fee)
    s=chan.inject(s,f'a.wr[i]=x>=57?{end}:0;',f'a.wr[i]=x==60?{end}:(x>=57?{near}:0);')
    a=int(f)
    if a&1:
        s=chan.inject(s,'a.refund=12;a.hop=2;a.i2=192;', 'a.refund=12;a.hop=1;a.i2=192;')
    return n,m,s,w
if __name__=='__main__':
    for v in sys.argv[1:]:multiV(v,hostedV)
~~~~~~

<a id="src-vcrest-py"></a>
## vcrest.py

[回到本节](README.md)

~~~~~~python
"""Disaggregate the outgoing arm. An address is only a union-granularity
choice; do not clip a speed or require contact on a guessed path."""
from vgate import *
def crestV(rule='base',check=False,depth=40,opt=0):
    depth,opt=map(int,(depth,opt))
    s=gateTextV(rule,check)
    # Coarse motion key through bit 39, then sign, charge, active timers.
    z=r'''    if(y<=DEPTH&&x>=165){
        key&=(K(1)<<40)-1;
        key|=K(a.d<=-901?0:a.d<=0?1:a.u<0?3:2)<<40;
        key|=K(a.r<0?2:a.l<0?1:0)<<42;
        key|=K(bool(a.wr[0]))<<44;
        key|=K(bool(a.half)+2*bool(a.jump))<<45;
        key|=K(bool(a.refund))<<47;
        key|=K(bool(a.hop))<<48;
        if(band>=745){
            key|=K(min(15,1+(band-745)/145))<<49;
            key|=K((!!a.wr[1])+ (!!a.wr[2])+ (!!a.wr[3]))<<53;
            key|=K(bool(a.r>=1000))<<55;
        }
        key|=K((a.clk+2)/3)<<56;
        if(q!=C)key|=K(a.high?a.high:0)<<59;
    }
'''
    if opt&1:z=z.replace('if(band>=745)','if(band>=745 && x>=173)').replace('/145','/90')
    s=chan.inject(s,'    if(q==C)key=',z.replace('DEPTH',str(depth))+'    if(q==C)key=')
    return s
if __name__=='__main__':
    for v in sys.argv[1:]:supplyV(v,crestV)
~~~~~~

<a id="src-vcut-py"></a>
## vcut.py

[回到本节](README.md)

~~~~~~python
"""A second cut for every entrance date: since all the handoffs start
below it, a true last arrival has a representative on the cut. Do not
assume the old merger can witness a different path after this point."""
from vgate import *
def cupV(rule='base',check=False,lo=39,hi=45):
    s=gateTextV(rule,check)
    s=chan.inject(s,'int main(int argc,char**argv){',r'''struct CutV {
    uint64_t t,k;
    Sky a;
    bool operator<(const CutV&v)const{
        return bit_cast<array<uint64_t,10>>(*this)<bit_cast<array<uint64_t,10>>(v);
    }
};
static_assert(sizeof(CutV)==80);
int main(int argc,char**argv){''')
    s=chan.inject(s,'req(argc==10,"arg");','''req(argc==11,"arg");ofstream cups(argv[10],ios::binary);
    req(cups.good(),"open");long long produced=0;''')
    return chan.inject(s,'        req(victory<0,"pilot");',r'''        req(victory<0,"pilot");
        vector<CutV> page;
        for(auto&z:dst->z){
            int x=X(z.id),f=Y(z.id);
            if(f>=LOW&&f<=TOP&&x>=172){
                page.push_back(CutV{uint64_t(day),z.id,z.a});
            }
        }
        sort(page.begin(),page.end());
        produced+=page.size();
        if(!page.empty()){
            cups.write((char*)page.data(),page.size()*sizeof(CutV));req(cups.good(),"write");
            cout<<"page "<<day<<" "<<page.size()<<" "<<produced<<endl;
        }
'''.replace('LOW',str(lo)).replace('TOP',str(hi)))
NAMES='clk grace mark atk j h w refund hop floor c leg band extra crouch heat supply lease used'.split()
cupType=np.dtype([('t','<u8'),('k','<u8')]+[(k,'<i2')for k in 'r l u d ax bx ay by wr er fr gr wl el fl gl'.split()]+[(k,'u1')for k in NAMES]+[('pad','13u1')])
def cutfile(k):return fileV(k,'cup')
def cutdata(k):return np.memmap(cutfile(k),mode='r',dtype=cupType)if cutfile(k).stat().st_size else np.empty(0,cupType)
def qp(x):return ((x['k']>>17)&15).astype(np.int32)
def xf(x):return (x['k']&511).astype(np.int32)
def yf(x):return ((x['k']>>9)&255).astype(np.int32)
def ix(x):return ((x['k']>>29)&31).astype(np.int32)
def sumcut(k,extra=False):
    p=cutdata(k)
    n=len(p)
    if not n:return (0,)
    h=lambda s:int(np.max(s,initial=0))
    stats=(n,int(np.min(p['t'])),h(p['t']),h(p['heat']),h(p['band']&15),h(p['c']),h(p['mark']),h(p['wr']),h(p['r']))
    if extra:
        print(stats,'free',collections.Counter(qp(p).tolist()),'days from')
        for j in range(39,46):
            q=p[yf(p)==j]
            print(j,len(q),h(q['heat']),h(q['band']&15),h(q['r']),h(q['wr']),sum(q['c'].astype(int)),h(q['t']))
    return stats
def cupOrderV(x):
    tag,label,n,lo,hi,rule,*rr=x.split(':')
    return tag,label,int(n),int(lo),int(hi),rule,rr
def cupRunV(text,maker=cupV):
    tag,label,n,lo,hi,rule,rr=cupOrderV(text.lstrip('+!'))
    for check in ([False,True]if text.startswith('+')else[text.startswith('!')]):
        dest=cutfile(tag);path=gatePathV(tag,check)
        s=maker(rule,check,*rr)
        with tempfile.TemporaryDirectory(dir=VT)as d:
            out=Path(d)/'archive'
            runMeterV(s,inputV(label),lo,hi,n,tag,check,other=(out,))
            if not dest.exists():
                need(not check,'original');out.rename(dest)
            else:need(digestL(out)==digestL(dest),'cut packets differ')
        if check:need(sh(path)==sh(gatePathV(tag,False)),'rows')
        rows,b,last=gateBillsV(path)
        print(tag,sumcut(tag),max(max(z[1:5])for z in rows),sum(z[1]for z in rows),last,flush=True)
if __name__=='__main__':
    for k in sys.argv[1:]:cupRunV(k)
~~~~~~

<a id="src-verify-vane-py"></a>
## verify_vane.py

[回到本节](README.md)

~~~~~~python
"""Price one vertical seam as a minimization over compatible classes."""
from vfacts import *
def tariffV(r):
    w=oldV();p=w['bill']
    need(w['four']==[115,122,116]and p['first4']==394 and p['first5']==622 and p['lower']==2492,'first')
    z=cert('shatter3b')['bill']['thirdB']
    need(z==[113,128,148]and r['gate']==[1294,1336,1416,1429,1429,1429],'handoff')
    u=r['successor']
    early=1+u['t80x']['days'];late=1+u['t75x']['days']
    need([early,late]==[78,76] and max(r['gate'][:2])<=1336 and max(r['gate'])<=1430,'suppliers')
    cam=40;entry=w['four'][0]-cam
    prices=[[entry,76,early],[77,80,late],[81,None,z[0]-cam]]
    need(max(early,late)+cam<=min(z[1:]),'independent endings')
    again=3*37+min(28,7)+7-2
    legs=[a+b+2*cam for a,c,b in prices]+[w['four'][1]+z[0],again+z[0]]
    need(legs==[233,233,234,235,236],'union')
    before=w['official']
    need(before[2:4]==[['4','3b',115,122,7],['3b','5',113,128,15]],'scope')
    both=min(legs);official=before[:2]+[['4','5',both,250,250-both]]+before[4:]
    amount,upper,gap=[sum(x[j]for x in official)for j in [2,3,4]]
    first5=p['first4']+both;first6=first5+official[3][2];first9=first6+p['mid']
    need([first5,first6,first9,amount,upper,gap]==[627,761,1615,2497,2887,390],'price')
    need([min(q)for q in w['arms']]==p['after9']==[882,950]and p['toK']==157 and p['mid']==854 and
         cert('quarry6')['dfa']['proof']['result'][0]+157==p['mid'],'prior gates')
    west=first9+p['after9'][1]
    need(west==2565<=cert('flintlock')['goal']==2886 and first9+p['after9'][0]==amount,'domain')
    file=ROOT/'fork1/race_resume/result.json';a=read(file)
    need([a[k]for k in ['map','side','slot','paid_game_ticks','native_ticks_100ns']]==
        ['Celeste/1-ForsakenCity','A',14,2887,2887*170000]and
         all(a[k]for k in ['valid','completed','recorded_from_start']),'incumbent')
    bill=dict(p,first5=first5,first6=first6,first9=first9,lower=amount,west=west,ms=17*amount,westMs=17*west,
          gap=gap,fork=[first9+j for j in p['segment']])
    cases=[entry+cam+z[0],entry+late+2*cam,min(legs[:4]+[w['four'][2]+z[0]]),both]
    need(cases==[228,231,229,233],'sensitivity')
    return dict(bill=bill,official=official,tiers=prices,branches=legs,contrast=cases,prior=p,arms=w['arms'],recorded=sh(file))
def verifyV(write=False,preview=False):
    path=VD/'certificate.json'
    need(not write or not path.exists(),'immutable')
    parents=initialV()
    code=linesV();a=geometryV();b=pulseV()
    logic=chan.panes.proofs(False,VD,'Steps.lean','Vane')
    need(len(logic)==33,'logic')
    m=rollV()
    data=chainV()
    print('crossings',data['purchases'],data['offered'],data['gate'],flush=True)
    prices=tariffV(data)
    ex=failV()
    files=sorted(p for p in VD.iterdir()if p!=path and p.suffix in ('.py','.cc','.lean','.log','.md','.json'))
    out=dict(parents=parents,code=code,gameAdvanced=False,geometry=a,pulse=b,logic=logic,movie=m,history=ex,
        files={p.name:sh(p)for p in files},**data,**prices)
    if not preview:keep(path,out,write)
    return out
if __name__=='__main__':
    if sys.argv[1:2]==['--replay']:replayV(sys.argv[2:])
    else:
        need(sys.argv[1:] in ([],['--write'],['--preview']),'mode')
        h=verifyV('--write'in sys.argv,'--preview'in sys.argv)
        print(sh(VD/'certificate.json')if '--preview'not in sys.argv else 'preview',h['bill'])
~~~~~~

<a id="src-vfacts-py"></a>
## vfacts.py

[回到本节](README.md)

~~~~~~python
from vindex import *
from vmovie import rollV
from fractions import Fraction as QV
def linesV():
    links=[
       checklines('Player','climbTriggerDir = 0;','wallBoostTimer -=','if (moveX == wallBoostDir)',
         'Speed.X = 130f * (float)moveX;','if (forceMoveXTimer > 0f)','climbHopSolid = null;',
         'MoveHExact((int)vector.X);','MoveVExact((int)vector.Y);','Facing = facings;',
         'if (wallSpeedRetentionTimer > 0f)','Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained)',
         'Speed.X = wallSpeedRetained;','wallSpeedRetentionTimer -=','if (hopWaitX != 0)',
         'Math.Sign(Speed.X) == -hopWaitX','Speed.X = hopWaitXSpeed;','base.Update();',
         'MoveH(Speed.X * Engine.DeltaTime','MoveV(Speed.Y * Engine.DeltaTime','level.EnforceBounds(this)'),
       checklines('Player','private void SuperWallJump(', 'varJumpTimer = 0.25f;', 'wallBoostTimer = 0f;',
         'Speed.X = 170f * (float)dir;', 'Speed.Y = -160f;', 'Speed += LiftBoost;',
         'private void ClimbJump()','Jump(particles: false','if (moveX == 0)',
         'wallBoostDir = 0 - Facing;','wallBoostTimer = 0.2f;',
         'if (wallSpeedRetentionTimer <= 0f)','wallSpeedRetained = Speed.X;',
         'wallSpeedRetentionTimer = 0.06f;','Speed.X = 0f;','dashAttackTimer = 0f;'),
       checklines('Player','private void NormalEnd()', 'wallBoostTimer = 0f;', 'wallSpeedRetentionTimer = 0f;',
         'hopWaitX = 0;', '400f * num2 * Engine.DeltaTime','if (AutoJump || Input.Jump.Check)',
         'private void ClimbBegin()', 'Speed.X = 0f;', 'wallBoostTimer = 0f;', 'private void ClimbEnd()',
         'wallSpeedRetentionTimer = 0f;', 'private void ClimbHop()', 'hopWaitX = (int)Facing;',
         'forceMoveX = 0;', 'forceMoveXTimer = 0.2f;'),
       checklines('Actor','LiftSpeedGraceTime = 0.16f;', 'lastLiftSpeed = value;', 'liftSpeedTimer = LiftSpeedGraceTime;',
         'public override void Update()', 'base.Update();', 'LiftSpeed = Vector2.Zero;',
         'liftSpeedTimer -= Engine.DeltaTime;', 'lastLiftSpeed = Vector2.Zero;',
         'movementCounter.X += moveH;', 'movementCounter.Y += moveV;','public bool MoveHExact(', 'movementCounter.X = 0f;',
         'public bool MoveVExact(', 'movementCounter.Y = 0f;')]
    return links
def geometryV():
    for i in (4,'3b'):
        q=city[str(i)]
        need(q['width']==320 and q['height']==180,'dimensions')
    need([t['type']for t in city['3b']['entities']]==['jumpThru','strawberry']+['crumbleBlock']*4,'actors')
    tube=[]
    for h in (6,11):
        wall4=[]
        for g in range(495,556):
            xx=[x for x in range(894,967) if atW(x,g,h)]
            need(len(xx)>0 and xx==list(range(908,max(xx)+1)),'unobstructed')
            r=max(xx)
            need(932<=r<=956 and(g<523 or r==932),'east stop')
            need(all(not atW(x,g,h)for x in [893,967]) and
                all(atW(x,g+1,h)==False or atW(x,g,h)for x in (range(908,957)if g<555 else [])),'no shelves')
            if not wall4 or wall4[-1][1]!=r:wall4.append([g,r])
        tube.append([h,wall4])
        for g in range(561,568):
            need(all(atW(x,g,h)==(908<=x<=932)for x in range(903,938)),'board throat')
    board=city['3b']['entities'][0]
    need([board['x'],board['y'],board['width']]==[904,-568,32],'board')
    need(not city['3b']['triggers'] and cert('landmarks')['projection']['4']==['3','3b'],'routes')
    need(hoist.blocks()==[(232,152,24),(272,128,24),(224,104,24),(240,64,24)],'panels')
    return dict(roof=tube,vertical=heightL()[3],board=board,panel=bytesL(hoist.paper()))
def pulseV():
    D=transport.D
    f=lambda k:float(np.float32(k))
    step=QV(f(.0166667))
    span=[max(D[i]-D[i-j] for i in range(j,31)) for j in range(14)]
    need(span[2]==1 and span[13]==5,'motion')
    for base in (240,186,131,120):
        val=base*step+QV(1,2**20)
        bound=int(val)+min(1,2*(val-int(val)))
        need(1000*bound<={240:4001,186:3201,131:2368,120:2001}[base],'rise')
    cycles=calendarG()
    need(cycles['wait']==[4,6,10,12,30],'timer')
    credit=[]
    for i in range(10):
        p=482000+i*4001
        if i:
            need(p>=481000+5000+(i-1)*4001,'last slat')
        credit.append(p)
    need(max(credit)<518010,'grant ceiling')
    # Horizontal AirTime after a new rightward WB. V is the true
    # post-friction speed on the last (blocked) read, before optional +40.
    # At most 25 columns incl remainders, sum the preceding lower speeds.
    need(f(f(400)*f(.65))*float(step)>4.33,'air friction')
    ncases=[];allcost=[]
    for n in range(1,21):
        rate=QV(43,10)
        slack=QV(1,3000)*n
        num=6*(25+slack)/step/n-3*rate*(n+1)+QV(1,100)
        limit=9001//n-12*(n+1)
        need(num<limit and f(1/60)<float(step),'free sweep')
        for h in range(4):
            for add in [0,1]:
                possible=518010+3201*n+(h+1)*(2001 if add else 3201)>=547000
                cost=1020+240*add
                if possible:cost=max(cost,limit+240*add)
                need(cost<=1430 and (not possible or n>=6+add),'joint bill')
                allcost.append(cost)
        ncases.append([n,limit,float(num),max(allcost[-8:])])
    need(max(allcost)==1429,'attainable numerical maximum only')
    return dict(timer=cycles,span=span,ceilings=credit,flights=ncases)
def initialV():
    p=oldV()
    a=dict(**p['parents'],gable4=sh(GD/'certificate.json'))
    need(all(sh(P/k/'certificate.json')==v for k,v in a.items()),'prices')
    for k in ('shatter3b','gable4','lamina'):
        need(all(sh(P/k/y)==h for y,h in cert(k)['files'].items()),k)
    need(digestL(CHART)==p['height']['table']and bytesL(optics.world(4))==p['geometry']['grid']and
        curveG()==p['height']['movement'],'tariff and map')
    return a
def failV():
    examples={}
    for i in 'AB':
        q='toll'+i
        a,b=(gatePathV(q,x)for x in (False,True))
        v,w=(z.read_text(encoding='utf8').splitlines()for z in(a,b))
        differences=[[u,j]for u,j in zip(v,w,strict=True)if u!=j]
        need(len(differences)==(9 if i=='A'else 5)and
             all(u.startswith('loan ')and u.split()[:4]==j.split()[:4]for u,j in differences),'tie audit')
        need(couponsV(writerV(q))==couponsV(writerV('ledger'+i)),'same target')
        examples[i]=[sh(a),sh(b),differences]
    for k,d in dict(A='6a2585383ff71da128b1ad7fdbef591f4bf36bbacabf1190a7e8f6831ee727c1',
            B='2f44c0f51bd47189c27f3f548a1e0630ddbe5a31f99020843d2db6b873b74c9c',
            F='10fa8f324e9f70981dfdbf846d1f010628c62076e4ffb0795b160cd19f57bdaf').items():
        need(digestL(cutfile('north'+k))==d,'recovery')
    return examples
if __name__=='__main__':
    print(len(initialV()),len(linesV()),geometryV()['roof'],pulseV()['flights'][:2],list(failV()))
~~~~~~

<a id="src-vgate-py"></a>
## vgate.py

[回到本节](README.md)

~~~~~~python
"""Collect pointwise entry ceilings rather than require fast finish paths
to disappear. No projection from one speed box to a different entrance."""
from vport import *
def gateTextV(rule='base',check=False,scope='all'):
    s=auditG(rule)if check else wakeG(rule)
    s=chan.inject(s,'int gauge[10];',r'''int gauge[10];
constexpr int strideV=15;
struct EmitV {
    long long n=0;
    int top[strideV]{};
    void see(const Sky&a){
        n++;
        int v[]={a.wr[0],a.wr[1],a.wr[2],a.wr[3],a.wl[0],a.wl[1],a.wl[2],a.wl[3],
              a.mark,a.attack,a.extra,a.hop,a.refund,a.i2,a.kick&15};
        for(int i=0;i<strideV;i++)top[i]=max(top[i],v[i]);
    }
    void report(int t,int mark,int x)const{
        if(!n)return;
        cout<<"door "<<t<<" "<<mark<<" "<<x<<" "<<n;
        for(int v:top)cout<<" "<<v;
        cout<<"\n";
    }
} invoiceV[2][25];
''')
    s=subG(s,'        if(!a.ext[0]){unchangedHits++;return;}','    if(!possibleG(stopAt-day,y,q,a))',r'''        req(x>=172&&x<=196&&a.ext[0]<=1,"door outside");
        invoiceV[a.ext[0]][x-172].see(a);
        return;
    }
''')
    s=chan.inject(s,'        if(victory>=0){viewG(day);return 0;}',r'''        req(victory<0,"pilot");
        for(int g=0;g<2;g++)for(int j=0;j<25;j++){
            auto &u=invoiceV[g][j];
            u.report(day,g,j+172);
            u=EmitV{};
        }
''')
    return s
def gatePathV(k,check):return VT/(k+('.owed'if check else'.run'))
def inputV(label):
    return (GT if label in ('rise4b','grain4b')else VT)/(label+'.gate')
def runMeterV(s,f,lo,hi,n,tag,check=False,cap=521,other=(),time0=None):
    start=time.monotonic()
    p=gatePathV(tag,check)
    with tempfile.TemporaryDirectory(dir=VT)as d:
        t=Path(d);q=t/'ground';q.write_bytes(optics.world(4).encode())
        try:
            x=chan.hall.compile(t,s)
            u=wsl('/usr/bin/prlimit','--as=12516373448','--',x,q,CHART,f,
                    *map(str,(lo,hi,n,0,0,1)),*other,timeout=cap)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as a:
            j=VT/(tag+'-'+str(time.time_ns())+'.log')
            j.write_text(str(a)+'\n'+str(a.stderr)+'\n'+str(a.stdout),encoding='utf8')
            print(j.name,str(a.stderr)[:315],str(a.stdout)[-156:]);raise
    if p.exists():need(p.read_bytes()==u.encode(),'same run '+tag)
    else:p.write_bytes(u.encode())
    print(tag,'review' if check else 'producer',round(time.monotonic()-start,1),flush=True)
    return u
def gateBillsV(path):
    v,t=samplesL(path)
    doors=collections.defaultdict(list)
    for line in v:
        if not line.startswith('door '):continue
        d,m,x,*q=map(int,line.split()[1:])
        need(len(q)==16 and q[0]>0 and 0<=m<=1 and 172<=x<=196,'emission')
        doors[d,m].append((x,*q))
    return t,doors,v[-1]
def explainV(path):
    t,d,last=gateBillsV(path)
    print('visits',max(max(q[1:5])for q in t),sum(q[1]for q in t),last,flush=True)
    for (u,m),rows in sorted(d.items()):
        z=np.array(rows)
        print(u,m,len(z),int(sum(z[:,1])),list(map(int,np.max(z[:,2:],axis=0))),'peakX',int(z[z[:,2].argmax(),0]),flush=True)
def supplyV(text,maker=gateTextV):
    spec=text.lstrip('+!')
    tag,label,n,lo,hi,rule,*rest=spec.split(':')
    for review in ([False,True]if text.startswith('+')else[text.startswith('!')]):
        s=maker(rule,review,*rest)
        runMeterV(s,inputV(label),lo,hi,n,tag,review)
        p=gatePathV(tag,review)
        if review:need(sh(p)==sh(gatePathV(tag,False)),'mismatch')
    explainV(p)
if __name__=='__main__':
    for t in sys.argv[1:]:supplyV(t)
~~~~~~

<a id="src-vhit-py"></a>
## vhit.py

[回到本节](README.md)

~~~~~~python
"""Find origins that write large wall credit at high altitude."""
from vprobe import *
from vrefine import *
def trail(k,n,a,b=1,front=24):
    s=towerV('base',False,5)
    v=show(s,100)
    v=chan.inject(v,'    a.save(s);a.vx(0);',f'''    if(day=={n}&&s==1&&x==196&&y<{front}&&a.r>={a}&&a.r>=focusV){{
        focusV=a.r;victory=parent;finalKey=address(x,y,q,a,1);finalA=a;
    }}
    a.save(s);a.vx(0);''')
    runMeterV(v,cutfile('northA'),61,71,80,k)
if __name__=='__main__':
    for t in sys.argv[1:]:
        k,n,a=t.split(':')
        trail(k,int(n),int(a))
~~~~~~

<a id="src-vindex-py"></a>
## vindex.py

[回到本节](README.md)

~~~~~~python
"""The only chargeable traversal labels in this directory."""
from vwing import *
from vraw import rawV
from vbreach import hostedV
BANDS=dict(A=(39,41),B=(42,44),C=(45,47),D=(48,51),E=(52,56),F=(57,66))
FOLLOW=[
    (orderV,'capv230b:80_chain_31_1381_3:2:@b80'),
    (hostedV,'t80x:77_chain_1336_1336_1_6_1:2:capv230b'),
    (hostedV,'t75x:75_chain_1430_1430_1_6_1:2:@g75')]
def cupSpecV(i):
    a,b=BANDS[i];return f'north{i}:trunk4b:80:{a}:{b}:base'
def wingSpecV(i,bill=True):
    need(bill or i=='A','supplement')
    return ('ledger' if bill else 'lens')+i+':north'+i+':61:71:80:base'
def reportV(k,start):
    p=gatePathV(k,False);q=gatePathV(k,True)
    need(sh(p)==sh(q),'mismatch '+k)
    v,d,omega=gateBillsV(p)
    need([r[0] for r in v]==list(range(start+1,81))and
       all(len(r)==18 and min(r[1:5])>=0 and max(r[1:5])<2**24 for r in v),'coverage '+k)
    need(omega.startswith('OK '),'admissions')
    return dict(stats=list(map(int,omega.split()[1:])),digest=sh(p),peak=max(max(a[1:5])for a in v),
         visits=sum(a[1]for a in v)),d
def lowV(i,src):
    name,label,n,lo,hi,rule,_=cupOrderV(cupSpecV(i))
    a,d=reportV(name,lo)
    z=src['stream']['supplied']
    count=sum(z[t]for t in range(lo,hi+1))
    m,j,k,u,w,r=a['stats']
    need(m==src['stream']['records'] and j==k==count and 0<u<=k and w>0 and r==0,'lower feed')
    lines=gatePathV(name,False).read_text().splitlines()
    pages=[list(map(int,q.split()[1:]))for q in lines if q.startswith('page ')]
    rows=cutdata(name)
    need(rows.dtype.itemsize==80 and cutfile(name).stat().st_size==80*len(rows)and len(rows)>0,'binary cut')
    seen=0
    for t,c,e in pages:
        need(61<=t<=71 and seen+c==e and np.all(rows[seen:e]['t']==t),'cut page')
        seen=e
    need(seen==len(rows)and np.all(rows['t'][1:]>=rows['t'][:-1])and np.all(rows['pad']==0),'count')
    need(172<=minD(xf(rows))<=maxD(xf(rows))<=220 and 39<=minD(yf(rows))<=maxD(yf(rows))<=45 and
        maxD(rows['band']%16)<=12 and maxD(rows['heat'])<=11 and maxD(ix(rows))<=30,'domain')
    pairs=[bytesL(cupV(rule,b))for b in (False,True)]
    return dict(**a,code=pairs,tag=cupSpecV(i),cup=digestL(cutfile(name)),size=len(rows),pages=pages)
def highV(i,m,bill=True):
    key=wingSpecV(i,bill);name=key.split(':')[0]
    a,d=reportV(name,61)
    s=wingV if bill else rawV
    lg={}
    caps=couponsV(writerV(name))
    for (day,flag),actors in d.items():
        need(62<=day<=80 and actors and flag in (0,1),'mode')
        for x,amount,*r in actors:
            need(172<=x<=196 and amount>0 and len(r)==15 and min(r)>=0,'portal')
            need(not r[8] and (x>=193 or not r[0]),'resources at passage')
            if day not in lg:lg[day]=[0,0]
            lg[day][0]+=amount
            lg[day][1]=max(lg[day][1],r[0])
    h=[0]*81
    if bill:
        for d,vals in caps.items():
            need(62<=d<=80 and len(vals)==4 and min(vals)>=0,'coupon')
        for day,(_,v)in lg.items():h[day]=min(v,max(caps.get(day,[0])))
    else:
        need(not caps,'raw')
        for day,(_,v)in lg.items():h[day]=v
    n,q,t,w=a['stats']
    need(n==q==m['size']and q>=t>0 and w>0,'every packet')
    return dict(**a,tag=key,code=[bytesL(s('base',j)) for j in (False,True)],data=lg,caps=caps,bill=h[75:])
def followV(fn,spec):
    k,n,m,s,g,initial,lens=keysV(spec,fn)
    rev=keysV(spec,fn,True)[3]
    prod,x=samplesL(ledgeV(k));chk,y=samplesL(ledgeV(k,True))
    a=re.fullmatch(r'Cleared (\d+) red (\d+) tainted (\d+) support (\d+) terminal (\d+)',chk[-1])
    need(m==320 and a and len(chk)==n+1 and len(y)==n and x==y[:len(x)]and len(x)<=n,'continuity')
    seeds=75 if k=='capv230b' else 50
    need(all(not any(z[1:5]) for z in y[len(x):])and all(len(z)==23 and z[0]==j and
        min(z[1:5])>=0 and max(z[1:5])<1<<24 and z[1]==(seeds if j==1 else y[j-2][4]) for j,z in enumerate(y,1)),'actors')
    seen=sum(q[1]for q in y)
    need(sum(y[-1][20:23])==(seen-seeds if lens else 0),'parent intersection')
    cost,red,taint,stock,tips=map(int,a.groups())
    need(0<=taint<=seen and 0<=red<=cost and cost>=seeds+sum(sum(q[2:5])for q in y)+tips,'coverage')
    out=None
    if stock:
        need(seeds==75 and tips==16973 and stock==2198042 and prod[-1]=='root 75 75','prior')
        out=digestL(gridV(k));amount=0
        with gridV(k).open('rb') as f:
            for t in range(1,n+1):
                u,=struct.unpack('<I',f.read(4))
                need(u<1<<24 and (t<n or u==0),'size')
                cells=np.fromfile(f,dtype=pulseL,count=u)
                need(len(cells)==u,'cut')
                if u:
                    j=cells['w']&0xffffff
                    need(np.all(j[1:]>=j[:-1]),'ordering')
                amount+=u
            need(stock==amount and not f.read(1),'extra')
    else:
        need(seeds==50 and not any([tips,red,taint,gridV(k).exists()])and prod[-1]=='excluded '+str(n)
             and not any(k.startswith('Goal ')for k in prod),'nonempty')
    return dict(recipe=spec,name=fn.__name__,days=n,inputs=seeds,visits=seen,peak=max(max(q[1:5])for q in y),
        levels=[cost,red,taint,stock,tips],code=[bytesL(s),bytesL(rev),bytesL(g)],evidence=[sh(ledgeV(k)),sh(ledgeV(k,True))],
        paper=digestL(initial)if initial else None,prior=digestL(lens)if lens else None,table=out)
def chainV():
    src=receiverV()
    p=np.memmap(inputV('trunk4b'),mode='r',dtype=grainG)
    z=p[p['y']<=5]
    need(src['dates']==[39,66] and minD(p[p['y']>5]['y'])==55 and not maxD(z['mark']) and
         minD(z[z['wr']>0]['x'])>=193 and minD(z['x'])>=172 and maxD(z['x'])<=196,'fixed doors')
    need([j for lo,hi in BANDS.values()for j in range(lo,hi+1)]==list(range(39,67)),'unique cohort')
    lower={i:lowV(i,src)for i in BANDS}
    upper={i:highV(i,lower[i])for i in BANDS}
    extra=highV('A',lower['A'],False)
    doors=sum(s['stats'][1]for s in lower.values())
    offered=sum(s['size']for s in lower.values())
    need(doors+len(z)==src['stream']['records']==9372572,'purchases')
    final=[max(src['terminal'][j+75][3],min(upper['A']['bill'][j],extra['bill'][j]),
       *[upper[k]['bill'][j]for k in 'BCDEF']) for j in range(6)]
    need(max(final[:2])<=1336 and max(final[2:])<=1430,'consumer')
    tar={f.split(':')[0]:followV(h,f)for h,f in FOLLOW}
    need(tar['t80x']['prior']==tar['capv230b']['table']and tar['t75x']['paper']==digestL(rootV(75)),'successor')
    return dict(source=src,early=lower,late=upper,second=extra,gate=final,offered=offered,purchases=doors,successor=tar)
def replayV(labels):
    left=set(labels);sparse=bool(left)
    def yes(k):
        if not sparse:return True
        if k in left:left.remove(k);return True
        return False
    if yes('trunk4b'):receiverV(live=True)
    for i in BANDS:
        if yes('north'+i):cupRunV('!'+cupSpecV(i))
        if yes('ledger'+i):towerRunV('!'+wingSpecV(i),wingV,1)
    if yes('lensA'):towerRunV('!'+wingSpecV('A',False),rawV,1)
    for fn,spec in FOLLOW:
        if yes(spec.split(':')[0]):runV(spec,fn,True)
    need(not left,'unknown labels')
if __name__=='__main__':
    if len(sys.argv)>1:replayV(sys.argv[1:])
    else:
        r=chainV();print(r['gate'],r['purchases'],r['offered'])
~~~~~~

<a id="src-vlast-py"></a>
## vlast.py

[回到本节](README.md)

~~~~~~python
"""Any large east balance at the seam has a last writer. Price this event
before different amounts and lifetimes are joined. It is not sufficient
that a bigger but older balance and a newer but smaller balance exist."""
from vrefine import *
def chargeV(rule='base',check=False,k=5,mode=0,flags=0):
    s=dustV(rule,check,k,mode,flags)
    s=chan.inject(s,'int gauge[10];',r'''int gauge[10];
struct WriterV {
    int v=0,f=0,dy=0,fy=0,h=0,heat=0,ptr=0,q=0,lease=0,ay=0;
    void visit(int x,int y,int phase,const Sky&a,int offset){
        (void)x;
        int rise=max(int(a.u),YS*131);
        if(a.high)rise=max(rise,(160+trip[a.lease].up)*YS);
        if(a.i2||a.kick&15)rise=YS*240;
        int available=Q;
        if(!(a.kick&15)&&!a.i2){
            available=a.ay;
        }
        int credit=available+a.u+1+offset*(rise+1);
        if(a.kick&15)credit+=Q*offset;
        if(credit<(y-5)*Q)return;
        if(a.r>v){
            v=a.r;f=y;dy=a.u;fy=rise;h=a.high;heat=a.i2;ptr=a.kick&15;q=phase;lease=a.lease;ay=available;
        }
    }
    void row(int d,int step)const{
        if(v)cout<<"loan "<<d<<' '<<step<<' '<<v<<' '<<f<<' '<<dy<<' '<<fy<<' '<<h<<' '<<heat<<' '<<ptr<<' '<<q<<' '<<lease<<' '<<ay<<"\n";
    }
} earningsV[81][4];''')
    s=chan.inject(s,'    a.save(s);a.vx(0);',r'''    if(s==1&&a.r>0&&y<=25){
        for(int h=0;h<=3&&day+h<=stopAt;h++)earningsV[day+h][h].visit(x,y,q,a,h);
    }
    a.save(s);a.vx(0);''')
    return chan.inject(s,'    req(!seen&&f.eof()',r'''    for(int d=1;d<=stopAt;d++)for(int h=0;h<=3;h++)earningsV[d][h].row(d,h);
    req(!seen&&f.eof()''')
def writerV(tag,check=False):
    p=gatePathV(tag,check)
    vv,t=samplesL(p)
    return [list(map(int,v.split()[1:]))for v in vv if v.startswith('loan ')]
def couponsV(a):
    top={i:[0]*4 for i in sorted(set(v[0]for v in a))}
    for d,h,z,*_ in a:top[d][h]=z
    return top
def issueV(text,fn=chargeV):
    tag=text.lstrip('+!').split(':')[0]
    towerRunV(text,fn,1)
    print('issued',couponsV(writerV(tag)),flush=True)
if __name__=='__main__':
    for t in sys.argv[1:]:issueV(t)
~~~~~~

<a id="src-vledger-py"></a>
## vledger.py

[回到本节](README.md)

~~~~~~python
"""Report actuator and motion capabilities above the moving contact.
Phase plates may be examined with min/max reductions without inventing
a unique predecessor; all doors are still charged."""
from vcrest import *
def fieldV(rule='base',check=False,depth=36,setting=0):
    s=crestV(rule,check,depth)
    if int(setting)&1:
        # Use every valid one-sided split at the east closing wall.
        s=chan.inject(s,'if(q!=C)key|=K(a.high?a.high:0)<<59;', r'''if(q!=C)key|=K(a.high?a.high:0)<<59;
        if(x>=172&&y<=40){
           key=(key&~(K(7)<<56))|(K(a.l>=0&&a.r>=0?0:a.r<0?1:2)<<56);
           key|=K(bool(a.i2))<<58;
           key=(key&~(K(15)<<49))|(K(min(15,max(0,(band-719)/64)))<<49);
        }''')
    s=chan.inject(s,'int gauge[10];',r'''int gauge[10];
struct ValV {
    int y=196,k[8]{};
    void see(int f,int x,int q,Sky a){
        if(f<y){y=f;k[0]=x;k[1]=q;k[2]=a.r;k[3]=a.wr[0];k[4]=a.u;k[5]=a.i2;k[6]=a.source;k[7]=a.high;}
    }
    void row(int day,int index){
        if(y==196)return;
        cout<<"cut "<<day<<" "<<index<<" "<<y;
        for(int i:k)cout<<" "<<i;
        cout<<"\n";
    }
} catV[14];''')
    s=chan.inject(s,'    if(y<=72)census(0,x);',r'''    if(a.ext[0]&&x>=172){
        if(a.charged)catV[0].see(y,x,q,a);
        if(a.i2)catV[1].see(y,x,q,a);
        if(q==F)catV[2].see(y,x,q,a);
        if(q==B)catV[3].see(y,x,q,a);
        if(a.r>1270)catV[4].see(y,x,q,a);
        if(a.r>1590)catV[5].see(y,x,q,a);
        if(a.r>2400)catV[6].see(y,x,q,a);
        if(a.wr[0]>1270)catV[7].see(y,x,q,a);
        if(a.wr[0]>1590)catV[8].see(y,x,q,a);
        if(a.wr[0]>2400)catV[9].see(y,x,q,a);
        if(q==R)catV[10].see(y,x,q,a);
        if(a.hop)catV[11].see(y,x,q,a);
        if(a.kick&15)catV[12].see(y,x,q,a);
        if(a.r>1260&&a.u>=6300)catV[13].see(y,x,q,a);
    }
    if(y<=72)census(0,x);''')
    return chan.inject(s,'        req(victory<0,"pilot");','''        for(int h=0;h<14;h++){catV[h].row(day,h);catV[h]=ValV{};}
        req(victory<0,"pilot");''')
if __name__=='__main__':
    for t in sys.argv[1:]:supplyV(t,fieldV)
~~~~~~

<a id="src-vline-py"></a>
## vline.py

[回到本节](README.md)

~~~~~~python
"""Taper the upper arm of room 4 at a last passage above both slats.
No proposed cup values are inserted into the actual game or simulator."""
from vcut import *
def towerV(rule='base',check=False,controls=0,want=0):
    controls,want=map(int,(controls,want))
    s=gateTextV(rule,check)
    s=s[:s.index('int main(int argc,char**argv)')]+(VD/'tower.cc').read_text()
    c=chan.inject
    s=c(s,'void settle(int x,int y,int q,Sky a){','''void settle(int x,int y,int q,Sky a){
    if(y>45||x<172||x>220)return;''')
    s=c(s,'    key|=K(motor)<<29;','    key|=K((a.kick&15)?motor:30)<<29;')
    code='''    key&=(K(1)<<40)-1;
    key|=K(a.d<=-901?0:a.d<=0?1:a.u<0?3:2)<<40;
    key|=K(a.r<0?2:a.l<0?1:0)<<42;
    key|=K(bool(a.wr[0]))<<44;
    key|=K(bool(a.half)+2*bool(a.jump))<<45;
    key|=K(bool(a.refund))<<47;
    key|=K(bool(a.hop))<<48;
    if(band>=725){
        key|=K(min(15,1+(band-725)/104))<<49;
        key|=K((!!a.wr[1])+ (!!a.wr[2])+ (!!a.wr[3]))<<53;
        key|=K(bool(a.r>=1000))<<55;
    }
    key|=K(min(7,int(a.i2)))<<56;
    if(q!=C)key|=K(a.high?a.high:0)<<59;
'''
    s=c(s,'    if(q==C)key=',code+'    if(q==C)key=')
    if controls&1:
        s=c(s,'// Receiver-specific refinements.', '''// Tighten physical time from the actual supply: at most
                // ten uses, counting the first (initial delay 0.16).
                if(a.i2)--a.i2;
                if(!a.i2)a.source=0;''')
    if controls&2:
        s=c(s,'    graceNow=grace;', '''    if(y<=34){b.i2=b.source=0;}
    graceNow=grace;''')
    if controls&4:
        # NOT at settlement (the camera may zero an opposing velocity).
        # The actor is still in this room, before refund / WSR processing.
        s=c(s,'    if(b.refund)b.reverse(130*XS);','''    if(y<=22 && x<196)b.drop(1);
    if(b.refund)b.reverse(130*XS);''')
    if want:
        s=c(s,'            if(z.t>=(unsigned)start', '            if(phase(z.k)=='+str(want-1)+'&&z.t>=(unsigned)start')
    return s
def towerRunV(k,fn=towerV,short=0):
    word=k.lstrip('+!')
    tag,archive,start,end,n,rule,*rr=word.split(':')
    for check in ([False,True]if k.startswith('+')else[k.startswith('!')]):
        s=fn(rule,check,*rr)
        runMeterV(s,cutfile(archive),start,end,n,tag,check)
        p=gatePathV(tag,check)
        if check:need(sh(p)==sh(gatePathV(tag,False)),'report')
    if not short:explainV(p)
    else:
        v,a,r=gateBillsV(p)
        print(tag,sum(z[1]for z in v),max(max(z[1:5])for z in v),r,flush=True)
        for d in sorted(set(k[0]for k in a)):
            top=sum([a.get((d,i),[])for i in (0,1)],[])
            print(d,*[max([p[j]for p in top if test(p)]+[0])for j,test in [(2,lambda p:p[0]!=196),(2,lambda p:p[0]==196),(10,lambda p:True),(11,lambda p:True)]],flush=True)
if __name__=='__main__':
    for k in sys.argv[1:]:towerRunV(k,short=1)
~~~~~~

<a id="src-vmovie-py"></a>
## vmovie.py

[回到本节](README.md)

~~~~~~python
"""Counterexample to a compressed seam as an interchangeable exact state.
Three full input prefixes, no injected player state or game operation."""
from vraw import *
def rollV(write=False):
    p=g.join(g.ROW[:4]);h=g.join(g.ROW[:4],enter_after_last=True)
    need(h[:len(p)]==p and h[len(p):]==['40,R,U,G,K,X']and p[-1]=='1,R,U,G,K,X','transition')
    keys=[p[-1],'1,R','1']
    sources=[p[:-1]+[z]+h[len(p):]for z in keys]
    clips=[v+tail for v in sources for tail in [[],g.ROW[4]]]
    allruns=g.runs([dict(inputs=j,stop_on_room=False,player=True,time=True)for j in clips])
    data=[];movie=[]
    for i,z in enumerate(keys):
        a,b=allruns[2*i:2*i+2]
        n=len(a['frames'])
        need(a['times']==b['times'][:n]and a['frames']==b['frames'][:n]and a['room']=='3b','honest prefix')
        v=a['player'];q=a['frames'][-1]
        need(q[1:]==[932,-561,0,-105,'Normal',1,0] and a['times'][-1]==529*170000 and
           v['wallSpeedRetentionTimer']==.06 and v['dashAttackTimer']<=0 and not v['hopWaitX'] and
           v['wallBoostTimer']<=0 and v['DashDir']==[0,-1],'intake')
        need(allruns[1]['frames'][:n-41]==a['frames'][:n-41],'one edit')
        tips=b['frames'][n-1:n+5]
        film=b['frames'][n-1:]
        movie.append(film)
        door=[s for s in b['events']if s[1:] == ['room','5']]
        need(len(door)==int(i==0) and not [s for s in b['events']if s[1]=='death'],'destination')
        data.append(dict(input=z,prior=v['wallSpeedRetained'],timer=v['wallSpeedRetentionTimer'],next=tips,
          last=b['frames'][-1],door=door,at=b['times'][-1]//170000))
    need(all(movie[0][:4]==v[:4] for v in movie) and len({v[4][3]for v in movie})==3,'same then different')
    need([x['prior'] for x in data]==[202.33322,162.33322,155.8332]and
          [x['at']for x in data]==[617,620,620],'response')
    report=dict(source=sh(g.START),exe=sh(g.EXE),inputs=bytesL(json.dumps(clips)),
        held=h[len(p):],successor=g.ROW[4],fee=529,ordinaryHypothesisOnly=True,runs=data)
    keep(VD/'movie.json',report,write)
    return report
if __name__=='__main__':
    a=rollV('--write'in sys.argv);print([x['prior']for x in a['runs']])
~~~~~~

<a id="src-vport-py"></a>
## vport.py

[回到本节](README.md)

~~~~~~python
"""Re-use the sealed prefix of Gable4 with no t=74 assumption.
No narrow 'flat4' mask and no clearance is consumed here."""
from vbase import *
def receiverV(label='trunk4b',record=False,live=False):
    old=oldV()['cold'][label]
    fn,tag=selectG(label)
    data=inspectG(label)
    need(old==data and tag.split(':')[0]==label and label in ('rise4b','trunk4b','grain4b'),'supply')
    file=VT/(label+'.gate')
    if label in ['rise4b','grain4b']:file=GT/file.name
    if live:
        with tempfile.TemporaryDirectory(dir=VT)as d:
            t=Path(d);fresh=t/'gates'
            if record:need(not file.exists(),'immutable handoff')
            def write(s):return writeG(s,fresh)
            # The independent full traversal must reproduce the entire scalar report.
            z=pilotG(tag,fn,'verify',patch=write)
            need(z==ledgeG(label,True).read_text(encoding='utf8'),'same scalar')
            if record:fresh.rename(file)
            elif label=='trunk4b':need(digestL(fresh)==digestL(file),'same order')
            else:
                f=chan.hall.compile(t,fileG('gsort.cc'))
                need(wsl(f,fresh,file).strip()=='same '+str(old['counts'][-1]),'same set')
    need(file.stat().st_size==64*old['counts'][-1],'bytes')
    p=np.memmap(file,mode='r',dtype=grainG)
    need(np.all(p['t'][:-1]<=p['t'][1:]),'order')
    stats=plainG(p)
    lines={}
    for d in stats['hits']:
        q=p[(p['t']==d)&(p['y']<=5)]
        lines[d]=[len(q),minD(q['x']),maxD(q['x']),maxD(q['wr']),maxD(q['wl']),maxD(q['atk']),maxD(q['c'])]
    x=stats['supplied']
    return dict(anchor=digestL(file),source=data['anchors']['reviewer'],dates=[min(x),max(x)],terminal=lines,stream=stats)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        x=receiverV(arg.lstrip('+!'),arg[0]=='+',arg[0]in '+!')
        print(arg,x['anchor'],x['dates'],x['terminal'],flush=True)
~~~~~~

<a id="src-vprobe-py"></a>
## vprobe.py

[回到本节](README.md)

~~~~~~python
"""Cut diagnostics only; never used for clearance."""
from vline import *
def show(s,at,count=1):
    s=s.replace('a.r+a.wr[0]/2+a.ay/10+a.u/10','max(int(a.r),int(a.wr[0]))*20000+a.u')
    return mx.overlay(s,[
     ('mode=0;history=false;', 'mode=0;history=true;'),
     ('int gauge[10];', 'int gauge[10],focusV=0;'),
     ('        invoiceV[a.ext[0]][x-172].see(a);', f'''        if(day=={at}&&a.wr[0]>focusV){{
            focusV=a.wr[0];victory=parent;finalKey=key;finalA=a;
        }}
        invoiceV[a.ext[0]][x-172].see(a);'''),
     ("<<int(a.ext[0])<<'\\n';","""<<int(a.ext[0])<<' '<<int(a.refund)<<' '<<int(a.hop)<<' '<<a.wr[1]<<' '<<a.wr[2]<<' '<<a.wr[3]<<' '<<a.by<<' '<<a.bx<<'\\n';"""),
      ('        req(victory<0,"pilot");', '        if(victory>=0){viewG(day);return 0;}')])
def probe(s,k,n,archive):
    runMeterV(show(s,n),cutfile(archive),51,71,80,k)
    for l in gatePathV(k,False).read_text().splitlines():
        if l.startswith('state')or l.startswith('Goal'):print(l)
if __name__=='__main__':
    for a in sys.argv[1:]:
        k,n,g,archive=a.split(':')
        probe(towerV('base',False,int(g)),k,int(n),archive)
~~~~~~

<a id="src-vraw-py"></a>
## vraw.py

[回到本节](README.md)

~~~~~~python
"""A second tessellation for the early cohort. No flight tags or
writer price: take the actual upper witness W at the door."""
from vaging import *
def rawV(rule='base',check=False):
    s=ageV(rule,check,5,0)
    s=subG(s,'struct WriterV','constexpr int strideV','')
    s=subG(s,'    if(s==1&&a.r>0&&y<=25){','    a.save(s);','')
    return subG(s,'    for(int d=1;d<=stopAt;d++)for(int h=0;h<=3;h++)earningsV','    req(!seen&&f.eof()','')
if __name__=='__main__':
    for k in sys.argv[1:]:towerRunV(k,rawV,1)
~~~~~~

<a id="src-vrefine-py"></a>
## vrefine.py

[回到本节](README.md)

~~~~~~python
"""Do not merge old wall credit across ages; split only when it can
persist to the next room. No forced refund in the following read."""
from vline import *
def dustV(rule='base',check=False,k=5,mode=1,kind=0):
    s=towerV(rule,check,int(k)&7)
    m=int(mode)
    flags=int(kind)
    bins=('''    key&=(K(1)<<40)-1;
    // High jump timer and Y bin; a positive loan/burst needs actual clearance.
    if(SELECT){
        unsigned h=0;
        auto fold=[&](int t){h=h*109U+unsigned(t);};
        fold(a.half+12*int(a.jump));fold(a.high);
        fold(a.attack);fold(a.hop);fold(a.refund);
        fold(a.l<0?1:a.r<0?2:0);
        fold((a.d+24000)/500);fold((a.u+24000)/230);
        fold((a.r+31000)/86);fold(a.wr[0]/97);
        fold(a.ay/300);fold(a.by/436);
        fold(a.i2);fold(a.kick&15);fold(a.source/3);
        fold(a.wr[1]>0);fold(a.wr[2]>0);fold(a.wr[3]>0);
        h^=h>>15;h*=4277164709U;
        key|=K(h>>9)<<40;
    }else{
        key|=K(a.r<0?2:a.l<0?1:0)<<40;
        key|=K(a.d<=0?0:1)<<42;
        key|=K(bool(a.wr[0]))<<43;
        key|=K(bool(a.half)+2*bool(a.jump))<<44;
        key|=K(bool(a.refund))<<46;
        key|=K(bool(a.hop))<<47;
        key|=K(min(63,max(0,(band-602)/102)))<<48;
        key|=K(a.i2)<<54;
        if(q!=C)key|=K(a.high)<<59;
    }
''').replace('SELECT',[
        'false','y<=29&&band>900','y<=40&&band>890','(x>=190||y<=25)&&band>990',
        'y<=32&&(a.high||band>1100)','band>1650&&y<34','y<30&&band>1400',
        'y<=34&&(a.i2||band>1200)'][m])
    i=s.index('    key&=(K(1)<<40)-1;');j=s.index('    if(q==C)key=',i)
    s=s[:i]+bins+s[j:]
    if flags&1:
        s=chan.inject(s,'if(y<=22 && x<196)b.drop(1);', 'if(y<=24 && x<196)b.drop(1);')
    if flags&2:
        s=chan.inject(s,'if(y<=22 && x<196)b.drop(1);','if(y<=36 && x<196)b.drop(1);')
    return s
if __name__=='__main__':
    for k in sys.argv[1:]:towerRunV(k,dustV,1)
~~~~~~

<a id="src-vsky-py"></a>
## vsky.py

[回到本节](README.md)

~~~~~~python
from vbase import *
def wedgeV(s):
    # In 3b all terrain used in the snap test is free of spikes.
    return mx.overlay(s,[
        ('    pose(x,f,q,a);','''    if(q!=F||a.ground||!at(x,f).snap||(!rock(x,f+3)&&!(crossbar(x)&&f<=py&&f+3>py)))
        pose(x,f,q,a);'''),
        ('        s.attack=s.extra=s.i2=0;\n        if(q==U)q=T;', '''        int one=a.nudge[h][0],two=a.nudge[h][1];
        if((one&&abs(one)<=4&&s.r<=0)||(two&&abs(two)<=4&&s.l<=0))return;
        if(one&&two&&abs(one)<=4&&abs(two)<=4)return;
        s.attack=s.extra=s.i2=0;
        if(q==U)q=T;'''),
        ('    if(inlet&&levelId==33&&day==8){', '''    if(inlet&&day<=3){
        int d=day==1?173:day==2?170:168;
        if(x<36||x>60||q!=N||y<d||y>d+(day>1))return;
        int low=day==3&&y==168?4497:6300-901*day;
        a.d=cl(a.d,-low);
        a.ay=cl(a.ay,1800+8701*day-(175-y)*3600);
        if(a.d+a.u<0||a.ay+a.by<Q)return;
    }
    if(inlet&&levelId==33&&day==8){''')])
def splitV(s,k,l,m):
    # finerL can overwrite the attack/refund/AutoJump controls. Set
    # compulsory fields in the fore- AND suffix, and only split in between.
    i=s.index('    key=(key&~(K(1)<<62))')
    j=s.index('    if(day<=8)key|=',i)
    return finerL(s[:i]+'    if(day<=6)key|=',k,l,m).split('    if(day<=6)key|=')[0]+s[i:]
def jacketV(n,scheme,level,right,reach=3,left=30000,entry='D',lo=0,hi=0,grain=0,price=0):
    a,b,s,w=orderV(n,scheme,level,right,reach,left,entry)
    s=wedgeV(s)
    if int(lo):s=splitV(s,*map(int,[lo,hi,grain]))
    if int(price)&1:
        s=chan.inject(s,'for(int m=0;m<2;m++){','for(int m=0;m<1;m++){')
    return a,b,s,w
if __name__=='__main__':
    for t in sys.argv[1:]:multiV(t,jacketV)
~~~~~~

<a id="src-vwing-py"></a>
## vwing.py

[回到本节](README.md)

~~~~~~python
"""Is there a large *new* right credit at the upper passage? An old
large WR, due later, cannot be contemporaneous with a fresh large WR."""
from vaging import *
def wingV(rule='base',check=False,k=5,mode=0,flags=0,feature=0):
    s=ageV(rule,check,k,mode,flags,0)
    c=chan.inject
    s=mx.overlay(s,[
     ('    if(q==C)key=', '''    key=(key&~(K(63)<<53))|(K(a.ext[1])<<53);
    if(q==C)key='''),
     ('    impulse(p,i==1);', '''    p.ext[1]=i==2&&p.r>0&&p.i2?1:0;
    impulse(p,i==1);'''),
     ('void airborne(int x,int y,Sky p){','''void airborne(int x,int y,Sky p){
    if(p.ext[1])++p.ext[1];'''),
     ('        Sky w=a;w.attack=0;', '        Sky w=a;w.ext[1]=0;w.attack=0;'),
     ('                w.tall();w.ageJump();','                w.ext[1]=0;w.tall();w.ageJump();'),
     ('    Sky s=v;s.vx(0);','    Sky s=v;s.ext[1]=0;s.vx(0);'),
     ('    a.save(s);a.vx(0);','    a.ext[1]=0;a.save(s);a.vx(0);'),
     ('    if(y>45||x<172||x>220)return;', '''    if(y>45||x<172||x>220)return;
    if(a.ext[1]&32)a.ext[1]=0;
    req(a.ext[1]<29&&(!a.ext[1]||q==N),"air lane");'''),
     ('    if(a.r>v){','''    int creditX=a.r;
        if(a.ext[1]&&phase==N&&!a.i2){
            int n=(a.ext[1]&31)-1;
            bool finish=a.ext[1]&32;
            // n full free motions plus the impact and up to 3 more.
            int riseCap=finish?2001:3201;
            if(518010+3201*n+(1+offset)*riseCap<547000)
                creditX=min(creditX,finish?1260:1020);
            if(n>0){
                int maxv=9001/n-12*(n+1)+(finish?240:0);
                creditX=min(creditX,max(finish?1260:1020,maxv));
            }
        }
        // The printed maximizer must be independent of enumeration order.
        array<int,10> score={creditX,y,a.u,rise,a.high,a.i2,a.kick&15,phase,a.lease,a.ext[1]};
        array<int,10> held={v,f,dy,fy,h,heat,ptr,q,lease,tag};
        if(creditX>0&&score>held){'''),
     ('            v=a.r;f=y;','            v=creditX;tag=a.ext[1];f=y;'),
     ('int v=0,f=0,dy=0,fy=0,','int tag=0,v=0,f=0,dy=0,fy=0,'),
     ("<<lease<<' '<<ay<<","<<lease<<' '<<tag<<")])
    # Only the normal jump from within the eastern probe interval uses
    # the second encoding, never the ordinary jump response to a dash.
    s=c(s,'        z=b;z.i1=shortWall;z.refund=12;', '''        z=b;z.i1=shortWall;
        if(z.ext[1])z.ext[1]+=33;
        z.refund=12;''')
    s=c(s,'        after(x,y,z,0);\n    }\n    if(a.ground&&cell.in[1]', '''        if(z.ext[1])z.ext[1]+=33;
        if(z.ext[1]){z.attack=z.extra=z.grace=0;z.refund=0;z.nojump();z.jump=11;z.vy(105*YS);impulse(z);prepare(x,y,N,z);}
        else after(x,y,z,0);
    }
    if(a.ground&&cell.in[1]''')
    return s
if __name__=='__main__':
    for t in sys.argv[1:]:issueV(t,wingV)
~~~~~~
