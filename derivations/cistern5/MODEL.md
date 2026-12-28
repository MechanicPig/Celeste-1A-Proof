# cistern5 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Cistern.lean](Cistern.lean)

- [cash.lean](#src-cash-lean)
- [cbase.py](#src-cbase-py)
- [cearly.py](#src-cearly-py)
- [ceast.py](#src-ceast-py)
- [cempty.py](#src-cempty-py)
- [cengine.py](#src-cengine-py)
- [cfacts.py](#src-cfacts-py)
- [cfee.py](#src-cfee-py)
- [cfeesolo.py](#src-cfeesolo-py)
- [ckernel.py](#src-ckernel-py)
- [clatch.py](#src-clatch-py)
- [clead.py](#src-clead-py)
- [clock.cc](#src-clock-cc)
- [cloose.py](#src-cloose-py)
- [cmovie.py](#src-cmovie-py)
- [cnegative.py](#src-cnegative-py)
- [cpeak.py](#src-cpeak-py)
- [cpilot.cc](#src-cpilot-cc)
- [cpress.cc](#src-cpress-cc)
- [croot.py](#src-croot-py)
- [cshaft.py](#src-cshaft-py)
- [csift.cc](#src-csift-cc)
- [ctag.py](#src-ctag-py)
- [ctest.cc](#src-ctest-cc)
- [ctoll.py](#src-ctoll-py)
- [ctrial.py](#src-ctrial-py)
- [cverify.py](#src-cverify-py)
- [Steps.lean](#src-steps-lean)
- [verify_cistern.py](#src-verify-cistern-py)
- [width.py](#src-width-py)

<a id="src-cash-lean"></a>
## cash.lean

[回到本节](README.md)

~~~~~~lean
/- Escape by a last charged suffix. The movement transfer and game
semantics are separate proof obligations; no optimal suffix equality. -/
inductive Trail {A : Type} (r : A → A → Prop) : Nat → A → A → Prop where
  | first (x) : Trail r 0 x x
  | thenDo {n x y z} : Trail r n x y → r y z → Trail r (n+1) x z

theorem follow {A B : Type} {rel : Nat → A → B → Prop}
    {run : A → A → Prop} {cover : B → B → Prop}
    (s : ∀ n x y u, rel n x u → run x y → ∃ v, cover u v ∧ rel (n+1) y v)
    {a b : A} {u : B} {d : Nat} (starts : rel 0 a u) (p : Trail run d a b) :
    ∃ v, Trail cover d u v ∧ rel d b v := by
  induction p with
  | first => exact ⟨u,.first u,starts⟩
  | thenDo _ next ih =>
    obtain ⟨w,g,i⟩ := ih starts
    obtain ⟨v,f,j⟩ := s _ _ _ _ i next
    exact ⟨v,.thenDo g f,j⟩
theorem firstAt {A : Type} {run : A → A → Prop} (q : A → Prop)
    {n : Nat} {a b : A} (p : Trail run n a b) :
    (¬q a ∧ ¬q b ∧ Trail (fun x y => run x y ∧ ¬q y) n a b) ∨
    (∃ i j r, i+j=n ∧ q r ∧ Trail (fun x y => run x y ∧ ¬q x) i a r ∧ Trail run j r b) := by
  induction p with
  | first x =>
    by_cases z : q x
    · exact .inr ⟨0,0,x,rfl,z,.first x,.first x⟩
    · exact .inl ⟨z,z,.first x⟩
  | @thenDo n a b c _ nxt ih =>
    rcases ih with ⟨ha,hb,pp⟩ | ⟨i,j,r,e,h,u,v⟩
    · by_cases s : q c
      · have both : ∀ {k x y}, Trail (fun x y => run x y ∧ ¬q y) k x y →
            ¬q x → Trail (fun x y => run x y ∧ ¬q x) k x y ∧ ¬q y := by
          intro k x y path
          induction path with
          | first => exact fun hx => ⟨.first _,hx⟩
          | thenDo _ step prev =>
            intro hx; obtain ⟨g,l⟩ := prev hx
            exact ⟨.thenDo g ⟨step.1,l⟩,step.2⟩
        exact .inr ⟨n+1,0,c,rfl,s,.thenDo (both pp ha).1 ⟨nxt,hb⟩,.first c⟩
      · exact .inl ⟨ha,s,.thenDo pp ⟨nxt,s⟩⟩
    · exact .inr ⟨i,j+1,r,by omega,h,u,.thenDo v nxt⟩

theorem suffixClock {l r x y : Nat} (e : l ≤ r) (a : x = r+y) : l+y ≤ x := by omega
theorem phaseShift {r n j i : Nat} (e : 13 ≤ r) (s : n ≤ r+74) (z : i+7+r ≤ j)
    (y : j ≤ n) :
    i+20 ≤ j-(r-13) ∧ n-(r-13) ≤ 87 ∧ n-j = n-(r-13)-(j-(r-13)) := by omega
theorem calendarShift {r n j : Nat} (e : 13 ≤ r) (s : n ≤ r+74) (z : r+7 ≤ j)
    (p d : Nat) :
    j+min d (12-p)-(r+7) = j-(r-13)+min d (12-p)-20 ∧ n-j ≤ 67 := by omega
theorem clockLimit {q h : Nat} (n : q ≤ 38) (p : h ≤ q+9) : h+14 ≤ 61 := by omega
theorem grantAge {d i : Nat} (e : 48 ≤ d) (z : 38 ≥ i) : i+10 ≤ d := by omega
theorem westRoof {a b g h : Nat} (s : 954 ≤ g) (endLow : h ≤ 898)
    (fall : g ≤ h + 10*(b-a+1)) : a+5 ≤ b := by omega
theorem eastWarm {g e t : Nat} (has : 899000 ≤ g+4001*e)
    (win : 1000*t ≤ 899000-g) (k : Nat) (pos : k > 0)
    (tax : k*4001 < 1000*t) : k < e := by omega
theorem springWarm {g e : Nat} (has : 886000 ≤ g+4001*e) (k : Nat) (pos : k > 0)
    (tax : (k-1)*4001 < 886000-g) : k ≤ e := by omega
theorem hitCost {left k a b : Nat} (tooShort : left < min (k+a) (37+b))
    (pay : (k+a ≤ left) ∨ (0<b ∧ 37+b ≤ left)) : False := by omega
theorem stepWindow {d u : Nat} (s : d ≤ 38) (e : 38 ≤ u)
    (a : Nat) (h : a ≤ 130) : 160+a ≤ 290 ∧ d+23 ≤ u+23 := by omega
theorem risingGap {a x y : Int} (h : a ≤ x) (j : -a ≤ y) : 0 ≤ x+y := by omega
theorem returnAway {a b h : Nat} (travel : a+b ≤ 30) (s : h ≤ 856) : h + 5*b < 1019 := by omega
theorem returnCold {a b h : Nat} (travel : a+b ≤ 30) (s : h ≤ 784) : h + 5*b < 1019 := by omega
theorem returnBounce {a b h : Nat} (travel : a+b ≤ 30) (s : h ≤ 903)
    (p : 7 ≤ a) : h+5*b < 1019 := by omega
theorem noLowBounce {a h : Nat} (m : a ≤ 6) (s : h ≤ 784) : h+5*a < 886 := by omega
theorem reenter {n : Nat} (e : 903+5*n ≥ 1019) : 24 ≤ n := by omega
theorem beforeRight {t n : Nat} (e : t ≥ 19) (f : 24 ≤ n) : 148 ≤ 120+t+n-2 := by omega
theorem loopTotals {t n : Nat} (z : 30 ≤ t+n) : 148 ≤ 120+t+n-2 := by omega
theorem loopReset {t : Nat} (x : 30 ≤ t) : 148 ≤ 3*40+t-2 := by omega

theorem boundSums {H D n k : Nat} (power : D ≤ 80) (b : k ≤ D)
    (e : H ≤ 766 + k) (extra : Nat) (delivery : extra ≤ D-k+10) :
    H + extra + 5*n ≤ 856 + 5*n := by omega
theorem pushOnce {top body up : Int} (over : top-up < body) (old : body ≤ top) :
    body+(-up-(body-top))=top-up ∧ 0 < body-(top-up) ∧ body-(top-up) ≤ up := by omega
theorem noDelayedReturn {a n g : Nat} (bounds : n ≤ 89) (already : 68 ≤ a)
   (g0 : g ≤ 856) : g + 5*(n+1-a) < 1019 := by omega
theorem noEpochReplay {d u a : Nat} (start : d ≤ 38) (endCredit : u < d+10)
    (duration : a < u+15) : a ≤ 61 := by omega

theorem spanFinish (x y t n : Nat) (base : t ≥ x) (reach : n=t+y)
    (ban : 85 < y) : x+85<n := by omega
theorem lateBill (a b n : Nat) (start : a ≤ n) (stop : n ≤ b+74)
    (same : 13 ≤ b) (early : b+7 ≤ a) :
    n-(b-13) ≤ 87 ∧ n-a = n-(b-13)-(a-(b-13)) := by omega
theorem waitDoor {r a b : Nat} (cost : 30 ≤ a) (extra : r ≥ 37)
    (money : 3*40 + a - 2 ≤ b ∨ 4*r ≤ b) : 148 ≤ b := by omega
~~~~~~

<a id="src-cbase-py"></a>
## cbase.py

[回到本节](README.md)

~~~~~~python
"""Large-gap study after Vane. Only unedited map and physics inputs."""
from pathlib import Path
import sys
CI=Path(__file__).resolve().parent
sys.path.insert(0,str(CI.parent/'vane3b'))
from vbase import *
PG=P/'pinion5'
sys.path.insert(0,str(PG))
import snowgate,loose5,harbour,arm5,freight
CT=CI/'work';CT.mkdir(exist_ok=True)
EP=P/'escapement5'
def priorC():
    need(sh(VD/'certificate.json')=='14a18164226ac034a7d9cd34127c9a743a2a73d7c5bbfc904e0cc4fdcc2a75fc','Vane')
    return cert('vane3b')
def snowC(n=105,mode=0):
    if mode==0:return loose5.loosen(snowgate.snow(n))
    if mode==2:return arm5.margin(snowgate.snow(n))
    s=snowgate.snow(n,reset=True)
    return s

def cput(s):return s.replace('intakeArc()','terminal()')
def stageC(s,level=31):
    c=chan.inject
    if level&1:s=tiltL(slopeV(s))
    if level&2:s=steamL(s)
    if level&4:s=mx.overlay(s,[
           ('            int sign=k?-1:1;\n            if(belted(q)){',
            '            if(grace&&(q==F||q==R))break;\n            int sign=k?-1:1;\n            if(belted(q)){'),
           ('if(!cell.in[1]&&!a.ground)for(int k:', 'if(!cell.in[1]&&!grace)for(int k:'),
           ('    if(day<=6)key|=', '    key=(key&~(K(7)<<57))|(K(a.grace)<<57);\n    if(day<=6)key|=')])
    if level&8:
        s=c(s,'''    if(b.hop){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }''','    if(b.hop)b.reverse(100*XS);')
        s=directL(s)
        s=c(s,'if(b.hop==2)b.reverse(100*XS);','''if(b.hop==2){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=1;
    }''')
    if level&16:
        s=c(s,'    if(day<=6)key|=', '    key=(key&~(K(1)<<48))|(K(a.refund==12)<<48);\n    if(day<=6)key|=')
        s=c(s,'if(b.refund){','if(b.refund&&(day==1||b.refund!=12)){')
    return s
def coldC(n=104,level=31,mode=320,boot=0):
    z=snowC(int(n),int(boot))
    return z.ticks,int(mode),stageC(cput(z.source),int(level)),snowgate.scenery()
def fileC(k,suffix):return CT/(k+'.'+suffix)
def gridC(k):return fileC(k,'dat')
def ledgeC(k,rev=False):return fileC(k,'chk'if rev else'out')
def keysC(spec,fn=coldC,review=False,seal=ribbonsL):
    label,fields,band,prev=spec.split(':')
    n,m,s,g=fn(*fields.split('_'))
    other=gridC(prev)if prev else None
    return label,n,m,seal(s,review,int(band)),g,None,other
def runC(spec,fn=coldC,review=False,patch=None,seal=ribbonsL,cap=526):
    k,n,m,s,g,root,other=keysC(spec,fn,review,seal)
    if patch:s=patch(s)
    aim=gridC(k)if k.endswith('b')else None
    path=ledgeC(k,review)
    if not review:need(not path.exists()and(not aim or not aim.exists()),'exists '+k)
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=CT)as d:
        t=Path(d);q=t/'ground';q.write_bytes(g.encode())
        try:
            run=chan.hall.compile(t,s)
            res=wsl('/usr/bin/prlimit','--as=12665473285','--',run,q,str(n),str(m),
              str(int(k.endswith('h')and not review)),aim or '-',root or '-',other or '-',timeout=cap)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as x:
            j=CT/f'{k}-{time.time_ns()}.log';j.write_text(str(x)+'\n'+str(x.stderr)+'\n'+str(x.stdout),encoding='utf8')
            print(j.name,str(x.stderr)[:617],str(x.stdout)[-146:],flush=True)
            raise
    if path.exists():need(path.read_bytes()==res.encode(),'replayed '+k)
    else:path.write_bytes(res.encode())
    lines,a=samplesL(path)
    print(k,round(time.monotonic()-start,1),max(max(w[1:5])for w in a),round(sum(w[1] for w in a)/1e6,3),
       [int(w.split()[1])for w in lines if w.startswith('Goal ')][:4],
       lines[-1]if review else aim.stat().st_size if aim else lines[-1][:60],flush=True)
    return res
def multiC(arg,fn=coldC,**kw):
    spec=arg.lstrip('+!')
    if not arg.startswith('!'):runC(spec,fn,**kw)
    if arg[0]in '+!':runC(spec,fn,True,**kw)
if __name__=='__main__':
    for arg in sys.argv[1:]:multiC(arg)
~~~~~~

<a id="src-cearly-py"></a>
## cearly.py

[回到本节](README.md)

~~~~~~python
"""Emit mandatory rider intervals for each possible first activation
before the harmonized late-trigger bound."""
from cbase import *
def triggerC(n,level=31,mode=320,boot=0):
    n=int(n);counts,m,s,g=coldC(n+35,level,mode,boot)
    need(counts==n,'front')
    s=chan.inject(s,'return max(761000,1000*(961-y))<due[t];','(void)y;(void)t;return false;')
    return n,m,s,g
def observationsC(s):
    return mx.overlay(s,[('    if(!permitted(x,y,q,a)||!inL.allowed(x,y,q,a))return;', '''    if(x>=117&&x<=155&&y==200){
        NoteC item{day,x,y,q,a};outC.write((char*)&item,sizeof(item));req(bool(outC),"rider receipt");++membersC;
    }
    if(!permitted(x,y,q,a)||!inL.allowed(x,y,q,a))return;'''),
        ('int gauge[10];','''struct NoteC{int t,x,y,q;Sky a;};
static_assert(sizeof(NoteC)==64);ofstream outC;long long membersC=0;
int gauge[10];'''),
        ('    req(argc>=4,"arg");', '''    req(argc>=9,"arg");outC.open(argv[8],ios::binary);req(outC.good(),"output");'''),
        ('    for(day=1;day<=stopAt;day++){','    for(day=1;day<=stopAt;day++){'),
        ('        swap(src,dst);','        swap(src,dst);'),
        ('}\n#endif','    req(victory<0,"escape");cout<<"riders "<<membersC<<endl;\n}\n#endif')])
def porchC(text,run):
    name,n,m,s,g,start,lens=keysC(text,triggerC,run,lambda s,r,b:observationsC(ribbonsL(s,r,b)))
    need(not start and not lens and n<=49,'no earlier conditions')
    with tempfile.TemporaryDirectory(dir=CT)as d:
        p=Path(d);f=p/'room';f.write_bytes(g.encode());j=p/'rows';t=time.monotonic()
        try:
            x=chan.hall.compile(p,s)
            v=wsl('/usr/bin/prlimit','--as=9612281455','--',x,f,str(n),str(m),'0','-','-','-',j,timeout=395)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as ex:
            r=CT/(name+'-'+str(time.time_ns())+'.log')
            r.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(r.name,str(ex.stderr)[:454],str(ex.stdout)[-134:]);raise
        path=ledgeC(name,run)
        if path.exists():need(path.read_bytes()==v.encode(),'regression')
        else:path.write_bytes(v.encode())
        rows,b=samplesL(path)
        need(len(b)==n and (rows[-2].startswith('Cleared ')if run else rows[-2]=='excluded '+str(n))
            and rows[-1]=='riders '+str(j.stat().st_size//64),'exit')
        final=fileC(name,'rider')
        if final.exists():
            sort5=chan.hall.compile(p,chan.inject(fileG('gsort.cc'),'v[i][1]>=320||v[i][2]>=196',
                'v[i][1]<117||v[i][1]>155||v[i][2]!=200'))
            got=wsl(sort5,j,final)
            need(got.strip()=='same '+str(j.stat().st_size//64),'same multiset')
        else:
            need(not run,'receipt')
            j.rename(final)
        a=np.memmap(final,dtype=grainG,mode='r')
        print(name,run,round(time.monotonic()-t,1),max(max(q[1:5])for q in b),len(a),minD(a['t']),maxD(a['t']),flush=True)
def issueC(text):
    v=text.lstrip('+!')
    if not text.startswith('!'):porchC(v,False)
    if text[0]in '+!':porchC(v,True)
if __name__=='__main__':
    for v in sys.argv[1:]:issueC(v)
~~~~~~

<a id="src-ceast-py"></a>
## ceast.py

[回到本节](README.md)

~~~~~~python
from cempty import *
def portC(s):
    return chan.inject(s,'''            if(!super&&rem<34)return;
            if(!super&&a.jump<=6&&rem<36)return;''','''            if(!super){
                // Until a first visit to g>=899, even a hot ordinary
                // jump needs to pay for the rest of the rise from H.
                int k=max(0,(1000*(899-H)-1)/4001);
                int term=max(0,1+int(a.jump)-k);
                int bill=k+(term<=8?36:term<=10?35:34);
                int spring=37+max(1,(1000*(886-H)+4000)/4001);
                if(rem<min(bill,spring))return;
            }''')
def eastC(review=False,rule=0):
    rate=int(rule)
    s=(peakC if rate&4 else emptyC)(review,rate&3)
    return portC(s)
if __name__=='__main__':
    for a in sys.argv[1:]:
        i,text=a.split('/')
        deployC(text,eastC,args=(i,))
~~~~~~

<a id="src-cempty-py"></a>
## cempty.py

[回到本节](README.md)

~~~~~~python
from cpeak import *
def emptyC(review=False,rate=0):
    s=tollC(review,int(rate))
    return chan.inject(s,'        emit(x,f-n,q,w);','''        if(w.d < -w.u){
            req((n>0&&w.u<0)||(n<0&&w.d<0),"sign-only enclosure");
            ++unchangedHits;continue;
        }
        emit(x,f-n,q,w);''')
if __name__=='__main__':
    for text in sys.argv[1:]:deployC(text,emptyC)
~~~~~~

<a id="src-cengine-py"></a>
## cengine.py

[回到本节](README.md)

~~~~~~python
from cbase import *
def fileC0(name):
    return (CI/name).read_text(encoding='utf8')
def phasesC():
    f=lambda v:float(np.float32(v))
    t=E=0.;trip=[]
    for i in range(31):
        e=f(1-f(math.cos(f(f(math.pi/2)*t))))
        trip.append([120,200-int(round(e*80)),0,min(130,math.ceil(4800*(e-E)+.25)) if i else 0])
        E=e;t=min(1.,f(t+f(2*f(.0166667))))
    return trip
def terrainC():
    v=snowgate.scenery().splitlines()
    for i in [-10,-9]:
        need(v[i][18:22]=='1111','stone')
        v[i]=v[i][:18]+'0000'+v[i][22:]
    return '\n'.join(v)+'\n'
def feesC():
    def due(n):
        return min(1019000-snowgate.earn(n),886000-snowgate.earn(n-37) if n>=37 else 1019000)
    return ' '.join(str(due(n)) for n in range(200))+'\n'
def boilerC(audit=False):
    s=(auditG if audit else wakeG)('base')
    s=subG(s,'constexpr Phase trip','static_assert(size(trip)',
       'constexpr Phase trip[]='+json.dumps(phasesC()).replace('[','{').replace(']','}')+';\n')
    s=subG(s,'constexpr int levelId=','inline bool lip(','''constexpr int levelId=5,exitWest=0,zone=0;
inline int boardAt(int x){return x>=37&&x<=75?208:280;}
''')
    s=subG(s,'// Rows of the independently verified reverse-height screen.','int down(int v)',fileC0('csift.cc'))
    s=subG(s,'// All relevant directly transported poses fit','// Read a deterministic stream',fileC0('cpress.cc'))
    s=s[:s.index('int main(')]+fileC0('clock.cc')
    return mx.overlay(s,[
       ('H=208','H=248'),
       ('a.u<=14400&&a.d<=14400&&a.d>=-14400',
         'a.u<=160*YS+130*YS+1&&a.d<=240*YS&&a.d>=-a.u'),('solid[33][46]','solid[38][46]'),
       ('x-4<p.x+24','x-4<p.x+32'),('x<=p.x+31','x<=p.x+39'),
       ('if(motor>0&&x>=p.x-7','if(motor>0&&day<=38&&x>=p.x-7'),
       ('void vertical(int x,int f,int q,Sky a){','void vertical(int x,int f,int q,Sky a){\n    if(x<14)return;'),
       ('    trans[1]++;','''    if(x<14)return;
    if(x>=276||y<=6){early(x,y,q,a);return;}
    trans[1]++;'''),
       ('    for(int j=max(x+lo,p.edge[h0][0]);j<=min(x+hi,p.edge[h0][1]);j++){',
        '''    if(x+hi>=276&&p.edge[h0][1]>=276)early(276,y,q,a);
    for(int j=max(x+lo,p.edge[h0][0]);j<=min({275,x+hi,p.edge[h0][1]});j++){'''),
       ('            req(b>4&&b<316,"unbounded");','''            if(b<12)continue;
            if(b>=276){early(276,y,q,a);continue;}'''),
       ('    firstTab.put(address(x,f,q,a,1),a,parent);','''    if(x>=276||f<=6){early(x,f,q,a);return;}
    firstTab.put(address(x,f,q,a,1),a,parent);''')])
def priceC(text,review=False,maker=boilerC,args=(),cap=522):
    fields=text.split(':');label,front,l,r,n=fields[:5]
    p,b=(int(fields[5]),int(fields[6]))if len(fields)>5 else (0,1)
    h=int(label.endswith('h'))
    source=maker(review,*args)
    path=fileC(label,'paid'if review else'hot')
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=CT)as d:
        t=Path(d);ter=t/'terrain';ter.write_bytes(terrainC().encode());fee=t/'slow';fee.write_bytes(feesC().encode())
        try:
            exe=chan.hall.compile(t,source)
            out=wsl('/usr/bin/prlimit','--as=12743895347','--',exe,ter,fee,fileC(front,'rider'),
                  *map(str,(l,r,n,h,p,b)),timeout=cap)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as ex:
            j=fileC(label+'-'+str(time.time_ns()),'log')
            j.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(j.name,str(ex.stderr)[:520],str(ex.stdout)[-130:],flush=True)
            raise
    if path.exists():need(path.read_bytes()==out.encode(),'changed '+text)
    else:path.write_bytes(out.encode())
    rows,table=samplesL(path)
    print(label,review,round(time.monotonic()-start,1),max(max(z[1:5])for z in table),
        sum(z[1]for z in table),next((k for k in rows if k.startswith('Goal ')),rows[-1]),flush=True)
    return out
def deployC(text,*a,**kw):
    spec=text.lstrip('+!')
    if not text.startswith('!'):priceC(spec,False,*a,**kw)
    if text[0] in '+!':priceC(spec,True,*a,**kw)
if __name__=='__main__':
    for q in sys.argv[1:]:deployC(q)
~~~~~~

<a id="src-cfacts-py"></a>
## cfacts.py

[回到本节](README.md)

~~~~~~python
from ceast import *
import gfacts,measure5
def inspectC(fn=eastC,arg=4):
    src=fn(False,arg).split('// Read a deterministic stream')[0]+fileC0('ctest.cc')
    with tempfile.TemporaryDirectory(dir=CT)as d:
        t=Path(d);w=t/'room';w.write_bytes(terrainC().encode())
        try:
            prog=chan.hall.compile(t,src)
            out=wsl(prog,w)
        except subprocess.CalledProcessError as ex:
            path=fileC('surface-'+str(time.time_ns()),'log')
            path.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(path,ex.stderr[:400]);raise
    return dict(values=list(map(int,out.split())),code=bytesL(src))
if __name__=='__main__':print(inspectC())

def tracesC():
    return gfacts.linesG()+[
        checklines('Level','Vector2 to = player.CollideFirst<RespawnTargetTrigger>()?.Target ?? player.Position;',
              'Session.RespawnPoint = Session.LevelData.Spawns.ClosestTo(to);'),
        checklines('../Monocle/EntityList','CompareDepth = (Entity a, Entity b) => Math.Sign(b.actualDepth - a.actualDepth);',
                  'entities.Sort(CompareDepth);'),
        checklines('../Monocle/Scene','actualDepthLookup[entity.depth] +=','entity.actualDepth = (double)entity.depth - value;'),
        checklines('ZipMover','Depth = -9999;', 'public override void Update()', 'base.Update();'),
        checklines('Player','Depth = 0;', 'if (wallBoostTimer > 0f)', 'if (moveX == wallBoostDir)',
           'if (forceMoveXTimer > 0f)','moveX = forceMoveX;', 'climbHopSolid = null;',
           'climbHopSolid.Position - climbHopSolidPosition','climbHopSolidPosition = climbHopSolid.Position;',
           'MoveVExact((int)vector.Y);','private void SuperWallJump(', 'Speed.Y = -160f;',
           'private void ClimbJump()', 'if (moveX == 0)','wallBoostTimer = 0.2f;'),
        checklines('Player','protected override void OnSquish(', 'Ducking = true;', 'Position = data.TargetPosition;',
             'TrySquishWiggle(data, 3, 5)','private void NormalEnd()', 'wallSpeedRetentionTimer = 0f;',
             'private void ClimbBegin()', 'Speed.X = 0f;', 'private void ClimbEnd()', 'wallSpeedRetentionTimer = 0f;',
             'private void ClimbHop()', 'hopWaitX = (int)Facing;', 'forceMoveX = 0;', 'forceMoveXTimer = 0.2f;'),
        checklines('Actor','protected bool TrySquishWiggle(', 'Position + vector','Position += vector;',
                'data.TargetPosition + vector2','public override void Update()', 'base.Update();', 'LiftSpeed = Vector2.Zero;',
                'liftSpeedTimer -= Engine.DeltaTime;'),
        checklines('Solid','void MoveVExact(', 'GetRiders();','float top = Top;', 'Y += move;', 'entity.Bottom - top',
             'entity.MoveVExact(moveV, entity.SquishCallback, this);','entity.LiftSpeed = LiftSpeed;',
             'riders.Contains(entity)','entity.MoveVExact(move);','entity.LiftSpeed = LiftSpeed;')]
def numericC():
    from fractions import Fraction as Q
    tab=phasesC()
    z=P/'gateway'/'zipaudit.ps1'
    need(sh(z)=='bcef8848019259ed77f07a9f3dd2ce5c5c2fc49e45d74b59199e6dc95bde2f74','unit tests')
    c=checklines('../Monocle/Ease','Easer SineIn =','(float)Math.Cos((float)Math.PI / 2f * t) + 1f')
    vals=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(z)],
           capture_output=True,text=True,check=True,timeout=20).stdout)
    rows=[r for r in vals if r['s']==2.0]
    f=lambda k:float(np.float32(k))
    at=0;step=f(.0166667)
    margin=1;spare=1;pad=Q(1,800)
    need(80*Q(1,2**17)+6*Q(1,16384)+4*Q(1,2**21)<pad,'Lerp')
    for i,(a,(x,y,vx,u))in enumerate(zip(rows,tab,strict=True)):
        need(a['t']==at and a['a']==f(f(math.pi/2)*at)and (i==30)==(at==1),'phase')
        p=Q(a['a']);e=Q(a['e'])
        bands=[(-1)**k*p**(2*k)/math.factorial(2*k) for k in range(10)]
        need(1-sum(bands[:9])-Q(1,2**18)<=e<=1-sum(bands)+Q(1,2**18),'cosine')
        clear=Q(1,2)-abs(200-y-80*e)
        need(x==120 and not vx and clear>pad,'integral position')
        margin=min(margin,clear)
        if i:
            amt=(e-Q(rows[i-1]['e']))*80
            loss=(amt+2*pad)/Q(step)+Q(1,2**14)
            need(amt>2*pad and u>=min(130,loss)and u>=tab[i-1][3],'motion')
            if u<130:spare=min(spare,u-loss)
        at=min(1.,f(at+f(2*step)))
    need(spare>Q(1,20)and margin>Q(1,80) and all(0<=a[1]-b[1]<=5 for a,b in zip(tab,tab[1:])),'slack')
    clk=gfacts.calendarG()
    need(clk['wait']==[4,6,10,12,30] and roundingL()['ticks']==[4,6,12,15,18],'timers')
    return dict(angles=bytesL(json.dumps(rows)),path=sh(z),ease=c,shift=str(pad),clearance=float(margin),
          slack=float(spare),phases=tab,wait=clk['wait'],round=roundingL())
~~~~~~

<a id="src-cfee-py"></a>
## cfee.py

[回到本节](README.md)

~~~~~~python
"""Run the old import chain in its own Python process. The first trial
imported a sibling named module and failed: ModuleNotFoundError terms3
in hem/divided.py, before the ladder was constructed."""
from cfacts import *
def chargeC():
    out=subprocess.run([sys.executable,'-I',str(CI/'cfeesolo.py')],capture_output=True,text=True,check=True,timeout=120)
    return json.loads(out.stdout)
if __name__=='__main__':print([(p['V'],p['length'],p['cost'],p['max'],p['min']) for p in chargeC()])
~~~~~~

<a id="src-cfeesolo-py"></a>
## cfeesolo.py

[回到本节](README.md)

~~~~~~python
"""Isolate Rack's older module graph; never import two unrelated hoists by name."""
from pathlib import Path
import runpy,json,hashlib
P=Path(__file__).resolve().parents[1]
def need(test,m):
    if not test: raise ValueError(m)
def cert(k):return json.loads((P/k/'certificate.json').read_text(encoding='utf8'))
def bytesL(s):return hashlib.sha256(s.encode()).hexdigest()
def chargeC():
    rh=runpy.run_path(str(P/'rack5'/'hoist.py'))
    need(rh['geometryEast'](rh['atlas']()[3])==cert('rack5')['terrain'],'shelf')
    # Verify that a 240 locked vertical bound can still owe 36.
    # t=0 is the first read priced, not the read after it.
    pages=[]
    for v,h,n in ((240,8,36),(240,10,35),(240,12,34),(290,14,28),(290,10,30),(290,7,32)):
        inc=[(max(160,v-max(0,i-h+1)*14)*1000+59)//60+1 for i in range(n-1)]
        caps=rh['advance'](inc);lo=rh['rewind'](inc)
        need(all(x<y for row,tar in zip(caps,lo,strict=True)for x,y in zip(row,tar,strict=True)),'no intersection')
        def one(x,j,v,i):
            return any(rise>=lo[i+1][k]for k,rise in rh['moves'](x,v,j))
        for i,b in enumerate(inc):
            for j,y in enumerate(lo[i]):
                need(not one(y-1,j,b,i)and one(y,j,b,i),'inverse')
        pages.append(dict(V=v,length=h,cost=n,inc=inc,front=caps,max=max(caps[-1]),min=min(lo[0]),data=bytesL(json.dumps([caps,lo]))))
    return pages
if __name__=="__main__":print(json.dumps(chargeC()))
~~~~~~

<a id="src-ckernel-py"></a>
## ckernel.py

[回到本节](README.md)

~~~~~~python
from cfee import *
def textC(n):
    slots=chargeC()
    src=(P/'rack5'/'Shelf.lean').read_text(encoding='utf8').split('theorem pairCost')[0]
    src=src.replace('namespace Rack','namespace Cistern')
    rows=[src,fileC0('cash.lean')]
    for j,p in enumerate(slots):
        i=p['cost']-1
        rows+=[f'def schedule{j} : List Nat := '+str(p['inc']),
          f'def grid{j} : Rows := [\n'+',\n'.join(map(str,p['front']))+']',
          f'theorem grid{j}Check : check schedule{j} grid{j} = true := by decide',
          f'theorem exclude{j} '+'{t k x : Nat} (v : Visit schedule'+str(j)+' t k x)',
          f'    (h : 1018500 ≤ x) : {i} < t := miss grid{j}Check v h']
    rows.append(f'''
theorem direct (a b t : Nat) (early : t ≤ {n-75} → {n+1} ≤ a)
    (late : t ≥ {n-74} → a > t+74) (suffix : b ≥ a+40) :
    b ≥ {n+41} := by
  by_cases h : t ≤ {n-75}
  · have := early h; omega
  · have := late (by omega); omega

theorem alternatives {{a b d : Nat}} (e : {n+1}+40 ≤ a)
    (r : 89+28-2+40 ≤ b) (z : 148 ≤ d) : {n+41} ≤ min a (min b d) := by omega

theorem total (a b c d : Nat) (before : a ≥ 627)
    (thisPart : b ≥ {n+41}) (next : c ≥ 854) (tail : d ≥ 882) :
    a+b+c+d ≥ {2497+n-93} ∧ (950 ≤ d → {2565+n-93} ≤ a+b+c+d) := by omega
''')
    return '\n'.join(rows)
def kernelC(n,write=False):
    s=textC(n);t=CI/'Steps.lean'
    if write:t.write_bytes(s.encode())
    need(s.encode()==t.read_bytes(),'source')
    a=chan.panes.proofs(write,CI,'Steps.lean','Cistern')
    return a
if __name__=='__main__':print(len(kernelC(int(sys.argv[1]),'--write'in sys.argv)))
~~~~~~

<a id="src-clatch-py"></a>
## clatch.py

[回到本节](README.md)

~~~~~~python
"""Preserve true remaining compulsory direction while the climb follower
could still move the actor upward. Never give that credit to a merged +40."""
from clead import *
def lockC(s):
    s=subG(s,'    auto p=trip[motor];\n    if(atCar(x-1,y,1)', 'void normal(int',r'''    auto p=trip[motor];
    // Non-car hops overwrite an older pointer.
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;
    s.kick=0;
    prepare(x,y,N,s);
    if(motor<30&&y<=p.y+8&&(atCar(x-1,y,1)||atCar(x+1,y,1))){
        s.vx(0);s.kick=12;
        prepare(x,y,N,s);
    }
}
''')
    s=mx.overlay(s,[
        ('key|=K(bool(a.kick&15))<<38;', 'key|=K(a.kick&15)<<40;'),
        ('if(!(b.kick&15))dx=up=0;', '''b.ext[1]=(b.kick&15)!=0;
    if(!(b.kick&15))dx=up=0;'''),
        ('if(b.kick&15)--b.kick;', '''if(b.kick&15)--b.kick;
    if(motor==30)b.kick&=240;'''),
        ('        // Actual timer may already have expired.\n        resolveG(x,y,q,a,grace);',
         '        // The calendar and held age are both exact; every represented ride is compulsory.'),
        ('        z.l=add(b.l,240);z.r=add(b.r,240);',
         '        if(!a.ext[1]){z.l=add(b.l,240);z.r=add(b.r,240);}'),
        ('    b.l=friction(a.l,a.ground);b.r=friction(a.r,a.ground);',
         '''    b.l=friction(a.l,a.ground);b.r=friction(a.r,a.ground);
    if(a.ext[1]&&!a.ground){b.l=xslope[HI+a.l].quiet;b.r=xslope[HI+a.r].quiet;}'''),
        ('        z=b;z.i1=shortWall;\n        if(k)', '        if(a.ext[1])continue;\n        z=b;z.i1=shortWall;\n        if(k)'),
        ('            z=active;z.i1=shortWall;\n            if(k)','            if(a.ext[1])continue;\n            z=active;z.i1=shortWall;\n            if(k)'),
        ('if(b.refund&&b.refund!=12)b.reverse(130*XS);',
         'if(b.refund&&b.refund!=12&&!(b.kick&15))b.reverse(130*XS);')])
    return s
def latchC(review=False,level='3'):
    return lockC(traceC(review,level))
if __name__=='__main__':
    for u in sys.argv[1:]:deployC(u,latchC)
~~~~~~

<a id="src-clead-py"></a>
## clead.py

[回到本节](README.md)

~~~~~~python
"""Short diagnostic traces for following a branch backward. A stored
representative at a join is NOT asserted to be an executable path."""
from cengine import *
def shortC(s):
    s=subG(s,'struct LogG {','void showG(','''struct LogG{K k; unsigned prev;int16_t r,a,u,c;uint8_t stock,boost,lease,kick;};
vector<LogG> ledger[124];
''')
    return mx.overlay(s,[
      ('ledger[day].push_back({z.id,z.prev,z.a});', '''ledger[day].push_back({z.id,z.prev,z.a.r,z.a.wr[0],z.a.u,z.a.l,z.a.clk,z.a.i2,z.a.lease,z.a.kick});'''),
      ('cout<<"state "<<t;showG(s.k,s.a);', '''cout<<"state "<<t<<' '<<X(s.k)<<' '<<Y(s.k)<<' '<<phase(s.k)<<' '
        <<(s.k>>21&1)<<' '<<int(s.stock)<<' '<<s.r<<' '<<s.a<<' '<<s.u<<' '<<s.c
        <<' '<<int(s.boost)<<' '<<int(s.lease)<<' '<<int(s.kick)<<'\\n';''')])
def seamC(s):
    # Keep fresh refund in key. No reliance on previous static hop for
    # permission (always let a new static body refund in both directions).
    return mx.overlay(s,[
       ('    key|=K(motor)<<29;', '''    key|=K(motor)<<29;
    key|=K(a.refund==12)<<60-(q==C?3:0);'''.replace('<<60-(q==C?3:0)','<<57')),
       ('    if(b.refund)b.reverse(130*XS);','''    if(b.refund&&b.refund!=12)b.reverse(130*XS);''')])
def traceC(audit=False,level='2'):
    s=shortC(boilerC(audit))
    if int(level)&1:s=seamC(s)
    if int(level)&2:s=chan.inject(s,'a.source=id;a.i2=11;', 'a.source=id;a.i2=10;')
    return s
if __name__=='__main__':
    for u in sys.argv[1:]:
        bit,tag=u.split('/',1);deployC(tag,traceC,args=(bit,))
~~~~~~

<a id="src-clock-cc"></a>
## clock.cc

[回到本节](README.md)

~~~~~~cpp
int main(int argc,char**argv){
    req(argc==10,"arg");
    firstDay=atoi(argv[4]);int end=atoi(argv[5]);stopAt=atoi(argv[6])-firstDay;
    history=atoi(argv[7]);mode=0;
    int aisle=atoi(argv[8]),batch=atoi(argv[9]);
    req(firstDay<=end&&end<=48&&stopAt<=101&&firstDay>=1,"range");
    req(aisle>=0&&aisle<batch,"batch");
    for(motor=0;motor<=30;motor++){
        ifstream f(argv[1]);make_board(f);
    }
    ifstream fee(argv[2]);for(int &value:cold)req(bool(fee>>value),"fee");
    ifstream in(argv[3],ios::binary);req(in.good(),"tickets");
    Tank u,v;src=&u;dst=&v;
    EntryG row{};long long input=0,chosen=0,hot=0,selected=0;
    day=0;motor=0;
    while(in.read((char*)&row,sizeof(row))){
        const auto&p=row;
        if(p.t>=firstDay&&p.t<=end){
            chosen++;
            if(int(input%batch)==aisle){
                selected++;
                Sky w=p.packet();
                req(p.y==200&&p.x>=117&&p.x<=155&&!w.kick&&p.q>=0&&p.q<=9,"intake5");
                w.i2=0;w.hop=unsigned(w.hop!=0);
                src->put(address(p.x,p.y,p.q,w,0),w,~0u);hot++;
            }
        }
        input++;
    }
    req(in.eof()&&!in.gcount(),"tail");
    while(day<stopAt-23&&!src->z.empty()){
        if(history){
            for(auto &z:src->z)ledger[day].push_back({z.id,z.prev,z.a});
        }
        ++day;
        phaseLimit=clamp(day-8,0,30);phaseFloor=phaseLimit;
        drive();
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size();
        for(int v:gauge)cout<<' '<<v;
        cout<<' '<<hot<<' '<<writes<<' '<<trans[4]<<endl;
        if(victory>=0){viewG(day);return 0;}
        swap(src,dst);
    }
    cout<<"OK "<<input<<' '<<chosen<<' '<<selected<<' '<<hot<<' '<<writes<<' '<<unchangedHits<<endl;
}
~~~~~~

<a id="src-cloose-py"></a>
## cloose.py

[回到本节](README.md)

~~~~~~python
"""Matched ablation. Remove the relation between forced neutral and
the follower. Retain the same clock and physical starting labels."""
from ctag import *
def optionalC(review=False,rule=0):
    return mx.overlay(tagC(review,rule),[
        ('b.ext[1]=(b.kick&15)!=0;', 'b.ext[1]=0;'),
        ('if(b.refund&&b.refund!=12&&!(b.kick&15))', 'if(b.refund&&b.refund!=12)')])
if __name__=='__main__':
    for v in sys.argv[1:]:deployC(v,optionalC)
~~~~~~

<a id="src-cmovie-py"></a>
## cmovie.py

[回到本节](README.md)

~~~~~~python
"""From the two original self-authored chapter-start inputs only.
Collect the live motor and actual attachment, not generated actor states."""
from cbase import *
seed=g.join(g.ROW[:5],enter_after_last=True)
ms=g.sim.expand(g.ROW[5])
def rawC(changes):
    return [seed+g.sim.compress(z)for z in changes]
def viewC(cuts,whole=False):
    return g.runs([dict(inputs=p,stop_on_room=False,player=True,time=True,
      **(dict(track=['ZipMover'])if whole else dict(rows='last'))) for p in rawC(cuts)])
def actorC(z):
    p=z['player'];f,x,y,u,v,c,b,d=z['frames'][-1]
    return (z['times'][-1]//170000-657,round(x,3),round(-y,3),round(u),round(-v),
        c[0],b,p['climbHopSolidPosition'][1],p['forceMoveX'],p['hopWaitX'],round(p['forceMoveXTimer']*60),round(-p['lastLiftSpeed'][1]))
def ledgeC0():
    for t in range(24,27):
        for dl in ('D,X','D,Z','R,D,X'):
            for wait in range(10,15):
                yield [t,dl,wait],ms[:t]+['L,J']+[dl]*wait+['R,U,G']*15
if __name__=='__main__':
    k,p=zip(*ledgeC0())
    z=viewC(p)
    points=[(j,actorC(c))for j,c in zip(k,z)]
    print([r for r in points if r[1][7]][:6],points[:2])
~~~~~~

<a id="src-cnegative-py"></a>
## cnegative.py

[回到本节](README.md)

~~~~~~python
from ctrial import *
from ctag import tagC
def literalC(write=False):
    a,offer=tracksC()
    ref=tagC()
    film,side=a['films']
    need(film[0][0]==21 and film[-1][0]==73 and side[0][0]==42 and side[-1][0]==80,'differential')
    hops=side[18:30]
    need(all(q[10]<0 and q[11]==12-i and not q[12] for i,q in enumerate(hops)) and
          hops[0][10]==-771 and hops[0][7]==-120 and hops[0][6]==0 and side[30][11]==0,'attached')
    need(all(v[10]==0 for v in side[:18]),'latch')
    need(all(v[6:8]==[0,0]or v[4]!='Dash' for v in [film[3]]),'request')
    tests=[]
    def run(s,name,starts):
        body=s[:s.index('int main(')]+fileC0('cpilot.cc')
        attempts=[]
        with tempfile.TemporaryDirectory(dir=CT)as d:
            t=Path(d);te=t/'field';te.write_bytes(terrainC().encode())
            exe=chan.hall.compile(t,body)
            for j in starts:
                f=t/'scene';f.write_bytes(offer[j].encode())
                try:
                    v=wsl(exe,te,f,CT/'actual5.rider')
                    attempts.append([0,v.strip()])
                except subprocess.CalledProcessError as ex:
                    attempts.append([ex.returncode,ex.stderr.strip()])
        tests.append(dict(title=name,source=bytesL(body),outputs=attempts))
    run(ref,'faithful',[0,1])
    run(chan.inject(ref,'s.vx(0);s.kick=12;', 's.vx(0);s.kick=11;'),'expire one early',[1])
    run(chan.inject(ref,'for(int i=x-3;i<=x+3;i++)give(i,u,w);','give(x,u,w);'),'forbid lateral squish release',[1])
    run(chan.inject(ref,'if(y1>y-up)p.zeroY();','if(y1>y-up)p.zeroY();y1=y;').replace(
          'if(y1>y-up)p.zeroY();y1=y;', 'if(y1>y-up){p.zeroY();}y1=y;'),'lose carried rise',[1])
    run(chan.inject(ref,'if(id){a.source=id;a.i2=10;}', 'if(id){a.source=id;a.i2=9;}'),'shorten stored lift',[0,1])
    a.update(tests=tests)
    path=CI/'movie.json'
    if write or path.exists():keep(path,a,write)
    return a
if __name__=='__main__':print([s['outputs']for s in literalC('--write'in sys.argv)['tests']])
~~~~~~

<a id="src-cpeak-py"></a>
## cpeak.py

[回到本节](README.md)

~~~~~~python
from ctoll import *
def peakC(review=False,rate=0):
    s=tollC(review,int(rate)&3)
    # Protect the feature that controls the upper-right lip.
    s=chan.inject(s,'    (void)band;', '''
    (void)band;
    if(day>=2&&x>=90&&y<=210){
        key|=K(a.wr[0]>1020)<<50;
        if(a.wr[0]>1020)key|=K(a.r<0)<<51;
        key|=K(a.r>1950)<<52;
        if(a.r>1950)key|=K(min(15,(a.r-1951)/256))<<53;
    }
    ''')
    return chan.inject(s, '        emit(x,f-n,q,w);','''        if(w.d < -w.u){
            req((n>0&&w.u<0)||(n<0&&w.d<0),"sign-only enclosure");
            ++unchangedHits;continue;
        }
        emit(x,f-n,q,w);''')
if __name__=='__main__':
    for arg in sys.argv[1:]:
        i,text=arg.split('/')
        deployC(text,peakC,args=(i,))

def tellC(review,rank):
    s=peakC(review,rank)
    return chan.inject(s,'    void put(K key,const Sky &a,unsigned prev){','''    void put(K key,const Sky &a,unsigned prev){
        if(a.r<-HI||a.r>HI||a.l<-HI||a.l>HI||a.u<-14400||a.u>17401||a.d>14400||a.d<-a.u)
            cerr<<"width date "<<day<<" at "<<X(key)<<" "<<Y(key)<<" code "<<phase(key)
              <<" bounds "<<a.r<<" "<<a.l<<" "<<a.u<<" "<<a.d<<" ptr "<<int(a.kick)
              <<" le "<<int(a.lease)<<" heat "<<int(a.i2)<<" timers "<<int(a.jump)<<" "<<int(a.half)
              <<" "<<int(a.high)<<" margins "<<a.ay<<" "<<a.by<<" old "<<prev<<" w "<<int(a.source)<<'\\n';
    ''')
~~~~~~

<a id="src-cpilot-cc"></a>
## cpilot.cc

[回到本节](README.md)

~~~~~~cpp
// A test, not an acceptance axiom. Only survive along a complete film.
// Compare after the car moves, but keep the pre-mover body for the next step.
struct SeenC{
    int t,x,y,k,stock,clock,kick;
    double vx,vy,ax,ay,lift;
    bool scan(ifstream& in){
        return bool(in>>t>>x>>y>>k>>stock>>clock>>kick>>vx>>vy>>ax>>ay>>lift);
    }
    bool accepts(int i,int j,int q,Sky w)const{
        return i==x&&j==y&&w.charged>=stock&&(q>1?2:q)==k&&
          (k==2?w.clk==clock:w.clk>=clock)&&
          w.r+.0001>=vx&&w.l+.0001>=-vx&&w.u+.001>=vy&&w.d+.001>=-vy&&
          w.ax+.001>=1800+ax&&w.bx+.001>=1800-ax&&w.ay+.001>=1800+ay&&w.by+.001>=1800-ay&&
          (!kick||(w.kick&15)==kick)&&boostU(w)+.0001>=lift;
    }
};
int main(int argc,char **argv){
    req(argc==4,"trials");
    for(motor=0;motor<=30;motor++){
        ifstream f(argv[1]);make_board(f);
    }
    int start,n;
    ifstream in(argv[2]);SeenC want{};
    req(bool(in>>start>>n)&&want.scan(in)&&want.t==0,"data");
    motor=0;day=0;stopAt=119;mode=0;Tank a,b;src=&a;dst=&b;
    if(start==21){
        EntryG p;
        ifstream f(argv[3],ios::binary);
        while(f.read((char*)&p,sizeof(p)))if(p.t==start){
            Sky w=p.packet();w.i2=0;w.hop=unsigned(w.hop!=0);
            if(want.accepts(p.x,p.y,p.q,w))src->put(address(p.x,p.y,p.q,w,0),w,0);
        }
    }else{
        req(start==42&&want.k==0&&want.stock&&want.clock==12&&want.vx>300&&want.vy==0,"extended");
        Sky w{};w.zeroY();w.nojump();w.leg=1;w.clk=12;w.charged=1;w.grace=5;
        w.r=int(ceil(want.vx));w.l=-int(floor(want.vx));
        w.ax=1800+int(ceil(want.ax));w.bx=1800-int(floor(want.ax));
        req(want.accepts(want.x,want.y,N,w),"cap");
        src->put(address(want.x,want.y,N,w,0),w,0);
    }
    req(!src->z.empty(),"unmatched root");
    int cost=src->z.size(),overlaps=0;
    for(day=1;day<=n;day++){
        req(want.scan(in)&&want.t==day,"date");
        phaseLimit=phaseFloor=clamp(day-8,0,30);drive();src->wipe();
        int i=clamp(day-7,0,30);
        for(auto &v:dst->z){
            auto a=v.a;int x=X(v.id),y=Y(v.id),q=phase(v.id);
            auto ok=[&](int j,int l,Sky w){
                if(want.accepts(j,l,q,w)){
                    src->put(v.id,a,0);
                    overlaps+=j!=x||l!=y;
                }
            };
            if(i!=phaseLimit)for(int h=0;h<2;h++){
                if(!a.allows(h))continue;
                auto z=a;z.choose(h);
                advanceC(i,x,y,h,z,ok);
            }
            else ok(x,y,a);
        }
        if(src->z.empty()){
            cerr<<"absent "<<start<<' '<<day<<' '<<dst->z.size()<<" at "<<want.x<<' '<<want.y<<'\n';return 8;
        }
        cost+=src->z.size();
    }
    string tail;req(!(in>>tail),"end");
    cout<<"covered "<<start<<' '<<n<<' '<<cost<<' '<<overlaps<<' '<<writes<<endl;
}
~~~~~~

<a id="src-cpress-cc"></a>
## cpress.cc

[回到本节](README.md)

~~~~~~cpp
// Cached arrays use the NEW footprint as soon as the body is handed
// to groundedG. The direct push alone temporarily disables that footprint.
inline bool earth(int x,int y,int h){
    int h0=h?11:6;
    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
      for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}
template<class FN> void advanceC(int id,int x,int y,int h,Sky w,const FN& give){
    req(id>=1&&id<=30,"motor date");
    const Phase p=trip[id-1],v=trip[id];
    int d=p.y-v.y;
    bool push=x>=117&&x<=155&&y<=p.y&&y>v.y;
    if(!push){
        give(x,y,w);
        if(!d||!(x==116||x==156)||y<=p.y||y>=p.y+16+(h?11:6))return;
    }
    int z=push?v.y:y-d;
    int j=y;
    while(j>z&&!earth(x,j-1,h))--j;
    warmed(w,id);
    if(j==z)give(x,j,w);
    else{
        w.zeroY();
        if(!push)give(x,j,w);
        else{
            if(h)w.either();
            for(int u=j+5;u>=z-5;--u)
                for(int i=x-3;i<=x+3;i++)give(i,u,w);
        }
    }
}
void bank(int x,int y,int q,Sky b,int old){
    b.i2=dec(b.i2);if(!b.i2)b.source=0;
    motor=phaseLimit;
    if(motor==old||trip[old].y==trip[motor].y||x<116||x>156||
          y<=trip[motor].y||y>=trip[old].y+27){
        groundedG(x,y,q,b,0,trip[old].y-trip[motor].y);return;
    }
    req(motor==old+1,"clock");
    for(int h=0;h<2;h++)if(b.allows(h)){
        Sky w=b;w.choose(h);
        advanceC(motor,x,y,h,w,[&](int px,int py,Sky a){
            groundedG(px,py,q,a,0,trip[old].y-trip[motor].y);
        });
    }
}
~~~~~~

<a id="src-croot-py"></a>
## croot.py

[回到本节](README.md)

~~~~~~python
from cearly import *
def lineC(s,axis=0):
    # The basic key has x,y,q,charged, active clk, mark and ground.
    # Above 29 we only require: initial AutoJump, grace, inlet and fresh.
    pre='    if((mode&1)||ph==1)'
    post='    key=(key&~(K(1)<<62))'
    return subG(s,pre,post,'''\n    (void)mode;
    key|=K(a.r<0?2:a.l<0?1:0)<<30;
    key|=K(bool(a.wr[0]))<<32;
    key|=K(bool(a.attack))<<33;
    key|=K(a.leg+2*a.i1)<<34;
    key|=K(a.d>=0&&a.u>0)<<36;
    key|=K(bool(a.jump||a.half))<<37;
    if(day<=11){
        key|=K(min(255,max(0,int(a.r)+111)/6))<<38;
        key|=K(min(15,int(a.ax)/230))<<49;
        key|=K(min(15,int(a.ay)/230))<<53;
        key|=K(min(3,int(a.wr[0])/360))<<60;
    }else{
        key|=K(min(11,int(a.clk)))<<38;
        key|=K(min(63,max(0,int(a.r)-660)/16))<<42;
        key|=K(min(7,int(a.ax)/470))<<49;
        key|=K(min(7,int(a.ay)/470))<<52;
        key|=K(min(3,int(a.wr[0])/360))<<60;
    }
''')
def cutC(n=21,third=170,mode=320,axis=0):
    cnt,m,s,g=triggerC(n,31,mode,2)
    s=lineC(s,int(axis)) if int(axis)!=9 else s
    s=mx.overlay(s,[(v+'?170*XS:HI;',v+'?'+str(third)+'*XS:HI;')for v in ('x==65','x==47')])
    s=chan.inject(s,'bool trip(int,int,int,Sky){return false;}','bool trip(int x,int y,int,Sky){return x>=117&&x<=155&&y==200;}')
    return cnt,m,s,g
if __name__=='__main__':
    for v in sys.argv[1:]:multiC(v,cutC)
~~~~~~

<a id="src-cshaft-py"></a>
## cshaft.py

[回到本节](README.md)

~~~~~~python
from cbase import *
def shelfC(n,l=31,m=320,b=0):
    n=int(n)
    cnt,m,s,g=coldC(n,l,m,b)
    need(n==cnt+35,'horizon')
    s=chan.inject(s,'void early(int x,int y,int q,Sky a){','''void early(int x,int y,int q,Sky a){
    if(x>=276&&obsolete(y,day-1))return;''')
    return cnt,m,s,g
if __name__=='__main__':
    for v in sys.argv[1:]:multiC(v,shelfC)
~~~~~~

<a id="src-csift-cc"></a>
## csift.cc

[回到本节](README.md)

~~~~~~cpp
// Day d is relative to the FIRST effective activation. stopAt includes
// every remaining charged read, including the east tower.
int gauge[10],cold[200],firstDay;
void census(int key,int x){gauge[key]=max(gauge[key],x);}
bool strong(int q,const Sky&a){
    return a.i2||(a.lease&&(a.high||a.jump||a.half))||
        (q<=C&&a.u>160*YS+1)||(a.kick&15&&motor<30);
}
void early(int x,int y,int q,Sky a){
    int rem=stopAt-day+1;
    census(8,max(961-y,0));
    bool hot=day<39||strong(q,a);
    if(hot)census(9,max(961-y,0));
    // A turn above the west roof always stops the check for manual review.
    if(x>=276){
        if(rem<24)return;
        if(!hot&&rem<36)return;
    }
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
    ++trans[3];
}
void settle(int x,int y,int q,Sky a){
    if(y>=240||x<20)return;
    req(x<276&&y>6,"margin5");
    auto &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    int H=max(761,961-y),rem=stopAt-day;
    if(day>=38&&!strong(q,a)){
        if(rem<36||H*1000<cold[rem]){trans[4]++;return;}
    }else if(H+2*(trip[motor].y-120)+(motor<30?5:0)+5*rem<1019){trans[4]++;return;}
    if(y<=128)census(0,x);
    if(y<=88)census(1,x);
    if(y<=77)census(2,x);
    if(x>=156)census(3,196-y);
    if(x>=205)census(4,196-y);
    if(x>=245)census(5,196-y);
    if(a.charged)census(6,x);
    census(7,int(a.r));
    dst->put(address(x,y,q,a,0),a,parent);trans[2]++;
}
void emit(int x,int y,int q,Sky a){
    if(x>=276||y<=6){early(x,y,q,a);return;}
    settle(x,y,q,a);
}
~~~~~~

<a id="src-ctag-py"></a>
## ctag.py

[回到本节](README.md)

~~~~~~python
from ceast import *
def tagC(review=False,rule=0):
    # Whether we are still spending, or coasting from, a charged
    # SuperWallJump is the important currency at this mouth.
    r=int(rule)
    s=eastC(review,r&7)
    s=chan.inject(s,'    key|=K(a.ext[0])<<63;return key;', '''    if(day>=13){
        key|=K(a.high!=0)<<58;
        key|=K(a.u>240*YS)<<62;
    }
    key|=K(a.ext[0])<<63;return key;''')
    if r&8:
        s=chan.inject(s,'    key|=K(a.ext[0])<<63;return key;', '''    if(day>=27&&x>=144&&y<=144){
        key|=K(a.high>0?(a.high+3)/4:0)<<44;
        key|=K(a.lease&&a.high)<<47;
        key|=K(a.u>240*YS?(a.u-1-240*YS)/720:0)<<48;
    }
    key|=K(a.ext[0])<<63;return key;''')
    if r&16:
        s=chan.inject(s,'    (void)band;', '''    if(day>=10&&x>=100&&y<=208){
        key|=K(a.wr[0]>1020)<<50;
        key|=K(band>2000)<<51;
        if(day>=33&&x>=144&&y<=149){
           key|=K(band>2900)<<52;key|=K(a.l<0)<<53;
        }
    }''')
    return s
if __name__=='__main__':
    for a in sys.argv[1:]:
        i,text=a.split('/')
        deployC(text,tagC,args=(i,))
~~~~~~

<a id="src-ctest-cc"></a>
## ctest.cc

[回到本节](README.md)

~~~~~~cpp
// Direct axis proof. Test geometry and pushed/hanging bodies by rectangles,
// not by reusing the advanceC hit, drop or timing decisions.
struct BoxC{int l,b,r,t;};
BoxC actorC(int x,int y,int h){return {x-4,y-h,x+4,y};}
BoxC zipperC(int k){return {120,trip[k].y,152,trip[k].y+16};}
bool touchC(BoxC u,BoxC v){return u.l<v.r&&u.r>v.l&&u.b<v.t&&u.t>v.b;}
bool surfaceC(int x,int y,int h){
    auto o=actorC(x,y,h);
    for(int i=o.l;i<o.r;i++)for(int j=o.b;j<o.t;j++)
        if(solid[(j+24)>>3][(i+24)>>3])return true;
    return false;
}
bool freeC(int x,int y,int h,int k){
    return !surfaceC(x,y,h)&&!touchC(actorC(x,y,h),zipperC(k));
}
long long statsC[9];
void geometryC(int k){
    for(int x=104;x<=168;x++)for(int y=trip[k].y-7;y<=trip[k].y+38;y++)for(int h:{6,11}){
        auto atgood=[&](int j,int i){return freeC(j,i,h,k);};
        auto tall=h==11;
        req(at(x,y).in[tall]==!atgood(x,y),"body");
        if(!atgood(x,y))continue;
        ++statsC[0];
        req(at(x,y).floor==!atgood(x,y+1),"support");
        if(at(x,y).floor){
            if(!freeC(x,y,11,k))++statsC[1];
            for(int d:{1,-1})for(int i=1;i<=4;i++){
                if(!atgood(x+d*i,y+1))continue;
                // Exact downward correction in either order.
                for(int j=1;j<=i;j++)req(atgood(x+d*j,y),"blocked slip");
                req(at(x,y).drop[d==1]>=i,"missing slip");
                ++statsC[2];break;
            }
        }
        for(int d:{1,-1})if(touchC(actorC(x+d,y,h),zipperC(k))){
            req((d==1&&x==116)||(d==-1&&x==156),"lip");
            req(k!=0,"no original side");
            if(y>=trip[k].y+9){
                const auto p=zipperC(k);
                int a=d>0?x+4:x-5;
                req(a>=p.l&&a<p.r,"point");
                int j=y-h;
                req((p.b<=j&&j<p.t)||(p.b<=j+4&&j+4<p.t),"bad slipcheck");
                ++statsC[3];
            }
        }
    }
}
void pressC(int k){
    const auto p=zipperC(k-1),v=zipperC(k);
    for(int x=104;x<=168;x++)for(int y=p.b-10;y<=p.b+38;y++)for(int h:{6,11}){
        if(!freeC(x,y,h,k-1))continue;
        ++statsC[4];
        const int dy=v.b-p.b;
        using Mark=array<int,4>;
        vector<Mark> got;
        Sky a{};a.choose(h==11);a.vx(0);a.vy(0);a.zeroX();a.ay=1234;a.by=2366;
        auto addit=[&](int j,int i,Sky w){
            if(!freeC(j,i,6,k))return;
            req(w.ax>=1800&&w.bx>=1800,"x credit");
            bool re=w.ay==1800&&w.by==1800;
            bool stay=w.ay>=1234&&w.by>=2366;
            req(re||stay,"y credit");
            got.push_back({j,i,int(re),int(w.i2>=10&&w.source==k)});
        };
        if(!dy||x<116||x>156||y<=v.b||y>=p.b+27)addit(x,y,a);
        else advanceC(k,x,y,h==11,a,addit);
        auto probe=[&](int j,int i,bool blocked,bool lift){
            ++statsC[8];
            req(find(got.begin(),got.end(),Mark{j,i,blocked,lift})!=got.end(),"transport gap");
        };
        bool push=dy&&touchC(actorC(x,y,h),v);
        bool carry=touchC(actorC(x,y+1,h),p)||touchC(actorC(x-1,y,h),p)||touchC(actorC(x+1,y,h),p);
        if(!push)probe(x,y,false,false);
        if(!dy||(!push&&!carry))continue;
        int goal=y+dy-(push?y-p.b:0),z=y;
        while(z>goal&&!surfaceC(x,z-1,h))z--;
        if(push)++statsC[5];else ++statsC[6];
        if(z==goal||!push)probe(x,z,z!=goal,true);
        else {
            ++statsC[7];
            for(int g:{z,goal})for(int i=-5;i<=5;i++)for(int j=-3;j<=3;j++)
                if(freeC(x+j,g+i,6,k))probe(x+j,g+i,true,true);
        }
    }
}
int main(int argc,char **argv){
    req(argc==2,"geometry");
    for(motor=0;motor<=30;motor++){
        ifstream f(argv[1]);make_board(f);
        geometryC(motor);
        if(motor)pressC(motor);
    }
    for(auto j:statsC)cout<<j<<' ';
    cout<<endl;
}
~~~~~~

<a id="src-ctoll-py"></a>
## ctoll.py

[回到本节](README.md)

~~~~~~python
"""East seal: charge each newly entering class according to the last
day that could have supplied an upward impulse. Codes always overpay."""
from clatch import *
def bellC(s,rate=0):
    c=chan.inject
    s=subG(s,'void early(int x,int y,int q,Sky a){','void settle(int x,int y,int q,Sky a){',r'''
int calendarC(int i){
    if(i>=55)return 32;
    if(i>=52)return 30;
    if(i>=48)return 28;
    return 24;
}
void early(int x,int y,int q,Sky a){
    int rem=stopAt-day+1;
    bool hot=day<39||strong(q,a);
    census(8,max(961-y,0));if(hot)census(9,max(961-y,0));
    if(x<276){
        // From a highest watchpoint to the elbow, even allowing
        // 8 px of descent per read, five intervening reads are free.
        if(day>=50&&rem<5+calendarC(day+5))return;
    }else{
        if(rem<calendarC(day))return;
        int H=min(899,max(761,961-y));
        if(!hot&&(rem<36||H*1000<cold[rem]))return;
        if(day>=48){
            // Without a heated WB, 235 covers locks and 240 covers
            // any active dash. At most 12 regular jump pulses.
            bool super=a.u>240*YS||a.high&&a.lease;
            if(!super&&rem<34)return;
            if(!super&&a.jump<=6&&rem<36)return;
        }
    }
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
    ++trans[3];
}
'''.replace('a.high&&a.lease','(a.high&&a.lease)'))
    s=c(s,'        if(day>=48){','        if(day>=48){\n            req(!a.i2,"no more lift");')
    if rate&1:s=c(s,'    int band=max(int(a.r),int(a.wr[0]));', '''    if(day>=20&&y<=180){
        key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<44;
        key|=K((a.l<0)+2*(a.r<0))<<46;
    }
    int band=max(int(a.r),int(a.wr[0]));''')
    if rate&2:
        s=c(s,'    int band=max(int(a.r),int(a.wr[0]));','''    if(day>=18&&x>=95&&y<=191&&y>=110){
        key|=K(a.i1+a.leg*2)<<48;
    }
    int band=max(int(a.r),int(a.wr[0]));''')
    return s
def tollC(audit=False,rate=0):
    return bellC(latchC(audit),int(rate))
if __name__=='__main__':
    for arg in sys.argv[1:]:
        i,text=arg.split('/')
        deployC(text,tollC,args=(i,))
~~~~~~

<a id="src-ctrial-py"></a>
## ctrial.py

[回到本节](README.md)

~~~~~~python
"""Falsification trials on real room-5 motor data from own original run."""
from cpeak import *
from cmovie import ms,seed,viewC,rawC
catch=ms[:11]+['R']*12+['R,J']*4+['R']*13+['L']*9+['R,U,G']*36
def tracksC():
    plans=[ms[:86],catch[:80]]
    # Include the frame seen by the motor. Drop extra copies of a
    # player request while the freeze counter runs down.
    tapes=viewC(plans,True)
    n=len(g.sim.expand(seed));roots=[]
    for z,t,actions,end in zip(tapes,[21,42],plans,[73,80],strict=True):
        seen={}
        for i,w in enumerate(z['times'][n:],1):seen.setdefault(w//170000-657,i)
        pts={f:[x,y] for f,x,y in z['tracked']['Celeste.ZipMover@5#30']}
        need(min(k for k,i in seen.items()if 1125<=round(z['frames'][n+i-1][1])<=1163 and
             round(z['frames'][n+i-1][2])==-760)==t,'T')
        data=viewC([actions[:seen[a]] for a in range(t,end+1)])
        out=[];trace=[]
        for d,q in enumerate(data):
            p=q['player'];f,x,y,u,v,k,c0,w=q['frames'][-1]
            need(q['stop']=='done'and q['room']=='5' and q['times'][-1]==(657+t+d)*170000 and
              z['frames'][n+seen[t+d]-1]==q['frames'][-1],'literal')
            X,Y=p['Position'];i=min(30,max(0,d-7))
            need(pts[f]==[1128,phasesC()[i][1]-960],'calendar '+str((d,t,pts[f])))
            clk=12-max(0,round(60*p['dashCooldownTimer']));h=p['climbHopSolidPosition'][1]
            lock=max(0,round(60*p['forceMoveXTimer']))if h else 0
            rx,ry=p['movementCounter']
            ready=p['beforeDashSpeed'][0] if clk==0 and k=='Dash' else u
            if clk==0:need((u,v)==(0,0) and k=="Dash","F0")
            a=[d,X-1008,Y+960,['Normal','Climb','Dash'].index(k),c0,clk,lock,ready*6,-v*60,rx*3600,-ry*3600,
               min(130,-p['lastLiftSpeed'][1])*60]
            trace.append([t+d,seen[t+d],X,Y,k,c0,u,v,rx,ry,h,lock,p['forceMoveX'],p['lastLiftSpeed'][1],pts[f][1]])
            out.append(' '.join(map(str,a)))
        src=f'{t} {len(out)-1}\n'+'\n'.join(out)+'\n'
        roots.append((src,trace))
    return dict(player=sh(g.EXE),chapter=sh(g.START),inputs=bytesL(json.dumps(rawC(plans))),films=[r[1]for r in roots]),[b[0]for b in roots]
def pilotsC(maker=peakC,save=False):
    s=maker(False)
    s=s[:s.index('int main(')]+fileC0('cpilot.cc')
    a,data=tracksC()
    a.update(physics=bytesL(s),proof=[])
    with tempfile.TemporaryDirectory(dir=CT)as d:
        u=Path(d);ter=u/'terrain';ter.write_bytes(terrainC().encode())
        exe=chan.hall.compile(u,s)
        for src in data:
            f=u/'movie';f.write_bytes(src.encode())
            try:
                result=wsl(exe,ter,f,CT/'actual5.rider')
                a['proof'].append(result.strip())
            except subprocess.CalledProcessError as ex:
                if save:
                    keep(CT/('film-'+str(time.time_ns())+'.json'),[a,src,ex.stderr,ex.stdout],True)
                print(ex.stderr[:500],ex.stdout[-170:]);raise
    return a
if __name__=='__main__':print(pilotsC(save=True)['proof'])
~~~~~~

<a id="src-cverify-py"></a>
## cverify.py

[回到本节](README.md)

~~~~~~python
"""Read-only sealed products and optional reconstruction at the actual deadlines."""
from cnegative import *
from ckernel import chargeC,kernelC,numericC,tracesC,inspectC,measure5
from cearly import issueC,triggerC,observationsC
from cloose import optionalC
from ceast import eastC
coldSpecs=['jacketHh:108_31_320:1:','portR:88_31_320_1:1:']
frontSpec='actual5:34_31_320_2:1:'
ruleList=[(16,'tagD:actual5:19:20:104'),(0,'tagE:actual5:21:29:104')]
def prevC():
    p=priorC();r=cert('escapement5')
    need(sh(EP/'certificate.json')=='bdb670c420141e8587ee3a292007ae66365cd2bc7dea00ee1c653ad637ff8c66','origin')
    parents=dict(p['parents'],vane3b=sh(VD/'certificate.json'),escapement5=sh(EP/'certificate.json'))
    for k,h in r['parents'].items():
        need(k not in parents or parents[k]==h,'dispute')
        parents[k]=h
    need(all(sh(P/k/'certificate.json')==h for k,h in parents.items()),'parents')
    for k in ('vane3b','escapement5','stair5','rack5','gable4','lamina'):
        need(all(sh(P/k/f)==h for f,h in cert(k)['files'].items()),'anchors '+k)
    need(all(sh(PG/f)==h for f,h in r['carrier'].items()),'front')
    need(r['closure']['first']==[15,15,16,17,19,0]and
       list(r['closure']['data'])==['listen','home','port','reserve','anchor','winter94'] and
       r['bill']['five']==[134,137,136,148],'dates')
    need(all(sh(PG/'safe'/f)==h for f,h in r['closure']['pins'].items()),'cold tables')
    return parents
def statC(spec,rider=False):
    parts=spec.split(':');name=parts[0]
    src=[]
    for j in (False,True):
        k,n,mode,s,m,_,_=keysC(spec,triggerC if rider else coldC,j)
        need(k==name and mode==320 and bytesL(m)==bytesL(snowgate.scenery()),'conditions')
        src.append(bytesL(observationsC(s)if rider else s))
    u,v=(ledgeC(name,r)for r in (False,True))
    a,t=samplesL(u);b,w=samplesL(v)
    need(len(a)==len(t)+1+rider and len(b)==len(w)+1+rider and t==w[:len(t)] and
       (len(t)==n or t[-1][4]==0)and all(max(z[1:5])==0 for z in w[len(t):]),'static')
    need(len(w)==n and [z[0]for z in w]==list(range(1,n+1))and w[0][1]==(1 if name=='portR'else 75) and
       a[len(t)]=='excluded '+str(n)and
       re.fullmatch(r'Cleared [0-9]+ red 0 tainted 0 support 0 terminal 0',b[len(w)]),'acceptance')
    res=dict(days=n,params=spec,cleared=b[len(w)],active=len(t),cost=sum(z[1]for z in w),peak=max(max(z[1:5])for z in w),
             code=src,files=[sh(u),sh(v)])
    if rider:
        z=fileC(k,'rider');x=np.memmap(z,dtype=grainG,mode='r')
        need(a[-1]==b[-1]=='riders '+str(len(x))and z.stat().st_size==64*len(x) and
           np.all((117<=x['x'])&(x['x']<=155)&(x['y']==200)&(x['q']<10)&(x['q']>=0)) and
           np.all(np.diff(x['t'])>=0) and 0<minD(x['t'])<=19 and maxD(x['t'])==n,'day0')
        res.update(digest=sh(z),receipts=np.bincount(x['t']).tolist(),total=len(x))
    return res
def dynC(text,r,front):
    k,name,l,h,n=text.split(':');l=int(l);h=int(h);n=int(n)
    need(name=='actual5' and l<=h<=front['days']and n<=108,'compatible')
    u,v=(fileC(k,a)for a in ('hot','paid'))
    need(u.read_bytes()==v.read_bytes(),'dynamic replay '+k)
    rows,t=samplesL(u);e=rows[-1].split()
    need(e[0]=='OK'and len(rows)==len(t)+1 and all(len(w)==18 for w in t),'no admitted terminals')
    need([w[0]for w in t]==list(range(1,n-l-22)) and n-l-23<=66 and
         all(w[13]==0 and w[14]==0 for w in t if w[0]<48),'priced range')
    count=sum(front['receipts'][l:h+1])
    a,b,c,d,work,empty=map(int,e[1:])
    need(a==front['total']and count==b==c==d>0 and [d,work]==t[-1][15:17]and
         all(w[4]==v[1]for w,v in zip(t,t[1:])),'all starts')
    return dict(params=text,rule=r,first=l,last=h,read=n,counts=[a,count,work,empty],code=[bytesL(tagC(flag,r))for flag in (False,True)],
        ledger=sh(u),peak=max(max(w[1:5])for w in t),cost=sum(w[1]for w in t),
        watch=[w[0]for w in t if w[13]>0],dates=len(t),height=max(w[13]for w in t))
def replayC(mode):
    if not mode or 'fixed'in mode:
        for spec in coldSpecs:multiC('!'+spec)
        issueC('!'+frontSpec)
    for r,text in ruleList:
        if not mode or 'live'in mode or text.split(':')[0]in mode:
            deployC('!'+text,tagC,args=(r,))
    if 'opposite'in mode:
        issueC(frontSpec)
        for i,t in ruleList:deployC(t,tagC,args=(i,))
    if 'contrast'in mode:
        deployC('sparkA:actual5:19:27:102',eastC)
        deployC('abaA:actual5:19:27:102',optionalC)

def crossingsC(n):
    from collections import Counter
    geom=measure5.scene5()
    a=measure5.atlas()[3]
    need(all(w=='1'if (i+123,j-123)in a else w=='0'
             for j,row in enumerate(terrainC().splitlines()[9:])for i,w in enumerate(row)),'grid')
    G=cert('bubblegate')['cut']['adj']
    lines=[]
    def via(h):
        if h[-1]=='6':lines.append(h);return
        if len(h)>=5:return
        for j in G[h[-1]]:
            if j!='1':via(h+[j])
    via(['5'])
    need(sorted(q for q in lines if len(q)<5)==[['5','3b','5','6'],['5','5a','5','6'],['5','5z','5','6'],['5','6']],'detours')
    need(all(w['type']!='zipMover'for k in ('3b','5z')for w in city[k]['entities']),'other cars')
    need(all(not atW(x,g,6)for x in range(1021,1036)for g in range(779,1057)),'reentry')
    need(geom['inlet']==cert('landmarks')['firstFrontiers']['5']and len(geom['inlet'])==1,'landmark')
    c=geom['inlet'][0]
    need(c['floorX']==[[1052,1076]]and c['readyFloorY']==[-741,-741] and not city['5']['triggers'],'door')
    prices=[]
    for x in range(1052,1077):
        costs=[(x-px)**2+(741+py)**2 for px,py in city['5']['spawns']]
        need(costs[0]<costs[1],'left reset')
        prices.append(costs[1]-costs[0])
    need(1108+8<1124 and geom['drop']>0 and not geom['duck'],'old grid')
    need(4*37>=148 and 3*40+min(28+2,19+24,30)-2>=148 and
         856+5*30<1019 and 784+6*5<886 and 903+5*23<1019 and n+41<=148,'byways')
    return dict(static=geom,chamber=bytesL(terrainC()),edges=lines,anchorMargin=min(prices),order=[148,148,6*37])
def boundsC(n,doors,classes):
    need(100<=n<=107 and len(classes)==6,'numeric conditions')
    need([ (p['V'],p['length'],p['cost'])for p in classes]==[(240,8,36),(240,10,35),(240,12,34),
          (290,14,28),(290,10,30),(290,7,32)],'upper ledger')
    splits=[]
    for ell in (48,52,55):
        need(61-ell+1 in [14,10,7],'heat clock')
    # The exact same lower bound applies at all later or colder dates.
    for c in range(48,67):
        sp=next(p for p in classes[3:][::-1]if p['length']>=62-c)
        need(sp['cost']==(32 if c>=55 else 30 if c>=52 else 28),'heat prices')
        need(all(a>=((max(160,290-14*max(0,t-61))*1000+59)//60+1)for t,a in enumerate(sp['inc'],c)),'calendar cover')
        splits.append(sp['cost'])
    costs=[]
    for g in range(761,900):
        k=max(0,((899-g)*1000-1)//4001)
        first=max(1,(1000*(886-g)+4000)//4001)
        need(not k or g*1000+k*4001<899000,'strict ridge')
        need(first<=1 or g*1000+(first-1)*4001<886000,'spring')
        for run in range(1,13):
            clock=max(0,run-k)
            ledger=next(p for p in classes[:3]if clock<=p['length'])
            fee=k+(36 if clock<=8 else 35 if clock<=10 else 34)
            need(fee==k+ledger['cost']and all(x>=1+(max(160,240-14*max(0,i-run))*1000+59)//60
                for i,x in enumerate(ledger['inc'],k+1)),'delayed price')
            costs.append([g,first,k,run,fee])
    need(954-5*10>898 and 120>23*5 and 855+23*5<1019,'limits')
    def exact(c):
        z=[0]*12
        for j in range(c):
            un=[0]*12
            for a,r in enumerate(z):
                un[min(11,a+1)]=max(un[min(11,a+1)],r+(4001 if a<10 else 3000))
                if a==11:un[0]=max(un[0],r)
            z=un
        return max(z)
    need(all(exact(t)<=snowgate.earn(t)for t in range(n+1)) and
         all(int(f)==snowgate.grade(i,0) for i,f in enumerate(feesC().split())),'pressure')
    late=snowgate.validity(n,n-67);re=snowgate.validity(88,22)
    need(late[0]>=12000 and re[0]>=12000 and 15-13+87>88,'stopped')
    # Last bought phase i at j. Supply of the same i, age, and d
    # at relative date j-(r-13), independent of actual earlier inputs.
    count=0
    for first,last in ((n-74,n),(15,88)):
        for t in range(first,last+1):
            off=t-13
            need(last-off<=87,'t')
            for j in range(t+8,last+1):
                for i in range(1,min(30,j-t-7)+1):
                    need(i<=j-off-20 and last-j==last-off-(j-off),'cover')
                    count+=1
    need(sum(p['counts'][1]for p in doors)>0 and
         [i for p in doors for i in range(p['first'],p['last']+1)]==list(range(19,n-74)) and
         all(p['read']==n for p in doors),'T partition')
    return dict(control=bytesL(feesC()),schedules=splits,delays=[len(costs),bytesL(json.dumps(costs))],
                late=late,reset=re,shifts=count)
def contrastC(front):
    d=dynC('tagA:actual5:19:27:102',0,front)
    a,t=samplesL(fileC('sparkA','hot'));b,u=samplesL(fileC('abaA','hot'))
    need(a[-1].startswith('Goal 51 @30 276 78 ')and b[-1].startswith('OK 198202 75819 75819 75819 '),'counterpair')
    code1=tagC(False);code2=optionalC(False);code3=eastC(False)
    need(code1.index("if(day>=13)") and len(code1)>len(code3) and b[-1].split()[:5]==['OK','198202','75819','75819','75819'],'scope')
    return dict(anchor=d,tests=[dict(code=bytesL(code),file=sh(fileC(k,'hot')),end=row[-1],prior=sum(v[1]for v in w))
                for k,row,w,code in [('abaA',b,u,code2),('sparkA',a,t,code3)]])
~~~~~~

<a id="src-steps-lean"></a>
## Steps.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 80000000
set_option maxRecDepth 16384
namespace Cistern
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


/- Escape by a last charged suffix. The movement transfer and game
semantics are separate proof obligations; no optimal suffix equality. -/
inductive Trail {A : Type} (r : A → A → Prop) : Nat → A → A → Prop where
  | first (x) : Trail r 0 x x
  | thenDo {n x y z} : Trail r n x y → r y z → Trail r (n+1) x z

theorem follow {A B : Type} {rel : Nat → A → B → Prop}
    {run : A → A → Prop} {cover : B → B → Prop}
    (s : ∀ n x y u, rel n x u → run x y → ∃ v, cover u v ∧ rel (n+1) y v)
    {a b : A} {u : B} {d : Nat} (starts : rel 0 a u) (p : Trail run d a b) :
    ∃ v, Trail cover d u v ∧ rel d b v := by
  induction p with
  | first => exact ⟨u,.first u,starts⟩
  | thenDo _ next ih =>
    obtain ⟨w,g,i⟩ := ih starts
    obtain ⟨v,f,j⟩ := s _ _ _ _ i next
    exact ⟨v,.thenDo g f,j⟩
theorem firstAt {A : Type} {run : A → A → Prop} (q : A → Prop)
    {n : Nat} {a b : A} (p : Trail run n a b) :
    (¬q a ∧ ¬q b ∧ Trail (fun x y => run x y ∧ ¬q y) n a b) ∨
    (∃ i j r, i+j=n ∧ q r ∧ Trail (fun x y => run x y ∧ ¬q x) i a r ∧ Trail run j r b) := by
  induction p with
  | first x =>
    by_cases z : q x
    · exact .inr ⟨0,0,x,rfl,z,.first x,.first x⟩
    · exact .inl ⟨z,z,.first x⟩
  | @thenDo n a b c _ nxt ih =>
    rcases ih with ⟨ha,hb,pp⟩ | ⟨i,j,r,e,h,u,v⟩
    · by_cases s : q c
      · have both : ∀ {k x y}, Trail (fun x y => run x y ∧ ¬q y) k x y →
            ¬q x → Trail (fun x y => run x y ∧ ¬q x) k x y ∧ ¬q y := by
          intro k x y path
          induction path with
          | first => exact fun hx => ⟨.first _,hx⟩
          | thenDo _ step prev =>
            intro hx; obtain ⟨g,l⟩ := prev hx
            exact ⟨.thenDo g ⟨step.1,l⟩,step.2⟩
        exact .inr ⟨n+1,0,c,rfl,s,.thenDo (both pp ha).1 ⟨nxt,hb⟩,.first c⟩
      · exact .inl ⟨ha,s,.thenDo pp ⟨nxt,s⟩⟩
    · exact .inr ⟨i,j+1,r,by omega,h,u,.thenDo v nxt⟩

theorem suffixClock {l r x y : Nat} (e : l ≤ r) (a : x = r+y) : l+y ≤ x := by omega
theorem phaseShift {r n j i : Nat} (e : 13 ≤ r) (s : n ≤ r+74) (z : i+7+r ≤ j)
    (y : j ≤ n) :
    i+20 ≤ j-(r-13) ∧ n-(r-13) ≤ 87 ∧ n-j = n-(r-13)-(j-(r-13)) := by omega
theorem calendarShift {r n j : Nat} (e : 13 ≤ r) (s : n ≤ r+74) (z : r+7 ≤ j)
    (p d : Nat) :
    j+min d (12-p)-(r+7) = j-(r-13)+min d (12-p)-20 ∧ n-j ≤ 67 := by omega
theorem clockLimit {q h : Nat} (n : q ≤ 38) (p : h ≤ q+9) : h+14 ≤ 61 := by omega
theorem grantAge {d i : Nat} (e : 48 ≤ d) (z : 38 ≥ i) : i+10 ≤ d := by omega
theorem westRoof {a b g h : Nat} (s : 954 ≤ g) (endLow : h ≤ 898)
    (fall : g ≤ h + 10*(b-a+1)) : a+5 ≤ b := by omega
theorem eastWarm {g e t : Nat} (has : 899000 ≤ g+4001*e)
    (win : 1000*t ≤ 899000-g) (k : Nat) (pos : k > 0)
    (tax : k*4001 < 1000*t) : k < e := by omega
theorem springWarm {g e : Nat} (has : 886000 ≤ g+4001*e) (k : Nat) (pos : k > 0)
    (tax : (k-1)*4001 < 886000-g) : k ≤ e := by omega
theorem hitCost {left k a b : Nat} (tooShort : left < min (k+a) (37+b))
    (pay : (k+a ≤ left) ∨ (0<b ∧ 37+b ≤ left)) : False := by omega
theorem stepWindow {d u : Nat} (s : d ≤ 38) (e : 38 ≤ u)
    (a : Nat) (h : a ≤ 130) : 160+a ≤ 290 ∧ d+23 ≤ u+23 := by omega
theorem risingGap {a x y : Int} (h : a ≤ x) (j : -a ≤ y) : 0 ≤ x+y := by omega
theorem returnAway {a b h : Nat} (travel : a+b ≤ 30) (s : h ≤ 856) : h + 5*b < 1019 := by omega
theorem returnCold {a b h : Nat} (travel : a+b ≤ 30) (s : h ≤ 784) : h + 5*b < 1019 := by omega
theorem returnBounce {a b h : Nat} (travel : a+b ≤ 30) (s : h ≤ 903)
    (p : 7 ≤ a) : h+5*b < 1019 := by omega
theorem noLowBounce {a h : Nat} (m : a ≤ 6) (s : h ≤ 784) : h+5*a < 886 := by omega
theorem reenter {n : Nat} (e : 903+5*n ≥ 1019) : 24 ≤ n := by omega
theorem beforeRight {t n : Nat} (e : t ≥ 19) (f : 24 ≤ n) : 148 ≤ 120+t+n-2 := by omega
theorem loopTotals {t n : Nat} (z : 30 ≤ t+n) : 148 ≤ 120+t+n-2 := by omega
theorem loopReset {t : Nat} (x : 30 ≤ t) : 148 ≤ 3*40+t-2 := by omega

theorem boundSums {H D n k : Nat} (power : D ≤ 80) (b : k ≤ D)
    (e : H ≤ 766 + k) (extra : Nat) (delivery : extra ≤ D-k+10) :
    H + extra + 5*n ≤ 856 + 5*n := by omega
theorem pushOnce {top body up : Int} (over : top-up < body) (old : body ≤ top) :
    body+(-up-(body-top))=top-up ∧ 0 < body-(top-up) ∧ body-(top-up) ≤ up := by omega
theorem noDelayedReturn {a n g : Nat} (bounds : n ≤ 89) (already : 68 ≤ a)
   (g0 : g ≤ 856) : g + 5*(n+1-a) < 1019 := by omega
theorem noEpochReplay {d u a : Nat} (start : d ≤ 38) (endCredit : u < d+10)
    (duration : a < u+15) : a ≤ 61 := by omega

theorem spanFinish (x y t n : Nat) (base : t ≥ x) (reach : n=t+y)
    (ban : 85 < y) : x+85<n := by omega
theorem lateBill (a b n : Nat) (start : a ≤ n) (stop : n ≤ b+74)
    (same : 13 ≤ b) (early : b+7 ≤ a) :
    n-(b-13) ≤ 87 ∧ n-a = n-(b-13)-(a-(b-13)) := by omega
theorem waitDoor {r a b : Nat} (cost : 30 ≤ a) (extra : r ≥ 37)
    (money : 3*40 + a - 2 ≤ b ∨ 4*r ≤ b) : 148 ≤ b := by omega

def schedule0 : List Nat := [4001, 4001, 4001, 4001, 4001, 4001, 4001, 4001, 3768, 3535, 3301, 3068, 2835, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668]
def grid0 : Rows := [
[899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000],
[899000, 899000, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001],
[903001, 899000, 903001, 903001, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002],
[907002, 899000, 907002, 903001, 907002, 907002, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003],
[911003, 899000, 911003, 903001, 911003, 907002, 911003, 911003, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004],
[915004, 899000, 915004, 903001, 915004, 907002, 915004, 911003, 915004, 915004, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005],
[919005, 899000, 919005, 903001, 919005, 907002, 919005, 911003, 919005, 915004, 919005, 919005, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006],
[923006, 899000, 923006, 903001, 923006, 907002, 923006, 911003, 923006, 915004, 923006, 919005, 923006, 923006, 927007, 927007, 927007, 927007, 927007, 927007, 927007, 927007, 927007, 927007],
[927007, 899000, 927007, 903001, 927007, 907002, 927007, 911003, 927007, 915004, 927007, 919005, 927007, 923006, 927007, 927007, 931008, 931008, 931008, 931008, 931008, 931008, 931008, 931008],
[931008, 899000, 931008, 903001, 931008, 907002, 931008, 911003, 931008, 915004, 931008, 919005, 931008, 923006, 931008, 927007, 931008, 931008, 935009, 935009, 935009, 935009, 934776, 934776],
[934776, 899000, 935009, 903001, 935009, 907002, 935009, 911003, 935009, 915004, 935009, 919005, 935009, 923006, 935009, 927007, 935009, 931008, 935009, 935009, 939010, 939010, 938544, 938544],
[938544, 899000, 938777, 903001, 939010, 907002, 939010, 911003, 939010, 915004, 939010, 919005, 939010, 923006, 939010, 927007, 939010, 931008, 939010, 935009, 939010, 939010, 942311, 942311],
[942311, 899000, 942545, 903001, 942778, 907002, 943011, 911003, 943011, 915004, 943011, 919005, 943011, 940501, 943011, 940501, 943011, 940501, 943011, 940501, 943011, 940501, 945379, 945379],
[945379, 899000, 946312, 903001, 946546, 907002, 946779, 911003, 947012, 915004, 947012, 919005, 947012, 940501, 947012, 944502, 947012, 944502, 947012, 944502, 947012, 944502, 948214, 948214],
[948214, 899000, 949380, 903001, 950313, 907002, 950547, 911003, 950780, 915004, 951013, 919005, 951013, 940501, 951013, 944502, 951013, 948503, 951013, 948503, 951013, 948503, 950882, 950882],
[950882, 899000, 952215, 903001, 953381, 907002, 954314, 911003, 954548, 915004, 954781, 919005, 955014, 940501, 955014, 944502, 955014, 948503, 955014, 952504, 955014, 952504, 953681, 953550],
[953550, 899000, 954883, 903001, 956216, 907002, 957382, 911003, 958315, 915004, 958549, 919005, 958782, 940501, 959015, 944502, 959015, 948503, 959015, 952504, 959015, 956505, 957682, 956218],
[956218, 899000, 957551, 903001, 958884, 907002, 960217, 911003, 961383, 915004, 962316, 919005, 962550, 940501, 962783, 944502, 963016, 948503, 963016, 952504, 963016, 956505, 961683, 959173],
[959173, 899000, 960219, 903001, 961552, 907002, 962885, 911003, 964218, 915004, 965384, 919005, 966317, 940501, 966551, 944502, 966784, 948503, 967017, 952504, 967017, 956505, 966000, 961841],
[961841, 899000, 963174, 903001, 964220, 907002, 966000, 911003, 966886, 915004, 968219, 919005, 969385, 940501, 970318, 944502, 971000, 948503, 971000, 952504, 971018, 956505, 969685, 964509],
[964509, 899000, 966000, 903001, 967175, 907002, 968221, 911003, 970001, 915004, 971000, 919005, 972220, 940501, 973386, 944502, 974319, 948503, 975001, 952504, 975001, 956505, 973686, 967177],
[967177, 899000, 968510, 903001, 970001, 907002, 971176, 911003, 972222, 915004, 974002, 919005, 975001, 940501, 976221, 944502, 977387, 948503, 978320, 952504, 979002, 956505, 977669, 969845],
[969845, 899000, 971178, 903001, 972511, 907002, 974002, 911003, 975177, 915004, 976223, 919005, 978003, 940501, 979002, 944502, 980222, 948503, 981388, 952504, 982321, 956505, 981670, 972513],
[972513, 899000, 973846, 903001, 975179, 907002, 976512, 911003, 978003, 915004, 979178, 919005, 980224, 940501, 982004, 944502, 983003, 948503, 984223, 952504, 985389, 956505, 984989, 975181],
[975181, 899000, 976514, 903001, 977847, 907002, 979180, 911003, 980513, 915004, 982004, 919005, 983179, 940501, 984225, 944502, 986005, 948503, 987004, 952504, 988224, 956505, 988057, 977849],
[977849, 899000, 979182, 903001, 980515, 907002, 981848, 911003, 983181, 915004, 984514, 919005, 986005, 940501, 987180, 944502, 988226, 948503, 990006, 952504, 991005, 956505, 990892, 980517],
[980517, 899000, 981850, 903001, 983183, 907002, 984516, 911003, 985849, 915004, 987182, 919005, 988515, 940501, 990006, 944502, 991181, 948503, 992227, 952504, 994007, 956505, 993673, 983185],
[983185, 899000, 984518, 903001, 985851, 907002, 987184, 911003, 988517, 915004, 989850, 919005, 991183, 940501, 992516, 944502, 994007, 948503, 995182, 952504, 996228, 956505, 996675, 985853],
[985853, 899000, 987186, 903001, 988519, 907002, 989852, 911003, 991185, 915004, 992518, 919005, 993851, 940501, 995184, 944502, 996517, 948503, 998008, 952504, 999183, 956505, 999343, 988521],
[988521, 899000, 989854, 903001, 991187, 907002, 992520, 911003, 993853, 915004, 995186, 919005, 996519, 940501, 997852, 944502, 999185, 948503, 1000518, 952504, 1002009, 956505, 1002011, 991189],
[991189, 899000, 992522, 903001, 993855, 907002, 995188, 911003, 996521, 915004, 997854, 919005, 999187, 940501, 1000520, 944502, 1001853, 948503, 1003186, 952504, 1004519, 956505, 1004679, 993857],
[993857, 899000, 995190, 903001, 996523, 907002, 997856, 911003, 999189, 915004, 1000522, 919005, 1001855, 940501, 1003188, 944502, 1004521, 948503, 1005854, 952504, 1007187, 956505, 1007347, 996525],
[996525, 899000, 997858, 903001, 999191, 907002, 1000524, 911003, 1001857, 915004, 1003190, 919005, 1004523, 940501, 1005856, 944502, 1007189, 948503, 1008522, 952504, 1009855, 956505, 1010015, 999193],
[999193, 899000, 1000526, 903001, 1001859, 907002, 1003192, 911003, 1004525, 915004, 1005858, 919005, 1007191, 940501, 1008524, 944502, 1009857, 948503, 1011190, 952504, 1012523, 956505, 1012683, 1001861],
[1001861, 899000, 1003194, 903001, 1004527, 907002, 1005860, 911003, 1007193, 915004, 1008526, 919005, 1009859, 940501, 1011192, 944502, 1012525, 948503, 1013858, 952504, 1015191, 956505, 1015351, 1004529],
[1004529, 899000, 1005862, 903001, 1007195, 907002, 1008528, 911003, 1009861, 915004, 1011194, 919005, 1012527, 940501, 1013860, 944502, 1015193, 948503, 1016526, 952504, 1017859, 956505, 1018019, 1007197]]
theorem grid0Check : check schedule0 grid0 = true := by decide
theorem exclude0 {t k x : Nat} (v : Visit schedule0 t k x)
    (h : 1018500 ≤ x) : 35 < t := miss grid0Check v h
def schedule1 : List Nat := [4001, 4001, 4001, 4001, 4001, 4001, 4001, 4001, 4001, 4001, 3768, 3535, 3301, 3068, 2835, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668]
def grid1 : Rows := [
[899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000],
[899000, 899000, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001],
[903001, 899000, 903001, 903001, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002],
[907002, 899000, 907002, 903001, 907002, 907002, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003],
[911003, 899000, 911003, 903001, 911003, 907002, 911003, 911003, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004],
[915004, 899000, 915004, 903001, 915004, 907002, 915004, 911003, 915004, 915004, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005],
[919005, 899000, 919005, 903001, 919005, 907002, 919005, 911003, 919005, 915004, 919005, 919005, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006],
[923006, 899000, 923006, 903001, 923006, 907002, 923006, 911003, 923006, 915004, 923006, 919005, 923006, 923006, 927007, 927007, 927007, 927007, 927007, 927007, 927007, 927007, 927007, 927007],
[927007, 899000, 927007, 903001, 927007, 907002, 927007, 911003, 927007, 915004, 927007, 919005, 927007, 923006, 927007, 927007, 931008, 931008, 931008, 931008, 931008, 931008, 931008, 931008],
[931008, 899000, 931008, 903001, 931008, 907002, 931008, 911003, 931008, 915004, 931008, 919005, 931008, 923006, 931008, 927007, 931008, 931008, 935009, 935009, 935009, 935009, 935009, 935009],
[935009, 899000, 935009, 903001, 935009, 907002, 935009, 911003, 935009, 915004, 935009, 919005, 935009, 923006, 935009, 927007, 935009, 931008, 935009, 935009, 939010, 939010, 939010, 939010],
[939010, 899000, 939010, 903001, 939010, 907002, 939010, 911003, 939010, 915004, 939010, 919005, 939010, 923006, 939010, 927007, 939010, 931008, 939010, 935009, 939010, 939010, 942778, 942778],
[942778, 899000, 943011, 903001, 943011, 907002, 943011, 911003, 943011, 915004, 943011, 919005, 943011, 940501, 943011, 940501, 943011, 940501, 943011, 940501, 943011, 940501, 946313, 946313],
[946313, 899000, 946779, 903001, 947012, 907002, 947012, 911003, 947012, 915004, 947012, 919005, 947012, 940501, 947012, 944502, 947012, 944502, 947012, 944502, 947012, 944502, 949614, 949614],
[949614, 899000, 950314, 903001, 950780, 907002, 951013, 911003, 951013, 915004, 951013, 919005, 951013, 940501, 951013, 944502, 951013, 948503, 951013, 948503, 951013, 948503, 952682, 952682],
[952682, 899000, 953615, 903001, 954315, 907002, 954781, 911003, 955014, 915004, 955014, 919005, 955014, 940501, 955014, 944502, 955014, 948503, 955014, 952504, 955014, 952504, 955517, 955517],
[955517, 899000, 956683, 903001, 957616, 907002, 958316, 911003, 958782, 915004, 959015, 919005, 959015, 940501, 959015, 944502, 959015, 948503, 959015, 952504, 959015, 956505, 958185, 958185],
[958185, 899000, 959518, 903001, 960684, 907002, 961617, 911003, 962317, 915004, 962783, 919005, 963016, 940501, 963016, 944502, 963016, 948503, 963016, 952504, 963016, 956505, 961683, 960853],
[960853, 899000, 962186, 903001, 963519, 907002, 964685, 911003, 966000, 915004, 966318, 919005, 966784, 940501, 967017, 944502, 967017, 948503, 967017, 952504, 967017, 956505, 966000, 963521],
[963521, 899000, 964854, 903001, 966187, 907002, 967520, 911003, 968686, 915004, 970001, 919005, 970319, 940501, 971000, 944502, 971018, 948503, 971018, 952504, 971018, 956505, 969685, 966189],
[966189, 899000, 967522, 903001, 968855, 907002, 970188, 911003, 971521, 915004, 972687, 919005, 974002, 940501, 974320, 944502, 975001, 948503, 975019, 952504, 975019, 956505, 973686, 968857],
[968857, 899000, 970190, 903001, 971523, 907002, 972856, 911003, 974189, 915004, 975522, 919005, 976688, 940501, 978003, 944502, 978321, 948503, 979002, 952504, 979020, 956505, 977687, 971525],
[971525, 899000, 972858, 903001, 974191, 907002, 975524, 911003, 976857, 915004, 978190, 919005, 979523, 940501, 980689, 944502, 982004, 948503, 982322, 952504, 983003, 956505, 981688, 974193],
[974193, 899000, 975526, 903001, 976859, 907002, 978192, 911003, 979525, 915004, 980858, 919005, 982191, 940501, 983524, 944502, 984690, 948503, 986005, 952504, 986323, 956505, 985671, 976861],
[976861, 899000, 978194, 903001, 979527, 907002, 980860, 911003, 982193, 915004, 983526, 919005, 984859, 940501, 986192, 944502, 987525, 948503, 988691, 952504, 990006, 956505, 988991, 979529],
[979529, 899000, 980862, 903001, 982195, 907002, 983528, 911003, 984861, 915004, 986194, 919005, 987527, 940501, 988860, 944502, 990193, 948503, 991526, 952504, 992692, 956505, 992674, 982197],
[982197, 899000, 983530, 903001, 984863, 907002, 986196, 911003, 987529, 915004, 988862, 919005, 990195, 940501, 991528, 944502, 992861, 948503, 994194, 952504, 995527, 956505, 995360, 984865],
[984865, 899000, 986198, 903001, 987531, 907002, 988864, 911003, 990197, 915004, 991530, 919005, 992863, 940501, 994196, 944502, 995529, 948503, 996862, 952504, 998195, 956505, 998195, 987533],
[987533, 899000, 988866, 903001, 990199, 907002, 991532, 911003, 992865, 915004, 994198, 919005, 995531, 940501, 996864, 944502, 998197, 948503, 999530, 952504, 1000863, 956505, 1000863, 990201],
[990201, 899000, 991534, 903001, 992867, 907002, 994200, 911003, 995533, 915004, 996866, 919005, 998199, 940501, 999532, 944502, 1000865, 948503, 1002198, 952504, 1003531, 956505, 1003531, 992869],
[992869, 899000, 994202, 903001, 995535, 907002, 996868, 911003, 998201, 915004, 999534, 919005, 1000867, 940501, 1002200, 944502, 1003533, 948503, 1004866, 952504, 1006199, 956505, 1006199, 995537],
[995537, 899000, 996870, 903001, 998203, 907002, 999536, 911003, 1000869, 915004, 1002202, 919005, 1003535, 940501, 1004868, 944502, 1006201, 948503, 1007534, 952504, 1008867, 956505, 1008867, 998205],
[998205, 899000, 999538, 903001, 1000871, 907002, 1002204, 911003, 1003537, 915004, 1004870, 919005, 1006203, 940501, 1007536, 944502, 1008869, 948503, 1010202, 952504, 1011535, 956505, 1011535, 1000873],
[1000873, 899000, 1002206, 903001, 1003539, 907002, 1004872, 911003, 1006205, 915004, 1007538, 919005, 1008871, 940501, 1010204, 944502, 1011537, 948503, 1012870, 952504, 1014203, 956505, 1014203, 1003541],
[1003541, 899000, 1004874, 903001, 1006207, 907002, 1007540, 911003, 1008873, 915004, 1010206, 919005, 1011539, 940501, 1012872, 944502, 1014205, 948503, 1015538, 952504, 1016871, 956505, 1016871, 1006209]]
theorem grid1Check : check schedule1 grid1 = true := by decide
theorem exclude1 {t k x : Nat} (v : Visit schedule1 t k x)
    (h : 1018500 ≤ x) : 34 < t := miss grid1Check v h
def schedule2 : List Nat := [4001, 4001, 4001, 4001, 4001, 4001, 4001, 4001, 4001, 4001, 4001, 4001, 3768, 3535, 3301, 3068, 2835, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668]
def grid2 : Rows := [
[899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000],
[899000, 899000, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001, 903001],
[903001, 899000, 903001, 903001, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002, 907002],
[907002, 899000, 907002, 903001, 907002, 907002, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003, 911003],
[911003, 899000, 911003, 903001, 911003, 907002, 911003, 911003, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004, 915004],
[915004, 899000, 915004, 903001, 915004, 907002, 915004, 911003, 915004, 915004, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005, 919005],
[919005, 899000, 919005, 903001, 919005, 907002, 919005, 911003, 919005, 915004, 919005, 919005, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006, 923006],
[923006, 899000, 923006, 903001, 923006, 907002, 923006, 911003, 923006, 915004, 923006, 919005, 923006, 923006, 927007, 927007, 927007, 927007, 927007, 927007, 927007, 927007, 927007, 927007],
[927007, 899000, 927007, 903001, 927007, 907002, 927007, 911003, 927007, 915004, 927007, 919005, 927007, 923006, 927007, 927007, 931008, 931008, 931008, 931008, 931008, 931008, 931008, 931008],
[931008, 899000, 931008, 903001, 931008, 907002, 931008, 911003, 931008, 915004, 931008, 919005, 931008, 923006, 931008, 927007, 931008, 931008, 935009, 935009, 935009, 935009, 935009, 935009],
[935009, 899000, 935009, 903001, 935009, 907002, 935009, 911003, 935009, 915004, 935009, 919005, 935009, 923006, 935009, 927007, 935009, 931008, 935009, 935009, 939010, 939010, 939010, 939010],
[939010, 899000, 939010, 903001, 939010, 907002, 939010, 911003, 939010, 915004, 939010, 919005, 939010, 923006, 939010, 927007, 939010, 931008, 939010, 935009, 939010, 939010, 943011, 943011],
[943011, 899000, 943011, 903001, 943011, 907002, 943011, 911003, 943011, 915004, 943011, 919005, 943011, 940501, 943011, 940501, 943011, 940501, 943011, 940501, 943011, 940501, 947012, 947012],
[947012, 899000, 947012, 903001, 947012, 907002, 947012, 911003, 947012, 915004, 947012, 919005, 947012, 940501, 947012, 944502, 947012, 944502, 947012, 944502, 947012, 944502, 950780, 950780],
[950780, 899000, 951013, 903001, 951013, 907002, 951013, 911003, 951013, 915004, 951013, 919005, 951013, 940501, 951013, 944502, 951013, 948503, 951013, 948503, 951013, 948503, 954315, 954315],
[954315, 899000, 954781, 903001, 955014, 907002, 955014, 911003, 955014, 915004, 955014, 919005, 955014, 940501, 955014, 944502, 955014, 948503, 955014, 952504, 955014, 952504, 957616, 957616],
[957616, 899000, 958316, 903001, 958782, 907002, 959015, 911003, 959015, 915004, 959015, 919005, 959015, 940501, 959015, 944502, 959015, 948503, 959015, 952504, 959015, 956505, 960684, 960684],
[960684, 899000, 961617, 903001, 962317, 907002, 962783, 911003, 963016, 915004, 963016, 919005, 963016, 940501, 963016, 944502, 963016, 948503, 963016, 952504, 963016, 956505, 963519, 963519],
[963519, 899000, 964685, 903001, 966000, 907002, 966318, 911003, 966784, 915004, 967017, 919005, 967017, 940501, 967017, 944502, 967017, 948503, 967017, 952504, 967017, 956505, 966187, 966187],
[966187, 899000, 967520, 903001, 968686, 907002, 970001, 911003, 970319, 915004, 971000, 919005, 971018, 940501, 971018, 944502, 971018, 948503, 971018, 952504, 971018, 956505, 969685, 968855],
[968855, 899000, 970188, 903001, 971521, 907002, 972687, 911003, 974002, 915004, 974320, 919005, 975001, 940501, 975019, 944502, 975019, 948503, 975019, 952504, 975019, 956505, 973686, 971523],
[971523, 899000, 972856, 903001, 974189, 907002, 975522, 911003, 976688, 915004, 978003, 919005, 978321, 940501, 979002, 944502, 979020, 948503, 979020, 952504, 979020, 956505, 977687, 974191],
[974191, 899000, 975524, 903001, 976857, 907002, 978190, 911003, 979523, 915004, 980689, 919005, 982004, 940501, 982322, 944502, 983003, 948503, 983021, 952504, 983021, 956505, 981688, 976859],
[976859, 899000, 978192, 903001, 979525, 907002, 980858, 911003, 982191, 915004, 983524, 919005, 984690, 940501, 986005, 944502, 986323, 948503, 987004, 952504, 987022, 956505, 985689, 979527],
[979527, 899000, 980860, 903001, 982193, 907002, 983526, 911003, 984859, 915004, 986192, 919005, 987525, 940501, 988691, 944502, 990006, 948503, 990324, 952504, 991005, 956505, 989690, 982195],
[982195, 899000, 983528, 903001, 984861, 907002, 986194, 911003, 987527, 915004, 988860, 919005, 990193, 940501, 991526, 944502, 992692, 948503, 994007, 952504, 994325, 956505, 993673, 984863],
[984863, 899000, 986196, 903001, 987529, 907002, 988862, 911003, 990195, 915004, 991528, 919005, 992861, 940501, 994194, 944502, 995527, 948503, 996693, 952504, 998008, 956505, 996993, 987531],
[987531, 899000, 988864, 903001, 990197, 907002, 991530, 911003, 992863, 915004, 994196, 919005, 995529, 940501, 996862, 944502, 998195, 948503, 999528, 952504, 1000694, 956505, 1000676, 990199],
[990199, 899000, 991532, 903001, 992865, 907002, 994198, 911003, 995531, 915004, 996864, 919005, 998197, 940501, 999530, 944502, 1000863, 948503, 1002196, 952504, 1003529, 956505, 1003362, 992867],
[992867, 899000, 994200, 903001, 995533, 907002, 996866, 911003, 998199, 915004, 999532, 919005, 1000865, 940501, 1002198, 944502, 1003531, 948503, 1004864, 952504, 1006197, 956505, 1006197, 995535],
[995535, 899000, 996868, 903001, 998201, 907002, 999534, 911003, 1000867, 915004, 1002200, 919005, 1003533, 940501, 1004866, 944502, 1006199, 948503, 1007532, 952504, 1008865, 956505, 1008865, 998203],
[998203, 899000, 999536, 903001, 1000869, 907002, 1002202, 911003, 1003535, 915004, 1004868, 919005, 1006201, 940501, 1007534, 944502, 1008867, 948503, 1010200, 952504, 1011533, 956505, 1011533, 1000871],
[1000871, 899000, 1002204, 903001, 1003537, 907002, 1004870, 911003, 1006203, 915004, 1007536, 919005, 1008869, 940501, 1010202, 944502, 1011535, 948503, 1012868, 952504, 1014201, 956505, 1014201, 1003539],
[1003539, 899000, 1004872, 903001, 1006205, 907002, 1007538, 911003, 1008871, 915004, 1010204, 919005, 1011537, 940501, 1012870, 944502, 1014203, 948503, 1015536, 952504, 1016869, 956505, 1016869, 1006207]]
theorem grid2Check : check schedule2 grid2 = true := by decide
theorem exclude2 {t k x : Nat} (v : Visit schedule2 t k x)
    (h : 1018500 ≤ x) : 33 < t := miss grid2Check v h
def schedule3 : List Nat := [4835, 4835, 4835, 4835, 4835, 4835, 4835, 4835, 4835, 4835, 4835, 4835, 4835, 4835, 4601, 4368, 4135, 3901, 3668, 3435, 3201, 2968, 2735, 2668, 2668, 2668, 2668]
def grid3 : Rows := [
[899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000],
[899000, 899000, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835],
[903835, 899000, 903835, 903835, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670],
[908670, 899000, 908670, 903835, 908670, 908670, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505],
[913505, 899000, 913505, 903835, 913505, 908670, 913505, 913505, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340],
[918340, 899000, 918340, 903835, 918340, 908670, 918340, 913505, 918340, 918340, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175],
[923175, 899000, 923175, 903835, 923175, 908670, 923175, 913505, 923175, 918340, 923175, 923175, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010],
[928010, 899000, 928010, 903835, 928010, 908670, 928010, 913505, 928010, 918340, 928010, 923175, 928010, 928010, 932845, 932845, 932845, 932845, 932845, 932845, 932845, 932845, 932845, 932845],
[932845, 899000, 932845, 903835, 932845, 908670, 932845, 913505, 932845, 918340, 932845, 923175, 932845, 928010, 932845, 932845, 937680, 937680, 937680, 937680, 937680, 937680, 937680, 937680],
[937680, 899000, 937680, 903835, 937680, 908670, 937680, 913505, 937680, 918340, 937680, 923175, 937680, 928010, 937680, 932845, 937680, 937680, 942515, 942515, 942515, 942515, 942515, 942515],
[942515, 899000, 942515, 903835, 942515, 908670, 942515, 913505, 942515, 918340, 942515, 923175, 942515, 941335, 942515, 941335, 942515, 941335, 942515, 942515, 947350, 947350, 947350, 947350],
[947350, 899000, 947350, 903835, 947350, 908670, 947350, 913505, 947350, 918340, 947350, 923175, 947350, 941335, 947350, 946170, 947350, 946170, 947350, 946170, 947350, 947350, 952185, 952185],
[952185, 899000, 952185, 903835, 952185, 908670, 952185, 913505, 952185, 918340, 952185, 923175, 952185, 941335, 952185, 946170, 952185, 951005, 952185, 951005, 952185, 951005, 957020, 957020],
[957020, 899000, 957020, 903835, 957020, 908670, 957020, 913505, 957020, 918340, 957020, 923175, 957020, 941335, 957020, 946170, 957020, 951005, 957020, 955840, 957020, 955840, 961855, 961855],
[961855, 899000, 961855, 903835, 961855, 908670, 961855, 913505, 961855, 918340, 961855, 923175, 961855, 941335, 961855, 946170, 961855, 951005, 961855, 955840, 961855, 960675, 966690, 966690],
[966690, 899000, 966456, 903601, 966456, 908436, 966456, 913271, 966456, 918106, 966456, 922941, 966456, 941101, 966456, 945936, 966456, 950771, 966456, 955606, 966456, 960441, 971291, 971291],
[971291, 899000, 971058, 903368, 971000, 907969, 971000, 912804, 971000, 917639, 971000, 922474, 971000, 940868, 971000, 945469, 971000, 950304, 971000, 955139, 971000, 959974, 975659, 975659],
[975659, 899000, 975426, 903135, 975193, 907503, 975135, 912104, 975135, 916939, 975135, 921774, 975135, 940635, 975135, 945003, 975135, 949604, 975135, 954439, 975135, 959274, 979794, 979794],
[979794, 899000, 979660, 903001, 979427, 907136, 979194, 911504, 979136, 916105, 979136, 920940, 979136, 940501, 979136, 944636, 979136, 949004, 979136, 953605, 979136, 958440, 983695, 983695],
[983695, 899000, 983795, 903001, 983661, 907002, 983428, 911137, 983195, 915505, 983137, 920106, 983137, 940501, 983137, 944502, 983137, 948637, 983137, 953005, 983137, 957606, 987363, 987363],
[987363, 899000, 987696, 903001, 987796, 907002, 987662, 911003, 987429, 915138, 987196, 919506, 987138, 940501, 987138, 944502, 987138, 948503, 987138, 952638, 987138, 957006, 990798, 990798],
[990798, 899000, 991364, 903001, 991697, 907002, 991797, 911003, 991663, 915004, 991430, 919139, 991197, 940501, 991139, 944502, 991139, 948503, 991139, 952504, 991139, 956639, 993999, 993999],
[993999, 899000, 994799, 903001, 995365, 907002, 995698, 911003, 995798, 915004, 995664, 919005, 995431, 940501, 995198, 944502, 995140, 948503, 995140, 952504, 995140, 956505, 996967, 996967],
[996967, 899000, 998000, 903001, 998800, 907002, 999366, 911003, 999699, 915004, 999799, 919005, 999665, 940501, 999432, 944502, 999199, 948503, 999141, 952504, 999141, 956505, 999702, 999702],
[999702, 899000, 1000968, 903001, 1002001, 907002, 1002801, 911003, 1003367, 915004, 1003700, 919005, 1003800, 940501, 1003666, 944502, 1003433, 948503, 1003200, 952504, 1003142, 956505, 1002370, 1002370],
[1002370, 899000, 1003703, 903001, 1004969, 907002, 1006002, 911003, 1006802, 915004, 1007368, 919005, 1007701, 940501, 1007801, 944502, 1007667, 948503, 1007434, 952504, 1007201, 956505, 1005810, 1005038],
[1005038, 899000, 1006371, 903001, 1007704, 907002, 1008970, 911003, 1010003, 915004, 1010803, 919005, 1011369, 940501, 1011702, 944502, 1011802, 948503, 1011668, 952504, 1011435, 956505, 1009869, 1007706],
[1007706, 899000, 1009039, 903001, 1010372, 907002, 1011705, 911003, 1012971, 915004, 1014004, 919005, 1014804, 940501, 1015370, 944502, 1015703, 948503, 1015803, 952504, 1015669, 956505, 1014103, 1010374]]
theorem grid3Check : check schedule3 grid3 = true := by decide
theorem exclude3 {t k x : Nat} (v : Visit schedule3 t k x)
    (h : 1018500 ≤ x) : 27 < t := miss grid3Check v h
def schedule4 : List Nat := [4835, 4835, 4835, 4835, 4835, 4835, 4835, 4835, 4835, 4835, 4601, 4368, 4135, 3901, 3668, 3435, 3201, 2968, 2735, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668]
def grid4 : Rows := [
[899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000],
[899000, 899000, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835],
[903835, 899000, 903835, 903835, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670],
[908670, 899000, 908670, 903835, 908670, 908670, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505],
[913505, 899000, 913505, 903835, 913505, 908670, 913505, 913505, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340],
[918340, 899000, 918340, 903835, 918340, 908670, 918340, 913505, 918340, 918340, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175],
[923175, 899000, 923175, 903835, 923175, 908670, 923175, 913505, 923175, 918340, 923175, 923175, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010],
[928010, 899000, 928010, 903835, 928010, 908670, 928010, 913505, 928010, 918340, 928010, 923175, 928010, 928010, 932845, 932845, 932845, 932845, 932845, 932845, 932845, 932845, 932845, 932845],
[932845, 899000, 932845, 903835, 932845, 908670, 932845, 913505, 932845, 918340, 932845, 923175, 932845, 928010, 932845, 932845, 937680, 937680, 937680, 937680, 937680, 937680, 937680, 937680],
[937680, 899000, 937680, 903835, 937680, 908670, 937680, 913505, 937680, 918340, 937680, 923175, 937680, 928010, 937680, 932845, 937680, 937680, 942515, 942515, 942515, 942515, 942515, 942515],
[942515, 899000, 942515, 903835, 942515, 908670, 942515, 913505, 942515, 918340, 942515, 923175, 942515, 941335, 942515, 941335, 942515, 941335, 942515, 942515, 947350, 947350, 947350, 947350],
[947350, 899000, 947116, 903601, 947116, 908436, 947116, 913271, 947116, 918106, 947116, 922941, 947116, 941101, 947116, 945936, 947116, 945936, 947116, 945936, 947116, 947116, 951951, 951951],
[951951, 899000, 951718, 903368, 951484, 907969, 951484, 912804, 951484, 917639, 951484, 922474, 951484, 940868, 951484, 945469, 951484, 950304, 951484, 950304, 951484, 950304, 956319, 956319],
[956319, 899000, 956086, 903135, 955853, 907503, 955619, 912104, 955619, 916939, 955619, 921774, 955619, 940635, 955619, 945003, 955619, 949604, 955619, 954439, 955619, 954439, 960454, 960454],
[960454, 899000, 960320, 903001, 960087, 907136, 959854, 911504, 959620, 916105, 959620, 920940, 959620, 940501, 959620, 944636, 959620, 949004, 959620, 953605, 959620, 958440, 964355, 964355],
[964355, 899000, 964455, 903001, 964321, 907002, 964088, 911137, 963855, 915505, 963621, 920106, 963621, 940501, 963621, 944502, 963621, 948637, 963621, 953005, 963621, 957606, 968023, 968023],
[968023, 899000, 968356, 903001, 968456, 907002, 968322, 911003, 968089, 915138, 967856, 919506, 967622, 940501, 967622, 944502, 967622, 948503, 967622, 952638, 967622, 957006, 971458, 971458],
[971458, 899000, 972024, 903001, 972357, 907002, 972457, 911003, 972323, 915004, 972090, 919139, 971857, 940501, 971623, 944502, 971623, 948503, 971623, 952504, 971623, 956639, 974659, 974659],
[974659, 899000, 975459, 903001, 976025, 907002, 976358, 911003, 976458, 915004, 976324, 919005, 976091, 940501, 975858, 944502, 975624, 948503, 975624, 952504, 975624, 956505, 977627, 977627],
[977627, 899000, 978660, 903001, 979460, 907002, 980026, 911003, 980359, 915004, 980459, 919005, 980325, 940501, 980092, 944502, 979859, 948503, 979625, 952504, 979625, 956505, 980362, 980362],
[980362, 899000, 981628, 903001, 982661, 907002, 983461, 911003, 984027, 915004, 984360, 919005, 984460, 940501, 984326, 944502, 984093, 948503, 983860, 952504, 983626, 956505, 983030, 983030],
[983030, 899000, 984363, 903001, 985629, 907002, 986662, 911003, 987462, 915004, 988028, 919005, 988361, 940501, 988461, 944502, 988327, 948503, 988094, 952504, 987861, 956505, 986294, 985698],
[985698, 899000, 987031, 903001, 988364, 907002, 989630, 911003, 990663, 915004, 991463, 919005, 992029, 940501, 992362, 944502, 992462, 948503, 992328, 952504, 992095, 956505, 990529, 988366],
[988366, 899000, 989699, 903001, 991032, 907002, 992365, 911003, 993631, 915004, 994664, 919005, 995464, 940501, 996030, 944502, 996363, 948503, 996463, 952504, 996329, 956505, 994763, 991034],
[991034, 899000, 992367, 903001, 993700, 907002, 995033, 911003, 996366, 915004, 997632, 919005, 998665, 940501, 999465, 944502, 1000031, 948503, 1000364, 952504, 1000464, 956505, 998997, 993702],
[993702, 899000, 995035, 903001, 996368, 907002, 997701, 911003, 999034, 915004, 1000367, 919005, 1001633, 940501, 1002666, 944502, 1003466, 948503, 1004032, 952504, 1004365, 956505, 1003132, 996370],
[996370, 899000, 997703, 903001, 999036, 907002, 1000369, 911003, 1001702, 915004, 1003035, 919005, 1004368, 940501, 1005634, 944502, 1006667, 948503, 1007467, 952504, 1008033, 956505, 1007033, 999038],
[999038, 899000, 1000371, 903001, 1001704, 907002, 1003037, 911003, 1004370, 915004, 1005703, 919005, 1007036, 940501, 1008369, 944502, 1009635, 948503, 1010668, 952504, 1011468, 956505, 1010701, 1001706],
[1001706, 899000, 1003039, 903001, 1004372, 907002, 1005705, 911003, 1007038, 915004, 1008371, 919005, 1009704, 940501, 1011037, 944502, 1012370, 948503, 1013636, 952504, 1014669, 956505, 1014136, 1004374],
[1004374, 899000, 1005707, 903001, 1007040, 907002, 1008373, 911003, 1009706, 915004, 1011039, 919005, 1012372, 940501, 1013705, 944502, 1015038, 948503, 1016371, 952504, 1017637, 956505, 1017337, 1007042]]
theorem grid4Check : check schedule4 grid4 = true := by decide
theorem exclude4 {t k x : Nat} (v : Visit schedule4 t k x)
    (h : 1018500 ≤ x) : 29 < t := miss grid4Check v h
def schedule5 : List Nat := [4835, 4835, 4835, 4835, 4835, 4835, 4835, 4601, 4368, 4135, 3901, 3668, 3435, 3201, 2968, 2735, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668, 2668]
def grid5 : Rows := [
[899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000, 899000],
[899000, 899000, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835, 903835],
[903835, 899000, 903835, 903835, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670, 908670],
[908670, 899000, 908670, 903835, 908670, 908670, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505, 913505],
[913505, 899000, 913505, 903835, 913505, 908670, 913505, 913505, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340, 918340],
[918340, 899000, 918340, 903835, 918340, 908670, 918340, 913505, 918340, 918340, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175, 923175],
[923175, 899000, 923175, 903835, 923175, 908670, 923175, 913505, 923175, 918340, 923175, 923175, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010, 928010],
[928010, 899000, 928010, 903835, 928010, 908670, 928010, 913505, 928010, 918340, 928010, 923175, 928010, 928010, 932845, 932845, 932845, 932845, 932845, 932845, 932845, 932845, 932845, 932845],
[932845, 899000, 932611, 903601, 932611, 908436, 932611, 913271, 932611, 918106, 932611, 922941, 932611, 927776, 932611, 932611, 937446, 937446, 937446, 937446, 937446, 937446, 937446, 937446],
[937446, 899000, 937213, 903368, 936979, 907969, 936979, 912804, 936979, 917639, 936979, 922474, 936979, 927309, 936979, 932144, 936979, 936979, 941814, 941814, 941814, 941814, 941814, 941814],
[941814, 899000, 941581, 903135, 941348, 907503, 941114, 912104, 941114, 916939, 941114, 921774, 941114, 940635, 941114, 940635, 941114, 940635, 941114, 941114, 945949, 945949, 945949, 945949],
[945949, 899000, 945815, 903001, 945582, 907136, 945349, 911504, 945115, 916105, 945115, 920940, 945115, 940501, 945115, 944636, 945115, 944636, 945115, 944636, 945115, 945115, 949850, 949850],
[949850, 899000, 949950, 903001, 949816, 907002, 949583, 911137, 949350, 915505, 949116, 920106, 949116, 940501, 949116, 944502, 949116, 948637, 949116, 948637, 949116, 948637, 953518, 953518],
[953518, 899000, 953851, 903001, 953951, 907002, 953817, 911003, 953584, 915138, 953351, 919506, 953117, 940501, 953117, 944502, 953117, 948503, 953117, 952638, 953117, 952638, 956953, 956953],
[956953, 899000, 957519, 903001, 957852, 907002, 957952, 911003, 957818, 915004, 957585, 919139, 957352, 940501, 957118, 944502, 957118, 948503, 957118, 952504, 957118, 956639, 960154, 960154],
[960154, 899000, 960954, 903001, 961520, 907002, 961853, 911003, 961953, 915004, 961819, 919005, 961586, 940501, 961353, 944502, 961119, 948503, 961119, 952504, 961119, 956505, 963122, 963122],
[963122, 899000, 964155, 903001, 964955, 907002, 966000, 911003, 966000, 915004, 966000, 919005, 966000, 940501, 966000, 944502, 965354, 948503, 965120, 952504, 965120, 956505, 966000, 966000],
[966000, 899000, 967123, 903001, 968156, 907002, 968956, 911003, 970001, 915004, 970001, 919005, 970001, 940501, 970001, 944502, 970001, 948503, 969355, 952504, 969121, 956505, 968668, 968668],
[968668, 899000, 970001, 903001, 971124, 907002, 972157, 911003, 972957, 915004, 974002, 919005, 974002, 940501, 974002, 944502, 974002, 948503, 974002, 952504, 973356, 956505, 971789, 971336],
[971336, 899000, 972669, 903001, 974002, 907002, 975125, 911003, 976158, 915004, 976958, 919005, 978003, 940501, 978003, 944502, 978003, 948503, 978003, 952504, 978003, 956505, 976024, 974004],
[974004, 899000, 975337, 903001, 976670, 907002, 978003, 911003, 979126, 915004, 980159, 919005, 980959, 940501, 982004, 944502, 982004, 948503, 982004, 952504, 982004, 956505, 980671, 976672],
[976672, 899000, 978005, 903001, 979338, 907002, 980671, 911003, 982004, 915004, 983127, 919005, 984160, 940501, 984960, 944502, 986005, 948503, 986005, 952504, 986005, 956505, 984672, 979340],
[979340, 899000, 980673, 903001, 982006, 907002, 983339, 911003, 984672, 915004, 986005, 919005, 987128, 940501, 988161, 944502, 988961, 948503, 990006, 952504, 990006, 956505, 988673, 982008],
[982008, 899000, 983341, 903001, 984674, 907002, 986007, 911003, 987340, 915004, 988673, 919005, 990006, 940501, 991129, 944502, 992162, 948503, 992962, 952504, 994007, 956505, 992674, 984676],
[984676, 899000, 986009, 903001, 987342, 907002, 988675, 911003, 990008, 915004, 991341, 919005, 992674, 940501, 994007, 944502, 995130, 948503, 996163, 952504, 996963, 956505, 996675, 987344],
[987344, 899000, 988677, 903001, 990010, 907002, 991343, 911003, 992676, 915004, 994009, 919005, 995342, 940501, 996675, 944502, 998008, 948503, 999131, 952504, 1000164, 956505, 999631, 990012],
[990012, 899000, 991345, 903001, 992678, 907002, 994011, 911003, 995344, 915004, 996677, 919005, 998010, 940501, 999343, 944502, 1000676, 948503, 1002009, 952504, 1003132, 956505, 1002832, 992680],
[992680, 899000, 994013, 903001, 995346, 907002, 996679, 911003, 998012, 915004, 999345, 919005, 1000678, 940501, 1002011, 944502, 1003344, 948503, 1004677, 952504, 1006010, 956505, 1005800, 995348],
[995348, 899000, 996681, 903001, 998014, 907002, 999347, 911003, 1000680, 915004, 1002013, 919005, 1003346, 940501, 1004679, 944502, 1006012, 948503, 1007345, 952504, 1008678, 956505, 1008678, 998016],
[998016, 899000, 999349, 903001, 1000682, 907002, 1002015, 911003, 1003348, 915004, 1004681, 919005, 1006014, 940501, 1007347, 944502, 1008680, 948503, 1010013, 952504, 1011346, 956505, 1011346, 1000684],
[1000684, 899000, 1002017, 903001, 1003350, 907002, 1004683, 911003, 1006016, 915004, 1007349, 919005, 1008682, 940501, 1010015, 944502, 1011348, 948503, 1012681, 952504, 1014014, 956505, 1014014, 1003352],
[1003352, 899000, 1004685, 903001, 1006018, 907002, 1007351, 911003, 1008684, 915004, 1010017, 919005, 1011350, 940501, 1012683, 944502, 1014016, 948503, 1015349, 952504, 1016682, 956505, 1016682, 1006020]]
theorem grid5Check : check schedule5 grid5 = true := by decide
theorem exclude5 {t k x : Nat} (v : Visit schedule5 t k x)
    (h : 1018500 ≤ x) : 31 < t := miss grid5Check v h

theorem direct (a b t : Nat) (early : t ≤ 29 → 105 ≤ a)
    (late : t ≥ 30 → a > t+74) (suffix : b ≥ a+40) :
    b ≥ 145 := by
  by_cases h : t ≤ 29
  · have := early h; omega
  · have := late (by omega); omega

theorem alternatives {a b d : Nat} (e : 105+40 ≤ a)
    (r : 89+28-2+40 ≤ b) (z : 148 ≤ d) : 145 ≤ min a (min b d) := by omega

theorem total (a b c d : Nat) (before : a ≥ 627)
    (thisPart : b ≥ 145) (next : c ≥ 854) (tail : d ≥ 882) :
    a+b+c+d ≥ 2508 ∧ (950 ≤ d → 2576 ≤ a+b+c+d) := by omega
~~~~~~

<a id="src-verify-cistern-py"></a>
## verify_cistern.py

[回到本节](README.md)

~~~~~~python
from cverify import *
def totalC(n,t):
    a=priorC();b=a['bill']
    need(n==104 and b['lower']==2497 and b['first5']==627 and b['mid']==854 and
        b['first9']==1615 and b['after9']==[882,950] and [min(q)for q in a['arms']]==b['after9'],'totals')
    need(a['official'][3]==['5','6',134,161,27]and cert('quarry6')['dfa']['proof']['result'][0]+157==854,'bounds')
    w=cert('escapement5')['bill']['five']
    fees=[n+1+40,89+26+40,148,148]
    inc=min(fees)-min(w)
    official=[(j,k,v+(j=='5')*inc,m,h-(j=='5')*inc)for j,k,v,m,h in a['official']]
    amount,upper,gap=[sum(x[i]for x in official)for i in [2,3,4]]
    first6=b['first5']+min(fees);first9=first6+b['mid']
    west=first9+b['after9'][1]
    need(first9+b['after9'][0]==amount and amount<=west<=cert('flintlock')['goal']==2886,'numeric scope')
    need([first6,first9,amount,upper,gap,west]==[772,1626,2508,2887,379,2576],'arithmetic')
    f=ROOT/'fork1/race_resume/result.json';z=read(f)
    need([z[k]for k in ['map','side','slot','paid_game_ticks','native_ticks_100ns']]==
        ['Celeste/1-ForsakenCity','A',14,2887,2887*170000]and
        all(z[k]for k in ['recorded_from_start','valid','completed']),'incumbent')
    bill=dict(b,first6=first6,first9=first9,lower=amount,ms=17*amount,west=west,westMs=17*west,
              gap=gap,fork=[first9+x for x in b['segment']])
    need([p['counts'][1]for p in t]==[4599,102885],'all transfers')
    effect=[min(fees[:k]+w[k:])for k in range(5)]
    return dict(bill=bill,official=official,branches=fees,contrast=effect,prior=b,arms=a['arms'],recorded=sh(f))
def verifyC(write=False,preview=False):
    n=104
    dst=CI/'certificate.json';need(not write or not dst.exists(),'immutable')
    parents=prevC()
    code=tracesC()
    ge=crossingsC(n);motion=numericC()
    static=[statC(k)for k in coldSpecs]
    need([q['days']for q in static]==[108-35,88-35],'cold')
    front=statC(frontSpec,True)
    hot=[dynC(k,r,front)for r,k in ruleList]
    comp=contrastC(front)
    print('intakes',front['total'],[p['counts'][1]for p in hot],sum(p['cost']for p in hot),flush=True)
    tabs=chargeC();pulses=boundsC(n,hot,tabs)
    table=inspectC(tagC,0)
    need(table['values']==[71925,92,480,804,79372,5582,1342,70,82924],'geometry')
    need(comp['tests'][0]['prior']-comp['anchor']['cost']==4124340,'contrast')
    logic=kernelC(n,False)
    need(len(logic)==47 and sum('does not depend on any axioms' in v and 'Check' in v for v in logic)==6,'kernel')
    movie=literalC()
    need([[q[0]for q in v['outputs']] for v in movie['tests']]==[[0,0],[8],[8],[8],[8,0]],'test controls')
    files=sorted(p for p in CI.iterdir()if p!=dst and p.suffix in ('.py','.cc','.lean','.md','.log','.json'))
    notes=sorted(p for p in CT.iterdir()if p.suffix in ('.json','.log') and p.name.startswith(('warmA-','width','pineA-','slitB-','sealB-','film-')))
    data=dict(parents=parents,sources=code,geometry=ge,motion=motion,pressure=table,logic=logic,
        cold=static,front=front,hot=hot,ablation=comp,tables=[{k:v for k,v in x.items()if k!='front'} for x in tabs],
        clocks=pulses,tests=movie['tests'],files={str(p.relative_to(CI).as_posix()):sh(p)for p in files+notes},
        gameAdvanced=False,**totalC(n,hot))
    if not preview:keep(dst,data,write)
    return data
if __name__=='__main__':
    if sys.argv[1:2]==['--replay']:replayC(sys.argv[2:])
    else:
        need(sys.argv[1:]in ([],['--preview'],['--write']),'usage')
        a=verifyC('--write'in sys.argv,'--preview'in sys.argv)
        print(a['bill'],a['contrast'],'preview'if '--preview'in sys.argv else sh(CI/'certificate.json'))
~~~~~~

<a id="src-width-py"></a>
## width.py

[回到本节](README.md)

~~~~~~python
from cengine import *
def identify(review):
    s=boilerC(review)
    return chan.inject(s,'    void put(K key,const Sky &a,unsigned prev){','''    void put(K key,const Sky &a,unsigned prev){
        if(a.u>14400||a.d<-14400){
            static int reach=14400,forced=14400;
            if(a.u>reach||-a.d>forced)cerr<<"day "<<day<<" at "<<X(key)<<" "<<Y(key)
                <<" code "<<phase(key)<<" bounds "<<a.l<<" "<<a.r<<" "<<a.u<<" "<<a.d<<endl;
            reach=max<int>(reach,a.u);forced=max<int>(forced,-a.d);
        }''')
if __name__=='__main__':
    priceC('widthA:intake5:19:20:108',maker=identify)
~~~~~~
