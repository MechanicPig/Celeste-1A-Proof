# wash6b · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Wash.lean](Wash.lean)

- [miss_w.py](#src-miss-w-py)
- [required.py](#src-required-py)
- [seam_wash.py](#src-seam-wash-py)
- [settle_w.py](#src-settle-w-py)
- [Terms.lean](#src-terms-lean)
- [unpack6.py](#src-unpack6-py)
- [verify_wash.py](#src-verify-wash-py)
- [wash6.py](#src-wash6-py)
- [wash_rules.py](#src-wash-rules-py)
- [wash_test.py](#src-wash-test-py)

<a id="src-miss-w-py"></a>
## miss_w.py

[回到本节](README.md)

~~~~~~python
"""Negative test on the producer side of the independently checked offer."""
from wash_rules import *
def missW(build=False):
    data=pool6('M2m67')
    ex=data[0]
    need(ex==(153,12,1306,0,12,5232,152,6,0),'removed one')
    wrong=data[1:]
    q,board=chargeW('M2',wrong,204,67)
    k='brokenMissingOne'
    if build:
        probe(k,q,grid=board,dest=WU,hist=False,seconds=310)
    data=(WU/(k+'.out')).read_text(encoding='ascii').splitlines()
    h=data[-1].split()
    need(h[:2]==['Goal','17']and len(h)>13 and int(h[2])>=213 and
       max(12,int(h[2])-208)==ex[1] and 1408-int(h[3])==ex[2] and int(h[4])==ex[3],'negative did not reject')
    return [ex,data[-1],sh(WU/(k+'.out'))]
if __name__=='__main__':print(missW('new'in sys.argv))
~~~~~~

<a id="src-required-py"></a>
## required.py

[回到本节](README.md)

~~~~~~python
from settle_w import *
def ready(tag):
    items=[]
    for lab in tag.split('-'):
        k,m=uid(lab);f=entryfile(k,204,m);end=182-timedU(k,204,m)[0]
        need(f.is_file(),'no completed proposal '+lab)
        q=f.read_text(encoding='ascii').splitlines()
        need(q and q[-1]=='excluded '+str(end)and
             [int(v.split()[0])for v in q if v[:1].isdigit()]==list(range(1,end+1)),'incomplete '+lab)
        items.append((lab,len(proposals(k,204,204,m))))
    return items
if __name__=='__main__':
    for wd in sys.argv[1:]:
        k,*args=wd.split('_')
        print('supplied',ready(k),flush=True)
        previewW(k,*map(int,args))
~~~~~~

<a id="src-seam-wash-py"></a>
## seam_wash.py

[回到本节](README.md)

~~~~~~python
"""Supply prices on the real compressed frontier rather than a product of extrema.
Instrumented output for proposals; calculate actual covers in a separate pass.
Origin of B grid = (2112,-1408); of C grid = (2320,-1472).
"""
from wash6 import *
import functools,re,struct
bridge=WU/'seams'
def timedU(k,cut=204,mode=3):
    # B heat offsets: real ages since last direct >= 6, 8, 10, 12.
    # For a return from G>=1264 we also include all earlier lower pockets.
    if k.startswith('S'):
        i=int(k[1:])
        tup=(fees6[i],i)
        base=arm6(i,5000)
        return tup[0],Scheme('U',cut-22-tup[0],mode,base.source)
    if k.startswith('A'):
        v=int(k[1:])
        return 150,cover6(cut-172,mode,1,v,290,290,0,10)
    if k.startswith('J'):
        # No cap on X; a single clock from T=140 through 147.
        # At age r the upper bound on a new lift over the entire run
        # of this synthetic clock is day 7 after day 140 (r>=6).
        xhigh=int(k[1:])
        n=cut-162
        v=5000
        f=cover6(n,mode,2,v,290,290,7,14).source
        # Rows include day 140 primary or last P, through day 147+.
        rows=[(1,1243,1247,116),(2,1248,1249,116),(3,1250,1254,116),
            (4,1255,1258,116),(5,1259,1263,116),(6,1228,1268,xhigh),
            (7,1269,1273,xhigh),(8,1274,1275,xhigh)]
        return 140,Scheme('Tide',n,mode,time_seeds(f,rows))
    if k.startswith('G'):
        # Postpone the sign reversal cuts for four updates after LAST activation.
        # No ceiling on stored horizontal motion. X is a position only.
        old,scheme=timedU('J'+k[1:],cut,mode)
        v=scheme.source.replace('day>=1','day>11')
        return old,Scheme('Late',scheme.ticks,mode,v)
    if k.startswith('M'):
        # Seller with deterministic four-read allowance.
        old,z=timedU('S'+k[1:],cut,mode)
        return old,Scheme('Loose',z.ticks,mode,z.source.replace('day>=1','day>4'))
    if k.startswith('F'):
        idx=int(k[1:3]);lim=int(k[3:])
        T,low,high,rem={10:(145,1228,1273,2),11:(147,1228,1275,0)}[idx]
        xmax=116+3*(7+(lim+60)//60)
        z=pointer_bound(cut-22-T,67,low,high,lim,xmax,rem)
        return T,Scheme('Fly',z.ticks,mode,z.source.replace('day>=1','day>4'))
    if k.startswith('Y'):
        idx=int(k[1]);lim=int(k[2:])
        T=fees6[idx]; n=cut-22-T
        v=margin_member(idx,n,mode,lim)
        return T,Scheme('HotUpper',n,mode,v.source.replace('day>=1','day>4'))
    if k.startswith('D'):
        idx=int(k[1]);T=fees6[idx];n=cut-22-T
        z=hot_set(idx,n,mode)
        return T,Scheme('WarmLower',n,mode,z.source.replace('day>=1','day>4'))
    raise KeyError(k)
def time_seeds(f,rows):
    # Synthetic waiting vertex; every entry is dispatched as a bank step.
    p=f.index('constexpr char entryType=')
    body=f[f.index('        for(int c:{0,1}){',p):f.index('#ifndef PROFILE')].strip()
    need(body.endswith('}\n    }\n}\n}\n}'),'seed finish:'+body[-55:])
    base=body[:-len('\n}\n}\n}')]
    base=re.sub(r'src->put\(address\(x,y,(\w),(\w),0\),\w,0\);',r'bank(x,y,\1,\2);',base)
    need(base.count('bank(')==12 and 'src->put' not in base,'bank')
    arr=','.join('{%d,%d,%d,%d}'%t for t in rows)
    launch='''constexpr char entryType='J';
void launch(){
    Sky a{};a.either();src->put(address(6,160,N,a,0),a,0);
}
void purchase(){
    constexpr int terms[][4]={'''+arr+'''};
    for(auto &p:terms)if(p[0]==day){
        for(int x=100;x<=p[3];x++)for(int y=1408-p[2];y<=1408-p[1];y++){
            blank=false;if(rock(x,y))continue;
            '''+base+'''
        }
    }
}
'''
    s=between(f,'constexpr char entryType=','#ifndef PROFILE',launch)
    return waitseed(s,max(x[0]for x in rows),'purchase')
def waitseed(s,n,fn):
    s=chan.inject(s,'void bank(int x,int y,int q,Sky b){',f'''void {fn}();
void bank(int x,int y,int q,Sky b){{
    if(x==6){{
        if(day<{n})firstTab.put(address(6,160,N,b,1),b,parent);
        {fn}();return;
    }}''')
    s=chan.inject(s,'void horizontal(int x,int y,int q,Sky a){','''void horizontal(int x,int y,int q,Sky a){
    if(x==6){lastTab.put(address(x,y,q,a,2),a,parent);return;}''')
    return chan.inject(s,'void vertical(int x,int f,int q,Sky a){','''void vertical(int x,int f,int q,Sky a){
    if(x==6){dst->put(address(x,f,q,a,0),a,parent);return;}''')
wirecode=r'''
// Incoming prices are absolute dates T+local. Only a proposal uses the printer.
struct StampW {
    int date,x,g,q,age,speed,up,stow,hang;
};
inline unsigned windex(int x,int g,int q,int age){
    req(x>=12&&x<=122&&g>=1296&&g<=1378&&q>=0&&q<=L&&age>=0&&age<=12,"form");
    return (((x-12)*83+g-1296)*10+q)*13+age;
}
const int nW=111*83*10*13;
struct NodeW {int speed,up,stow,hang;};
vector<StampW> listW[205];
NodeW wpool[nW];
inline int padded(int v){return min(HI,(abs(v)+XS-1)/XS*XS+XS);}
inline StampW resW(int d,int x,int y,int q,const Sky&a){
    int vx=padded(max({0,int(a.r),int(a.l)})),u=min(290,max(0,(int(a.u)+YS-1)/YS+1));
    int w=padded(max(int(a.wr[0]),int(a.wl[0])));
    int span=max({int(a.jump),int(a.high),int(a.half),int(a.kick&127)});
    return StampW{d,max(12,x-208),1408-y,q,dash(q)?a.clk:12,vx,u,w,span};
}
inline void admitW(StampW t){
    unsigned k=windex(t.x,t.g,t.q,t.age);
    NodeW &u=wpool[k];
    if(u.speed==0)listW[t.date].push_back(t);
    u.speed=max(u.speed,t.speed);u.up=max(u.up,t.up);
    u.stow=max(u.stow,t.stow);u.hang=max(u.hang,t.hang);
}
void printW(int d){
    for(auto t:listW[d]){
        NodeW &u=wpool[windex(t.x,t.g,t.q,t.age)];
        cout<<"p "<<d<<" "<<t.x<<" "<<t.g<<" "<<t.q<<" "<<t.age<<" "<<u.speed<<" "<<u.up<<" "<<u.stow<<" "<<u.hang<<"\n";
        u={};
    }
}
'''
def offer(k,cut=204,mode=3):
    T,z=timedU(k,cut,mode)
    # req is a fail, no dropping an unpriced edge.
    s=chan.inject(z.source,'void early(int x,int y,int q,Sky a){',wirecode+f'''void early(int x,int y,int q,Sky a){{
    req(x>=213&&x<330,"overflow on proposal");
    admitW(resW(day+{T},x,y,q,a));return;''')
    s=chan.inject(s,'        drive();',f'        drive();printW(day+{T});')
    s=chan.inject(s,'if(dst->z.empty()&&!recordArcs)break;','')
    return Scheme('Offer',z.ticks,mode,s)
def statsW(txt):
    rec=[list(map(int,row.split()[1:]))for row in txt.splitlines()if row.startswith('p ')]
    print(len(rec),min(rec),max(t[5]for t in rec),max(t[1]for t in rec),max(t[-1]for t in rec))
def entryfile(k,cut=204,mode=3):return WU/('atlas'+k+'_'+str(cut)+'_'+str(mode)+'.out')
def sell(k,cut=204,mode=3):
    z=offer(k,cut,mode)
    results=probe(entryfile(k,cut,mode).stem,z,grid=sillmap,dest=WU,hist=False,seconds=510)
    need(results.splitlines()[-1]=='excluded '+str(z.ticks),'overrun?')
    statsW(results)
if __name__=='__main__':
    for word in sys.argv[1:]:
        k,*args=word.split('_')
        sell(k,*map(int,args))
~~~~~~

<a id="src-settle-w-py"></a>
## settle_w.py

[回到本节](README.md)

~~~~~~python
"""Check each offered frontier, then check full rest on the union."""
from unpack6 import *
def uid(k):
    a,_,b=k.partition('m')
    return a,int(b or 3)
def washmodel(key,p=204,m=3,style=1,tariff_source=204):
    mode=None
    if key.startswith('bill-'):
        words=key[5:]
        rows=pool6(words,p)
        q,g=futureW(rows,p,m,style)
    else:
        label,mode=uid(key)
        rows=pool6(key,p)
        q,g=chargeW(label,rows,p,mode)
    stamp='wash'+key if mode else 'flow'+key+f'-{m}-{style}'
    stamp+=f'-{p}'
    return stamp,rows,q,g
def payw(key,p=204,m=3,style=1,mode='both',san=False):
    tag,rr,q,g=washmodel(key,p,m,style)
    print(tag,len(rr),rr[:1],flush=True)
    stream_cut(bridge,tag,q,g,mode,san)
if __name__=='__main__':
    mode='both';san=False
    for w in sys.argv[1:]:
        if w in ('both','read','make','check'):mode=w;continue
        if w=='san':san=True;continue
        k,*args=w.split('_')
        payw(k,*map(int,args),mode=mode,san=san)
~~~~~~

<a id="src-terms-lean"></a>
## Terms.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Wash
structure Mark where
  day : Int
  x : Int
  g : Int
  phase : Int
  age : Int
  vx : Int
  vy : Int
  wr : Int
  keep : Int

def Included (s t : Mark) : Prop :=
  s.day = t.day ∧ s.x = t.x ∧ s.g = t.g ∧ s.phase = t.phase ∧ s.age = t.age ∧
  s.vx ≤ t.vx ∧ s.vy ≤ t.vy ∧ s.wr ≤ t.wr ∧ s.keep ≤ t.keep

theorem compose (s t u : Mark) (a : Included s t) (b : Included t u) : Included s u := by
  unfold Included at *
  obtain ⟨l, m, r, q, c, v, y, w, k⟩ := a
  obtain ⟨L, M, R, Q, C, V, Y, W, K⟩ := b
  exact ⟨l.trans L, m.trans M, r.trans R, q.trans Q, c.trans C,
    Int.le_trans v V, Int.le_trans y Y, Int.le_trans w W, Int.le_trans k K⟩

theorem payer (arrivals : Mark → Prop) (physical : Mark → Int → Prop)
    (u : Mark) (later tail : Int) (time : u.day ≤ later)
    (actual : physical u tail) (last : 21 ≤ tail)
    (checked : u.day ≤ 182 → ∃ t : Mark, arrivals t ∧ Included u t)
    (post : ∀ t v : Mark, arrivals t → Included v t → physical v tail → 204 ≤ t.day + tail) :
    204 ≤ later + tail := by
  by_cases cut : u.day ≤ 182
  · obtain ⟨t, a, b⟩ := checked cut
    have q := post t u a b actual
    have d := b.1
    omega
  · omega

theorem residual (entry e tFirst i j liftLen : Int) (old : e ≤ 4)
    (bound : entry ≤ 147) (minDay : 153 ≤ tFirst)
    (live : i + j ≤ e + liftLen) :
    entry + i - tFirst + j ≤ liftLen := by omega

theorem day (d i v : Int) (a : d ≤ 182) (h : d ≥ 153)
    (b : 1 ≤ i) (c : d + i ≤ 203) (clock : v = d - 153 + i) :
    1 ≤ d - 153 + 1 ∧ d - 153 + 1 ≤ 30 ∧ 1 ≤ v ∧ v ≤ 50 := by omega

theorem charges (T t m n : Int) (a : 1 ≤ m) (b : m + 12 ≤ n)
    (c : n ≤ t) (resumable : t ≤ T) (life : T ≤ 14) : 1 ≤ m ∧ m ≤ 2 := by omega

theorem third (a b c t : Int) (begin : 0 < a) (space1 : a+12 ≤ b)
    (space2 : b+12 ≤ c) (last : c ≤ t) (life : t ≤ 17) : False := by omega

theorem buyTwo (old x y : Int) (o : old ≤ 171)
    (mx : x ≤ (old + 206)*1201) (my : y ≤ (x + 206000)*1201) :
    y < 800000000 := by omega

theorem crossing (u : Int) (top : 1000000*u ≤ 1201*(250*1201+206000)) : u < 650 := by omega

theorem latest (g : Int) (pressure : g ≤ 1158000 + 32000 + 10*5000) :
    g < 1243000 := by omega

theorem ptr (g : Int) (p : g ≤ 1153000 + 2001 + 12*5000 + 7*3000) :
    g < 1243000 := by omega

theorem lateRight (x k : Int) (a : 10 ≤ k) (b : x ≤ 2228 + (13-k)*(11+5+2)) :
    x ≤ 2282 := by omega

theorem burnt (height : Int)
    (h : height ≤ 1215000 + 4*4001 + 3*5000 + 4769 + 4302) :
    height < 1255994 := by omega

theorem firstAfterDash (request now : Int) (first : request ≥ 1)
    (resumed : request + 12 ≤ now) : now ≥ 13 := by omega

theorem oldX (speed : Int) (s : speed*1000000 ≤ 1201*1201*(325+206)) :
    speed < 780 := by omega

theorem join (x y : Int) (front : 738+157+654 ≤ x) (tail : 802 ≤ y) :
    2351 ≤ x+y := by omega
~~~~~~

<a id="src-unpack6-py"></a>
## unpack6.py

[回到本节](README.md)

~~~~~~python
from seam_wash import *
WMODE=3
def proposals(k,limit=204,fromcut=204,mode=WMODE):
    fil=entryfile(k,fromcut,mode)
    contents=fil.read_text(encoding='ascii').splitlines()
    need(contents[-1]=='excluded '+str(fromcut-22-timedU(k)[0]),'incomplete prices')
    ans=[]
    for ln in contents:
        if not ln.startswith('p '):continue
        e=tuple(map(int,ln.split()[1:]))
        if e[0]+21<limit:ans.append(e)
    return ans
def pool6(words,limit=204):
    t={}
    for k in words.split('-'):
        a,_,b=k.partition('m')
        for h in proposals(a,limit,mode=int(b) if b else WMODE):
            key,v=h[:5],h[5:]
            t[key]=tuple(map(max,t[key],v)) if key in t else v
    return sorted(k+v for k,v in t.items())
def can6c(rows,init,deadline):
    n=0;old=None
    for r in rows:
        d,x,g,q,m,V,u,R,A=r
        n+=1
        need(init<d<=deadline-22 and 12<=x<=121 and 1296<=g<=1378 and
            0<=q<=9 and (0<=m<=10 if q>=2 else m==12) and
            0<=V<=30000 and 0<=R<=30000 and 0<=u<=290 and 0<=A<=14 and
            (not old or old<r[:5]),'bound '+str(r))
        old=r[:5]
    need(n>0,'empty')
    return n
def grid6w(base,rows):
    tx=str(len(rows))+'\n'+''.join(' '.join(map(str,x))+'\n' for x in rows)
    return lambda tag=None: base(tag).strip()+'\n'+tx
def codes6w(s,knows=False):
    core=wirecode[:wirecode.index('inline void admitW')]
    send=r'''
void readW(ifstream &f){
    int got;req(bool(f>>got)&&got>0,"no dates");
    for(int i=0;i<got;i++){
        StampW a;
        req(bool(f>>a.date>>a.x>>a.g>>a.q>>a.age>>a.speed>>a.up>>a.stow>>a.hang),"missing row");
        req(a.date>=1&&a.date<204,"offer day");
        listW[a.date].push_back(a);
    }
    string spare;req(!(f>>spare),"extra coverage data");
}
'''
    if knows:
        send+=r'''
int wdate=-1;
bool quotedW(StampW a){
    if(wdate!=a.date){
        if(wdate>=0)for(auto b:listW[wdate])wpool[windex(b.x,b.g,b.q,b.age)]={};
        for(auto b:listW[a.date]){
            NodeW &u=wpool[windex(b.x,b.g,b.q,b.age)];
            req(u.speed==0,"repeated stamp");u={b.speed,b.up,b.stow,b.hang};
        }
        wdate=a.date;
    }
    auto b=wpool[windex(a.x,a.g,a.q,a.age)];
    return a.speed>0&&a.speed<=b.speed&&a.up<=b.up&&a.stow<=b.stow&&a.hang<=b.hang;
}
'''
    return su.overlay(s,[('void make_board(ifstream &f){',core+send+'void make_board(ifstream &f){'),
            ('    for(bool b:{false,true})for(int y=0;y<=H;y++)','    readW(f);\n    for(bool b:{false,true})for(int y=0;y<=H;y++)')])
def chargeW(k,rows,tariff=204,mode=WMODE):
    T,b=timedU(k,tariff,mode)
    s=codes6w(b.source,True)
    s=chan.inject(s,'void early(int x,int y,int q,Sky a){',f'''void early(int x,int y,int q,Sky a){{
    if(x>=213&&x<330&&quotedW(resW({T}+day,x,y,q,a)))return;''')
    return Scheme('CheckPoint',b.ticks,mode,s),grid6w(sillmap,rows)
def futureW(rows,tariff=204,mode=3,style=1):
    # Entry <=147, remaining <=4 give conservative expiration 151; all tickets strictly later.
    start=rows[0][0]
    can6c(rows,151,tariff)
    day0=start if style!=9 else 148
    n=tariff-day0-1
    code=port6a(n,555,1350,mode,1).source
    code=between(code,'constexpr char entryType=', '#ifndef PROFILE', '''constexpr char entryType='Z';
void launch(){
    Sky a{};a.either();
    src->put(address(6,160,N,a,0),a,0);
}
void injectW(){
    int d=day+'''+str(day0-1)+r''';
    for(const StampW &p:listW[d]){
        blank=false;
        int x=p.x,y=1472-p.g,q=p.q;
        req(!rock(x,y),"squeezed offer");
        Sky a{};
        a.either();a.charged=1;a.zeroX();a.zeroY();
        a.fresh(p.speed);
        for(int i=0;i<4;i++)a.wr[i]=a.wl[i]=p.stow;
        a.refund=12;a.attack=a.extra=a.i2=18;a.hop=1;
        a.jump=a.half=11;a.high=14;
        a.clk=p.age;
        a.d=240*YS;a.u=p.up*YS;
        if(q==F||q==R||q==L||q==T)a.vy(0);
        if(q==U){a.u=min(240*YS,int(a.u));a.d=0;}
        if(q==D||q==S)a.u=0;
        if(q==B){a.u=min(170*YS,int(a.u));a.d=0;}
        a.mark=q==S;
        bank(x,y,q,a);
        if(!dash(q)){a.mark=1;bank(x,y,q,a);}
    }
}
''')
    code=codes6w(waitseed(code,rows[-1][0]-day0+1,'injectW'))
    if style==2:code=chan.inject(code,'a.jump=a.half=11;a.high=14;','a.jump=a.half=min(p.hang,11);a.high=p.hang;')
    return Scheme('GateBill',n,mode,code),grid6w(harbor_grid,rows)
def previewW(label,p=204,m=3,style=1):
    rows=pool6(label,p)
    a,g=futureW(rows,p,m,style)
    print('window',label,len(rows),rows[:1],rows[-1:],flush=True)
    trial=f'head{label}_{p}_{m}_{style}'
    probe(trial,a,grid=g,dest=WU,hist=False,seconds=510)
if __name__=='__main__':
    for wd in sys.argv[1:]:
        k,*args=wd.split('_');previewW(k,*map(int,args))
~~~~~~

<a id="src-verify-wash-py"></a>
## verify_wash.py

[回到本节](README.md)

~~~~~~python
"""Coverage repair for Chicane. No write by default. --arcs uses one top or sale label."""
from miss_w import *
import argparse
washTerms='M2m67-D6m67-D7m67-Y8800m67-Y9800m67-F10650m67-F11650m67-A780m67'
washLast='bill-'+washTerms
parent6='9d9152fc14d239e02b41461220940a60eb449de050cc7cbfa98a19560e22156e'
def under6():
    need(sh(CN6/'certificate.json')==parent6,'chicane')
    # Check the original computation, then select only the premises still used.
    verify6()
    a=cert('chicane6c')
    remain=['top','spawn','coldA','coldB','coldbay3','fade0','hand0','still','paid','old']
    anchored={k:a['layers']['rows'][k]['checked']['checks'][0]for k in remain}
    need(a['offers']['prices']['0']==dict(sources=['still'],offers=63,fee=150,cold=True),'cool A')
    need(len(a['offers']['slots']['paid'])==35 and min(x[0]for x in a['offers']['slots']['old'])==155,'price origin')
    need([a['bill']['lower'],a['bill']['west'],a['bill']['gap'],a['upper_guard']]==[2351,2433,536,2502],'invoice')
    return dict(stamp=parent6,charged=anchored,rules=a['dfa']['proof']['stats'],bill=a['bill'])
def auditW():
    files=sorted(WU.glob('*.py'))+[WU/'Wash.lean',WU/'Terms.lean']
    tags=washTerms.split('-')
    stats=ready(washTerms)
    packs={};wr={};n=0;maps={}
    rows=pool6(washTerms)
    need(len(rows)==202078 and rows[0][0]==153 and rows[-1][0]==182,'ledger')
    can6c(rows,151,204)
    output={h[:5]:h[5:]for h in rows}
    need(len(output)==len(rows),'prices distinct')
    counts=[]
    for i,k in enumerate([*tags,washLast]):
        z,offers,s,f=washmodel(k,204,67,2)
        if i<len(tags):
            name,m=uid(k)
            files.append(entryfile(name,204,m))
            T=[136,140,143,140,143,145,147,150][i]
            cold=[0,4,4,4,4,2,0,0][i]
            need(len(offers)==stats[i][1]and s.ticks==182-T and s.mode==67,'supply parameters')
            can6c(offers,151,204)
            # Each earlier stamp is covered at precisely the same day, position and mode.
            for t in offers:
                val=output[t[:5]]
                need(all(x<=y for x,y in zip(t[5:],val,strict=True)),'dropped ticket')
            need(T+cold<=151 and 'day<='+str(cold)+'?heat:0;'in s.source,'legacy')
            need('day>4'in s.source if i!=7 else 'day>=1'in s.source,'delay')
            wr[k]=[T,cold,s.ticks,min(h[0]for h in offers),max(h[1]for h in offers),max(h[2]for h in offers),max(h[5]for h in offers)]
        else:
            need(offers==rows and s.ticks==50 and s.mode==67,'clock')
            need('day+152;'in s.source and 'p.hang' in s.source and 'issue'not in s.source,'offset')
        a=verified(bridge,z,s)
        c=a['checked']['checks']
        need(c[0]==c[1]>0 and c[2]==0 and a['entry']['data']['first']==0,'no post')
        counts.append(c[0]);n+=c[0];packs[k]=a;maps[k]=hashlib.sha256(f(s.tag).encode()).hexdigest()
    need(0<n and len(packs)==9 and sum(t for _,t in stats)==sum(len(pool6(tag))for tag in tags),'correspondence')
    return dict(files={x.name:sh(x)for x in files},rates=wr,seam=len(rows),inputs=stats,
        tables=packs,maps=maps,total=n,edges=counts)
def diagnosticsW():
    bad={'J212_204_3_1':35,'M8m67_204_3_2':47,'Y8800m67-Y9800m67_204_3_2':49,'A1100m67_204_3_2':32,
         'M2m67-M8m67-M9m67-F10650m67-F11650m67_204_3_1':39}
    for k,d in bad.items():
        f=WU/('head'+k+'.out')
        need(f.read_text(encoding='ascii').splitlines()[-1].startswith(f'Goal {d} '),'control '+k)
    return dict(missing=missW(False),positive=bad)
def proofW(write=False):
    path=WU/'certificate.json'
    need(not(write and path.exists()),'sealed')
    parent=under6()
    pressure=balanceW()
    velocity=speed6()
    evidence=auditW()
    neg=diagnosticsW()
    ln=chan.panes.proofs(write,WU,'Terms.lean','Wash')
    data=dict(parent=parent,figures=pressure,slope=velocity,pressure=evidence,challenge=neg,
        lean=ln,gameAdvanced=False,bill=parent['bill'])
    keep(path,json.loads(json.dumps(data)),write)
    print('Wash',data['bill'],evidence['seam'],evidence['total'],sum(parent['charged'].values()),len(ln),sh(path))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    p.add_argument('--sanitize',action='store_true')
    p.add_argument('--arcs')
    t=p.parse_args()
    if t.arcs:
        names=washTerms.split('-')+[washLast]
        k=washLast if t.arcs=='flow'else t.arcs+'m67'
        need(k in names and not t.write,'table name')
        payw(k,204,67,2,'read',t.sanitize)
    else:proofW(t.write)
~~~~~~

<a id="src-wash6-py"></a>
## wash6.py

[回到本节](README.md)

~~~~~~python
"""Try to remove the need to combine old horizontal lift with a high vertical lease.
New names only. Successful prices require separate scalar checks."""
from pathlib import Path
import sys
sys.setrecursionlimit(max(9000,sys.getrecursionlimit()))
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'chicane6c'))
from verify_chicane import *
WU=Path(__file__).resolve().parent
def arm6(k,lim=5000,X=212):
    T=fees6[k];n=182-T
    if k in (2,4,5):return margin_member(k,n,67,lim)
    a,b,end,rest={8:(1243,1254,116,4),9:(1243,1263,116,4),10:(1228,1273,X,2),11:(1228,1275,X,0)}[k]
    return pointer_bound(n,67,a,b,lim,end,rest)
def save6(k,lim=5000,X=212):
    name=f'test{k}_{lim}_{X}'
    z=arm6(k,lim,X)
    q=Scheme('test',z.ticks,z.mode,storecurve(z.source))
    need(not (WU/(name+'.out')).exists(),name)
    s=probe(name,q,grid=sillmap,dest=WU,hist=False,seconds=510)
    rows=[list(map(int,line.split()[1:])) for line in s.splitlines()if line.startswith('v ')]
    print(name, 'first',rows[:1],'max',max((x[1]for x in rows),default=-1),'earliest g>=1350',next((x for x in rows if x[4]>=1350),None),flush=True)
if __name__=='__main__':
    for k in sys.argv[1:]:save6(*map(int,k.split('_')))
~~~~~~

<a id="src-wash-rules-py"></a>
## wash_rules.py

[回到本节](README.md)

~~~~~~python
"""Explicit inequalities for the repaired high, regular and attached cases."""
from required import *
from fractions import Fraction as R
import struct,math,subprocess
dtw=R(4473933,268435456)
def f32w(x):return struct.unpack('f',struct.pack('f',x))[0]
def speed6():
    # The same .NET argument list as Gateway, but compute lifted velocity, not displacement.
    fp=P/'gateway/zipaudit.ps1'
    a=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(fp)],text=True,capture_output=True,check=True,timeout=24).stdout)
    rails={}
    for speed in (2,.5):
        w=[r for r in a if r['s']==speed]
        v=0; fast=[];steps=[]
        for i,r in enumerate(w):
            z=R(r['a']); need(r['t']==v and R(f32w(f32w(math.pi/2)*v))==z,'phase')
            terms=[(-1)**k*z**(2*k)/math.factorial(2*k)for k in range(10)]
            m=sum(terms[:9]);h=R(r['e']);eps=R(1,2**18)
            need(1-m-eps<=h<=1-m-terms[9]+eps,'cos')
            if i:
                vel=(64*abs(h-R(w[i-1]['e']))+R(1,32))/dtw
                fast.append(math.ceil(vel))
                steps.append(math.ceil(64*abs(h-R(w[i-1]['e']))+R(1,32)))
            if i<len(w)-1:need(v<1,'unique')
            v=min(1.,f32w(v+f32w(speed*f32w(dtw))))
        need(w[0]['t']==0 and w[-1]['t']==1 and len(w)==(31 if speed==2 else 121),'range')
        need(max(fast)<=205 and max(steps)<=4,'x price')
        rails[str(speed)]=[max(fast),max(steps),fast]
    src=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    dur=[.06,.1,.16,.2,.25,.3]
    ages=[]
    for t in dur:
        v=f32w(t);n=0
        while v>0:v=f32w(v-float(dtw));n+=1
        ages.append(n)
    need(ages==[4,6,10,12,15,18],'clocks')
    need(src.count('Speed += LiftBoost;')>=8 and src.count('return StartDash();')>=2 and
          'forceMoveXTimer = 0.2f;' in src,'calls')
    return dict(motion=rails,ages=ages,script=sh(fp),uses=src.count('Speed += LiftBoost;'))
def balanceW():
    # Envelope P and B. +1 in jump and impulse bounds is in excess
    # of the binary32 arithmetic loss; these are outward rational rates.
    m=R(1201,1000)
    E=206  # includes 1 extra unit
    before1=max(E,170);one=m*(before1+E)
    # Two F0 if and only if enough time for the second: not making a necessity claim.
    x2=m*(m*(171+E)+E)
    need(x2<800 and one<500 and m*(250*m+E)<650,'charges')
    need(2*12>17 and 14-12==2,'limits')
    # If the second F0 is later than 14 do not assume the variable lease still works.
    # No subsequent 2nd F0 can cancel into a strong free velocity without a new assignment.
    upperA=[5000]*5
    for i in range(5):
        age=13+i
        amp=min(291,291-14*max(0,age-14))
        upperA[i]=max(4001,min(5000,(2000*amp+59)//60-4000+2))
    # A charged variable jump that can act after the *next* read spent <=11 incl. assignment.
    demand=1255994
    need(1215000+4*4001+sum(upperA)<demand,'old prior WB + dash does not reach')
    need(1215000+8*5000<demand and 13+5>17,'F0 placement')
    need(m*(325+41*5)<650 and m*m*(325+41*2)<650,'remainder charges')
    # A has no renewed horizontal supply; even pay 1 H from a first F0 if it *were* available.
    need(m*m*(325+E)<780,'loose A')
    # Last active X grant, no-vertical-purchase segment, end of the old H follow.
    need(1158+32+10*5<1243 and 1153000+2001+12*5000+7*3000<1243000,'H clock')
    # H actor may not simply project his old hop velocity through the gap.
    need(2196+3+4*2<2212,'gap')
    # A carrier above 1264 cannot include any retained H jump since the old purchase.
    outstanding=[1208000+2001+5*5000+7*4001,1215000+12*4001,1158000+12*5000+32000]
    need(max(outstanding)<1264000 and 1215000+9*5000<1264000,'overcome')
    W=math.ceil(650*dtw)
    need(W==11 and 2228+3*(W+5+2)==2282,'range')
    # First and second contact ages, meter extension to 24, no transfer resetting the meter.
    p=bill_gate6();late=ear=0
    for d,t,u,b,a,bE,c,s in p['arms']:
        need(t+a>=150 and a>=17 and bE>=13,'ages')
        if d<=18:need(b>=13 and t+b>=136,'early');ear+=1
        else:need(b>=6 and t+b>=140,'late');late+=1
    need((ear,late)==(10,11),'all ages')
    for date,h in p['hop']:
        need(date>=140 and (date>=143 or h<=1254)and (date>=145 or h<=1263)and
             (date>=147 or h<=1273),'pointer prices')
    need(1215+5*11<1274 and 1215+7*5<1255,'extra age')
    return dict(newX=[str(one),str(x2)],climb=outstanding,oldLease=upperA,
        positions=[2228,2282],oldGrid=p['hop'])
def chphase():
    refs=cert('chicane6c')
    return refs['parents']['wafer8']
if __name__=='__main__':print(speed6()['ages'],balanceW())
~~~~~~

<a id="src-wash-test-py"></a>
## wash_test.py

[回到本节](README.md)

~~~~~~python
from wash6 import *
import itertools
def specs(a):
    # one record per observed upper in the producer's diagnostic. This source is not a proof.
    fields=tuple([int(u)for u in a.split('_')]+[5000,212][a.count('_'):])
    return fields
def packet(a,dist=8,rise=0,price=204,same=False):
    out=[]
    for k in a.split('-'):
        idx,lim,x=specs(k)
        f=WU/f'test{idx}_{lim}_{x}.out'
        rows=f.read_text(encoding='ascii').splitlines()
        need(rows[-1]=='excluded '+str(182-fees6[idx]),'bad final '+rows[-1][:72])
        for ln in rows:
            if not ln.startswith('v '):continue
            d,r,l,x,y,u=map(int,ln.split()[1:])
            if d+fees6[idx]>=price-21:continue
            lo=1296+min(8,(y-1296)//10)*10
            v=min(5000,pes((max(r,l)+5)//6+1,dist))
            out.append((fees6[idx]+d,lo,y+rise,max(12,x-208),v))
    return shrink(out)
def preview(a,mode=3,price=204,hot=1):
    rows=packet(a,price=price)
    print(a,len(rows),min(rows),max(rows),flush=True)
    n=f'launch{a}_{mode}_{price}_{hot}'
    need(not (WU/(n+'.out')).exists(),n)
    z=issue6c(rows,price,mode,hot)
    t=probe(n,z,grid=harbor_grid,dest=WU,hist=False,seconds=505)
    print(t[t.rfind('Goal'):][:155],flush=True)
if __name__=='__main__':
    for k in sys.argv[1:]:a,*more=k.split(':');preview(a,*map(int,more))
~~~~~~
