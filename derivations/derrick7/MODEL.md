# derrick7 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Derrick.lean](Derrick.lean)

- [dbase.py](#src-dbase-py)
- [dbeam.py](#src-dbeam-py)
- [dbill.py](#src-dbill-py)
- [dclock.py](#src-dclock-py)
- [dcrown.py](#src-dcrown-py)
- [dfail.py](#src-dfail-py)
- [dfield.py](#src-dfield-py)
- [dgravity.py](#src-dgravity-py)
- [dkey.py](#src-dkey-py)
- [dlatch.py](#src-dlatch-py)
- [dledger.py](#src-dledger-py)
- [dphase.py](#src-dphase-py)
- [drail.py](#src-drail-py)
- [drecord.py](#src-drecord-py)
- [drose.py](#src-drose-py)
- [dscope.py](#src-dscope-py)
- [dstatic.py](#src-dstatic-py)
- [dturn.py](#src-dturn-py)
- [Ledger.lean](#src-ledger-lean)
- [verify_derrick.py](#src-verify-derrick-py)

<a id="src-dbase-py"></a>
## dbase.py

[回到本节](README.md)

~~~~~~python
from pathlib import Path
import sys,inspect
DD=Path(__file__).resolve().parent
sys.path.insert(0,str(DD.parent/'needle12a'))
from nbase import *
DD=Path(__file__).resolve().parent
from nrecord import qm
import arbill
from vault_slope import slopeV
sys.path.insert(0,str(DD.parent/'chute7'))
import bottom7 as bo, wrist7 as wr
import pulley as pul
from fractions import Fraction as Fr
DT=DD/'trial';DC=DD/'checks'
nst=__import__('nbase')
def stepD(k,make):
    f=FunctionType(testN.__code__,dict(testN.__globals__,TC=DT),testN.__name__,testN.__defaults__)
    return f(k,make)
def oldD():
    r=ND/'certificate.json'
    need(sh(r)=='0ac452fe1402632100e72f210e2c877212843ebedd82fc5435acd672e9f9428d','ND')
    return read(r)
~~~~~~

<a id="src-dbeam-py"></a>
## dbeam.py

[回到本节](README.md)

~~~~~~python
"""Tight partition in early horizontal windows; u and credits are still upper endpoints."""
import dbase
from dcrown import *
def aimD(s,n):
    z=''
    if n&1:
        z+=r'''    if(y>=160&&day<=22){
        int sep=min(127,max(0,int(a.r)+17)/18);
        key|=(K(sep&15)<<34)|(K(sep>>4)<<54);
    }
'''
    if n&2:
        z+=r'''    if(y<160&&y>93)key|=K(min(15,max(0,int(a.r)+65)/66))<<42;
'''
    if n&4:
        z+=r'''    key|=K(a.ay<1800)<<47;
'''
    if n&8:
        z+=r'''    if(y>159&&x<=122)key|=K(a.ax<1800)<<56;
    else if(y<160&&x>=162)key|=K(a.ax<1800)<<46;
'''
    if n&16:
        z+=r'''    if(y<160&&y>=84){
        int v=a.ay;int sep=(v>=900)+(v>=1800)+(v>=2700);
        key|=K(sep)<<34;
    }
'''
    if n&32:
        z+=r'''    if(y>=143&&day<=30)key|=K(a.hop>0)<<37;
'''
    if n&64:
        z+=r'''    if(y>=156&&day<=23)key|=K(a.refund>1)<<56;
'''
    return chan.inject(s,'    if(day<=6)key',z+'    if(day<=6)key')
def beamD(v):
    z,b=v.split('~!')
    n,m,s,g,l=crownD(z)
    return n,m,aimD(s,int(b)),g,l
if __name__=='__main__':
    for k in sys.argv[1:]:stepD(k,beamD)
~~~~~~

<a id="src-dbill-py"></a>
## dbill.py

[回到本节](README.md)

~~~~~~python
"""Six independent prefix statements, plus the counterfactual scope of each one."""
from dscope import *
import itertools
prefixD=[('@ 7 8',90),('@ 6b 6c 7 8',90),('@ 7z s0',700),('@ 7z 8z 8zb',65),
         ('@ 6b 6c 7z 8z 8zb',65),('@ 7z 6c 7 8',90)]
def tariffD():
    b,_=arbill.ffare.graphF()
    r=arbill.ffare.proposeF(arbill.payAR,arbill.turnsAR)
    def parts(mask,e=90,w=65):
        return r+[(tuple(t.split()),'derrick'+str(i),{90:e,65:w,700:700}[x])
                  for i,(t,x)in enumerate(prefixD) if mask>>i&1]
    clean=lambda z:json.loads(json.dumps(z))
    need(clean(b.duel(r)['proof'])==cert('arbor6')['monitor']['dfa']['proof'],'unmodified dfa')
    a=b.duel(parts(63));v=a['proof']
    need(list(b.check_turn(v))==v['stats']==[85,435,2,98] and v['term']==[[56,4],[80,-1]] and
        v['result']==[743]*3,'reprice')
    full=[b.sweep(b.build(parts(k)))[b.START]for k in range(64)]
    costs=[c for c,_ in full]
    lose=[costs[63^1<<i]for i in range(6)]
    need(costs[0]==735 and costs[-1]==743 and lose==[735,735,735,736,742,738],'margins')
    need(all(costs[i]<=costs[i|1<<j] for i in range(64)for j in range(6)),'monotone')
    # Sensitivity only. *Not* evidence for any extended tariff.
    changes=[[i,j,b.sweep(b.build(parts(63,i,j)))[b.START][0]]
             for i,j in itertools.product(range(90,97),range(65,70))]
    return dict(dfa=a,prefix=prefixD,ablation=full,drop=lose,bottlenecks=b.menu(b.build(parts(63))),whatIf=changes)
def totalD(table):
    root=oldD()
    b=root['bill'];q=root['official'];v=table['dfa']['proof']['result'][0]
    need(b['firstK']==936 and b['K9']==735 and b['first9']==1671 and
         min(root['arms'][0])==926 and min(root['arms'][1])==968 and
         b['segment']==[203,163] and b['toK']==160 and b['fork']==[1874,1834],'bridge')
    first=b['firstK']+v;lo=first+926;west=first+968
    f=dict(b,K9=v,mid=v+b['toK'],first9=first,fork=[first+i for i in b['segment']],
        lower=lo,west=west,ms=lo*17,westMs=west*17,gap=2887-lo)
    need(q[4]==['7','9',356,399,43],'from 7')
    rows=[[i,j,u+(v-735)*(i=='7'),w,z-(v-735)*(i=='7')]for i,j,u,w,z in q]
    need([sum(row[j]for row in rows)for j in (2,3,4)]==[2605,2887,282] and
         [first,lo,west]==[1679,2605,2647] and all(row[4]>=0 for row in rows),'total')
    actual=ROOT/'fork1/race_resume/result.json';a=read(actual)
    need(root['recorded']==sh(actual)and all(a[x]for x in ('completed','valid','recorded_from_start'))
         and [a[x]for x in ('map','side','slot','native_ticks_100ns','paid_game_ticks')]==
         ['Celeste/1-ForsakenCity','A',14,490790000,2887],'official')
    return dict(bill=f,prior=b,arms=root['arms'],official=rows,recorded=sh(actual),gameAdvanced=False)
if __name__=='__main__':
    s=tariffD();print(s['drop'],s['bottlenecks'][:2]);print(totalD(s)['bill'])
~~~~~~

<a id="src-dclock-py"></a>
## dclock.py

[回到本节](README.md)

~~~~~~python
"""Upper slab not paid by a mere approach. A purchaser must have
made the side/top sensor live, not merely crossed its Y coordinate."""
import dbase
from dkey import *
def listenD(z):
    k,hold,rate,clock,*v=z.split('.')
    n0=int(hold);off=26 if k=='N' else 0
    n,m,s,g,l=secondD(f'{k}.2.67.89.{rate}~{clock}')
    c=chan.inject
    # setting sensor in Bank is after a possible pointer move, when slide is evaluated
    s=c(s,'    if(b.refund){','    if(q==N&&b.d>=0&&(t.can1[0]||t.can1[1]))b.kick|=128;\n    if(b.refund){')
    s=c(s,'    if(h<demand[date])return;',r'''    if(((x==204||x==228)&&h>=1550&&h<=1591&&(q==C||a.kick>=128))
       || (x>204&&x<228&&h==1592))early(x,y,q,a);
    a.kick&=127;
    key=address(x,y,q,a,0);
    if(h<demand[date])return;''')
    need(37<=n0<=52,'cold')
    return n0-off,m,s,g,None
def cableD(z):
    y,df=z.split('_');typ,j=map(int,y.split('-'))
    plan,b=df.split('~');k,ctl,mode,n,law=plan.split('.')
    n,mode,ctl,law=map(int,(n,mode,ctl,law));load=26 if k=='N'else 0
    need(n<=92 and 53<=j<=67,'budget')
    _,m,s,_,_=plainD(f'{k}.{n-load}.{law}.{mode}.{n}.0.0')
    s=od.between(s,'    bool on=', '    if(h<demand[date])return;','')
    s=chan.inject(s,'    a.kick=0;\n    if(!permitted','    if(!permitted')
    s=movingD(pointerD(buildD(s,38,j),ctl),ctl,load)
    s=chan.inject(s,'&&now>=53&&now<=73','&&now>='+str(j)+'&&now<=73')
    s=tuneD(s,int(b))
    if typ&1:
        s=chan.inject(s,'    int ride=(a.kick&&now>=38)?3:0;',f'    int ride=(a.kick&&now>=38&&(now<={max(j+1,64)}||now>={j}))?3:0;')
    return n-load,m,s,gridD(),None
if __name__=='__main__':
    for k in sys.argv[1:]:stepD(k,cableD if '_' in k else listenD)
~~~~~~

<a id="src-dcrown-py"></a>
## dcrown.py

[回到本节](README.md)

~~~~~~python
"""After the crossing between 6c and 7, inventory is full but history is not free."""
import dbase
from dclock import *
def rootD(s,k,b):
    c=chan.inject
    if k=='A'and b&1:
        s=c(s,'for(int t:{0,1}){','for(int t:{0}){')
        s=c(s,'a.attack=a.extra=a.i2=18;a.hop=1;a.refund=12;',
            'a.attack=17;')
    if b&2:
        s=c(s,'    if(day<=6)key','    if(day<=19)key|=K(a.jump)<<49;\n    if(day<=6)key')
    if b&4:
        s=c(s,'    if(day<=6)key','    if(y>=150)key|=K(a.leg+2*a.i1)<<34;\n    if(day<=6)key')
    if b&8:
        s=c(s,'    if(day<=6)key','    if(y<=172)key|=K((a.d>=0&&a.u>0))<<47;\n    if(day<=6)key')
    return s
def crownD(v):
    z,w=v.split('+')
    n,m,s,g,l=cableD(z)
    k=z.split('_')[1][0]
    return n,m,rootD(s,k,int(w)),g,l
if __name__=='__main__':
    for k in sys.argv[1:]:stepD(k,crownD)
~~~~~~

<a id="src-dfail-py"></a>
## dfail.py

[回到本节](README.md)

~~~~~~python
"""No witness reuse. Each failure must be a solver terminal, not a timeout or mismatch."""
from drecord import *
import gzip,struct,time,subprocess,re,tempfile
def breakD(id,act):
    f=DC/(id+'.negative.json')
    owner={'westLoan':'shutter','attack':'pivotA','chip':'pivotW'}[id]
    n,m,s,g,tag,prior=specD(owner)
    report=dict(owner=owner,n=n,prior=prior,tweak=id)
    mask=None
    if id=='westLoan':
        q='a.wr[i]=(inlet&&x>=90)?HI:0;'
        need(s.count(q)==1,'scope')
        s=s.replace(q,'a.wr[i]=inlet?HI:0;')
        need(s==specD('pivotW')[2],'same phase')
    elif id=='attack':
        need('a.attack=17;'in s,'root')
        s=qm.redH(crownD(crossD[owner][:-1]+'0')[2])
        need('a.attack=a.extra=a.i2=18;a.hop=1;a.refund=12;'in s,'revoke')
    else:
        old=gzip.decompress((DC/(owner+'.gz')).read_bytes())
        rows=list(qm.pagesH(old))
        a,i,j=rows[-2]
        need(len(rows)==n and rows[0]==(68,0,276) and a==51 and j+4==len(old)and not rows[-1][0],'tail')
        mask=old[:i]+struct.pack('<I',a-1)+old[i+8:]
        need(len(mask)+4==len(old)and len(list(qm.pagesH(mask)))==len(rows),'single')
        report.update(mutation=[qm.digestH(old),qm.digestH(mask),struct.unpack_from('<I',old,i+4)[0]])
    raw=gzip.decompress((DC/(prior+'.gz')).read_bytes())
    report.update(code=qm.digestH(s.encode()),grid=qm.digestH(g.encode()),seed=qm.digestH(raw))
    if act=='read':code,msg=read(f)['outcome']
    else:
        with tempfile.TemporaryDirectory(dir=DT)as folder:
            d=Path(folder);(d/'grid').write_bytes(g.encode());(d/'seed').write_bytes(raw)
            if mask:(d/'mask').write_bytes(mask)
            ex=chan.hall.compile(d,s)
            try:wsl(ex,d/'grid',str(n),str(m),'0',d/'mask'if mask else '-',d/'seed',timeout=452)
            except subprocess.CalledProcessError as x:
                msg=x.stderr.strip();code=x.returncode
                if code!=5 or not re.fullmatch('failed clearance [0-9]+ [01] [0-9]+',msg):
                    (DT/('negative-'+str(time.time_ns())+'.log')).write_text(str(x)+'\n'+str(x.stderr)+'\n'+str(x.stdout),encoding='utf8')
                    raise
                print(id,code,msg,flush=True)
            else:raise ValueError('missing expected alarm '+id)
    need(code==5 and re.fullmatch('failed clearance [0-9]+ '+str(int(bool(mask)))+' [0-9]+',msg),'failure kind')
    report.update(outcome=[code,msg])
    qm.keep(f,report,act=='mark'and not f.exists())
    return report
if __name__=='__main__':
    for k in sys.argv[2:]:breakD(k,sys.argv[1])
~~~~~~

<a id="src-dfield-py"></a>
## dfield.py

[回到本节](README.md)

~~~~~~python
"""Use exact rectangles but allow mutually incompatible choices of offset
between decision, horizontal and vertical phases. v0. See static ignition."""
import dbase
from dstatic import *
def maxD(t):
    # Number of days since a possible first downward displacement,
    # with 1 for the day of that displacement. The first three steps
    # are 0,0,1 (integer); a wait can never put the stone farther.
    if t<=0:return 0
    return math.floor(sum(min(j*500*.016667,160)*.016667 for j in range(1,t+3))+.502)
def gridD():
    _,r,A,F=atlas()
    return '0\n'+'\n'.join(''.join('1'if(i,j)in F else'0'for i in range(311,373))
                 for j in range(-214,-175))+'\n'
def buildD(s,lower=38,upper=53,lastU=73):
    c=chan.inject
    lowN=maxD(52-lower);highN=maxD(lastU-upper+1)
    prep=lowN+highN+1
    phases=[(0,0) if d<lower or d>lastU else (0,maxD(d-lower+1)) if d<=51 else
                (lowN,maxD(d-upper+1)) for d in range(100)]
    nums=lambda a:','.join(map(str,a))
    header=r'''constexpr int MaxLow=LOWNUM,MaxHigh=HINUM,Levels=GRIDS;
int lowShift=0,highShift=0,sel=0;
int feeShift=LOAD;
struct Span{int n=0;int record[Levels];};
Span diff[3][H+4],base;
int now=0;
void config(int v){
    sel=v;lowShift=0;highShift=0;
    if(v>MaxLow)highShift=v-MaxLow;
    else lowShift=v;
}
// An offset representative is selected before each phase.
// There is AT MOST one stone relevant and not in the 0-only regime.
inline const Span &choose(int ph,int x,int y){
    return (ph!=1&&(x<158||x>242))?base:diff[ph][y];
}
void calendar(){
    static constexpr int which[]={WHICH},costs[]={DROPS};
    now=day+feeShift;req(now>=1&&now<100,"date");
    int lower=which[now]==0,Z=lower?176:96,B=lower?24:32;
    base.n=1;base.record[0]=0;
    for(int v=0;v<=2;v++){
        int above=(v==1?5:9),below=(v==1?5:(v==2?10:16));
        for(int y=0;y<H+4;y++){
            Span &k=diff[v][y];k.n=1;k.record[0]=0;
            int left=y-above,right=y+below;
            // A change from z-1 to z can change coverage only at
            // the entry/exit rows of either hitbox or an active tooth.
            for(int a=1;a<=costs[now];a++){
                int u=Z+a;
                if((left<=u&&u<=right+1)||(left<=u+B+11&&u+B+5<=right+1)||
                      (v==2&&left<=u+B+18&&u<=right+1))
                    k.record[k.n++]=a+which[now];
            }
            req(k.n<=Levels,"change");
        }
    }
}
'''
    for a,v in [('LOWNUM',lowN),('HINUM',highN),('GRIDS',prep),('WHICH',nums(p[0]for p in phases)),('DROPS',nums(p[1]for p in phases))]:
        header=header.replace(a,str(v))
    s=c(s,'Meta rooms[2]',header+'Meta rooms[Levels]')
    s=c(s,'return rooms[blank]','return rooms[sel]')
    s=c(s,'    int h0=h?11:6;',r'''    int h0=h?11:6;
    if(x>172&&x<212&&y>176+lowShift&&y<200+lowShift+h0)return true;
    if(x>204&&x<228&&y>96+highShift&&y<128+highShift+h0)return true;''')
    s=c(s,'for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){\n        blank=b;',r'''for(int e=0;e<Levels;e++){
      config(e);
      for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){''')
    a=s.index('void print(K id')
    s=s[:a]+'    config(0);\n}\n'+s[a:]
    return s
def pointerD(s,flags):
    c=chan.inject
    # all dormant spring functions remain dead; kick is now solely the
    # interval of downward pointer influence, not a variable jump source
    s=c(s,'jump=half=high=0;kick&=128;','jump=half=high=0;')
    s=c(s,'if(kick&127)kick--;','')
    s=c(s,'        if((s.kick&127)<9)s.kick&=128;','')
    s=c(s,'for(int n:{105*YS,160*YS,3150,120*YS})','for(int n:{105*YS,160*YS,3150})')
    s=c(s,'b.kick=q==N&&b.d>=0&&(t.can1[0]||t.can1[1])?128:0;','')
    s=c(s,'s.reverse(100*XS);s.hop=1;',r'''s.reverse(100*XS);s.hop=1;
    if(x==172||x==212||x==204||x==228)s.kick=12;''')
    if flags&1:s=c(s,'    if(day<=6)key','    key|=K(bool(a.kick))<<61;\n    if(day<=6)key')
    if flags&2:
        s=c(s,'    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}',r'''    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    // Apply only with an intersection known under both legal postures.
    int height=a.i1?6:11;
    if(x>201&&x<212&&y>106+highShift&&y<120+highShift+height){
        if(a.l<=0)return;
        a.r=cl(a.r,0);
    }
    if(x>204&&x<215&&y>186+lowShift&&y<200+lowShift+height){
        if(a.r<=0)return;
        a.l=cl(a.l,0);
    }
    if(x>172&&x<212&&y>202+lowShift&&y<203+lowShift+height){
        if(a.d<=0)return;
        a.u=cl(a.u,0);
    }''')
    # The controller ground observation precedes the pointer, not a
    # second, uncharged contact chosen from a shifted phase.
    s=c(s,'void bank(int x,int y,int q,Sky b){','bool beforeFloor;\nvoid bank(int x,int y,int q,Sky b){')
    s=c(s,'            if(!t.floor||a.d<0||t.poison)continue;', '            if(!beforeFloor||a.d<0)continue;')
    s=c(s,'            if(t.floor&&a.u<=0)continue;', '            if(beforeFloor&&a.u<=0)continue;')
    return s
def movingD(s,flags,load):
    c=chan.inject
    s=c(s,'int feeShift=LOAD;',f'int feeShift={load};')
    s=c(s,'void drive(){',r'''void step0(int x,int y,int q,Sky a){
    auto &options=choose(0,x,y);
    int direct=0;
    if(x>=172&&x<=212&&now>=38&&now<52&&y>=176)direct=3;
    if(x>=204&&x<=228&&now>=53&&now<=73&&y>=96)direct=3;
    int ride=(a.kick&&now>=38)?3:0;
    a.kick=dec(a.kick);
    for(int k=0;k<options.n;k++){
        config(options.record[k]);
        for(int i=y;i<=y+direct&&i<=247;i++){
            if(rock(x,i))continue;
            beforeFloor=at(x,i).floor;
            for(int j=i;j<=i+ride&&j<=247;j++){
                if(rock(x,j))continue;
                Sky b=a;
                if(rock(x,i,1)||rock(x,j,1))b.leg=0;
                if(!b.leg&&!b.i1)continue;
                if(ride&&at(x,j).floor)b.freeY();
                bank(x,j,q,b);
            }
        }
    }
}
void stepH(int x,int y,int q,Sky a){
    auto &options=choose(1,x,y);
    for(int k=0;k<options.n;k++){
        config(options.record[k]);horizontal(x,y,q,a);
    }
}
void stepV(int x,int y,int q,Sky a){
    auto &options=choose(2,x,y);
    for(int k=0;k<options.n;k++){
        config(options.record[k]);vertical(x,y,q,a);
    }
}
void drive(){
    calendar();''')
    for a,b in [('inlet=k>>63;bank(X','inlet=k>>63;step0(X'),('inlet=k>>63;\n        horizontal(X','inlet=k>>63;stepH(X'),('inlet=k>>63;\n        vertical(X','inlet=k>>63;stepV(X')]:
        s=c(s,a,b)
    return s
def fieldD(z):
    k,ctl,mode,n,law=z.split('.')
    n,mode,ctl,law=map(int,(n,mode,ctl,law));load=26 if k=='N'else 0
    assert n<=92
    _,m,s,_,_=plainD(f'{k}.{n-load}.{law}.{mode}.{n}.0.0')
    s=od.between(s,'    bool on=', '    if(h<demand[date])return;','')
    s=chan.inject(s,'    a.kick=0;\n    if(!permitted','    if(!permitted')
    s=movingD(pointerD(buildD(s),ctl),ctl,load)
    return n-load,m,s,gridD(),None
if __name__=='__main__':
    for a in sys.argv[1:]:stepD(a,fieldD)
~~~~~~

<a id="src-dgravity-py"></a>
## dgravity.py

[回到本节](README.md)

~~~~~~python
"""Bracket the approach to a top before the first empty-to-full recovery."""
import dbase
from dcrown import *
def massD(s,profile):
    # use rounded bins, not equality of reals. 7.5 for apex; ±3.
    ink=r'''    if(day>=19&&y<199){
        int v=min(63,max(0,int(a.u)+221)/450),h=min(63,max(0,-int(a.d)+222)/450);
        key|=K(v&15)<<34;
        key|=K(v>>4)<<55;
        key|=K(h&3)<<57;
        key|=K((h>>2)&1)<<47;
        if(y<160)key|=K(h>>3)<<42;
    }
'''
    if profile&1:
        ink+=r'''    if(y<160)key|=K(a.ay<1800)<<45;'''
    if profile&2:
        ink+=r'''    if(y<160)key|=K(a.by<1800)<<46;'''
    if profile&4:
        ink+=r'''    if(y>=160&&day<=18)key|=K(min(int(a.ay)/225,15))<<34;'''
    if profile&8:
        ink+=r'''    if(y>=160&&day<=18)key|=K(min(int(a.ax)/901,3))<<55;'''
    if profile&16:
        ink+=r'''    if(day>=40&&y<145)key|=K(a.r>=300)<<46;'''
    return chan.inject(s,'    if(day<=6)key',ink+'\n    if(day<=6)key')
def pullD(z):
    w,b=z.split('!')
    n,m,s,g,l=crownD(w)
    s=massD(s,int(b))
    return n,m,s,g,l
if __name__=='__main__':
    for k in sys.argv[1:]:stepD(k,pullD)
~~~~~~

<a id="src-dkey-py"></a>
## dkey.py

[回到本节](README.md)

~~~~~~python
"""A selective partition at the lower plates and at the charge recovery.
Stage flags take the ordinary y-cone unchanged."""
import dbase
from dfield import *
def tuneD(s,b):
    c=chan.inject
    if b&1:s=arvars.gracePin(s)
    ink=''
    if b&2:ink+='    key|=K(a.jump)<<49;\n'
    if b&4:ink+='    key|=K((a.half>0)+2*(a.i1>0)+4*(a.leg>0))<<34;\n'
    if b&8:ink+='    if(y>=160)key|=K(a.r>0?min(31,(a.r+65)/66):0)<<42;\n'
    if b&16:ink+='    key|=K(a.attack>0)<<48;\n'
    if b&32:ink+='    key|=K(a.refund>0)<<53;\n'
    if b&64:ink+='    if(y<=177)key|=K(a.clk)<<43;\n'
    if b&128:ink+='    key|=K(a.d>=0&&a.u>0)<<47;\n'
    if b&256:ink+='    key|=K(a.ay<1800)<<55;\n'
    if b&512:ink+='    if(y<160)key|=K(min(15,max(0,int(a.l))/90))<<42;\n'
    return c(s,'    if(day<=6)key',ink+'    if(day<=6)key')
def secondD(z):
    v,b=z.split('~')
    n,m,s,g,l=fieldD(v)
    return n,m,tuneD(s,int(b)),g,l
if __name__=='__main__':
    for k in sys.argv[1:]:stepD(k,secondD)
~~~~~~

<a id="src-dlatch-py"></a>
## dlatch.py

[回到本节](README.md)

~~~~~~python
"""Price the gap between the two ledges rather than assuming an arbitrary second grab."""
import dbase
from dturn import *
def keyL(s,b):
    ink=r'''    if(day<=14){
        int v=min(31,max(a.r,a.wr[0])>0?max(a.r,a.wr[0])/60:0);
        key|=K(v)<<34;
    }
'''
    if b&1:ink+=r'''    if(day<=14)key|=K(min(7,int(a.ax)/451))<<39;
'''
    if b&2:ink+=r'''    if(day<=14)key|=K((a.wr[1]>0)+(a.wr[2]>0)+(a.wr[3]>0))<<57;
'''
    if b&4:ink+=r'''    if(day<=14)key|=K(a.ay>=1800)<<47;
'''
    if b&8:ink+=r'''    if(day<=14)key|=K(a.hop>0)<<54;
'''
    return chan.inject(s,'    if(day<=6)key',ink+'    if(day<=6)key')
def latchD(z):
    b,t=map(int,z.split('.'))
    n,m,s,g,l=sweepD('0-60_W.2.67.89.79~59+0!0')
    s=keyL(s,b)
    s=od.between(s,'    if(x>=172&&x<=212)census(0,h);','    (void)v;',r'''    if(q==N){
        census(0,x);
        if(h>=1477)census(1,x);
        if(h>=1483)census(2,x);
        census(3,h);
        if(h>=1477)census(4,a.r);
        if(h>=1477)census(5,a.wr[0]);
        if(x>=113)census(6,h);
        if(x>=113&&h<1488)census(7,h);
        if(x>=113&&h<1488)census(8,max<int>(a.r,a.wr[0]));
        if(x>=113&&h<1488)census(9,a.jump);
    }
    if(x>=113&&h<1488)early(x,y,q,a);
''')
    return t,m,s,g,l
if __name__=='__main__':
    for k in sys.argv[1:]:stepD(k,latchD)

def maxL(z):
    b,t,k=map(int,z.split('.'))
    n,m,s,g,l=latchD(f'{b}.{t}')
    c=chan.inject
    s=c(s,'if(x>=113&&h<1488)early(x,y,q,a);',f'if(x>=113&&h<1488&&a.r>={k}&&q==N)early(x,y,q,a);')
    s=c(s,'vector<vector<uint64_t>> story;',r'''vector<vector<uint64_t>> story;vector<vector<Sky>> ssky;''')
    s=c(s,'    story.push_back(move(h));',r'''    story.push_back(move(h));ssky.emplace_back();ssky.back().reserve(src->z.size());for(auto &z:src->z)ssky.back().push_back(z.a);''')
    s=c(s,'        j=i>>32;',r'''        cout<<"p "<<k<<" ";print(i,ssky[k][j]);cout<<" "<<int(ssky[k][j].refund)<<" "<<int(ssky[k][j].hop)<<" "<<ssky[k][j].wr[3]<<endl;
        j=i>>32;''')
    return n,m,s,g,l
~~~~~~

<a id="src-dledger-py"></a>
## dledger.py

[回到本节](README.md)

~~~~~~python
from dbill import *
def sealD(form,rows,write=False):
    hdr=(DD.parent/'arbor6'/'Stem.lean').read_text(encoding='utf8')
    s=hdr[:hdr.index('-- An exact merit')].replace('namespace Arbor','namespace Derrick')
    a=form['dfa']['proof']
    s+="""
-- One committed sign on the final pre-transition hit.
theorem shutter {x y n : Nat} (east : 2612 ≤ x)
    (bound : x ≤ y+n) (cap : n ≤ 10) : 2512+90 ≤ y := by omega
theorem age {a h t : Nat} (dir : 1 ≤ a) (age0 : h+a ≤ 18)
    (payer : a+t ≤ 17) : h ≤ 17 ∧ t ≤ 16 := by omega

-- If a motion has not been charged, its moving configuration need not exist.
theorem clock {s l t : Nat} (ignite : l < s) (motion : s+15 ≤ t) :
    l+16 ≤ t := by omega
theorem lower {t : Nat} (h : 1527 ≤ t) :
    1688-t+3+4+5 < 176 := by omega
theorem upper {t : Nat} (h : 1602 ≤ t) :
    1688-t+3+5 < 96 ∧ 1688-t+3+4 < 96 := by omega
theorem retain {n : Nat} (h : n ≤ 12) : n-1 ≤ 11 := by omega
theorem provision {w h v : Nat} (d : w ≤ 1725) (k : h ≤ w+6) (i : v ≤ 6) :
    h+v*5 ≤ 1774 ∧ h+v*5 < 1790 := by omega
abbrev Term := Nat × Nat × Nat × Nat
"""
    s+='def wheel : List Term := ['+',\\n'.replace('\\n','\n').join(str(tuple(u))for u in rows['tail'])+']\n'
    s+="""
def mechanical (v : Term) : Bool :=
  let day := v.1
  let d := v.2.1
  let u := v.2.2.1
  let w := v.2.2.2
  decide (u = 1774+2*d+5*(day-7)+(day-16) ∧ u < 1850 ∧
          w=u+5+(if u<1837 then 0 else 1) ∧ w < 1856)
theorem safe : wheel.all mechanical = true := by decide +kernel
theorem repayment {day d u w : Nat} (h : (day,d,u,w) ∈ wheel) (h' : 1856 ≤ w) :
    False := by
  have e := List.all_eq_true.mp safe _ h
  simp only [mechanical,decide_eq_true_eq] at e
  exact Nat.not_lt.mpr h' e.2.2.2
theorem onward {p n : Nat} (start : 47 ≤ p)
    (covered : n < 18 → ∃ i d u w : Nat, (i,d,u,w) ∈ wheel ∧ 1856 ≤ w) :
    65 ≤ p+n := by
  by_cases q : n < 18
  · obtain ⟨_,_,_,_,h,b⟩ := covered q
    exact (repayment h b).elim
  · omega
theorem restart {n : Nat} (start : 40 ≤ n) : 65 ≤ 26+n := by omega

"""
    src=(DD.parent/'ramp8'/'Rules.lean').read_text(encoding='utf8')
    s+=src[src.index('abbrev Edge :='):]+'\n'
    s+='def arrival : List Nat := '+str(a['pay'])+'\n'
    s+='def toll (i : Nat) : Nat := arrival.getD i 0\n'
    s+='def routes : List Edge := [\n  '+',\n  '.join(str(tuple(x))for x in a['edges'])+']\n'
    s+="""
theorem valid : Prices toll routes = true := by decide +kernel
theorem exits {v t : Nat} (h : Travel routes v t) (q : v=56 ∨ v=80) : 743 ≤ t := by
  have a := paid toll (by rfl) valid h
  rcases q with rfl|rfl <;> exact a
theorem total {v t a b : Nat} (h : Travel routes v t)
    (q : v=56 ∨ v=80) (start : 936 ≤ a) (back : 926 ≤ b) :
    2605 ≤ a+t+b := by
  have := exits h q
  omega
theorem west {v t a b : Nat} (h : Travel routes v t)
    (q : v=56 ∨ v=80) (start : 936 ≤ a) (back : 968 ≤ b) :
    2647 ≤ a+t+b := by
  have := exits h q
  omega
theorem units : 2605*17=44285 ∧ 2647*17=44999 ∧ 2887-2605=282 := by decide
"""
    path=DD/'Ledger.lean'
    if write:path.write_bytes(s.encode())
    need(path.read_bytes()==s.encode(),'ledger')
    return chan.panes.proofs(write,DD,'Ledger.lean','Derrick')
if __name__=='__main__':print(len(sealD(tariffD(),returnD(slotsD()),'write'in sys.argv)))
~~~~~~

<a id="src-dphase-py"></a>
## dphase.py

[回到本节](README.md)

~~~~~~python
"""Cross-check the calendar compression without replaying a route. For every
unmerged row, check simultaneous predicates at all relevant foot ordinates."""
from dscope import *
import functools
@functools.lru_cache(None)
def predicatesD(hi,v,y,ph):
    z,t=(96,32)if hi else (176,24)
    z+=v;t+=z
    a,b=[(-9,16),(-5,5),(-9,10)][ph]
    # Integer feet at z+1 .. t+h-1. A clipped empty interval has a
    # single code regardless of whether the rectangle lies above or below.
    def clip(lo,up):
        l=max(lo,a+y);u=min(up,b+y)
        return (l,u)if l<=u else None
    buckets=[clip(z+1,t+h-1)for h in (6,11)]
    if ph==2:
        if hi:buckets+=[clip(z+11,z+23+h)for h in (6,11)]
        else:buckets+=[clip(z+11,t+h-1)for h in (6,11)]+[clip(t+3,t+2+h)for h in (6,11)]
    return tuple(buckets)
def lineD(hi,v,y,ph):
    z,t=(96,32)if hi else (176,24)
    a,b=[(-9,16),(-5,5),(-9,10)][ph]
    r=y+b+1;l=y+a;u=z+v
    return (l<=u<=r or l<=u+t+11 and u+t+5<=r or ph==2 and l<=u+t+18 and u<=r)
def shapesD():
    count=keep=0
    for hi,h in [(False,14),(True,21)]:
        for y in range(256):
            for ph in range(3):
                prev=None
                for v in range(maxD(h)+1):
                    p=predicatesD(hi,v,y,ph)
                    if v==0 or lineD(hi,v,y,ph):
                        prev=p;keep+=1
                    need(prev==p,'missed '+str([hi,v,y,ph,prev,p]))
                    count+=1
    return [keep,count]
def phaseD():
    a=shapesD()
    # The “other” slab can be static in this time band. Direct transport
    # precedes the player update; a stored target may be remote.
    low=1688-1527;high=1688-1602
    need(low+3+4+5<176 and high+3+5<96,'ignored slab')
    need(high+3+4<96 and high+3+3<96,'horizontal and pull-in')
    need(158+8<172 and 242-8>228,'foot window')
    # Even before the next demand, an optional drop below the lower row
    # cannot be recovered by date 44. The lower slat requires g>=1461
    # before a boost. For five main steps even with a full five each
    # the first possible boost is the sixth; allow 1489 then.
    need(1440+4*5<1461 and 1440+7*5<1502 and 1489+2*5<1502 and bo.request7(93)[44]>=1502,'early underflow')
    need(maxD(14)==19 and maxD(21)==37 and 176+24+11+19+3+3<=247,'shape')
    return dict(representatives=a,overlaps=[low,high],lower=[maxD(k)for k in range(15)],
        upper=[maxD(k)for k in range(22)])
if __name__=='__main__':print(phaseD())
~~~~~~

<a id="src-drail-py"></a>
## drail.py

[回到本节](README.md)

~~~~~~python
"""Can a rightward release at the start be supplied by the previous room?"""
import dbase
from dcrown import *
def slotD(z):
    w,b=z.split('!')
    n,m,s,g,l=crownD(w)
    b=int(b)
    s=chan.inject(s,'a.wr[i]=inlet?HI:0;',f'a.wr[i]=(inlet&&x>={b})?HI:0;')
    return n,m,s,g,l
if __name__=='__main__':
    for k in sys.argv[1:]:stepD(k,slotD)
~~~~~~

<a id="src-drecord-py"></a>
## drecord.py

[回到本节](README.md)

~~~~~~python
"""Sealed forward audit. Upstream masks used only after tainted forward recheck."""
from dbase import *
from dcrown import crownD,fieldD,plainD,listenD
from drose import roseD
from drail import slotD
def portD(f,**v):
    return FunctionType(f.__code__,dict(f.__globals__,QA=DC,VP=DT,**v),f.__name__,f.__defaults__,f.__closure__)
judgeD=portD(qm.auditR,readMaskQ=portD(qm.readMaskQ))
coldD={'door'+k:k+('.11'if k=='N'else'.37')+'.15.67.92.22.37'for k in 'AWN'}
earD={'touchA':'A.43.15.1','touchW':'W.44.15.1'}
westD={f'west{k}':f'{k}.{n}.1726.7.67'for k,n in zip('AWN',[46,46,39])}
primeD={f'prime{k}':f'{k}.2.67.89.7'for k in 'AW'}
primeD['fresh']='N.3.67.89.79'
crossD={f'phase{k}':f'0-{p}_{k}.2.67.89.79~25+{r}'for k,p,r in [('A',59,1),('W',60,0)]}
crossD.update({f'pivot{k}':v.replace('25+', '59+')for k,v in zip('AW',list(crossD.values()))})
maskD={'primeA':'dsAb','primeW':'dsWb','phaseA':'piAb','phaseW':'piWb','pivotW':'tapWb'}
priorD={'phaseA':'primeA','phaseW':'primeW','pivotA':'phaseA','pivotW':'phaseW'}
railD={'shutter':crossD['pivotW']+'!90'}
priorD['shutter']='pivotW'
setD=[(railD,slotD),(coldD,plainD),(westD,roseD),(earD,listenD),(primeD,fieldD),(crossD,crownD)]
bookD={k:v for g,_ in setD for k,v in g.items()}
def specD(name):
    for g,meth in setD:
        if name in g:
            n,m,s,grid,extra=meth(g[name])
            need(m==67 and not extra,'scalar')
            return n,m,qm.redH(s),grid,maskD.get(name),priorD.get(name)
    raise ValueError(name)
def examineD(act,names):
    return {name:judgeD(name,act,specD,seconds=566)for name in names}
if __name__=='__main__':
    need(len(sys.argv)>=3,'mark/check/read identifiers')
    examineD(sys.argv[1],sys.argv[2:])
~~~~~~

<a id="src-drose-py"></a>
## drose.py

[回到本节](README.md)

~~~~~~python
"""Western monitor: first possible ascent to a motor-sensitive date."""
import dbase
from dstatic import *
def rosegrid():
    _,r,A,F=atlas()
    F=F|{(x,y) for x in range(277,279)for y in range(-221,-217)}|{(x,y)for x in range(285,288)for y in range(-227,-225)}
    return '0\n'+'\n'.join(''.join('1'if(i,j)in F else'0'for i in range(253,315))
                 for j in range(-227,-188))+'\n'
def roseD(z):
    k,n,h,f,mode=z.split('.');n,h,f,mode=map(int,(n,h,f,mode))
    m=mode
    c=chan.inject
    s=plainD(f'{k}.{min(48,n)}.{f}.{mode}.89.0.0')[2]
    s=od.between(s,'    if(y>247)return;','    Meta &m=at(x,y);',f'''    if(y>223)return;
    if(y<={1792-h}){{early(x,y,q,a);return;}}
    req(x>=28&&x<=340,"clamp");
''')
    s=od.between(s,'    const int h=1688-y;', '    trans[2]++;',r'''    a.kick=0;
    if(!permitted(x,y,q,a))return;
    census(0,1792-y);
    if(x>=164&&x<=188)census(1,1792-y);
''')
    s=od.between(s,'   (void)y;\n    if(x>=77','    return 310;',r'''    (void)y;
    if(x>=109&&x<=147)return 184;
    if(x>=261&&x<=291)return -64;
''')
    # second slat at g=1856 outside the area: a ceiling-free rising
    # actor cannot jump/align through it from the screened heights.
    s=c(s,'    int h0=h?11:6;',r'''    int h0=h?11:6;
    if((stone&1)&&x>148&&x<180&&y>112&&y<120+h0)return true;
    if((stone&2)&&x>252&&x<284&&y>80&&y<88+h0)return true;''')
    s=c(s,'Meta rooms[2]','int stone=0;\nMeta rooms[4]')
    s=c(s,'return rooms[blank]','return rooms[stone]')
    s=c(s,'for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){\n        blank=b;',
          'for(stone=0;stone<4;stone++)for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){')
    s=c(s,'void drive(){',r'''template<typename F>
inline void allow(F fn,K k,Sky a,int ph){
    const int x=X(k),y=Y(k);
    int p=(y>=98&&y<=148&&(ph==1||(x>=130&&x<=198)))?1:0;
    if(y>=60&&y<=106&&(ph==1||(x>=230&&x<=302)))p|=2;
    for(stone=0;stone<4;stone++)if((stone&p)==stone){
        if(rock(x,y))continue;
        Sky b=a;if(rock(x,y,1))b.leg=0;
        if(!b.leg&&!b.i1)continue;
        fn(x,y,phase(k),b);
    }
}
void drive(){''')
    for i,r in enumerate(['bank','horizontal','vertical']):
        s=c(s,r+'(X(k),Y(k),phase(k),z.a);',f'allow({r},k,z.a,{i});')
    if k=='N':s=c(s,'src->put(address(88,208','src->put(address(120,184')
    else:
        s=c(s,'for(int x=84;x<=100;x++)','for(int x=116;x<=140;x++)')
        s=s.replace('x,227','x,203')
    return n,m,s,rosegrid(),None
if __name__=='__main__':
    for k in sys.argv[1:]:stepD(k,roseD)
~~~~~~

<a id="src-dscope-py"></a>
## dscope.py

[回到本节](README.md)

~~~~~~python
"""Machine checks for the source-side interfaces. No use of checkpoint assignments."""
from drecord import *
from dfield import maxD,gridD
import ochre,west8,struct
def decFloat(x):
    return struct.unpack('<f',struct.pack('<f',x))[0]
def profileD(p='.0166667',g=500):
    f=decFloat
    dt=f(float(p))
    row=[]
    b=c=d=0
    for i in range(47):
        b=min(160,f(b+f(g*dt)))
        c=f(c+f(b*dt))
        u=round(c);d+=u;before=c;c=f(c-u)
        need(0<=u<=3 and abs(c)<=.5,'integer descent')
        row.append([b,before,d,c])
    return row
def warrantyD():
    m=qm.map7()
    src={k:(KB/(k+'.cs')).read_text(encoding='utf-8-sig') for k in
         ('Player','Spikes','FallingBlock','Actor','Solid','Level','ZipMover')}
    p=src['Player']
    checks={
    'Player':['new Hitbox(8f, 9f, -4f, -11f)','new Hitbox(8f, 4f, -4f, -6f)',
              'forceMoveXTimer = 0.2f;', 'forceMoveX = 0;', 'wallSpeedRetentionTimer = 0.06f;',
              'if (Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained))',
              'if (climbHopSolid != null && !climbHopSolid.Collidable)',
              'dashAttackTimer = 0.3f;', 'wallSpeedRetentionTimer = 0f;', 'wallBoostTimer = 0f;',
              'hopWaitX = 0;', 'varJumpSpeed = (Speed.Y = -105f);','Collider = hurtbox;'],
    'FallingBlock':['yield return 0.2f;', '500f * Engine.DeltaTime', '130f : 160f', 'PlayerFallCheck()'],
    'Spikes':['if (player.Speed.X >= 0f)','if (player.Speed.X <= 0f)','if (player.Speed.Y <= 0f)','SolidChecker = IsRiding'],
    'Level':['player.Left < (float)bounds.Left','player.Top >= (float)bounds.Top && player.Bottom < (float)bounds.Bottom']}
    for k,tokens in checks.items():
        for t in tokens:need(t in src[k],k+': '+t)
    vals=[];dt=decFloat(.0166667)
    for ini,cnt in ((.06,4),(.2,12),(.3,18)):
        t=decFloat(ini);q=[]
        while t>0:q.append(t);t=decFloat(t-dt)
        need(len(q)==cnt,'live age');vals.append(q)
    # First colour of this room: no springs, water, wind, holdables or external launch.
    need(m['actors']['Spikes']==[[2717,-1584,3,16],[2720,-1504,3,16],[2688,-1488,32,3]],'hurt')
    seq=profileD();need(m['clock']['trajectory']==[v[:3]for v in seq[:7]]and seq[2][2]==1 and m['clock']['wait']==12,'phase')
    need(all(v[2]<=maxD(j-1)for j,v in enumerate(seq)),'supremum')
    return dict(trace=seq,actors=m,countdowns=vals,source={k:sh(KB/(k+'.cs'))for k in src})
def slotsD():
    _,r,A,F=atlas()
    # Approach in the last 6c action to have a retention deposit coming into 7.
    n=0;hits=[]
    need(not r['6c']['triggers'] and [i['type']for i in r['6c']['entities']if
        i['type']not in ('wire','spring','spikesUp','spikesDown')]==['dashBlock'],'6c set')
    need(max(-i['y']for i in r['6c']['entities']if i['type']=='spring')==1328,'spring')
    for g in range(1443,1467):
        for h in (6,11):
            gap=[x for x in range(2328,2649)if atW(x,g,h)]
            need(gap==list(range(2596,2613)),'high throat '+str([g,h]))
            ends=[x for x in gap if not atW(x+1,g,h)]
            hits.append(ends);n+=len(gap)
    need(hits==[[2612]]*len(hits) and 1451-5>=1443 and 2612-10==2512+90,'bank')
    # Continued solid-free strip and east wall for either body.
    need(all(atW(x,g,h)for x in range(2596,2613)for g in range(1421,1479)for h in (6,11)),'no last nudge')
    need(1443>1416+5*5 and 1451-1416>5*6,'no grace')
    m=ochre.redmap()
    need(r['7z']['spawns']==[[2320,-1416]]and not r['7z']['triggers'],'re-entry')
    overlap=range(-199,-170)
    wall=[(x,y)for x in (250,251,252,253)for y in overlap]
    need(all(v in F for v in wall),'s0 full notch')
    need([r['s0'][i]for i in ('x','width','y','height')]==[1688,320,-1528,232],'s0')
    need(1384-15-8>1360 and 1528+10<1592 and 2008+4<2032,'west lip')
    no=0
    for x in (2110,2358):
        for g in range(1560,1738):
            need(not atW(x,g),'8z entry wall')
            no+=1
    # 7: falling at most one slot into the previous lower band, no squeeze.
    need(all(atW(x,g,11)for x in range(2684,2741)for g in range(1418,1594)),'two moving columns')
    z=gridD().splitlines()[1:]
    need(len(z)==39 and all(len(a)==62 and all((v=='1')==((311+i,-214+j)in F)
        for i,v in enumerate(a))for j,a in enumerate(z)),'fresh')
    a=west8.bends8()
    need(ochre.band(F,2368,2375,1550,1899)==list(range(1856,1867)),'8z end')
    return dict(rows=hits,cells=n,seal=len(wall),clamps=no,west=m,tower=a['shaft']['second'])
def returnD(z):
    # Reindex the already proved 11-date motor bill from the first 1726.
    cost=[46+1,46+1,39+1+26]
    need(1725+5+1+6*5<1774 and 1725+5+1+6*5<1790,'free wedge')
    need(26+40>=65,'reset')
    need(6+1+15>17,'still rock')
    rows=[]
    for i,(t,dx,pre,post,e)in enumerate(z['tower']):
        day=i+7
        need(day==t-38 and pre==1774+dx*2+5*i+(e-int(pre>=1837))and post==pre+int(pre>=1837)+5,'carry')
        need(pre<1850 and post<1856,'end')
        rows.append([day,dx,pre,post])
    need(rows[-1]==[17,11,1847,1853]and min(cost)+18==65,'passage')
    return dict(earliest=cost,tail=rows,total=65)
def inverseD():
    gs=cert('chute7')['calendar']['matrix']
    need(gs==[[pul.inverse(7,j)[v] for v in pul.states]for j in range(50)],'Chute table')
    k=0
    for j in range(1,50):
        for v,h in zip(pul.states,gs[j]):
            need(0<h<=1666500,'cap')
            for w,a,b in pul.edges(v,7):
                need(pul.step(h-1,7,v,a,b)<gs[j-1][pul.states.index(w)],'back step')
                k+=1
    sets={}
    for cap in [89,92]:
        arr=bo.request7(cap+1)
        for t,h in enumerate(arr):
            j=cap-t
            if h:need(j<=48 and (h-1)*1000+500<min(gs[j]) and min(gs[j])>1500000,'request')
            if t<41:need(not h,'no early height screen')
        sets[cap]=arr
    for a in sets.values():
        need(a[51]>=1527 and a[73]>=1602,'separated clocks')
    return dict(rows=gs,edges=k,bounds={str(k):v for k,v in sets.items()})
if __name__=='__main__':
    print(warrantyD()['trace'][2]);z=slotsD();print(returnD(z));print(inverseD()['edges'])
~~~~~~

<a id="src-dstatic-py"></a>
## dstatic.py

[回到本节](README.md)

~~~~~~python
"""Two independent tapes for ignition and the final heights. No motion prior
to a first change (a nonempty ClimbHop with stationary target has no move)."""
import dbase
from dbase import *
def shiftD(source,flags):
    s=arvars.w10(qm.bounceK(slopeV(source,4)),7)
    s=arvars.slidePin(arvars.bonkPin(s))
    s=arvars.varianceAR(s,flags&7)
    # No cold local seal precludes climbing both sides.
    s=chan.inject(s,'    if(day<=6)key',('''    key|=K(bool(a.attack))<<48;
'''if flags&8 else '')+('''    key|=K(bool(a.half))<<60;
'''if flags&16 else '')+('''    if(!ph)key|=K(a.jump)<<49;
'''if flags&32 else '')+('''    key|=K(a.high)<<38;
'''if flags&64 else '')+('''    key|=K(a.clk)<<42;
'''if flags&128 else '')+'''    if(day<=6)key''')
    return s
def plainD(z):
    k,count,law,mode,fee,low,high=z.split('.')
    n,law,m,fee,low,high=map(int,[count,law,mode,fee,low,high])
    s=bo.tower7(k).source
    s=shiftD(s,law)
    s=od.between(s,'    static constexpr int demand[]=', '    bool on=',
        '    static constexpr int demand[]={'+','.join(map(str,bo.request7(fee+1)))+'};\n')
    s=od.between(s,'    bool stop=', '    if(r0)census',
        f'    bool stop=(r0&&date<={low})||(r1&&date<={high});(void)c1;\n')
    need(n+(26 if k=='N'else 0)<=fee,'cap')
    return n,m,qm.compactY(s),bo.grid7(),None
if __name__=='__main__':
    for k in sys.argv[1:]:stepD(k,plainD)
~~~~~~

<a id="src-dturn-py"></a>
## dturn.py

[回到本节](README.md)

~~~~~~python
"""Wall-boost credit has a sign from the wall, not from the future direction."""
import dbase
from dcrown import *
def signsD(s,b):
    c=chan.inject
    # unknown 1..12; on east wall 17..28; west wall 33..44.
    need(s.count('z.refund=12;')==2,'two neutral branches')
    s=s.replace('z.refund=12;','z.refund=12+(k?16:32);')
    s=c(s,'    key|=K(a.refund>0)<<53;',r'''    key|=K(a.refund>0)<<53;
    key|=K(a.refund>>4)<<55;''')
    s=c(s,'req(b.a.grace==a.grace',r'''req((a.refund>>4)==(b.a.refund>>4)&&a.refund%16<=12,"refund");
                req(b.a.grace==a.grace''')
    s=od.between(s,'    if(b.refund){','    for(int s:{-1,1}){',r'''    if(b.refund){
        Sky v=b; v.refund=0;
        if(b.refund<16)v.fresh(130*XS);
        else v.vx((b.refund<32?-130:130)*XS);
        bank(x,y,q,v);
        b.refund=((b.refund&15)>1)?b.refund-1:0;
    }
''')
    a=''
    if b&1:a+='    if(y>=160)key|=K(a.hop>0)<<37;\n'
    if b&2:a+='    if(y>=160)key|=K(a.clk)<<34;\n'
    if b&4:a+='    if(y<160)key|=K((max(0,int(a.r))+59)/60>15?15:(max(0,int(a.r))+59)/60)<<42;\n'
    if b&8:a+='    if(y<160)key|=K(min(int(a.ax)/901,3)+4*min(int(a.ay)/901,3))<<34;\n'
    if b&16:a+='    if(y>=160)key|=K(min(7,int(a.ax)/451))<<34;\n'
    if b&32:a+='    if(y>=160)key|=K(a.ay<1800)<<47;\n'
    if b&64:a+='    if(y<160)key|=K(a.ay<1800)<<47;\n'
    return c(s,'    if(day<=6)key',a+'    if(day<=6)key')
def sweepD(v):
    z,b=v.split('!')
    n,m,s,g,l=crownD(z)
    return n,m,signsD(s,int(b)),g,l
if __name__=='__main__':
    for k in sys.argv[1:]:stepD(k,sweepD)
~~~~~~

<a id="src-ledger-lean"></a>
## Ledger.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
namespace Derrick

-- A mask is an exclusion certificate only with lifted propagation through
-- joins, including arrivals which do not enlarge the box.
theorem inherited (bad kept : Nat → Prop) (n : Nat)
    (touch : ∀ i, i < n → ¬kept i → bad (i+1))
    (carry : ∀ i, i < n → bad i → bad (i+1))
    (target : ¬bad n) : ∀ i, i < n → kept i := by
  intro i hi
  apply Classical.byContradiction
  intro miss
  have h : ∀ j, i < j → j ≤ n → bad j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro a b
      by_cases e : j=i
      · rw [e]; exact touch i hi miss
      · exact carry j (by omega) (ih (by omega) (by omega))
  exact target (h n hi (Nat.le_refl _))


-- One committed sign on the final pre-transition hit.
theorem shutter {x y n : Nat} (east : 2612 ≤ x)
    (bound : x ≤ y+n) (cap : n ≤ 10) : 2512+90 ≤ y := by omega
theorem age {a h t : Nat} (dir : 1 ≤ a) (age0 : h+a ≤ 18)
    (payer : a+t ≤ 17) : h ≤ 17 ∧ t ≤ 16 := by omega

-- If a motion has not been charged, its moving configuration need not exist.
theorem clock {s l t : Nat} (ignite : l < s) (motion : s+15 ≤ t) :
    l+16 ≤ t := by omega
theorem lower {t : Nat} (h : 1527 ≤ t) :
    1688-t+3+4+5 < 176 := by omega
theorem upper {t : Nat} (h : 1602 ≤ t) :
    1688-t+3+5 < 96 ∧ 1688-t+3+4 < 96 := by omega
theorem retain {n : Nat} (h : n ≤ 12) : n-1 ≤ 11 := by omega
theorem provision {w h v : Nat} (d : w ≤ 1725) (k : h ≤ w+6) (i : v ≤ 6) :
    h+v*5 ≤ 1774 ∧ h+v*5 < 1790 := by omega
abbrev Term := Nat × Nat × Nat × Nat
def wheel : List Term := [(7, 0, 1774, 1779),
(8, 0, 1779, 1784),
(9, 0, 1784, 1789),
(10, 1, 1791, 1796),
(11, 2, 1798, 1803),
(12, 3, 1805, 1810),
(13, 4, 1812, 1817),
(14, 5, 1819, 1824),
(15, 7, 1828, 1833),
(16, 9, 1837, 1843),
(17, 11, 1847, 1853)]

def mechanical (v : Term) : Bool :=
  let day := v.1
  let d := v.2.1
  let u := v.2.2.1
  let w := v.2.2.2
  decide (u = 1774+2*d+5*(day-7)+(day-16) ∧ u < 1850 ∧
          w=u+5+(if u<1837 then 0 else 1) ∧ w < 1856)
theorem safe : wheel.all mechanical = true := by decide +kernel
theorem repayment {day d u w : Nat} (h : (day,d,u,w) ∈ wheel) (h' : 1856 ≤ w) :
    False := by
  have e := List.all_eq_true.mp safe _ h
  simp only [mechanical,decide_eq_true_eq] at e
  exact Nat.not_lt.mpr h' e.2.2.2
theorem onward {p n : Nat} (start : 47 ≤ p)
    (covered : n < 18 → ∃ i d u w : Nat, (i,d,u,w) ∈ wheel ∧ 1856 ≤ w) :
    65 ≤ p+n := by
  by_cases q : n < 18
  · obtain ⟨_,_,_,_,h,b⟩ := covered q
    exact (repayment h b).elim
  · omega
theorem restart {n : Nat} (start : 40 ≤ n) : 65 ≤ 26+n := by omega

abbrev Edge := Nat × Nat × Nat
inductive Travel (es : List Edge) : Nat → Nat → Prop where
  | root : Travel es 0 0
  | buy {i j c f n : Nat} : Travel es i f → (i,j,c) ∈ es → f+c ≤ n → Travel es j n
def Prices (p : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (p e.2.1 ≤ p e.1 + e.2.2)
theorem paid {es : List Edge} (p : Nat → Nat) (z : p 0 = 0)
    (k : Prices p es = true) {i f : Nat} (walk : Travel es i f) : p i ≤ f := by
  unfold Prices at k
  induction walk with
  | root => exact Nat.le_of_eq z
  | @buy i j c a n _ h y ih =>
    have b : p j ≤ p i + c := of_decide_eq_true (List.all_eq_true.mp k (i,j,c) h)
    omega

def arrival : List Nat := [0, 226, 296, 379, 339, 263, 337, 337, 415, 374, 337, 420, 509, 374, 380, 409, 411, 300, 374, 374, 405, 385, 426, 475, 374, 337, 411, 411, 411, 411, 448, 374, 461, 421, 550, 570, 631, 573, 588, 415, 441, 450, 514, 535, 455, 467, 559, 499, 537, 484, 591, 601, 611, 596, 642, 629, 743, 601, 614, 555, 629, 571, 491, 601, 576, 657, 599, 543, 646, 659, 673, 668, 637, 683, 675, 596, 670, 693, 662, 617, 743, 640, 665, 695, 681]
def toll (i : Nat) : Nat := arrival.getD i 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 296),
  (0, 3, 379),
  (0, 4, 339),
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
  (12, 36, 122),
  (12, 37, 64),
  (12, 38, 79),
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
  (32, 48, 76),
  (33, 1, 0),
  (33, 13, 41),
  (33, 22, 41),
  (33, 49, 63),
  (33, 16, 41),
  (34, 1, 0),
  (34, 22, 41),
  (34, 50, 41),
  (35, 1, 0),
  (35, 51, 41),
  (35, 52, 41),
  (36, 1, 0),
  (36, 53, 41),
  (36, 54, 41),
  (36, 55, 41),
  (36, 56, 112),
  (36, 57, 41),
  (37, 1, 0),
  (37, 22, 41),
  (37, 51, 41),
  (37, 58, 41),
  (37, 59, 41),
  (37, 57, 41),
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
  (42, 51, 87),
  (42, 63, 87),
  (42, 59, 41),
  (42, 57, 87),
  (43, 1, 0),
  (43, 64, 41),
  (43, 53, 61),
  (43, 65, 122),
  (43, 66, 64),
  (43, 57, 79),
  (44, 1, 0),
  (44, 13, 41),
  (44, 22, 41),
  (44, 41, 41),
  (44, 46, 105),
  (45, 1, 0),
  (45, 22, 41),
  (45, 67, 76),
  (46, 1, 0),
  (46, 22, 41),
  (46, 51, 46),
  (46, 68, 87),
  (46, 59, 41),
  (46, 57, 46),
  (47, 1, 0),
  (47, 13, 41),
  (47, 22, 41),
  (47, 41, 41),
  (47, 46, 76),
  (48, 1, 0),
  (48, 64, 41),
  (48, 53, 61),
  (48, 69, 122),
  (48, 66, 64),
  (48, 57, 79),
  (49, 1, 0),
  (49, 13, 41),
  (49, 22, 41),
  (49, 41, 41),
  (49, 46, 84),
  (50, 1, 0),
  (50, 51, 41),
  (50, 53, 41),
  (50, 70, 82),
  (50, 55, 41),
  (50, 57, 41),
  (51, 1, 0),
  (51, 22, 41),
  (51, 54, 41),
  (52, 1, 0),
  (52, 51, 41),
  (52, 53, 41),
  (52, 71, 57),
  (52, 55, 41),
  (52, 57, 41),
  (53, 1, 0),
  (53, 51, 41),
  (53, 72, 41),
  (54, 1, 0),
  (54, 51, 41),
  (54, 53, 41),
  (54, 73, 41),
  (54, 55, 41),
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
  (58, 53, 41),
  (58, 74, 61),
  (58, 55, 41),
  (58, 57, 41),
  (59, 1, 0),
  (59, 13, 41),
  (59, 22, 41),
  (59, 41, 41),
  (59, 75, 41),
  (60, 1, 0),
  (60, 51, 41),
  (60, 53, 41),
  (60, 76, 41),
  (60, 55, 41),
  (60, 57, 41),
  (61, 1, 0),
  (61, 64, 41),
  (61, 53, 61),
  (61, 77, 122),
  (61, 66, 64),
  (61, 57, 79),
  (62, 1, 0),
  (62, 13, 41),
  (62, 22, 41),
  (62, 41, 41),
  (62, 46, 76),
  (63, 1, 0),
  (63, 51, 41),
  (63, 53, 41),
  (63, 78, 61),
  (63, 55, 41),
  (63, 57, 41),
  (64, 1, 0),
  (64, 22, 41),
  (64, 79, 41),
  (65, 1, 0),
  (65, 53, 41),
  (65, 54, 41),
  (65, 55, 41),
  (65, 80, 99),
  (65, 57, 41),
  (66, 1, 0),
  (66, 22, 41),
  (66, 51, 41),
  (66, 81, 41),
  (66, 59, 41),
  (66, 57, 41),
  (67, 1, 0),
  (67, 64, 41),
  (67, 53, 61),
  (67, 82, 122),
  (67, 66, 64),
  (67, 57, 79),
  (68, 1, 0),
  (68, 51, 41),
  (68, 53, 41),
  (68, 83, 49),
  (68, 55, 41),
  (68, 57, 41),
  (69, 1, 0),
  (69, 53, 41),
  (69, 54, 41),
  (69, 55, 41),
  (69, 80, 99),
  (69, 57, 41),
  (70, 1, 0),
  (70, 53, 41),
  (70, 54, 41),
  (70, 55, 41),
  (70, 80, 83),
  (70, 57, 41),
  (71, 1, 0),
  (71, 53, 41),
  (71, 54, 41),
  (71, 55, 41),
  (71, 80, 75),
  (71, 57, 41),
  (72, 1, 0),
  (72, 51, 41),
  (72, 53, 41),
  (72, 73, 57),
  (72, 55, 41),
  (72, 57, 41),
  (73, 1, 0),
  (73, 53, 41),
  (73, 54, 41),
  (73, 55, 41),
  (73, 80, 63),
  (73, 57, 41),
  (74, 1, 0),
  (74, 53, 41),
  (74, 54, 41),
  (74, 55, 41),
  (74, 80, 83),
  (74, 57, 41),
  (75, 1, 0),
  (75, 22, 41),
  (75, 51, 46),
  (75, 54, 46),
  (75, 59, 41),
  (75, 57, 46),
  (76, 1, 0),
  (76, 53, 41),
  (76, 54, 41),
  (76, 55, 41),
  (76, 80, 75),
  (76, 57, 41),
  (77, 1, 0),
  (77, 53, 41),
  (77, 54, 41),
  (77, 55, 41),
  (77, 80, 99),
  (77, 57, 41),
  (78, 1, 0),
  (78, 53, 41),
  (78, 54, 41),
  (78, 55, 41),
  (78, 80, 83),
  (78, 57, 41),
  (79, 1, 0),
  (79, 51, 41),
  (79, 53, 41),
  (79, 73, 82),
  (79, 55, 41),
  (79, 57, 41),
  (81, 1, 0),
  (81, 51, 41),
  (81, 53, 41),
  (81, 84, 41),
  (81, 55, 41),
  (81, 57, 41),
  (82, 1, 0),
  (82, 53, 41),
  (82, 54, 41),
  (82, 55, 41),
  (82, 80, 99),
  (82, 57, 41),
  (83, 1, 0),
  (83, 53, 41),
  (83, 54, 41),
  (83, 55, 41),
  (83, 80, 69),
  (83, 57, 41),
  (84, 1, 0),
  (84, 53, 41),
  (84, 54, 41),
  (84, 55, 41),
  (84, 80, 83),
  (84, 57, 41)]

theorem valid : Prices toll routes = true := by decide +kernel
theorem exits {v t : Nat} (h : Travel routes v t) (q : v=56 ∨ v=80) : 743 ≤ t := by
  have a := paid toll (by rfl) valid h
  rcases q with rfl|rfl <;> exact a
theorem total {v t a b : Nat} (h : Travel routes v t)
    (q : v=56 ∨ v=80) (start : 936 ≤ a) (back : 926 ≤ b) :
    2605 ≤ a+t+b := by
  have := exits h q
  omega
theorem west {v t a b : Nat} (h : Travel routes v t)
    (q : v=56 ∨ v=80) (start : 936 ≤ a) (back : 968 ≤ b) :
    2647 ≤ a+t+b := by
  have := exits h q
  omega
theorem units : 2605*17=44285 ∧ 2647*17=44999 ∧ 2887-2605=282 := by decide
~~~~~~

<a id="src-verify-derrick-py"></a>
## verify_derrick.py

[回到本节](README.md)

~~~~~~python
"""Derrick. Whole-price certificate. No session, menu, or game operation."""
from dphase import *
from dledger import *
from dfail import *
def priorDocket():
    oldD()
    out={}
    for k in ('needle12a','arbor6','chute7','anchor8','capstan','chicane6c','gallery8','ramp8','reed','flintlock','fuse'):
        root=DD.parent/k
        out[k]=sh(root/'certificate.json')
        if k in ('needle12a','arbor6','chute7','anchor8','capstan','chicane6c','gallery8','ramp8'):
            for f,v in cert(k)['files'].items():need(sh(root/f)==v,'ancestor '+k+'/'+f)
    return out
def walkD(act):
    need(set(bookD)=={p.name.split('.')[0]for p in DC.glob('*.entry.json')},'cases')
    tests=examineD(act,bookD)
    charge=sum(t['summary']['Cleared']for t in tests.values())
    need(charge==5873848565 and len(tests)==16,'census')
    live={k for k,x in tests.items()if x['summary']['terminal']}
    need(live==set(maskD)==set(priorD.values()),'live arrows')
    for k,x in tests.items():
        p=qm.stripH(k,(DC/(k+'.out')).read_text())
        need([a[0]for a in p]==list(range(1,x['n']+1))and p[0][1]>0 and
             all(a[4]==b[1]for a,b in zip(p,p[1:])) and max(max(row[1:5])for row in p)==x['peak'],'replay '+k)
        need(x['prior']==priorD.get(k)and x['m']==67,'arity')
        if k in live:
            z=gzip.decompress((DC/(k+'.gz')).read_bytes())
            need(len(list(qm.pagesH(z)))==x['n'] and x['summary']['tainted']>0,'pages')
        else:need(all(not v for j,v in x['summary'].items()if j!='Cleared'),'alarm')
        if k in priorD:
            u=priorD[k]
            need(x['n']==tests[u]['n']==89 and x['masks'][u]==tests[u]['masks'][u]
                 and x['world']==tests[u]['world'],'provenance')
        x['order']=bookD[k]
    need([tests['door'+k]['n']for k in 'AWN']==[37,37,11] and
        [tests[k]['n']for k in ['touchA','touchW','westA','westW','westN','fresh','pivotA','shutter']]==
        [43,44,46,46,39,63,89,89],'scope')
    need([bookD[k]for k in ('phaseA','phaseW','shutter')]==['0-59_A.2.67.89.79~25+1','0-60_W.2.67.89.79~25+0','0-60_W.2.67.89.79~59+0!90'],'schedule')
    return dict(arcs=charge,cases=tests,peak=max(x['peak']for x in tests.values()))
def sealDocket():
    p=[v for v in DD.iterdir()if v.is_file()and v.suffix in ('.py','.lean','.md','.log')]
    p+=list(DC.glob('*'))
    p+=[DT/k for k in ['beaker.log','clockW.log','cooltest.log','dropL.log','fallW.log','flyW.log','hostile.log',
          'hostile1.log','replot1.log','replot2.log','railSoft.log','looseA.log','largerh.out']]
    return {v.relative_to(DD).as_posix():sh(v)for v in sorted(p)}
def verifyD(mode):
    dest=DD/'certificate.json';act='check'if mode=='check'else 'read'
    need(mode!='write'or not dest.exists(),'sealed')
    files=sealDocket();before=priorDocket()
    m=warrantyD();m['walls']=slotsD();m['drops']=phaseD()
    m['clock']=inverseD();m['payment']=returnD(m['walls'])
    price=tariffD();t=totalD(price)
    lean=sealD(price,m['payment']);need(len(lean)==18,'lean')
    print('lower/west/gap',t['bill']['lower'],t['bill']['west'],t['bill']['gap'],len(lean),flush=True)
    log=walkD(act)
    neg={k:breakD(k,act)for k in ['chip','attack','westLoan']}
    need([r['outcome']for r in neg.values()]==[[5,'failed clearance 89 1 842'],[5,'failed clearance 89 0 1'],
            [5,'failed clearance 88 0 1']],'adversaries')
    need(sealDocket()==files and priorDocket()==before,'evidence changed')
    res=dict(parents=before,**t,monitor=price,physics=m,lean=lean,runs=log,negative=neg,files=files)
    print('runs',len(log['cases']),log['arcs'],log['peak'],len(neg),flush=True)
    if mode!='preview':
        qm.keep(dest,res,mode=='write')
        print(sh(dest),flush=True)
if __name__=='__main__':
    need(sys.argv[1:] in ([],['--check'],['--write'],['--preview']),'mode')
    verifyD(sys.argv[1][2:]if sys.argv[1:]else 'read')
~~~~~~
