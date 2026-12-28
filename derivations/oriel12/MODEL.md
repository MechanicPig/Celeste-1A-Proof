# oriel12 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Oriel.lean](Oriel.lean)

- [or_audit.py](#src-or-audit-py)
- [or_base.py](#src-or-base-py)
- [or_bill.py](#src-or-bill-py)
- [or_check.py](#src-or-check-py)
- [or_cold.py](#src-or-cold-py)
- [or_cross.py](#src-or-cross-py)
- [or_dates.py](#src-or-dates-py)
- [or_deep.py](#src-or-deep-py)
- [or_falsify.py](#src-or-falsify-py)
- [or_fan.py](#src-or-fan-py)
- [or_last.py](#src-or-last-py)
- [or_motor.py](#src-or-motor-py)
- [or_pilot.py](#src-or-pilot-py)
- [or_probe.py](#src-or-probe-py)
- [or_pure.py](#src-or-pure-py)
- [or_receipt.py](#src-or-receipt-py)
- [or_split.py](#src-or-split-py)
- [or_stride.py](#src-or-stride-py)
- [or_wake.py](#src-or-wake-py)
- [Rules.lean](#src-rules-lean)
- [Steps.lean](#src-steps-lean)
- [verify_oriel.py](#src-verify-oriel-py)

<a id="src-or-audit-py"></a>
## or_audit.py

[回到本节](README.md)

~~~~~~python
"""Offline certification runs; never imports simulator state."""
from types import FunctionType
from or_split import *
from or_pure import *
OA=OR/'audit'
def adaptO(func,**extra):
    return FunctionType(func.__code__,dict(func.__globals__,QA=OA,VP=OP,**extra),func.__name__,func.__defaults__)
testO=adaptO(auditR,readMaskQ=adaptO(readMaskQ))
# gamma: charged, no attack, delayed pure, diagonal, active U;
# the last-gate jobs include *free* X after any depleted cancellation.
CO={
 'bank':(deepO,'c.2869.58.0.1'),
 'spent':(deepO,'f.2869.61.0.1'),
 'permit':(pureO,'61.0.170.9.5.1'),
 'drift':(deepO,'h.2869.61.0.1'),
 'ray':(deepO,'j.2869.57.0.1.1'),
 'ray2':(deepO,'j.2869.58.0.1.2'),
 'ray5':(deepO,'j.2869.59.0.1.5'),
 'ray8':(deepO,'j.2869.60.0.1.8')
}
def customO(key,entry):
    func,code,*masks=entry
    n,m,s,b,extra=func(code)
    need(not extra,'side')
    mask,prior=masks or (None,None)
    return n,m,redH(s),b,mask,prior
def tableO(k):
    return customO(k,CO[k])
def goO(args,formula=tableO):
    act,*tasks=args
    return {k:testO(k,act,formula) for k in tasks}
if __name__=='__main__':goO(sys.argv[1:])
~~~~~~

<a id="src-or-base-py"></a>
## or_base.py

[回到本节](README.md)

~~~~~~python
"""Upper 12a workbench, no game state import."""
from pathlib import Path
import sys
OR=Path(__file__).resolve().parent
sys.path.insert(0,str(OR.parent/'vault6'))
from verify_vault import *
import ty_pier as tp, ty_bill as tb, ty_cold as tc, ty_calendar as tt, wheels, upstairs, last_heat
OP=OR/'tmp'; OP.mkdir(exist_ok=True)
def upperO():
    need(sh(P/'vault6'/'certificate.json')=='7e10a395a48a0d613fce6569897882d8e330d9bd40778751ad8ff3ea1190290b','base')
    return cert('vault6')
def apiO(name,formula,secs=532):
    label,plan,*prior=name.split(':')
    n,m,s,gd,*opts=formula(plan)
    return trialsH(label,n,m,s,folder=OP,lens=label.endswith('b'),hist=label.endswith('h'),
                   prior=OP/(prior[0]+'.bin')if prior else None, footprint=gd,extra=opts[0]if opts else None,timeout=secs)
def sourceO(z,style=0):
    n,m,s,g,cap=tp.railY(z)
    if style>0:s=bounceK(slopeV(s))
    if style>=2:s=stagesZ(s,style)
    return n,m,s,g,None
if __name__=='__main__':
    for k in ['A.34.0.130.10.3860.5000.0','G.40.0.0.0.3860.5000.0','H.47.3.130.10.3992.250.0']:
        n,m,s,g,_=sourceO(k)
        (OP/(k[0]+'.cpp')).write_bytes(s.encode())
        print(k,len(s),len(redH(s)),end=' ')
        try:t=sourceO(k,1);print('tilt',len(t[2]))
        except Exception as ex:print(str(ex)[:140])
    print('common',tb.doorsY()['minimum'])
~~~~~~

<a id="src-or-bill-py"></a>
## or_bill.py

[回到本节](README.md)

~~~~~~python
"""Always reprice the bypasses before carrying any gain up the graph."""
from or_falsify import *
def closureO(act='read'):
    roots=CO|FA|WAVES
    labels={p.name.split('.')[0]for p in OA.glob('*.entry.json')}
    need(labels==set(roots) and len(labels)==44 and len(WAVES)==30,'record set')
    book={};hand=[];total=0;cover=set();sizes=[]
    for k,v in roots.items():
        f=tableO if k in CO else fanO if k in FA else receiptO
        q=testO(k,act,f)
        ns=stripH(k,(OA/(k+'.out')).read_text())
        first=ns[0][1];cnt=q['summary']['Cleared']
        need(len(ns)==q['n'] and first and cnt>0 and
           all(x[4]==y[1]for x,y in zip(ns,ns[1:])),'order '+k)
        need(q['prior'] is None and not q['masks'] and
           not any(q['summary'][c] for c in ['red','support','tainted','terminal']),'unpruned '+k)
        need(q['peak']==max(max(r[1:5])for r in ns),'peak')
        if k in WAVES:
            z,l,h=v[1].split('.')
            l,h=map(int,(l,h));need(z in 'cnau' and q['n']==62,'active')
            need(first==1 and ns[l-1][15]>0 and all(not r[15]for r in ns[:l-1]),'ingress')
            for d in range(l,h+1):
                need((z,d)not in cover,'repeat')
                cover.add((z,d))
            hand.append([z,l,h,k,ns[l-1][15]])
        else:
            if k in FA:need(q['n']==(29 if k in ('melt','arch')else 36),'interface')
            sizes.append([k,first,q['n']])
        book[k]=dict(initial=first,receipt=sh(OA/(k+'.entry.json')),**q)
        total+=cnt
    need(cover=={(a,d)for a in 'cnau' for d in range(1,29)},'all date classes')
    need(len({v['world']for v in book.values()})==1,'same map')
    return dict(tables=book,transfers=hand,static=sizes,count=total,peak=max(q['peak']for q in book.values()))
def doorsO():
    old=tb.doorsY()
    need(cert('truss12')['loops']==old and len(old['rows'])==110 and old['minimum']==267,'direct prices')
    spare=[2920000]
    for _ in range(16):spare.append(upstairs.bonus(spare[-1])+5000)
    need(spare[-1]==3018000 and 2904+16<=2920,'short tail')
    rows=[]
    for word,why,c in old['rows']:
        if c is None:need(why=='not below','missing')
        elif why=='renewed':
            need(c==267 and word==['12','11:E','12','12a','end'],'renewal')
            c=160+3+40+75
        elif why=='first east':
            need(c==267 and word==['12','12a','12','12a','end'],'repeat')
            c=160+100+17
        else:need(c>=277,'other')
        rows.append([word,why,c])
    need(min(v for _,_,v in rows if v)==277 and 9*37>277,'coverage')
    return dict(rows=rows,replay=spare,cost=277)
def financeO():
    previous=upperO();t=previous['bill']
    need(t['first9']==1582 and t['lower']==2454 and t['west']==2522 and t['gap']==433,'basis')
    root=cert('truss12')
    need(previous['arms']==root['arms']and previous['official'][-2]==['12','end',266,350,84],'parent columns')
    alt=doorsO()
    # r >= 96; or r-k >= 81; or r-a >= 73. Rebuilt 12a is independent.
    fees=[100+96,115+81,123+73,100+26+75]
    common=min(alt['cost'],min(fees)+80)
    need(common==276,'room pair')
    delta=common-root['common']
    arms=[[v+delta*int(i in (0,3)) for i,v in enumerate(row)] for row in previous['arms']]
    prices=[min(row) for row in arms]
    need(arms==[[882,939,1044,1067,1050,1229,1032],[950,1007,1112,1003,986,1165,968]]
            and prices==[882,950],'seven columns')
    lo,west=[t['first9']+p for p in prices]
    offline=[[a,b,x+delta*int(a=='12'),y,d-delta*int(a=='12')]for a,b,x,y,d in previous['official']]
    need([sum(r[j]for r in offline)for j in (2,3,4)]==[lo,2887,423],'alignment')
    need([lo,west]==[2464,2532],'global')
    film=read(ROOT/'fork1/race_resume/result.json')
    need(all(film[k]for k in ['completed','valid','recorded_from_start'])and
         [film[k]for k in ['map','side','slot','paid_game_ticks','native_ticks_100ns']]==
        ['Celeste/1-ForsakenCity','A',14,2887,2887*170000],'native')
    bill=dict(t,lower=lo,west=west,ms=17*lo,westMs=17*west,after9=prices,gap=2887-lo)
    need(bill['upper']==2887 and not bill['optimal'] and bill['gap']==423,'unresolved')
    return dict(loops=alt,prices=fees,common=common,arms=arms,official=offline,
                prior=t,bill=bill)
if __name__=='__main__':
    print(financeO()['bill'])
    if len(sys.argv)>1:
        pack=closureO(sys.argv[1]);print(pack['count'],pack['peak'],pack['static'])
~~~~~~

<a id="src-or-check-py"></a>
## or_check.py

[回到本节](README.md)

~~~~~~python
from or_bill import *
def kernelO(write=False):
    s=(OR/'Rules.lean').read_text(encoding='utf8')
    c=gateO();hot=timingsO()
    # Make the day universe explicit. Entries p=1,2,4 have no nonzero movement.
    def tuples(tag,typ,values):
        return '\ndef '+tag+' : List ('+' × '.join(['Nat']*typ)+') := [\n  '+',\n  '.join(str(tuple(r)) for r in values)+']\n'
    s+=tuples('passive',3,[[p,b,t]for p,b,t,_,_ in c['scan']])
    s+='''
theorem passiveDuty : passive.all (fun m => decide
    ((2911 - (m.2.1+4))*1000 > 4001*(35-m.2.2) ∨ 36 ≤ m.2.2)) = true := by decide +kernel
theorem firstDay (p b t d : Nat) (l : (p,b,t) ∈ passive)
    (h : (2911-(b+4))*1000 ≤ d*4001) : 36 ≤ t+d := by
  have c : (2911 - (b+4))*1000 > 4001*(35-t) ∨ 36 ≤ t :=
    of_decide_eq_true (List.all_eq_true.mp passiveDuty (p,b,t) l)
  omega
'''
    s+=tuples('sweep',5,[[p,t,fall,rise,cross]for p,t,d,h,v,fall,rise,cross in hot['clock']])
    s+='''
theorem allPulses : sweep.all (fun m =>
    match m with
    | (_,t,f,b,h) => decide (43 ≤ t+f+b ∧ 26 ≤ f+b ∧ 43 ≤ t+12+h ∧ 26 ≤ 12+h)) = true := by decide +kernel
theorem ramp (p t f b h y : Nat) (l : (p,t,f,b,h) ∈ sweep)
    (z : t+f+b≤y ∨ t+12+h≤y) : 43 ≤ y ∧ t+26≤y := by
  have c : 43 ≤ t+f+b ∧ 26 ≤ f+b ∧ 43 ≤ t+12+h ∧ 26 ≤ 12+h :=
    of_decide_eq_true (List.all_eq_true.mp allPulses (p,t,f,b,h) l)
  omega
'''
    for z in 'cnua':
        bins=[list(map(int,pr[1].split('.')[1:]))for a,pr in WAVES.items()if a.startswith(z)]
        s+=tuples('lane'+z,2,bins)
        s+=f'''
theorem assign{z} : (List.range 28).all (fun i => lane{z}.any
   (fun e => decide (e.1≤i+1 ∧ i+1≤e.2))) = true := by decide +kernel
'''
    s+='''
theorem seven : [882,939,1044,1067,1050,1229,1032].all (fun c => decide (882≤c)) = true ∧
    [950,1007,1112,1003,986,1165,968].all (fun c => decide (950≤c)) = true := by decide +kernel
'''
    fn=OR/'Steps.lean'
    if write:fn.write_bytes(s.encode())
    need(fn.read_bytes()==s.encode(),'lemma source')
    return chan.panes.proofs(write,OR,'Steps.lean','Oriel')
if __name__=='__main__':print(len(kernelO(sys.argv[1:]==['write'])))
~~~~~~

<a id="src-or-cold-py"></a>
## or_cold.py

[回到本节](README.md)

~~~~~~python
"""A charge has one of four histories: not spent, spent on pure,
spent on a non-pure or still flying in the directional stage.
Do not sell the old launch if it had to have expired by the throat."""
from or_base import *
def crispO(tag,n,m,step,age=1):
    # c charged=1,d spent non-U,e spent with U,f already made Q,
    # h carry diagonal up,j carry pure up
    letter=tag[0]
    gate={'c':'G','d':'N','e':'N','f':'N','h':'U','j':'U','g':'G','k':'N'}[letter]
    count=170 if letter in 'efhjk' else 120
    n,m,s,w,blank=tp.slopeY(f'{gate}.{n}.{m}.{count}.{age}.0')
    if step:s=bounceK(slopeV(s))
    high={'c':2912,'d':2912,'e':2913,'f':2913,'h':2913,'j':2915,'g':2915,'k':2915}[letter]
    if high<2915:s=chan.inject(s,'y=125;y<=129;',f'y={3040-high};y<=129;')
    if letter in 'hj':
        s=chan.inject(s,'for(int q:{U,B,L,T})', 'for(int q:'+('{U,T}'if letter=='j'else'{B,L}')+')')
    if letter in 'dhf':
        s=chan.inject(s,'a.attack=18;a.extra', 'a.attack=0;a.extra')
    if letter in 'dh':
        s=chan.inject(s,'a.high=14;','a.high=0;')
    if letter in 'ejf':
        s=chan.inject(s,'a.attack='+('0'if letter=='f'else'18')+';', 'a.attack='+('0'if letter=='f'else'18')+';')
        # The primary activation wipes old leases except for old vertical jumps.
        # West and east unlimited except in the explicit U phase.
    if letter in 'cdghjk':
        pass
    if step>=2:s=tp.guardY(s,step-1)
    return n,m,compactY(s),w,None
def chargeO(k):
    tag,n,m,t,a=k.split('.')
    return crispO(tag,int(n),int(m),int(t),int(a))
if __name__=='__main__':
    for v in sys.argv[1:]:apiO(v,chargeO)
~~~~~~

<a id="src-or-cross-py"></a>
## or_cross.py

[回到本节](README.md)

~~~~~~python
"""Calendar-conditioned endpoints for final island; include future heated WBs."""
from or_base import *
def bandO(z):
    tag,n,m,p,r,x,w,*tail=z.split('.')
    n,m,p,r,x,w=map(int,(n,m,p,r,x,w))
    # c unspent, h spent major, f spent normal, j pure attack
    # e total spent, b spent non-pure, l pure ongoing, a universal
    u,y,gr,ws,eh,step,hld,spin=(list(map(int,tail))+[0]*8)[:8]
    step=step or 1
    u=u or (max(185,105+p) if tag in 'cbj' else (max(240,160+p)if tag in 'ae'else 160+p))
    y=y or 2915
    hld=hld or 15
    # leave future WBs open for all
    base=tp.br.track('A',p,n,r,m,start=2911,end=y,cap=w,x=x-3800,lock=w,v0=u*60,hold=hld)
    s=base.source
    s=chan.inject(s,f'a.r={6*w};a.l={6*w};',f'a.r={6*(eh or 5000)};a.l={6*w};')
    s=chan.inject(s,f'a.wr[j]={6*w},a.wl[j]={6*w}',f'a.wr[j]={6*(eh or 5000)},a.wl[j]={6*(w if ws<0 else ws)}')
    s=chan.inject(s,'a.refund=12;a.grace=5;',f'a.refund=12;a.grace={gr};')
    if tag=='c':
        s=chan.inject(s,'for(int c=0;c<=1;c++)','for(int c=1;c<=1;c++)')
    elif tag!='a':
        s=chan.inject(s,'for(int c=0;c<=1;c++)','for(int c=0;c<=0;c++)')
    if tag in 'cfhj':
        s=between(s,'            for(int q:{U,B,L,T}', '#ifndef PROFILE','        }\n    }\n}\n')
    if tag in 'cbfh':
        s=chan.inject(s,'a.attack=18;','a.attack=0;')
    if tag in 'cb':
        s=chan.inject(s,f'a.high={hld};','a.high=0;')
    if tag=='b':
        s=chan.inject(s,'for(int q:{U,B,L,T})','for(int q:{B,L})')
    if tag in 'hj':
        s=chan.inject(s,'put(q,a);Sky w=a;w.mark=1;put(q,w);','put(q,a);')
    s=bounceK(slopeV(s))
    if step>=2:s=tp.guardY(s,step-1)
    return n,m,compactY(s),tp.br.terrain(),None
if __name__=='__main__':
    for v in sys.argv[1:]:apiO(v,bandO)
~~~~~~

<a id="src-or-dates-py"></a>
## or_dates.py

[回到本节](README.md)

~~~~~~python
"""Price requirements, indexed by first rise, current inventory and
the last paid transfer from the car. All times count bodily updates."""
from or_receipt import *
import math
from fractions import Fraction as Fr
DT=Fr(4473933,1<<28)
DX,VX=coalsH()
def heightO(s):return tp.br.height(s)
def gateO():
    # Recompute the parent upper-zone interface and earlier no-lift dates.
    arch=tt.referenceY()
    prefix=tt.coldScheduleY()
    need(arch['arms'][0][:2]==['A130_20_10',20] and prefix['first']==[34,39,44],'entry')
    # Actual b through the last upward crossing gamma in the ordinary case.
    # At most 3 in a non-pure (nonrequest) update; 4.001 in a pure directional dash.
    def generic(t):return 2801001+3000*t+1001*min(t,10)
    def fresh(t,j):
        p=t-1-j
        need(p>=0,'request before directional')
        return 2801002+3000*min(26,p)+2001*max(p-26,0)+4001*j
    def seek(f,a=0):return next(t for t in range(a,45) if f(t)>=2869000)
    rows=[]
    def lift(label,i,price):
        n=CO[label][1].split('.')
        ticks=int(n[0] if label=='permit' else n[2])
        need(price+ticks+1>=82,'thin '+label)
        rows.append([label,i,price,ticks+1])
    lift('bank',-1,seek(lambda t:2801001+3000*t))
    for letter in ['spent','permit','drift']:lift(letter,0,seek(generic))
    for j in range(1,11):
        lift('ray' if j==1 else 'ray2' if j<=4 else 'ray5' if j<=7 else 'ray8',
             j,seek(lambda t:fresh(t,j),j+1))
    # A cold old WB can still be in a crossing with an active command.
    need(7+14<23 and 7+14-20<=5 and 18-10<=9,'prior jump/attack')
    # A high then a final alpha rules itself out even after renewal.
    need(2944-8-5*5>2910 and 44+7+1+30>80,'first board')
    # Unlifted but geometry-sensitive between gamma and alpha:
    # P_(a+7+p) carries the geometry used on the next player update.
    scans=[]
    for p in range(31):
        top=2840+DX[p]
        if top+3<2869:continue
        gap=(2911-top-4)*1000
        n=(gap+4000)//4001
        need(p>=18 and p+7+n>=36,'cost of passive geometry')
        scans.append([p,top,p+7,n,p+7+n])
    need(min(r[-1]for r in scans)==36,'tight passive case')
    return dict(cross=rows,first=prefix['first'],scan=scans,root=arch['arms'][0])
def spansO():
    import struct
    def f(v):return struct.unpack('f',struct.pack('f',v))[0]
    dt=f(.0166667)
    need(Fr(dt)==DT,'exact step')
    def span(x):
        x=f(x);i=0
        while x>0:
            x=f(x-dt);i+=1
        return i
    return [span(x) for x in (.1,.16,.25,.5,.3,.06)]
def timingsO():
    # no return displacement enters the part used for X.  The selection
    # of a seam by the chapter controller and the camera are orthogonal.
    need(spansO()==[6,10,15,30,18,4],'slots')
    need(DX[:5]==[0,0,0,1,1] and len(DX)==len(VX)==31 and DX[30]==64,
      'motor time')
    need(DX==sorted(DX) and VX==sorted(VX) and
         max(y-x for x,y in zip(DX,DX[1:]))<=4,'ramp')
    # A qualifying body must leave all interference before alpha.
    # Even an immediate passenger at the first poll does not return
    # by S_66. The final V uses alpha<=a+51, well before its return.
    need(1+8+30+30>66 and 1+8+30+30>51 and
         2826+1+(74-66)*10<2911,'reversal too late')
    rows=[];early=[]
    for p in range(3,31):
        if DX[p]==DX[p-1]:continue
        t=p+7;d=p-2
        level=2840+DX[p]
        warm=min(130,VX[p])
        # Price a final departure from the low domain. Include the
        # possibility of the high order from a much earlier launch.
        drop=(level-42-2791+9)//10
        m=heightO(max(185,160+warm))
        def after(z):return m*z+max(0,4001-m)*min(z,10)
        low=next(j for j in range(80) if after(j)>=119000)
        # Deliberately do not restrict the number of pure updates in H.
        step=max(m,4001)
        east=(84000+step-1)//step
        need(t+drop+low>=43 and low+drop>=26,'lower reset')
        need(t+12+east>=43 and east+12>=26,'side reset')
        rows.append([p,t,d,level,warm,drop,low,east])
        # No refill after taking a V transfer, up to and including the
        # final V source. A future first high contact must use the
        # same chronology as in the old expensive-V proof.
        h=1000*(level+2)
        for j in range(1,39-t):
            h=upstairs.bonus(h)+max(4001,m)
            if h>=2944000:
                need(t+j+7>37,'board then car')
            # If a renewed low boost comes after a downward passage,
            # let s be the next supply. Before that one every motion
            # must pay its own rise, and the S_s mover has not yet moved.
            s=t+j
            if s<=37:
                fall=(level-42-2744+9)//10
                if j>=fall:
                    need(2744+5*(j-fall)<2798+DX[s-8],'floor then car')
                early.append([t,s,fall,h])
    need([i[2] for i in rows]==[1]+list(range(3,29)),'positive travel')
    # Fall first, then traverse the optical line. The allowance at
    # alpha covers all old high responses even when they stay fast.
    need(11+14<26 and 10+12+21==43 and (43+30)==73,'absolute expiry')
    return dict(clock=rows,early=early,geometry=tt.referenceY()['slats'])
def cleanO():
    prices=gateO()
    return prices,timingsO()
if __name__=='__main__':
    print(gateO()['cross'])
    t=timingsO()
    print(len(t['early']),t['clock'][:2],t['clock'][-1])
~~~~~~

<a id="src-or-deep-py"></a>
## or_deep.py

[回到本节](README.md)

~~~~~~python
"""Last ascent at the two bare walls below the slat. Only use where car leases expired."""
from or_cold import *
def deepO(code):
    letter,level,n,m,*args=code.split('.')
    step,age,hi,top,stock,attack,late=(list(map(int,args))+[0]*7)[:7]
    level,n,m=map(int,(level,n,m))
    ty=dict(c='K',e='E',f='E',j='U',h='U',a='A',d='E')[letter]
    hi=hi or (120 if letter=='d' else 170)
    top=top or (4 if letter in 'ja' else 2)
    z=tp.br.track(ty,0,n,0,m,start=level,end=level+top,cap=5000,x=48,lock=5000,v0=hi*60,hold=14,low=age or 1)
    s=z.source
    if ty=='E':s=between(s,'            for(int q:{U,B,L,T}', '#ifndef PROFILE','        }\n    }\n}\n')
    if step>=1:s=bounceK(slopeV(s))
    if letter in 'hj':
        s=chan.inject(s,'for(int q:{U,B,L,T})','for(int q:'+('{U,T}' if letter=='j' else '{B,L}')+')')
    if letter in 'dhf':
        s=chan.inject(s,'a.attack=18;a.extra','a.attack=0;a.extra')
    if letter in 'dh':
        s=chan.inject(s,'a.high=14;','a.high=0;')
    if step>=2:s=tp.guardY(s,step-1)
    return n,m,compactY(s),tp.br.terrain(),None
if __name__=='__main__':
    for v in sys.argv[1:]:apiO(v,deepO)
~~~~~~

<a id="src-or-falsify-py"></a>
## or_falsify.py

[回到本节](README.md)

~~~~~~python
"""Break permissive upper bounds. A counterexample returned here is
not a playable trajectory, only a sensitivity of the certificate."""
from or_probe import *
FAILS={'withoutAge':('ray8',deepO,'j.2869.60.0.1.1'),
       'poolPressure':('n17to17',laneO,'n.12.22'),
       'freeTurn':('c17to18',laneO,'c.17.18.62.0.325')}
def challengeO(k,run=False,write=False):
    p=OR/(k+'.json')
    intact,produce,code=FAILS[k]
    horizon,m,s,b,opt=produce(code)
    q=redH(s)
    need(not opt and digestH(q.encode())!=sh(OA/(intact+'.cpp')),'changed task')
    old=read(OA/(intact+'.entry.json'))
    need(old['n']==horizon and old['m']==m and old['world']==digestH(b.encode()),'comparison')
    if run:
        with tempfile.TemporaryDirectory(dir=OP)as root:
            folder=Path(root)
            inp=folder/'grid';inp.write_bytes(b.encode())
            prog=chan.hall.compile(folder,q)
            try:
                wsl(prog,inp,str(horizon),str(m),'0','-','-',timeout=500)
            except subprocess.CalledProcessError as ex:
                need(ex.returncode==5 and ex.stderr.startswith('failed clearance '),'not a valid negative')
                lines=ex.stdout.splitlines()
                a=ex.stderr.split()
                need(int(a[2])==len(lines)+1 and a[3:]==['0','1'],'first threatened update')
                replay=dict(day=int(a[2]),k=k,raw=ex.stderr,tail=lines[-1],
                      tr=digestH(ex.stdout.encode()),program=digestH(q.encode()))
                keep(p,replay,write)
            else:raise ValueError('claim robust on '+k)
    t=read(p)
    need(k==t['k']and t['day']<=horizon and t['raw']==f"failed clearance {t['day']} 0 1\n"
      and t['program']==digestH(q.encode()) and int(t['tail'].split()[0])+1==t['day'],'recheck')
    return [k,intact,code,t['day'],sh(p)]
if __name__=='__main__':
    mode,*keys=sys.argv[1:]
    for k in keys:print(challengeO(k,mode!='read',mode=='mark'),flush=True)
~~~~~~

<a id="src-or-fan-py"></a>
## or_fan.py

[回到本节](README.md)

~~~~~~python
"""Last high arch. A budget with no full secondary lease; Q/E and charged groups separate."""
from or_audit import *
from or_cross import bandO
FA={
    'melt':(bandO,'a.29.0.130.-15.3860.5000.290.2915.5.-1'),
    'arch':(bandO,'a.29.0.0.0.3860.5000.170.2915.5.-1'),
    'archStock':(chargeO,'c.36.0.1.1'),
    'archBare':(chargeO,'e.36.0.1.1'),
    'archUp':(chargeO,'j.36.1.3.1'),
    'archDiag':(chargeO,'h.36.0.1.1')
}
def fanO(k):return customO(k,FA[k])
if __name__=='__main__':goO(sys.argv[1:],fanO)
~~~~~~

<a id="src-or-last-py"></a>
## or_last.py

[回到本节](README.md)

~~~~~~python
"""Two-clock envelope. Last nonzero car supply. No carriage after supply.
Ambient geometry continues moving on the true schedule in all histories.
"""
from or_motor import *
def trimO(s,e):
    return s
def afterO(z):
    n,m,w,start,end,*tail=map(int,z.split('.'))
    flags,stock,rate,opt,hs,gate,ver,shift=(tail+[0]*8)[:8]
    if len(tail)<2:stock=2
    need(1<=start<=end<=28 and n>=end,'calendar')
    ceiling=min(coalsH()[1][end+2],130)
    s=tp.br.track('A',ceiling,n,end+10,m,start=2792,end=2796,cap=w,x=300,lock=w).source
    s=resetO(s)
    s=dispatchO(s,w,stock,start,end,flags,rate)
    s=between(s,'    if(x<300||!press||y>former+44||y<crest)return;', '}\nvoid drive(){')
    s=mx.overlay(s,[('    if(y>248)return;', '''    if(y>248)return;
    if(x<=124&&y>=220)return;'''),
      ('a.heat=press;a.fuel=11;', 'a.u=max<int>(a.u,YS*min(290,160+rate));'),
      ('    if(!rock(x,y)){\n        Sky b=z;', '    if(!rock(x,y)){\n        Sky b=z;')])
    # the aerial corridor is required at every such horizon
    s=chan.inject(s,'    if(1000*(g+1)<cost[day])return;', '''    if(1000*(g+1)<cost[day])return;
    int r=stopAt-day;
    if(y>129&&(r<=21 || g+1+5*(r-21)<2911))return;''')
    if hs>0:s=tp.guardY(s,hs)
    s=bounceK(slopeV(s))
    return n,m,compactY(s),tp.br.terrain(),None
if __name__=='__main__':
    for v in sys.argv[1:]:apiO(v,afterO)
~~~~~~

<a id="src-or-motor-py"></a>
## or_motor.py

[回到本节](README.md)

~~~~~~python
"""Change origin to first actual nonzero vertical-car supply.
Regenerate all feasible pickup days; re-seed independently of prior motion.
X and Y use global offsets 3800,3040. Ejection issues charged separately.
"""
from or_base import *
def resetO(s,step=1):
    # geometries for day d=P_(a+10+d), before player acts
    dist,vel=coalsH()
    s=mx.overlay(s,[
     ('bool blank;',f'''bool blank;
constexpr int miles[]={tp.br.cpp(dist)},rates[]={tp.br.cpp(vel)};
int crest=200,former=200,press=0,rate=0;'''),
     ('    for(int b=(y-h0+24)', '''    if(x>300&&x<332&&y>crest&&y-h0<crest+32)return true;
    for(int b=(y-h0+24)'''),
     ('    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){','''}
void calendar(int d){
    int j=clamp(d+2,0,30);
    former=crest;crest=200-miles[j];
    rate=min(130,rates[j]);
    press=former==crest?0:rate;
    if(d>0&&former==crest)return;
    for(bool b:{false,true})for(int y=(d?120:0);y<=(d?248:H);y++)for(int x=4;x<W-3;x++){'''),
     ('        Meta &a=at(x,y);','        Meta &a=at(x,y);a=Meta{};\n        if(x>300&&x<332&&y==crest)a.poison=true;'),
     ('if(!t.floor||a.d<0||t.poison)continue;','if(!t.floor||a.d<0)continue;'),
     ('    Tank u,v;src=&u;dst=&v;launch();','    calendar(0);Tank u,v;src=&u;dst=&v;launch();'),
     ('        drive();','        calendar(day);drive();')])
    return s

def grantO(s):
    s=between(s,'constexpr int heat=','void after(')
    s=mx.overlay(s,[
        ('    void vx(int n)', '''    uint8_t heat,fuel,extraJump,stub[13];
    void vx(int n)'''),
        ('void nojump(){jump=half=high=0;', 'void nojump(){jump=half=high=extraJump=0;'),
        ('struct Triple{__m128i a,b,c;};','struct Triple{__m128i a,b,c,d;};'),
        ('_mm_max_epu8(v.c,w.c)}','_mm_max_epu8(v.c,w.c),_mm_max_epu8(v.d,w.d)}'),
        ('sizeof(Sky)==48','sizeof(Sky)==64'),('sizeof(Spot)==64','sizeof(Spot)==80'),
        ('if(i==2){p.high=14;p.vy(160*YS);p.u+=oldLift();p.tall();}', '''if(i==2){p.high=14;p.vy(160*YS);p.tall();}
    p.extraJump=p.heat;p.u+=YS*p.heat;'''),
        ('c.u=max(int(b.u),n+lease(n==160*YS?15:12));','''c.extraJump=p.extraJump;c.u=max(int(b.u),n+YS*p.extraJump);'''),
        ('s.u=45*YS+2+oldLift();','s.u=45*YS+2+YS*s.heat;'),
        ('if(oldLift() && a.d>=0)a.u=max<int>(a.u,oldLift());','if(a.heat&&a.d>=0)a.u=max<int>(a.u,YS*a.heat);'),
        ('    if(b.refund)b.reverse(130*XS);','''    if(!b.fuel)b.heat=0;
    else --b.fuel;
    if(b.refund)b.reverse(130*XS);''')])
    s=s.replace('array<uint64_t,6>','array<uint64_t,8>')
    z='z.vy(105*YS);z.u+=oldLift();z.jump=11;'
    need(s.count(z)==2,'both neutral')
    s=s.replace(z,'z.vy(105*YS);z.u+=YS*z.heat;z.extraJump=z.heat;z.jump=11;').replace('p.u+=oldLift();','')
    need('oldLift' not in s and 'lease('not in s,'no old')
    return s
def dispatchO(s,w,stock=2,start=1,end=28,variant=0,rate=0):
    # activation at nonzero d, in fixed post-movement geometry
    # do not initialize via a second real predecessor
    origin=tp.br.begin(2840,2840,x0=300,x1=324,vwest=w*6,veast=30000,heat=0,up=185*60,downward=240*60)
    origin=between(origin,'constexpr char entryType=','        if(rock(x,y))',f'''constexpr char entryType='W';
void launch(){{
    Sky emp{{}};emp.either();emp.freeX();emp.freeY();
    src->put(address(10,100,N,emp,0),emp,0);
}}
void incoming(){{
    blank=false;
    Sky seed{{}};seed.either();
    if(day<{end})firstTab.put(address(10,100,N,seed,1),seed,parent);
    if(!press||day<{start}||day>{end})return;
    for(int x=300;x<=324;x++)for(int y=crest;y<=crest+(x==300?42:0);y++){{
''')
    origin=mx.overlay(origin,[
        ('auto put=[&](int q,Sky b){src->put(address(x,y,q,b,0),b,0);};', '''a.heat=press;a.fuel=11;
        auto put=[&](int q,Sky b){bank(x,y,q,b);};'''),
        ('for(int j=0;j<4;j++)a.wr[j]=30000,a.wl[j]='+str(6*w)+';', 'for(int j=0;j<4;j++)a.wr[j]=30000;'),
        ('if(q==U)w.vy(240*YS);','if(q==U)w.vy(240*YS);\n                if(q==U||q==T){w.zap();w.vx(0);}'),
        ('for(int q:{U,B,L,T})','''Sky fresh=a;fresh.clk=0;fresh.zap();fresh.vy(0);put(F,fresh);
            for(int q:{U,B,L,T,D,S,R})'''),
        ('                put(q,w);','''                if(q==S||q==D)w.mark=1;
                if(q==D||q==R||q==S)w.u=0;
                put(q,w);''')])
    if stock<2:
        origin=chan.inject(origin,'for(int c=0;c<=1;c++)',f'for(int c={stock};c<={stock};c++)')
    if variant&1:origin=chan.inject(origin,'        a.attack=','        a.attack=').replace('a.grace=5;','a.grace=0;')
    if variant&2:origin=chan.inject(origin,'            Sky fresh=a;', '            if(c)continue;\n            Sky fresh=a;')
    if variant&4:origin=chan.inject(origin,'            a.charged=c;','            if(c)a.attack=a.high=0;\n            a.charged=c;')
    if variant&8:origin=chan.inject(origin,'            Sky fresh=a;', '            if(x==300)continue;\n            Sky fresh=a;')
    if variant&16:origin=chan.inject(origin,'        a.r=30000;', '        a.r=3600;')
    if rate:origin=chan.inject(origin,'        a.heat=press;',f'        if(cornerfee){{a.l={rate}*XS;}}\n        a.heat=press;'.replace('cornerfee','x==300'))
    s=between(s,'constexpr char entryType=', '#ifndef PROFILE',origin)
    end=s.index('#ifndef PROFILE')
    ins=s[s.index('void incoming()'):end]
    s=chan.inject(s,ins,'')
    # after record(), before launch, distinguish the fictitious continuing source
    s=chan.inject(s,'void drive(){',ins+r'''
void service(int x,int y,int q,Sky z){
    if(x==10){incoming();return;}
    use(z);
    if(!rock(x,y)){
        Sky b=z;
        if(rock(x,y,1))b.leg=0;
        if(b.i1||b.leg)bank(x,y,q,b);
    }
    if(x<300||!press||y>former+44||y<crest)return;
    for(int i=0;i<=former-crest;i++){
        if(rock(x,y-i))continue;
        Sky b=z;b.heat=max<int>(z.heat,press);b.fuel=11;
        if(rock(x,y-i,1))b.leg=0;
        if(!b.i1&&!b.leg)continue;
        b.freeY();
        bank(x,y-i,q,b);
    }
}
void drive(){''')
    s=mx.overlay(s,[
      ('bank(X(k),Y(k),phase(k),z.a);','service(X(k),Y(k),phase(k),z.a);'),
      ('        horizontal(X(k),Y(k),phase(k),z.a);','''        if(X(k)==10)lastTab.put(k,z.a,parent);
        else horizontal(X(k),Y(k),phase(k),z.a);'''),
      ('        vertical(X(k),Y(k),phase(k),z.a);','''        if(X(k)==10)dst->put(k,z.a,parent);
        else vertical(X(k),Y(k),phase(k),z.a);''')])
    return s

def climateO(z):
    n,m,w,*tail=map(int,z.split('.'))
    stock,start,end,flags,rate,opt,gamma,shut,skew=(tail+[0]*9)[:9]
    s=tp.br.track('A',130,n,10,m,start=2792,end=2796,cap=w,x=300,lock=w).source
    s=resetO(s)
    s=grantO(s)
    s=dispatchO(s,w,stock if tail else 2,start or 1,end or 28,flags,rate)
    s=mx.overlay(s,[('    if(y>248)return;', '''    if(y>248)return;
    if(x<=124&&y>=220)return;'''),
     ('    req(x>=44&&x<=333&&y>=12,"top");','    req(x>=44&&x<=333&&y>=12,"top");')])
    s=between(s,'    constexpr int cost[]={', '    census(0,x);',f'''    constexpr int cost[]={tp.br.cpp(tp.br.upto(n,130,55))};
    const int remaining=crest-136;
    if(1000*(g+1+remaining)<cost[day])return;
    const int r=stopAt-day;
    if(y>129&&(r<=21 || g+1+remaining+5*(r-21)<2911))return;
''')
    s=chan.inject(s,'if(day>4&&abs(b-x)>6)', 'if(day>4&&abs(b-x)>6)')
    s=bounceK(slopeV(s))
    return n,m,compactY(s),tp.br.terrain(),None
if __name__=='__main__':
    for v in sys.argv[1:]:apiO(v,climateO)
~~~~~~

<a id="src-or-pilot-py"></a>
## or_pilot.py

[回到本节](README.md)

~~~~~~python
"""West duty at the last entry to the fan."""
from or_base import *
def pilotO(code):
    *c,sty=code.split('.')
    return sourceO('.'.join(c),int(sty))
if __name__=='__main__':
    for a in sys.argv[1:]:apiO(a,pilotO)
~~~~~~

<a id="src-or-probe-py"></a>
## or_probe.py

[回到本节](README.md)

~~~~~~python
"""Inputs alone select all witnesses. No imported state crafted to match a bound."""
from or_wake import *

def invoiceO(replay=False,write=False):
    raw=ROOT/'host_port'/'hawser'
    key=raw/'control.json';source=raw/'roots.gz'
    i,w=read(key)['elevator18.head']
    start,_,_,songs=json.loads(gzip.decompress(source.read_bytes()))[i]
    need(i==86 and start==2659 and len(songs)==18,'prefix')
    head=g.join(songs,enter_after_last=True)
    q=g.sim.expand(w)
    need(len(q)==88 and q[74:77]==['L,J','R,G,K','R,K'],'trigger')
    hp=g.sim.compress(q[:76])
    suite=[['pulse',w],['release',g.sim.compress(q[:75])+['18,L']]]
    for day in range(9,39):
        tail=hp+[f'{day},R,G']
        suite.extend([[f'side{day}',tail],[f'kick{day}',tail+['1,L,J']]])
    t=OR/'samples.json'
    if replay:
        # split only for memory; every movie starts at the original chapter input.
        rows=[]
        for j in range(0,len(suite),16):
            batch=suite[j:j+16]
            movies=g.runs([dict(inputs=head+buttons,time=True,player=True,stop_on_room=False,track=['ZipMover'])
                            for tag,buttons in batch])
            for (tag,k),r in zip(batch,movies,strict=True):
                frame=r['frames'][-1];p=r['player'];pos=p['Position']
                car=r['tracked']['Celeste.ZipMover@12a#6'][-1]
                need(r['stop']=='done' and r['times'][2862]==2659*170000 and car[0]==frame[0],'time '+tag)
                rows.append([tag,k,r['times'][-1]//170000,-car[2],pos,p['movementCounter'],frame[3:7],p['currentLiftSpeed'],
                                 p['lastLiftSpeed'],p['Stamina']])
        keep(t,rows,write)
    need(sh(t)=='74e0e0285a4477b7ef4926f852f86730a6a22336af6c820168b577bcaceda041','first observations')
    rows=read(t)
    need([r[:2] for r in rows]==suite,'protocol')
    idx={r[0]:r[2:] for r in rows}
    def quote(row):
        day,top,pos,sub,v,now,old,stamina=row
        x,g0=pos[0],-pos[1]
        need(-.5<=min(sub)and max(sub)<=.5,'residual')
        return [x,g0,*v]
    first=idx['pulse']
    need(first[0:2]==[2744,2842]and first[2]==[4106,-2842] and first[5][1]<-40 and
             first[4][2]=='Normal' and idx['release'][1]==2840,'real contact')
    uncapped=[day for day in range(9,39) if abs(idx['kick'+str(day)][4][1]+105-idx['side'+str(day)][6][1])>=.001]
    need(uncapped==list(range(21,39)),'first incorrect prediction must still be visible')
    pos=[];holes=[];bottom=2840
    for day in range(9,39):
        d=day-9
        side=idx['side'+str(day)];kick=idx['kick'+str(day)]
        x,gy,vx,vy,state,stock=quote(side);tick=side[0];speed=side[5][1]
        j=min(30,day-7)
        now=2840+DX[j]
        need(side[1]==now and tick==2732+day and x==4100 and gy==now-13 and state=='Climb' and
            not vx and not vy and not stock,'side'+str(day))
        need(kick[0]==tick+1 and kick[4][0]==-130 and kick[4][2]=='Normal' and
             abs(kick[4][1]-(max(-130,side[6][1])-105))<.001,'peel')
        if now!=bottom:
            need(d>=1 and d+2==j and -VX[j]<=speed<0 and side[6]==side[5] and
                    105+min(130,VX[j])+.001>=-kick[4][1],'real grant')
            pos.append([d,j,x,gy,now,round(-speed*1000),round(-kick[4][1]*1000)])
        else:
            need(not speed,'zero movement')
            holes.append(day)
        bottom=now
    need(len(pos)==27 and holes==[9,11,38] and idx['kick9'][4][1]==-105 and
          idx['kick10'][4][1]<-131 and idx['kick11'][4][1]<-131 and idx['kick37'][4][1]==-235,
          'empty vs paid and held')
    return dict(inputs=len(suite),post=pos,still=holes,top=quote(first),
       sources=[sh(f) for f in (key,source,g.START,g.EXE,t)],body=digestH(json.dumps(head).encode()))
if __name__=='__main__':
    k=invoiceO(True,'write'in sys.argv)
    print(k['inputs'],len(k['post']),k['post'][0],k['post'][-1],k['top'])
~~~~~~

<a id="src-or-pure-py"></a>
## or_pure.py

[回到本节](README.md)

~~~~~~python
from or_deep import *
def pureO(s):
    n,m,w,a,h,t=map(int,s.split('.'))
    n,m,c,b,_=deepO(f'e.2869.{n}.{m}.{t}.1.170.2')
    c=mx.overlay(c,[('a.r=30000;a.l=30000;',f'a.r={w*6};a.l={w*6};'),
     ('for(int j=0;j<4;j++)a.wr[j]=30000,a.wl[j]=30000;','a.zap();'),
     ('a.attack=18;a.extra',f'a.attack={a};a.extra'),
     ('a.high=14;a.half',f'a.high={h};a.half'),
     ('put(q,a);Sky w=a;w.mark=1;put(q,w);','put(q,a);')])
    return n,m,c,b,None
if __name__=='__main__':
    for v in sys.argv[1:]:apiO(v,pureO)
~~~~~~

<a id="src-or-receipt-py"></a>
## or_receipt.py

[回到本节](README.md)

~~~~~~python
"""Independent billlets for the last grant by the vertical ZipMover.
Use 62 only after accounting for the 10 prior updates (a, S slots).
"""
from or_stride import *
from or_fan import *
def narrowO(text):
    n,m,s,b,z=towerO(text)
    if text[0]=='n':
        s=chan.inject(s,'if(q==S||q==D)w.mark=1;', 'if(q==S)w.mark=1;')
        need('if(q==S||q==D)w.mark=1;' not in s,'downward tag')
    return n,m,s,b,z

def laneO(k):
    tag,lo,hi,*t=k.split('.')
    n,m,s,b,z=narrowO(k)
    need(n==62 and int(lo)<=int(hi),'time range')
    return n,m,s,b,z
def windowsO(group,days,controls=''):
    lo=1;r={}
    for hi in days:
        k=group+str(lo)+'to'+str(hi)
        need(hi>=lo,'dates')
        r[k]=(laneO,f'{group}.{lo}.{hi}'+controls)
        lo=hi+1
    need(lo==29,'end')
    return r
CWA=windowsO('c',[5,8,11,14,16,18,20,23,28])
NWA=windowsO('n',[6,10,12,14,16,17,18,19,20,21,24,26,28])
HWA=windowsO('h',[7,10,12,15,19,24,28])
UWA=windowsO('u',[7,11,18,28])
AWA=windowsO('a',[7,11,18,28])
WAVES=CWA|NWA|UWA|AWA
def receiptO(k):
    return customO(k,WAVES[k])
if __name__=='__main__':goO(sys.argv[1:],receiptO)
~~~~~~

<a id="src-or-split-py"></a>
## or_split.py

[回到本节](README.md)

~~~~~~python
"""Vertical-lease axis distinct from horizontal authority."""
from or_last import *
def splitO(z):
    tag,n,m,w,l,h,*tail=z.split('.')
    n,m,w,l,h=map(int,(n,m,w,l,h))
    grace,hi,opt,cap,feature,gate,leg=(list(map(int,tail))+[0]*7)[:7]
    stock=int(tag=='c')
    n,m,s,b,z0=afterO(f'{n}.{m}.{w}.{l}.{h}.0.{stock}.0.0.{hi}')
    if tag in 'chba':
        s=between(s,'            Sky fresh=a;', '        }\n    }\n}\n\nvoid service')
    if tag in 'chbn':
        s=chan.inject(s,'a.attack=a.extra=a.i2=18;', 'a.attack=0;a.extra=a.i2=18;')
    if tag in 'cnb':
        s=chan.inject(s,'a.high=15;a.half','a.high=0;a.half')
        s=chan.inject(s,'160+rate','105+rate')
        if tag=='n':
            s=chan.inject(s,'for(int q:{U,B,L,T,D,S,R})','for(int q:{B,L,D,S,R})')
    if tag in 'hua':
        s=chan.inject(s,'put(q,a);Sky w=a;w.mark=1;put(q,w);','put(q,a);')
        if tag=='u':
            s=chan.inject(s,'for(int q:{U,B,L,T,D,S,R})','for(int q:{U,T})')
            s=between(s,'            for(int q:{N,C})', '            for(int q:{U,T})')
    s=chan.inject(s,'a.refund=12;a.grace=5;',f'a.refund=12;a.grace={grace};')
    if cap:
        s=chan.inject(s,'a.r=30000;a.l=',f'a.r={6*cap};a.l=')
        s=chan.inject(s,'a.wr[j]=30000;',f'a.wr[j]={6*cap};')
    if opt:
        s=chan.inject(s,'    if(day<=6)key|=', '''    if(ph==2||ph==0){
        key|=K(min(31,(a.l<=0?0:(a.l+119)/120)))<<42;
    }
    if(day<=6)key|=''')
    return n,m,s,b,z0
if __name__=='__main__':
    for v in sys.argv[1:]:apiO(v,splitO)
~~~~~~

<a id="src-or-stride-py"></a>
## or_stride.py

[回到本节](README.md)

~~~~~~python
"""Three stock cases under one bright-source clock. Extra cold WB bits
are allowed for the complete duration, not upgraded to heated jumps."""
from or_split import *
def towerO(code):
    tag,start,end,*tail=code.split('.')
    t,m,w,flags,cap,bias=(list(map(int,tail))+[0]*6)[:6]
    z=tag[0];n=t or 62;l,h=map(int,(start,end))
    w=w or dict(c=250,n=325,h=250,a=170,u=170)[z]
    n,m,s,b,v=splitO(f'{z}.{n}.{m}.{w}.{l}.{h}.5.0.0.{cap}')
    if z in 'cn':
        # k is introduced only by the initial state extension: no spring
        # renewal in our domain. Remove its older, stronger nominal 185.
        s=mx.overlay(s,[
          ('a.high=0;a.half=11;', 'a.high=0;a.half=11;a.kick=15;'),
          ('n+lease(n==160*YS?15:12)', 'n+(n==185*YS?0:lease(n==160*YS?15:12))'),
          ('c.d=min(int(b.d),-n);','c.d=min(int(b.d),n==185*YS?-160*YS:-n);')])
    if flags&1:
        s=chan.inject(s,'    if(day<=6)key|=',r'''    if(y>=76&&!dash(q))key|=K(a.jump>0)<<57;
    if(day<=6)key|=''')
    if flags&2:
        s=chan.inject(s,'    if(day<=6)key|=',r'''    if(y>=90&&!dash(q))key|=K(a.l>200*XS)<<56;
    if(day<=6)key|=''')
    return n,m,s,b,v
if __name__=='__main__':
    for v in sys.argv[1:]:apiO(v,towerO)
~~~~~~

<a id="src-or-wake-py"></a>
## or_wake.py

[回到本节](README.md)

~~~~~~python
"""Geometry and extremal inequalities for the west-moving tail at last supply."""
from or_dates import *
def clearanceO():
    gx=upstairs.geo_apex()
    need(gx['entries']==1325 and gx['solid']==digestH(tp.br.terrain().encode()),'grid')
    # West-adjacent walls in static solids over the entire upper arm.
    bounds=[]
    for h in [6,11]:
        edges=set();count=0
        for g0 in range(2736,3020):
            xs=[x for x in range(3828,4141) if atW(x,g0,h)]
            need(xs and max(xs)<=4132 and (g0+h<=2808 or max(xs)<=4124),'right')
            for x in xs:
                count+=1
                if not atW(x-1,g0,h):
                    edges.add(x)
                    need(x<=4084 and (x<=3916 or g0>=2926),'deposit')
                if x>=4100:
                    need(atW(x-3,g0,h) and atW(x-5,g0,h),'no z')
                    if g0<=2912:
                        if not atW(x+1,g0,h):need(x in (4124,4132),'right slide')
                        if g0>=2792:
                            need(atW(x,g0-1,h),'no static floor')
                if x>=4095 and g0<=2916:
                    need(3916<x-5,'horizontal footprint')
            if 2863<=g0<=2877:
                need(xs==list(range(3852,4125)),'gamma opening')
            # gap cannot be lifted by reaching left or right from below
            if 2865<=g0<=2868:
                for x in xs:
                    for i in (-2,-1,1,2):
                        need(atW(x+i,g0,h)==atW(x+i,g0+4,h),'lip')
        bounds.append([h,count,sorted(edges)])
    # Support strip and genuinely-overlapping probe windows
    count=[0,0];tops=[]
    for p in range(3,31):
        if DX[p]==DX[p-1]:continue
        a,b=2840+DX[p-1],2840+DX[p]
        xs=set();lo=b;hi=b-42
        for h in [6,11]:
            for x in range(4098,4134):
                for y in range(a-43,b+1):
                    if not atW(x,y,h):continue
                    overlap=4100<x<4132
                    if overlap and y<a and y+h>a-32:continue
                    side=(x in (4100,4132) and y<a and y+h>a-32)
                    under=(overlap and y==a)
                    pushed=(overlap and y<b and y+h>b-32)
                    if not (side or under or pushed):continue
                    yy=b if pushed else y+b-a
                    need(x==4100 and b-42<=yy<b or 4100<x<=4124 and yy==b,'last post')
                    need(y<=b-1 and all(atW(x,u,h) for u in range(y,yy+1)),'safe sweep')
                    need(yy+h<=2915 and y>=2798,'rise')
                    xs.add(x)
                    lo=min(lo,yy);hi=max(hi,yy)
                    count[int(side)]+=1
        need(xs==set(range(4100,4125)) and (lo,hi)==(b-42,b),'pulse coverage')
        tops.append([p,b,len(xs),lo,hi])
    need(3949<=4095-5 and all(atW(x,y,h)for x in range(3917,4101) for h in (6,11)
                       for y in range(2688,2926)),'full corridor')
    return dict(geometry=gx,bounds=bounds,top=tops,contacts=count)
def speedsO():
    # At least v * dt minus a single residual over a free west tail.
    # The small extra subtraction is deliberately more than float error.
    def width(v,n):return v*DT*n-Fr(n,2**14)-1
    def needw(v,n):return [v,n,str(width(v,n)),math.floor(width(v,n))]
    # Adjacency while storing west, or just making the deposit: the
    # *next* update cannot start in the eastern strip with that store.
    need(4084+7+7<4100 and 3916+16+7+2*8<3960,'old west')
    need(2817+11*9<2926 and 325*Fr(1201,1000)*DT < 7,'no heavy side')
    need(24>1000*DT+5+1 and width(950/Fr(1201,1000),1)>8,'wall trigger')
    need(1000-41>950 and 4132-4124==8 and width(170,1)>0,'trigger')
    # If all last seven west sprints are fast, not even the entire
    # above-car runway can hold them. Possible F0 update costs zero X.
    need(7<12 and width(285,6)>23 and width(210,7)>23,'ray')
    # A second grace/ground +40 must be purchased again.
    need(105>6*Fr(15001,1000) and Fr(15001,1000)*21*DT+1<2917-2904,'six')
    need(Fr(105,2)>3*Fr(15001,1000) and width(285,6)>23,'after super')
    # In the last nine paid reads no ground refill can be followed
    # by a return from the high slat to P_s before a V shove.
    need(2944-2906>9*Fr(4001,1000)+1 and 2944-2903>9*Fr(4001,1000)+1+3,'stock recency')
    need(2744+9*5<2798 and 2798>2744+13*Fr(4001,1000),'no low refill')
    need(9+6>11 and 11-6==5 and 9-5==4,'super reach')
    # On the above-car tail, seven steps back cannot reach a slat.
    # A charged super in that tail can follow its last refill by at
    # most five updates. Slow fall after a cancelled jump is insufficient.
    need(2903+7*5+3+1<2944 and 5*5+3+7<41,'charged super')
    need(Fr(15001,1000)*21*DT+1<7 and 7+6>11,'old super')
    # One old marker, plus a new marker at most once in eleven.
    run=[Fr(1201,1000)**2*(325+41*i)*DT+Fr(1,2**14) for i in range(1,12)]
    need(sum(run)+1<4095-3924 and 2826+1+11*8<2926 and 4100-5>=4095 and 2798-11*10>=2688,'last H')
    need(11<12 and 130<170 and 325-40==285 and 250-40==210,'bounds')
    return dict(width=[needw(v,n) for v,n in [(285,6),(210,7),(250,6),(170,1)]],
                gap=23,west=[str(x)for x in run],cross=str(sum(run)+1))
if __name__=='__main__':
    q=clearanceO()
    print(q['contacts'],q['bounds'])
    print(speedsO()['width'])
~~~~~~

<a id="src-rules-lean"></a>
## Rules.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace Oriel

/- Concretization is a relation. No equality of wallets, views or values is used.
   The abstract dynamics may change with the absolute phase of the motor. -/
theorem invoices {S L : Type} {s : S} (ok : S → Nat → Prop)
    (rel : S → L → Prop) (minCost : L → Nat) (need : Nat)
    (h : ∀ l c, rel s l → ok s c → minCost l ≤ c)
    (cover : ∃ l, rel s l ∧ need ≤ minCost l) :
    ∀ c, ok s c → need ≤ c := by
  obtain ⟨l,r,b⟩ := cover
  exact fun c p => Nat.le_trans b (h l c r p)

theorem sameDay {S L : Type} (inBox : S → L → Prop) (reach : Nat → S → Prop)
    (read : Nat → L → Prop) (i : Nat) (init : ∀ x, reach i x → ∃ j, read i j ∧ inBox x j)
    (step : ∀ d, i ≤ d → (∀ x, reach d x → ∃ j, read d j ∧ inBox x j) →
      ∀ y, reach (d+1) y → ∃ k, read (d+1) k ∧ inBox y k) :
    ∀ n x, reach (i+n) x → ∃ j, read (i+n) j ∧ inBox x j := by
  intro n
  induction n with
  | zero => exact init
  | succ n ih => exact step (i+n) (by omega) ih

theorem laterSource {S : Type} (enter : Nat → S → Prop) (finish : S → Nat → Prop)
    (date toll : Nat) (x : S) (p : enter date x) (q : finish x toll)
    (c : ∀ d s t, enter d s → finish s t → 63 ≤ d+t) :
    73 ≤ 10+date+toll := by
  have v := c date x toll p q
  omega

theorem occupy (r k : Nat) (hyp : r ≤ k+80)
    (z : Nat) (renew : k+44 ≤ z) (a : Nat) (drop : z+8 ≤ a)
    (tail : a+30 ≤ r) : False := by omega
theorem chronology (r k a L : Nat) (bad : L+r ≤ 195)
    (early : 100 ≤ L) (lower : 115 ≤ L+k) (live : 123 ≤ L+a) :
    r ≤ 95 ∧ r ≤ k+80 ∧ r ≤ a+72 := by omega

-- At gamma a newly paid upward ray cannot use its future age in the preceding part.
def coast (t : Nat) : Nat := 3000*min 26 t + 2001*(t-26)
def spent (t : Nat) : Nat := 2801001 + 3000*t + 1001*min t 10
def height (q j : Nat) : Nat := 2801002 + coast q + 4001*j

theorem stored (m n : Nat) (v : 2869000 ≤ 2801001+3000*m) (p : 59 ≤ n) :
    82 ≤ m+n := by omega
theorem normal (m n : Nat) (v : 2869000 ≤ spent m) (p : 62 ≤ n) :
    82 ≤ m+n := by unfold spent at v; omega
theorem ray (q j n : Nat) (a : 1 ≤ j) (b : j ≤ 10) (z : 2869000 ≤ height q j)
    (c : 58 ≤ n) (d : 2 ≤ j → 59 ≤ n) (e : 5 ≤ j → 60 ≤ n)
    (f : 8 ≤ j → 61 ≤ n) : 82 ≤ q+1+j+n := by
  unfold height coast at z
  omega

-- Runway constraints after checking the geometry and sign of motion.
theorem noWestDeposit (x shift : Nat)
    (h : (x ≤ 4084 ∧ shift ≤ 14) ∨ (x ≤ 3916 ∧ shift ≤ 39)) :
    x+shift < 4100 := by omega
def crosses (v n : Nat) : Prop :=
    (23+1)*268435456+n*16384 < v*4473933*n
theorem sixCost : crosses 285 6 := by unfold crosses; decide
theorem sevenCost : crosses 210 7 := by unfold crosses; decide
theorem noRunway (v n x y : Nat) (c : crosses v n)
    (left : 4101 ≤ y) (right : x ≤ 4124) (west : y ≤ x)
    (move : v*4473933*n ≤ (x-y+1)*268435456+n*16384) : False := by
  have a : x-y+1 ≤ 24 := by omega
  have b := Nat.mul_le_mul_right 268435456 a
  unfold crosses at c
  omega

theorem ages (r t : Nat) (ok : r≤t+7) (j k : Nat) (a : t<j) (b : j+7≤k)
    (c : k≤r) : False := by omega
theorem oneImpulse (v w z : Nat) (h : v ≤ z) (c : w ≤ v+40) : w ≤ z+40 := by omega
theorem floorDrop : 9*4001+1000 < 38000 ∧ 5*5+3+7 < 41 := by decide
theorem holdTime (t d r : Nat) (a : r ≤ t+11+14)
    (n : t+26 ≤ d) : r < d := by omega

-- Active geometry uses exact day d, the incoming label is after the preceding slot.
theorem phase (a p t d : Nat) (valid : 3≤p) (late : p≤30)
    (slot : t=a+7+p) (i : d=p-2) :
    1≤d ∧ d≤28 ∧ t+1=a+10+d := by omega
theorem aperture (a r d rest : Nat) (elapsed : r=a+10+d+rest)
    (deny : 63≤d+rest) : a+73≤r := by omega
theorem noCar (a u r : Nat) (shape : a+36≤u) (v : u+37≤r) :
    a+73 ≤ r := by omega
theorem low (a u r : Nat) (slow : a+43≤u) (v : u+30≤r) : a+73≤r := by omega

theorem room (L k a r : Nat) (first : 100≤L) (h : 115≤L+k) (f : 123≤L+a)
    (cases : r≤95 → r≤k+80 → r≤a+72 → k+82≤r ∨ a+73≤r) :
    196≤L+r := by
  by_cases win : L+r ≤ 195
  · obtain ⟨i,j,p⟩ := chronology r k a L win first h f
    have alt := cases i j p
    omega
  · omega
theorem oldEntry (k a r : Nat) (h : 2≤k) (f : 2≤a)
    (cases : r≤95 → r≤k+80 → r≤a+72 → k+82≤r ∨ a+73≤r) :
    75 ≤ r := by
  by_cases small : r≤74
  · have alt := cases (by omega) (by omega) (by omega)
    omega
  · omega
theorem camera (x : Nat)
    (h : 196+80 ≤ x ∨ 160+3+40+75 ≤ x ∨ 160+100+17 ≤ x ∨
       100+26+75+80 ≤ x ∨ 277 ≤ x) : 276 ≤ x := by omega
theorem ledger (early k mid east : Nat)
    (a : 738≤early) (b : 157≤k) (c : 687≤mid) (d : 882≤east) :
    2464 ≤ early+k+mid+east := by omega
theorem detour (early k mid west : Nat)
    (a : 738≤early) (b : 157≤k) (c : 687≤mid) (d : 950≤west) :
    2532 ≤ early+k+mid+west := by omega
theorem time : 17*2464=41888 ∧ 17*2532=43044 ∧ 2887-2464=423 := by decide
~~~~~~

<a id="src-steps-lean"></a>
## Steps.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace Oriel

/- Concretization is a relation. No equality of wallets, views or values is used.
   The abstract dynamics may change with the absolute phase of the motor. -/
theorem invoices {S L : Type} {s : S} (ok : S → Nat → Prop)
    (rel : S → L → Prop) (minCost : L → Nat) (need : Nat)
    (h : ∀ l c, rel s l → ok s c → minCost l ≤ c)
    (cover : ∃ l, rel s l ∧ need ≤ minCost l) :
    ∀ c, ok s c → need ≤ c := by
  obtain ⟨l,r,b⟩ := cover
  exact fun c p => Nat.le_trans b (h l c r p)

theorem sameDay {S L : Type} (inBox : S → L → Prop) (reach : Nat → S → Prop)
    (read : Nat → L → Prop) (i : Nat) (init : ∀ x, reach i x → ∃ j, read i j ∧ inBox x j)
    (step : ∀ d, i ≤ d → (∀ x, reach d x → ∃ j, read d j ∧ inBox x j) →
      ∀ y, reach (d+1) y → ∃ k, read (d+1) k ∧ inBox y k) :
    ∀ n x, reach (i+n) x → ∃ j, read (i+n) j ∧ inBox x j := by
  intro n
  induction n with
  | zero => exact init
  | succ n ih => exact step (i+n) (by omega) ih

theorem laterSource {S : Type} (enter : Nat → S → Prop) (finish : S → Nat → Prop)
    (date toll : Nat) (x : S) (p : enter date x) (q : finish x toll)
    (c : ∀ d s t, enter d s → finish s t → 63 ≤ d+t) :
    73 ≤ 10+date+toll := by
  have v := c date x toll p q
  omega

theorem occupy (r k : Nat) (hyp : r ≤ k+80)
    (z : Nat) (renew : k+44 ≤ z) (a : Nat) (drop : z+8 ≤ a)
    (tail : a+30 ≤ r) : False := by omega
theorem chronology (r k a L : Nat) (bad : L+r ≤ 195)
    (early : 100 ≤ L) (lower : 115 ≤ L+k) (live : 123 ≤ L+a) :
    r ≤ 95 ∧ r ≤ k+80 ∧ r ≤ a+72 := by omega

-- At gamma a newly paid upward ray cannot use its future age in the preceding part.
def coast (t : Nat) : Nat := 3000*min 26 t + 2001*(t-26)
def spent (t : Nat) : Nat := 2801001 + 3000*t + 1001*min t 10
def height (q j : Nat) : Nat := 2801002 + coast q + 4001*j

theorem stored (m n : Nat) (v : 2869000 ≤ 2801001+3000*m) (p : 59 ≤ n) :
    82 ≤ m+n := by omega
theorem normal (m n : Nat) (v : 2869000 ≤ spent m) (p : 62 ≤ n) :
    82 ≤ m+n := by unfold spent at v; omega
theorem ray (q j n : Nat) (a : 1 ≤ j) (b : j ≤ 10) (z : 2869000 ≤ height q j)
    (c : 58 ≤ n) (d : 2 ≤ j → 59 ≤ n) (e : 5 ≤ j → 60 ≤ n)
    (f : 8 ≤ j → 61 ≤ n) : 82 ≤ q+1+j+n := by
  unfold height coast at z
  omega

-- Runway constraints after checking the geometry and sign of motion.
theorem noWestDeposit (x shift : Nat)
    (h : (x ≤ 4084 ∧ shift ≤ 14) ∨ (x ≤ 3916 ∧ shift ≤ 39)) :
    x+shift < 4100 := by omega
def crosses (v n : Nat) : Prop :=
    (23+1)*268435456+n*16384 < v*4473933*n
theorem sixCost : crosses 285 6 := by unfold crosses; decide
theorem sevenCost : crosses 210 7 := by unfold crosses; decide
theorem noRunway (v n x y : Nat) (c : crosses v n)
    (left : 4101 ≤ y) (right : x ≤ 4124) (west : y ≤ x)
    (move : v*4473933*n ≤ (x-y+1)*268435456+n*16384) : False := by
  have a : x-y+1 ≤ 24 := by omega
  have b := Nat.mul_le_mul_right 268435456 a
  unfold crosses at c
  omega

theorem ages (r t : Nat) (ok : r≤t+7) (j k : Nat) (a : t<j) (b : j+7≤k)
    (c : k≤r) : False := by omega
theorem oneImpulse (v w z : Nat) (h : v ≤ z) (c : w ≤ v+40) : w ≤ z+40 := by omega
theorem floorDrop : 9*4001+1000 < 38000 ∧ 5*5+3+7 < 41 := by decide
theorem holdTime (t d r : Nat) (a : r ≤ t+11+14)
    (n : t+26 ≤ d) : r < d := by omega

-- Active geometry uses exact day d, the incoming label is after the preceding slot.
theorem phase (a p t d : Nat) (valid : 3≤p) (late : p≤30)
    (slot : t=a+7+p) (i : d=p-2) :
    1≤d ∧ d≤28 ∧ t+1=a+10+d := by omega
theorem aperture (a r d rest : Nat) (elapsed : r=a+10+d+rest)
    (deny : 63≤d+rest) : a+73≤r := by omega
theorem noCar (a u r : Nat) (shape : a+36≤u) (v : u+37≤r) :
    a+73 ≤ r := by omega
theorem low (a u r : Nat) (slow : a+43≤u) (v : u+30≤r) : a+73≤r := by omega

theorem room (L k a r : Nat) (first : 100≤L) (h : 115≤L+k) (f : 123≤L+a)
    (cases : r≤95 → r≤k+80 → r≤a+72 → k+82≤r ∨ a+73≤r) :
    196≤L+r := by
  by_cases win : L+r ≤ 195
  · obtain ⟨i,j,p⟩ := chronology r k a L win first h f
    have alt := cases i j p
    omega
  · omega
theorem oldEntry (k a r : Nat) (h : 2≤k) (f : 2≤a)
    (cases : r≤95 → r≤k+80 → r≤a+72 → k+82≤r ∨ a+73≤r) :
    75 ≤ r := by
  by_cases small : r≤74
  · have alt := cases (by omega) (by omega) (by omega)
    omega
  · omega
theorem camera (x : Nat)
    (h : 196+80 ≤ x ∨ 160+3+40+75 ≤ x ∨ 160+100+17 ≤ x ∨
       100+26+75+80 ≤ x ∨ 277 ≤ x) : 276 ≤ x := by omega
theorem ledger (early k mid east : Nat)
    (a : 738≤early) (b : 157≤k) (c : 687≤mid) (d : 882≤east) :
    2464 ≤ early+k+mid+east := by omega
theorem detour (early k mid west : Nat)
    (a : 738≤early) (b : 157≤k) (c : 687≤mid) (d : 950≤west) :
    2532 ≤ early+k+mid+west := by omega
theorem time : 17*2464=41888 ∧ 17*2532=43044 ∧ 2887-2464=423 := by decide

def passive : List (Nat × Nat × Nat) := [
  (18, 2866, 25),
  (19, 2869, 26),
  (20, 2872, 27),
  (21, 2875, 28),
  (22, 2878, 29),
  (23, 2881, 30),
  (24, 2884, 31),
  (25, 2887, 32),
  (26, 2891, 33),
  (27, 2894, 34),
  (28, 2897, 35),
  (29, 2901, 36),
  (30, 2904, 37)]

theorem passiveDuty : passive.all (fun m => decide
    ((2911 - (m.2.1+4))*1000 > 4001*(35-m.2.2) ∨ 36 ≤ m.2.2)) = true := by decide +kernel
theorem firstDay (p b t d : Nat) (l : (p,b,t) ∈ passive)
    (h : (2911-(b+4))*1000 ≤ d*4001) : 36 ≤ t+d := by
  have c : (2911 - (b+4))*1000 > 4001*(35-t) ∨ 36 ≤ t :=
    of_decide_eq_true (List.all_eq_true.mp passiveDuty (p,b,t) l)
  omega

def sweep : List (Nat × Nat × Nat × Nat × Nat) := [
  (3, 10, 1, 34, 21),
  (5, 12, 1, 30, 21),
  (6, 13, 1, 30, 21),
  (7, 14, 2, 30, 21),
  (8, 15, 2, 30, 21),
  (9, 16, 2, 28, 20),
  (10, 17, 2, 26, 19),
  (11, 18, 2, 25, 18),
  (12, 19, 2, 24, 17),
  (13, 20, 3, 24, 17),
  (14, 21, 3, 24, 17),
  (15, 22, 3, 24, 17),
  (16, 23, 3, 24, 17),
  (17, 24, 4, 24, 17),
  (18, 25, 4, 24, 17),
  (19, 26, 4, 24, 17),
  (20, 27, 4, 24, 17),
  (21, 28, 5, 24, 17),
  (22, 29, 5, 24, 17),
  (23, 30, 5, 24, 17),
  (24, 31, 6, 24, 17),
  (25, 32, 6, 24, 17),
  (26, 33, 6, 24, 17),
  (27, 34, 7, 24, 17),
  (28, 35, 7, 24, 17),
  (29, 36, 7, 24, 17),
  (30, 37, 8, 24, 17)]

theorem allPulses : sweep.all (fun m =>
    match m with
    | (_,t,f,b,h) => decide (43 ≤ t+f+b ∧ 26 ≤ f+b ∧ 43 ≤ t+12+h ∧ 26 ≤ 12+h)) = true := by decide +kernel
theorem ramp (p t f b h y : Nat) (l : (p,t,f,b,h) ∈ sweep)
    (z : t+f+b≤y ∨ t+12+h≤y) : 43 ≤ y ∧ t+26≤y := by
  have c : 43 ≤ t+f+b ∧ 26 ≤ f+b ∧ 43 ≤ t+12+h ∧ 26 ≤ 12+h :=
    of_decide_eq_true (List.all_eq_true.mp allPulses (p,t,f,b,h) l)
  omega

def lanec : List (Nat × Nat) := [
  (1, 5),
  (6, 8),
  (9, 11),
  (12, 14),
  (15, 16),
  (17, 18),
  (19, 20),
  (21, 23),
  (24, 28)]

theorem assignc : (List.range 28).all (fun i => lanec.any
   (fun e => decide (e.1≤i+1 ∧ i+1≤e.2))) = true := by decide +kernel

def lanen : List (Nat × Nat) := [
  (1, 6),
  (7, 10),
  (11, 12),
  (13, 14),
  (15, 16),
  (17, 17),
  (18, 18),
  (19, 19),
  (20, 20),
  (21, 21),
  (22, 24),
  (25, 26),
  (27, 28)]

theorem assignn : (List.range 28).all (fun i => lanen.any
   (fun e => decide (e.1≤i+1 ∧ i+1≤e.2))) = true := by decide +kernel

def laneu : List (Nat × Nat) := [
  (1, 7),
  (8, 11),
  (12, 18),
  (19, 28)]

theorem assignu : (List.range 28).all (fun i => laneu.any
   (fun e => decide (e.1≤i+1 ∧ i+1≤e.2))) = true := by decide +kernel

def lanea : List (Nat × Nat) := [
  (1, 7),
  (8, 11),
  (12, 18),
  (19, 28)]

theorem assigna : (List.range 28).all (fun i => lanea.any
   (fun e => decide (e.1≤i+1 ∧ i+1≤e.2))) = true := by decide +kernel

theorem seven : [882,939,1044,1067,1050,1229,1032].all (fun c => decide (882≤c)) = true ∧
    [950,1007,1112,1003,986,1165,968].all (fun c => decide (950≤c)) = true := by decide +kernel
~~~~~~

<a id="src-verify-oriel-py"></a>
## verify_oriel.py

[回到本节](README.md)

~~~~~~python
"""No gameplay. Default: re-generate every numeric source and cross-check
the receipts, phase lists, negative controls, older prices and the Lean kernel.
The full compile/run checks are in the individual audit scripts."""
from or_check import *
def pinsO():
    u=upperO()
    c=tb.olderY()
    need(c==cert('truss12')['parents'],'truss')
    parents=dict(u['parents'],**{k:v for k,v in c.items() if k not in u['parents']})
    parents.update(vault6='7e10a395a48a0d613fce6569897882d8e330d9bd40778751ad8ff3ea1190290b',
                   truss12='179ec34c27f2bd1c8f4ba45c774a25589a5a6964994656f876c82c4c059d9475')
    need(all(sh(P/k/'certificate.json')==v for k,v in parents.items()),'parent versions')
    need(cert('truss12')['prices']==[186,187,186,190]and
         cert('terrace12')['local']==[100,115,177] and
         u['bill']['upper']==2887 and not u['gameAdvanced'],'lower ingredients')
    return parents
def codeO():
    return tt.codeY()+last_heat.source_check()+[
     checklines('Player','climbTriggerDir = 0;', 'jumpGraceTimer = 0.1f;', 'wallSpeedRetentionTimer > 0f',
       'Speed.X = wallSpeedRetained;', 'base.Update();', 'MoveH(Speed.X * Engine.DeltaTime',
       'MoveV(Speed.Y * Engine.DeltaTime', 'public void Jump(', 'Speed.X += 40f *', 'private void SuperJump()',
       'Speed.X *= 1.25f;', 'private void SuperWallJump','Speed.X = 170f', 'public override bool IsRiding(Solid solid)'),
     checklines('Player','private void NormalEnd()', 'wallSpeedRetentionTimer = 0f;',
       'private int NormalUpdate()', 'if (CanDash)','ClimbTrigger(wallSlideDir);','Speed.Y = Calc.Approach',
       'private void ClimbEnd()', 'wallSpeedRetentionTimer = 0f;', 'private void DashBegin()', 'beforeDashSpeed = Speed;',
       'DashDir = Vector2.Zero;', 'private int DashUpdate()', 'SuperJump();', 'Speed.Y *= 0.75f;'),
     checklines('Actor','public Vector2 LiftSpeed','currentLiftSpeed = value;', 'lastLiftSpeed = value;',
       'public virtual bool IsRiding(Solid solid)','public override void Update()', 'liftSpeedTimer -= Engine.DeltaTime;'),
     checklines('Solid','public override void MoveVExact','GetRiders();','Y += move;', 'entity.LiftSpeed = LiftSpeed;',
       'else if (riders.Contains(entity))', 'entity.LiftSpeed = LiftSpeed;')]
def pairO():
    l=closureO()
    need(l['count']==9825840861 and l['peak']==861533,'scalar transcript')
    phase=timingsO()
    # Every demanded group has an entry on exactly one actual date range,
    # and the singular empty slot has no positive motor movement.
    for p,t,d,top,v,j,low,h in phase['clock']:
        for code in 'cnau':
            bids=[a for a in l['transfers']if a[0]==code and a[1]<=d<=a[2]]
            need(len(bids)==1 and bids[0][-1]>0,'pressure duty')
    needs=gateO()
    for name,arrival,fee,after in needs['cross']:
        need(l['tables'][name]['n']+1==after and fee+after>=82,'static date')
    return dict(static=needs,slots=phase,ledger=l)
def sealO(write=False):
    f=OR/'certificate.json'
    need(not write or not f.exists(),'already sealed')
    p=pinsO();checks=codeO();m=clearanceO();s=speedsO()
    costs=financeO();kernel=kernelO()
    need(len(kernel)==35,'kernel count')
    physical=invoiceO();falsify=[challengeO(n) for n in FAILS]
    need([t[3] for t in falsify]==[58,59,62],'first threatened dates')
    a=pairO()
    ids={fn.name:sh(fn) for fn in sorted(OR.iterdir())if fn.suffix in ('.json','.log','.lean','.py')and fn!=f}
    z=dict(parents=p,files=ids,code=checks,pulse=m,tail=s,physics=physical,tests=falsify,
              logic=kernel,gameAdvanced=False,**a,**costs)
    keep(f,z,write)
    return z
if __name__=='__main__':
    if sys.argv[1:]==['inspect']:
        print(len(pinsO()),len(codeO()),len(kernelO()))
    else:
        a=sealO(sys.argv[1:]==['--write'])
        print(sh(OR/'certificate.json'),a['ledger']['count'],a['bill'])
~~~~~~
