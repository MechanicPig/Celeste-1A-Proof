# quarry6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Quarry.lean](Quarry.lean)

- [qband.py](#src-qband-py)
- [qbase.py](#src-qbase-py)
- [qcheck.py](#src-qcheck-py)
- [qcontrols.py](#src-qcontrols-py)
- [qfinance.py](#src-qfinance-py)
- [qgrit.py](#src-qgrit-py)
- [qhot.py](#src-qhot-py)
- [qhouse.py](#src-qhouse-py)
- [qkernel.py](#src-qkernel-py)
- [qlate.py](#src-qlate-py)
- [qleaf.py](#src-qleaf-py)
- [qlens.py](#src-qlens-py)
- [qmarket.py](#src-qmarket-py)
- [qpeak.py](#src-qpeak-py)
- [qport.py](#src-qport-py)
- [qpost.py](#src-qpost-py)
- [qprice.py](#src-qprice-py)
- [qpurse.py](#src-qpurse-py)
- [qquick.py](#src-qquick-py)
- [qrelay.py](#src-qrelay-py)
- [qrobust.py](#src-qrobust-py)
- [qsat.py](#src-qsat-py)
- [qshed.py](#src-qshed-py)
- [qstock.py](#src-qstock-py)
- [qstrict.py](#src-qstrict-py)
- [qtreat.py](#src-qtreat-py)
- [qtry.py](#src-qtry-py)
- [qview.py](#src-qview-py)
- [qwheel.py](#src-qwheel-py)
- [qwind.py](#src-qwind-py)
- [Rules.lean](#src-rules-lean)
- [Steps.lean](#src-steps-lean)
- [verify_quarry.py](#src-verify-quarry-py)

<a id="src-qband-py"></a>
## qband.py

[回到本节](README.md)

~~~~~~python
"""Try separate or common budgets for old confirmed leads.
Used for non-final pressure discovery. No use of a future in unsampled days."""
from qstrict import *
def rushQ(s,heatUntil,f,r=0):
    # A late remnant faster than 240 decays ~15/tick, not repeated
    # external free inputs. Broad chronological absolute limits.
    p='    if(max(g+1,1337)+5*left<1451)return;'
    if r:
        paid=heatUntil-f+1 if heatUntil else -999
        s=chan.inject(s,p,r'''    int hot=max(0,min(left,DUR+19-day));
    if(max(g+1,1337)+4*left+hot<1451)return;
    if(x<172&&g<1371){
        int w=left-21,k=max(0,min(w,DUR+19-day));
        if(max(g+1,1337)+4*w+k<1371)return;
    }'''.replace('DUR',str(paid)))
    return s
def combineQ(groups,cost,lev,pressure=1):
    m=67
    keys=[w for k in groups for w in groupsZ(k).split('+')]
    last=max(latestQ(w)for w in keys)
    first=min(firstZ(k)for k in groups)
    l=min(195 if last else 192,cost-22)
    # Prefix telescope: only origins actually verified.
    sx=sendQ(first,l,m,int(bool(last)))
    s=rushQ(stagesZ(taperQ(fenceQ(sx),first,last),lev),last,first,pressure)
    def send(t):
        with (t/'grid.arm').open('wb')as F:
            for w in keys:
                a=stockQ(w)
                need(a['t'][-1]>=l,'supply')
                F.write(a[a['t']<=l].tobytes())
    return cost-first-1,m,s,hb.harbor_grid(),send
def bandQ(arg):
    ks,fee,stage,p=arg.split('_')
    return combineQ(ks,int(fee),int(stage),int(p))
if __name__=='__main__':
    for w in sys.argv[1:]:trialQ(w,bandQ)
~~~~~~

<a id="src-qbase-py"></a>
## qbase.py

[回到本节](README.md)

~~~~~~python
from pathlib import Path
import sys,inspect,math
QU=Path(__file__).resolve().parent
sys.path.insert(0,str(QU.parent/'oriel12'))
from or_base import *
QT=QU/'tmp'; QT.mkdir(exist_ok=True)
def keyQ():
    need(sh(P/'oriel12'/'certificate.json')=='9abc90ddd5d3c1b7591fc3697a27c7117af2e6d1ff71829e4aeb341b81513215','bill')
    return cert('oriel12')
def trialQ(name,rule,seconds=528):
    title,arg,*prev=name.split(':')
    n,m,s,b,*z=rule(arg)
    parent=(prev+[None])[0]
    prior=(QT/(parent+'.bin') if not parent.startswith('@') else pfm.green/(parent[1:]+'.bin'))if parent else None
    return trialsH(title,n,m,s,lens=title.endswith('b'),hist=title.endswith('h'),
        prior=prior,folder=QT,footprint=b,extra=z[0]if z else None,timeout=seconds)
def profileQ():
    h,b=baseVault()
    return h,h.bump(b,dict(upper=304,slowSlat=21))+[(tuple('7z 8z 8zb 8'.split()),'coverRed',47)]
if __name__=='__main__':
    x=doorSource('dirt',125,[])
    (QT/'K.cpp').write_bytes(x.encode())
    y=wakeQ(105,112,121,67,0)
    (QT/'B.cpp').write_bytes(y.encode())
    a=pfm.stream(133);(QT/'E.cpp').write_bytes(a.source.encode())
    print(len(x),len(y),len(a.source))
~~~~~~

<a id="src-qcheck-py"></a>
## qcheck.py

[回到本节](README.md)

~~~~~~python
from types import FunctionType
from qpost import *
from qview import viewQ
QY=QU/'audit'
def inheritQ(f,**kw):
    return FunctionType(f.__code__,dict(f.__globals__,QA=QY,VP=QT,**kw),f.__name__,f.__defaults__)
qtest=inheritQ(auditR,readMaskQ=inheritQ(readMaskQ))
STEPS={
 'cap0':(rimQ,'30_67_0','cup0b',None),
 'cap1':(rimQ,'28_67_2',None,'cap0'),
 'safe0':(viewQ,'E_0_138_67_0_3','ebr0b',None),
 'safe1':(viewQ,'E_0_138_67_2_3',None,'safe0'),
 'a0':(viewQ,'A_0_154_67_0_3','alc0b',None),
 'a1':(viewQ,'A_0_154_67_1_3','alc1b','a0'),
 'b0':(viewQ,'B_0_135_67_0_3','cowl0b',None),
}
def adaptQ(row):
    maker,k,tag,prev=row
    n,m,s,board,*seeds=maker(k)
    need(not seeds,'no supply')
    return n,m,redH(s),board,tag,prev
def stagesQ(k):
    return adaptQ(STEPS[k])
def testsQ(args,formula=stagesQ):
    act,*tasks=args
    return {k:qtest(k,act,formula)for k in tasks}
if __name__=='__main__':testsQ(sys.argv[1:])
~~~~~~

<a id="src-qcontrols-py"></a>
## qcontrols.py

[回到本节](README.md)

~~~~~~python
"""Chapter-start checks of the motivating sign distinction and seam format.
An explicit check on one real history is not used to prune other ones."""
from qfinance import *
def controlQ(write=False):
    film=g.join(g.ROW)
    head=g.join(g.ROW[:9],enter_after_last=True)
    seam=g.join(g.ROW[:8],enter_after_last=True)
    tip=['8,R,J','15,R,U,X','3,R,G,K','5,R']
    actions={'chapter':film,'seam':seam,'tip':head+tip,
       'neutral':head+tip+['1,R'],'flat':head+tip+['2,R'],
       'press':head+tip+['1,R,J'],'hold':head+tip+['5,R,J'],
       'down':head+['40,R','12,R,J','48,R']}
    trials=g.runs([dict(inputs=a,player=True,time=True,stop_on_room=False) for a in actions.values()])
    z=trials[0];t=z['times'];fs=z['frames']
    need(z['events'][-1][1:]==['cutscene','end_city'] and t[-1]==2887*170000,'full')
    clip=dict(zip(actions,trials,strict=True))
    rows={}
    for k,a in actions.items():
        r=clip[k];p=r.get('player') or {}
        if k not in ('chapter','seam'):
            need(r['frames'][:1399]==fs[:1399]and r['times'][:1399]==t[:1399],'same entry')
        need(r['stop']==('death' if k in ('down','flat') else 'cutscene'if k=='chapter'else 'done'),'stop '+k)
        rows[k]=dict(keys=a[len(head):]if k not in ('chapter','seam') else len(a),
           last=r['frames'][-1],t=r['times'][-1]//170000,stop=r['stop'],room=r['room'],
           flags=[p.get(j)for j in ('onGround','Dashes','jumpGraceTimer','dashRefillCooldownTimer')])
    def tipQ(k):return rows[k]['last']
    for k in ['tip','neutral','press','hold']:
        need(rows[k]['flags'][:3]==[False,0,0] and rows[k]['flags'][3]<0,'no floor '+k)
    need(all([round(tipQ(k)[1]),-round(tipQ(k)[2])]==[2405,1368]and tipQ(k)[4]<0
               for k in ('tip','neutral')) and round(tipQ('flat')[2])==-1368 and
         -24<tipQ('press')[4]<-21 and round(tipQ('press')[2])==-1369 and
         tipQ('hold')[4]>0 and round(tipQ('hold')[2])==-1369 and
         round(tipQ('down')[2])==-1368,'contact pair')
    mark={}
    def paid(day):
        j=t.index(day*170000);mark[str(day)]=fs[j]
        return fs[j]
    need(paid(992)[2]<-1123<=paid(993)[2]and round(paid(993)[1])==1668,'K')
    first=paid(1119);nextOne=paid(1159)
    need(nextOne==tipQ('seam')and nextOne[1:]==[2012,-1205,91,-25,'Normal',1,0],'arrival')
    need(first[0]+40==nextOne[0]and round(first[1])==2005 and
       round(first[2])==-1205 and first[-3:] == ['Normal',0,0],'departure')
    need(round(paid(1220)[1])==2164 and round(paid(1220)[2])==-1308 and
       round(paid(1257)[1])==2328 and paid(1297)[1]==2332,'A')
    need(paid(1337)[4]>0 and all(paid(ti)[4]==-185 for ti in range(1338,1350))
          and -171<paid(1350)[4]<-169 and round(paid(1357)[2])>-1371 and
       round(paid(1358)[2])==-1371 and [paid(1398)[0],'room','7'] in z['events'],'second spring')
    a=np.frombuffer(depositQ()[1],dtype=statetypeQ())
    cost=1119-993
    # Only claimed on this projection: positions, phase, time, velocity signs.
    vx,vy=first[3],-first[4]
    sets=(a['t']<=cost)&(a['x']==2012)&(a['g']==1205)&(a['q']==0)&(a['r']>=6*vx)&(
        a['l']>=-6*vx)&(a['u']>=60*vy)&(a['d']>=-60*vy)
    offers=[d for d,l,u,x,w in chooseQ()if l<=1205<=u and x>=2012 and w-1>=vx and d<=cost]
    r=a[sets]
    need(len(r)>0 and len(offers)>0,'projected opening')
    fees=sorted({max(int(x),int(y))for x in r['t'] for y in offers})
    need(fees[0]<=cost and not (r['t']<95).any(),'slot')
    case=dict(doors=mark,cost=cost,admit=[len(r),fees],runs=rows,delta=read(g.START)['engine']['rawDeltaTime'],
       first=sh(g.START),binary=sh(g.EXE),movie=digestH(('\n'.join(film)+'\n').encode()))
    need(case['delta']==.0166667,'dt')
    keep(QU/'sample.json',case,write)
    return case
if __name__=='__main__':print(controlQ(sys.argv[1:]==['write'])['admit'])
~~~~~~

<a id="src-qfinance-py"></a>
## qfinance.py

[回到本节](README.md)

~~~~~~python
"""Geometry, timing and DFA accounting of Quarry. No controllable game calls."""
from qhouse import *
from qrelay import tariffQ
from qview import viewR
from collections import defaultdict
def chooseQ():
    return [list(x)for x in tariffQ(0)]
def figureQ():
    # Eastbound potential on the LAST passage x=2228 to x=2325.
    jts=sorted((z['x'],z['width'], -z['y']) for z in city['6b']['entities'] if z['type']=='jumpThru')
    need(jts==[(2024,16,1288),(2032,32,1128),(2152,16,1288),(2160,16,1328)],'boards')
    need(all(z['x']+z.get('width',0)+4<=2260 and -z['y']<=1160
        for z in city['6b']['entities']if z['type']=='zipMover'),'movers')
    need(not any(atW(x,t)for t in range(1227,1264)for x in range(2229,2244))
           and not any(atW(x,1227)for x in range(2229,2325))
           and not any(atW(x,t)for t in range(1243,1328)for x in range(2197,2212)),'right escape')
    med={}
    for h in (6,11):
        for u in [1,-1]:
            m=defaultdict(set)
            for x in range(2224,2325):
                for t in range(1228,1371):
                    if not atW(x,t,h)or atW(x,t+u,h):continue
                    for y in range(x+1,x+5+(u==1)):
                        if atW(y,t+u,h):m[y].add((x,t));break
            med[f'{h}/{u}']={str(d):[list(k) for k in sorted(p)]for d,p in m.items()}
            need({d-min(a[0]for a in v) for d,v in m.items()}=={4+(u==1)}and
                     sorted(m)==([2244,2300]if u==1 else[2260,2276]),'correction slopes')
    dt=np.float32(.0166667)
    leases=[]
    for z in [.20,.25]:
        t=np.float32(z);paid=0
        while t>0:
            t=np.float32(t-dt)
            if t>0:paid+=1
        leases.append(paid)
    need(leases==[11,14]and 0<dt*900-14.99<.02,'timers')
    need(1215+17*5<1304 and 1215+9*5<1264 and
        waveZ(1190,17,5000)[-1]<1307000 and waveZ(1190,22,5000)[-1]<1328000
        and 1190+22*5<1304,'prior power')
    # A and B do not require a common finite X cap. F takes one no-movement read.
    need(290-4*14.99<235 and 290-8*14.99<171 and
         235-14.99<221 and 235-2*14.99<206 and 235-5*14.99<171 and 1+12==13,'fade')
    no=18*4
    one=max(17,18-1)*4+10
    two=(10+14-9)*5
    need(1.201*171<206 and 206*dt<4 and 1.201*240*dt<5 and
           max(no,one,two)+2*5+2*4<2325-2228,'vertical chips')
    need(240*1.201**2<350<360 and 1215000+20*4001+6000<1304000,'charged diagonal')
    hot=[[n,1260000+n*4001,t,z]for n,t,z in ((16,1325,171),(13,1313,206),(12,1309,221))]
    need(all(y<1000*t for n,y,t,z in hot),'horizontal alternatives')
    need(1215000+5*4001+4*5000<1255994 and 1215000+9*5000-5000<1255994 and
        1215000+4*4001+3*5000+4769+4302==1255075<1255994 and
        1201*(206+5*41)<525000 and 1201*(171+206)<453000,'A change')
    # Last late C. Also allow s0 with a floor spring and high re-entry.
    need(1335+185*11*dt+1<1371 and 185-14.99<171 and
        1329+185*11*dt+1<1371,'C spring')
    need(not any(atW(x,t) for x in range(2477,2492)for t in range(1371,1456)) and
       not any(atW(x,t) for x in range(2541,2645)for t in range(1371,1376)),'top')
    need(all(rangesW([r for r in range(1260,1452)if atW(x,r)])==[[1304,1370],[1416,1434]]
        for x in range(2325,2340)),'return')
    return dict(choices=med,clock=leases,flat=[no,one,two],high=hot,boards=jts)
def slowQ():
    old=upperO();f=old['feeds']
    need(f['earliest']==105 and f['calendar']==[8,18],'old approaches')
    offers=chooseQ()
    need(offers==[[max(t,105),a,h,x,p] for t,a,h,x,p in old['rate']['rate']] and
        len(offers)==44 and sum(1 for d,*_ in offers if d==119)==8,'tariff')
    reach=[[d,w,124-d,179*(w+41*(124-d)+2*19)]for d,lo,hi,x,w in offers]
    high=max(r[-1]for r in reach)
    need(high==274765 and sum(f['calendar'])*16667<500000 and
         130+19<3*59.94 and high<46*5994 and 2134+3+5+46+6<2212,'first motion')
    need(37+7==len(offers) and all(d>=105 and 1128<=a<=h<=1210 and x<=2023 for d,a,h,x,w in offers),'grid')
    need(405*312<=131072 and 121+3*8==145 and 1289+1286-1269<1307,'safety')
    base=read(QU/'late.json')
    F=P/'portico6'/'tmp'/'extended.json'
    need(sh(F)==cert('portico6')['margins']['width'] and base['head']==[224,20090,20090] and
       base['rows'][:200]==read(F)['rows'] and len(base['rows'])==224 and
       max(z[5]for z in base['rows'])==2023 and max(z[6]for z in base['rows'])==1210,'late width')
    slow=[]
    for start,n,speed,target in [(1158,154-121,4001,1307),(1158,138-121,4001,1243),
        (1180,154-125,4001,1307),(1180,138-125,4001,1243),(1211,154-137,4001,1307),
        (1129,154-105-26,4001,1307),(1129,138-105-26,4001,1243)]:
        v=waveZ(start,n,speed)
        need(v[-1]<target*1000,'nonstationary')
        slow.append([start,n,target,v[-1]])
    need(139+16>=155 and 125+8>128 and 114+7==121,'ordered')
    T=cc.bill_gate6()['arms']
    met=[[d,t,t+15]for d,t,*_ in T]
    need([d for d,t,z in met]==list(range(9,30))and all(t==109+d and z==125+d-1 for d,t,z in met),'tariff clock')
    return dict(cheap=offers,upper=[high,2134,3+5,46+6],slow=slow,cal=met,
            board=digestH(viewR().encode()),late=sh(QU/'late.json'))
def detourQ():
    old=upperO()
    words=cert('arcade6')['walk']['other']['rows']
    names=[' '.join(a)for a,b,c in words if len(a)<=4 and c is not None]
    need(names==['6a 6b 6c','s0 6b 6c','s0 6a 6b 6c','s0 7zb 6b 6c'],'short')
    need(all(c is not None or b=='wall' for a,b,c in words if len(a)<=4),'initial wall')
    need(len(old['loops']['toS0'])==37 and max(y[-1]for y in old['loops']['toS0'])<1291000 and
         old['loops']['afterH'][-1]<1291000 and
         max(y[-1]for y in old['loops']['via6a'])<1304000,'s0 and 6a')
    a=[[d,h,t,waveZ(h//1000,t,5000)[-1]]for d,k,h,*rest in cc.bill_gate6()['arms']for t in [28-(d-1)]]
    need(all(h%1000==0 and v<1304000 for d,h,t,v in a) and
        waveZ(1180,28)[-1]<1304000 and 125+8==133,'no late heat')
    need(all(z['type'] not in ('spring','zipMover')for z in city['6a']['entities'])and
        all(-z['y']<=1304 for z in city['s0']['entities']if z['type']=='spring'),'cold re-entry')
    # [before 6c including cameras, ascending suffix, reverse, western].
    def pay(n,v,w=8):return [n,n+v,n+1,n+w]
    tiers=dict(base=[167+80,234+80,168+80,195+80],last6c=pay(167+80+26,27+21),
        late=pay(225+80+2,21),shortZ=pay(128+157+1+1,29),
        longZ=pay(134+157+1+1,21),shortA=pay(105+157+1+1+22,29),
        longA=pay(105+157+1+1+29,21),armedA=pay(133+157+1+2,21),
        fourth=pay(128+40+4*37,15),fifth=pay(105+40+5*37,15))
    need([min(r[j]for r in tiers.values())for j in range(4)]==[247,314,248,275],'cuts')
    need(128+157+1+7+21>=314 and 128+157+7+1+21>=314 and
         6<8 and 133+157+1+2+21==314,'small interval')
    return dict(steps=names,reset=a,tariffs=tiers)
def amountsQ():
    old=keyQ()
    v=old['bill']
    b,p=profileQ()
    need(json.loads(json.dumps(b.duel(p)['proof']))==upperO()['dfa']['proof']and v['first9']==1582 and v['lower']==2464,'old')
    cases={}
    def rules(*q):return b.bump(p,dict(zip(('upper','western','reverse'),q)))
    for row in [(304,265,236),(314,265,236),(314,275,236),(304,275,248),(314,275,248)]:
        cases['/'.join(map(str,row))]=b.menu(b.build(rules(*row)))[:3]
    need([r[0][0] for r in cases.values()]==[687,688,692,687,697],'not additive')
    dfa=b.duel(rules(314,275,248));pr=dfa['proof']
    need(b.check_turn(pr)==pr['stats'] and pr['result']==[697,697,698]and pr['stats'][:3]==[70,351,2]
         and pr['term']==[[53,4],[68,-1]],'dual')
    z=pr['result'][0];f=v['first6']+v['toK']+z
    need(v['after9']==[min(w)for w in old['arms']]==[882,950] and f==1592,'East')
    lo,west=[f+i for i in v['after9']]
    fee=[[a,b,x+10*int(a=='6'),t,h-10*int(a=='6')] for a,b,x,t,h in old['official']]
    need([sum(row[j] for row in fee)for j in (2,3,4)]==[lo,2887,413],'attribution')
    need(lo==2474 and west==2542 and west<=cert('flintlock')['goal'],'global')
    paid=read(ROOT/'fork1/race_resume/result.json')
    need([paid[k]for k in ['map','side','slot','paid_game_ticks','native_ticks_100ns']]==
        ['Celeste/1-ForsakenCity','A',14,2887,2887*170000]and
        all(paid[k]for k in ['valid','completed','recorded_from_start']),'incumbent')
    rate=dict(v,first9=f,mid=f-v['first6'],fork=[f+i for i in v['segment']],lower=lo,
        west=west,ms=17*lo,westMs=17*west,gap=2887-lo)
    return dict(dfa=dfa,rollback=cases,official=fee,arms=old['arms'],prior=v,bill=rate)
if __name__=='__main__':
    print(figureQ()['high'],slowQ()['slow'],detourQ()['tariffs'])
    print(amountsQ()['bill'])
~~~~~~

<a id="src-qgrit-py"></a>
## qgrit.py

[回到本节](README.md)

~~~~~~python
from qstrict import *
def riseQ(n,m,k=0):
    s=bounceK(slopeV(hb.cove(n).source))
    if k:
        s=mx.overlay(s,[('a.u=290*YS;', 'a.u=186*YS;'),('a.r=30000;a.l=30000;a.grace=5;', 'a.r=30000;a.l=30000;a.grace=0;')])
    if k>=2:
        # No fast upward speed today unpaired with pure upward launch.
        pt='        a.mark=0;\n        src->put(address(x,y,N,'
        s=chan.inject(s,pt,'''        if(y==97){
            for(int age=1;age<=10;age++){
                auto b=a;b.clk=age;b.vx(0);b.zap();
                b.vy(240*YS);src->put(address(x,y,U,b,0),b,0);
                b.vy(0);src->put(address(x,y,T,b,0),b,0);
            }
            continue;
        }
'''+pt)
    if k>=3:
        s=mx.overlay(s,[('a.u=186*YS;','a.u=171*YS;'),('a.high=14;a.kick=11;','a.high=14;a.kick=0;'),
            ('if(y==97){','''a.grace=5;
        if(y<=98){
            if(y==98)for(int age=1;age<=10;age++){
                auto w=a;w.clk=age;w.vy(0);
                src->put(address(x,y,R,w,0),w,0);src->put(address(x,y,L,w,0),w,0);
            }''')])
    if k>=4:
        s=chan.inject(s,'    if(mode&2)key|=',r'''    key|=K(a.high)<<38;key|=K(min(31,(1+max(0,int(a.r)))/138))<<42;
    key|=K(a.wr[0]>1080?1+(a.wr[1]>1080)+(a.wr[2]>1080)+(a.wr[3]>1080):0)<<49;
    key|=K(a.u>=0)<<52;key|=K(a.ay/1200)<<53;
    if(mode&2)key|=''')
    return compactY(s)
def peakQ(k):
    n,m,v=map(int,k.split('_'))
    return n,m,riseQ(n,m,v),hb.harbor_grid()
if __name__=='__main__':
    for z in sys.argv[1:]:trialQ(z,peakQ)

def ledgeQ(n,m,k=3):
    s=riseQ(n,m,k)
    s=mx.overlay(s,[('a.high=14;a.kick=0;', 'a.high=14;a.kick=11;'),
                    ('3150,185*YS','3150,120*YS'),('n==185*YS?', 'n==120*YS?')])
    return n,m,s,hb.harbor_grid()
~~~~~~

<a id="src-qhot-py"></a>
## qhot.py

[回到本节](README.md)

~~~~~~python
from qmarket import *
from qpurse import statementsQ
def hotQ(speed=525,timer=10):
    v=u.cover6(45,67,1,speed,290,290,0,timer)
    s=bounceK(slopeV(v.source))
    z=u.timedU('A'+str(speed),217,67)[1]
    need(z.source==u.cover6(45,67,1,speed,290,290,0,10).source,'geometry')
    return 45,67,facetQ(s,150,0),cc.sillmap()
def priceYQ(name,speed=525,timer=10):
    n,m,s,b=hotQ(speed,timer)
    return trialsH(name,n,m,s,arms=True,folder=QT,footprint=b,timeout=531)
def supply2Q(group='blue',f=168,j=219,stage=0):
    a=statementsQ(group)
    b=stockQ('arcVA')
    start=min(int(a['t'].min()),int(b['t'].min()))
    need(start==f and min(int(a['t'].max()),int(b['t'].max()))==195,'fees')
    s=sendQ(f,195,67,1)
    s=rushQ(stagesZ(taperQ(fenceQ(s),f,150),stage),150,f,1)
    def send(t):
        (t/'grid.arm').write_bytes(a.tobytes()+b.tobytes())
    return j-f-1,67,postclockQ(s,29),hb.harbor_grid(),send
def price2Q(code):
    k,*arg=code.split('_')
    return supply2Q(k,*map(int,arg))
if __name__=='__main__':
    for w in sys.argv[1:]:
        if ':'in w:trialQ(w,price2Q)
        else:
            name,v,t=w.split('_');priceYQ(name,int(v),int(t))
            a=statementsQ(name)
            f=min(a['t']);print(f,a['g'][a['t']==f].max(),len(a))
~~~~~~

<a id="src-qhouse-py"></a>
## qhouse.py

[回到本节](README.md)

~~~~~~python
"""Separate reproducible audit of every new board contributing to 1A."""
from qhot import *
from qrobust import openQ
from qstock import statetypeQ
LAKE={
    'crestA':('A_154_67_0_0',None,None),
    'crestB':('B_138_67_0_0',None,None),
    'crestH':('H_113_67_2_0',None,None),
    'crestV0':('V_124_67_0_0','paleVb',None),
    'crestV1':('V_124_67_2_0',None,'crestV0'),
    'crestE0':('E_138_67_0_0','paleEb',None),
    'crestE1':('E_138_67_2_0',None,'crestE0'),
}
FINALQ=['cap0','cap1',*LAKE,'blue','sea','return',*['press'+str(j)for j in range(5)]]
def depositQ():
    state=read(QS/'cover.json')
    raw=gzip.decompress((QS/'cover.bin.gz').read_bytes())
    need(state['all']==digestH(raw)and state['horizon']==127,'cleared')
    return state,raw
def originalsQ(k):
    arg,tag,prior=LAKE[k]
    state,raw=depositQ()
    n,m,s,b,hook=openQ(arg,raw)
    def install(d,act):
        hook(d)
        need(sh(d/'grid.arm')==state['all'],'delivery')
        return dict(received=state['all'],tapes=state['packets'],query=arg)
    return n,m,redH(s),b,tag,prior,install,None
def readBlue(mark=False):
    path=QS/'blue.receipts.gz'
    if mark and not path.exists():
        path.write_bytes(gzip.compress((QT/'blue.arm').read_bytes(),compresslevel=5,mtime=0))
    raw=gzip.decompress(path.read_bytes())
    a=np.frombuffer(raw,dtype=statetypeQ())
    ts=a['t']
    need(len(a)==351522 and ts[0]==170 and ts[-1]==195 and (ts[1:]>=ts[:-1]).all(),'dates')
    return raw,dict(count=len(a),fromDate=170,through=195,bytes=digestH(raw),archive=sh(path),cap=525)
def verifyBlue():
    n,m,s,g=hotQ(525,10)
    s=verifySale(s)
    def issue(d,act):
        raw,data=readBlue(act=='mark')
        (d/'grid.arm').write_bytes(raw)
        return data
    def counter(w,d,r,act):
        entry=r.splitlines()[-2]
        need(entry=='Invoice 3043687 351522','sale balance')
        if act=='mark':need(r==(QT/'blue.out').read_bytes().decode(),'same transaction')
        return dict(paid=3043687)
    return n,m,s,g,None,None,issue,counter
def verifySea():
    s=sendQ(170,195,67,1)
    s=postclockQ(rushQ(stagesZ(taperQ(fenceQ(s),170,150),0),150,170,1),29)
    def send(d,act):
        raw,data=readBlue()
        anc=read(QY/'blue.entry.json')
        need(anc['extra']==dict(data,paid=3043687) and not anc['summary']['terminal'],'sales')
        a,cap=getShelf('arcVA')
        old=read(QA/'arcVA.entry.json')
        dates=np.frombuffer(a,dtype=statetypeQ())['t']
        need(old['extra']['stock']==cap and (min(dates),max(dates))==(171,195),'ordinary')
        (d/'grid.arm').write_bytes(raw+a)
        return dict(early=data['bytes'],western=cap,archive=sh(d/'grid.arm'))
    return 48,67,redH(s),hb.harbor_grid(),None,None,send,None
def choiceQ(w):
    need(w in FINALQ,'job')
    if w=='blue':return verifyBlue()
    if w=='sea':return verifySea()
    if w in LAKE:return originalsQ(w)
    return surfaceQ(w)
def houseQ(args):
    verb,*jobs=args
    return testsQ([verb,*(jobs or FINALQ)],choiceQ)
if __name__=='__main__':houseQ(sys.argv[1:])
~~~~~~

<a id="src-qkernel-py"></a>
## qkernel.py

[回到本节](README.md)

~~~~~~python
from qfinance import *
def kernelQ(write=False):
    pr=amountsQ()['dfa']['proof']
    s=(QU/'Rules.lean').read_text(encoding='utf8')+'\n'
    base=(VLT/'Rules.lean').read_text(encoding='utf8')
    s+=base[base.index('def slat'):base.index('theorem literalBody')]
    s+='''
theorem powerClock : rise 1158000 4001 33 < 1307000 ∧
    rise 1158000 4001 17 < 1243000 ∧ rise 1180000 4001 29 < 1307000 ∧
    rise 1180000 4001 13 < 1243000 ∧ rise 1211000 4001 17 < 1307000 ∧
    rise 1190000 5000 17 < 1307000 ∧ rise 1190000 5000 22 < 1328000 := by decide +kernel
theorem afterLow (p n : Nat) (h : p≤1211000) (days : n≤17) :
    rise p 4001 n < 1307000 := by
  have a := Nat.le_trans (stairs p 1211000 4001 n h) (later _ _ n 17 days)
  exact Nat.lt_of_le_of_lt a powerClock.2.2.2.2.1

'''
    s+='def liftLater : List (Nat × Nat) := '+str([(d,h)for d,h,t,r in detourQ()['reset']])+'\n'
    s+='''
theorem reactivation : liftLater.all (fun e => decide
    (rise e.2 5000 (29-e.1) < 1304000)) = true := by decide +kernel
theorem insufficient (d v p i : Nat) (a : (d,v)∈liftLater) (b : p≤v)
    (x : i+d≤29) : rise p 5000 i<1304000 := by
  have h : rise v 5000 (29-d)<1304000 :=
    of_decide_eq_true (List.all_eq_true.mp reactivation (d,v) a)
  have f : i≤29-d := by omega
  exact Nat.lt_of_le_of_lt (Nat.le_trans (stairs p v 5000 i b) (later _ _ _ _ f)) h

'''
    core=(RAM/'Rules.lean').read_text(encoding='utf8')
    s+=core[core.index('abbrev Edge :='):]+'\n'
    s+='def arrival : List Nat := '+str(pr['pay'])+'\n'
    s+='def toll (i : Nat) : Nat := arrival.getD i 0\n'
    s+='def routes : List Edge := [\n  '+',\n  '.join(str(tuple(a)) for a in pr['edges'])+']\n'
    s+='''
theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem door {v t : Nat} (h : Travel routes v t) (j : v=53 ∨ v=68) : 697 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact Nat.le_trans (show 697 ≤ 698 by decide) a
theorem closing (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 882 ≤ d) : 2474 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem fork (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 950 ≤ d) : 2542 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem clock : 2474*17=42058 ∧ 2542*17=43214 ∧ 2887-2474=413 := by decide
'''
    output=QU/'Steps.lean'
    if write:output.write_bytes(s.encode())
    need(output.read_bytes()==s.encode(),'graph and program')
    return chan.panes.proofs(write,QU,'Steps.lean','Quarry')
if __name__=='__main__':print(len(kernelQ(sys.argv[1:]==['write'])))
~~~~~~

<a id="src-qlate-py"></a>
## qlate.py

[回到本节](README.md)

~~~~~~python
"""Must run as its own top-level script to use the established vintage
cumulative 6a cap in its original import environment."""
import sys,tempfile,pathlib,time
here=pathlib.Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'portico6'))
import port_total as p
def late(n=224):
    b=p.b
    with tempfile.TemporaryDirectory(dir=here/'tmp')as d:
        t=pathlib.Path(d);src=b.change(b.wrap(),'n<=140','n<=224')
        a,g,s=b.build(t,b.source(),b.landscape(),src)
        begin=time.monotonic()
        v=b.wsl(a,g,str(n),t/'unused',timeout=440)
        h,*rows=[list(map(int,z.split()))for z in v.splitlines()]
        print('extension',h,rows[-1],round(time.monotonic()-begin),flush=True)
    x=b.read(here.parent/'portico6'/'tmp'/'extended.json')
    b.need(rows[:200]==x['rows'] and h==[n,20090,20090]and n==224,'common')
    b.need(max(v[5] for v in rows)<=2023,'width')
    return dict(head=h,rows=rows,src=s)
if __name__=='__main__':
    path=here/'late.json'
    save='--write'in sys.argv
    p.b.need(not(save and path.exists()),'unique')
    p.b.record(path,late(),save)
~~~~~~

<a id="src-qleaf-py"></a>
## qleaf.py

[回到本节](README.md)

~~~~~~python
from qbase import *
def leavesQ(k):
    a,b,c,m=k.split('_')
    t,m=int(c),int(m)
    ub=int(a);mx=int(b)
    z=mar.issue6c([(1,1296,1375,ub,mx)],t+2,m,0)
    return t,m,compactY(spikeVc(bounceK(slopeV(z.source)),False)),hb.harbor_grid()
def cutQ(k):
    v,j,cap,q=k.split('_')
    j,cap,q=int(j),int(cap),int(q)
    m=67;names=groupsZ(v).split('+')
    f=firstZ(v);l=clockZ(v)-22
    if cap:
        def lead(w):
            a=stockQ(w)
            return int(a['t'][(a['l']>=-6*cap)&(a['t']<=l)].min(initial=231))
        f=min(map(lead,names))
        need(f<=l,'nonempty clipped market')
    w=max(latestQ(a)for a in names)
    s=stagesZ(taperQ(sendQ(f,l,m,int(w!=0)),f,w),q)
    def send(t):
        with (t/'grid.arm').open('wb')as o:
            for n in names:
                a=stockQ(n)
                a=a[a['t']<=l].copy()
                if cap:
                    a=a[np.minimum(a['l'].astype(int),0)*-1<=cap*6]
                    a['r']=np.minimum(a['r'],cap*6)
                    a['ra']=np.minimum(a['ra'],cap*6)
                o.write(a.tobytes())
    return j-f-1,m,s,hb.harbor_grid(),send
if __name__=='__main__':
    for arg in sys.argv[1:]:
        tag,kind,*_=arg.split(':')
        trialQ(arg,cutQ if kind[0]in 'abopr'else leavesQ)
~~~~~~

<a id="src-qlens-py"></a>
## qlens.py

[回到本节](README.md)

~~~~~~python
from qbase import *
def tariffQ(profile):
    px=tariffL()
    if profile==0:return [(max(105,d),l,h,x,v)for d,l,h,x,v in px]
    if profile in (1,2,3,4):
        clip=[0,410,500,560,660][profile]
        return [(max(105,d),l,h,min(x,2014),min(v,clip))for d,l,h,x,v in px]
    if profile in (5,6):
        base=107 if profile==5 else 108
        return [(max(d,base),l,h,min(x,2014),min(v,490 if h<1168 else 345))for d,l,h,x,v in px]
    if profile in (7,8,9):
        return [(max(d,105+profile-7),l,h,x,v)for d,l,h,x,v in px]
    raise KeyError(profile)
def probeE(s):
    s=mx.overlay(s,[('            census(9,g-1000);','            census(9,g-1000);early(x,y,q,a);return;'),
                      ('    if(bc){','    if(false){')])
    return s
def tariffPilot(tag):
    gate,tar,deadline,mode,sty=tag.split('_');tar,n,m,l=map(int,[tar,deadline,mode,sty]);rows=tariffQ(tar)
    start=min(w[0]for w in rows)
    k={'V':'M','E':'B','H':'M'}.get(gate,gate)
    s=bounceK(slopeV(pw.freeP(pw.pressZ(rows,k,n,m,0).source)))
    if gate=='E':s=probeE(s)
    if gate in 'HV':
        if gate=='H':s=chan.inject(s,'    if(vx){','    if(hx){')
        s=chan.inject(s,'    if(g>=1324||x>=365)return;',r'''    if(g>=1324){early(x,y,q,a);return;}
    if(x>=365)return;
    int r=stopAt-day;
    if(r<=18){
        int v=max({325*XS,int(a.r),int(a.wr[0])});
        int k=r<=12?148:179;
        if(v<HI&&1LL*(COL-x-6*r)*72000>1LL*k*r*(2*v+246*(r+1)))return;
    }'''.replace('COL','132'if gate=='H'else'252'))
    if gate in 'ABE':
        first=gate=='A'
        t=1284 if first else 1243
        match=f'    if({t}>0&&max(g+1,1137)+5*(stopAt-day)<{t})return;'
        s=chan.inject(s,match,r'''    if(max(g+1,1137)*1000+4001*(stopAt-day)<DEST)return;'''.replace('DEST',dict(A='1291000',B='1243000',E='1254000')[gate]))
    return n-start,m,compactY(billboardQ(s,l)),pw.corridorP()
if __name__=='__main__':
    for w in sys.argv[1:]:trialQ(w,tariffPilot)
~~~~~~

<a id="src-qmarket-py"></a>
## qmarket.py

[回到本节](README.md)

~~~~~~python
"""Receivers for the same dated, entirely authenticated receipts in Vault6.
No local scratch shipment is an audit input."""
from qcheck import *
from qprice import slopeQ
from qwind import windQ
from qport import billWQ
from qstock import harvestQ,QS
from qrelay import nextQ
def filterQ(keys,last):
    def supply(d,act):
        entries=[];file=d/'grid.arm';lo=1<<14;count=0
        with file.open('wb')as F:
            for w in keys:
                r=read(QA/(w+'.entry.json'))
                old=r['extra']
                raw,record=getShelf(w)
                need(not r['summary']['terminal'] and old['stock']==record and
                     old['N']==record[0]and old['limit']-22>=last,'census '+w)
                x=np.frombuffer(raw,dtype='<i4').reshape(-1,16)[:,0]
                need((x[:-1]<=x[1:]).all()and x[0]<=x[-1]<=old['limit']-22,'chronology')
                lo=min(lo,x[0]);j=int(x.searchsorted(last,side='right'))
                entries.append([w,int(x[0]),int(x[-1]),j,record[-1],latestQ(w)])
                F.write(raw[:64*j])
                count+=j
        return dict(rows=entries,through=last,gross=count,first=int(lo),tape=sh(file))
    return supply
HOTQ={
 'press0':(postQ,'op_219_0_29','ice0b',None),
 'press1':(postQ,'op_219_1_29','ice1b','press0'),
 'press2':(windQ,'op_219_1_1','chillb','press1'),
 'press3':(slopeQ,'op_219_1_360_1','twill0b','press2'),
 'press4':(slopeQ,'op_219_2_360_1',None,'press3'),
 'up0':(postQ,'r_219_0_29','barn0b',None),
 'up1':(postQ,'r_219_1_29','barn1b','up0'),
 'up2':(postQ,'r_219_2_29',None,'up1'),
 'return':(billWQ,'opr_185_0_2',None,None),
}
SAILQ={
 'dockA':('A_154_67_0_0',None,None),
 'dockB':('B_138_67_0_0',None,None),
 'dockH':('H_113_67_2_0',None,None),
 'dockV0':('V_125_67_0_0','raftVb',None),
 'dockV1':('V_124_67_2_0',None,'dockV0'),
}
def surfaceQ(k):
    if k in STEPS:return stagesQ(k)
    if k in SAILQ:
        arg,tag,prior=SAILQ[k]
        state=read(QS/'cover.json')
        raw=gzip.decompress((QS/'cover.bin.gz').read_bytes())
        need(state['all']==digestH(raw)and state['horizon']==127,'open ledger')
        n,m,s,b,hook=nextQ(arg,raw)
        def install(d,act):
            hook(d)
            need(sh(d/'grid.arm')==state['all'],'write')
            return dict(received=state['all'],tapes=state['packets'])
        return n,m,redH(s),b,tag,prior,install,None
    fun,code,tag,prior=HOTQ[k]
    gs,fee,*rest=code.split('_')
    n,m,s,b,_=fun(code)
    last=int(fee)-9 if fun==billWQ else min(195,int(fee)-22)
    keys=[w for group in gs for w in groupsZ(group).split('+')]
    return n,m,redH(s),b,tag,prior,filterQ(keys,last),None
if __name__=='__main__':testsQ(sys.argv[1:],surfaceQ)
~~~~~~

<a id="src-qpeak-py"></a>
## qpeak.py

[回到本节](README.md)

~~~~~~python
from qgrit import *
def rimQ(data):
    n,m,k=map(int,data.split('_'))
    n,m,s,grid=ledgeQ(n,m,3)
    if k:
        add=r'''    key|=K(a.high)<<38;
    key|=K(a.u>0?1:a.d>0?2:0)<<59;
    int v=max<int>(a.r,a.wr[0]);
    if(v>1080){
        key|=K(1+(a.wr[3]>1080)+(a.wr[2]>1080)+(a.wr[1]>1080)+(a.wr[0]>1080))<<49;
        key|=K(a.ay/1200)<<54;
        if(CASE>=2)key|=K(min(31,(v-1080)/240+1))<<42;
    }
    if(CASE>=3){
        key|=K(min(15,int(a.jump)))<<34;
        key|=K(a.ay/912)<<55;
        key|=K(a.clk/3)<<56;
    }
'''.replace('CASE',str(k))
        s=chan.inject(s,'    if(mode&2)key|=',add+'    if(mode&2)key|=')
    return n,m,s,grid
if __name__=='__main__':
    for z in sys.argv[1:]:trialQ(z,rimQ)
~~~~~~

<a id="src-qport-py"></a>
## qport.py

[回到本节](README.md)

~~~~~~python
from qpost import *
def acrossQ(s,m,near=False):
    # Overachieve by asking for 1416 in the whole room.
    s=between(s,'    if(x<12||y>211)return;','    Meta &m=at(x,y);',r'''    req(y>=12,"headroom");
    int g=1472-y;
    if(g>=1416){
        early(x,y,q,a);return;
    }
    if(x<12||y>211)return;
    req(x<=324,"column");
''')
    s=between(s,'    if(y<=21){', '    census(0,x);census(1,g-1255);',r'''    if(!permitted(x,y,q,a))return;
    int left=stopAt-day;
    if(max(g+1,1337)+RATE*left<1416)return;
'''.replace('RATE',str(m)))
    if near:
        s=mx.overlay(s,[('    if(g>=1416){','    if((g>=1416&&x<=35)||g>=1451){'),('    trans[1]++;\n    if(x>=421){early', '    trans[1]++;\n    if(x>=421||(x<=11&&y<=56)){early')])
    if near==2:
        s=mx.overlay(s,[('g>=1416&&x<=35','g>=1416&&x<=11'),
          ('    if(x+hi>=421', '''    if(x+lo<=11&&p.edge[h0][0]<=11&&y<=56)early(11,y,q,a);
    if(x+hi>=421''')])
    return s
def westboundQ(groups,fee,stage,near):
    m=67;keys=[w for k in groups for w in groupsZ(k).split('+')]
    last=max(latestQ(w)for w in keys)
    f=min(firstZ(k)for k in groups)
    l=fee-9
    s=acrossQ(stagesZ(taperQ(fenceQ(sendQ(f,l,m,int(last!=0))),f,last),stage),5 if last else 5,near)
    def seed(t):
        with (t/'grid.arm').open('wb')as file:
            for w in keys:
                a=stockQ(w)
                need(a['t'][-1]>=l,'late')
                file.write(a[a['t']<=l].tobytes())
    return fee-1-f,m,s,hb.harbor_grid(),seed
def billWQ(k):
    ks,*r=k.split('_')
    return westboundQ(ks,*map(int,r))
if __name__=='__main__':
    for w in sys.argv[1:]:trialQ(w,billWQ)
~~~~~~

<a id="src-qpost-py"></a>
## qpost.py

[回到本节](README.md)

~~~~~~python
"""Ask for prefixes of the last ascent, rather than transfers that can
only arrive too late to use it. Late bodies may have all lateral credit."""
from qband import *
from qpeak import rimQ
def postclockQ(s,age=29):
    need(22<=age<=31,'use within chosen window')
    return mx.overlay(s,[
      ('        if(left<22)return;',f'        if(left<{age+1})return;'),
      ('1371+8*(left-22)',f'1371+8*(left-{age+1})'),
      ('int w=left-21',f'int w=left-{age}')])
def postQ(tag):
    ks,fee,stage,p=tag.split('_');p=int(p);fee=int(fee)
    n,m,s,b,sender=combineQ(ks,fee,int(stage))
    need(fee>=212 and fee<=222+int(ks[0]in 'opr')*3,'support')
    # Below C at date fee-p the conclusion is independent of the ticket.
    s=postclockQ(s,p)
    return n,m,s,b,sender
if __name__=='__main__':
    for w in sys.argv[1:]:trialQ(w,postQ)
~~~~~~

<a id="src-qprice-py"></a>
## qprice.py

[回到本节](README.md)

~~~~~~python
"""Post-V B: reprice by causal alternatives, not one hot maximum."""
from qwind import *
def salaryQ(s,cap,shape=1):
    # With a simultaneously fast right heading, any still-real
    # extra height must be from an ordinary, not a boosted WB.
    p='        bank(p.x,1472-p.g,p.q,p.a);'
    return chan.inject(s,p,r'''        if(p.q==N||p.q==C){
            Sky c=p.a;c.r=cl(c.r,CAP*XS);
            c.u=cl(c.u,SLOW*YS);
            if(c.r+c.l>=0&&c.u+c.d>=0)bank(p.x,1472-p.g,p.q,c);
            if(p.a.r<=CAP*XS)continue;
            p.a.l=cl(p.a.l,-CAP*XS);
            int z=p.g>=1325?171:p.g>=1313?206:p.g>=1309?221:236;
            p.a.u=cl(p.a.u,z*YS);if(p.a.u+p.a.d<0)continue;
        }
'''.replace('CAP',str(cap)).replace('SLOW','236'if shape else '290')+p)
def slopeQ(k):
    ks,j,t,c,m=k.split('_')
    n,v,s,g,h=postQ(ks+'_'+j+'_'+t+'_29')
    if m=='1':
        f=min(firstZ(o)for o in ks)
        s=effectQ(s,f,147,1)
    return n,v,salaryQ(s,int(c),int(m)),g,h
if __name__=='__main__':
    for k in sys.argv[1:]:trialQ(k,slopeQ)
~~~~~~

<a id="src-qpurse-py"></a>
## qpurse.py

[回到本节](README.md)

~~~~~~python
"""K to dated open windows. A letter can be scheduled no *later*
than its first real delivery by static cover dominance. Both
sides of a transfer are normal runs. No import of game states."""
from qsat import *
import contextlib,io
from types import FunctionType
def calyxQ(s):
    s=between(s,'void early(int x,int y,int q,Sky a){','void census(',r'''#include <map>
struct Receipt{int date,xx,h,q;Sky a;};
map<K,Receipt> cards;
uint64_t billed=0,items=0;
ofstream cashier;
void closeDay(){
    for(auto &c:cards){
        cashier.write((const char*)&c.second,sizeof(Receipt));
        items++;
    }
    cards.clear();
}
void early(int x,int y,int q,Sky a){
    req(x>=405&&x<431&&y>=38,"address");
    if(y>120)return;
    const int h=1248-y;
    int xx=max(2012,1600+x);
    if(a.kick&127)gauge[9]=max(gauge[9],a.kick&127);
    ++billed;
    // Do not reuse the kick bit as either a wall slide or brick.
    a.kick=0;
    K k=xx+(K(y)<<12)+(K(q)<<20)+(K(a.mark)<<25);
    if(dash(q))k|=K(a.clk)<<26;
    k|=K(a.u>0?1:a.d>0?2:0)<<30;
    k|=K(a.leg+2*a.i1)<<32;
    k|=K(a.jump>0||a.half>0)<<34;
    k|=K(a.high>0)<<35;
    k|=K(a.attack>0)<<36;
    k|=K(min(31,max(0,int(a.r))/300))<<37;
    auto &b=cards[k];
    if(b.date){
        req(b.date==day&&b.xx==xx&&b.h==h&&b.q==q&&b.a.mark==a.mark&&
            (!dash(q)||b.a.clk==a.clk),"merger");
        b.a.join(a);
    }else b=Receipt{day,xx,h,q,a};
}
''')
    return mx.overlay(s,[('    Tank u,v;src=&u;dst=&v;launch();',r'''    static_assert(sizeof(Receipt)==64);
    cashier.open(string(argv[1])+".arm",ios::binary);
    req(cashier.good(),"open");
    Tank u,v;src=&u;dst=&v;launch();'''),
        ('        drive();','        drive();closeDay();'),
        ('    if(recordArcs)finishArcs',r'''    cashier.close();req(cashier.good(),"write");
    cout<<"Cards "<<billed<<' '<<items<<endl;
    if(recordArcs)finishArcs''')])
def receiptQ(n=123):
    return calyxQ(superQ(bounceK(slopeV(doorSource('stem',n,[])))))
def createQ(k,n=123):
    s=receiptQ(n)
    return trialsH(k,n,64,s,arms=True,folder=QT,footprint=pfm.tu.across(),timeout=521)
def statementsQ(k):
    with contextlib.redirect_stdout(io.StringIO()):
        return FunctionType(viewV.__code__,dict(viewV.__globals__,VP=QT))(k)
if __name__=='__main__':
    for name in sys.argv[1:]:
        k,_,t=name.partition(':')
        if t:createQ(k,int(t))
        a=statementsQ(k)
        print(len(a))
        for j in sorted(set(a['t'])):
            v=a[a['t']==j]
            print(j,len(v),max(v['r'])//6,max(v['g']),max(v['ra']),max(v['la']),max(v['high']),max(v['x']),min(v['r']),max(v['l']))
~~~~~~

<a id="src-qquick-py"></a>
## qquick.py

[回到本节](README.md)

~~~~~~python
from qbase import *
def originQ(arg):
    sty,n,lev=arg.split('_');n=int(n);lev=int(lev)
    s=bounceK(slopeV(doorSource(sty,n,[])))
    out=r'''    int g=1248-y;
    if(y>120)return;
    int p=g<1136?0:g<1144?1:g<1158?2:g<1170?3:g<1188?4:g<1200?5:6;
    int v=max(int(a.r),int(a.wr[0]));
    if(v>gauge[p]){
        gauge[p]=v;
        cout<<"Z "<<day<<" "<<p<<" ";print(address(x,y,q,a,0),a);cout<<"\n";
    }
    gauge[7]=max(gauge[7],g);gauge[8]=max(gauge[8],x);
    gauge[9]=max(gauge[9],int(a.wr[0]));
'''
    if lev==1:out=out.replace("if(y>120)","if(y>120||q!=N)")
    s=between(s,'    terminal();\n    if(victory<0)', 'void settle(',out+'}\nvoid census(int,int){}\n')
    return n,64,s,pfm.tu.across()
def showQ(name):
    t=[l.split() for l in (QT/(name+'.out')).read_text().splitlines()]
    z={}
    for a in t:
        if a[0]!='Z':continue
        _,d,i,x,y,q,charge,clk,r,l,u,dy,*_=a;z[d,i]='%3d'%(int(r)/6)+'%s%2d'%(q,int(clk))
    for i in t:
        if i[0].isdigit()and int(i[0])>=99:print(i[0],i[1],i[12:15],*[z.get((i[0],str(j)),' '*6)for j in range(7)])
if __name__=='__main__':
    for k in sys.argv[1:]:
        if ':'in k:trialQ(k,originQ)
        showQ(k.split(':')[0])
~~~~~~

<a id="src-qrelay-py"></a>
## qrelay.py

[回到本节](README.md)

~~~~~~python
"""Intersect a first-reached aperture and the old chronological envelope
during allocation, not after first buying a particular action."""
from qwheel import *
from qpurse import *
def acceptQ(s,n,gift=128,c=0):
    # Previous action clocks are not necessarily all in the shipment. Give
    # them if needed. Convert signs using 1px/s outward rounding.
    a=s.index('void purchase(){')
    b=s.index('#ifndef PROFILE',a)
    old=s[a:b];code=re.findall(r'if\(day<(\d+)\)firstTab.put',s)
    need(len(code)==1,'bound')
    # A single board derivative is adequate after 127.
    tail=''
    rows=tariffQ(0)
    def pr(terms):
        return ',\n'.join('    {%d,%d,%d,%d,%d}'%tuple(w) for w in terms)
    if n>=gift+1:
        tail='    if(day==%d){\n'%(gift-105+1)+old.replace('void purchase(){','').replace(
            'if(p[0]==day)','if(p[0]==15)')
        # In original placement, all tickets with d=119 come at 15.
    upper=max(min(gift,n-1),105)
    s=chan.inject(s,'if(day<'+code[0]+')firstTab.put','if(day<'+str(upper-104)+')firstTab.put')
    new=r'''struct Receipt{int date,xx,h,q;Sky a;};
static_assert(sizeof(Receipt)==64);
vector<Receipt> dataQ[160];
unsigned countQ=0;
void loadQ(string path){
    ifstream file(path+".arm",ios::binary);req(file.good(),"missing");
    constexpr int before[][5]={
TABLE};
    Receipt z{};
    while(file.read((char*)&z,sizeof(z))){
        const int h=z.h,xx=z.xx,q=z.q;
        req(z.date>0&&z.date<GIFT&&h>=1128&&h<=1210&&xx>=2012&&xx<=2035&&q>=0&&q<=L,"field");
        if(z.date>=END)continue;
        if(q!=N&&q!=B&&q!=R&&q!=L&&q!=S)continue;
        const Sky a=z.a;
        int16_t keep[160];fill(begin(keep),end(keep),-1);
        for(auto &offer:before){
            if(h<offer[1]||h>offer[2]||xx>offer[3])continue;
            int t=max(offer[0],z.date);
            int m=min(offer[4]*XS,int(a.r)+XS);
            keep[t]=max<int>(keep[t],m);
        }
        int already=-1;
        for(int t=max(105,z.date);t<min(GIFT,END);++t)if(keep[t]>already){
            Receipt p=z;p.date=t;
            Sky &b=p.a;
            b.r=keep[t];b.l=min(0,int(b.l)+XS);
            if(b.r+b.l<0)continue;
            already=keep[t];
            b.zap();b.zeroX();b.zeroY();b.grace=b.ground=b.kick=0;
            b.charged=1;b.hop=1;b.either();if(h>1205)b.shortOnly();
            b.high=0;
            int rise=q==N?120:q==B?170:0;
            b.u=cl(int(b.u)+YS,rise*YS);
            b.d=cl(int(b.d)+YS,240*YS);
            if(q==B)b.d=cl(b.d,-169*YS);
            if(q==S)b.u=cl(b.u,-169*YS);
            if(b.u+b.d<0)continue;
            if(STY>=1){
                b.attack=b.extra=b.i2=18;b.jump=b.half=11;b.refund=12;
                if(q==N)b.clk=12;
            }
            dataQ[t+1-105].push_back(p);
            ++countQ;
        }
    }
    req(file.eof()&&!file.gcount()&&countQ>0,"length");
}
void purchase(){
    for(const auto &p:dataQ[day]){
        blank=false;
        const int x=p.xx-1960,y=1392-p.h;
        req(!rock(x,y),"arrival");
        bank(x,y,p.q,p.a);
    }
LATE
}
'''.replace('TABLE',pr(rows)).replace('GIFT',str(gift)).replace('END',str(n)).replace('STY',str(c)).replace('LATE',tail)
    return chan.inject(between(s,'void purchase(){','#ifndef PROFILE',new),
         '    Tank u,v;src=&u;dst=&v;launch();', '    loadQ(argv[1]);\n    Tank u,v;src=&u;dst=&v;launch();')
def nextQ(code,src=None):
    target,N,mode,style,launch=code.split('_')
    n,m,l,c=map(int,(N,mode,style,launch))
    if target in 'HV':
        kd,m,s,z=wheelQ('_'.join((target,N,style,mode,'1')))
    else:
        kd,m,s,z=viewQ('_'.join((target,'0',N,mode,style,'3')))
    need(kd==n-105 and n<=158,'span')
    s=acceptQ(s,n,128,c)
    def send(t):
        (t/'grid.arm').write_bytes((QT/'plant.arm').read_bytes() if src is None else src)
    return kd,m,s,z,send
if __name__=='__main__':
    for arg in sys.argv[1:]:trialQ(arg,nextQ)
~~~~~~

<a id="src-qrobust-py"></a>
## qrobust.py

[回到本节](README.md)

~~~~~~python
from qrelay import *
def openQ(label,src=None):
    gate,N,M,level,scope=label.split('_');n,m,l,k=map(int,[N,M,level,scope])
    if gate in 'HV':
        need(n<=127,'before late gifts')
        kd,m,s,g=wheelQ('_'.join((gate,N,level,M,'1')))
    else:
        kd,m,s,g=viewQ('_'.join((gate,'0',N,M,level,'0')))
    need(kd==n-105,'clock')
    s=acceptQ(s,n,128,k)
    s=mx.overlay(s,[('if(q!=N&&q!=B&&q!=R&&q!=L&&q!=S)continue;',
        'req(q==N||q==B||q==R||q==S||q==D,"mode");'),
       ('b.high=0;', 'req(!b.high,"lease");') if s.count('b.high=0;')==1 else
       ('            b.high=0;', '            req(!b.high,"lease");')])
    def send(t):
        (t/'grid.arm').write_bytes((QT/'plant.arm').read_bytes() if src is None else src)
    return kd,m,s,g,send
if __name__=='__main__':
    for arg in sys.argv[1:]:trialQ(arg,openQ)
~~~~~~

<a id="src-qsat-py"></a>
## qsat.py

[回到本节](README.md)

~~~~~~python
"""Compressed forward cover: use dominance at each static-phase boundary,
never transposing work across a temporal constraint that depends on equality."""
from qquick import *
def superQ(s,phases=7):
    s=chan.inject(s,'void drive(){',r'''long long counts[3][3];
struct Register{
    Tank cache;
    void charge(Tank& block,int g){
      auto &f=cache;
      auto &v=block.z;size_t k=0;
      counts[g][0]+=v.size();
      for(auto &packet:v){
        K id=packet.id;
        Sky a=packet.a;
        int i=f.mix(id)&f.mask;
        while(f.head[i]&&f.z[f.head[i]-1].id!=id)i=(i+1)&f.mask;
        if(f.head[i]){
            auto &e=f.z[f.head[i]-1];
            req(e.id==packet.id&&e.a.mark==a.mark&&(!dash(phase(id))||e.a.clk==a.clk),"static tag");
            req(e.prev<(unsigned)day,"date");
            if(e.a.covers(a)){
                counts[g][1]++;
                continue;
            }
            counts[g][2]++;
            e.a.join(a); e.prev=day;
            a=e.a;
        }else{
            f.put(id,a,day);
        }
        v[k++]={packet.id,packet.prev,packet.score,a};
      }
      v.resize(k);
    }
    void state(int g){cout<<' '<<cache.z.size()<<' '<<counts[g][0]<<' '<<counts[g][1]<<' '<<counts[g][2];}
};
Register spent[3];
void drive(){
    req(!recordArcs&&!history&&liveMask.empty(),"no ordered filter");
    if(PHASES&1)spent[0].charge(*src,0);'''.replace('PHASES',str(phases)))
    s=mx.overlay(s,[('    for(auto &z:firstTab.z){',f'    if({phases}&2)spent[1].charge(firstTab,1);\n    for(auto &z:firstTab.z)'+ '{'),
        ('    for(auto &z:lastTab.z){',f'    if({phases}&4)spent[2].charge(lastTab,2);\n    for(auto &z:lastTab.z)'+'{'),
        ('        for(auto j:trans)cout<<j<<\' \';','''        for(auto j:trans)cout<<j<<' ';
        for(int i=0;i<3;i++)spent[i].state(i);''')])
    return s
pfm.su.rules['stem']='''if(x>=144&&channel>=950)flags|=1+32;'''
def supplyQ(tag):
    n,m,s,z=originQ(tag)
    return n,m,superQ(s),z
def billQ(k,formula=supplyQ):
    t=trialQ(k,formula);print(t.splitlines()[-2],flush=True)
if __name__=='__main__':
    for k in sys.argv[1:]:billQ(k)
~~~~~~

<a id="src-qshed-py"></a>
## qshed.py

[回到本节](README.md)

~~~~~~python
from qwind import *
def shedQ(code):
    ks,j,t,c=code.split('_')
    n,m,s,b,seed=postQ(ks+'_'+j+'_'+t+'_29')
    z=effectQ(s,0,0,2)
    z=chan.inject(z,'cl(p.a.u,171*YS);',f'cl(p.a.u,{int(c)}*YS);')
    return n,m,z,b,seed
if __name__=='__main__':
    for k in sys.argv[1:]:trialQ(k,shedQ)
~~~~~~

<a id="src-qstock-py"></a>
## qstock.py

[回到本节](README.md)

~~~~~~python
from qpurse import *
QS=QU/'audit'
def scalarQ(n=127):
    s=receiptQ(n)
    s=between(s,'        struct Triple{','    bool covers(',r'''        auto a=bit_cast<array<int16_t,24>>(*this);
        auto b=bit_cast<array<int16_t,24>>(p);
        for(int i=0;i<16;i++)a[i]=max(a[i],b[i]);
        auto x=bit_cast<array<uint8_t,48>>(a),y=bit_cast<array<uint8_t,48>>(b);
        for(int i=32;i<48;i++)x[i]=max(x[i],y[i]);
        *this=bit_cast<Sky>(x);
    }
''')
    s=between(s,'        auto v=*this;v.join(b);','\n    }\n};\nstatic_assert(sizeof(Sky)',r'''        auto v=bit_cast<array<int16_t,24>>(*this),w=bit_cast<array<int16_t,24>>(b);
        for(int i=0;i<16;i++)if(v[i]<w[i])return false;
        auto x=bit_cast<array<uint8_t,48>>(*this),y=bit_cast<array<uint8_t,48>>(b);
        for(int i=32;i<48;i++)if(x[i]<y[i])return false;
        return true;''')
    s=between(s,'        x^=x>>30;', '    void init(', '''        x^=x>>33;x*=0xff51afd7ed558ccdULL;
        x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;return x^(x>>33);
    }
''')
    s=chan.inject(s,'    for(unsigned i=0;i<src->z.size();i++){','    for(size_t i=src->z.size();i-- >0;){')
    for k in ('firstTab','lastTab'):
        s=chan.inject(s,'    for(auto &z:'+k+'.z){','    for(size_t i='+k+'.z.size();i-- >0;){auto &z='+k+'.z[i];')
    return s
def harvestQ(verify=False,mark=False):
    # Initial proposals are regenerated by scalar code, matched in full, and sealed.
    original=receiptQ(127).encode()
    s=scalarQ(127)
    crop=QS/'cover.bin.gz';logfile=QS/'cover.log';prog=QS/'cover.cpp'
    QS.mkdir(exist_ok=True)
    grid=pfm.tu.across()
    if verify:
        with tempfile.TemporaryDirectory(dir=QT)as work:
            d=Path(work);path=d/'grid';path.write_bytes(grid.encode())
            t=time.monotonic()
            try:
                executable=chan.hall.compile(d,s)
                log=wsl(executable,path,'127','64','0','-','-',timeout=549).encode()
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
                z=QT/f'cover-{time.time_ns()}.log'
                z.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
                print(z.name,str(exc.stderr)[:230],str(exc.stdout)[-121:]);raise
            print('cover',round(time.monotonic()-t,2),flush=True)
            raw=(d/'grid.arm').read_bytes()
        if mark:
            need(raw==(QT/'plant.arm').read_bytes(),'first sale')
            need(log==(QT/'plant.out').read_bytes(),'first trace')
            depositH(crop,gzip.compress(raw,compresslevel=5,mtime=0),True)
        need(raw==gzip.decompress(crop.read_bytes()),'full tape')
        depositH(logfile,log,mark);depositH(prog,s.encode(),mark)
    else:
        need(not mark and prog.read_bytes()==s.encode(),'source')
        log=logfile.read_bytes();raw=gzip.decompress(crop.read_bytes())
    rows=log.decode().splitlines()
    days=[list(map(int,z.split()))for z in rows[:-2]]
    need(len(days)==127 and [x[0]for x in days]==list(range(1,128)) and days[0][1]==18375,'initial')
    need(rows[-2]=='Cards 2091774 220285' and rows[-1]=='excluded 127' and len(raw)==64*220285,'count')
    parts=[]
    for i in range(3):
        tail=days[-1][20+4*i:24+4*i]
        need(len(tail)==4 and sum(tail[2:])+tail[0]==tail[1],'day ledger')
        parts.append(tail)
    dt=statetypeQ()
    a=np.frombuffer(raw,dtype=dt)
    need(set(a['q'])=={0,4,5,6,7} and a['x'].min()==2012 and a['x'].max()==2018,'lead')
    need(a['l'].max()==0 and a['ra'].max()==a['la'].max()==0 and
            a['high'].max()==0 and a['u'][a['q']==0].max()==7200,'features')
    need(a['d'][a['q']==4].max()==-10182 and a['u'][a['q']==6].max()==-10182,'diagonal')
    stamp=dict(book=sh(crop),all=digestH(raw),compiled=sh(prog),first=digestH(original),
        grid=digestH(grid.encode()),log=sh(logfile),counts=parts,visits=days[-1][15:18],
        starts=days[0][1],purchases=2091774,packets=len(a),leading=int(a['t'].min()),
        horizon=int(a['t'].max()),signatures=sorted([[int(x),int(sum(a['q']==x))]for x in set(a['q'])]))
    keep(QS/'cover.json',stamp,mark)
    return stamp
def statetypeQ():
    return np.dtype([('t','i4'),('x','i4'),('g','i4'),('q','i4')]+[(t,'i2')for t in
        'r l u d ax bx ay by ra rb rc rd la lb lc ld'.split()]+[(t,'u1')for t in
        'clk grace mark attack jump half high refund hop ground charged leg kick extra i1 i2'.split()])
if __name__=='__main__':
    act=sys.argv[1:]
    need(act in (['mark'],['check'],[]),'verb')
    print(harvestQ(bool(act),act==['mark'])['counts'])
~~~~~~

<a id="src-qstrict-py"></a>
## qstrict.py

[回到本节](README.md)

~~~~~~python
from qleaf import *
def fenceQ(s,c=7):
    if c&1:
        s=chan.inject(s,'            if(!t.floor||a.d<0||t.poison)continue;',
           '''            if(!t.floor||a.d<0||t.poison||(x>=85&&x<=107&&y==104))continue;''')
    if c&2:
        s=chan.inject(s,'            if(!t.floor||a.d<0||t.poison', '''            if((x>=45&&x<=67&&y==144)||(x>=157&&x<=179&&y==160))continue;
            if(!t.floor||a.d<0||t.poison''')
    if c&4:
        s=chan.inject(s,'        for(int t=py-1;t<=py+1;t++)settle(x,t,N,b);',
         '''        for(int t=py-1;t<=py+1;t++)settle(x,t,N,b);
        if(y>=py+3&&y<=py+6){
            if(a.u<=0)return;
            a.d=cl(a.d,0);
        }''')
    return s
def strictQ(k):
    p,l=k.rsplit('_',1)
    n,m,s,grid,*f=(cutQ if p[0]in 'abopr'else leavesQ)(p)
    return n,m,fenceQ(s,int(l)),grid,*f
if __name__=='__main__':
    for k in sys.argv[1:]:trialQ(k,strictQ)
~~~~~~

<a id="src-qtreat-py"></a>
## qtreat.py

[回到本节](README.md)

~~~~~~python
from qview import *
def leanQ(s,k,cap=1175):
    if k<=0:return s
    t=r'''        const int alt=1392-y;
        // A fresh normal jump lease came from a dry surface below
        // 1145, or from the distant rock at X<=1745.
        if(alt>=CEIL){
            for(int mark:{0,1}){
                Sky c=a;c.r=cl(c.r,172*XS);c.mark=mark;
                bank(x,y,N,c);
            }
            a.jump=a.half=0;
            if(FILTER>1)a.u=min<int>(a.u,85*YS);
            if(FILTER>2)a.u=min<int>(a.u,55*YS);
            if(FILTER>3)a.u=min<int>(a.u,5*YS);
        }
'''.replace('CEIL',str(cap)).replace('FILTER',str(k))
    p='        a.u=120*YS;'
    s=chan.inject(s,p,p+'\n'+t)
    if k>=5:
        s=chan.inject(s,'        a.mark=0;a.vy(0);', r'''        a.mark=0;a.vy(0);
        a.attack=0;a.jump=a.half=11;''')
    return s
def bulkQ(label):
    key,dt,m,l,c,*more=label.split('_')
    n,m,s,b=costQ(key,0,*map(int,(dt,m,l)),3)
    s=leanQ(s,int(c),int(more[0])if more else 1175)
    return n,m,compactY(s),b
if __name__=='__main__':
    for w in sys.argv[1:]:trialQ(w,bulkQ)
~~~~~~

<a id="src-qtry-py"></a>
## qtry.py

[回到本节](README.md)

~~~~~~python
"""Intentional damage is restricted to a temporary copy. No changed result used as a fee."""
from qcontrols import *
def lostQ(k,mode):
    n,m,s,grid,tag,prior,*more=choiceQ(k)
    start,check=more or (None,None)
    base=read(QY/(k+'.entry.json'))
    need(sh(QY/(k+'.cpp'))==base['code']==digestH(s.encode()),'unchanged program')
    if k=='press4':
        n,m,wide,g,_=windQ('op_219_2_1')
        need(g==grid and not tag and prior=='press3','single ablation')
        prior='press2'
        s=redH(wide)
    with tempfile.TemporaryDirectory(dir=QT)as path:
        d=Path(path);f=d/'grid';f.write_bytes(grid.encode())
        exe=chan.hall.compile(d,s)
        arm=d/'grid.arm'
        if start: start(d,'read')
        mask=None;given=None
        if k=='blue':
            v=arm.read_bytes();need(len(v)==351522*64,'unit')
            arm.write_bytes(v[64:])
            given=sh(arm)
        elif k=='cap0':
            mask=d/'mask';mask.write_bytes(b'\0'*4*(n+1))
            given=sh(mask)
        elif k=='press4':
            mask=inheritQ(readMaskQ)(prior,k,None,d,{},False)
            given=sh(mask)
        else:raise ValueError(k)
        try:
            if k=='cap0':
                wrong=wsl(exe,f,str(n),str(m),'0','-',mask,timeout=130)
                need('terminal 0' in wrong,'precondition is not a positive certificate')
                args=[mask,'-']
            else:args=['-',mask or '-']
            log=wsl(exe,f,str(n),str(m),'0',*args,timeout=535)
        except subprocess.CalledProcessError as err:
            code=err.returncode;r=err.stderr.strip()
            if k=='blue':need(code==4 and r=='missing packet','incomplete account')
            else:need(code==5 and r.startswith('failed clearance '),'open history')
            sample=[code,r]
        else:
            need(k=='press4' and 'terminal 0'in log,'failed falsifier')
            sample=[0,log.strip().splitlines()[-1]]
        item=dict(job=k,change=mode,program=digestH(s.encode()),given=given,result=sample)
    if k=='cap0':
        item['miswired']=wrong.strip().splitlines()[-1]
        need(sample[1].endswith(' 1 1'),'positive infection')
    print(k,sample,flush=True)
    return item
probesQ={'blue':'missing','cap0':'blank','press4':'wide'}
def jobsQ(act,names):
    return [runQ(act,k)for k in names]
def runQ(act,k):
    need(act in ('write','check','read'),'command')
    mode=probesQ[k];file=QU/(k+'-'+mode+'.json')
    if act!='read':
        need(act!='write' or not file.exists(),'protected')
        keep(file,lostQ(k,mode),act=='write')
    return read(file)
if __name__=='__main__':jobsQ(sys.argv[1],sys.argv[2:] or list(probesQ))
~~~~~~

<a id="src-qview-py"></a>
## qview.py

[回到本节](README.md)

~~~~~~python
"""Receiver for stationary 6b at both altitudes. No unsafe clamp is
assumed impossible or fatal. E monitors just that first event."""
from qlens import *
def headroomQ(s):
    s=between(s,'inline int boardAt','inline bool lip(',r'''inline int boardAt(int x,int y){
    if(x>=69&&x<=107&&y>=204)return 264;
    if(x>=61&&x<=83)return 104;
    if(x>=189&&x<=211&&y>=90)return 104;
    if(x>=197&&x<=219)return 64;
    return 390;
}
''')
    s=mx.overlay(s,[('H=274','H=330'),('bool solid[39]','bool solid[46]'),
        ('K key=x+(K(y)<<9)','K key=x+K(y)*405'),
        ('return k&511;', 'return (k&131071)%405;'),
        ('return k>>9&255;', 'return (k&131071)/405;'),
        ('y<=255,"stamp', 'y<=311,"stamp'),
        ('return x+(y<<9)+(k<<17);','return x+y*405+(k<<17);'),
        ('if(y>255)return;', 'if(y>311)return;'),
        ('||(g>=1324&&stopAt-day>=4)',''),
        ('    if(g>=1324||x>=365)return;', '    if(x>=365)return;'),
        ('        if(g<=1210)return;', '        if(g<=1210||g>=1296)return;')])
    s=s.replace('1336-', '1392-')
    return s
def viewR():
    prev=pw.corridorP().splitlines()
    _,_,_,F=pw.atlas()
    head=[''.join('1'if (1960//8+i-3,j-1392//8-3)in F else '0'for i in range(62))for j in range(7)]
    need(prev[0]=='2'and len(prev)==42,'actors')
    return '\n'.join(['2','152 197 8 3','216 229 16 3']+head+prev[3:])+'\n'
def flagsQ(s,sty):
    if sty==0:return s
    key1='''    key|=K(a.leg+2*a.i1)<<55;
    if(y<188){
        key|=K(a.d>=0)<<57;
        if(a.r>800)key|=K(min(31,1+(a.r-800)/250))<<42;
        key|=K(bool(a.jump||a.half))<<37;
    }
'''
    key2='''    if(x<=76&&y<=188){
        key|=K(bool(a.attack))<<58;
        key|=K(min(12,(int)a.clk))<<38;
        key|=K(a.high)<<48;
        key|=K(a.l>500?min(7,1+(a.l-500)/240):0)<<59;
    }
'''
    key3='''    if(y<=218&&x>=79){
        key|=K(min(12,(int)a.clk))<<38;
        key|=K(a.high)<<48;
        key|=K(min(127,max(0,int(a.r)+59)/60))<<42;
        key|=K(a.u>=0)<<59;
        key|=K(a.ay/1050)<<60;
    }
'''
    return chan.inject(s,'    if(day<=6)key|=', key1+(key2 if sty>=2 else'')+(key3 if sty>=3 else'')+'    if(day<=6)key|=')
def seedlingsQ(s,step):
    if not step:return s
    code='''        a.l=0;
        a.zap();
'''
    if step>=2:
        code+='''        if(y<187)a.shortOnly();
'''
    k0='''        a.mark=0;
        bank(x,y,N,a);'''
    s=chan.inject(s,k0,code+k0)
    if step>=1:
        # Only N, horizontal and diagonal. D and U not in the hypotheses.
        s=between(s,'''        bank(x,y,C,a);
        a.mark=0;''','        for(int age=1;age<=10;age++){','''        a.mark=0;a.vy(0);
''')
        s=between(s,'            b.mark=0;b.vx(0);b.zap();','        }\n      }\n    }\n}\n#ifndef PROFILE','')
        s=chan.inject(s,'            b.u=170*YS;b.d=0;\n            bank(x,y,B,b);',
            '            b.u=170*YS;b.d=-169*YS;\n            bank(x,y,B,b);')
    if step>=3:
        s=chan.inject(s,'        a.l=0;\n        a.zap();', '''        a.l=0;a.zap();a.high=0;
        a.u=120*YS;''')
    if step>=4:
        s=chan.inject(s,'        a.u=120*YS;', '''        a.u=120*YS;
        const int t=1392-y;
        if(t>=1175){a.r=cl(a.r,172*XS);a.jump=a.half=0;a.mark=0;}
''')
        s=chan.inject(s,'        a.mark=0;a.vy(0);','        a.mark=0;a.vy(0);a.r=p[4]*XS;')
    if step>=5:
        s=chan.inject(s,'            bank(x,y,R,b);','            if(t<1175)bank(x,y,R,b);')
        s=chan.inject(s,'            bank(x,y,L,b);','            if(t<1175)bank(x,y,L,b);')
        s=chan.inject(s,'            bank(x,y,S,b);','            if(t<1175)bank(x,y,S,b);')
    return s
def costQ(gate,tar,n,m,sty,seed):
    rows=tariffQ(tar)
    start=min(u[0]for u in rows)
    s=bounceK(slopeV(pw.freeP(pw.pressZ(rows,'A'if gate=='A'else'B',n,m,0).source)))
    s=flagsQ(seedlingsQ(headroomQ(s),seed),sty)
    if gate=='E':s=probeE(s)
    t=1284 if gate=='A'else 1243
    match=f'    if({t}>0&&max(g+1,1137)+5*(stopAt-day)<{t})return;'
    thresh={'A':1286,'B':1243,'E':1254}[gate]
    s=chan.inject(s,match,r'''    if(max(g+1,1137)*1000+4001*(stopAt-day)<DEST)return;'''.replace('DEST',str(thresh*1000)))
    return n-start,m,s,viewR()
def viewQ(arg):
    k,*i=arg.split('_');n,m,s,grid=costQ(k,*map(int,i))
    return n,m,compactY(s),grid
if __name__=='__main__':
    for w in sys.argv[1:]:trialQ(w,viewQ)
~~~~~~

<a id="src-qwheel-py"></a>
## qwheel.py

[回到本节](README.md)

~~~~~~python
from qtreat import *
def wheelQ(code):
    goal,n,sty,m,variant=code.split('_');n,sty,m,variant=map(int,(n,sty,m,variant))
    start=105
    need(n<=136,'first event coverage')
    s=wakeQ(start,112,min(128,n),m,sty)
    s=headroomQ(s.replace('    if(g>=1324){early(x,y,q,a);return;}\n    if(x>=365)return;', '    if(g>=1324||x>=365)return;'))
    s=seedlingsQ(s,3)
    if goal=='V':s=chan.inject(s,'if(vx||(hx&&day<7)){','if(vx){')
    elif goal=='H':
        s=mx.overlay(s,[('if(vx||(hx&&day<7)){','if(hx){'),
            ('if(!reach(stopAt-day,252)&&!reach(6-day,132))return;', 'if(!reach(stopAt-day,132))return;')])
    if variant:
        s=chan.inject(s,'    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}',r'''    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    auto upside=[&](int e){
        if(y<=e+2||y>=e+14)return;
        if(a.d<=0){a.leg=0;if(y<e+9)a.i1=0;}
        else if(!a.i1||y<e+9)a.u=cl(a.u,0);
    };
    if(x>=149&&x<=163)upside(216);
    if(!a.i1&&!a.leg)return;''')
        if variant>=2:
            c=chan.inject
            s=c(s,'        a.u=120*YS;','''        a.u=120*YS;
        if(y==264)a.r=cl(a.r,620*XS);
        if(y>=261)a.mark=0;''')
    return n-start,m,compactY(s),viewR()
if __name__=='__main__':
    for w in sys.argv[1:]:trialQ(w,wheelQ)
~~~~~~

<a id="src-qwind-py"></a>
## qwind.py

[回到本节](README.md)

~~~~~~python
from qpost import *
def effectQ(s,f,last,typ):
    # The obsolete variable WB would raise the cap above an ordinary launch.
    # Cold price (typ 2) is an ablation only.
    p='        bank(p.x,1472-p.g,p.q,p.a);'
    n=236 if typ==1 else 171
    s=chan.inject(s,p,r'''        if(p.q==N||p.q==C){
            p.a.u=cl(p.a.u,VAL*YS);
            if(p.a.u+p.a.d<0)continue;
        }
'''.replace('VAL',str(n))+p)
    arg='(n==185*YS?0:lease(n==160*YS?15:12))'
    return chan.inject(s,arg,
       ('(n==185*YS?0:min(235*YS-n,lease(12)))'if typ==1 else '0'))
def windQ(code):
    ks,j,t,z=code.split('_')
    n,m,s,g,seed=postQ(ks+'_'+j+'_'+t+'_29')
    names=[w for k in ks for w in groupsZ(k).split('+')]
    first=min(firstZ(k) for k in ks)
    latest=max(latestQ(w) for w in names)
    need(1<=int(z)<=2,'weather')
    return n,m,effectQ(s,first,latest,int(z)),g,seed
if __name__=='__main__':
    for k in sys.argv[1:]:trialQ(k,windQ)
~~~~~~

<a id="src-rules-lean"></a>
## Rules.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 24000000
set_option maxRecDepth 7000
namespace Quarry

/- Forward cover. An open history can be represented by a packet with
   an earlier date. A covered packet need not be a realizable history.
   Earlier calls strictly precede the call being bypassed at this phase. -/
inductive Lane {A : Type} (step : A → A → Nat → Prop) (r : A) : A → Nat → Prop where
  | here : Lane step r r 0
  | more {x y : A} {d k : Nat} : Lane step r x d → step x y k → Lane step r y (d+k)
theorem itinerary {A B : Type} {step : A → A → Nat → Prop} {r : A} {x : A} {t : Nat}
    {atDate : B → Nat → Prop} {cover : B → A → Prop}
    (start : ∃ z, atDate z 0 ∧ cover z r)
    (extend : ∀ z n a b k, atDate z n → cover z a → step a b k →
      ∃ p i, atDate p i ∧ i ≤ n+k ∧ cover p b)
    (w : Lane step r x t) : ∃ y j, atDate y j ∧ j ≤ t ∧ cover y x := by
  induction w with
  | here =>
    obtain ⟨z,h,u⟩ := start
    exact ⟨z,0,h,Nat.le_refl _,u⟩
  | @more a b d k _ e ih =>
    obtain ⟨z,n,m,v,c⟩ := ih
    obtain ⟨p,i,f,q,y⟩ := extend z n a b k m c e
    exact ⟨p,i,f,by omega,y⟩
theorem envelope {A B : Type} {old now united : B} {h : A} {owns : B → A → Prop}
    (ext : ∀ a, owns now a → owns united a)
    (d : ∀ a, owns now a → owns old a)
    (covered : owns now h) : owns old h ∧ owns united h := ⟨d _ covered,ext _ covered⟩
theorem sameDayOrEarlier (ticket old t : Nat) (p : ticket ≤ t) (q : old ≤ t) :
    max ticket old ≤ t := by omega
theorem consumer {A B : Type} {issue : B → A → Nat → Prop} {arrived : A → Nat → Prop}
    {t k h : Nat} {x : A}
    (window : arrived x t → ∃ b j, issue b x j ∧ j ≤ t)
    (price : ∀ b j, issue b x j → h ≤ j+k) (a : arrived x t) :
    h ≤ t+k := by
  obtain ⟨b,j,e,q⟩ := window a
  have u := price b j e
  omega
theorem filter {A : Type} {inScope bad : A → Prop}
    (omitted : ∀ x, ¬inScope x → ¬bad x)
    (last : ∀ x, inScope x → ¬bad x) : ∀ x, ¬bad x := by
  intro x
  by_cases h : inScope x
  · exact last x h
  · exact omitted x h

-- Horizontal purchases on the last eastern stretch after a powered WB.
theorem missingColumn (a b c : Nat) (paid : a≤18*4 ∨ a≤17*4+10 ∨ a≤15*5)
    (up : b≤2*5) (down : c≤2*4) : 2228+a+b+c < 2325 := by omega
theorem latestRay (m age t : Nat) (launch : m ≤ 10)
    (retains : age ≤ 17) (when : t ≤ m+age) : t≤27 ∧ t-9≤18 := by omega
theorem twoRequests (d : Nat) (young : d ≤ 14) : (d+10-9)*5≤75 := by omega
theorem echo (n e : Nat) (fast : e≤6) (ordinary : n≤20) :
    1215000+n*4001+e*1000 < 1304000 := by omega
theorem slope (n y : Nat) (h : y ≤ 1260000+4001*n) :
    (n≤16 → y<1325000) ∧ (n≤13 → y<1313000) ∧ (n≤12 → y<1309000) := by omega
theorem restore :
    1215000+4*4001+3*5000+4769+4302<1255994 ∧
    1201*(206+5*41)<525000 ∧ 1201*1201*240<350000000 := by decide
theorem noPickup :
    (8+18)*16667<500000 ∧ 2134+3+5+46+6<2212 ∧ 179*1535<46*5994 := by decide
theorem motor (r d t : Nat) (rider : 125 ≤ r) (chron : r+d ≤ t+1) :
    109+d+15 ≤ t := by omega
theorem expiry (t t' i m δ k n : Nat) (fee : t' ≤ t) (last : m ≤ t+δ)
    (power : t+i+k < m+n) : t'+i+k < t'+δ+n ∧ t'+i+k < t+δ+n := by omega
theorem coldAfter (c l : Nat) (latest : l ≤ 150) (late : 189 ≤ c) :
    l+33<c := by omega
theorem lateC (a b : Nat) (late : 189 ≤ a) (price : 29 ≤ b) : 218 ≤ a+b := by omega
theorem cutC (t c v : Nat) (future : t<c) (finish : t+v≤218)
    (tail : 189≤c → c+29≤t+v) : c≤189 ∧ 30≤218-t := by omega
theorem ignoreLate (t c v : Nat) (arrive : 196 ≤ t) (cut : t≤c)
    (late : 189≤c → c+29≤t+v) : 219≤t+v := by omega
theorem combined (t d v w : Nat)
    (a : (d+20≤t ∧ 147≤d ∧ 214≤d+v ∧ 175≤d+w) ∨
          (d+15≤t ∧ 153≤d ∧ 219≤d+v ∧ 185≤d+w)) :
    247≤80+t ∧ 314≤80+t+v ∧ 275≤80+t+w ∧ 248≤80+t+1 := by omega
theorem rebuilt (d v : Nat) (fee : 167 ≤ d) (steps : 26+27+21≤v) :
    314 ≤ 80+d+v := by omega
theorem lateRoom (t u v : Nat) (h : 225≤t) (a : 2≤u) (b : 21≤v) :
    314≤80+t+u+v := by omega
theorem shortWest (p a b v : Nat) (paid : 128≤p) (one : 1≤a) (two : 1≤b)
    (tail : 21≤v) (cold : p≤133 → a≤6 → b≤6 → 29≤v) :
    314≤p+157+a+b+v := by omega
theorem shortLow (p a b v : Nat) (paid : 106≤p) (one : 1≤a) (two : 2≤b)
    (tail : 21≤v) (ht : p<133 → 22≤b)
    (cold : p<133 → b≤28 → 29≤v) : 314≤p+157+a+b+v := by omega
theorem many : 128+40+4*37≥314 ∧ 105+40+5*37≥314 := by decide
~~~~~~

<a id="src-steps-lean"></a>
## Steps.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 24000000
set_option maxRecDepth 7000
namespace Quarry

/- Forward cover. An open history can be represented by a packet with
   an earlier date. A covered packet need not be a realizable history.
   Earlier calls strictly precede the call being bypassed at this phase. -/
inductive Lane {A : Type} (step : A → A → Nat → Prop) (r : A) : A → Nat → Prop where
  | here : Lane step r r 0
  | more {x y : A} {d k : Nat} : Lane step r x d → step x y k → Lane step r y (d+k)
theorem itinerary {A B : Type} {step : A → A → Nat → Prop} {r : A} {x : A} {t : Nat}
    {atDate : B → Nat → Prop} {cover : B → A → Prop}
    (start : ∃ z, atDate z 0 ∧ cover z r)
    (extend : ∀ z n a b k, atDate z n → cover z a → step a b k →
      ∃ p i, atDate p i ∧ i ≤ n+k ∧ cover p b)
    (w : Lane step r x t) : ∃ y j, atDate y j ∧ j ≤ t ∧ cover y x := by
  induction w with
  | here =>
    obtain ⟨z,h,u⟩ := start
    exact ⟨z,0,h,Nat.le_refl _,u⟩
  | @more a b d k _ e ih =>
    obtain ⟨z,n,m,v,c⟩ := ih
    obtain ⟨p,i,f,q,y⟩ := extend z n a b k m c e
    exact ⟨p,i,f,by omega,y⟩
theorem envelope {A B : Type} {old now united : B} {h : A} {owns : B → A → Prop}
    (ext : ∀ a, owns now a → owns united a)
    (d : ∀ a, owns now a → owns old a)
    (covered : owns now h) : owns old h ∧ owns united h := ⟨d _ covered,ext _ covered⟩
theorem sameDayOrEarlier (ticket old t : Nat) (p : ticket ≤ t) (q : old ≤ t) :
    max ticket old ≤ t := by omega
theorem consumer {A B : Type} {issue : B → A → Nat → Prop} {arrived : A → Nat → Prop}
    {t k h : Nat} {x : A}
    (window : arrived x t → ∃ b j, issue b x j ∧ j ≤ t)
    (price : ∀ b j, issue b x j → h ≤ j+k) (a : arrived x t) :
    h ≤ t+k := by
  obtain ⟨b,j,e,q⟩ := window a
  have u := price b j e
  omega
theorem filter {A : Type} {inScope bad : A → Prop}
    (omitted : ∀ x, ¬inScope x → ¬bad x)
    (last : ∀ x, inScope x → ¬bad x) : ∀ x, ¬bad x := by
  intro x
  by_cases h : inScope x
  · exact last x h
  · exact omitted x h

-- Horizontal purchases on the last eastern stretch after a powered WB.
theorem missingColumn (a b c : Nat) (paid : a≤18*4 ∨ a≤17*4+10 ∨ a≤15*5)
    (up : b≤2*5) (down : c≤2*4) : 2228+a+b+c < 2325 := by omega
theorem latestRay (m age t : Nat) (launch : m ≤ 10)
    (retains : age ≤ 17) (when : t ≤ m+age) : t≤27 ∧ t-9≤18 := by omega
theorem twoRequests (d : Nat) (young : d ≤ 14) : (d+10-9)*5≤75 := by omega
theorem echo (n e : Nat) (fast : e≤6) (ordinary : n≤20) :
    1215000+n*4001+e*1000 < 1304000 := by omega
theorem slope (n y : Nat) (h : y ≤ 1260000+4001*n) :
    (n≤16 → y<1325000) ∧ (n≤13 → y<1313000) ∧ (n≤12 → y<1309000) := by omega
theorem restore :
    1215000+4*4001+3*5000+4769+4302<1255994 ∧
    1201*(206+5*41)<525000 ∧ 1201*1201*240<350000000 := by decide
theorem noPickup :
    (8+18)*16667<500000 ∧ 2134+3+5+46+6<2212 ∧ 179*1535<46*5994 := by decide
theorem motor (r d t : Nat) (rider : 125 ≤ r) (chron : r+d ≤ t+1) :
    109+d+15 ≤ t := by omega
theorem expiry (t t' i m δ k n : Nat) (fee : t' ≤ t) (last : m ≤ t+δ)
    (power : t+i+k < m+n) : t'+i+k < t'+δ+n ∧ t'+i+k < t+δ+n := by omega
theorem coldAfter (c l : Nat) (latest : l ≤ 150) (late : 189 ≤ c) :
    l+33<c := by omega
theorem lateC (a b : Nat) (late : 189 ≤ a) (price : 29 ≤ b) : 218 ≤ a+b := by omega
theorem cutC (t c v : Nat) (future : t<c) (finish : t+v≤218)
    (tail : 189≤c → c+29≤t+v) : c≤189 ∧ 30≤218-t := by omega
theorem ignoreLate (t c v : Nat) (arrive : 196 ≤ t) (cut : t≤c)
    (late : 189≤c → c+29≤t+v) : 219≤t+v := by omega
theorem combined (t d v w : Nat)
    (a : (d+20≤t ∧ 147≤d ∧ 214≤d+v ∧ 175≤d+w) ∨
          (d+15≤t ∧ 153≤d ∧ 219≤d+v ∧ 185≤d+w)) :
    247≤80+t ∧ 314≤80+t+v ∧ 275≤80+t+w ∧ 248≤80+t+1 := by omega
theorem rebuilt (d v : Nat) (fee : 167 ≤ d) (steps : 26+27+21≤v) :
    314 ≤ 80+d+v := by omega
theorem lateRoom (t u v : Nat) (h : 225≤t) (a : 2≤u) (b : 21≤v) :
    314≤80+t+u+v := by omega
theorem shortWest (p a b v : Nat) (paid : 128≤p) (one : 1≤a) (two : 1≤b)
    (tail : 21≤v) (cold : p≤133 → a≤6 → b≤6 → 29≤v) :
    314≤p+157+a+b+v := by omega
theorem shortLow (p a b v : Nat) (paid : 106≤p) (one : 1≤a) (two : 2≤b)
    (tail : 21≤v) (ht : p<133 → 22≤b)
    (cold : p<133 → b≤28 → 29≤v) : 314≤p+157+a+b+v := by omega
theorem many : 128+40+4*37≥314 ∧ 105+40+5*37≥314 := by decide

def slat (y : Nat) : Nat :=
  if y < 1269000 then y else
  if y < 1282000 then max y (min 1289000 (y+1000))
  else max y (min 1289000 (y+7000))
theorem ordered (x y : Nat) (h : x ≤ y) : slat x ≤ slat y := by
  unfold slat
  repeat' split
  all_goals omega
def rise (start rate : Nat) : Nat → Nat
  | 0 => start
  | n+1 => slat (rise start rate n) + rate
theorem stairs (p q r d : Nat) (h : p ≤ q) : rise p r d ≤ rise q r d := by
  induction d with
  | zero => exact h
  | succ i ih => exact Nat.add_le_add_right (ordered _ _ ih) _
theorem upOne (p r d : Nat) : rise p r d ≤ rise p r (d+1) := by
  change rise p r d ≤ slat (rise p r d) + r
  unfold slat
  repeat' split
  all_goals omega
theorem later (p r i j : Nat) (h : i ≤ j) : rise p r i ≤ rise p r j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (upOne _ _ _)

theorem powerClock : rise 1158000 4001 33 < 1307000 ∧
    rise 1158000 4001 17 < 1243000 ∧ rise 1180000 4001 29 < 1307000 ∧
    rise 1180000 4001 13 < 1243000 ∧ rise 1211000 4001 17 < 1307000 ∧
    rise 1190000 5000 17 < 1307000 ∧ rise 1190000 5000 22 < 1328000 := by decide +kernel
theorem afterLow (p n : Nat) (h : p≤1211000) (days : n≤17) :
    rise p 4001 n < 1307000 := by
  have a := Nat.le_trans (stairs p 1211000 4001 n h) (later _ _ n 17 days)
  exact Nat.lt_of_le_of_lt a powerClock.2.2.2.2.1

def liftLater : List (Nat × Nat) := [(9, 1172000), (10, 1173000), (11, 1176000), (12, 1178000), (13, 1180000), (14, 1182000), (15, 1184000), (16, 1187000), (17, 1189000), (18, 1191000), (19, 1195000), (20, 1197000), (21, 1200000), (22, 1202000), (23, 1205000), (24, 1208000), (25, 1211000), (26, 1213000), (27, 1215000), (28, 1215000), (29, 1215000)]

theorem reactivation : liftLater.all (fun e => decide
    (rise e.2 5000 (29-e.1) < 1304000)) = true := by decide +kernel
theorem insufficient (d v p i : Nat) (a : (d,v)∈liftLater) (b : p≤v)
    (x : i+d≤29) : rise p 5000 i<1304000 := by
  have h : rise v 5000 (29-d)<1304000 :=
    of_decide_eq_true (List.all_eq_true.mp reactivation (d,v) a)
  have f : i≤29-d := by omega
  exact Nat.lt_of_le_of_lt (Nat.le_trans (stairs p v 5000 i b) (later _ _ _ _ f)) h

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

def arrival : List Nat := [0, 226, 288, 354, 315, 263, 329, 329, 397, 329, 329, 395, 476, 356, 356, 385, 356, 300, 366, 366, 390, 377, 393, 457, 366, 337, 366, 366, 366, 366, 393, 366, 436, 517, 537, 598, 540, 555, 397, 417, 426, 481, 499, 440, 434, 520, 444, 512, 558, 561, 578, 596, 557, 697, 581, 522, 493, 467, 568, 534, 621, 510, 607, 634, 635, 615, 629, 575, 698, 632]
def toll (i : Nat) : Nat := arrival.getD i 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 288),
  (0, 3, 354),
  (0, 4, 315),
  (1, 1, 0),
  (1, 5, 37),
  (2, 1, 0),
  (2, 6, 41),
  (2, 7, 41),
  (2, 8, 740),
  (2, 9, 41),
  (2, 10, 41),
  (3, 1, 0),
  (3, 11, 41),
  (3, 12, 122),
  (4, 1, 0),
  (4, 13, 41),
  (4, 14, 41),
  (4, 15, 70),
  (4, 16, 41),
  (5, 1, 0),
  (5, 17, 37),
  (6, 1, 0),
  (6, 18, 37),
  (6, 19, 37),
  (6, 13, 37),
  (7, 1, 0),
  (7, 13, 41),
  (7, 20, 61),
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
  (11, 21, 41),
  (12, 1, 0),
  (12, 33, 41),
  (12, 34, 61),
  (12, 35, 122),
  (12, 36, 64),
  (12, 37, 79),
  (13, 1, 0),
  (13, 6, 41),
  (13, 38, 41),
  (13, 8, 41),
  (13, 9, 41),
  (13, 16, 41),
  (14, 1, 0),
  (14, 13, 41),
  (14, 39, 61),
  (14, 21, 41),
  (15, 1, 0),
  (15, 13, 41),
  (15, 22, 41),
  (15, 40, 41),
  (15, 41, 96),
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
  (20, 42, 109),
  (21, 1, 0),
  (21, 13, 41),
  (21, 22, 41),
  (21, 43, 63),
  (21, 16, 41),
  (22, 1, 0),
  (22, 13, 41),
  (22, 44, 41),
  (22, 21, 41),
  (23, 1, 0),
  (23, 13, 41),
  (23, 22, 41),
  (23, 40, 41),
  (23, 45, 84),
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
  (30, 46, 51),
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
  (32, 47, 76),
  (33, 1, 0),
  (33, 22, 41),
  (33, 48, 41),
  (34, 1, 0),
  (34, 49, 41),
  (34, 50, 41),
  (35, 1, 0),
  (35, 34, 41),
  (35, 51, 41),
  (35, 52, 41),
  (35, 53, 99),
  (35, 37, 41),
  (36, 1, 0),
  (36, 22, 41),
  (36, 49, 41),
  (36, 54, 41),
  (36, 55, 41),
  (36, 37, 41),
  (37, 1, 0),
  (37, 49, 41),
  (37, 34, 41),
  (37, 51, 41),
  (37, 52, 41),
  (38, 1, 0),
  (38, 13, 41),
  (38, 44, 55),
  (38, 21, 48),
  (39, 1, 0),
  (39, 22, 41),
  (39, 56, 76),
  (40, 1, 0),
  (40, 13, 41),
  (40, 22, 41),
  (40, 57, 41),
  (40, 16, 41),
  (41, 1, 0),
  (41, 22, 41),
  (41, 49, 87),
  (41, 58, 87),
  (41, 55, 41),
  (41, 37, 87),
  (42, 1, 0),
  (42, 59, 41),
  (42, 34, 61),
  (42, 60, 122),
  (42, 52, 64),
  (42, 37, 79),
  (43, 1, 0),
  (43, 13, 41),
  (43, 22, 41),
  (43, 40, 41),
  (43, 45, 84),
  (44, 1, 0),
  (44, 22, 41),
  (44, 61, 76),
  (45, 1, 0),
  (45, 22, 41),
  (45, 49, 41),
  (45, 62, 87),
  (45, 55, 41),
  (45, 37, 41),
  (46, 1, 0),
  (46, 13, 41),
  (46, 22, 41),
  (46, 40, 41),
  (46, 45, 76),
  (47, 1, 0),
  (47, 59, 41),
  (47, 34, 61),
  (47, 63, 122),
  (47, 52, 64),
  (47, 37, 79),
  (48, 1, 0),
  (48, 49, 41),
  (48, 34, 41),
  (48, 64, 82),
  (48, 52, 41),
  (48, 37, 41),
  (49, 1, 0),
  (49, 22, 41),
  (49, 51, 41),
  (50, 1, 0),
  (50, 49, 41),
  (50, 34, 41),
  (50, 64, 57),
  (50, 52, 41),
  (50, 37, 41),
  (51, 1, 0),
  (51, 49, 41),
  (51, 34, 41),
  (51, 64, 41),
  (51, 52, 41),
  (51, 37, 41),
  (52, 1, 0),
  (52, 22, 41),
  (52, 49, 41),
  (52, 51, 41),
  (52, 55, 41),
  (52, 37, 41),
  (54, 1, 0),
  (54, 49, 41),
  (54, 34, 41),
  (54, 64, 61),
  (54, 52, 41),
  (54, 37, 41),
  (55, 1, 0),
  (55, 13, 41),
  (55, 22, 41),
  (55, 40, 41),
  (55, 52, 41),
  (56, 1, 0),
  (56, 59, 41),
  (56, 34, 61),
  (56, 65, 122),
  (56, 52, 64),
  (56, 37, 79),
  (57, 1, 0),
  (57, 13, 41),
  (57, 22, 41),
  (57, 40, 41),
  (57, 45, 76),
  (58, 1, 0),
  (58, 49, 41),
  (58, 34, 41),
  (58, 66, 61),
  (58, 52, 41),
  (58, 37, 41),
  (59, 1, 0),
  (59, 22, 41),
  (59, 67, 41),
  (60, 1, 0),
  (60, 34, 41),
  (60, 51, 41),
  (60, 52, 41),
  (60, 68, 83),
  (60, 37, 41),
  (61, 1, 0),
  (61, 59, 41),
  (61, 34, 61),
  (61, 69, 122),
  (61, 52, 64),
  (61, 37, 79),
  (62, 1, 0),
  (62, 49, 41),
  (62, 34, 41),
  (62, 66, 49),
  (62, 52, 41),
  (62, 37, 41),
  (63, 1, 0),
  (63, 34, 41),
  (63, 51, 41),
  (63, 52, 41),
  (63, 68, 99),
  (63, 37, 41),
  (64, 1, 0),
  (64, 34, 41),
  (64, 51, 41),
  (64, 52, 41),
  (64, 68, 63),
  (64, 37, 41),
  (65, 1, 0),
  (65, 34, 41),
  (65, 51, 41),
  (65, 52, 41),
  (65, 68, 99),
  (65, 37, 41),
  (66, 1, 0),
  (66, 34, 41),
  (66, 51, 41),
  (66, 52, 41),
  (66, 68, 69),
  (66, 37, 41),
  (67, 1, 0),
  (67, 49, 41),
  (67, 34, 41),
  (67, 64, 82),
  (67, 52, 41),
  (67, 37, 41),
  (69, 1, 0),
  (69, 34, 41),
  (69, 51, 41),
  (69, 52, 41),
  (69, 68, 83),
  (69, 37, 41)]

theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem door {v t : Nat} (h : Travel routes v t) (j : v=53 ∨ v=68) : 697 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact Nat.le_trans (show 697 ≤ 698 by decide) a
theorem closing (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 882 ≤ d) : 2474 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem fork (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 950 ≤ d) : 2542 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem clock : 2474*17=42058 ∧ 2542*17=43214 ∧ 2887-2474=413 := by decide
~~~~~~

<a id="src-verify-quarry-py"></a>
## verify_quarry.py

[回到本节](README.md)

~~~~~~python
"""Certificate builder. Reads I/O anchors independently of expensive recomputations.
See README for complete runs without the discovery directory."""
from qtry import *
from qkernel import kernelQ
def contextQ():
    root=keyQ()
    dig=dict(root['parents'],oriel12=sh(P/'oriel12'/'certificate.json'))
    need(all(sh(P/k/'certificate.json')==v for k,v in dig.items())and
        dig['vault6']=='7e10a395a48a0d613fce6569897882d8e330d9bd40778751ad8ff3ea1190290b','previous version')
    need(not root['gameAdvanced']and root['common']==276,'prices')
    code=[
       checklines('Player','normalHurtbox = new Hitbox(8f, 9f','duckHurtbox = new Hitbox(8f, 4f',
        'else if (Speed.Y >= 0f)','onGround = true;', 'jumpGraceTimer = 0.1f;',
        'dashRefillCooldownTimer -= Engine.DeltaTime;', 'varJumpTimer -= Engine.DeltaTime;',
        'if (wallSpeedRetentionTimer > 0f)', 'Speed.X = wallSpeedRetained;', 'base.Update();',
        'MoveH(Speed.X * Engine.DeltaTime','MoveV(Speed.Y * Engine.DeltaTime',
        'Collider = hurtbox;','foreach (PlayerCollider','component2.Check(this)','level.EnforceBounds(this)'),
       checklines('Spring','Add(new PlayerCollider(OnCollide))','new Hitbox(16f, 6f, -8f, -6f)',
           'private void OnCollide(Player player)','if (player.Speed.Y >= 0f)', 'player.SuperBounce(Top);'),
       checklines('Spikes','new PlayerCollider(OnCollide)','void OnCollide','player.Speed.Y >= 0f && player.Bottom <= Bottom'),
       checklines('PlayerCollider','bool Check(Player player)','if (player.CollideCheck(Entity))','OnCollide(player);'),
       checklines('Player','private void WallJump(', 'LiftSpeed = solid.LiftSpeed;', 'Speed.X = 130f',
           'private void SuperWallJump(', 'varJumpTimer = 0.25f;', 'Speed.X = 170f',
           'private void OnCollideH(', 'MoveHExact(Math.Sign(Speed.X));', 'wallSpeedRetentionTimer = 0.06f;',
           'private void OnCollideV(', 'MoveHExact(i);', 'Speed.X *= 1.2f;', 'num3 = 5;', 'Position += new Vector2(k, -1f);'),
       checklines('Player','private void NormalEnd()','wallSpeedRetentionTimer = 0f;',
           'private int NormalUpdate()','Speed += LiftBoost;', 'MoveH(50f * Engine.DeltaTime);',
           'Speed.Y = Calc.Approach','Speed.Y = Math.Min(Speed.Y, varJumpSpeed);',
           'private void ClimbEnd()', 'wallSpeedRetentionTimer = 0f;', 'private int ClimbUpdate()',
           'Speed += LiftBoost;', 'Speed += LiftBoost;', 'num = -45f;', 'private void DashBegin()',
           'beforeDashSpeed = Speed;', 'Speed = Vector2.Zero;', 'DashDir = Vector2.Zero;', 'private int DashUpdate()')]
    return dict(parents=dig,code=code)
def relevantQ():
    v=upperO()
    need(v['feeds']['rider']==[112,122] and v['feeds']['earliest']==105,'ancestor')
    scopes=[]
    A=v['ledger']['items']
    for key,label,t,lenA,price,age,j,l in v['feeds']['start']:
        original=read(QA/(key+'.entry.json'))
        need(dict(original,roots=A[key]['roots'])==A[key]and A[key]['roots']>0,'unaltered source')
        data,rec=getShelf(key)
        s=A[key]['extra']
        need(s['group']==label and s['T']==t and s['N']==rec[0]and s['stock']==rec
          and s['limit']==t+lenA+22 and j+price==224 and age==t+price and
          latestQ(key)==l,'bill')
        v0=np.frombuffer(data,dtype=statetypeQ())
        bounds=[int(k)for k in [min(v0['t']),max(v0['t']),min(v0['x']),max(v0['x'])]]
        need(all((bounds[0]>l,bounds[1]==t+lenA,bounds[2]>=12,bounds[3]<45)),'no initial contact')
        scopes.append([key,t,*bounds,l,rec[0]])
    need(len(scopes)==11 and min(x[2]for x in scopes if x[0]in ('arcCA','arcCB'))==147,'cold')
    need(all(not A[k]['summary']['terminal'] for k in ('plumaflow2','plumbflow0','restart'))and
        A['restart']['n']==26 and city['6c']['spawns']==[[2336,-1304]],'cold pressure')
    need([(z['x'],z['y'])for z in city['6c']['entities']if z['type']=='spring'and z['attrs']['playerCanUse']]
        ==[(2376,-1328),(2488,-1312)] and v['board']['traps'][2]==['spikesUp',88,104,16],'hazard')
    need([(z['x'],z['y'],z['width'])for z in city['6b']['entities']if z['type']=='spikesDown']
        ==[(2112,-1176,8)],'down')
    need(sh(P/'portico6'/'certificate.json')==v['parents']['portico6'],'cold return')
    return scopes
def columnsQ(act='read'):
    q=houseQ([act])
    paid=harvestQ()
    need(len(q)==17 and paid['starts']==245*75 and paid['leading']==95 and
        len(paid['counts'])==3 and paid['horizon']==127,'budget')
    finals=0
    for k,r in q.items():
        d=r['summary']
        need(k==r['q']and r['m']==67 and 0<r['peak']and r['n']>0,'static')
        need((d['terminal']>0)==(k in r['masks'])and d['Cleared']>0,'exhaustion')
        if r['prior']:
            s=q[r['prior']]
            need(s['n']>=r['n']and r['masks'][r['prior']]==s['masks'][r['prior']]and
               s['world']==r['world']and s['summary']['terminal']>0,'support replay')
        if not d['terminal']:finals+=1
        if k in LAKE:
            need(r['extra']==dict(received=paid['all'],tapes=paid['packets'],query=LAKE[k][0])
              and int(LAKE[k][0].split('_')[1])==r['n']+105,'relay')
    need(finals==10 and [q[k]['n']for k in FINALQ]==[30,28,49,33,8,19,19,33,33,45,48,31]+[65]*5,'tests')
    raw,info=readBlue()
    need(q['blue']['extra']==dict(info,paid=3043687) and
         max(np.frombuffer(raw,dtype=statetypeQ())['x'])==27 and
         q['sea']['n']+info['fromDate']==218 and q['sea']['extra']['early']==info['bytes'],'purchase')
    first={k:v for k,v in [('return',('opr',176,184,150)),('press4',('op',195,218,147))]}
    for name,(groups,horizon,cut,l)in first.items():
        d=q[name];a=d['extra'];rows=a['rows']
        need(a['first']==153==min(z[1] for z in rows)and max(z[-1]for z in rows)==l and
           [z[0]for z in rows]==[w for g0 in groups for w in groupsZ(g0).split('+')]and
           a['through']==horizon and a['first']+d['n']==cut and a['gross']==sum(z[3]for z in rows),'west upper')
    need(all(q['press'+str(i)]['extra']==q['press4']['extra']for i in range(4)),'unchanged market')
    cleared=sum(v['summary']['Cleared']for v in q.values())
    need(cleared==3101288083 and max(v['peak']for v in q.values())==7620492,'complete')
    return dict(cover=paid,tests=q,active=finals,total=cleared)
def verifyQ(write=False):
    f=QU/'certificate.json'
    need(not write or not f.exists(),'sealed')
    c=contextQ();w=figureQ();t=slowQ();det=detourQ();z=amountsQ();data=relevantQ()
    A=jobsQ('read',list(probesQ))
    need([x['result']for x in A]==[[4,'missing packet'],[5,'failed clearance 26 1 1'],
        [5,'failed clearance 65 0 1']],'controls')
    terms=kernelQ()
    need(len(terms)==38,'logic')
    r=controlQ()
    allfiles=sorted(v for v in QU.iterdir()if v!=f and v.suffix in ('.lean','.json','.log','.py','.md'))
    table=columnsQ()
    pack=dict(**c,guard=w,schedule=t,loops=det,scope=data,ledger=table,
         logic=terms,applied=r,damage=A,files={v.name:sh(v)for v in allfiles},gameAdvanced=False,**z)
    keep(f,pack,write)
    return pack
if __name__=='__main__':
    if sys.argv[1:]==['inspect']:
        print(len(contextQ()['parents']),relevantQ())
    else:
        need(sys.argv[1:] in ([],['--write']),'parameters')
        r=verifyQ(sys.argv[1:]==['--write'])
        print(sh(QU/'certificate.json'),r['bill'])
~~~~~~
