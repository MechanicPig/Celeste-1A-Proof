# arbor6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Arbor.lean](Arbor.lean)

- [arbase.py](#src-arbase-py)
- [arbill.py](#src-arbill-py)
- [arbridge.py](#src-arbridge-py)
- [arcert.py](#src-arcert-py)
- [arclip.py](#src-arclip-py)
- [arcoin.py](#src-arcoin-py)
- [areast.py](#src-areast-py)
- [arfade.py](#src-arfade-py)
- [arheats.py](#src-arheats-py)
- [arheight.py](#src-arheight-py)
- [arhostile.py](#src-arhostile-py)
- [arkernel.py](#src-arkernel-py)
- [arleak.py](#src-arleak-py)
- [arlease.py](#src-arlease-py)
- [aroffer.py](#src-aroffer-py)
- [aronce.py](#src-aronce-py)
- [arpairs.py](#src-arpairs-py)
- [arprice.py](#src-arprice-py)
- [arreset.py](#src-arreset-py)
- [arreturns.py](#src-arreturns-py)
- [arroom.py](#src-arroom-py)
- [arscope.py](#src-arscope-py)
- [arspent.py](#src-arspent-py)
- [arstart.py](#src-arstart-py)
- [arstock.py](#src-arstock-py)
- [artrace.py](#src-artrace-py)
- [arupper.py](#src-arupper-py)
- [arval.py](#src-arval-py)
- [arvars.py](#src-arvars-py)
- [arwarm.py](#src-arwarm-py)
- [arwidth.py](#src-arwidth-py)
- [Ledger.lean](#src-ledger-lean)
- [Stem.lean](#src-stem-lean)
- [verify_arbor.py](#src-verify-arbor-py)

<a id="src-arbase-py"></a>
## arbase.py

[回到本节](README.md)

~~~~~~python
"""Counterfactual proof reuse on a static passage. Does a paid history fit
a previous (earlier) cover exactly, before we check ten different prices?"""
import sys
from pathlib import Path
AR=Path(__file__).resolve().parent
LP=AR.parent/'linchpin6'
TA=AR/'trial';AC=AR/'checks'
sys.path.insert(0,str(LP))
import pinbase
from pinbase import *
from pinclock import bonkPin,dropPin
from pinpolar import slidePin
from pinsocket import gracePin
import fverify as f
import qstock,qpurse,qsat
import numpy as np
def beforeAR():
    path=LP/'certificate.json'
    need(sh(path)=='1323642e4867069fe2060e1b4edddd56a1294a11e297742410ef6ab4a206babb','current')
    return read(path)
def groundAR():
    s=qpurse.pfm.tu.across()
    need(yl.digestH(s.encode())==cert('foundry6')['contracts']['year']['map'],'board')
    return s
def supplyAR():
    raw=gzip.decompress((f.FS/'year.gz').read_bytes())
    need(yl.digestH(raw)==cert('foundry6')['contracts']['year']['raw'],'earlier')
    return np.frombuffer(raw,dtype=qstock.statetypeQ())
def oldS(sc=False):
    s=(qstock.scalarQ if sc else qpurse.receiptQ)(178)
    need(yl.digestH(s.encode())==cert('foundry6')['contracts']['year']['scalar' if sc else 'vector'],'control')
    return s
if __name__=='__main__':print(beforeAR()['bill']['lower'],len(groundAR()),len(supplyAR()),len(oldS()),len(oldS(True)))
~~~~~~

<a id="src-arbill-py"></a>
## arbill.py

[回到本节](README.md)

~~~~~~python
"""Joint prices, not assertions of the reachability of any minimum.
The only real upper bound used here is the signed-off game run."""
import arbase
from arreturns import *
import ffare
suppAR='glowA glowB glowV glowAQ glowJT glowM wiN wiF wiR wiS wiB wiT'.split()
buyersAR='upA upB0 upB1 west amber0 amber1 first0 first1 wing0 wing1 lowB lateB'.split()
jobsAR=suppAR+buyersAR+['restart']
def courtAR(act,part=None):
    return checkAR(act,jobsAR if part is None else part)
def truthAR(act):
    tests=courtAR(act)
    arcs=sum(v['summary']['Cleared']for v in tests.values())
    count=sum(v['extra']['stock'][0]for k,v in tests.items()if k in suppAR)
    live=[k for k,v in tests.items()if v['summary']['terminal']]
    need(len(tests)==25 and live==['upB0','amber0','first0','wing0'],'complete')
    need({tests[k]['prior']for k in buyersAR if k.endswith('1')}==set(live),'mask closure')
    for k in buyersAR:
        name,tag,pr=buyerAR[k];j=tests[k];s=j['extra']
        stop=int(name.split('/')[1]);west=stop==192
        need(s['order']==name and s['first']+j['n']+1==stop and s['last']==stop-(9 if west else 30),'calendar')
        if pr:need(s['tape']==tests[pr]['extra']['tape'] and j['prior']==pr,'same relation')
    need(tests['restart']['n']==28 and not tests['restart']['summary']['terminal'],'restart')
    return dict(names=jobsAR,relations=count,arcs=arcs,cases=tests)
turnsAR=[('@ 6b 7zb',700),('@ 6b 6c 7z 8z',30),('@ 6b 6c 7z 8z 8zb',56),('@ 6b 6c 7',28)]
payAR=(339,299,256)
def carriage():
    b,p=ffare.graphF()
    def board(mask):
        return ffare.proposeF(tuple(c if mask>>i&1 else a for i,(a,c)in enumerate(zip(ffare.FEES,payAR))),
                               [u for i,u in enumerate(turnsAR) if mask>>(3+i)&1])
    y=b.duel(board(0));z=b.duel(board(127))
    need(json.loads(json.dumps(y['proof']))==cert('foundry6')['monitor']['dfa']['proof'],'predecessor')
    w=z['proof']
    need(list(b.check_turn(w))==w['stats']==[85,435,2,98]and w['term']==[[56,4],[80,-1]] and
         w['result']==[735]*3,'receipt')
    # Enumerate all subsets rather than attributing the full gain to each repair.
    table=[b.sweep(b.build(board(m)))[b.START][0]for m in range(128)]
    need(table[0]==722 and table[-1]==735 and all(table[i]<=table[i|1<<j] for i in range(128)for j in range(7)),'subsets')
    drop=[table[127^(1<<j)]for j in range(7)]
    head=min(i.bit_count()for i,t in enumerate(table)if t==735)
    return dict(dfa=z,gains=table,without=drop,minimal=head)
def wholeAR(price):
    old=beforeAR();x=old['bill'];five=x['fiveK']
    need([x[k]for k in ('first5','first6','firstK','K9','first9','segment','after9','lower','west','gap')]==
              [627,772,936,722,1658,[203,163],[917,962],2575,2620,312]and
              five==309 and x['firstK']==x['first5']+five,'initial fees')
    base=old['official']
    need(base[3]==['5','7',675,781,106]and base[4]==['7','9',356,399,43],'main rule')
    q=ROOT/'fork1/race_resume/result.json';r=read(q)
    need(sh(q)==old['recorded']and r['completed']and r['valid']and r['native_ticks_100ns']==490790000
         and r['recorded_from_start']and r['slot']==14 and r['map']=='Celeste/1-ForsakenCity'
         and r['side']=='A'and r['paid_game_ticks']==2887,'actual')
    k9=price['dfa']['proof']['result'][0]
    cost=x['firstK']+k9
    p,q=[cost+t for t in x['after9']]
    b=dict(x,first9=cost,K9=k9,mid=k9+x['toK'],lower=p,west=q,ms=p*17,westMs=q*17,
       gap=2887-p,fork=[cost+t for t in x['segment']])
    ordinary=five+payAR[0]+40
    refs=base[:3]+[['5','7',ordinary,781,781-ordinary]]+base[4:]
    need(sum(v[2]for v in refs)==p and sum(v[4]for v in refs)==b['gap'] and
       [cost,p,q,b['gap'],b['ms'],b['westMs']]==[1671,2588,2633,299,43996,44761],'chapter')
    return dict(bill=b,prior=x,official=refs,recorded=old['recorded'],arms=old['arms'],gameAdvanced=False)
if __name__=='__main__':
    c=carriage();print(c['without'],c['minimal'],c['gains'][7],c['gains'][120]);print(wholeAR(c)['bill'])
    if 'read'in sys.argv:
        t=truthAR('read');print(t['arcs'],t['relations'])
~~~~~~

<a id="src-arbridge-py"></a>
## arbridge.py

[回到本节](README.md)

~~~~~~python
"""Emit all contributing upper pulses before any crystal intersection.
Investigate one coupled pair of prices at a time; pilot, not evidence."""
import arbase  # load shared physics at shallow import depth
from aronce import *
def fountainAR(src,h=1100,g=1126,limit=60):
    s=between(src,'void early(int x,int y,int q,Sky a){','void census(',r'''struct Mouth{int day,x,h,q;Sky a;};
static_assert(sizeof(Mouth)==64);
ofstream mouths;
void early(int x,int y,int q,Sky a){
    req(y<=FEE&&x>=132&&x<=260&&y>=FEE-4,"witness");
    mouths.write((const char*)&day,4);
    int z[]={x,1248-y,q};mouths.write((const char*)z,12);
    mouths.write((const char*)&a,sizeof a);
}'''.replace("FEE",str(1248-h))+'\n')
    s=chan.inject(s,'    Tank u,v;src=&u;dst=&v;launch();',r'''    mouths.open(string(argv[1])+".portal",ios::binary);
    Tank u,v;src=&u;dst=&v;launch();''')
    s=chan.inject(s,'    if(x>=157&&x<=179&&y>=99&&y<=(a.leg?122:117))a.charged=1;',r'''    if(x>=132&&y<=CUT){early(x,y,q,a);return;}'''.replace('CUT',str(1248-h)))
    s=between(s,'    int n=stopAt-day;','    trans[2]++;',r'''    // Price first entry. Returning over the western lip still has to
    // get below the ceiling before rising in the new shaft.
    int n=stopAt-day;
    if(y>CUT+4*n+3)return;
    if(x<99&&190>CUT+4*n+6)return;
    if(x<99&&y<190&&(190-y+190-CUT>5*n+8))return;
    if(x>=99)census(0,1248-y);
    if(x>=99&&a.charged)census(1,1248-y);
    if(x>=132)census(2,1248-y);
    if(x>=132&&a.charged)census(3,1248-y);
    if(!permitted(x,y,q,a))return;
'''.replace('CUT',str(1248-h)))
    return s
def digestAR(k):
    p=TA/(k+'.pulse')
    a=np.fromfile(p,dtype=qstock.statetypeQ())
    print(k,'n',len(a),'span',min(a['t']),max(a['t']),'sky',min(a['g']),max(a['g']),'x',min(a['x']),max(a['x']),flush=True)
    return a
def sourceAR(k,code,t,fee,m=64,extra=0):
    p=TA/(k+'.pulse');need(not p.exists(),'clobber')
    s=fountainAR(earlyAR(rawAR(t,code),extra),fee)
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=TA)as w:
        z=Path(w);g=z/'g';g.write_bytes(groundAR().encode())
        try:
            exe=chan.hall.compile(z,s)
            a=wsl(exe,g,str(t),str(m),'0','-','-',timeout=390)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            (TA/f'{k}-{time.time_ns()}.fail').write_text(str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print(str(err.stderr)[:115],str(err.stdout)[-152:],flush=True)
            raise
        (TA/(k+'.tin')).write_bytes(a.encode())
        (z/'g.portal').replace(p)
    print(k,round(time.monotonic()-start,1),flush=True)
    v=digestAR(k)
    print([int(min(v['t'][b],default=0))for b in(v['charged']==1,v['r']>=170*6,v['r']>=300*6,v['x']>=220)],flush=True)
if __name__=='__main__':
    for a in sys.argv[1:]:
        k,*h=a.split(':');sourceAR(k,*map(int,h))
~~~~~~

<a id="src-arcert-py"></a>
## arcert.py

[回到本节](README.md)

~~~~~~python
"""Forward audits at both sides of the 6b/6c handoff.
Mark is irreversible with respect to an existing audit name.  Check needs
no scouting files; all suppliers are read from the saved, dated relations.
"""
import arbase  # load shared physics at shallow import depth
from arval import *
from arlease import transferAR,settingAR
agesAR={'wiN':'tender','wiF':'fling','wiR':'rail0','wiS':'rail1',
        'wiB':'solid','wiP':'paid','wiT':'paid'}
from types import FunctionType
def homeAR(fun,**args):
    return FunctionType(fun.__code__,dict(fun.__globals__,QA=AC,VP=TA,**args),fun.__name__,fun.__defaults__,fun.__closure__)
judgeAR=homeAR(qm.auditR,readMaskQ=homeAR(qm.readMaskQ))
supplierAR={
 'glowA':('A',135,67),'glowB':('B',119,83),
 'glowV':('VA',150,56),'glowJ5':('A525',150,56),'glowAQ':('AQ525',150,56),
 'glowJT':('A350',150,56),
 'glowD6':('D6',140,66),'glowD7':('D7',143,63),'glowM':('M2',136,70),
 'glowY8':('Y8800',140,66),'glowY9':('Y9800',143,63),
 'glowF10':('F10650',145,61),'glowF11':('F11650',147,59),
}
for name,era in agesAR.items():
    form,T,*_=settingAR(era)
    supplierAR[name]=(form,T,206-T)
buyerAR={
 'lateB':('~wiT/236/147/0',None,None),
 'lowB':('~wiB/236/147/0',None,None),
 'wing0':('~wiN+~wiF+~wiR+~wiS/236/147/0','pp0b',None),
 'wing1':('~wiN+~wiF+~wiR+~wiS/236/147/2',None,'wing0'),
 'first0':('~glowM/235/147/0','mob',None),
 'first1':('~glowM/235/147/2',None,'first0'),
 'amber0':('~glowV+~glowAQ+~glowJT/233/150/0','balAb',None),
 'amber1':('~glowV+~glowAQ+~glowJT/233/150/2',None,'amber0'),
 'upA':('~glowA/232/0',None,None),
 'upB0':('~glowB/232/0','scopeBb',None),'upB1':('~glowB/232/0/2',None,'upB0'),
 'west':('~glowA+~glowB/192/0/-1',None,None),
}
def shelfAR(k):
    z=AC/(k+'.arm.gz')
    b=gzip.decompress(z.read_bytes())
    a=np.frombuffer(b,dtype=dtype)
    return a,[len(a),sh(z),yl.digestH(b)]
def geometryAR(a):
    need(len(a)>0 and (a['t'][1:]>=a['t'][:-1]).all(),'dated')
    need(set(map(int,a['q']))<={0,2,3,4,5,6,7,8,9},'modes')
    need(min(a['x'])>=12 and max(a['x'])<=121 and min(a['g'])>=1296 and max(a['g'])<=1378,'gate')
    for u,v in (('charged',1),('hop',1),('grace',0),('ground',0),('leg',1),('i1',1),('kick',0),
              ('ax',1800),('bx',1800),('ay',1800),('by',1800)):
        need((a[u]==v).all(),'reset '+u)
    got={}
    for u in ['x','g','t','r','l','ra','la','u','d','high']:
        got[u]=[int(a[u].min()),int(a[u].max())]
    got['q']={str(int(j)):int(sum(a['q']==j))for j in sorted(set(a['q']))}
    return got
def originAR(name):
    k,T,t=supplierAR[name]
    if name=='wiT':
        from arspent import spentAR
        n,m,s,b=spentAR('paid',2)
    elif name in agesAR:
        n,m,s,b=transferAR(agesAR[name],t,1799,67,'',None,135)
    else:n,m,s,b=formulaU(k,t,'',1799)
    need(n==t and T==titleAR(k,t)and m==67,'stand')
    def check(key,d,out,act):
        rr=out.splitlines()[-2].split()
        need(rr[0]=='Invoice'and len(rr)==3,'supplied')
        paid,count=map(int,rr[1:])
        if act=='mark':
            h=(d/'grid.arm').read_bytes()
            need((TA/(key+'.arm')).read_bytes()==h and (TA/(key+'.logc')).read_bytes()==out.encode(),'trial agreement')
            z=AC/(key+'.arm.gz')
            need(not z.exists(),'loan')
            z.write_bytes(gzip.compress(h,compresslevel=5,mtime=0))
        a,signature=shelfAR(key)
        if act!='read':need(a.tobytes()==(d/'grid.arm').read_bytes(),'full replay')
        need(len(a)==count<=paid and min(a['t'])>T and max(a['t'])<=T+n,'physical interval')
        return dict(kind=k,T=T,last=n+T,stock=signature,delivered=paid,limits=geometryAR(a))
    return n,m,s,b,None,None,None,check
def collectAR(spec):
    group,cost,h,*args=spec.split('/')
    last=int(cost)-(9 if args and int(args[0])<0 else 30)
    books=[];parts=[]
    for k in group.split('+'):
        name=k[1:]
        z=read(AC/(name+'.entry.json'))
        a,f=shelfAR(name)
        need(k.startswith('~')and name in supplierAR and not z['summary']['terminal']and f==z['extra']['stock']and
             z['extra']['last']>=last,'verified clock '+name)
        x=a[a['t']<=last]
        if len(x):parts.append(x)
        books.append([name,len(x),f[-1]])
    a=np.concatenate(parts)
    return a[np.argsort(a['t'],kind='stable')],books,last
def orderAR(name):
    spec,tag,prev=buyerAR[name]
    a,books,last=collectAR(spec)
    n,m,s,b,h=shipAR(spec,a)
    def install(d,act):
        h(d)
        return dict(sold=books,units=len(a),order=spec,first=int(a['t'][0]),last=last,tape=sh(d/'grid.arm'))
    return n,m,qm.redH(s),b,tag,prev,install,None
def paperAR(key):
    if key=='restart':
        from arreset import newR
        n,m,s,g=newR()
        return n,m,qm.redH(s),g,None,None
    return originAR(key) if key in supplierAR else orderAR(key)
def checkAR(act,names):
    return {name:judgeAR(name,act,paperAR,seconds=580) for name in names}
if __name__=='__main__':
    need(len(sys.argv)>=3,'mark/check/read and tags')
    checkAR(sys.argv[1],sys.argv[2:])
~~~~~~

<a id="src-arclip-py"></a>
## arclip.py

[回到本节](README.md)

~~~~~~python
"""Sensitivity analysis only. A velocity limit used here is not assumed true."""
import arbase  # load shared physics at shallow import depth
from aroffer import *
def clipAR(b,limit,charge=0):
    a=b.copy();lo=limit*6
    z=a['l']>=-lo
    a['r']=np.minimum(lo,a['r'])
    for u in ('ra','rb','rc','rd'):
        a[u]=np.minimum(lo,a[u])
    if charge&1:z&=(a['x']<=max(12,4+(limit+59)//60))
    if charge&2:
        q=(a['q']==0)&(a['r']>360*6)
        a['u'][q]=np.minimum(a['u'][q],171*60)
        z&=a['u'].astype('i4')+a['d']>=0
    return a[z]
def probeAR(nm,group,cap=5000,flags=0,stage=0,f=236,prev=None):
    if group in ['full','brisk']:g=hotAR
    else:g='+'.join('~tin'+s for s in group.split('.'))
    fee=int(f)
    a=invAR(g,fee-30)
    if group=='brisk':a=a[a['t']<=172]
    f=int(a['t'][0])
    a=clipAR(a,int(cap),int(flags))
    n,m,s,b,h=shipAR(g+'/'+str(fee)+'/147/'+str(stage),a)
    if prev and prev!='-':
        # Displayed f can shift when the early packet is edited. Re-index by
        # the day, never reuse a chronological input at the old line number.
        p=TA/(prev+'.bin')
        if f!=int(a['t'][0]):
            raw=p.read_bytes();fix=int(a['t'][0])-153
            need(f==153 and fix>0 and fee==236,'chronology')
            pages=list(yl.pagesH(raw))
            need(len(pages)==n+fix,'alignment')
            p=TA/(nm+'.offset');p.write_bytes(raw[pages[fix][1]:])
        return qm.trialsH(nm,n,m,s,folder=TA,extra=h,hist=nm.endswith('h'),lens=nm.endswith('b'),footprint=b,prior=p,timeout=510)
    dt,z=bodyAR(nm,b,n,m,s,a.tobytes())
    y=[v.split()for v in z.splitlines()if v[0].isdigit()]
    goals=[int(w.split()[1])+int(a['t'][0])for w in z.splitlines()if w.startswith('Goal ')]
    tr=[list(map(int,v.split()[1:]))for v in z.splitlines()if v.startswith('s ')]
    print(nm,'s',dt,'n',len(a),int(a['t'][0]),'mx',max(int(t[4])for t in y),
          'fees',goals,'sent',next((p[0]+int(a['t'][0])for p in tr if p[1]==6),None),flush=True)
if __name__=='__main__':
    for item in sys.argv[1:]:probeAR(*item.split(':'))
~~~~~~

<a id="src-arcoin-py"></a>
## arcoin.py

[回到本节](README.md)

~~~~~~python
"""Measure a joint whole-room lower bound and propose backward licenses."""
from arbase import *
from aronce import *
from pinzip import ccZip
def reportAR(s):
    # Only new diagnostics -- never used to delete a state.
    s=between(s,'    if(x>=99)census(0,x);','    trans[2]++;',r'''    if(x>=99)census(0,x);
    if(x>=132)census(1,1248-y);
    if(x>=99&&y<=131)census(2,x);
    if(x>=99&&y<=104)census(3,x);
    if(x>=285)census(4,x);
    if(x>=285)census(5,a.r);
    if(x>=360)census(6,1248-y);
    if(x>=380)census(7,1248-y);
    if(x>=390)census(8,1248-y);
    if(x>=400)census(9,1248-y);
''')
    return s
def arspec(spec):
    t,r,m,license,style=map(int,spec.split('.'))
    s=earlyAR(rawAR(t,r),style)
    s=reportAR(s)
    if license:s=onetimeAR(s,license)
    return t,m,s
def slicesAR(n,cut=6,start=0):
    return [*range(start+cut,n,cut)]
def selectAR(raw,n):
    p=list(yl.pagesH(raw))
    need(not p[-1][0] and len(p)>=n,'length')
    return raw[:p[n-1][1]]+bytes(4)
def gpAR(k,spec,prior=None,fn=arspec,splits=None,init=0,first=None,repeat=False,hook=None,cap=490,pre=None):
    n,m,src=fn(spec)
    phases=[init,*(splits if splits is not None else slicesAR(n,6,init)),n]
    need(all(a<b for a,b in zip(phases,phases[1:])),'days')
    if init:need(first,'entry')
    code=bound10(src,False)if pre is None else pre(src)
    summary=TA/(k+'.out');mask=TA/(k+'.bin')
    need(repeat or not summary.exists()and not mask.exists(),'existing')
    t0=time.monotonic();heads=[];tails=[];rows=[];disk=[]
    with tempfile.TemporaryDirectory(dir=TA)as tmp:
        d=Path(tmp);a=d/'g';a.write_bytes(groundAR().encode())
        old='-'
        if prior:
            b=TA/(prior+'.bin')
            old=d/'old'
            old.write_bytes(selectAR(b.read_bytes(),n))
        exe=ccZip(d,code);pending=d/'pending'
        if hook:hook(a)
        for l,r in zip(phases,phases[1:]):
            need(shutil.disk_usage(tmp).free>5600*2**20,'usage')
            left=(first if l==init and init else d/f'x{l}')
            try:
                tx=wsl('/usr/bin/prlimit','--as=12750000000','--',exe,a,str(n),str(m),'0',pending,old,
                           str(l+1),str(r),left,d/f'x{r}',timeout=cap)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as ex:
                log=TA/f'link-{k}-{time.time_ns()}.log'
                log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
                print(log.name,str(ex.stderr)[:127],str(ex.stdout)[-127:],flush=True);raise
            join10(rows,rowset10(tx,l,r))
            if r<n:need((d/f'x{r}').stat().st_size==8+64*rows[-1][4],'relay')
            if l>init:left.unlink()
            for u in tx.splitlines():
                if u.startswith('Goal '):heads.append(u)
                if u.startswith(('V ','root ')):tails.append(u)
            tot=sum(z.stat().st_size for z in d.glob('g.shard*'))
            disk.append(tot)
            print(k,r,rows[-1][4],rows[-1][5:11],tot//2**20,round(time.monotonic()-t0,1),len(heads),flush=True)
        need(len(tails)==n+1-init and tails[-1].startswith('root '),'reverse trace')
        out='\n'.join([' '.join(map(str,y))+' 'for y in rows]+heads+tails)+'\n'
        if repeat:need(out.encode()==summary.read_bytes()and mask.read_bytes()==pending.read_bytes(),'archive')
        else:
            pending.rename(mask);summary.write_bytes(out.encode())
    print(k,heads[:1],tails[-1],mask.stat().st_size,flush=True)
    return heads
if __name__=='__main__':
    for a in sys.argv[1:]:gpAR(*a.split(':'))
~~~~~~

<a id="src-areast-py"></a>
## areast.py

[回到本节](README.md)

~~~~~~python
"""A second, paid barrier: the first *upper* transfer across world X 1852.
Unlike the high plate this hit is required even when the actor never
arrives at the usual replenishment crystal. Prospect mode first."""
import arbase  # load shared physics at shallow import depth
from arprice import *
from arcoin import *
def lockAR(s,l):
    bits=l&255
    parts=''
    if bits&1:parts+='if(ph)key|=K(a.d<0?1+(a.d<-3605)+(a.d<-6750):0)<<60;\n'
    if bits&2:parts+='if(!ph)key|=K(a.d<0?1+(a.d<-3605)+(a.d<-6750):0)<<60;\n'
    if bits&4:parts+='if(ph==2)key|=K(bool(a.ground&1))<<29;\n'
    if bits&8:parts+='if(a.u>0)flags|=8;\n'
    if bits&16:parts+='if(x>=105 && x<144&&channel>860)flags|=1+32;\n'
    if bits&32:parts+='if(y<=168&&x>=108)flags|=2+256;\n'
    if bits&64:parts+='if(y<=175&&x>=108&&channel>=950)flags|=16;\n'
    return chan.inject(s,'    if((flags&1)||ph==1)',parts+'    if((flags&1)||ph==1)')
def dialAR(code):
    n,bits,mode,law,once=map(int,code.split('.'))
    s=lockAR(tr.rawAR(n,law),bits)
    if once:s=onetimeAR(s,once)
    return n,mode,s
def slabAR(s,price=0):
    s=between(s,'    int n=stopAt-day;','    trans[2]++;',r'''    int n=stopAt-day;
    if((x>=253&&y<=104)||x>=292){
        census(0,x);census(1,1248-y);census(2,a.r);
        if(a.charged){census(3,x);census(4,a.r);}
        if(a.r>=310*XS)census(5,x);
        if(a.u>=105*YS&&a.r>=310*XS)census(6,x);
        if(a.r>=380*XS)census(7,x);
        if(PRICE)early(x,y,q,a);
        return;
    }
    // Any future release must reach 1144 on the way. Normally
    // one free 1136 board, one spike platform below 1080 at most
    // (a revisit resets the height). Deliberate extra horizontal slack.
    if(y>104+19+4*n+1)return;
    if(y>116&&x>=99&&y>104+11+4*n+1)return;
    if(x<99&&190>104+15+4*n)return;
    if(x<99&&y<190&&190-y+190-104>24+5*n)return;
    if(n<=18){
        int u=max(325*XS,int(a.r));
        for(auto z:a.wr)u=max(u,int(z));
        int k=n<=12?148:179;
        if(u<HI&&(253-x-6*n)*72000LL>1LL*k*n*(2*u+246*(n+1)))return;
    }
    if(x>=132)census(8,1248-y);
    if(x>=132&&a.charged)census(9,1248-y);
    if(!permitted(x,y,q,a))return;
'''.replace('PRICE',str(int(price))))
    return s
def eastAR(label,spec):
    t,m,s=dialAR(spec)
    s=slabAR(s)
    d,txt=bodyAR(label,groundAR(),t,m,s,None,False,496)
    out=[list(map(int,u.split()))for u in txt.splitlines()if u[0].isdigit()]
    print(label,round(d,1),'max',max(max(r[1:5])for r in out),'alerts',
          [next((r[0]for r in out if r[j+5]>=lim),0)for j,lim in [(8,1115),(9,1115),(0,253),(3,253),(5,253),(6,253),(7,253)]],flush=True)
if __name__=='__main__':
    for p in sys.argv[1:]:eastAR(*p.split(':'))
~~~~~~

<a id="src-arfade-py"></a>
## arfade.py

[回到本节](README.md)

~~~~~~python
"""Measure the lateral premium under a high-end transfer order."""
import arbase  # load shared physics at shallow import depth
from arvars import *
def callerAR(tag,k,y,v,opts='',law=7,m=67,l=38):
    from types import FunctionType
    fun=FunctionType(tr.trailAR.__code__,dict(tr.trailAR.__globals__,groundAR=qm.cc.sillmap),tr.trailAR.__name__)
    l=int(l);s=corridorAR(k,l,opts,int(law))
    s=chan.inject(s,'    if(x>=213){early(x,y,q,a);return;}',
        '    if(x>=213){if(y<='+str(1408-int(y))+'&&a.r>='+str(int(v)*6)+')early(x,y,q,a);return;}')
    s=chan.inject(s,'    if(!permitted(x,y,q,a))return;',r'''    if(1408-y+(stopAt-day)*5+8<GOAL)return;
    if(!permitted(x,y,q,a))return;'''.replace('GOAL',y))
    fun(tag,s,l,int(m))
if __name__=='__main__':
    for p in sys.argv[1:]:callerAR(*p.split(':'))
~~~~~~

<a id="src-arheats-py"></a>
## arheats.py

[回到本节](README.md)

~~~~~~python
"""Independent calendar checks for the six late-B supplier classes.
Each argument concerns a single physical prefix. No saved trajectory is an axiom."""
import arbase
from arheight import *
from math import ceil
def timersAR():
    def n(x,t):
        u=np.float32(x)
        n=0
        while u>0:
            u=np.float32(u-t)
            n+=1
        return n
    vals=(.1,.15,.16,.2,.25,.3,.5);t=R(4473933,2**28)
    z=[n(x,np.float32(t))for x in vals]
    other=[n(x,np.float32(1/60))for x in vals]
    need(z==[6,9,10,12,15,18,30]and other[3]==13 and 900*t*3>45,'clock')
    need(117+8+29+30>182 and 133+8+29+30>182,'outbound')
    return dict(clock=list(t.as_integer_ratio()),counts=z,wrongDT=other)
def midB():
    w=qf.cc.bill_gate6()
    d,T,h,e,*_=w['arms'][0]
    need((d,T,h,e)==(9,118,1172000,18),'edge day')
    z=relaxedAR(h,18,3170)
    need(max(map(max,z))==1239202<1243000,'early B')
    early=[(d,fee+e,e)for d,fee,h,e,*_ in w['arms'][1:10]]
    need(all(10<=d<=18 and step>=137 and j>=13 for d,step,j in early)
       and len(early)==9,'other early B')
    late=[(d,fee+e,e)for d,fee,h,e,*_ in w['arms'][10:]]
    need(all(d>=19 and step>=140 and j>=6 for d,step,j in late),'late B')
    return dict(slow=early,last=late,slot=w['hop'],base=z)
def heightQ():
    # A hot Q after an actual X credit >350, with a long residual, must buy F0
    # at age 1 or 2. H contact is after Q. Even grant six (!) pixels of old
    # V pre-motion before F0, plus every V motion separately.
    rail=cert('flume')['tower']['rails']
    lo,hi=rail['samples']
    span=lambda n:max(x-lo[max(0,i-n)]for i,x in enumerate(hi))
    need(span(11)==26 and span(12)==28 and span(2)==6,'carrier window')
    age=[]
    for f in [1,2]:
        for t in range(f,12):
            for h in range(t+1):
                # last H before or after dash request. Allow an extra full slot
                # of V assignments either way; old pointer ends before F.
                main=[0 if j==f else (4001 if j>f else 5000) for j in range(h+1,t+1)]
                high=1158000+6000+span(t-h+1)*1000+sum(main)
                need(high<1243000,'two old continuations suffice')
                age.append([f,t,h,high])
    need(12+6+1>17 and 1+12>12 and 3+12>14,'climb, renewal, recovery')
    need(241*R(1201,1000)**2<350 and 14-12==2,'deferred charge')
    return dict(maxima=max(x[-1]for x in age),ages=age)
def earlyHop():
    rail=cert('flume')['tower']['rails'];lo,hi=rail['samples']
    need(len(hi)==len(lo)==31 and min(lo[j]-hi[j-1]for j in range(7,31))>=1,'rolling')
    # Last three S before P. P with H lease must be no later than
    # forward sample 8 if there is still a later move of the pointer.
    history=[[i,lo[i],hi[i],min(lo[j]-hi[j-1]for j in (i-2,i-1,i))]
             for i in range(3,31)]
    last=max(i for i,l,h,w in history if w==0)
    need(last==8 and hi[last+12]==24,'early climbing')
    lastV=1160+hi[last+12]
    ceilings=[lastV*1000+2001+12*5000,
              (lastV+1+6)*1000+12*4001,
              (lastV+1+6)*1000+12*5000]
    need(max(ceilings[:2])<1248000 and ceilings[-1]<1264000,'with early credit')
    # V contact is lost upward only if at g=top-1. SlipCheck uses points
    # at g+7 and g+11, 11px standing, g+11>top-16.
    side=[g for g in range(-26,0) if not(-16<g+7<=0 or -16<g+11<=0)]
    need(side==list(range(-6,0))and -6-3*(1+3)>-27,'at the lip')
    zone=[]
    for h in (6,11):
        xs=list(range(2196,2213));ys=list(range(1100,1238))
        need(all(qf.atW(x,g,h)for x in xs for g in ys),'free')
        near=[]
        # Enumerate west-facing body edges of terrain within any possible
        # displacement from one of the last three right-wall checks.
        for g in ys:
            for x in range(2197,2228):
                if qf.atW(x,g,h) and not qf.atW(x+1,g,h):near.append((x,g))
        need(not near,'other wall')
        zone.append([h,xs[0],xs[-1],ys[0],ys[-1]])
    need(1154-3*(1+3)>1100 and 1207+3*(2+3)<1238 and
         2196+3+8+5<=2212 and 2212+8+5<2228,'side scope')
    # 5 is not available in conjunction with 8+3: squish at H is after
    # the main motion and there is no demand for an upward correction here.
    return dict(lease=history,top=lastV,ceil=ceilings,lip=side,zone=zone)
def earlyStep():
    # Starting with the P impulse. Use the westmost V ejection as a free
    # restart. An old marker gets its multiplier; H has not yet been used.
    t=R(4473933,2**28);d=R(1201,1000)
    need(206*d*d<350 and 241*d<350 and 325<350,'unfunded X')
    z=ceil(171*d*t)
    # If F starts on the first read we grant the following two hyper steps;
    # otherwise grant one new hyper and a preceding westward step.
    dx=[z*3,2*ceil(325*t),z+ceil(325*t)]
    need(dx==[12,12,10]and 2212-max(dx)>2198 and 2210-2*ceil(325*t)>2196,'fresh H')
    need(2210-ceil(325*t)>2198 and 2212-2*z>2198,'queries')
    a=[1158+32+9*5,1215*1000+8*4001,1215+8*5]
    need(a[0]<1248 and a[1]<1248000 and a[2]<1264,'after H')
    need(ceil(350*t)==6 and 2228+3*(6+5+2)==2267,'F bound')
    return dict(scan=dx,credit=a,x=2267)
def hotTerms():
    return dict(timers=timersAR(),ages=midB(),upper=cashAR(),west=velocitiesAR(),
                tail=heightQ(),press=earlyHop(),sweep=earlyStep())
if __name__=='__main__':
    for fnc in [timersAR,midB,cashAR,velocitiesAR,heightQ,earlyHop,earlyStep]:
        p=fnc()
        print(fnc.__name__,len(p),p.get('maxima','')if isinstance(p,dict)else'',flush=True)
~~~~~~

<a id="src-arheight-py"></a>
## arheight.py

[回到本节](README.md)

~~~~~~python
"""Delay at the western 6b upper mouth. Full domains, not sampled lifts."""
from arbase import *
import fnumber as fn
import qfinance as qf
from fractions import Fraction as R
def gifts(g,allow=True):
    drift=max(g,min(g+1000,1289000))if g>=1269000 else g
    if allow and g>=1282000:drift=max(drift,min(g+7000,1289000))
    return drift
def relaxedAR(base,n,free):
    # Early rail. Cost of alignment is ignored; a new request still
    # requires 12 slots, with at most 10 fast steps after each such request.
    t=[base]*12
    hist=[t]
    for _ in range(n):
        p=[gifts(x)for x in t]
        t=[p[-1]]+[x+4002 for x in p[:10]]+[max(p[10:])+free]
        hist.append(t)
    return hist
def lateAR(base,n,rates,allow,zero=0):
    # Only a possible aligned history needs to point to a request;
    # it can lie anywhere, even in the second half of the trace.
    raw=[base]
    for j in range(n):
        raw.append(gifts(raw[-1],allow)+(0 if zero==j+1 else rates[j]))
    return raw
def cashAR():
    old=cert('arcade6')['movement']['lift']
    rail=cert('flume')['tower']['rails']
    doors=qf.cc.bill_gate6()['arms']
    bills=[]
    need([x[0]for x in doors]==list(range(9,30)),'cohorts')
    for day,rent,h,*_ in doors:
        n=152-rent
        need(rent==109+day and h==1000*min(1215,old[day-1]['base']),'prior')
        rates=old[day-1]['rate']+[4001]*8
        draft=lateAR(h,n,rates,True)
        if day<=13:
            v=max(185,162+max(rail['velocity'][:day-8]))
            free=max(3170,((v*100+2)//3)-3000+2)
            need(185<=v<=198 and 3170<=free<=3603,'earliest')
            z=relaxedAR(h,n,free);top=max(map(max,z))
            item=dict(coldV=v,free=free,history=z)
        else:
            need(n<=len(rates) and max(rates)<=5000 and h+12*5000<1282000,'alignment age')
            a=lateAR(h,n,rates,False);b=[lateAR(h,n,rates,True,k)[-1]for k in range(1,n+1)]
            top=max(a[-1],max(b))
            item=dict(ordinary=a,zero=b)
        need(top<1307000,'activation calendar '+str((day,n,top)))
        bills.append(dict(day=day,paid=rent,steps=n,H=h,top=top,baseline=draft[-1],**item))
    return bills
def velocitiesAR():
    # Last Q can have no horizontal lift in its remaining lifetime at A.
    # Even two extra rail steps in between Q and the last direct contact.
    rows=fn.fq.waveZ(1158+32+2*3,18,5000)
    need(max(rows)<1307000 and R(1201,1000)**2*241<350 and 291-14*4<=235,'warm residue')
    need(6+12<24 and 17+1<2*12 and 10+11-17<=10,'duration')
    return dict(h=rows,upper=350)
if __name__=='__main__':
    a=cashAR()
    print(max(v['top']for v in a),[v['day']for v in a if v['baseline']>=1307000],velocitiesAR()['h'][-1])
~~~~~~

<a id="src-arhostile-py"></a>
## arhostile.py

[回到本节](README.md)

~~~~~~python
"""End-to-end negative controls: keep the same exit, mutate the assumptions
or a *single* necessary projection. Failure must be in the terminal, not I/O."""
import arbase
from arbill import *
import struct
def adverseAR(which,act):
    dest=AC/(which+'.negative.json')
    mask=b'';who='amber0'
    if which=='erase':
        name=buyerAR[who][0]
        z=gzip.decompress((AC/(who+'.gz')).read_bytes())
        rows=list(qm.pagesH(z))
        n,i,j=rows[-2]
        need(n==335 and j+4==len(z) and not rows[-1][0],'final page')
        # Remove just its first projection; the page format stays legal.
        mask=z[:i]+struct.pack('<I',n-1)+z[i+8:]
        need(len(mask)+4==len(z) and sum(1 for _ in qm.pagesH(mask))==len(rows),'one')
        desc=dict(owner=who,original=yl.digestH(z),changed=yl.digestH(mask),
                  days=len(rows),omitted=struct.unpack_from('<I',z,i+4)[0])
    else:
        need(which=='overpay','which')
        name='~wiP/236/147/0'
        a=(AC/'wiP.cpp').read_text();b=(AC/'wiT.cpp').read_text()
        need(a!=b and a.replace('a.high=14;a.kick=14;','a.high=2;a.kick=2;')==b,'only expiry')
        desc=dict(owner='lateB',replacement='wiP',diff=[14,2])
    temp=buyerAR.copy()
    temp['adverse']=(name,None,None)
    n,m,s,g,tag,pr,setup,_=FunctionType(orderAR.__code__,dict(globals(),buyerAR=temp))('adverse')
    if which=='erase':need(sh(AC/(who+'.cpp'))==yl.digestH(s.encode()),'source')
    with tempfile.TemporaryDirectory(dir=TA)as p:
        d=Path(p);grid=d/'grid';grid.write_bytes(g.encode())
        record=setup(d,'probe');path=d/'mask'
        if mask:path.write_bytes(mask)
        desc.update(solver=yl.digestH(s.encode()),supply=record,duration=n)
        if act=='read':desc.update(read(dest)['terminal'])
        else:
            ex=chan.hall.compile(d,s)
            try:wsl(ex,grid,str(n),str(m),'0',(path if mask else '-'),'-',timeout=423)
            except subprocess.CalledProcessError as e:
                msg=e.stderr.strip();code=e.returncode
                if code!=5 or not re.fullmatch('failed clearance [0-9]+ [01] [0-9]+',msg):
                    (TA/('negative-'+str(time.time_ns())+'.log')).write_text(str(e)+'\n'+str(e.stderr)+'\n'+str(e.stdout))
                    raise
                print(which,msg,flush=True)
                desc.update(code=code,reason=msg)
            else:raise ValueError('invalid control cleared '+which)
    need(desc['code']==5 and re.fullmatch('failed clearance [0-9]+ '+str(int(bool(mask)))+' [0-9]+',desc['reason']),'diagnostic')
    v=dict(material={k:x for k,x in desc.items()if k not in ('code','reason')},
        terminal={k:desc[k]for k in ('code','reason')})
    yl.keep(dest,v,act=='mark'and not dest.exists())
    return v
if __name__=='__main__':
    for k in sys.argv[2:]:print(adverseAR(k,sys.argv[1])['terminal'])
~~~~~~

<a id="src-arkernel-py"></a>
## arkernel.py

[回到本节](README.md)

~~~~~~python
"""Generate the Lean kernel by transferring the literal monitor and ledgers."""
import arbase
from arbill import *
def generateAR(c,write=False):
    # Recompute the expensive late alignments with only a flag, rather
    # than specifying the unique reading on which an alignment was paid.
    rows=[]
    for rail in cashAR()[5:]:
        r=cert('arcade6')['movement']['lift'][rail['day']-1]
        v=(r['rate']+[4001]*8)[:rail['steps']]
        paid=0;unpaid=rail['H'];z=[]
        for step in v:
            z.append((unpaid,paid,step))
            paid=max(gifts(unpaid,True),gifts(paid,True)+step)
            unpaid=gifts(unpaid,False)+step
        z.append((unpaid,paid,0))
        # Old cashAR grants prepayment *even before* the first request;
        # debt must have been settled by the end. This second table grants
        # it only from the first request, as required by the physical cut.
        brute=[];anticipated=[]
        for k in range(len(v)):
            a=b=rail['H']
            for j,t in enumerate(v):
                a=gifts(a,j>=k)+(0 if j==k else t)
                b=gifts(b,True)+(0 if j==k else t)
            brute.append(a);anticipated.append(b)
        need([q[0]for q in z]==rail['ordinary']and max([unpaid]+anticipated)==rail['top']and
             anticipated==rail['zero']and max(brute)==paid,'independent calendar')
        need(max(unpaid,paid)==rail['top']-int(rail['day']==15),'prepayment crossover')
        rows.append(z)
    need(len(rows)==16,'phase window')
    s=chan.inject((AR/'Stem.lean').read_text(encoding='utf8'),'-- RECORDS',
                  'def books : List (List Row) := ['+',\n'.join(map(str,rows))+']')
    s+='\nabbrev Tariff := Nat × Nat × Nat × Nat\n'
    s+='def bills : List Tariff := ['+',\n'.join(str(tuple(x))for x in tiersAR().values())+']\n'
    s+="""
def meets (b : Tariff) : Bool :=
  decide (255 ≤ b.1 ∧ 339 ≤ b.2.1 ∧ 256 ≤ b.2.2.1 ∧ 299 ≤ b.2.2.2)
theorem every : bills.all meets = true := by decide +kernel
theorem perRow {a b c d : Nat} (h : (a,b,c,d) ∈ bills) :
    255 ≤ a ∧ 339 ≤ b ∧ 256 ≤ c ∧ 299 ≤ d :=
  of_decide_eq_true (List.all_eq_true.mp every _ h)
"""
    v=(AR.parent/'ramp8'/'Rules.lean').read_text(encoding='utf8')
    s+=v[v.index('abbrev Edge :='):]+'\n'
    a=c['dfa']['proof']
    s+='def arrival : List Nat := '+str(a['pay'])+'\n'
    s+='def toll (i : Nat) : Nat := arrival.getD i 0\n'
    s+='def routes : List Edge := [\n  '+',\n  '.join(str(tuple(x))for x in a['edges'])+']\n'
    s+="""
theorem valid : Prices toll routes = true := by decide +kernel
theorem exits {v t : Nat} (h : Travel routes v t) (q : v=56 ∨ v=80) : 735 ≤ t := by
  have a := paid toll (by rfl) valid h
  rcases q with rfl|rfl
  · exact a
  · exact a

theorem total {v t a b : Nat} (h : Travel routes v t)
    (q : v=56 ∨ v=80) (start : 936 ≤ a) (back : 917 ≤ b) :
    2588 ≤ a+t+b := by
  have := exits h q
  omega
theorem west {v t a b : Nat} (h : Travel routes v t)
    (q : v=56 ∨ v=80) (start : 936 ≤ a) (back : 962 ≤ b) :
    2633 ≤ a+t+b := by
  have := exits h q
  omega
theorem units : 2588*17=43996 ∧ 2633*17=44761 ∧ 2887-2588=299 := by decide
"""
    p=AR/'Ledger.lean'
    if write:p.write_bytes(s.encode())
    need(p.read_bytes()==s.encode(),'literal')
    return chan.panes.proofs(write,AR,'Ledger.lean','Arbor')
if __name__=='__main__':
    print(len(generateAR(carriage(),'write'in sys.argv)))
~~~~~~

<a id="src-arleak-py"></a>
## arleak.py

[回到本节](README.md)

~~~~~~python
"""Gravity intervention. Count dependencies, never call a merged
representative an actual trajectory. Red provenance is cleared at read start.
"""
import arbase  # load shared physics at shallow import depth
from arprice import *
def leakAR(phase):
    s=qm.redH(corridorAR('A',17,'',7+phase*256))
    c=chan.inject
    s=c(s,'        parent=z.prev;\n        if(!support.empty()', '        parent=0;\n        if(!support.empty()')
    s=c(s,'void settle(int x,int y,int q,Sky a){',r'''int64_t launched,returned,quick;
int high=-1;
void settle(int x,int y,int q,Sky a){
    if(parent&&y==80&&x>=66&&x<=106&&q==N){
        returned++;
        if(a.r>=250*XS)quick++;
        high=max(high,int(a.r));
    }''')
    s=c(s,'        z.l=add(b.l,240);z.r=add(b.r,240);\n        after(x,y,z,0);',r'''        z.l=add(b.l,240);z.r=add(b.r,240);
        parent=unsigned(a.ground&&y==80&&x>=66&&x<=97&&z.r>=250*XS);
        launched+=parent;
        after(x,y,z,0);parent=0;''')
    s=c(s,'        drive();',r'''        launched=returned=quick=0;high=-1;
        drive();
        cout<<"leak "<<day<<" "<<launched<<" "<<returned<<" "<<quick<<" "<<high<<endl;''')
    return s
def confirmAR(phase,act='pilot'):
    s=leakAR(phase);k=f'drop{phase}'
    if act!='read':
        dt,txt=bodyAR(k,qm.cc.sillmap(),17,67,s,None,False)
    else:txt=(TA/(k+'.logc')).read_text()
    b=[list(map(int,v.split()[1:]))for v in txt.splitlines()if v.startswith('leak ')]
    need(len(b)==17,'all')
    print(k,[sum(z[i]for z in b)for i in range(1,4)],max(z[4] for z in b),flush=True)
    return dict(src=yl.digestH(s.encode()),raw=yl.digestH(txt.encode()),bars=b)
if __name__=='__main__':
    for p in [0,1,2,3,7]:confirmAR(p)
~~~~~~

<a id="src-arlease-py"></a>
## arlease.py

[回到本节](README.md)

~~~~~~python
"""Chamber admission. Split the expiry *of the launcher* from the time
a later ordinary jump can last. Ages are entered into the quotient only
where they distinguish those two facts. Experimental, not used in scoring."""
import arbase  # load shared physics at shallow import depth
from arwarm import *
from types import FunctionType
def paidAR(s,num=1):
    rem=int(re.search(r'oldLift\(\)\{return day<=(\d+)',s)[1])
    key='    if(day<=6)key'
    app=''
    if num&1:
        app+=r'''    if(day<=FENCE+14){
        key|=K(a.jump&&day+a.jump<=FENCE+11)<<57;
        key|=K(a.half&&day+a.half<=FENCE+11)<<58;
        key|=K(a.high&&day+a.high<=FENCE+14)<<59;
    }
'''.replace('FENCE',str(rem))
        # Move both vertical-polarity bits to bits 60:61.
        s=s.replace('+(a.d<-6750):0)<<57;', '+(a.d<-6750):0)<<60;')
        need(s.count('+(a.d<-6750):0)<<60;')==2,'phases')
        p='int ext=1?lease(n==160*YS?15:12):0;'
        if p in s:
            s=chan.inject(s,p,'int ext=day+count<='+str(rem)+'+(n==160*YS?15:12)?lease(n==160*YS?15:12):0;')
    if num&2:app+='    key|=K(bool(a.kick&127))<<48;\n'
    if num&4:app+='    if(day<=17)key|=K(max(a.r,int16_t(a.wr[0]))>1919)<<52;\n'
    if num&8:app+='    if(day<=18)key|=K(min(31,max(0,int(max(a.r,a.wr[0]))-1259)/211))<<42;\n'
    if num&16:app+='    if(day<=17)key|=K(bool(a.jump||a.high||a.half))<<53;\n'
    if num&32:app+='    if(day<=20)key|=K(a.clk)<<38;\n'
    if num&64:app+='    if(day<=16)key|=K(min(15,a.u>0?(a.u+959)/960:0))<<34;\n'
    if num&128:app+='    if(day<=20)key|=K((a.wr[0]>1439)+(a.wr[2]>1800)*2+(a.wr[3]>2000)*4)<<49;\n'
    return chan.inject(s,key,app+key)
def transferAR(era,n,law=1799,m=67,options='',fee=None,lease=3):
    def door(*args):return paidAR(corridorAR(*args),lease)
    u=FunctionType(warmAR.__code__,dict(warmAR.__globals__,corridorAR=door),warmAR.__name__,warmAR.__defaults__)
    return u(era,n,law,m,options,fee)
def probe(nm,era,k=3,stop=171,opts='',law=1799):
    n=int(stop)-settingAR(era)[1]
    n,m,s,g=transferAR(era,n,int(law),67,opts,None,int(k))
    dt,x=bodyAR(nm,g,n,m,s,None,False,514)
    v=np.fromfile(TA/(nm+'.arm'),dtype=dtype)
    print(nm,len(v),dt,max(int(u.split()[4])for u in x.splitlines()if u[0].isdigit()),
      [min(a['t'],default=0).item()if len(a)else None for a in [v,v[v['r']>500*6],v[(v['r']>400*6)&(v['g']>=1328)]]],max(v['r'],default=0)//6,flush=True)
if __name__=='__main__':
    for x in sys.argv[1:]:probe(*x.split(':'))
~~~~~~

<a id="src-aroffer-py"></a>
## aroffer.py

[回到本节](README.md)

~~~~~~python
"""Untrusted per-supplier tail prices for the rolling 6c release.
Lists of causal predecessors retain every overlapping giver, including marks
that changed no coordinate. Scalar audits will not trust this reverse pass.
"""
import arbase  # load shared physics at shallow import depth
from arval import *
hotAR='~glowD6+~glowD7+~glowM+~glowY8+~glowY9+~glowF10+~glowF11'
def ticket(s):
    p=s.index('void issue(){')
    a=s.index('        blank=false;',p)
    b=s.index('\n    }\n}',a)
    body=s[a:b].replace('continue;','return;')
    start=s[p:a]
    return s[:p]+'void invoice(Invoice &p){\n'+body+'\n}\n'+start+'        invoice(p);'+s[b:]
def reverseAR(s):
    s=ticket(s)
    c=chan.inject
    s=c(s,'void hit(unsigned to){',r'''vector<unsigned> lines[201],offsets[201];
bool contributing=false;
string lead;
void hit(unsigned to){
    if(contributing){
        req(stage==0&&recordArcs,"issue stage");
        lines[day].push_back(to);
    }''')
    s=c(s,'        invoice(p);',r'''        auto &t=offsets[day];
        req(!contributing&&lines[day].size()<(1ull<<32),"issue length");
        if(t.empty())t.push_back(0);
        contributing=true;invoice(p);contributing=false;
        req(lines[day].size()<(1ull<<32),"payload");
        t.push_back(lines[day].size());''')
    s=c(s,'vector<char> back(const vector<char>& live){','vector<uint8_t> back(const vector<uint8_t>& live,int t){')
    s=c(s,'vector<char> cold(start.size());','vector<uint8_t> cold(start.size());')
    s=c(s,'if(k==~0u||live.at(k)){cold[i]=1;}','int r=k==~0u?t:live.at(k);if(r&&(!cold[i]||cold[i]>r))cold[i]=r;')
    s=c(s,'vector<char> yes(end);','vector<uint8_t> yes(end);vector<uint8_t> pay[201];')
    s=c(s,'yes=z.edge[j].back(yes);',r'''if(!j&&!offsets[t].empty()){
                auto&off=offsets[t];auto&v=lines[t];
                for(unsigned a=1;a<off.size();a++){
                    int r=stopAt+1;
                    for(unsigned b=off[a-1];b<off[a];b++){
                        auto k=v[b];int q=k==~0u?t:yes.at(k);
                        if(q)r=min(r,q);
                    }
                    req(r>=t&&r<=201,"answer");
                    pay[t].push_back(r);
                }
            }
            yes=z.edge[j].back(yes,t);''')
    s=c(s,'sizes[j]=count(yes.begin(),yes.end(),1);','sizes[j]=int(yes.size())-count(yes.begin(),yes.end(),0);')
    s=c(s,'req(storeLens.good(),"write");',r'''req(storeLens.good(),"write");
    ofstream bill(lead+".quote",ios::binary);req(bill.good(),"bill");
    for(auto&v:pay)if(!v.empty())bill.write((char*)v.data(),v.size());
    bill.close();req(bill.good(),"price");''')
    s=c(s,'    req(argc>=4,"arg");','    req(argc>=4,"arg");lead=argv[1];')
    return s
def indexedAR(groups,last):
    a=[];p=[]
    for j,x in enumerate(donorsAR(groups)):
        w=x[x['t']<=last];a.append(w);p.append(np.full(len(w),j,dtype='u1'))
    y=np.concatenate(a);z=np.argsort(y['t'],kind='stable')
    return y[z],np.concatenate(p)[z]
def recordsAR(spec):
    g,cap,*_=spec.split('/')
    return indexedAR(g,int(cap)-30)
def openAR(name):
    rec=read(TA/(name+'.tag'))
    arr,groups=recordsAR(rec['spec'])
    b=(TA/(name+'.quote')).read_bytes()
    need(len(arr)==len(groups)==len(b)==rec['n']and rec['root']==yl.digestH(arr.tobytes())and
         rec['price']==yl.digestH(b),'shelf')
    price=np.frombuffer(b,dtype='u1').astype('i4')+int(arr['t'][0])
    return rec,arr,groups,price
def recapAR(name):
    z,a,g,b=openAR(name)
    groups,cut,*_=z['spec'].split('/');cut=int(cut)
    for i,k in enumerate(groups.split('+')):
        s=g==i;c=s&(b<cut);f=s&(b<b[s].min()+3)&c
        v=a[f]
        print(k,int(s.sum()),int(c.sum()),int(b[s].min()),len(v),
          *[[int(np.min(v[l])//m),int(np.max(v[l])//m)]for l,m in [('t',1),('g',1),('r',6),('u',60)]]if len(v)else[],flush=True)
def quoteAR(k,spec,prior='',match=''):
    need(not list(TA.glob(k+'.*')),'name')
    n,m,s,g,emit=shipAR(spec)
    s=reverseAR(s)
    st=time.monotonic()
    with tempfile.TemporaryDirectory(dir=TA)as path:
        d=Path(path);p=d/'grid';p.write_bytes(g.encode());emit(d)
        exe=chan.hall.compile(d,s)
        try:
            out=wsl('/usr/bin/prlimit','--as=11668888999','--',exe,p,str(n),str(m),'0',d/'m',TA/(prior+'.bin')if prior else '-',timeout=566)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            log=TA/f'offer-{k}-{time.time_ns()}.log'
            log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(log.name,str(ex.stderr)[:165],str(ex.stdout)[-199:],flush=True);raise
        b=(d/'grid.quote').read_bytes()
        if match:
            need((d/'m').read_bytes()==(TA/(match+'.bin')).read_bytes(),'reverse not reproducible')
            need(qm.stripH(k,out)==qm.stripH(match,(TA/(match+'.out')).read_text()),'match')
        (TA/(k+'.quote')).write_bytes(b)
        (TA/(k+'.out')).write_bytes(out.encode())
        rec=dict(spec=spec,prior=prior,match=match,n=len(b),first=min(b),last=max(b),price=yl.digestH(b),root=sh(d/'grid.arm'))
        (TA/(k+'.tag')).write_text(json.dumps(rec),encoding='utf8')
        print(k,round(time.monotonic()-st,1),len(b),min(b),max(b),flush=True)
    recapAR(k)
if __name__=='__main__':
    for x in sys.argv[1:]:
        if ':' in x:quoteAR(*x.split(':'))
        else:recapAR(x)
~~~~~~

<a id="src-aronce-py"></a>
## aronce.py

[回到本节](README.md)

~~~~~~python
"""Single redemption on the static part of 6a. Keep a non-use branch
on any hull at an ambiguous contact, protected through both subphases."""
import arbase  # load shared physics at shallow import depth
from arscope import *
def onetimeAR(s,fl=1):
    # Can repurpose inlet: K has no A/W provenance, this bit is read
    # only by the address and through the two ph transitions.
    v=[w for w in s.splitlines()if 'inlet' in w]
    need(len(v)==5 and 'if(day<=6)' in v[1],'identity')
    s=chan.inject(s,'if(day<=6)key|=K(inlet)<<63;','key|=K(inlet)<<63;')
    r='    if(x>=157&&x<=179&&y>=99&&y<=(a.leg?122:117))a.charged=1;'
    gate='(!inlet)'if fl&1 else 'true'
    code=r'''    if(x>=157&&x<=179&&y>=99&&y<=(a.leg?122:117)&&!a.charged&&GUARD){
        const int prior=inlet;inlet=1;
        Sky b=a;b.charged=1;
        if(y>117)b.tall();
        settle(x,y,q,b);inlet=prior;
    }'''.replace('GUARD',gate)
    return chan.inject(s,r,code)
def fireAR(bounds):
    f,p=bounds.split('+')
    n,m,s=scopeAR(p)
    if int(f):s=onetimeAR(s,int(f))
    return n,m,s
if __name__=='__main__':
    for k in sys.argv[1:]:
        name,c=k.split(':')
        t,m,s=fireAR(c)
        trailAR(name,s,t,m)
~~~~~~

<a id="src-arpairs-py"></a>
## arpairs.py

[回到本节](README.md)

~~~~~~python
"""Ceilings of independent prices from real controls only.
The cut times are paid readings, not raw input positions."""
import sys
from pathlib import Path
AR=Path(__file__).resolve().parent;TA=AR/'trial'
sys.path.insert(0,str(AR.parent/'linchpin6'))
from pinrejoin import *
def bystate():
    z=inputs();q=inventory();names={}
    for n,price,cuts,poses in z:
        k=str([poses[6],q[n][7:9],poses[7],poses[8]])
        if n=='native' or k not in names:names[k]=n
    return [next(v for v in z if v[0]==n)for n in names.values()]
def atgate(r,full=False):
    e,h,k,a1,_,_,cut,*after=whereK(r)
    need(k>0,'K')
    open6b,open6c=[i-fbase for i,c,x in r['events']if c=='entered' and x in ('6b','6c')]
    start=[i-fbase for i,c,x in r['events']if c=='entered' and x=='6a'][0]
    t=r['times'];p=r['frames']
    def when(u):return t[u-1]//C-k
    def view(i,off):
        f,x,y,v,w,q,n,g=p[i-1]
        return [when(i)-off,int(round(x)),int(round(-y)),int(round(v)),int(round(-w)),q,n]
    six=range(cut,open6b-40+1)
    def gate(test,it,off):
        v=next(i for i in it if test(round(p[i-1][1]),round(-p[i-1][2])))
        return view(v,off)
    a=gate(lambda x,z: 1699<=x<=1703,six,0)
    b=gate(lambda x,z: x>=1732 and z>=1115,six,0)
    c=gate(lambda x,z: x>1884 and z>=1144,six,0)
    v=gate(lambda x,z: x>=2144 and z>=1307 or x>=2212 and z>=1243,range(open6b,open6c-40+1),40)
    return [k,cut,view(cut,0),a,b,c,view(open6b,40),v,view(open6c,80),when(start)]
def genuine():
    rows=bystate()
    q=inventory()
    result=[]
    with Batch()as b:
        for i in range(0,len(rows),15):
            w=rows[i:i+15];re=b.run([request(q[x[0]])for x in w])
            for x,r in zip(w,re,strict=True):
                need(x==data(x[0],q[x[0]],r),'source')
                result.append([x[0],x[1][-1],atgate(r)])
    print('movies',len(result),flush=True)
    for j in range(3,9):
        o=[(r[2][j][0],r[0],r[1],r[2][j])for r in result]
        print(j,min(o),max(t[0]for t in o))
    return result
if __name__=='__main__':
    z=genuine();raw=(compact(z)+'\n').encode()
    p=AR/'district.json'
    if '--save'in sys.argv:
        need(not p.exists(),'once')
        p.write_bytes(raw)
    if '--save'in sys.argv or '--check'in sys.argv:need(p.read_bytes()==raw,'receipt')
~~~~~~

<a id="src-arprice-py"></a>
## arprice.py

[回到本节](README.md)

~~~~~~python
"""Exploratory invoice market at the 6b/6c seam. Price *whole* transports;
travelling fast to a door is not ordered by the exit price."""
import arbase  # load shared physics at shallow import depth
from arvars import *
import floft as fl
import fharbor as fh
import qhot, qprice
def gridC():return qm.hb.harbor_grid()
dtype=qstock.statetypeQ()
def oldU(k):
    raw,spec=qm.getShelf(k)
    a=np.frombuffer(raw,dtype=dtype)
    need(len(a)==spec[0],'old table')
    return a
def donorsAR(groups):
    for k in groups.split('+'):
        if k[0]=='~':
            p=TA/k[1:]
            need(p.with_suffix('.arm').is_file() and p.with_suffix('.logc').is_file(),'incomplete supplier '+k)
            last=p.with_suffix('.logc').read_text().splitlines()
            need(last[-1].startswith('Cleared ') and last[-2].startswith('Invoice '),'invalid receipt')
            a=p.with_suffix('.arm').read_bytes()
            need(len(a)==int(last[-2].split()[-1])*64,'incomplete payload')
            yield np.frombuffer(a,dtype=dtype)
        elif k.startswith('arc'):yield oldU(k)
        else:
            for g in k:
                for u in qm.groupsZ(g).split('+'):yield oldU(u)
def invAR(groups,cut,lag=0):
    u=[]
    for s in donorsAR(groups):
        if lag:
            s=s.copy()
            s['t']+=lag
        for p in [s[s['t']<=cut]]:
            if len(p):u.append(p)
    a=np.concatenate(u)
    return a[np.argsort(a['t'],kind='stable')]
def costAR(first,cut,until,plate=7,deep=0,west=False):
    end=cut-(9 if west else 30)
    need(end<260 and cut>first and end>=first,'main')
    m=67
    if west:
        # Defined later; no eastern conditional clock on the western exit.
        raise ValueError('west')
    s=qm.sendQ(first,end,m,int(bool(until)))
    s=qm.rushQ(qm.taperQ(qm.fenceQ(s),first,until),until,first,1)
    s=fh.sharpenF(qm.postclockQ(s,29),plate&31)
    if plate&32:s=bonkPin(s)
    if plate&64:
        s=chan.inject(s,'        a.leg=1;\n        if(a.u<0&&!graceNow)a.tall();',r'''        if(!graceNow&&a.i1){
            Sky b=a;b.tall();
            firstTab.put(address(x,f,q,b,1),b,parent);
            if(a.u<0)return;
            a.d=0;
        }
        a.leg=1;''')
    if plate&128:s=zeroF(s,7)
    if plate>255:
        need(not deep,'split collision')
        s=varianceAR(s,plate>>8)
        if plate&256:s=chan.inject(s,'    if(ph)key|=K(a.d<0?1+(a.d<-3605)+(a.d<-6750):0)<<57;','    if(ph)key|=K(a.d<0?1+(a.d<-3605)+(a.d<-6750):0)<<60;')
        if plate&512:s=chan.inject(s,'    if(!ph)key|=K(a.d<0?1+(a.d<-3605)+(a.d<-6750):0)<<57;','    if(!ph)key|=K(a.d<0?1+(a.d<-3605)+(a.d<-6750):0)<<60;')
    if deep:s=qm.stagesZ(s,deep)
    s=chan.inject(s,'vector<Invoice> stock[220];','vector<Invoice> stock[300];')
    return cut-first-1,m,s,gridC()
def bodyAR(prefix,grid,n,m,src,extra=None,record=True,timeout=416):
    f=TA/(prefix+'.logc')
    need(not f.exists(),'existing')
    st=time.monotonic()
    with tempfile.TemporaryDirectory(dir=TA)as path:
        d=Path(path);g=d/'grid';g.write_bytes(grid.encode())
        if extra is not None:(d/'grid.arm').write_bytes(extra)
        try:
            exe=chan.hall.compile(d,src)
            u=wsl('/usr/bin/prlimit','--as=7444444444','--',exe,g,str(n),str(m),str(int(record)),'-','-',timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            log=TA/f'price-{prefix}-{time.time_ns()}.log'
            log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(log.name,str(ex.stderr)[:134],str(ex.stdout)[-142:],flush=True);raise
        f.write_bytes(u.encode())
        j=d/'grid.arm'
        if extra is None and j.exists():j.rename(TA/(prefix+'.arm'))
    return round(time.monotonic()-st,1),u
def outlookAR(nm,groups,cost,until,v=7,deep=0,lag=0):
    cost=int(cost);a=invAR(groups,cost-30,int(lag));xd=int(a['t'][0])
    n,m,s,g=costAR(xd,cost,int(until),int(v),int(deep))
    dt,z=bodyAR(nm,g,n,m,s,a.tobytes())
    y=[v.split()for v in z.splitlines()if v[0].isdigit()]
    goals=[int(v.split()[1])+xd for v in z.splitlines()if v.startswith('Goal ')]
    tr=[list(map(int,v.split()[1:]))for v in z.splitlines()if v.startswith('s ')]
    at=next((p[0]+xd for p in tr if p[1]==6),None)
    c=min([r[0]+xd for r in tr if r[1]>=172 and r[2]<=101]or[999])
    print(nm,'s',dt,'R',len(a),xd,'max',max(int(v[4]) for v in y),'alarm',goals,'firstsrc',at,'C',c,flush=True)
if __name__=='__main__':
    # Validate all publishers before starting the first dependent job.
    for sp in sys.argv[1:]:
        grp=sp.split(':')[1]
        if '~' in grp:need(sum(len(a)for a in donorsAR(grp))>0,'unavailable labels')
    for sp in sys.argv[1:]:outlookAR(*sp.split(':'))
~~~~~~

<a id="src-arreset-py"></a>
## arreset.py

[回到本节](README.md)

~~~~~~python
"""Any rebuilding in 6c owes its own last two stages."""
import arbase  # load shared physics at shallow import depth
from arval import *
import va_spawn as va
def newR(n=28,base=None):
    s=va.bodyR(n)
    s=varianceAR(bonkPin(zeroF(safeW(tiltL(s)),7)),7)
    if base is not None:s=chan.inject(s,'a.fresh(240*XS);',f'a.fresh({base}*XS);')
    return n,67,s,gridC()
def smokeR(k='born',base=None):
    n,m,s,p=newR(28,base)
    dt,out=bodyAR(k,p,n,m,s)
    print(k,dt,out.splitlines()[-1],[u for u in out.splitlines()if u.startswith('Goal')],flush=True)
if __name__=='__main__':smokeR()
~~~~~~

<a id="src-arreturns-py"></a>
## arreturns.py

[回到本节](README.md)

~~~~~~python
"""Alternate choices: rebirth, extra cameras, a prior westward foray.
Tests over the geometry and predecessor certificates, not best routes."""
import arbase
from arcert import *
from arheats import *
fq=fn.fq
def oldDoors():
    w=cert('arcade6')['walk']['other']['rows']
    short=[' '.join(a)for a,b,c in w if len(a)<=4 and c is not None]
    need(short==['6a 6b 6c','s0 6b 6c','s0 6a 6b 6c','s0 7zb 6b 6c']and
        all(c is not None or b=='wall'for a,b,c in w if len(a)<=4),'short words')
    # These are indices of actor centres. A solid check never uses an empty
    # part of the current-room observation to infer solidity in another room.
    def solid(x1,x2,y1,y2):
        need(not any(fq.atW(x,y,6) for x in range(x1,x2+1)for y in range(y1,y2+1)),'thick wall')
        return [x1,x2,y1,y2]
    bands=[solid(1032,1051,1195,1395),solid(2005,2019,1259,1311),solid(2109,2147,1312,1378),solid(2325,2339,1371,1415)]
    need(1194+5<1207 and 1396-8>1378 and 1047<=1051 and
         1296-15>1259 and 2108+5<2144 and 2114<2144,'queries')
    r=fq.city
    kinds=['6a','6b','6c','s0','7z','7zb']
    stations={k:r[k]['spawns'] for k in kinds}
    need(stations['6b']==[[2016,-1128],[2320,-1304],[2016,-1312]]and
        stations['6c']==[[2336,-1304]]and not r['6b']['triggers']and not r['6c']['triggers'],'stations')
    cars={k:[[u['x'],-u['y'],u['nodes']]for u in r[k]['entities']if u['type']=='zipMover'] for k in kinds}
    need([cars[k] for k in ('6a','6c','7z')]==[[],[],[]]and sorted(cars['s0'])==
        [[1808,1368,[[1760,-1368]]],[1880,1480,[[1880,-1392]]]],'other motions')
    return dict(first=short,walls=bands,stations=stations,cars=cars)
def earlyReturn():
    # The first dispatch before 127 is short, so all retained articles
    # including right and left WSR can be read from their actual receipt.
    a=supplyAR()
    sub=a[a['t']<=126]
    n=len(sub)
    fields=['x','g','r','l','ra','rb','rc','rd','la','lb','lc','ld']
    box=[[v,int(min(sub[v])),int(max(sub[v]))]for v in fields]
    need(n==214021 and box[:4]==[['x',2012,2018],['g',1128,1210],['r',0,4953],['l',-4679,0]] and
        all(x==y==0 for k,x,y in box[4:]),'dated backtrack')
    # Grant rounded 1,133+41 for every move, twice rounding at a seam, three
    # large H receipts inc. Hyper, one initial and two new ground multipliers.
    span=126-105;dt=R(4473933,2**28)
    speed=(1133+41*span+3*260+3)*R(1201,1000)**3
    xlim=2004+ceil(speed*dt)+5+2
    need(span==21 and 117+8>=125 and 1133*6>=4953 and xlim<=2104,'station radius')
    def check(x,g):
        loc=fq.city['6b']['spawns']
        d=[(x-a)**2+(g+b)**2 for a,b in loc]
        return min(v-d[0]for v in d[1:])
    # Both distance DIFFERENCES are affine and decreasing in g and X.
    margin=check(2104,1210)
    need(margin>0 and 126-105<26,'low rebuild')
    return dict(rows=n,limits=box,X=xlim,speed=list(speed.as_integer_ratio()),margin=margin)
def corridorReturn():
    arms=fq.cc.bill_gate6()['arms']
    before=[]
    for end in range(146,160):
        def top(d,h):return fq.waveZ(h//1000,end-(132+d),5000)[-1]
        y=max(top(d,h)for d,t,h,*_ in arms if 132+d<=end)
        need(y<1291000,'first car cannot take s0')
        before.append([end,y])
    second=max(fq.waveZ(h//1000,14-d+1,5000)[-1]for d,t,h,*_ in arms if d<=15)
    need(second<1304000 and 1190+14*5<1304,'short revisit')
    # After the fresh A or B, grant 1329 at once. Then five more readings
    # with the one rounding and any plate already covered. Springs separately.
    short=max(1329+1+5*5,1337+5*5)
    need(short<1371,'admission C')
    # Warm 6a return: five steps do not suffice. After 10 no east outlet.
    hi=fq.waveZ(1211+32,18,5000)
    allc=[[i,hi[i]+1000+5000*(18-i)]for i in range(19)]
    need(hi[10]<1304000 and max(k for i,k in allc)<1371000 and 1337+6*5<1371,'armed')
    # Late direct 6a entry; any prefunded upward pointer has been cleared.
    late=fq.waveZ(1211,12,5000)
    newcar=max(fq.waveZ(h//1000,18-d+1,5000)[-1]for d,t,h,*_ in arms if d<=19)
    need(late[-1]<1304000 and newcar<1304000 and 1180+5*18<1304,'late doors')
    return dict(s0=before,new=second,sprint=short,trace=hi,armed=allc,late=late,V=newcar)
def reverseAR():
    # A return to the middle is billed as a path prefix, not an extra eight
    # mandatory readings on a single edge irrespective of previous time.
    tickets={'glowA':27,'glowB':27,'glowM':24,'glowV':26,'glowAQ':26,'glowJT':26,
             'wiF':23,'wiN':23,'wiR':23,'wiS':23,'wiB':23,'wiT':23}
    maxes=[]
    for k,extra in tickets.items():
        a,_=shelfAR(k)
        need(max(a['t'])+extra>=183,'closed interval')
        h=[int(max(a[a['t']<=t-extra]['g'],default=0)) for t in range(175,184)]
        need(int(min(a['t']))+extra>=175,'direct minimum')
        maxes.append([k,h])
    rates=[max(row[i]for k,row in maxes)for i in range(9)]
    r=[]
    for t,y in enumerate(rates,175):
        n=183-t
        extend=y+3+5*n
        if n:
            touch=max(1329+3+5*(n-1),1337000//1000+3+ceil(R(4001,1000)*(n-1)))
        else:touch=0
        need(max(extend,touch)<1371,'re-entry '+str((t,y,n,extend,touch)))
        r.append([t,y,n,extend,touch])
    need(1215+10*5<1304 and 1380-1378==2,'old lift')
    return dict(rows=maxes,paid=r,first=184)
def tiersAR():
    # Each record: entry, upstairs, reverse, west, no outgoing camera.
    def tier(n,a=21,w=8):return [n,n+a,n+1,n+w]
    arms={
      'coldA':[165+27+80,232+27+80,165+27+81,192+27+80],
      'coldB':[148+27+80,232+27+80,148+27+81,192+27+80],
      'hotA':[171+26+80,233+26+80,171+26+81,197+23+80],
      'early':[153+24+80,235+24+80,153+24+81,197+23+80],
      'live':[158+23+80,236+23+80,158+23+81,197+23+80],
      'lateHot':[183+1+80,223+(183-147)+80,183+1+81,197+23+80],
      'late':tier(225+80+13),
      'station':tier(175+80+26,29+29,18),
      's0far':tier(160+157+1),
      's0long':tier(146+157+15),
      's0short':tier(146+157+1,6+29),
      'turn6a':tier(106+157+1+22,75-22,35-22),
      'otherStation':tier(127+157+26,29),
      'armed6a':tier(141+157+1+6,40-6),
      'fourth':tier(146+40+4*37,15),
      'fifth':tier(105+40+5*37,15)}
    # New row 75-22 is paid for entry+exit; not a claim that v is 53 by itself.
    need(219-135>=75 and 220-119>=75 and 223-147>=75 and 223-150+3>=75,'resale')
    need(26+22+29>=75 and 26+33+21>=75 and 26+29==55 and 26+8+21>=55,'rebuilding')
    need(1337000+17*4001<1416000 and 1305000+17*4001<1416000,'reset west aperture')
    need(191-135>=35 and 191-119>=35 and 197-150>=35 and 197-147>=35 and
        26+1+8>=35 and 22+26>=35,'turn joint west')
    need(all(all(c>=v for c,v in zip(z,[255,339,256,299])) for z in arms.values()),'envelope')
    need(min(z[0] for k,z in list(arms.items())[6:])>=281,'alternative fees')
    return arms
def returnsAR():
    return dict(doors=oldDoors(),station=earlyReturn(),western=corridorReturn(),low=reverseAR(),cases=tiersAR())
if __name__=='__main__':
    for f0 in [oldDoors,earlyReturn,corridorReturn,reverseAR,tiersAR]:
        d=f0();print(f0.__name__,len(d),d.get('paid',d.get('X','')),flush=True)
~~~~~~

<a id="src-arroom-py"></a>
## arroom.py

[回到本节](README.md)

~~~~~~python
"""Date & activation cohort sensitivity. A row is never a measurable timing."""
import arbase  # load shared physics at shallow import depth
from arlease import *
from aroffer import *
def synthRows(gate,cut):
    segments=[]
    for spec in gate.split('+'):
        k,t=spec.split('@');t=int(t)
        v=next(donorsAR('~'+k))
        need(int(v['t'][0])>t,'shift')
        b=v.copy();b['t']+=t
        b=b[b['t']<=cut]
        if len(b):segments.append(b)
    a=np.concatenate(segments)
    return a[np.argsort(a['t'],kind='stable')]
def ctest(nm,gate,fee=236,tier=0,prev=None,until=147):
    a=synthRows(gate,int(fee)-30)
    f=a['t'][0]
    if prev:
        need(read(TA/(prev+'.bars'))['first']==f,'phase')
    n,m,s,b,h=shipAR('tmp/'+str(fee)+'/'+str(until)+'/'+str(tier),a)
    z=qm.trialsH(nm,n,m,s,lens=nm.endswith('b'),hist=nm.endswith('h'),prior=TA/(prev+'.bin') if prev else None,
        timeout=542,folder=TA,footprint=b,extra=h)
    goals=[int(v.split()[1])+int(f)for v in z.splitlines()if v.startswith('Goal')]
    print(nm,int(f),len(a),len(goals),goals[:1],flush=True)
    (TA/(nm+'.bars')).write_text(json.dumps(dict(first=int(f),g=gate,count=len(a),time=goals)))
if __name__=='__main__':
    for i in sys.argv[1:]:ctest(*i.split(':'))
~~~~~~

<a id="src-arscope-py"></a>
## arscope.py

[回到本节](README.md)

~~~~~~python
"""First diagnostic at the eastern wall. No sample in the donor model."""
import arbase  # load shared physics at shallow import depth
from artrace import *
def earlyAR(z,m=0):
    parts=''
    if m&1:parts+='''
    if(day<=37&&x>=44&&x<=140&&y>=185){
        key|=K(bool(a.attack))<<48;
        flags|=1+4+8+4096;
        if(a.u>0||channel>=800){
            key|=K(max(a.half,a.jump))<<49;
            if(channel>=820)flags|=32;
        }
    }'''
    if m&2:parts+='''
    if((x>=105&&y>=120&&y<=182&&day>=27)){
        flags|=1+2+8+32+128+256;
        if(a.u>0){flags|=16;key|=K(a.high)<<49;}
    }'''
    if m&4:parts+='''
    if(x>=192&&y<=152){
        flags|=1+2+8+32+128+256;
        if(a.u>0){flags|=16;key|=K(a.jump)<<49;}
    }'''
    if m&8:parts+='''
    if(x>=90&&x<=159&&(a.u>0||a.leg)&&y>=168&&y<=195)flags|=1+2+4+8+16+4096;
'''
    return chan.inject(z,'    if((flags&1)||ph==1)',parts+'\n    if((flags&1)||ph==1)')if parts else z
def scopeAR(bounds,real=False):
    r,t,h,x,m,st,eta=map(int,bounds.split('.'))
    s=earlyAR(rawAR(t,r),st)
    s=targetAR(s,h,x,404)
    if eta:
        if eta&1:s=s.replace('+5*days+7','+4*days+10')
        if eta&2:
            s=chan.inject(s,'    census(0,x);',r'''    if(days<=18&&x<IT){
        int ur=max({325*XS,int(a.r),int(a.wr[0])});
        int k=days<=12?148:179;
        if(ur<HI&&(IT-x-6*days)*72000LL>1LL*k*days*(2*ur+246*(days+1)))return;
    }
    census(0,x);'''.replace('IT',str(x)))
    return t,m,s
if __name__=='__main__':
    for k in sys.argv[1:]:
        name,z=k.split(':')
        t,m,s=scopeAR(z)
        trailAR(name,s,t,m)
~~~~~~

<a id="src-arspent-py"></a>
## arspent.py

[回到本节](README.md)

~~~~~~python
"""Debit the wall-kick the instant it is followed by an eastbound H credit.
The ten-read attack has to be over before repeating the old jump is useful."""
import arbase
from arlease import *
def spentAR(era,tail,opts='',n=None):
    k,t,x,v=settingAR(era)
    need(k.startswith('Y') and v==0,'live thermal')
    if n is None:n=206-t
    n,m,s,g=transferAR(era,n,1799,67,opts,None,135)
    a='a.high=14;a.kick=14;'
    b='a.high='+str(tail)+';a.kick='+str(tail)+';'
    return n,m,chan.inject(s,a,b),g
def priceSpent(tag,era='paid',tail='3',opts='',last='206'):
    n,m,s,g=spentAR(era,int(tail),opts,int(last)-settingAR(era)[1])
    dt,out=bodyAR(tag,g,n,m,s,None,False,512)
    a=next(donorsAR('~'+tag))
    print(tag,dt,len(a),int(a['t'].min()),[(z,int(p['t'].min()))for z in [1304,1325,1345]for p in [a[(a['g']>=z)&(a['r']>500*6)]]if len(p)],flush=True)
if __name__=='__main__':
    for a in sys.argv[1:]:priceSpent(*a.split(':'))
~~~~~~

<a id="src-arstart-py"></a>
## arstart.py

[回到本节](README.md)

~~~~~~python
"""Begin with existing K and identify a leverage point before solving
an entire horizon several times. Only measured propagation costs here."""
import arbase
from arbase import *
def tightAR(s,r=0):
    c=chan.inject
    s=safeW(tiltL(zeroF(s,15)))
    if r&1:s=bonkPin(s)
    if r&2:s=c(s,'''        a.leg=1;
        if(a.u<0&&!graceNow)a.tall();''',r'''        if(!graceNow&&a.i1){
            Sky b=a;b.tall();
            firstTab.put(address(x,f,q,b,1),b,parent);
            if(a.u<0)return;
            a.d=0;
        }
        a.leg=1;''')
    if r&4:
        s=c(s,'        a.fresh(HI);a.grace=5;', '        a.fresh(HI);a.grace=5;a.ground=32;')
        # The low bit is needed at phase one only; the remaining bits
        # are the maxFall upper age, never a movement clock.

        s=s.replace('a.ground=32;','STARTMAX;')
        s=re.sub(r'\b([abv])\.ground\b',r'(\1.ground&1)',s)
        s=s.replace('STARTMAX;','a.ground=32;')
        s=c(s,'(a.ground&1)=0;', 'a.ground&=254;')
        s=c(s,'(a.ground&1)=1;', 'a.ground|=1;')
        s=c(s,'void bank(int x,int y,int q,Sky b){',r'''void bank(int x,int y,int q,Sky b){
    int f=int(b.ground)>>1;
    if(q!=N)f=0;
    else if(b.d>=160*YS)f=min(16,f+1);
    else f=max(0,f-1);
    b.ground=f<<1;''')
        s=c(s,'        b.d=min(240*YS,int(p.d)+901);',r'''        int target=160*YS+300*(p.ground>>1)+1;
        b.d=min({240*YS,int(p.d)+901,max(int(p.d)-899,target)});''')
    if r&8:
        # Preserve grace exactly in every phase; all six offers initially.
        # Optional cast/blow timing, no spurious injection when grace > 0.
        s=c(s,'        a.fresh(HI);a.grace=5;', '        a.fresh(HI);a.grace=g0;')
        s=c(s,'for(int x=44;x<=92;x++)for(int y=125;y<=129;y++){','for(int x=44;x<=92;x++)for(int y=125;y<=129;y++)for(int g0=0;g0<=5;g0++){')
        hit='if(a.ground&&(q==F||q==R))break;'if not r&4 else 'if((a.ground&1)&&(q==F||q==R))break;'
        s=c(s,hit,'')
        s=gracePin(s)
    if r&16:
        s=between(s,'        a.clk=0;a.vy(0);','            b.u=0;b.d=170*YS;b.mark=1;',r'''        for(int age=1;age<=10;age++){
            auto b=a;b.clk=age;
''')
        s=between(s,'            b.vy(240*YS);src->put','        }\n    }\n}\n#ifndef PROFILE','')
    if r&32:
        # No new spike on the 5th- or 6th-column correction.
        s=c(s,'    if(x>=157&&x<=179&&y>=99&&y<=(a.leg?122:117))a.charged=1;',r'''    if(x>=157&&x<=179&&y>=99&&y<=(a.leg?122:117))a.charged=1;
    if(x>=133&&x<=142&&y>=89&&y<=(a.leg?98:93)){
        if(q==F||a.r<=0)return;
        a.l=min<int>(a.l,0);
    }''')
    return s
def arDates(s,short=56,t=1100):
    s=between(s,'    if(x>=99)census(0,x);','    trans[2]++;',r'''    int z=1248-y;
    if(x>=99)census(0,x);
    if(x>=99)census(1,z);
    if(x>=99&&a.charged)census(2,z);
    if(x>=99&&a.charged&&a.clk==12)census(3,z);
    if(x>=157&&x<=179&&z>=1126)census(4,1);
    if(x>=99&&a.u>0)census(5,z);
    if(x>=132&&a.u>0)census(6,z);
    if(x>=108&&a.u>=0)census(7,x);
    if(x>=108)census(8,a.r);
    if(x>=132&&z>=1096)census(9,a.r);
    if(x>=132&&z>=AWARD)return;
'''.replace('AWARD',str(t)))
    return chan.inject(s,'for(day=1;day<=stopAt;day++){',f'for(day=1;day<={short};day++)'+'{')
def forecastAR(k,s,days=62,span=1115,m=64,extra=()):
    p=arDates(s,days,span)
    dest=TA/(k+'.stamp')
    need(not dest.exists(),'distinct')
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=TA)as tmp:
        d=Path(tmp);a=d/'g';a.write_bytes(groundAR().encode())
        try:
            exe=chan.hall.compile(d,p)
            out=wsl('/usr/bin/prlimit','--as=11234567890','--',exe,a,'178',str(m),'0','-','-',*extra,timeout=450)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            z=TA/f'{k}-{time.time_ns()}.fail';z.write_text(str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(z.name,str(ex.stderr)[:204],str(ex.stdout)[-155:],flush=True)
            raise
    dest.write_bytes(out.encode())
    v=[list(map(int,t.split()))for t in out.splitlines()if t and t[0].isdigit()]
    def first(i,n):return next((r[0]for r in v if r[5+i]>=n),0)
    print(k,round(time.monotonic()-start,1),sum(v[-1][15:18])//1000, max(max(r[1:5])for r in v),
      [first(i,n)for i,n in ((0,99),(0,124),(5,1058),(6,1075),(6,1091),(6,1100),(4,1),(6,1115))],flush=True)
if __name__=='__main__':
    for a in sys.argv[1:]:
        k,r,d,v,m=a.split(':');r=int(r)
        s=oldS()if r<0 else tightAR(oldS(),r)
        forecastAR(k,s,int(d),int(v),int(m))
~~~~~~

<a id="src-arstock-py"></a>
## arstock.py

[回到本节](README.md)

~~~~~~python
"""Export scalar shipments with terminal disabled except at X=2325+.
The scout records first arrival and velocity by date and band (not a verdict)."""
import arbase  # load shared physics at shallow import depth
from arprice import *
def titleAR(k,t):
    if k in ('A','B'):return (135,119)[k=='B']
    if k=='VA'or k.startswith('AQ'):return 150
    return qm.u.timedU(k,221,67)[0]
def formulaU(k,t,opts='',law=7,m=67,fee=None,refine=0):
    s=corridorAR(k,t,opts,law)
    T=titleAR(k,t) if fee is None else fee
    return t,m,qm.facetQ(s,T,refine),qm.cc.sillmap()
def ucostAR(nm,k,t,opts='',law=7,m=67,T=None):
    t,m,s,g=formulaU(k,int(t),opts,int(law),int(m),None if T is None else int(T))
    dt,z=bodyAR(nm,g,t,m,s,None,False)
    priceU(nm);print(nm,dt,z.splitlines()[-2],max(int(u.split()[4])for u in z.splitlines()if u[0].isdigit()),flush=True)
def priceU(nm):
    a=np.frombuffer((TA/(nm+'.arm')).read_bytes(),dtype=dtype)
    q=[0,300,420,600,800,1000]
    print(nm,'range',len(a),int(a['t'][0]),int(a['t'][-1]),'first dates for 0,300,420,600,800,1000',flush=True)
    for g in [1304,1340,1360]:
        v=a[a['g']>=g]
        print(g,[int(min(u['t'])) if len(u) else None for u in (v[v['r']>=l*6] for l in q)],'vmax',max(v['r'],default=0)//6,flush=True)
if __name__=='__main__':
    for spec in sys.argv[1:]:ucostAR(*spec.split(':'))
~~~~~~

<a id="src-artrace-py"></a>
## artrace.py

[回到本节](README.md)

~~~~~~python
"""Illustrate one arbitrary ancestry of a threat at a pre-committed cut.
Neither packet extremes nor the representative ancestry are individual game states."""
import arbase  # load shared physics at shallow import depth
from arstart import *
def rawAR(t,l):
    s=qpurse.bounceK(qpurse.slopeV(qpurse.doorSource('stem',t,[])))
    return tightAR(s,l)if l!=-1 else s
def targetAR(src,h,lo=132,hi=264,extra='true'):
    s=src
    part=fr'''    if(x>={lo}&&x<={hi}&&y<={1248-h}&&({extra})){{
        early(x,y,q,a);return;
    }}
    int days=stopAt-day;
    if(y>{1248-h}+5*days+7)return;
    if(x<99&&(190-{1248-h}>5*days+7))return;
    if(x<99&&y<190&&(190-y+190-{1248-h}>5*days+12))return;
    census(0,x); census(1,1248-y);
    if(x>=99)census(2,1248-y);
    if(x>=132)census(3,1248-y);
    if(x>=95&&x<109)census(4,a.r);
    if(!permitted(x,y,q,a))return;
'''
    return between(s,'    int n=stopAt-day;', '    trans[2]++;',part)
def trailAR(k,src,t,m=64):
    s=between(src,'void record(){','constexpr char entryType=',r'''struct Track{uint32_t prev,pose;int16_t vel[6];uint8_t clk,jump,ff,gr;};
vector<vector<Track>> trace;
void record(){
    vector<Track> v;v.reserve(src->z.size());
    for(auto &z:src->z){
        auto a=z.a;
        v.push_back({z.prev,uint32_t(z.id),{a.r,a.d,a.l,a.u,a.wr[0],a.wl[0]},a.clk,
            uint8_t(a.high?16+a.high:a.half?32+a.half:a.jump),uint8_t(a.ground/2),a.grace});
    }
    trace.push_back(move(v));
}
void goal(){
    cout<<"Goal "<<day<<" ";print(finalKey,finalA);cout<<endl;
    unsigned i=victory;
    for(int k=day-1;k>=0;k--){
        auto z=trace.at(k).at(i);auto a=z.pose;auto l=z.vel;
        cout<<"T "<<k<<" "<<X(a)<<" "<<1248-Y(a)<<" "<<phase(a)<<" "<<(a>>21&1)
            <<" "<<int(z.clk)<<" "<<int(z.jump)<<" "<<-l[2]/6<<" "<<l[0]/6<<" "<<-l[1]/60<<" "<<l[3]/60
            <<" "<<int(z.ff)<<" "<<int(z.gr)<<endl;
        i=z.prev;
    }
}
''')
    f=TA/f'{k}.trace';need(not f.exists(),'prior')
    with tempfile.TemporaryDirectory(dir=TA)as temp:
        d=Path(temp);g=d/'g';g.write_bytes(groundAR().encode())
        exe=chan.hall.compile(d,s)
        try:a=wsl('/usr/bin/prlimit','--as=11111111111','--',exe,g,str(t),str(m),'1','-','-',timeout=412)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            (TA/f'{k}-{time.time_ns()}.fail').write_text(str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print(str(err.stderr)[:100],str(err.stdout)[-105:]);raise
    f.write_bytes(a.encode())
    print(k,len(a),[l for l in a.splitlines()if l.startswith('Goal')][:1]or a.splitlines()[-1:],flush=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        k,*u=arg.split(':');r,t,h,m,style=map(int,u)
        s=targetAR(rawAR(t,r),h,extra=['true','a.charged','a.charged&&a.clk==12','a.r>=1400'][style])
        trailAR(k,s,t,m)
~~~~~~

<a id="src-arupper-py"></a>
## arupper.py

[回到本节](README.md)

~~~~~~python
"""At the last A/B throat. Test substate restrictions separately from
earlier arrival times. The exploratory switches are not justified by default."""
from arbase import *
import qmarket as qm
import qfinance
wu=qm.u
def sourceU(k,t,law=0):
    if k in ('A','B'):s=wu.spot6b(t,67,1+int(k=='B')).source
    elif k=='VA':s=wu.hot_set(0,t,67).source
    elif k.startswith('AQ'):s=wu.cover6(t,67,1,int(k[2:]),235,235,0,10).source
    else:
        r,_=wu.timedU(k,222,67)
        s=wu.timedU(k,r+t+22,67)[1].source
    c=chan.inject
    if law&1:s=qm.bounceK(qm.slopeV(s,4))
    if law&2:s=w10(s,7)
    if law&4:s=slidePin(bonkPin(s))
    if law&8:
        s=c(s,'    if(!permitted(x,y,q,a))return;',r'''    if(!permitted(x,y,q,a))return;''')
        s=earlyKeyU(s,law)
    if law&16:
        # Option under study: zero initial grace.
        s=s.replace('a.grace=5;','a.grace=0;')
        s=c(s,'a.ground=1;a.grace=0;', 'a.ground=1;a.grace=5;')
        s=s.replace('if(a.ground&&(q==F||q==R))break;','')
        s=gracePin(s)
    if law&32:s=s.replace('a.attack=a.extra=a.i2=18;', 'a.attack=0;a.extra=a.i2=18;')
    if law&64:s=s.replace('a.jump=a.half=11;a.high=14;', 'a.jump=a.half=0;a.high=0;')
    if law&128:
        s=s.replace('for(int c:{0,1}){','for(int c:{0}){')
    return s
def earlyKeyU(s,law):
    return chan.inject(s,'    if((flags&1)||ph==1)',r'''    if(day<=20){
        flags|=4+8+16+32+128+256+4096;
        key|=K(a.jump/4)<<50;
        key|=K(a.ay/1810)<<58;
    }
    if((flags&1)||ph==1)''')
def testU(k,b,t,law=7):
    s=sourceU(b,t,law)
    f=TA/(k+'.upper');need(not f.exists(),'prior')
    s=chan.inject(s,'    if(!permitted(x,y,q,a))return;',r'''    census(0,x);census(1,1408-y);
    if(x>=117)census(2,x);
    if(x>=173)census(3,1408-y);
    if(x>=117)census(4,a.r);
    if(!permitted(x,y,q,a))return;''')
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=TA)as path:
        d=Path(path);a=d/'map';a.write_bytes(qm.cc.sillmap().encode())
        try:
            exe=chan.hall.compile(d,s)
            u=wsl('/usr/bin/prlimit','--as=6777777777','--',exe,a,str(t),'67','0','-','-',timeout=251)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            log=TA/f'upper-{k}-{time.time_ns()}.log'
            log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(log.name,str(ex.stderr)[:127],str(ex.stdout)[-127:],flush=True);raise
    f.write_bytes(u.encode())
    r=[x.split()for x in u.splitlines()if x[0].isdigit()]
    print(k,round(time.monotonic()-start,1),len(r),max(max(map(int,u[1:5]))for u in r),u.splitlines()[-1][:82],flush=True)
if __name__=='__main__':
    for z in sys.argv[1:]:
        a,b,t,l=z.split(':');testU(a,b,int(t),int(l))
~~~~~~

<a id="src-arval-py"></a>
## arval.py

[回到本节](README.md)

~~~~~~python
"""One-family obligations. A proposal network may come from any sound or
unsound estimator. Scalar clearance is always recomputed separately."""
import arbase  # load shared physics at shallow import depth
from arstock import *
import qport
def westAR(first,cut,until=0):
    end=cut-9;m=67
    s=qm.sendQ(first,end,m,int(bool(until)))
    s=qm.taperQ(qm.fenceQ(s),first,until)
    s=qport.acrossQ(s,5,2)
    # 15 from the existing western buyer. 3,4,8 are separate classes.
    s=fh.sharpenF(s,15)
    s=zeroF(bonkPin(s),7)
    return cut-first-1,m,s,gridC()
def incisionAR(s,i):
    # Finer rounding *keys*. These do not change any endpoints.
    if i==0:return s
    need(0<i<=7,'precision')
    code='''    int rr=max(int(a.r),int(a.wr[0]));
    if(rr>=823||a.wl[0]>820||a.l>=920){
        key|=K(bool(a.attack))<<48;
        key|=K(min(31,max(0,rr-795)/119+1))<<42;
        if(STAGE>=2)key|=K(a.jump||a.half)<<37;
        if(STAGE>=3)key|=K(min(int(a.clk),11))<<38;
    }
    if(STAGE>=4){
        key|=K(bool(a.i1)+bool(a.leg)*2)<<55;
        key|=K(a.jump)<<49;
        key|=K(a.half>0)<<53;
    }
    if(STAGE>=5)key|=K(a.ay/900)<<34;
    if(STAGE>=6)key|=K(a.u>0&&a.d>=0)<<47;
    if(STAGE>=7)key|=K(bool(a.wr[2]))<<54;
'''.replace('STAGE',str(i))
    return chan.inject(s,'    if(day<=6)key',code+'    if(day<=6)key')
def shipAR(spec,rows=None):
    g,c,u,*v=spec.split('/');u=int(u);c=int(c)
    i=int(v[0])if v else 0
    west=i<0
    nboost=i>=10
    if nboost:i-=10
    a=invAR(g,c-(9 if west else 30))if rows is None else rows
    first=int(a['t'][0])
    if west:n,m,s,p=westAR(first,c,u)
    else:
        n,m,s,p=costAR(first,c,u,2023)
        if u==147:
            s=qprice.salaryQ(qprice.effectQ(s,first,u,1),360,1)
            if nboost:s=chan.inject(s,'(n==185*YS?0:min(235*YS-n,lease(12)))','0')
        s=incisionAR(s,i)
    b=a.tobytes()
    def ext(d):(d/'grid.arm').write_bytes(b)
    return n,m,s,p,ext
def triAR(words):
    k,spec,*prev=words.split(':')
    n,m,s,p,e0=shipAR(spec)
    prior=TA/(prev[0]+'.bin') if prev else None
    u=qm.trialsH(k,n,m,s,folder=TA,extra=e0,hist=k.endswith('h'),lens=k.endswith('b'),footprint=p,prior=prior,timeout=585)
    z=[v[5:25]for v in u.splitlines()if v.startswith('Goal ')]
    print(k,len(z),z[:2],u.splitlines()[-1][:55],flush=True)
if __name__=='__main__':
    for v in sys.argv[1:]:triAR(v)
~~~~~~

<a id="src-arvars-py"></a>
## arvars.py

[回到本节](README.md)

~~~~~~python
"""Which extra facts matter at a last entry?  An intervention is NOT a theorem.
Each knob can be saturated and returned independently. Neither matched ancestry
nor hitting the output cross-section implies an actual successful route."""
import arbase  # load shared physics at shallow import depth
from arupper import *
import artrace as tr
def varianceAR(s,mask):
    a=''
    if mask&1:
        a+='    if(ph)key|=K(a.d<0?1+(a.d<-3605)+(a.d<-6750):0)<<57;\n'
    if mask&2:
        a+='    if(!ph)key|=K(a.d<0?1+(a.d<-3605)+(a.d<-6750):0)<<57;\n'
    if mask&4:
        a+='    if(ph==2)key|=K(bool(a.ground))<<29;\n'
    if mask&8:
        a+='    if(ph==2||(!ph&&x>=75))key|=K(int(a.jump>0)+2*int(a.half>0))<<49;\n'
    if mask&16:
        a+='    if(day<=38)key|=K(min(31,max(0,int(a.r)-1080)/77))<<42;\n'
    if mask&32:
        a+='    if(day<=38)key|=K(bool(a.attack)||a.high)<<48;\n'
    return chan.inject(s,'    if(day<=6)key',a+'    if(day<=6)key')
def corridorAR(k,t,opts,law=7):
    s=sourceU(k,t,law&255)
    if law>=256:s=varianceAR(s,law>>8)
    p=s.index('void launch(){')
    r=s.index('#ifndef PROFILE',p)
    z=s[p:r]
    v=re.sub(r'src->put\(address\(x,y,(\w),(\w),0\),\w,0\);',r'offer(x,y,\1,\2);',z)
    need(z!=v and 'src->put(' not in v,'input form')
    tags=opts.split('.')if opts else []
    lim=30000;inside='';exact=False
    for op in tags:
        if op=='g':inside+='a.grace=0;\n';exact=True
        elif op=='c':inside+='if(a.charged&&dash(q))return;\n'
        elif op=='z':inside+='if(a.charged){a.attack=a.extra=a.i2=0;}\n'
        elif op=='h':inside+='if(q==F||q==S||q==D)return;\n'
        elif op=='m':inside+='if(dash(q)&&q!=U&&q!=B)return;\n'
        elif op=='a':inside+='if(q==N||q==C)a.grace=0;\n'
        elif op=='k':inside+='if(q==N||q==C)a.d=0;\n'
        elif op=='w':inside+='for(int i=0;i<4;i++)a.wl[i]=a.wr[i]=0;\n'
        elif op=='l':inside+='a.jump=a.high=a.half=a.kick=0;\n'
        elif op=='f':inside+='a.attack=a.extra=a.i2=0;\n'
        elif op=='r':inside+='if(q==R)return;\n'
        elif op=='d':inside+='if(a.charged)return;\n'
        elif op=='o':inside+='if(!a.charged)return;\n'
        elif op=='b':inside+='if(q==B){a.u=10183;a.d=-10182;}\n'
        elif op=='n':inside+='if(q!=N&&q!=C)return;\n'
        elif op=='p':inside+='if(!dash(q))return;\n'
        elif op=='v':inside+='if(q!=U)return;\n'
        elif op[0]=='x':lim=6*int(op[1:]);need(lim<=30000,'cap')
        elif op[0]=='y':inside+='if(1408-y>'+str(int(op[1:]))+')return;\n'
        elif op[0]=='j':inside+='if(1408-y<'+str(int(op[1:]))+')return;\n'
        else:raise ValueError(op)
    add=r'''void offer(int x,int y,int q,Sky a){
    TERMS
    a.l=cl(a.l,CAP);a.r=cl(a.r,CAP);
    for(int i=0;i<4;i++){
        a.wl[i]=cl(a.wl[i],CAP);a.wr[i]=cl(a.wr[i],CAP);
    }
    src->put(address(x,y,q,a,0),a,0);
}
'''.replace('TERMS',inside).replace('CAP',str(lim))
    s=s[:p]+add+v+s[r:]
    if exact:
        s=s.replace('if(a.ground&&(q==F||q==R))break;','')
        s=gracePin(s)
    return s
def trialscope(tag,k,opts,m=67,law=7):
    from types import FunctionType
    z=FunctionType(tr.trailAR.__code__,dict(tr.trailAR.__globals__,groundAR=qm.cc.sillmap),tr.trailAR.__name__)
    z(tag,corridorAR(k,45,opts,int(law)),45,int(m))
if __name__=='__main__':
    for item in sys.argv[1:]:trialscope(*item.split(':'))
~~~~~~

<a id="src-arwarm-py"></a>
## arwarm.py

[回到本节](README.md)

~~~~~~python
"""B-slot interventions. Compare incremental pressure on the same successor, for
active nonpointer lifts and for old ClimbHop movement separately."""
import arbase  # load shared physics at shallow import depth
from arval import *
def payloadAR(s,cap,cnt,allow=1):
    # Charged vertical possibilities are handled by other wages.
    s=chan.inject(s,'int hot=240*YS;',f'int hot={cap}*YS;')
    s=chan.inject(s,'a.u=241*YS;',f'a.u={cap}*YS;')
    return chan.inject(s,'a.high=14;a.kick=14;',f'a.high={allow*14};a.kick={cnt};')
def settingAR(era):
    return {
        # base scheme, activation T, input limit, variant.
        'light':('M2',136,'',1),
        'heavy':('M2',136,'x350',0),
        'medium':('M2',136,'x800',0),
        'solid':('D6',140,'y1247',0),
        'charge':('Y8800',140,'y1247.x350',0),
        'paid':('Y8800',140,'y1247',0),
        'near':('Y8800',140,'x350',0),
        'far':('Y9800',143,'x350',0),
        'broad':('Y8800',140,'x650',0),
        'firm':('Y9800',143,'x650',0),
        'top':('F10650',145,'y1268.x350',2),
        'air':('F10650',145,'y1268.x650',2),
        'left':('D6',140,'y1247',3),
        'later':('Y8800',140,'y1247.x350',3),
        'steady':('D6',140,'y1247',4),
        'still':('Y8800',140,'y1247.x350',4),
        'relaxed':('Y8800',140,'y1247',4),
        'port':('Y8800',140,'x350',4),
        'step':('Y9800',143,'x350',4),
        'brace':('D7',143,'y1247',0),
        'neutral':('M2',136,'',0),
        'tender':('Y8800',140,'x350',0),
        'fling':('Y9800',143,'x350',0),
        'rail0':('F10350',145,'',0),
        'rail1':('F11350',147,'',0),
        'latch0':('D6',140,'',4),
        'latch1':('D7',143,'',4),
        'latch2':('D7',143,'',0),
        'flat':('D7',143,'',5),
        'base':('D6',140,'',5),
        'soar':('D7',143,'y1258',0),
        'chill':('D7',143,'y1260',4),
        'attic':('D6',140,'y1250',0),
        'lift0':('Y85000',140,'y1247',0)
    }[era]
def warmAR(era,n,law=1799,m=67,options='',fee=None):
    k,base,opts,version=settingAR(era)
    if version in (4,5):
        # Remove a permission only in a cohort where no new hot launch remains.
        # Apply to source before sealing the receiver.
        s=corridorAR(k,n,'.'.join(u for u in [opts,options] if u),law)
        s=s.replace('day<=4?heat:0;','day<=0?heat:0;').replace('day<=4+extra?heat:0;','day<=0+extra?heat:0;')
        s=s.replace('int ext=1?lease(n==160*YS?15:12):0;','int ext=0;')
        s=s.replace('int ext=day+count<=4+(n==160*YS?15:12)?lease(n==160*YS?15:12):0;','int ext=0;')
    else:s=corridorAR(k,n,'.'.join(u for u in [opts,options] if u),law)
    if version==1:s=payloadAR(s,185,10)
    if version==2:s=chan.inject(s,'for(int x=100;x<=170;x++)','for(int x=100;x<=134;x++)')
    if version==3:
        # expiry arms under consideration (not a proof of their applicability)
        s=chan.inject(s,'int hot=235*YS;','int hot=235*YS;')if k=='D6' else s
        s=chan.inject(s,'day<=4?heat:0;', 'day<=2?heat:0;')
        s=chan.inject(s,'day<=4+extra?heat:0;','day<=2+extra?heat:0;')
    if version==5:
        s=chan.inject(s,'a.u=235*YS;a.d=240*YS;', 'a.u=185*YS;a.d=240*YS;')
        s=chan.inject(s,'int hot=235*YS;', 'int hot=185*YS;')
    return n,m,qm.facetQ(s,base if fee is None else fee),gridU()
def gridU():return qm.cc.sillmap()
def assessAR(nm,era,stop=172,law=1799,m=67,options=''):
    n=int(stop)-settingAR(era)[1]
    n,m,s,b=warmAR(era,n,int(law),int(m),options)
    dt,u=bodyAR(nm,b,n,m,s,None,False)
    priceU(nm)
    print(nm,dt,u.splitlines()[-2],max(int(v.split()[4])for v in u.splitlines()if v[0].isdigit()),flush=True)
if __name__=='__main__':
    for k in sys.argv[1:]:assessAR(*k.split(':'))
~~~~~~

<a id="src-arwidth-py"></a>
## arwidth.py

[回到本节](README.md)

~~~~~~python
"""Proposal suffix, to measure the narrow part instead of silently dropping
edges which need more than 24 bits. No proof checker reads the saved tank."""
import arbase  # load shared physics at shallow import depth
from arcoin import *
def adaptAR(s,left):
    c=chan.inject
    s=bound10(s,False)
    s=between(s,'struct Lists{','struct Arcs{',r'''struct Lists{
    vector<unsigned> v;
    void push_back(unsigned k){v.push_back(k);}
    unsigned get(size_t j)const{return v.at(j);}
};
''')
    s=c(s,'(link.v.size()-last)/3;','(link.v.size()-last);')
    s=c(s,'get(j+u*3);','get(j+u);')
    s=c(s,'j+=3*n;','j+=n;')
    s=c(s,'for(int t=stopAt;t>0;t--){',f'for(int t=stopAt;t>{left};t--)'+'{')
    if left:
        s=c(s,'for(int t=1;t<=stopAt;t++){\n        auto&v=kept[t];',f'for(int t={left};t<=stopAt;t++)'+'{\n        auto&v=kept[t];')
    return s
def proceedAR():
    import struct
    u=TA/'reuse96'
    with u.open('rb')as a:need(struct.unpack('<II',a.read(8))==(96,15503276) and u.stat().st_size==992209672,'cutpoint')
    print('oracle cutpoint',sh(u),flush=True)
    return gpAR('wide','123.23.64.1.0',init=96,first=u,pre=lambda z:adaptAR(z,96),splits=[102,105,110,116],cap=530)
if __name__=='__main__':
    if len(sys.argv)==1:proceedAR()
    else:gpAR('minicheck',sys.argv[1],pre=lambda z:adaptAR(z,0))
~~~~~~

<a id="src-ledger-lean"></a>
## Ledger.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
namespace Arbor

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

-- An exact merit class is unnecessary. For a finite heat lease it suffices
-- that a covered *thermally live* option cannot be absorbed into a cold one.
def Hot (d n r limit : Nat) := 0 < n ∧ d+n ≤ r+limit
theorem retain {d n m r k : Nat} (h : Hot d n r k) (g : Hot d m r k) :
    Hot d (max n m) r k ∧ n ≤ max n m := by
  unfold Hot at *
  omega
theorem continuation {d n r k : Nat} (h : Hot d n r k) (p : 1 < n) :
    Hot (d+1) (n-1) r k := by
  unfold Hot at *
  omega
theorem retainedUse {d n r k : Nat} (h : Hot d n r k) :
    (d+1)+n ≤ r+(k+1) := by
  unfold Hot at h
  omega

-- Differential model. The plate's paid alignment is not available on a
-- history that has made no new request yet.
def perk (m b y : Nat) : Nat := if m ≤ y then min 1289000 (y+b) else 0
def drift (y : Nat) : Nat := max y (perk 1269000 1000 y)
def align (y : Nat) : Nat := max (drift y) (perk 1282000 7000 y)
theorem perkMono (m b x y : Nat) (h : x ≤ y) : perk m b x ≤ perk m b y := by
  unfold perk
  split <;> split <;> omega
theorem driftMono {x y : Nat} (h : x ≤ y) : drift x ≤ drift y := by
  have := perkMono 1269000 1000 x y h
  unfold drift
  omega
theorem alignMono {x y : Nat} (h : x ≤ y) : align x ≤ align y := by
  have d := driftMono h
  have := perkMono 1282000 7000 x y h
  unfold align
  omega

-- A row carries the upper potential with no request and with ≥1 request.
-- The rate in row i is an upper bound for an ordinary reading to i+1.
abbrev Row := Nat × Nat × Nat
def rise (p q : Row) : Bool :=
  decide (drift p.1 + p.2.2 ≤ q.1 ∧ align p.1 ≤ q.2.1 ∧
          align p.2.1 + p.2.2 ≤ q.2.1)
def sent (v : List Row) : Bool :=
  (List.range (v.length-1)).all fun j =>
    rise (v.getD j (0,0,0)) (v.getD (j+1) (0,0,0))
def cap (v : List Row) (j : Nat) (buy : Bool) : Nat :=
  let p := v.getD j (0,0,0)
  if buy then p.2.1 else p.1
def rate (v : List Row) (j : Nat) := (v.getD j (0,0,0)).2.2
inductive Paid (v : List Row) : Nat → Bool → Nat → Prop where
  | start {x} : x ≤ cap v 0 false → Paid v 0 false x
  | plain {i x y} : Paid v i false x → y ≤ drift x + rate v i → Paid v (i+1) false y
  | request {i x y} : Paid v i false x → y ≤ align x → Paid v (i+1) true y
  | again {i x y} : Paid v i true x → y ≤ align x + rate v i → Paid v (i+1) true y
theorem riseBound {v : List Row} (h : sent v = true) (i : Nat) (b : i+1<v.length) :
    drift (cap v i false) + rate v i ≤ cap v (i+1) false ∧
    align (cap v i false) ≤ cap v (i+1) true ∧
    align (cap v i true) + rate v i ≤ cap v (i+1) true := by
  unfold sent at h
  have q := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  exact of_decide_eq_true q
theorem paidHeight {v : List Row} {j y : Nat} {u : Bool} (h : sent v = true)
    (p : Paid v j u y) (f : j<v.length) : y ≤ cap v j u := by
  induction p with
  | start z => exact z
  | @plain i x y _ b ih =>
    have a := driftMono (ih (by omega))
    have e := (riseBound h i f).1
    omega
  | @request i x y _ b ih =>
    have a := alignMono (ih (by omega))
    have e := (riseBound h i f).2.1
    omega
  | @again i x y _ b ih =>
    have a := alignMono (ih (by omega))
    have e := (riseBound h i f).2.2
    omega

def books : List (List Row) := [[(1182000, 0, 4002), (1186002, 1182000, 4002), (1190004, 1186002, 4002), (1194006, 1190004, 4002), (1198008, 1194006, 4002), (1202010, 1198008, 4002), (1206012, 1202010, 4002), (1210014, 1206012, 4002), (1214016, 1210014, 4002), (1218018, 1214016, 4002), (1222020, 1218018, 4002), (1226022, 1222020, 4002), (1230024, 1226022, 4002), (1234026, 1230024, 4002), (1238028, 1234026, 4002), (1242030, 1238028, 4002), (1246032, 1242030, 4002), (1250034, 1246032, 4002), (1254036, 1250034, 4002), (1258038, 1254036, 4002), (1262040, 1258038, 4002), (1266042, 1262040, 4002), (1270044, 1266042, 4002), (1275046, 1271044, 4002), (1280048, 1276046, 4002), (1285050, 1281048, 4002), (1290052, 1289000, 4002), (1294054, 1293002, 4001), (1298055, 1297003, 4001), (1302056, 1301004, 0)],
[(1184000, 0, 4002), (1188002, 1184000, 4002), (1192004, 1188002, 4002), (1196006, 1192004, 4002), (1200008, 1196006, 4002), (1204010, 1200008, 4002), (1208012, 1204010, 4002), (1212014, 1208012, 4002), (1216016, 1212014, 4002), (1220018, 1216016, 4002), (1224020, 1220018, 4002), (1228022, 1224020, 4002), (1232024, 1228022, 4002), (1236026, 1232024, 4002), (1240028, 1236026, 4002), (1244030, 1240028, 4002), (1248032, 1244030, 4002), (1252034, 1248032, 4002), (1256036, 1252034, 4002), (1260038, 1256036, 4002), (1264040, 1260038, 4002), (1268042, 1264040, 4002), (1272044, 1268042, 4002), (1277046, 1273044, 4002), (1282048, 1278046, 4002), (1287050, 1289000, 4002), (1292052, 1293002, 4002), (1296054, 1297004, 4001), (1300055, 1301005, 0)],
[(1187000, 0, 4002), (1191002, 1187000, 4002), (1195004, 1191002, 4002), (1199006, 1195004, 4002), (1203008, 1199006, 4002), (1207010, 1203008, 4002), (1211012, 1207010, 4002), (1215014, 1211012, 4002), (1219016, 1215014, 4002), (1223018, 1219016, 4002), (1227020, 1223018, 4002), (1231022, 1227020, 4002), (1235024, 1231022, 4002), (1239026, 1235024, 4002), (1243028, 1239026, 4002), (1247030, 1243028, 4002), (1251032, 1247030, 4002), (1255034, 1251032, 4002), (1259036, 1255034, 4002), (1263038, 1259036, 4002), (1267040, 1263038, 4002), (1271042, 1267040, 4002), (1276044, 1272042, 4002), (1281046, 1277044, 4002), (1286048, 1282046, 4002), (1291050, 1293002, 4002), (1295052, 1297004, 4002), (1299054, 1301006, 0)],
[(1189000, 0, 4002), (1193002, 1189000, 4002), (1197004, 1193002, 4002), (1201006, 1197004, 4002), (1205008, 1201006, 4002), (1209010, 1205008, 4002), (1213012, 1209010, 4002), (1217014, 1213012, 4002), (1221016, 1217014, 4002), (1225018, 1221016, 4002), (1229020, 1225018, 4002), (1233022, 1229020, 4002), (1237024, 1233022, 4002), (1241026, 1237024, 4002), (1245028, 1241026, 4002), (1249030, 1245028, 4002), (1253032, 1249030, 4002), (1257034, 1253032, 4002), (1261036, 1257034, 4002), (1265038, 1261036, 4002), (1269040, 1265038, 4002), (1274042, 1270040, 4002), (1279044, 1275042, 4002), (1284046, 1280044, 4002), (1289048, 1289000, 4002), (1293050, 1293002, 4002), (1297052, 1297004, 0)],
[(1191000, 0, 4002), (1195002, 1191000, 4002), (1199004, 1195002, 4002), (1203006, 1199004, 4002), (1207008, 1203006, 4002), (1211010, 1207008, 4002), (1215012, 1211010, 4002), (1219014, 1215012, 4002), (1223016, 1219014, 4002), (1227018, 1223016, 4002), (1231020, 1227018, 4002), (1235022, 1231020, 4002), (1239024, 1235022, 4002), (1243026, 1239024, 4002), (1247028, 1243026, 4002), (1251030, 1247028, 4002), (1255032, 1251030, 4002), (1259034, 1255032, 4002), (1263036, 1259034, 4002), (1267038, 1263036, 4002), (1271040, 1267038, 4002), (1276042, 1272040, 4002), (1281044, 1277042, 4002), (1286046, 1282044, 4002), (1291048, 1293002, 4002), (1295050, 1297004, 0)],
[(1195000, 0, 4069), (1199069, 1195000, 4069), (1203138, 1199069, 4069), (1207207, 1203138, 4069), (1211276, 1207207, 4069), (1215345, 1211276, 4069), (1219414, 1215345, 4069), (1223483, 1219414, 4069), (1227552, 1223483, 4069), (1231621, 1227552, 4069), (1235690, 1231621, 4069), (1239759, 1235690, 4069), (1243828, 1239759, 4069), (1247897, 1243828, 4069), (1251966, 1247897, 4069), (1256035, 1251966, 4069), (1260104, 1256035, 4069), (1264173, 1260104, 4069), (1268242, 1264173, 4069), (1272311, 1268242, 4069), (1277380, 1273311, 4069), (1282449, 1278380, 4069), (1287518, 1289000, 4069), (1292587, 1293069, 4069), (1296656, 1297138, 0)],
[(1197000, 0, 4269), (1201269, 1197000, 4269), (1205538, 1201269, 4269), (1209807, 1205538, 4269), (1214076, 1209807, 4269), (1218345, 1214076, 4269), (1222614, 1218345, 4269), (1226883, 1222614, 4269), (1231152, 1226883, 4269), (1235421, 1231152, 4269), (1239690, 1235421, 4269), (1243959, 1239690, 4269), (1248228, 1243959, 4269), (1252497, 1248228, 4269), (1256766, 1252497, 4269), (1261035, 1256766, 4269), (1265304, 1261035, 4269), (1269573, 1265304, 4269), (1274842, 1270573, 4269), (1280111, 1275842, 4269), (1285380, 1281111, 4269), (1290649, 1289000, 4269), (1294918, 1293269, 4269), (1299187, 1297538, 0)],
[(1200000, 0, 4502), (1204502, 1200000, 4502), (1209004, 1204502, 4502), (1213506, 1209004, 4502), (1218008, 1213506, 4502), (1222510, 1218008, 4502), (1227012, 1222510, 4502), (1231514, 1227012, 4502), (1236016, 1231514, 4502), (1240518, 1236016, 4502), (1245020, 1240518, 4502), (1249522, 1245020, 4502), (1254024, 1249522, 4502), (1258526, 1254024, 4502), (1263028, 1258526, 4502), (1267530, 1263028, 4502), (1272032, 1267530, 4502), (1277534, 1273032, 4502), (1283036, 1278534, 4502), (1288538, 1289000, 4502), (1293502, 1293502, 4502), (1298004, 1298004, 4502), (1302506, 1302506, 0)],
[(1202000, 0, 4702), (1206702, 1202000, 4702), (1211404, 1206702, 4702), (1216106, 1211404, 4702), (1220808, 1216106, 4702), (1225510, 1220808, 4702), (1230212, 1225510, 4702), (1234914, 1230212, 4702), (1239616, 1234914, 4702), (1244318, 1239616, 4702), (1249020, 1244318, 4702), (1253722, 1249020, 4702), (1258424, 1253722, 4702), (1263126, 1258424, 4702), (1267828, 1263126, 4702), (1272530, 1267828, 4702), (1278232, 1273530, 4702), (1283934, 1279232, 4702), (1289636, 1289000, 4702), (1294338, 1293702, 4702), (1299040, 1298404, 4702), (1303742, 1303106, 0)],
[(1205000, 0, 4902), (1209902, 1205000, 4902), (1214804, 1209902, 4902), (1219706, 1214804, 4902), (1224608, 1219706, 4902), (1229510, 1224608, 4902), (1234412, 1229510, 4902), (1239314, 1234412, 4902), (1244216, 1239314, 4902), (1249118, 1244216, 4902), (1254020, 1249118, 4902), (1258922, 1254020, 4902), (1263824, 1258922, 4902), (1268726, 1263824, 4902), (1273628, 1268726, 4902), (1279530, 1274628, 4902), (1285432, 1280530, 4902), (1291334, 1289000, 4902), (1296236, 1293902, 4902), (1301138, 1298804, 4902), (1306040, 1303706, 0)],
[(1208000, 0, 5000), (1213000, 1208000, 5000), (1218000, 1213000, 5000), (1223000, 1218000, 5000), (1228000, 1223000, 5000), (1233000, 1228000, 5000), (1238000, 1233000, 5000), (1243000, 1238000, 5000), (1248000, 1243000, 5000), (1253000, 1248000, 5000), (1258000, 1253000, 5000), (1263000, 1258000, 5000), (1268000, 1263000, 5000), (1273000, 1268000, 5000), (1279000, 1274000, 5000), (1285000, 1280000, 5000), (1291000, 1289000, 5000), (1296000, 1294000, 5000), (1301000, 1299000, 5000), (1306000, 1304000, 0)],
[(1211000, 0, 5000), (1216000, 1211000, 5000), (1221000, 1216000, 5000), (1226000, 1221000, 5000), (1231000, 1226000, 5000), (1236000, 1231000, 5000), (1241000, 1236000, 5000), (1246000, 1241000, 5000), (1251000, 1246000, 5000), (1256000, 1251000, 5000), (1261000, 1256000, 5000), (1266000, 1261000, 5000), (1271000, 1266000, 5000), (1277000, 1272000, 5000), (1283000, 1278000, 5000), (1289000, 1289000, 5000), (1294000, 1294000, 5000), (1299000, 1299000, 5000), (1304000, 1304000, 0)],
[(1213000, 0, 5000), (1218000, 1213000, 5000), (1223000, 1218000, 5000), (1228000, 1223000, 5000), (1233000, 1228000, 5000), (1238000, 1233000, 5000), (1243000, 1238000, 5000), (1248000, 1243000, 5000), (1253000, 1248000, 5000), (1258000, 1253000, 5000), (1263000, 1258000, 5000), (1268000, 1263000, 5000), (1273000, 1268000, 5000), (1279000, 1274000, 5000), (1285000, 1280000, 5000), (1291000, 1289000, 5000), (1296000, 1294000, 5000), (1301000, 1299000, 0)],
[(1215000, 0, 5000), (1220000, 1215000, 5000), (1225000, 1220000, 5000), (1230000, 1225000, 5000), (1235000, 1230000, 5000), (1240000, 1235000, 5000), (1245000, 1240000, 5000), (1250000, 1245000, 5000), (1255000, 1250000, 5000), (1260000, 1255000, 5000), (1265000, 1260000, 5000), (1270000, 1265000, 5000), (1276000, 1271000, 5000), (1282000, 1277000, 5000), (1288000, 1289000, 5000), (1294000, 1294000, 5000), (1299000, 1299000, 0)],
[(1215000, 0, 5000), (1220000, 1215000, 5000), (1225000, 1220000, 5000), (1230000, 1225000, 5000), (1235000, 1230000, 5000), (1240000, 1235000, 5000), (1245000, 1240000, 5000), (1250000, 1245000, 5000), (1255000, 1250000, 5000), (1260000, 1255000, 5000), (1265000, 1260000, 5000), (1270000, 1265000, 5000), (1276000, 1271000, 5000), (1282000, 1277000, 5000), (1288000, 1289000, 5000), (1294000, 1294000, 0)],
[(1215000, 0, 5000), (1220000, 1215000, 5000), (1225000, 1220000, 5000), (1230000, 1225000, 5000), (1235000, 1230000, 5000), (1240000, 1235000, 5000), (1245000, 1240000, 5000), (1250000, 1245000, 5000), (1255000, 1250000, 5000), (1260000, 1255000, 5000), (1265000, 1260000, 5000), (1270000, 1265000, 5000), (1276000, 1271000, 5000), (1282000, 1277000, 5000), (1288000, 1289000, 0)]]
def calibrated (v : List Row) : Bool :=
  sent v && (List.range v.length).all fun j =>
    decide (cap v j false < 1307000 ∧ cap v j true < 1307000)
theorem allRates : books.all calibrated = true := by decide +kernel
theorem noFreeAlignment {v : List Row} {j y : Nat} {u : Bool} (m : v ∈ books)
    (p : Paid v j u y) (f : j<v.length) : y < 1307000 := by
  have e := List.all_eq_true.mp allRates _ m
  unfold calibrated at e
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp e
  have d := List.all_eq_true.mp b j (List.mem_range.mpr f)
  have pair : cap v j false < 1307000 ∧ cap v j true < 1307000 := of_decide_eq_true d
  have l := paidHeight a p f
  cases u <;> omega

-- A shortened quote is still enough for all the late successor bills.
theorem handover (real virtual f v off asked upper : Nat)
    (source : virtual + off ≤ real)
    (date : f ≤ upper ∨ 29 ≤ v)
    (buy : f ≤ upper → asked ≤ f+v)
    (close : asked ≤ upper+30) :
    asked+off ≤ (real+f+v)-virtual := by
  rcases date with early | late
  · have := buy early
    omega
  · by_cases e : f ≤ upper
    · have := buy e; omega
    · omega

theorem oldQ (s q f a v : Nat)
    (atQ : q ≤ s) (buy : q < f)
    (fast : 1243000 ≤ v)
    (climb : a ≤ q+11 → v ≤ 1158000+6000+28000+5000*(if s < f then a-s-1 else a-s)) :
    q+12 ≤ a := by
  by_cases h : a ≤ q+11
  · have x := climb h
    split at x <;> omega
  · omega
theorem firstPressure :
    1184000+2001+12*5000<1248000 ∧ 1191000+12*4001<1248000 ∧
    1191000+12*5000<1264000 ∧ 1215000+8*4001<1248000 ∧
    1158+32+9*5<1248 ∧ 2228+3*13≤2267 := by decide

theorem warmA (x y v : Nat) (age : 153 ≤ x) (fee : 23+x+y ≤ v)
    (price : 233 ≤ 150+y) : 259 ≤ v := by omega
theorem hotBefore (x y : Nat) (old : 137 ≤ x) (fee : 235 ≤ 136+y) :
    259 ≤ 23+x+y := by omega
theorem hotLate (x y : Nat) (stamp : x ≤ 147) (v : 223 ≤ x+y) :
    259 ≤ 183+y := by omega
theorem turnPrice (p z c v : Nat)
    (entry : 175≤p) (j : 175≤p → p<184 → 184≤p+z+c) (tail : 21≤v) :
    256+1+28 ≤ 80+p+z+c+v := by
  by_cases a : p<184
  · have := j entry a; omega
  · omega
theorem freshBill (p q e v : Nat) (price : 106≤p) (middle : 1≤q)
    (claim : (p+q≤126 ∧ 75≤e+v) ∨ (127≤p+q ∧ 55≤e+v) ∨
             (141≤p ∧ 40≤e+v)) : 339≤157+p+q+e+v := by omega
theorem sideBill (p q e v : Nat) (price : 146≤p) (opening : 1≤q+e) (base : 21≤v)
    (claim : p ≤ 159 → q+e≤14 → 7+29 ≤ q+e+v) :
    339≤157+p+q+e+v := by
  by_cases a : p ≤ 159
  · by_cases b : q+e≤14
    · have := claim a b
      omega
    · omega
  · omega

abbrev Tariff := Nat × Nat × Nat × Nat
def bills : List Tariff := [(272, 339, 273, 299),
(255, 339, 256, 299),
(277, 339, 278, 300),
(257, 339, 258, 300),
(261, 339, 262, 300),
(264, 339, 265, 300),
(318, 339, 319, 326),
(281, 339, 282, 299),
(318, 339, 319, 326),
(318, 339, 319, 326),
(304, 339, 305, 312),
(286, 339, 287, 299),
(310, 339, 311, 318),
(305, 339, 306, 313),
(334, 349, 335, 342),
(330, 345, 331, 338)]

def meets (b : Tariff) : Bool :=
  decide (255 ≤ b.1 ∧ 339 ≤ b.2.1 ∧ 256 ≤ b.2.2.1 ∧ 299 ≤ b.2.2.2)
theorem every : bills.all meets = true := by decide +kernel
theorem perRow {a b c d : Nat} (h : (a,b,c,d) ∈ bills) :
    255 ≤ a ∧ 339 ≤ b ∧ 256 ≤ c ∧ 299 ≤ d :=
  of_decide_eq_true (List.all_eq_true.mp every _ h)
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

def arrival : List Nat := [0, 226, 296, 379, 339, 263, 337, 337, 415, 374, 337, 420, 501, 374, 380, 409, 380, 300, 374, 374, 405, 385, 417, 475, 374, 337, 411, 411, 411, 411, 417, 374, 461, 421, 542, 562, 623, 565, 580, 415, 441, 450, 505, 514, 455, 458, 544, 468, 537, 484, 583, 590, 603, 575, 631, 621, 735, 590, 606, 546, 621, 517, 491, 592, 555, 636, 578, 534, 631, 659, 665, 660, 616, 672, 667, 587, 662, 639, 653, 596, 735, 619, 656, 680, 660]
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
  (15, 42, 96),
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
  (20, 43, 109),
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
  (40, 61, 76),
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
  (44, 46, 96),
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
theorem exits {v t : Nat} (h : Travel routes v t) (q : v=56 ∨ v=80) : 735 ≤ t := by
  have a := paid toll (by rfl) valid h
  rcases q with rfl|rfl
  · exact a
  · exact a

theorem total {v t a b : Nat} (h : Travel routes v t)
    (q : v=56 ∨ v=80) (start : 936 ≤ a) (back : 917 ≤ b) :
    2588 ≤ a+t+b := by
  have := exits h q
  omega
theorem west {v t a b : Nat} (h : Travel routes v t)
    (q : v=56 ∨ v=80) (start : 936 ≤ a) (back : 962 ≤ b) :
    2633 ≤ a+t+b := by
  have := exits h q
  omega
theorem units : 2588*17=43996 ∧ 2633*17=44761 ∧ 2887-2588=299 := by decide
~~~~~~

<a id="src-stem-lean"></a>
## Stem.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
namespace Arbor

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

-- An exact merit class is unnecessary. For a finite heat lease it suffices
-- that a covered *thermally live* option cannot be absorbed into a cold one.
def Hot (d n r limit : Nat) := 0 < n ∧ d+n ≤ r+limit
theorem retain {d n m r k : Nat} (h : Hot d n r k) (g : Hot d m r k) :
    Hot d (max n m) r k ∧ n ≤ max n m := by
  unfold Hot at *
  omega
theorem continuation {d n r k : Nat} (h : Hot d n r k) (p : 1 < n) :
    Hot (d+1) (n-1) r k := by
  unfold Hot at *
  omega
theorem retainedUse {d n r k : Nat} (h : Hot d n r k) :
    (d+1)+n ≤ r+(k+1) := by
  unfold Hot at h
  omega

-- Differential model. The plate's paid alignment is not available on a
-- history that has made no new request yet.
def perk (m b y : Nat) : Nat := if m ≤ y then min 1289000 (y+b) else 0
def drift (y : Nat) : Nat := max y (perk 1269000 1000 y)
def align (y : Nat) : Nat := max (drift y) (perk 1282000 7000 y)
theorem perkMono (m b x y : Nat) (h : x ≤ y) : perk m b x ≤ perk m b y := by
  unfold perk
  split <;> split <;> omega
theorem driftMono {x y : Nat} (h : x ≤ y) : drift x ≤ drift y := by
  have := perkMono 1269000 1000 x y h
  unfold drift
  omega
theorem alignMono {x y : Nat} (h : x ≤ y) : align x ≤ align y := by
  have d := driftMono h
  have := perkMono 1282000 7000 x y h
  unfold align
  omega

-- A row carries the upper potential with no request and with ≥1 request.
-- The rate in row i is an upper bound for an ordinary reading to i+1.
abbrev Row := Nat × Nat × Nat
def rise (p q : Row) : Bool :=
  decide (drift p.1 + p.2.2 ≤ q.1 ∧ align p.1 ≤ q.2.1 ∧
          align p.2.1 + p.2.2 ≤ q.2.1)
def sent (v : List Row) : Bool :=
  (List.range (v.length-1)).all fun j =>
    rise (v.getD j (0,0,0)) (v.getD (j+1) (0,0,0))
def cap (v : List Row) (j : Nat) (buy : Bool) : Nat :=
  let p := v.getD j (0,0,0)
  if buy then p.2.1 else p.1
def rate (v : List Row) (j : Nat) := (v.getD j (0,0,0)).2.2
inductive Paid (v : List Row) : Nat → Bool → Nat → Prop where
  | start {x} : x ≤ cap v 0 false → Paid v 0 false x
  | plain {i x y} : Paid v i false x → y ≤ drift x + rate v i → Paid v (i+1) false y
  | request {i x y} : Paid v i false x → y ≤ align x → Paid v (i+1) true y
  | again {i x y} : Paid v i true x → y ≤ align x + rate v i → Paid v (i+1) true y
theorem riseBound {v : List Row} (h : sent v = true) (i : Nat) (b : i+1<v.length) :
    drift (cap v i false) + rate v i ≤ cap v (i+1) false ∧
    align (cap v i false) ≤ cap v (i+1) true ∧
    align (cap v i true) + rate v i ≤ cap v (i+1) true := by
  unfold sent at h
  have q := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  exact of_decide_eq_true q
theorem paidHeight {v : List Row} {j y : Nat} {u : Bool} (h : sent v = true)
    (p : Paid v j u y) (f : j<v.length) : y ≤ cap v j u := by
  induction p with
  | start z => exact z
  | @plain i x y _ b ih =>
    have a := driftMono (ih (by omega))
    have e := (riseBound h i f).1
    omega
  | @request i x y _ b ih =>
    have a := alignMono (ih (by omega))
    have e := (riseBound h i f).2.1
    omega
  | @again i x y _ b ih =>
    have a := alignMono (ih (by omega))
    have e := (riseBound h i f).2.2
    omega

-- RECORDS
def calibrated (v : List Row) : Bool :=
  sent v && (List.range v.length).all fun j =>
    decide (cap v j false < 1307000 ∧ cap v j true < 1307000)
theorem allRates : books.all calibrated = true := by decide +kernel
theorem noFreeAlignment {v : List Row} {j y : Nat} {u : Bool} (m : v ∈ books)
    (p : Paid v j u y) (f : j<v.length) : y < 1307000 := by
  have e := List.all_eq_true.mp allRates _ m
  unfold calibrated at e
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp e
  have d := List.all_eq_true.mp b j (List.mem_range.mpr f)
  have pair : cap v j false < 1307000 ∧ cap v j true < 1307000 := of_decide_eq_true d
  have l := paidHeight a p f
  cases u <;> omega

-- A shortened quote is still enough for all the late successor bills.
theorem handover (real virtual f v off asked upper : Nat)
    (source : virtual + off ≤ real)
    (date : f ≤ upper ∨ 29 ≤ v)
    (buy : f ≤ upper → asked ≤ f+v)
    (close : asked ≤ upper+30) :
    asked+off ≤ (real+f+v)-virtual := by
  rcases date with early | late
  · have := buy early
    omega
  · by_cases e : f ≤ upper
    · have := buy e; omega
    · omega

theorem oldQ (s q f a v : Nat)
    (atQ : q ≤ s) (buy : q < f)
    (fast : 1243000 ≤ v)
    (climb : a ≤ q+11 → v ≤ 1158000+6000+28000+5000*(if s < f then a-s-1 else a-s)) :
    q+12 ≤ a := by
  by_cases h : a ≤ q+11
  · have x := climb h
    split at x <;> omega
  · omega
theorem firstPressure :
    1184000+2001+12*5000<1248000 ∧ 1191000+12*4001<1248000 ∧
    1191000+12*5000<1264000 ∧ 1215000+8*4001<1248000 ∧
    1158+32+9*5<1248 ∧ 2228+3*13≤2267 := by decide

theorem warmA (x y v : Nat) (age : 153 ≤ x) (fee : 23+x+y ≤ v)
    (price : 233 ≤ 150+y) : 259 ≤ v := by omega
theorem hotBefore (x y : Nat) (old : 137 ≤ x) (fee : 235 ≤ 136+y) :
    259 ≤ 23+x+y := by omega
theorem hotLate (x y : Nat) (stamp : x ≤ 147) (v : 223 ≤ x+y) :
    259 ≤ 183+y := by omega
theorem turnPrice (p z c v : Nat)
    (entry : 175≤p) (j : 175≤p → p<184 → 184≤p+z+c) (tail : 21≤v) :
    256+1+28 ≤ 80+p+z+c+v := by
  by_cases a : p<184
  · have := j entry a; omega
  · omega
theorem freshBill (p q e v : Nat) (price : 106≤p) (middle : 1≤q)
    (claim : (p+q≤126 ∧ 75≤e+v) ∨ (127≤p+q ∧ 55≤e+v) ∨
             (141≤p ∧ 40≤e+v)) : 339≤157+p+q+e+v := by omega
theorem sideBill (p q e v : Nat) (price : 146≤p) (opening : 1≤q+e) (base : 21≤v)
    (claim : p ≤ 159 → q+e≤14 → 7+29 ≤ q+e+v) :
    339≤157+p+q+e+v := by
  by_cases a : p ≤ 159
  · by_cases b : q+e≤14
    · have := claim a b
      omega
    · omega
  · omega
~~~~~~

<a id="src-verify-arbor-py"></a>
## verify_arbor.py

[回到本节](README.md)

~~~~~~python
"""Rebuild the questions and bill; --check actually repeats all the C++ runs.
All game data are prior local receipts, never an online game operation."""
import arbase
from arkernel import *
from arhostile import adverseAR
from arleak import confirmAR,leakAR
def referencesAR():
    a=beforeAR();v=read(AR/'district.json')
    proc=subprocess.run([sys.executable,str(AR/'arpairs.py'),'--check'],capture_output=True,timeout=200)
    if proc.returncode or proc.stderr:
        log=TA/f'replay-{time.time_ns()}.log'
        log.write_bytes(proc.stdout+b'\n'+proc.stderr)
        print(log.name,proc.stderr[-310:].decode(errors='replace'),flush=True)
        need(False,'reference')
    comp={}
    for c in ('A','B','all'):
        b=[p for w,t,p in v if c=='all'or c==('A'if p[7][1]<2212 else'B')]
        def low(j):return min(p[j][0]for p in b)
        def tail(j):return min(p[8][0]-p[j][0]for p in b)
        comp[c]=[len(b),low(8),low(7),tail(7),low(5),tail(5)]
    need(list(comp.values())==[[44,224,187,37,93,131],[29,221,172,49,94,127],[73,221,172,37,93,127]],'split')
    need(v[0][0:2]==['native',a['bill']['upper']]and min(t for k,t,p in v)==2887,'upper')
    return comp
def leakTests(act):
    alltests={}
    for i in [0,1,2,3,7]:
        v=confirmAR(i,'read')
        if act=='check':
            s=leakAR(i)
            with tempfile.TemporaryDirectory(dir=TA)as a:
                d=Path(a);g=d/'grid';g.write_bytes(qm.cc.sillmap().encode());ex=chan.hall.compile(d,s)
                out=wsl(ex,g,'17','67','0','-','-',timeout=240)
                need(yl.digestH(out.encode())==v['raw'],'provenance')
        need([sum(j[t]for j in v['bars'])for t in [2,3]]==([0,0]if i&1 else[3516,1357]),'identity regression')
        alltests[str(i)]=v
    return alltests
def casesAR(act):
    b=truthAR(act)
    b['expanded']=judgeAR('wiP',act,paperAR,seconds=580)
    d={key:adverseAR(key,act)for key in ['erase','overpay']}
    need([q['terminal']['reason']for q in d.values()]==['failed clearance 61 1 1469','failed clearance 64 0 1'],'wrong rejection')
    need((b['arcs'],b['relations'])==(14837182549,1288773),'size')
    print('complete',b['arcs'],b['relations'],len(b['names']),flush=True)
    return dict(runs=b,negative=d)
def anchors():
    base=['linchpin6','foundry6','quarry6','wash6b','chicane6c','portico6','ridge6c','flume','arcade6',
          'chute7','vault6','anchor8','windlass8','flintlock']
    g={}
    for a in base:
        p=AR.parent/a
        g[a]=sh(p/'certificate.json')
        if a in ['foundry6','linchpin6','windlass8']:
            for f,h in read(p/'certificate.json')['files'].items():
                need(sh(p/f)==h,'reused '+a+' '+f)
    need(g['linchpin6']==sh(LP/'certificate.json'),'input')
    return g
def archiveAR():
    f=[x for x in AR.iterdir()if x.is_file()and x.suffix in ('.py','.lean','.log','.md')]
    f.extend([AR/'district.json',*AC.glob('*')])
    f.extend(TA/('drop'+str(i)+'.logc') for i in (0,1,2,3,7))
    f.extend(TA/k for k in ['first-layout.txt','parser-issue.txt','parser-dist.txt',
        'cross1.log','cross1fixed.log','lean0.log','lean1.log','lean2.log','lean3.log',
        'returns0.log','returns1.log','attack0.log','attack1.log','motionB.log','motionB3.log'])
    return {x.relative_to(AR).as_posix():sh(x)for x in sorted(f)}
def verify(act):
    dest=AR/'certificate.json';write=act=='write'
    need(not write or not dest.exists(),'immutable')
    old=anchors()
    receipts=archiveAR()
    samples=referencesAR();leaks=leakTests(act)
    print(samples,flush=True)
    v=casesAR(act if act=='check'else 'read')
    cues=hotTerms();z=returnsAR();fees=carriage()
    need((fees['without'],fees['minimal'])==([722,722,734,729,735,730,728],6),'abatement')
    lean=generateAR(fees)
    need(len(lean)==28,'kernel')
    need(receipts==archiveAR(),'input files changed')
    result=dict(parents=old,**wholeAR(fees),monitor=fees,physics=cues,returns=z,controls=samples,
                diagnostic=leaks,lean=lean,**v,files=receipts)
    print([result['bill'][k]for k in ['lower','west','ms','gap']],len(lean),flush=True)
    if act!='preview':
        yl.keep(dest,result,write)
        print(sh(dest),flush=True)
if __name__=='__main__':
    need(sys.argv[1:]in ([],['--check'],['--write'],['--preview']),'option')
    verify(sys.argv[1][2:] if sys.argv[1:]else 'read')
~~~~~~
