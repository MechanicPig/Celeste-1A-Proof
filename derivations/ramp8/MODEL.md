# ramp8 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Ramp.lean](Ramp.lean)

- [ramp.py](#src-ramp-py)
- [ramp_bill.py](#src-ramp-bill-py)
- [ramp_contact.py](#src-ramp-contact-py)
- [ramp_credit.py](#src-ramp-credit-py)
- [ramp_east.py](#src-ramp-east-py)
- [ramp_flow.py](#src-ramp-flow-py)
- [ramp_lake.py](#src-ramp-lake-py)
- [ramp_lean.py](#src-ramp-lean-py)
- [ramp_ledger.py](#src-ramp-ledger-py)
- [ramp_map.py](#src-ramp-map-py)
- [ramp_rock.py](#src-ramp-rock-py)
- [ramp_shaft.py](#src-ramp-shaft-py)
- [ramp_still.py](#src-ramp-still-py)
- [ramp_tests.py](#src-ramp-tests-py)
- [Rules.lean](#src-rules-lean)
- [Steps.lean](#src-steps-lean)
- [verify_ramp.py](#src-verify-ramp-py)

<a id="src-ramp-py"></a>
## ramp.py

[回到本节](README.md)

~~~~~~python
"""Matrix for the final high gate before room 9. Offline only."""
from pathlib import Path
import sys
RAM=Path(__file__).resolve().parent
sys.path.insert(0,str(RAM.parent/'truss12'))
from verify_truss import *
import receiver8 as rec, shore8, anchor_seal, verify_anchor as va, skiff8 as sk, rail_bill as rail
AN=RAM.parent/'anchor8'
RP=RAM/'tmp'
RP.mkdir(exist_ok=True)
def parentRamp():
    need(sh(TR/'certificate.json')=='179ec34c27f2bd1c8f4ba45c774a25589a5a6964994656f876c82c4c059d9475','prior')
    return cert('truss12')
def baseRamp():
    b,a=plan6()
    r=b.bump(a,dict(upper=294,western=265,reverse=236))
    need(json.loads(json.dumps(r))==cert('portico6')['dfa']['rules'],'dfa')
    return b,r
def menuRamp(n=16,extra=(),just=False,**kwargs):
    b,r=baseRamp()
    c=b.bump(r,kwargs)
    if extra:c=list(c)+[(tuple(s.split()),k,p)for s,k,p in extra]
    m=b.build(c);x=b.menu(m)
    if just:return x[0][0]
    return x[:n]
if __name__=='__main__':print(menuRamp(8))
~~~~~~

<a id="src-ramp-bill-py"></a>
## ramp_bill.py

[回到本节](README.md)

~~~~~~python
"""Price the competing *words*, not a single direct suffix."""
from ramp_map import *
def detourX():
    aq=cert('aqueduct')
    old=cert('spindle')
    e=lx.post8()
    need(e['toll']==21 and len(e['spring'])==25 and e['spring'][-2]<1808000,'spring price')
    # The first price in the new return alphabet. 7a-up may have hot lift.
    # All lower slats are below the generous floor 1722 in the first row.
    def rise(h,n):
        t=[h]
        for i in range(n):
            z=t[-1]
            if z>=1773:z=max(z,min(1794,t[-1]+1))
            if t[-1]>=1786:z=max(z,min(1794,t[-1]+7))
            t.append(z+5)
        return t
    climb=rise(1722,15)
    need(climb[-1]<1808,'still below the last wall')
    z={}
    for tag in ('main','retained'):
        q=read(P/'aqueduct'/('flow-'+tag+'.json'))['rows']
        a=[p for p in q if p[0]<=22]
        need(a[-1][0]==22 and max(r[5]for r in a)<=1754 and not a[-1][11],'low first belt')
        z[tag]=[a[-1][5],sh(P/'aqueduct'/('flow-'+tag+'.json'))]
    top=rise(1755,16)
    need(top[-1]<1851 and 22+16==38 and rise(1722,38-26)[-1]<1851,'north gate')
    # In red 8z, keep the pre-7z lift even if still active.
    r=city['8z'];c=cert('landmarks')['conditionedRoof']
    need(c['7z']['upFloorXRanges']==[[2164,2188]]and
        r['spawns']==[[2168,-1608],[2368,-1856]]and not r['triggers'],'8z upper hole')
    need(r['y']+r['height']==-1584,'entrance')
    for x in range(2164,2189):
        for y in range(-1591,-1578):
            need((x-2168)**2+(y+1608)**2<(x-2368)**2+(y+1856)**2,'8z nearest')
    figs=sorted([u['type'],u['x'],u['y'],u.get('width'),u.get('height'),u.get('nodes',[])]
           for u in r['entities']if u['type']not in ('wire','fakeWall','strawberry')and not u['type'].startswith('spikes'))
    need(figs==old['sections']['facts']['8z'],'no other pushes')
    curve=cert('baton')['rails']['phases']['80'][1][:7]
    need(curve==[0,0,0,1,2,3,4],'startup envelope')
    first=1610+22*5
    budget=max(first+7*5,1774)+2*curve[-1]+6*5
    need(first<1725 and first+7*5<1789 and budget==1812<1837 and 26+10==36,'any prior')
    # X before the last aperture. A body coming from the west cannot have
    # already crossed it in the incoming sweep.
    west=[x for x in range(2696,2760) if not any(atW(x,g0)for g0 in range(1768,1787))]
    need(west,'west separator')
    need(aq['geometry']['width']==45 and 2828+10<2877,'L')
    return dict(eastern=e,under=climb,north=top,prereq=z,red=[first,budget,curve],west=west)
def rulesX():
    b,r=baseRamp()
    older=b.duel(r)
    need(older['proof']['result'][0]==664 and
        json.loads(json.dumps(older))==cert('portico6')['dfa'],'old DFA')
    # @ matches first 6c ONLY. Longest matching prefix is kept after each
    # room; another 6c in a suffix is a literal room, not @.
    prices=dict(washed=82,eight=82,from8to9z=39,lift7a=17,second8=42)
    addition=[
      ('@ 7 8 8zb 8 8b','rise',21),('7z 8z 8zb','walk',36),
      ('6c 7 8 8zb','port',24),('6c 7 8 9z','patio',39),('6c 7 8 7a','dip',21),
      ('6c 7 8 7 8 8b','again',42)]
    final=b.bump(r,prices)+[(tuple(w.split()),k,n)for w,k,n in addition]
    d=b.duel(final)
    need(d['proof']['result']==[677,677,677],'primary and detour')
    need(b.check_turn(d['proof'])==d['proof']['stats'],'forward tables')
    masks={}
    for k,policy in [('main',b.bump(r,dict(eight=82))),('regular',b.bump(r,dict(eight=82,washed=82)))]:
        masks[k]=b.menu(b.build(policy))[:2]
    for k in list(prices)+[v for w,v,n in addition]:
        u=b.bump(r,{h:v for h,v in prices.items()if h!=k})
        u+= [(tuple(w.split()),h,n)for w,h,n in addition if h!=k]
        masks[k]=b.menu(b.build(u))[:2]
    need(masks['main'][0][0]==664,'independent wall')
    return dict(prices=prices,add=addition,rollback=masks,dfa=d)
def billX():
    u=parentRamp();d=rulesX();r=u['bill']
    q=d['dfa']['proof']['result'][0]
    need(r['after9']==[872,940]and r['first9']==1559,'fork')
    f=r['first6']+r['toK']+q
    a,w=[f+i for i in r['after9']]
    need((f,a,w)==(1572,2444,2512)and w<=cert('flintlock')['goal'],'clock')
    trace=[[x,y,p+(q-664)*int(x=='7'),t,k-(q-664)*int(x=='7')]for x,y,p,t,k in u['official']]
    need([sum(t[i]for t in trace)for i in (2,3,4)]==[a,2887,443],'sums')
    paid=read(ROOT/'fork1/race_resume/result.json')
    need(paid['paid_game_ticks']==2887 and paid['native_ticks_100ns']==170000*2887 and
         all(paid[k]for k in ('recorded_from_start','completed','valid')),'native reference')
    summary=dict(r,mid=f-r['first6'],first9=f,fork=[f+i for i in r['segment']],lower=a,west=w,
                 ms=17*a,westMs=17*w,gap=2887-a)
    return dict(**d,official=trace,prior=r,arms=u['arms'],bill=summary)
if __name__=='__main__':
    print(detourX()['west'])
    z=billX();print(z['bill']);print(z['dfa']['proof']['stats'])
    print({k:x[0][:2]for k,x in z['rollback'].items()})
~~~~~~

<a id="src-ramp-contact-py"></a>
## ramp_contact.py

[回到本节](README.md)

~~~~~~python
"""Pressure at the second motor with both supplied by their real initial position."""
from ramp_still import *
def askX(k):
    style,aim,lim=k.split('.')
    aim,lim=map(int,(aim,lim))
    a,b=(aim,1) if style[0]=='a' else (1,aim)
    i=int(style[1:])
    key=[None,'swell8','pre8','pre8c','stepX'][i]
    sk.su.rules['stepX']=sk.su.rules['pre8c']+'''
    if(x>=48&&x<=132){
        flags|=2+4+8+512+4096;
        key|=K(clamp((channel-1130)/151,0,15))<<56;
    }
'''
    z=sk.sensor8(m=67,key=key,arm=a,hook=1,east=b,limit=lim+1)
    # On a side contact the post grip byte is explicitly observed. A
    # Normal side observation must have a wall-slide origin; allow all.
    s=stoneX(z.source)
    if style[0]=='a':
        s=chan.inject(s,'A&&(x==148||x==188||h==1760)', 'A&&(h==1760||((x==148||x==188)&&q<=C))')
    if style[0]=='b':
        s=chan.inject(s,'(B&&day<','(B&&(h==1752||((x==236||x==292)&&q<=C))&&day<')
    return lim,67,s,rec.city8(),None
if __name__=='__main__':
    for k in sys.argv[1:]:tryX(k,askX)
~~~~~~

<a id="src-ramp-credit-py"></a>
## ramp_credit.py

[回到本节](README.md)

~~~~~~python
from ramp_ledger import *
def creditX(code):
    n,m,s,grid,x=rockX(code)
    z=chan.inject(s,'if(motion)b.freeY();','if(motion&&y>160)b.freeY();')
    z=chan.inject(z,'int lo=-down(dn),hi=down(up);','''int lo=-down(dn),hi=down(up);
    if(q==C&&a.kick<=5)hi=min(hi,0);''')
    return n,m,z,grid,x
if __name__=='__main__':
    for k in sys.argv[1:]:tryX(k,creditX)
~~~~~~

<a id="src-ramp-east-py"></a>
## ramp_east.py

[回到本节](README.md)

~~~~~~python
"""Fresh isolated interpreter for the old east model, whose Python dependencies
include a different file named collar. Handles an attached moving pointer too."""
from pathlib import Path
import sys
RAM=Path(__file__).resolve().parent
RP=RAM/'tmp'
P=RAM.parent
sys.path.insert(0,str(P/'aqueduct'))
import channels as a
import json,tempfile,subprocess
def pair(extra=True):
    inc=a.code()
    def edit(x,y):
        nonlocal inc
        a.need(inc.count(x)==1,x)
        inc=inc.replace(x,y)
    if extra:
        edit('    void begin(int x,int f,int source,A p){','''    void begin(int x,int f,int source,A p,int pre){
        const auto &old=at(x,pre);''')
        edit('floor=a.ground','floor=old.ground')
        edit('floor&&a.charge','floor&&old.charge')
        edit('start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});','''start.drain([&](int x,int f,int q,A a){
            begin(x,f,q,a,f);
            if(tick>=2&&tick<=5&&x>=196){
                a.cred=1000;
                for(int d=1;d<=8&&f+d<=195;d++)
                    if(!at(x,f+d).inside)begin(x,f+d,q,a,f);
            }
        });''')
    return inc
def eastX(kind):
    extra=kind!='control'
    with tempfile.TemporaryDirectory(dir=RP)as temp:
        d=Path(temp)
        inc=d/'kernel.inc';inc.write_bytes(pair(extra).encode())
        b=d/'check'
        fixed=a.grid(d,0);loose=a.grid(d,1);f=P/'aqueduct'/'eight.cpp'
        try:
            a.wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',d,f,'-o',b)
            r=a.run((b,fixed,loose,[a.sh(q)for q in (inc,fixed,loose,f)]),'D,26,393248,0')
        except subprocess.CalledProcessError as exc:
            bad=RP/('eastern-'+str(a.time.time_ns())+'.log')
            bad.write_text(str(exc.stderr),encoding='utf8')
            print(str(exc.stderr)[:280]);raise
        if not extra:
            a.need(json.loads((P/'aqueduct'/'flow-east.json').read_bytes())==r,'original trace')
        return r
if __name__=='__main__':
    for k in sys.argv[1:]:
        z=eastX(k)
        path=RP/('d-'+k+'.json')
        if path.exists():a.need(z==json.loads(path.read_bytes()),'regression')
        else:path.write_text(json.dumps(z)+'\n',encoding='utf8')
~~~~~~

<a id="src-ramp-flow-py"></a>
## ramp_flow.py

[回到本节](README.md)

~~~~~~python
"""Exact accounting for merged arcs. A query before clipping is not an insertion."""
from ramp_ledger import *
def tracedX(q):
    n,v,s,g,t,p=feesX(q)
    h=mx.overlay(s,[
      ('    firstTab.put(address','    ++trans[3];firstTab.put(address'),
      ('    lastTab.put(address','    ++trans[4];lastTab.put(address'),
      ('    Tank u,v;src=&u;dst=&v;launch();','    Tank u,v;src=&u;dst=&v;launch();const auto roots=probed;'),
      ('        drive();','''        drive();
        req(probed==roots+trans[3]+trans[4]+trans[2]+exits,"insertions");
        req(roots>0&&trans[1]>=trans[4],"sweep count");''')])
    return n,v,h,g,t,p
def flowX(k,op='read'):
    n,m,s,world,t,p=tracedX(k)
    original=RA/(k+'.out');u=original.read_bytes().decode()
    log=RA/(k+'.proof')
    if op=='read':z=log.read_bytes().decode()
    else:
        originalEntry=chargeX(k,feesX)
        need(sh(RA/(k+'.cpp'))==originalEntry['code'],'unaltered baseline')
        # The original .cpp remains locked and its authorization above is
        # separate from the new instrumented translation unit.
        target=RA/(k+'.count.cpp')
        if op=='mark':need(not target.exists(),'count source')
        depositH(target,s.encode(),op=='mark')
        with tempfile.TemporaryDirectory(dir=RP) as where:
            d=Path(where)
            def tab(name):
                if not name:return '-'
                dest=d/(name+'.bin')
                dest.write_bytes(gzip.decompress((RA/(name+'.gz')).read_bytes()))
                need(sh(dest)==originalEntry['masks'][name][1],'projection '+name)
                return dest
            f=d/'grid';f.write_bytes(world.encode())
            try:
                exe=chan.hall.compile(d,s)
                z=wsl(exe,f,str(n),str(m),'0',tab(k if t else None),tab(p),timeout=530)
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as exc:
                (RP/('count-fail-'+k+'-'+str(time.time_ns())+'.log')).write_text(str(exc.stderr)+'\n'+str(exc.stdout))
                raise
        if op=='mark':
            need(not log.exists(),'first proof')
            log.write_bytes(z.encode())
        need(log.read_bytes()==z.encode(),'flow replay '+k)
    need((RA/(k+'.count.cpp')).read_bytes()==s.encode(),'checker source')
    a=stripH(k,u);b=stripH(k,z)
    need(z.splitlines()[-1]==u.splitlines()[-1],'tally drift')
    entry=read(RA/(k+'.entry.json'));r=entry['summary']
    need(all(x[:18]==y[:18]and x[18:]==[0,0]for x,y in zip(a,b,strict=True)),'control')
    need(all(x[16]>=x[19]>=x[3]and x[18]>=x[2]and x[17]>=x[4]for x in b),'output layers')
    seed=b[0][1]
    diff=r['Cleared']-sum(a[-1][15:18])
    paid=b[-1][17:20]
    need(r['Cleared']==seed+sum(paid)+r['terminal'],'checked insertions')
    out=dict(put=paid,attempt=a[-1][15:18],seed=seed,exits=r['terminal'],count=r['Cleared'],oldDelta=diff,
             code=digestH(s.encode()),report=sh(log),days=n)
    if op!='read':print(k,paid,seed,r['terminal'],out['count'],diff,flush=True)
    return out
if __name__=='__main__':
    for k in sys.argv[2:]:flowX(k,sys.argv[1])
~~~~~~

<a id="src-ramp-lake-py"></a>
## ramp_lake.py

[回到本节](README.md)

~~~~~~python
"""Room 8 before the first positional difference."""
from ramp_shaft import *
import mark8 as mx, apron8 as ap, lattice8 as lx
from ty_compact import compactY
def lakeX(code):
    # Inlet, level of key changes, target, last spring, last pointer seed.
    kind,p,lim,fee,climb=code.split('.')
    cut=26 if kind=='N'else 0
    lim,fee,climb=map(int,(lim,fee,climb))
    n=lim-cut; mode=64
    split=[None,'mid8','daily8','raft8','chime8'][int(p)]
    raw=mx.form8(kind,lim+1,34)
    sc=mx.rings8(raw,lim+1-26,climb)
    need(sc.ticks==n,'days')
    s=mx.refine8(sc.source,kind) if split else sc.source
    s=mx.section(s,'    const bool alley=', '        terminal();',f'''    const bool target=x>=261&&x<=283&&h>=1670&&h<=1683;
    a.kick=0;
    if((day<={fee-cut}&&target)||
       (day<={climb-cut}&&q==C&&(x==132||x==156)&&h>=1794)){{
''')
    s=mx.section(s,'    if(day>=','        int n=stopAt-day;',f'''    if(day>={max(fee,climb)-cut}){{
''')
    if p!='0':s=mx.parent.pcode(fallX(s),split)
    s=compactY(s)
    return n,mode,s,mx.gridA(),None
if __name__=='__main__':
    for k in sys.argv[1:]:tryX(k,lakeX)
~~~~~~

<a id="src-ramp-lean-py"></a>
## ramp_lean.py

[回到本节](README.md)

~~~~~~python
from ramp_bill import *
def proofX(write=False):
    d=rulesX()['dfa']['proof']
    need(d['term']==[[53,4],[68,-1]]and len(d['pay'])==70 and len(d['edges'])==351,'numbering')
    s=(RAM/'Rules.lean').read_text(encoding='utf8')
    s+='\n-- The concrete table below is generated afresh from the independent forward receipt.\n'
    s+='def arrival : List Nat := '+str(d['pay'])+'\n'
    s+='def toll (i : Nat) : Nat := arrival.getD i 0\n'
    s+='def routes : List Edge := [\n  '+',\n  '.join(str(tuple(a))for a in d['edges'])+']\n'
    s+='''
theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem door {v t : Nat} (h : Travel routes v t) (j : v=53 ∨ v=68) :
    677 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact a
theorem closing (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 872 ≤ d) : 2444 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem fork (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 940 ≤ d) : 2512 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem clock : 2444*17=41548 ∧ 2512*17=42704 ∧ 2887-2444=443 := by decide
'''
    if write:(RAM/'Steps.lean').write_bytes(s.encode())
    need((RAM/'Steps.lean').read_bytes()==s.encode(),'graph in Lean')
    return chan.panes.proofs(write,RAM,'Steps.lean','Ramp')
if __name__=='__main__': print(len(proofX(sys.argv[1:]==['write'])))
~~~~~~

<a id="src-ramp-ledger-py"></a>
## ramp_ledger.py

[回到本节](README.md)

~~~~~~python
"""Three-microstep numerical verifier, using the unmodified ledger discipline."""
from ramp_rock import *
from types import FunctionType
import ty_ledger as ty
RA=RAM/'audit'
def chargeX(q,formula,action='read',fn=None):
    # Private invocation, so no old ledger's working directory is reassigned.
    src=ty.readProofY
    f=FunctionType(src.__code__,dict(src.__globals__,YA=RA,TP=RP),src.__name__,src.__defaults__)
    return f(q,formula,action,fn)
bookX={
  'bridgeW':('W.1.82',None,'stoneW'),
  'stoneN':('N.0.82',None,None),
  'stoneA':('A.0.82','dropA0b',None),
  'bankA':('A.1.82','dropA1b','stoneA'),
  'bridgeA':('A.2.82',None,'bankA'),
  'stoneW':('W.0.82','dropW0b',None),
}
def feesX(q):
    code,prop,prev=bookX[q]
    n,v,s,grid,_=rockX(code)
    if q=='bridgeA':
        s=chan.inject(s,'if(motion)b.freeY();','if(motion&&y>160)b.freeY();')
        s=chan.inject(s,'(x==132||x==156)&&h>=1794-fallen','((x==132&&day<50)||x==156)&&h>=1794-fallen')
    return n,v,redH(s),grid,prop,prev
def chargeAllX(argv,recipe=feesX):
    action,*names=argv
    for q in names:
        chargeX(q,recipe,action)
if __name__=='__main__': chargeAllX(sys.argv[1:])
~~~~~~

<a id="src-ramp-map-py"></a>
## ramp_map.py

[回到本节](README.md)

~~~~~~python
"""Check the two different forward probes at the moving face.
All grids derive from the exact project foreground or a room state.
"""
from ramp_ledger import *
import struct
def stonesX():
    layout=lx.engine8()
    parts=layout['cols']
    z=city['8']
    owner,=[t for t in z['entities']if t['type']=='fallingBlock']
    blade,=[t for t in z['entities']if t['type']=='spikesUp'and t['x']==2808 and t['y']==-1800]
    need([owner[k]for k in ('id','x','y','width','height')]==[10,2808,-1800,16,56]and
         [blade[k]for k in ('id','width')]==[11,16],'joint')
    need([2808,-1803,16,3]in parts['Spikes'] and parts['FallingBlock']==[[2808,-1800,16,56]],'collision')
    for t in ['CrumblePlatform','JumpthruPlatform']:
        for x,y,w,h in parts[t]:
            need(x>=2824 or x+w<=2808,'not a second owner')
    def fg(x,y):return (x//8,y//8)in tiles
    need(all(fg(x,-1680)and not any(fg(x,y)for y in range(-1818,-1680))for x in range(2808,2824)),'column')
    # No other solids/one-way supports in these two columns of feet.
    for t in ['CrumblePlatform','JumpthruPlatform']:
        for x,y,w,h in parts[t]:
            need(x>=2832 or x+w<=2800,'slip columns')
    poses=[]
    alt=[]
    for c in range(65):
        y=-1800+c
        side=[]
        for x,d in [(2804,1),(2828,-1)]:
            for h in [6,11]:
                v=clear=blocked=miss=0
                for f in range(y+1,y+56+h):
                    v+=1
                    # Test both samples, including Top + 2a, rather than
                    # assuming the high pixel by the current wall is clear.
                    def slip(a):
                        i=x+4 if d==1 else x-5
                        def empty(j):return not fg(i,j) and not (2808<=i<2824 and y<=j<y+56)
                        return empty(f-h+4+a) and empty(f-h+2*a)
                    if not slip(0):continue
                    clear+=1
                    cross=(x+d*8+4>2808 and x+d*8-4<2824 and f>y-3 and f-h<y)
                    if cross and slip(-1):blocked+=1
                    else:miss+=1
                    if c==0:alt.append([x,d,h,f])
                need(miss==0 and clear>0,'eligible pointer')
                side.append([x,h,v,clear,blocked])
        poses.append(side)
    # For each degree of freedom independently re-evaluate the sampled
    # cells as an open interval in vertical eye height.
    need(all(u[3]==u[1]-5 and u[2]==55+u[1]for v in poses for u in v),'analytic subset')
    return dict(placements=poses,solids=layout,poses=sum(a[2]for r in poses for a in r),
                clear=sum(a[3]for r in poses for a in r),ifSpikeRemoved=alt)
def coverageX():
    src={k:(KB/(k+'.cs')).read_text(encoding='utf-8-sig')for k in
        ['FallingBlock','StaticMover','LedgeBlocker','Spikes','Player','Platform','Solid','Actor','Level']}
    reqs=dict(FallingBlock=['yield return 0.2f;','500f * Engine.DeltaTime','MoveVCollideSolids(speed * Engine.DeltaTime'],
      Player=['4f + addY','vector + Vector2.UnitY * (-4f + addY)','ClimbHopBlockedCheck() && SlipCheck(-1f)',
              'else if (SlipCheck())','TopLeft - Vector2.UnitX','TopRight + Vector2.UnitY','climbNoMoveTimer = 0.1f;',
              'climbHopSolid = CollideFirst<Solid>','StateMachine.State = 0;','dashCooldownTimer = 0.2f;'],
      Spikes=['Add(new LedgeBlocker());','Collider = new Hitbox(size, 3f, 0f, -3f);',
              'SolidChecker = IsRiding','Directions.Up => CollideCheckOutside(solid, Position + Vector2.UnitY)'],
      LedgeBlocker=['Blocking = true','Vector2.UnitX * (float)player.Facing * 8f'],
      Solid=['AllowStaticMovers = true;','component.IsRiding(this) && component.Platform == null',
             'MoveStaticMovers(Vector2.UnitY * move);','component.Platform = this;'],
      Actor=['public bool MoveVExact(int moveV','MidpointRounding.ToEven','movementCounter.Y = 0f;'])
    for k,req in reqs.items():
        for t in req:need(t in src[k],(k,t))
    need('DisableStaticMovers'not in src['FallingBlock']and 'AllowStaticMovers'not in src['FallingBlock'],'moves with cap')
    # Monotone phase upper envelope from S=31. Date d is the dth
    # player update, the stone may already count d.
    F=lambda x:struct.unpack('f',struct.pack('f',x))[0]
    dt=F(0.0166667);speed=y=n=0
    powers=[]
    for d in range(44,63):
        speed=min(160,F(speed+F(dt*500)))
        y=F(y+F(dt*speed));k=round(y);n+=k
        powers.append([d,speed,y,n,k,reachX(d)])
        y=F(y-k)
        need(0<=k<=3 and n<=reachX(d),'integer power')
    starts=lx.sequence8()
    need([r[1:4]for r in powers[:7]]==starts['trajectory']and
         reachX(45)==0 and reachX(46)==1 and reachX(61)==24,'fall pattern')
    for x in range(2804,2829):
        for g0 in range(1705,1825):
            need(atW(x,g0,11),('push space',x,g0))
    need(1744-24-11>1704 and 1888-160-3>1704,'no squish')
    # Around the player a stone can affect blocking only on [133,155]
    # (local coordinates), with short and tall vertical ranges ending at
    # 150+z and 155+z. Check every intermediate motion against a retained
    # representative, also when both body heights are tried in one read.
    # A matching signature uses *all* rows in the query window.
    sizes=[]
    for pad in [12,5,14]:
        allm=omit=0
        for y in range(6,228):
            memo=set()
            for d in range(25):
                full=tuple(88+d < j < top+d for top in (150,155)
                             for j in range(y-pad+1,y+pad))
                z=y-d
                if not d or 88-pad<=z<=88+pad or 150-pad<=z<=155+pad:memo.add(full)
                else:omit+=1
                need(full in memo,('stage',pad,y,d))
                allm+=1
        sizes.append([pad,allm,omit])
    return dict(files={k:sh(KB/(k+'.cs'))for k in src},offsets=powers,stages=sizes)
if __name__=='__main__':
    z=stonesX();print(z['poses'],z['clear'],z['ifSpikeRemoved'][:2])
    print(coverageX()['stages'])
~~~~~~

<a id="src-ramp-rock-py"></a>
## ramp_rock.py

[回到本节](README.md)

~~~~~~python
"""Room 8 with a disappearing platform and falling boulder.
The static table proved earliest rider S=31. At later dates give the boulder
ANY possible vertical offset, independently for each of the three microsteps.
Before the end cut, there is clearance even for a standing body under the stone.
This branch has NO prior nonempty stone pointer. We must test the first write.
"""
from ramp_lake import *
def reachX(d):
    # precompute with an independent upward margin
    k=max(0,d-43)
    return (k*(k+1)*695+5000)//10000
def installX(s,cutoff=61,shift=0,soft=False):
    limit=cutoff-shift
    need(56<=cutoff<=62,'moving horizon')
    a=[reachX(d+shift)for d in range(limit+1)]
    e=a[-1]
    s=mx.overlay(s,[
      ('Meta rooms[2]',f'''constexpr int westEnd={limit};
constexpr int fallen[{limit+1}]={{'''+','.join(map(str,a))+'''};
int zrock=0;
inline int span8(){return day<=westEnd?fallen[day]:0;}
Meta rooms['''+str(2*e+2)+']'),
      ('rooms[blank][y][x]', 'rooms[2*zrock+int(blank)][y][x]'),
      ('for(bool b:{false,true})for(int y=0;y<=H;y++)',
       f'for(zrock=0;zrock<={e};zrock++)for(bool b:{{false,true}})for(int y=0;y<=H;y++)'),
      ('    // 2712, -1768 and', '''    if(x>=133&&x<=155&&y>88+zrock&&y<144+zrock+h0)return true;
    // 2712, -1768 and'''),
      ('    blank=false;\n    for(int x=', '    zrock=0;blank=false;\n    for(int x=')if shift==0 else ('    blank=false;Sky a{};', '    zrock=0;blank=false;Sky a{};'),
      ('    s.u=45*YS+2;s.d=80*YS+1;', '''    s.kick=v.kick;
    s.u=v.kick<6?0:45*YS+2;s.d=80*YS+1;'''),
      ('    // A hop does not erase a stronger previous vertical lease.', '''    if(v.kick<6)return;
    // A hop does not erase a stronger previous vertical lease.'''),
      ('    key|=K(a.kick>=128)<<62;', '''    key|=K(a.kick>=128)<<62;
    if(q==C)key|=K(a.kick&7)<<53;'''),
      ('    if(y>227||x<28)return;', '''    if(y>227||x<28)return;
    if(day>=westEnd&&x<220)return;''')])
    s=mx.section(s,'// all three bridge routines','void drive(){',r'''// Equivalent terrain masks: if the chosen phase cannot change any
// solid queried in this stage, the zero-phase call covers the result.
inline bool distinct8(int y,int pad){
    if(!zrock)return true;
    int z=y-zrock;
    return (z>=88-pad&&z<=88+pad)||(z>=150-pad&&z<=155+pad);
}
void bank(int x,int y,int q,Sky b){
    b.kick=q==C?min(6,int(b.kick)+1):0;
    const int last=(x>=120&&x<=168)?span8():0;
    const int motion=(132<=x&&x<=156)?min(3,last):0;
    if(motion)b.freeY();
    for(int f=y;f<=y+motion;++f){
        for(zrock=0;zrock<=last;zrock++){
            if(!distinct8(f,12))continue;
            blank=false;if(!rock(x,f))fromBank(x,f,q,b);
            if((x>=22&&x<=66&&f>=98&&f<=162)||(x>=214&&x<=274&&f>=130&&f<=194)){
                blank=true;fromBank(x,f,q,b);
            }
        }
    }
}
void horizontal(int x,int y,int q,Sky b){
    int last=span8();
    if(last&&((x<120&&x+down(b.ax+delta(b.r))<126)||
              (x>168&&x-down(b.bx+delta(b.l))>162)))last=0;
    for(zrock=0;zrock<=last;zrock++){
        if(!distinct8(y,5))continue;
        blank=false;if(!rock(x,y))fromHorizontal(x,y,q,b);
        if(y>=112&&y<=178){
            blank=true;if(!rock(x,y))fromHorizontal(x,y,q,b);
        }
    }
}
void vertical(int x,int y,int q,Sky b){
    const int last=x>=120&&x<=168?span8():0;
    for(zrock=0;zrock<=last;zrock++){
        if(!distinct8(y,14))continue;
        blank=false;if(!rock(x,y))fromVertical(x,y,q,b);
        if((x>=22&&x<=66&&y>=98&&y<=162)||(x>=214&&x<=274&&y>=130&&y<=194)){
            blank=true;fromVertical(x,y,q,b);
        }
    }
}
''')
    if soft:
        s=s.replace('if(!distinct8(f,12))continue;','').replace('if(!distinct8(y,5))continue;','').replace('if(!distinct8(y,14))continue;','')
    return s
def rockX(code):
    kind,p,fee=code.split('.');fee=int(fee)
    shift=26 if kind=='N'else 0
    cutoff=fee-21 # last unsafe L; L>=cutoff+1 buys (L-1)+21
    climb=fee-30 # last unsafe posthold; P >= climb+2 buys (P+8-1)+21
    spring=fee-26
    need(cutoff>=climb+1,'time')
    n,mode,s,_,_=lakeX(f'{kind}.{p}.{fee-1}.{spring}.{climb}')
    s=mx.overlay(s,[
        ('    a.kick=0;\n    if((day<=','    if(q!=C)a.kick=0;\n    if((day<='),
        ('q==C&&(x==132||x==156)&&h>=1794','q==C&&a.kick>=5&&(x==132||x==156)&&h>=1794-fallen[day+1]')])
    s=installX(s,cutoff,shift)
    return n,mode,s,ap.bare8(),None
if __name__=='__main__':
    for k in sys.argv[1:]:tryX(k,rockX)
~~~~~~

<a id="src-ramp-shaft-py"></a>
## ramp_shaft.py

[回到本节](README.md)

~~~~~~python
"""Appearance of a charged launch at the tooth vs elided aperture."""
from ramp_contact import *
stylesX=[
    '''if(x>=216&&y<=152)flags|=4+8+128+256;''',
    '''if(x>=220&&y<=153){
         flags|=4+8+128+256;
         if(y<128)key|=K(a.high)<<58;
      }''',
    '''if(x>=219&&y<=153){
        flags|=4+8+128+256+4096;
        if(y<128&&!dash(q))key|=K(a.high)<<58;
        if(y>=128&&a.r>350*XS)key|=K(clamp((a.r-350*XS)/180,0,15))<<58;
      }''',
    '''if(x>=186&&y<=153){
         flags|=4+8+128+256+4096;
         if(y<128&&!dash(q))key|=K(a.high)<<58;
         if(y>=128&&a.r>220*XS)key|=K(clamp((a.r-220*XS)/120,0,15))<<58;
       }
       if(day<=16)flags|=4+128+256;''',
    '''if(day<12)flags|=4+8+128;
       if(x>=238&&y<=151){flags|=4+128+256;
           if(!dash(q))key|=K(a.high)<<58;
       }''',
    '',
]
def fallX(s):
    return chan.inject(s,'b.u=max(min(-20*YS+1,int(p.u)+901),int(p.u)-899);','''auto &t=at(x,y);
        const int drift=(t.can1[0]||t.can1[1])?20:160;
        b.u=max(min(-drift*YS+1,int(p.u)+901),int(p.u)-899);''')
def shaftX(k):
    prefix,n,i=k.split('.'); n=int(n); i=int(i)
    m=67
    key='axial'
    rec.su.rules[key]=rec.su.rules['swell8']+stylesX[i]
    z=shore8.raise8(n=n,m=m,key=key,ma=1,mb=1)
    s=stoneX(z.source)
    if prefix=='f':s=fallX(s)
    return n,m,s,rec.city8(),None
if __name__=='__main__':
    for k in sys.argv[1:]:tryX(k,shaftX)
~~~~~~

<a id="src-ramp-still-py"></a>
## ramp_still.py

[回到本节](README.md)

~~~~~~python
"""Cost below the only live shaft. No claim for already moving rails."""
from ramp import *
def stoneX(s,soft=False):
    sharp=r'''    // Foreground teeth on the last shaft. Neither solid moves.
    if(x>=268&&x<=270&&y>=75&&y<=138){
        if(q==F||a.r<=0)return;
        if(y<=133 || !a.i1)a.l=cl(a.l,0);
    }
    if(x>=290&&x<=292&&y>=83&&y<=138){
        if(q==F||a.l<=0)return;
        if(y<=133 || !a.i1)a.r=cl(a.r,0);
    }
'''.replace('138','133')
    # g+6>1808 ⇔ y<=133. g+2<1864 ⇔ y>=75.
    # Remember that X/Y are world centre/feet, not unit-tile corners.
    return s if soft else chan.inject(s,'    K key=address(x,y,q,a,0);',sharp+'    K key=address(x,y,q,a,0);')
def stateX(k):
    n,v=map(int,k[1:].split('.'))
    if v in (0,1):m=64
    elif v in (2,3):m=67
    elif v in (4,5):m=69
    else:raise KeyError(k)
    z=shore8.raise8(n,m,key='swell8' if v&1 else None,ma=1,mb=1)
    s=stoneX(z.source,k[0]=='s')
    return n,m,s,rec.city8(),None
def tryX(arg,func=stateX):
    name,tag,*prev=arg.split(':')
    n,m,s,g,x=func(tag)
    return trialsH(name,n,m,s,prior=RP/(prev[0]+'.bin') if prev else None,folder=RP,
             lens=name.endswith('b'),hist=name.endswith('h'),footprint=g,extra=x,timeout=515)
if __name__=='__main__':
    for k in sys.argv[1:]:tryX(k)
~~~~~~

<a id="src-ramp-tests-py"></a>
## ramp_tests.py

[回到本节](README.md)

~~~~~~python
"""Counterfactuals only change the candidate predicate or the input.
Never load an invented chapter state in the supplied simulator."""
from ramp_bill import *
def reachBlockX():
    h=g.join(g.ROW[:11],enter_after_last=True)
    p=len(g.sim.expand(h))
    pre=cert('aqueduct')['tests']['rock']['base']
    need(p==1695 and len(g.sim.expand(pre))==45,'clip')
    cases=[('hold',pre+['118,R,U,G']),('regrip',pre+['12,R,U,G','12,R,G,J','100,R,U,G']),
           ('release',pre+['12,R,U,G','32,L']),('miss',pre+['11,R,U,G','32,L'])]
    for n in (51,56,57,89,90,107,108,119,120):
        cases.append((str(n),pre+[f'{n-39},R,U,G']))
    for n in (66,67,68,70,72):
        cases.append(('peel'+str(n),pre+['12,R,U,G',f'{n-51},L']))
    return h,p,cases
def replayX(write=False,run=False):
    h,p,cases=reachBlockX()
    f=RAM/'profiles.json'
    if run:
        rows={}
        ans=g.runs([dict(inputs=h+tail,time=True,player=True,stop_on_room=False,track=['FallingBlock','Spikes'])
                    for k,tail in cases])
        for (k,tail),r in zip(cases,ans,strict=True):
            need(r['ok']and not r['warnings']and r['times'][p-1]==1572*170000 and
                 r['frames'][p-1][1:]==[2731,-1681,0,-105,'Normal',1,0],'unmodified route')
            z=r['tracked']
            need(z['Celeste.Spikes@8#11']==z['Celeste.FallingBlock@8#10'],'offset')
            data=[]
            for pos,t,mov in zip(r['frames'][p:],r['times'][p:],z['Celeste.FallingBlock@8#10'][40:],strict=True):
                need(pos[0]==mov[0]and mov[1]==2808,'update')
                day=t//170000-1572
                if day>=48:data.append([day,*pos[1:6],mov[2]])
            rows[k]=dict(buttons=tail,samples=data,stop=r['stop'],pointer=r['player']['climbHopSolidPosition'])
        keep(f,rows,write)
    rows=read(f)
    need([(k,r['buttons'])for k,r in rows.items()]==cases,'input dictionary')
    for k,t,moment in [('hold',51,90),('release',51,66),('miss',None,None),('regrip',51,90)]:
        a=rows[k]['samples']
        need(next((v[0]for v in a if v[5]=='Climb'),None)==t,k+' side')
        need(next((v[0]for v in a if v[-1]!=-1800),None)==moment,k+' movement')
    for name,a in rows.items():
        if name.startswith('peel') or name.isdigit():
            look='hold'if name.isdigit()else'release'
            need(a['samples']==rows[look]['samples'][:len(a['samples'])],'prefix')
        need(a['pointer']==[0,0],'unexpected hop')
    z={t[0]:t for t in rows['hold']['samples']}
    need([z[j][2]for j in range(51,57)]==[z[51][2]]*6 and z[57][4]<0,'hold and release')
    need(z[107][4]==-45 and z[108][4]==0 and z[119][-1]==-1739 and z[120][-1]==-1736,'moving stop')
    return dict(first=[51,66,90],source=[sh(g.START),sh(g.EXE),digestH(json.dumps(h).encode())],
        rows=len(rows),points=sum(len(a['samples'])for a in rows.values()),file=sh(f))
def ablateX(kind):
    n,mode,r,grid,_,prev=feesX('bridgeA')
    if kind=='credit':
        s=chan.inject(r,'if(motion&&y>160)b.freeY();','if(motion)b.freeY();')
        date=49
    elif kind=='side':
        s=chan.inject(r,'((x==132&&day<50)||x==156)','(x==132||x==156)')
        date=50
    else:raise KeyError(kind)
    with tempfile.TemporaryDirectory(dir=RP)as temp:
        d=Path(temp)
        f=d/'grid';f.write_bytes(grid.encode())
        y=d/'prefix';y.write_bytes(gzip.decompress((RA/(prev+'.gz')).read_bytes()))
        exe=chan.hall.compile(d,s)
        try:wsl(exe,f,str(n),str(mode),'0','-',y,timeout=120)
        except subprocess.CalledProcessError as err:
            b=err.stdout.splitlines()
            need(err.returncode==5 and err.stderr.strip()==f'failed clearance {date} 0 1'and
                len(b)==date-1,'unexpected control failure '+str(err.stderr))
            return dict(type=kind,exit=err.returncode,why=err.stderr.strip(),lines=b,
                        source=digestH(s.encode()),owner=sh(y))
    raise ValueError('unexpected pass '+kind)
def testX(kind,op='read'):
    write=op=='mark'
    run=op in ['test','mark']
    if kind=='player':return replayX(write,run)
    if kind=='east':
        dest=RAM/'eastern.json'
        if run:
            z=subprocess.run([sys.executable,str(RAM/'ramp_east.py'),'control','pointer'],capture_output=True,
                             text=True,timeout=190)
            need(not z.returncode,'east comparison '+str(z.stderr)[:507])
            keep(dest,[read(RP/('d-'+k+'.json'))for k in ('control','pointer')],write)
        a,b=read(dest)
        need(a==read(P/'aqueduct'/'flow-east.json')and a['source'][1:]==b['source'][1:]and
            a['source'][0]!=b['source'][0] and
            all([r[9]for r in t['rows']]==[0]*20+[21]for t in [a,b]),'arm D')
        return dict(d=21,control=a['head'],plus=b['head'])
    t=RAM/('reject-'+kind+'.json')
    if run:keep(t,ablateX(kind),write)
    z=read(t)
    need(z['exit']==5 and z['type']==kind and z['owner']==read(RA/'bankA.entry.json')['masks']['bankA'][1]
        and len(z['lines'])==dict(credit=48,side=49)[kind] and
        z['why']==f"failed clearance {len(z['lines'])+1} 0 1",'control')
    return dict(error=z['why'],source=z['source'],log=sh(t))
if __name__=='__main__':
    for k in sys.argv[2:]:print(k,testX(k,sys.argv[1]),flush=True)
~~~~~~

<a id="src-rules-lean"></a>
## Rules.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 24000000
set_option maxRecDepth 6000
namespace Ramp

-- Losing a correlation is admissible when covering whole continuations;
-- no pairwise equality of best suffixes occurs in either statement.
theorem transfer {X K : Type} (isCase : K → X → Prop) (cost : X → Nat)
    (fee : K → Nat) (x : X) (c : Nat)
    (all : ∀ k y, isCase k y → fee k ≤ cost y)
    (some : ∃ k, isCase k x ∧ c ≤ fee k) : c ≤ cost x := by
  obtain ⟨k,m,h⟩ := some
  exact Nat.le_trans h (all k x m)

inductive Tail {X : Type} (edge : X → X → Prop) (target : X → Prop) :
    X → List X → Prop where
  | done {s} : target s → Tail edge target s [s]
  | step {s v path} : edge s v → Tail edge target v path →
                       Tail edge target s (s :: path)
theorem allSupport {X : Type} {edge : X → X → Prop} {target : X → Prop}
    (red keep : X → Prop)
    (ifDropped : ∀ x, ¬ keep x → red x)
    (perm : ∀ x y, edge x y → red x → red y)
    (check : ∀ x, target x → ¬red x)
    {s : X} {path : List X} (history : Tail edge target s path) :
    ¬red s ∧ ∀ v ∈ path, keep v := by
  have test (v : X) (h : ¬red v) : keep v := by
    by_cases m : keep v
    · exact m
    · exact False.elim (h (ifDropped v m))
  induction history with
  | @done s h =>
    exact ⟨check s h, fun v j => by
       have e : v = s := List.mem_singleton.mp j
       rw [e]; exact test s (check s h)⟩
  | @step s v path h _ ih =>
    have u : ¬red s := fun w => ih.1 (perm s v h w)
    refine ⟨u, ?_⟩
    intro z l
    rcases List.mem_cons.mp l with rfl|t
    · exact test _ u
    · exact ih.2 _ t

-- Top is in ordinary downward coordinates. A body touching the wall
-- from the side overlaps a matching spike if its upper ray is free.
theorem cannotSlipBelow (foot ht roof : Int)
    (j : roof < foot) (k : foot < roof+56+ht)
    (freeHead : foot-ht < roof ∨ roof+56 ≤ foot-ht)
    (free4 : foot-ht+4 < roof ∨ roof+56 ≤ foot-ht+4) :
    foot-ht+3 < roof ∧ foot-ht-2 < roof ∧ foot-ht < roof ∧
    roof-3 < foot := by omega
theorem exactPush (y drop : Int) (p : y ≤ 160) (a : drop ≤ 3) :
    1888 - y - drop > 1704 := by omega
theorem squeeze (d h : Int) (p : d ≤ 24) (a : h ≤ 11) :
    1744-d-h > 1704 := by omega
theorem nearFrame (s f : Nat) (floor : 31 ≤ s) (clock : s+15 ≤ f) :
    46 ≤ f := by omega

-- Last crossing can be inside the body update. Count that update once.
theorem finishEarly {L t : Nat} (cross : 62 ≤ L) (D : L+21 ≤ t+1) : 82 ≤ t := by omega
theorem fallBack {s n : Nat} (early : 57 ≤ s) (b : s+24+1 ≤ n) : 82 ≤ n := by omega
theorem beforeGate {c b n : Nat} (D : c+21 ≤ n+1)
    (fee : n < 82) (body : b≤c) : b ≤ 61 := by omega
theorem segment (n L : Nat) (bounce : Prop)
    (dry : ¬bounce → 61 ≥ L → 82 ≤ n)
    (east : ¬bounce → L ≥ 62 → L+21 ≤ n+1)
    (wet : bounce → ∃ s, 57 ≤ s ∧ s+25 ≤ n) : 82 ≤ n := by
  by_cases h : bounce
  · obtain ⟨s,u,v⟩ := wet h
    exact fallBack u v
  · by_cases c : 61 ≥ L
    · exact dry h c
    · have d : 62 ≤ L := by omega
      exact finishEarly d (east h d)
theorem restart (n : Nat) (t : Nat) (credit : t+26 ≤ n) (days : 56 ≤ t) :
    82 ≤ n := by omega
theorem pressNorth (z k : Nat) (u : z ≤ 1755) (v : k ≤ 16) :
    z+9+5*k < 1851 := by omega
theorem below (z k : Nat) (u : z ≤ 1722) (v : k ≤ 15) :
    z+10+5*k < 1808 := by omega
theorem western (z e k : Nat) (u : z ≤ 1774) (v : e ≤ 4) (a : k ≤ 6) :
    z+2*e+5*k < 1837 := by omega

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
~~~~~~

<a id="src-steps-lean"></a>
## Steps.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 24000000
set_option maxRecDepth 6000
namespace Ramp

-- Losing a correlation is admissible when covering whole continuations;
-- no pairwise equality of best suffixes occurs in either statement.
theorem transfer {X K : Type} (isCase : K → X → Prop) (cost : X → Nat)
    (fee : K → Nat) (x : X) (c : Nat)
    (all : ∀ k y, isCase k y → fee k ≤ cost y)
    (some : ∃ k, isCase k x ∧ c ≤ fee k) : c ≤ cost x := by
  obtain ⟨k,m,h⟩ := some
  exact Nat.le_trans h (all k x m)

inductive Tail {X : Type} (edge : X → X → Prop) (target : X → Prop) :
    X → List X → Prop where
  | done {s} : target s → Tail edge target s [s]
  | step {s v path} : edge s v → Tail edge target v path →
                       Tail edge target s (s :: path)
theorem allSupport {X : Type} {edge : X → X → Prop} {target : X → Prop}
    (red keep : X → Prop)
    (ifDropped : ∀ x, ¬ keep x → red x)
    (perm : ∀ x y, edge x y → red x → red y)
    (check : ∀ x, target x → ¬red x)
    {s : X} {path : List X} (history : Tail edge target s path) :
    ¬red s ∧ ∀ v ∈ path, keep v := by
  have test (v : X) (h : ¬red v) : keep v := by
    by_cases m : keep v
    · exact m
    · exact False.elim (h (ifDropped v m))
  induction history with
  | @done s h =>
    exact ⟨check s h, fun v j => by
       have e : v = s := List.mem_singleton.mp j
       rw [e]; exact test s (check s h)⟩
  | @step s v path h _ ih =>
    have u : ¬red s := fun w => ih.1 (perm s v h w)
    refine ⟨u, ?_⟩
    intro z l
    rcases List.mem_cons.mp l with rfl|t
    · exact test _ u
    · exact ih.2 _ t

-- Top is in ordinary downward coordinates. A body touching the wall
-- from the side overlaps a matching spike if its upper ray is free.
theorem cannotSlipBelow (foot ht roof : Int)
    (j : roof < foot) (k : foot < roof+56+ht)
    (freeHead : foot-ht < roof ∨ roof+56 ≤ foot-ht)
    (free4 : foot-ht+4 < roof ∨ roof+56 ≤ foot-ht+4) :
    foot-ht+3 < roof ∧ foot-ht-2 < roof ∧ foot-ht < roof ∧
    roof-3 < foot := by omega
theorem exactPush (y drop : Int) (p : y ≤ 160) (a : drop ≤ 3) :
    1888 - y - drop > 1704 := by omega
theorem squeeze (d h : Int) (p : d ≤ 24) (a : h ≤ 11) :
    1744-d-h > 1704 := by omega
theorem nearFrame (s f : Nat) (floor : 31 ≤ s) (clock : s+15 ≤ f) :
    46 ≤ f := by omega

-- Last crossing can be inside the body update. Count that update once.
theorem finishEarly {L t : Nat} (cross : 62 ≤ L) (D : L+21 ≤ t+1) : 82 ≤ t := by omega
theorem fallBack {s n : Nat} (early : 57 ≤ s) (b : s+24+1 ≤ n) : 82 ≤ n := by omega
theorem beforeGate {c b n : Nat} (D : c+21 ≤ n+1)
    (fee : n < 82) (body : b≤c) : b ≤ 61 := by omega
theorem segment (n L : Nat) (bounce : Prop)
    (dry : ¬bounce → 61 ≥ L → 82 ≤ n)
    (east : ¬bounce → L ≥ 62 → L+21 ≤ n+1)
    (wet : bounce → ∃ s, 57 ≤ s ∧ s+25 ≤ n) : 82 ≤ n := by
  by_cases h : bounce
  · obtain ⟨s,u,v⟩ := wet h
    exact fallBack u v
  · by_cases c : 61 ≥ L
    · exact dry h c
    · have d : 62 ≤ L := by omega
      exact finishEarly d (east h d)
theorem restart (n : Nat) (t : Nat) (credit : t+26 ≤ n) (days : 56 ≤ t) :
    82 ≤ n := by omega
theorem pressNorth (z k : Nat) (u : z ≤ 1755) (v : k ≤ 16) :
    z+9+5*k < 1851 := by omega
theorem below (z k : Nat) (u : z ≤ 1722) (v : k ≤ 15) :
    z+10+5*k < 1808 := by omega
theorem western (z e k : Nat) (u : z ≤ 1774) (v : e ≤ 4) (a : k ≤ 6) :
    z+2*e+5*k < 1837 := by omega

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

-- The concrete table below is generated afresh from the independent forward receipt.
def arrival : List Nat := [0, 226, 276, 334, 305, 263, 317, 317, 387, 317, 317, 375, 456, 346, 346, 375, 346, 300, 354, 354, 378, 365, 383, 447, 354, 337, 354, 354, 354, 354, 383, 354, 416, 497, 517, 578, 520, 535, 387, 407, 416, 471, 487, 428, 424, 510, 434, 492, 538, 551, 558, 576, 547, 677, 561, 512, 483, 457, 558, 524, 609, 500, 565, 614, 615, 605, 608, 565, 677, 622]
def toll (i : Nat) : Nat := arrival.getD i 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 276),
  (0, 3, 334),
  (0, 4, 305),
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
  (45, 62, 55),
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
  (58, 66, 50),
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
theorem door {v t : Nat} (h : Travel routes v t) (j : v=53 ∨ v=68) :
    677 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact a
theorem closing (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 872 ≤ d) : 2444 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem fork (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 940 ≤ d) : 2512 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem clock : 2444*17=41548 ∧ 2512*17=42704 ∧ 2887-2444=443 := by decide
~~~~~~

<a id="src-verify-ramp-py"></a>
## verify_ramp.py

[回到本节](README.md)

~~~~~~python
"""Offline receipt. Use --job for a clean numeric replay."""
from ramp_tests import *
from ramp_flow import flowX
from ramp_lean import proofX
import argparse
def linksX():
    parentRamp()
    refs={k:sh(P/k/'certificate.json') for k in [
        'truss12','gallery8','anchor8','keel8','portico6','aqueduct','turn9','chute7',
        'capstan','baton','spindle','flintlock','lock12','portcullis','wafer8','iris1']}
    need(refs['portico6']=='c02c0d124d878620b173325086370f7c288313bc69e688080b6d926cc6b68c08' and
         refs['aqueduct']=='41488fea662339359b60dbbb4c87fe63a323d7180ebcf4070b2b0b7b166a8ae3' and
         refs['gallery8']=='53559598607db6f1fb4c997b736c46dbcbc6c36e3e0293214b20c76f16c69c23','entry evidence')
    z=cert('gallery8')
    need(all(sh(P/'gallery8'/k)==v for k,v in z['files'].items())and
        all(sh(P/'gallery8'/'ink'/k)==v for k,v in z['closure']['pins'].items()),'old mesh')
    need(cert('flintlock')['goal']==2886,'domain')
    return refs
def ledgerX():
    order=['stoneA','bankA','bridgeA','stoneW','bridgeW','stoneN']
    need({k.name.split('.')[0]for k in RA.glob('*.entry.json')}==set(order)==set(bookX),'inlets')
    data={}
    for j,k in enumerate(order):
        q=chargeX(k,feesX)
        a=[list(map(int,v.split()))for v in (RA/(k+'.out')).read_text().splitlines()[:-1]]
        need(len(a)==q['n']==[81,81,81,81,81,55][j]and all(min(v)>=0 and len(v)==20 for v in a),'dimensions')
        need(all(x[4]==y[1]for x,y in zip(a,a[1:]))and a[0][1]==[34,34,34,34,68,1][j],'seeding '+k)
        r=q['summary']
        d=flowX(k)
        bad=read(RAM/'ledger-first-error.json')['scope'][k]
        need(d['oldDelta']==bad['gap']and d['attempt']==bad['fields'] and
             (d['oldDelta']<0)==(k in ('bridgeW','bankA')),'reproduce ledger bug')
        need(r['Cleared']==d['count']==sum(d['put'])+d['seed']+d['exits'] and
            (r['terminal']>0)==(j in (0,1,3))and
            q['prior']==[None,'stoneA','bankA',None,'stoneW',None][j],'links')
        data[k]=dict(seed=a[0][1],account=d,**q)
    return dict(items=data,peak=max(x['peak']for x in data.values()),
             support=sum(x['summary']['support']for x in data.values()),
             cleared=sum(x['summary']['Cleared']for x in data.values()))
def verifyX(write=False):
    f=RAM/'certificate.json'
    need(not write or not f.exists(),'sealed')
    old=linksX()
    area=stonesX();phase=coverageX()
    detours=detourX();total=billX()
    q=proofX()
    need(len(q)==20,'conditional declarations')
    numeric=ledgerX()
    checks={k:testX(k)for k in ['player','credit','side','east']}
    refs={p.name:sh(p)for p in sorted(RAM.iterdir())if p.suffix in ['.json','.lean','.py','.log']and p!=f}
    objects=dict(parents=old,files=refs,stone=area,phase=phase,loops=detours,ledger=numeric,logic=q,
       tests=checks,**total,gameAdvanced=False)
    keep(f,objects,write)
    print(sh(f),len(q),len(numeric['items']),numeric['cleared'],numeric['support'])
    print(total['bill'])
    return objects
if __name__=='__main__':
    p=argparse.ArgumentParser()
    g1=p.add_mutually_exclusive_group()
    g1.add_argument('--job',choices=list(bookX))
    g1.add_argument('--probe',choices=['credit','side','player','east'])
    g1.add_argument('--write',action='store_true')
    a=p.parse_args()
    if a.job:flowX(a.job,'test')
    elif a.probe:print(testX(a.probe,'test'))
    else:verifyX(a.write)
~~~~~~
