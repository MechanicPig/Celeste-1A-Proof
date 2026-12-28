# keel8 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Keel.lean](Keel.lean)

- [kernel8.py](#src-kernel8-py)
- [pricing.py](#src-pricing-py)
- [profiles.py](#src-profiles-py)
- [revenue.py](#src-revenue-py)
- [trial.py](#src-trial-py)
- [verify_keel.py](#src-verify-keel-py)

<a id="src-kernel8-py"></a>
## kernel8.py

[回到本节](README.md)

~~~~~~python
from pricing import *
import re
LEAN=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
def proof(m,write=False):
    f=K8/'Keel.lean'
    s=f.read_text(encoding='utf8').split('-- checks below')[0].rstrip()+'\n'
    for l in (48,56):
        d='def u%d : List Nat := '%l
        s=re.sub('^'+d+'.*$',d+str(m['phase'][l]),s,flags=re.M)
    s+='\n-- checks below\n'
    names=re.findall('^theorem (\\w+)',s,re.M)
    s+=''.join('#print axioms '+k+'\n'for k in names)+'end Keel\n'
    if write:f.write_bytes(s.encode())
    need(f.read_bytes()==s.encode(),'Lean generated data mismatch')
    q=subprocess.run([LEAN,'-DwarningAsError=true','-j3',f],capture_output=True,timeout=450,encoding='utf-8')
    rs=q.stdout.strip().splitlines()
    if q.returncode or q.stderr or len(names)!=len(rs):
        print(q.stdout[:1950],q.stderr[:440]);raise ValueError('Lean output')
    for k,t in zip(names,rs,strict=True):
        need(t.startswith("'Keel."+k+"'")and 'ofReduceBool'not in t and 'sorryAx'not in t,k)
        if k.endswith('Check'):need('does not depend on any axioms'in t,k)
    return rs
if __name__=='__main__':print(proof(ziptime(),'--update'in sys.argv))
~~~~~~

<a id="src-pricing-py"></a>
## pricing.py

[回到本节](README.md)

~~~~~~python
"""Keel. Finite arithmetic for 8b, no sample inputs or prices in the proof.
g=-Y integer. Scaled continuous upper bound P=-Y-rY; target P>=1898500.
For cars switch to H=-Y-2 min(rY,0), target H>=1899000."""
from pathlib import Path
import sys, math, json, subprocess
from fractions import Fraction as Q
from functools import lru_cache
K8=Path(__file__).resolve().parent
sys.path.insert(0,str(K8.parent/'stair5'))
import verify_stair as prev
from verify_stair import atlas,cert,read,sh,P,ROOT,need,old
import pulley,portals
KB=prev.co5.rails.KB
S=1000;TOP=1898500
CORNERS=(1798,1803,1806,1811,1838,1843,1846,1851,1854,1859)
def guard():
    m,r,a,F=atlas();block=portals.box
    need([*CORNERS]==pulley.shoulders(F,88)==cert('capstan')['fields']['ceilings'][1],'ceiling list')
    def free(x,g,h):return not bool(block(x-4,-g-h,8,h)&F)
    u=r['8b'];b=cert('spindle')
    obj=sorted([z['x'],-z['y'],z['width'],z['height'],z['nodes']]for z in u['entities']if z['type']=='zipMover')
    need(obj==[[3152,1760,32,16,[[3152,-1808]]],[3240,1752,48,16,[[3240,-1808]]]],'lifts')
    need(not u['triggers']and u['spawns']==[[3024,-1808]] and
          all(z['type'].startswith('spikes')or z['type']in ('zipMover','strawberry','wire') for z in u['entities']),'room conditions')
    deco=sorted([z['type'],z['x'],-z['y']]for z in u['entities']if z['type'] in ('wire','strawberry'))
    need(deco==[['strawberry',3208,1880],['wire',3184,1832],['wire',3184,1840],['wire',3192,1864],
                ['wire',3192,1880],['wire',3232,1840]],'decoration inventory')
    need([u[x]for x in ('x','y','width','height')]==[3016,-1904,320,180],'bounds')
    for l,h in [(3093,1795),(3229,1803)]:
        for x in range(l,3108 if l==3093 else 3268):
            need(all(not free(x,g,6)for g in range(h,1923)),('separator',x))
    # Check high slot, ground, align, lower step. No platform east of
    # the first tooth other than the one stated, up to the target.
    floor={}
    for x in range(3020,3333):
        for y in range(1709,1900):
            if y%8==0 and free(x,y,6) and not free(x,y-1,6):
                floor.setdefault(y,[]).append(x)
    east={g:[x for x in v if x>=3108]for g,v in floor.items()if max(v)>=3108}
    need(east=={1872:list(range(3285,3301))},'high pad')
    need(floor[1792]==list(range(3052,3076)) and floor[1808]==list(range(3020,3052)),'lower supports')
    for x in range(3020,3093):
        for y in range(1792,1796):
            need(not free(x,y,6)or free(x,y,11),'no forced duck')
    skip=[]
    for x in range(3108,3333):
        for g in list(range(1792,1795))+list(range(1859,1899)):
            if not free(x,g,11):continue
            for d in (-2,2):
                if not free(x+d,g,11):continue
                for t in (1,2):
                    if free(x,g+t,11)and not free(x+d,g+t,11):skip.append([x,g,d,t])
    need(not skip,'climb realignment')
    fall=b['fall']
    need(fall[2]<-1794000 and fall[9]<-1760000 and
         all(y==-1794 and h==-1792 for x,y,h in cert('capstan')['fields']['snap']),'old drop')
    need(1795000+2001*39+500*len(CORNERS)<1898500,'ordinary')
    return dict(cars=obj,climb=skip,oldDrop=fall,corners=CORNERS,
        floors=[[k,min(t),max(t),len(t)]for k,t in sorted(floor.items())])
def pulse(zero=True,expanded=False):
    _,r,a,F=atlas()
    # All legal centers in the final shaft for the proposed kick.
    walls=sorted([z['type'],z['x'],-z['y'],z['height']]for z in r['8b']['entities']
                 if z['type'] in ('spikesRight','spikesLeft')and z['x']>=3264)
    need(walls==[['spikesLeft',3296,1856,48],['spikesRight',3264,1864,56]],'side spikes')
    n=0;near=0
    for g in range(1825,1836):
        for w in (6,11):
            for x in range(3268,3333):
                def hit(X):return bool(portals.box(X-4,-g-w,8,w)&F)
                if hit(x):continue
                n+=1
                # At these heights both hurtboxes and both body boxes
                # overlap the full vertical spike band.
                def spikes(X,d):return (X-4<3267 and X+4>3264 if d<0 else X+4>3293 and X-4<3296)
                for d in (-1,1):
                    if zero and spikes(x,d):continue
                    if hit(x+5*d):near+=1
                    step=5 if expanded or not spikes(x+5*d,d)else 3
                    need(not hit(x+step*d),'early WB')
    need(n>0 and near>0,'no wall in test')
    return [n,near,walls]
def transfer(duration=42,west=3097,base=240):
    # Later last passage to the final shaft. Re-use all 24 clock cases.
    steps,p=pulley.sweep(88,1802500)
    threshold=min(pulley.inverse(88,steps-1).values())
    need(steps==29 and p[-2]<TOP<=p[-1] and threshold>1802500,'last sweep')
    upper=duration+1-steps
    # If an old hot motion is still available at the first cut, it cannot
    # simultaneously carry an unbounded speed certificate. Bound every
    # displacement including a non-additive corner gain. Permit one fresh F0.
    a=base;b=0;price=0;table=[]
    for i in range(1,upper-3+1):
        a,b=max(325,a+49),max(325,b+49,(1201*a+999)//1000+1)
        cost=(max(a,b)*1000//60+1003)//1000+4
        price+=cost;table.append([i,a,b,cost,price])
    need(max(west+price,3107+table[-2][-1])<3268,'bound across both teeth')
    return dict(late=steps,heights=p,threshold=threshold,earlyEnd=upper,slow=table)
def nudge(z):
    return max(z,*[k*S if k*S<=z+500 else 0 for k in CORNERS])
def sub(z,inc):
    return nudge(z+inc)if inc else z
def motion(p,k,slow=1751,extra=0):
    # From the charge F0 at paid p. k directional reads and release
    # reads before the high jump, counting age 1..k. All earlier WB
    # cancellations and the no-WB trajectory are upper-bounded too.
    return [slow]*(p-1)+[0]+[4001]*min(10,k)+([2001]+[slow]*6)[:max(k-10,0)]+[2667]*(15+extra)+[2417,2167,1917]+[slow]*40
def line(p,k,n,z=1794500,slow=1751,extra=0,spike=True):
    Y=[z]
    for i,inc in enumerate(motion(p,k,slow,extra)[:n],1):
        # Only for the path consuming its WB in the *next* read.
        h=sub(Y[-1],inc)
        if spike and p==1 and k==10 and i==11:h=min(h,1824500)
        Y.append(h)
    return Y
def apex(n=38,slow=1751,extra=0,start=1794500,spike=True):
    # k=1..17 includes a fictitious earliest super wall jump in age 2;
    # no or excessively late WB is dominated by k=10 or k=11.
    return [max((u,p,k) for p,k,u in cell)for cell in zip(*(
      [(p,k,z)for z in line(p,k,n,start,slow,extra,spike)]for p in range(1,n+2)for k in range(1,18)))]
def brake(sheet,n=38,landing=1871500,pre=1858500):
    # Last crossing from g<=1858. On continuing to the high pad, the
    # contact at read t must be at rest or already falling by read n-8.
    deadline=n-8
    rows=[]
    for t in range(1,deadline+1):
        if sheet[t][0]<1858500:continue
        h=min(sheet[t][0],pre+4001)
        remaining=deadline-t
        need(remaining<=9,'brake length')
        # 8 previous moves, each max 15.001 faster than its successor.
        # A ninth can still be a full WB step just before a fresh jump.
        a=min(8,remaining)
        grant=max(0,remaining-8)*2667+max(751*a,251*a*(a-1)//2)
        rows.append([t,h,remaining,grant,h+grant])
    need(rows and max(r[-1]for r in rows)<landing,'early stop')
    need(1872500+6*4001<TOP,'final F0')
    return rows
def dry():
    v=apex();q=brake(v)
    need(max(u for u,p,k in v)<TOP and v[20][0]<1858500 and v[11][0]<1835500,'no refill')
    # Non-upward cast or sole diagonal: even allowing a free leading
    # diagonal, either there is no stock or it cannot still be rising.
    # The first horizontal up-correction must itself consume a dash
    # movement. No more than nine earlier elevated movements remain.
    mild=[1794500+h*2830+(j-h)*2001+len(CORNERS)*500 for j,h in [(30,9),(31,10),(39,10)]]
    need(mild[0]<1867500 and mild[1]<1871500 and mild[-1]+4001<TOP,'no WB')
    return dict(sheet=v,brake=q,other=mild,normal=43,probe=pulse())
def ziptime():
    # Margins on the actual .NET single-precision acceleration sequence;
    # the displacement bound also allows interpolation and round-to-nearest.
    path=P/'gateway/zipaudit.ps1'
    pts=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(path)],capture_output=True,
                    text=True,check=True,timeout=45).stdout)
    q=[v for v in pts if v['s']==2]
    need(len(q)==31 and q[0]['e']==0 and q[-1]['e']==1,'zip')
    heights={}
    for l in [48,56]:
        h=[math.floor(Q(str(v['e']))*l+Q(33,64))for v in q]
        heights[l]=h
        need(h==sorted(h)and all(y-x<=3 for x,y in zip(h,h[1:])),'phases')
        for i,v in enumerate(q):
            x=Q(str(v['a']))
            upper=1-sum((-1)**j*x**(2*j)/math.factorial(2*j)for j in range(10))
            lower=upper-x**20/math.factorial(20)
            need(lower-Q(1,10**6)<Q(str(v['e']))<upper+Q(1,10**6),'native interpolation')
    rates=[math.ceil(60*(56*(Q(str(y['e']))-Q(str(x['e'])))+Q(1,32)))
           for x,y in zip(q,q[1:])]
    need(max(rates[:8])<=80,'first speed')
    return dict(phase=heights,rates=rates,source=sh(path))
def cars(m,allow=15,fast=8,end=42):
    h=m['phase']
    rows=[]
    for j in range(10,end+1):
        p=max(0,j-allow)
        w=max(0,min(end,j+12)-allow)
        u=max(1760+h[48][p],1752+h[56][p])
        ground=u+1+(5 if p else 0)
        delta=h[56][w]
        rate=4001 if p<=fast else 5000
        total=(ground+delta)*1000+rate*(end+1-j)
        rows.append([j,p,w,ground,delta,rate,total])
    need(max(r[-1]for r in rows)<1899000,'late car')
    return rows
if __name__=='__main__':
    print(guard())
    print(transfer())
    y=dry();print(y['sheet'][-2:],y['brake'][:2],y['other'])
    m=ziptime();print(m['rates'][:9],max(cars(m),key=lambda r:r[-1]))
~~~~~~

<a id="src-profiles-py"></a>
## profiles.py

[回到本节](README.md)

~~~~~~python
"""Independent challenge set for 8→8b, using only prior original chapter inputs."""
from pathlib import Path
import sys
K=Path(__file__).resolve().parent
sys.path.insert(0,str(K.parent/'relay6'))
from spans import *
@lru_cache(None)
def sources8():
    words=get('words')
    worlds=get('films')
    idx={}
    for j,a in enumerate(worlds):idx.setdefault(tuple(a[11:13]),j)
    labels=[-1]+sorted(idx.values())
    need(len(worlds)==134357 and len(labels)==17210,'inventory')
    lut={k:unpack(words[k])for j in labels[1:]for k in worlds[j][:13]}
    return labels,lut,worlds
def source8(j):
    _,lut,worlds=sources8()
    p=g.ROW[:13] if j==-1 else [lut[k]for k in worlds[j][:13]]
    return g.join(p,enter_after_last=True)
def measure(v):
    ts=v['times'];fs=v['frames']
    gates=[(n,f-fbase)for f,k,n in v['events']if k=='entered']
    if [n for n,q in gates]!=ROOM[1:14]:return [0,v['stop'],v['room']]
    deps=[f-fbase for f,k,n in v['events']if k=='room']
    need(all(i+40==n and ts[n-1]-ts[i-1]==40*C for i,(_,n)in zip(deps,gates,strict=True)),'transit')
    a,b,c=[j-1 for n,j in gates[-3:]]
    far=c-40
    body=[fs[b][1:]]+[fs[k][1:]for k in range(b+1,far+1)if ts[k]!=ts[k-1]]
    need(ts[far]-ts[b]==(len(body)-1)*C,'steps')
    # The display position is not the integer body. For a half-pixel tie
    # use the earlier eastern overlap only for the observation, not a proof.
    def last(x):
        t=max(i for i,w in enumerate(body)if w[0]<x-.5)+1
        need(t<len(body),'no east')
        return t
    support=next((t for t,r in enumerate(body)if -r[1]<1760.51),0)
    return [1,ts[a]//C,(ts[b]-ts[a])//C-40,len(body)-1,body[0],body[-1],last(3108),last(3268),support,
            min(r[1]for r in body[:5]),max(r[1]for r in body[:4])]
def run(write=False):
    idx=sources8()[0]
    v=parallel(idx,source8,measure)
    check(K/'sources.gz',list(zip(idx,v)),write)
def inspectCases():
    v=json.loads(gzip.open(K/'sources.gz').read())
    need([x for x,d in v]==sources8()[0],'group order')
    fees=Counter();best={};tags=Counter();f=[]
    for i,r in v:
        if not r[0]:tags[tuple(r[1:])]+=1;continue
        ok,t,u,k,a,b,w,x,m,n,c=r
        need(u>=56 and k>=43 and w>=4 and (not m or m>=10),'price')
        need(a[0]<=3092 and a[1]<=-1803 and -c>1794.499 and b[1]<=-1898.5,'cut')
        fees[k]+=1
        record=[u,k,u+k,w,x,m or 999,int(-a[1]),-a[2]]
        for j,e in enumerate(record):
            if j not in best or e<best[j][0]:best[j]=[e,i,r]
    need(v[0][0]==-1 and v[0][1][:4]==[1,1572,98,87],'original')
    return dict(total=len(v),accepted=sum(fees.values()),other=sorted(tags.items()),
              fees=sorted(fees.items()),lowest=[best[j]for j in sorted(best)])
def controls(cases):
    out=[]
    with Batch()as b:
        a=b.run([request(g.ROW)])[0]
        control=data('native',g.ROW,a)
        need(control[1]==native()[0],'native')
        for i in sorted({-1}|{q[1]for q in cases['lowest']}):
            z=source8(i)
            v=b.run([req(z)|dict(rows='all',track=['ZipMover'])])[0]
            t=measure(v)
            need(t[0],'unreproduced')
            f=next(f for f,e,n in v['events']if e=='entered'and n=='8b')
            motor=[]
            for name,log in v['tracked'].items():
                if '@8b#'not in name:continue
                X,Y=log[0][1:]
                steps=[[(v['times'][k-fbase-1]-v['times'][f-fbase-1])//C,x,y]for k,x,y in log
                       if k>f and y!=Y and k<fbase+len(v['times'])]
                if steps:need(steps[0][0]>=16,'early car')
                motor.append([X,Y,steps[:1]])
            need(len(motor)==2,'room movers')
            out.append([i,t,sorted(motor),digest(z)])
    return dict(control=control,zip=out,inputs=[sh(q)for q in (g.START,g.EXE,H/'folios/words.gz',H/'folios/films.gz')])
def verify(write,full):
    if full:run(write)
    v=inspectCases()
    c=controls(v);v.update(c)
    f=K/'challenge.json';s=(compact(v)+'\n').encode()
    if write:f.write_bytes(s)
    need(s==f.read_bytes(),'challenge data')
    print(v['total'],v['accepted'],[(r[0],r[1])for r in v['lowest']],c['zip'][0],flush=True)
if __name__=='__main__':verify('--write'in sys.argv,'--full'in sys.argv)
~~~~~~

<a id="src-revenue-py"></a>
## revenue.py

[回到本节](README.md)

~~~~~~python
"""Rebuild the 6..9 price without charging anomalous arrivals the ordinary price."""
from pricing import *
import chain,tolls
from collections import Counter

def topology():
    graph=cert('landmarks')['projection']
    need(chain.last=={('7','7a'),('7','8z'),('7','8zb'),('8z','7'),('8zb','8b'),('7a','8b'),('9z','8b')},'map cuts')
    allowed=sorted((u,v)for u in graph for v in graph[u] if (u,v)not in chain.last)
    def reach(u):
        s={u}
        for _ in graph:s|={b for a,b in allowed if a in s and b!='9'}|{'1'}
        return {x:sorted(a for a,b in allowed if b==x and a in s)for x in ['8','8b','9']}
    t=reach('1')
    need(t=={'8':['7','7a','8b','8zb','9z'],'8b':['8'],'9':['8b']},'suffix')
    # The old short enumeration explicitly retains the free edge to 1.
    paths=chain.short(graph,'6c','9',9,chain.last)
    c=Counter(len(p)for p in paths)
    need(c=={4:1,6:9,7:17,8:97,9:306} and paths[0]==['7','8','8b','9']and
         all(p[-3:]==['8','8b','9']and p[0]in ('6b','7','7z') for p in paths),'routes')
    s=cert('aqueduct')['walks']['paths']
    need([p[0]for p in s]==paths[1:124],'order')
    return dict(pred=t,count=sorted(c.items()),last=sorted(chain.last),bills=s)

def feeder():
    # First 8 only from the old normal 6c -> 7 -> 8. A final horizontal
    # correction is covered even if the 8 kernel has already clipped x.
    _,r,_,F=atlas()
    for n in ['6c','7','7a','8','8b','8zb','9z']:
        need([u['type']for u in r[n]['triggers']]==(['cameraTargetTrigger']if n=='8zb'else []),'events '+n)
    need(r['7a']['x']==2856 and r['7a']['y']==-1672 and r['8']['y']+r['8']['height']==-1676,'low door')
    need(all(portals.box(2696,-g-6,8,6)&F for g in range(1660,1768)),'west lip')
    facts=[]
    for tag in ['main','retained']:
        v=read(P/'aqueduct'/('flow-'+tag+'.json'));rows={x[0]:x for x in v['rows']}
        need(rows[20][4]+5<2856 and rows[22][5]+6<1768 and rows[22][5]<1773 and
             rows[23][5]<1851 and rows[23][4]<3013 and rows[23][11]==0 and rows[23][1]>=21,'early 8')
        facts.append([tag,rows[20],rows[22],rows[23]])
    # The 7a→8 up transition resets speed, and does not have a high
    # landing. Allow the high 1704 slat instantly plus 3 full rises.
    need(1706+3*5<1808 and 1681+3*5<1719,'return from 7a')
    # For the red arm use only expiration by the LAST tooth. No
    # cold-room propagator is assumed during 8zb or at its entry to 8.
    need(15+9+3-10>15 and 1795000+25*4001<1899000,'red lift')
    need(7*37+2*40+23==362 and 5*37+4*40+23==368,'long')
    return dict(early=facts,red=[15,9,3,10,15,26],other=3)
def detours(w,price,wide=29,allow=True):
    result=[]
    for i,(path,before,k,b)in enumerate(w['bills']):
        n=len(path);x=b;rule='keep'
        if k=='return':
            need(n in (6,7)and path[-5:]==['6c','7','8','8b','9'],'return')
            # Do not assume new 8 prices here. Replace the old 35 only.
            x=b-35+price;rule='clean8b'
        elif n==6 and k=='head':
            need(b==362 and path[:2]==['7','8'],'first 8')
            first={'7a':21,'8b':56,'9z':24,'8zb':24}[path[2]]
            x=b-18+first+3*(path[2]=='7a');rule='first8'
        elif n==6 and k=='red':
            need(path==['7z','8z','8zb','8','8b','9'] and b==362,'red')
            x=b-23+wide;rule='redEnd'
        elif n==7 and k=='red':
            need(b==367 and (path[:3]==['6b','7z','8z'] or path[:2]==['7z','8z']),'seven')
            x=7*40+20+44+23+1;rule='departure'
        elif n==8 and b<368:
            if path[-5:]==['6c','7','8','8b','9']:
                x=8*37+36+28+23;rule='last8'
            else:
                need(path[-5:]==['8z','8zb','8','8b','9'] and
                     cert('flume')['detours']['after'][i][2]in ('red 8z','first 7'),'missing room')
                x=b+15;rule='bank'
        result.append([i,path,rule,b,x if allow else b])
    far=5*37+4*40+23 if allow else 362
    cut=min(far,min(r[-1]for r in result))
    return dict(full=result,long=far,cut=cut,lowest=[r[0]for r in result if r[-1]==cut],
         revised=sum(q!=u for _,p,k,q,u in result),total=sorted(Counter(r[2]for r in result).items()))
def merge(pay,alts):
    q=cert('arcade6')
    need(q['movement']['joint']==168 and tolls.routes(168)==q['walk'],'other paths')
    w=q['walk']
    need(w['legs']==[123,140,147,146]and w['bypass']==[700,717,724,723]and w['deep']==[700,699],'alternate inputs')
    direct=69+56+pay+120
    step=min(alts['cut']-80,direct)
    bills=[k+168+120+step for k in w['legs']]
    mid=min(bills+w['bypass']+w['deep'])
    oldBill=cert('stair5')['bill']
    need(oldBill['mid']==691 and oldBill['first6']==663 and oldBill['after9']==[710,791]and
         oldBill['lower']==2064 and oldBill['west']==2145,'base')
    z=oldBill.copy()
    z['mid']=mid;z['first9']=mid+z['first6'];z['fork']=[z['first9']+x for x in z['segment']]
    z['lower'],z['west']=[z['first9']+u for u in z['after9']]
    z['ms']=17*z['lower'];z['westMs']=17*z['west'];z['gap']=2887-z['lower']
    return dict(bill=z,straight=bills,notChanged=w['bypass']+w['deep'],rate=direct,credited=step)
def combined():
    w=topology();f=feeder()
    base=merge(35,detours(w,35,23,False))
    need(base['bill']==cert('stair5')['bill'],'counterfactual control')
    d=detours(w,43);v=merge(43,d);z=v['bill']
    need(d['cut']==368 and [z[k]for k in ('mid','first9','lower','west','ms','westMs','gap')]==
         [699,1362,2072,2153,35224,36601,815],'revenue')
    ablate=[merge(43,detours(w,43,23,False)),merge(43,detours(w,43,28)),merge(42,d),
            merge(44,detours(w,44,31))]
    need([r['bill']['mid']for r in ablate]==[691,698,698,699],'sensitivity')
    return dict(cuts={k:v for k,v in w.items()if k!='bills'},aux=f,detours=d,impact=ablate,**v)
if __name__=='__main__':
    v=combined();print(v['bill']);print(v['detours']['lowest'],v['detours']['total'])
    print(old.security(v['bill'])['checks'])
~~~~~~

<a id="src-trial-py"></a>
## trial.py

[回到本节](README.md)

~~~~~~python
"""Exploratory speed measurements on the old 8 grid. Not a proof of the moving branches."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'aqueduct'))
from channels import *
def probe():
    q=(Q8/'eight.cpp').read_text()
    q=q.replace('static bool hit(', 'int speed[200][3],banked[200][3],c[200][3],hear[200][3];\nstatic bool hit(')
    q=q.replace('g.events++;','''g.events++;
        speed[g.t][stage]=max(int(p.r),speed[g.t][stage]);
        banked[g.t][stage]=max(int(p.sr),banked[g.t][stage]);
        if(q==2)hear[g.t][stage]=max(int(p.r),hear[g.t][stage]);
        c[g.t][stage]++;''')
    q=q.replace('&&!g.handoff','').replace('&&!e->won','')
    q=q[:q.index('    cout<<int(lane)')]+"""
    for(int d=1;d<=n;d++){
        if(!c[d][0]&&!c[d][1]&&!c[d][2])continue;
        cout<<d;
        for(int k=0;k<3;k++)cout<<" "<<speed[d][k]<<":"<<banked[d][k]<<":"<<hear[d][k];
        cout<<endl;
    }
}"""
    return q
def launch(jobs):
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        p=Path(tmp)
        a=grid(p,False);b=grid(p,True)
        src=p/'t.cpp';e=p/'t'
        inc=p/'kernel.inc';inc.write_bytes(code().encode());src.write_bytes(probe().encode())
        wsl('g++','-msse4.1','-std=c++20','-O3','-I',p,src,'-o',e,capture=False)
        for m in jobs:
            t=time.monotonic()
            s,n,r=m.split(',')
            print(m,wsl(e,a,b,s,n,'393248',r,timeout=390),round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':launch(sys.argv[1:])
~~~~~~

<a id="src-verify-keel-py"></a>
## verify_keel.py

[回到本节](README.md)

~~~~~~python
"""Offline only. --full regenerates the new challenge data for comparison
from original chapter starts plus runs the direct parent's normal checker."""
from pricing import *
import kernel8,revenue,hashlib,gzip,struct
FIRST='0f508f83bb809155caab1ee80b15d85b696a9f65fa7769e910569bd9c0caa94f'
def frozen():
    need(sh(P/'stair5/certificate.json')==FIRST,'stair')
    q=cert('stair5')
    p={**q['parents'],'stair5':FIRST}
    for k,h in p.items():need(sh(P/k/'certificate.json')==h,'changed dependency '+k)
    for k in ('stair5','capstan','arcade6','aqueduct'):
        for name,h in cert(k)['files'].items():need(sh(P/k/name)==h,'edited '+name)
    need(old.security(q['bill'])==q['security'],'security replay')
    need(pulley.__file__ and Path(pulley.__file__).resolve().parent==P/'capstan','local import')
    return p
def refs():
    def order(name,q):
        file=KB/(name+'.cs')
        raw=file.read_text(encoding='utf-8-sig')
        pos=0;v=[]
        for w in q:
            i=raw.index(w,pos);v.append(1+raw.count('\n',0,i));pos=i+len(w)
        return [name,sh(file),v]
    return [
      order('Player',['public void OnTransition()', 'jumpGraceTimer = 0f;', 'forceMoveXTimer = 0f;', 'RefillDash();',
        'public bool TransitionTo(', 'ZeroRemainderY();','Speed.X = (int)Math.Round(Speed.X);']),
      order('Player',['new Hitbox(8f, 9f, -4f, -11f)', 'new Hitbox(8f, 4f, -4f, -6f)', 'private bool WallJumpCheck',
        'int num = 3;', 'DashDir.X == 0f && DashDir.Y == -1f', 'Spikes.Directions.Right',
        'flag = false;', 'num = 5;', 'private void SuperWallJump', 'varJumpTimer = 0.25f;', 'Speed.Y = -160f;']),
      order('Player',['if (Speed.Y >= 0f)','jumpGraceTimer = 0.1f;', 'varJumpTimer -= Engine.DeltaTime;',
        'wallSpeedRetentionTimer > 0f','Speed.X = wallSpeedRetained;','base.Update();',
        'MoveVExact(3);','if (Speed.Y > 0f && CanUnDuck', 'MoveH(Speed.X * Engine.DeltaTime, onCollideH);',
        'MoveV(Speed.Y * Engine.DeltaTime, onCollideV);','Collider = hurtbox;', 'component2.Check(this)',
        'level.EnforceBounds(this);']),
      order('Player',['private void NormalEnd()', 'wallSpeedRetentionTimer = 0f;', 'private int NormalUpdate()',
        'if (Speed.Y >= 0f && Math.Sign(Speed.X) != 0 - Facing)', 'MoveVExact(-i);',
        'Ducking = true;', '900f * num7 * Engine.DeltaTime','Speed.Y = Math.Min(Speed.Y, varJumpSpeed);',
        'private void ClimbBegin()', 'Speed.Y *= 0.2f;', 'private void ClimbEnd()', 'wallSpeedRetentionTimer = 0f;',
        'num = -45f;', 'private void ClimbHop()', 'Speed.Y = Math.Min(Speed.Y, -120f);']),
      order('Player',['private void DashBegin()','dashCooldownTimer = 0.2f;', 'dashRefillCooldownTimer = 0.1f;',
        'beforeDashSpeed = Speed;', 'SuperWallJump(-1);','private IEnumerator DashCoroutine()',
        'Vector2 speed = value * 240f;', 'Speed.X *= 1.2f;', 'yield return 0.15f;',
        'Speed = DashDir * 160f;', 'Speed.Y *= 0.75f;']),
      order('Player',['private Vector2 LiftBoost','else if (liftSpeed.Y < -130f)','public void Jump(bool',
        'Speed.X += 40f', 'Speed.Y = -105f;', 'Speed += LiftBoost;','private void SuperJump()',
        'Speed.X = 260f', 'Speed.X *= 1.25f;']),
      order('Input',['public static Vector2 GetAimVector','Assists.ThreeSixtyDashing','Math.Sign(value.Y)).SafeNormalize()']),
      order('Actor',['LiftSpeed = Vector2.Zero;', 'liftSpeedTimer -= Engine.DeltaTime;',
        'movementCounter.X += moveH;', 'MidpointRounding.ToEven', 'public bool MoveVExact(']),
      order('Spikes',['new Hitbox(3f, size, -3f)','new Hitbox(3f, size)','private void OnCollide(Player',
                 'case Directions.Left:', 'player.Speed.X >= 0f', 'case Directions.Right:', 'player.Speed.X <= 0f']),
      order('ZipMover',['private IEnumerator Sequence()', 'HasPlayerRider()', 'yield return 0.1f;',
                 'yield return null;', '2f * Engine.DeltaTime', 'Ease.SineIn(at)', 'MoveTo(vector);']),
      order('Platform',['public void MoveV(float moveV)','LiftSpeed.Y = moveV / Engine.DeltaTime;',
                 'public void MoveToY(float y)','MoveV(y - ExactPosition.Y);']),
      order('Solid',['public override void MoveVExact','GetRiders();','float top = Top;', 'entity.LiftSpeed = LiftSpeed;']),
      order('Level',['player.TransitionTo(playerTo, direction)','player.OnTransition();','public void EnforceBounds',
          'player.Right > (float)bounds.Right', 'player.CenterY < (float)bounds.Top'])]
def checkClock():
    def single(z):return struct.unpack('f',struct.pack('f',z))[0]
    dt=single(0.0166667)
    inc=single(dt*900)
    f=single(.25)
    k=0
    while f>0:
        k+=1;f=single(f-dt)
    need(k==15 and 15<=inc<15.001 and dt==cert('spindle')['timing']['dt'],'decay')
    V=[160]*k
    for _ in range(4):V.append(single(V[-1]-inc))
    rates=[2667]*15+[2417,2167,1917,1751]
    need(all(z*dt+2**-18<v/1000 for z,v in zip(V,rates)),'round credits')
    need(all(u*dt+2**-18<t/1000 for u,t in [(105,1751),(120,2001),(240,4001),
             (45,751),(169.706,2830),(15.001,251)]),'steps')
    need(120-8*15.001>-0.1 and 120-7*15.001>0 and 105-6*15.001>0,'brake counts')
    return dict(dt=dt,gravity=inc,lives=k,drop=V[-4:])
def inverse():
    # Mark the reverse horizon at every age. One less unit than the threshold
    # has to miss the previous target on every individual outgoing edge.
    z=[];tests=0
    for n in range(29):
        q=pulley.inverse(88,n)
        z.append([q[a] for a in pulley.states])
        for a in pulley.states:
            need(0<q[a]<=TOP,'positive cut')
            if n:
                for b,c,d in pulley.edges(a,88):
                    tests+=1
                    need(pulley.step(q[a]-1,88,a,c,d)<pulley.inverse(88,n-1)[b],'late prefix')
    need(min(z[-1])==1804820,'margin')
    return dict(tests=tests,cuts=z)
def challenge(full):
    cmd=[sys.executable,'-u',str(K8/'profiles.py')]
    subprocess.run(cmd+(['--full']if full else []),check=True,timeout=400)
    r=read(K8/'challenge.json')
    need(r['control'][1][-1]==2887 and r['accepted']==r['total']==17210,'challenge')
    return dict(inputs=r['inputs'],raw=hashlib.sha256(gzip.open(K8/'sources.gz').read()).hexdigest(),
               proof=sh(K8/'challenge.json'),minima=[x[0]for x in r['lowest']])
def fault(m):
    out={}
    def rejects(n,fn,msg):
        try:fn()
        except ValueError as e:
            need(str(e)==msg,n);out[n]=msg;return
        raise ValueError('negative did not fail '+n)
    rejects('spike off',lambda:pulse(False),'early WB')
    rejects('WB always 5',lambda:pulse(expanded=True),'early WB')
    rejects('ignore spike veto',lambda:brake(apex(spike=False)),'brake length')
    rejects('broader last passage date',lambda:transfer(43),'bound across both teeth')
    rejects('old hot high speed',lambda:transfer(base=320),'bound across both teeth')
    rejects('all phases at 130',lambda:cars(m,fast=0),'late car')
    rejects('motion two ticks earlier',lambda:cars(m,allow=13),'late car')
    rejects('free car day',lambda:cars(m,end=43),'late car')
    def cap(reason,**kw):
        v=apex(**kw)
        need(v[-1][0]<TOP,reason)
    for n,e in [('extra hold',dict(extra=1)),('ordinary 120',dict(slow=2001)),('extra read',dict(n=39)),
                ('initial +0.5',dict(start=1795000))]:
        rejects(n,lambda:cap('altitude',**e),'altitude')
    return out

def verify(write=False,full=False):
    need(__debug__,'assertions')
    if full:subprocess.run([sys.executable,str(P/'stair5/verify_stair.py')],check=True,timeout=420)
    par=frozen()
    a=refs();z=guard();t=checkClock()
    l=transfer();d=dry();i=inverse();m=ziptime();b=cars(m)
    need(d['sheet'][-1][0]==1897839 and d['sheet'][20][0]==1858345 and d['sheet'][21][0]==1861012 and
         max(s[-1]for s in d['brake'])==1870707 and
         max(q[-1]for q in b)==1897033 and l['threshold']==min(i['cuts'][-1]),'separation')
    h=revenue.combined();fees=h.pop('bill');s=old.security(fees)
    r=fault(m)
    f=ROOT/'fork1/race_resume/result.json';u=read(f)
    need(sh(f)==s['official']and u['recorded_from_start']and u['completed']and u['valid']and
       [u[k]for k in ('slot','map','side','paid_game_ticks','native_ticks_100ns')]==
       [14,'Celeste/1-ForsakenCity','A',2887,2887*170000],'prior proof')
    print('dry',d['sheet'][-1][0],'last',l['late'],'car',max(v[-1]for v in b),
          'negative',len(r),'middle',fees['mid'],flush=True)
    obs=challenge(full)
    v=kernel8.proof(m)
    need(len(v)==15 and sum('does not depend on any axioms'in s for s in v)==8,'Lean claims')
    files={k:sh(K8/k)for k in ('pricing.py','revenue.py','kernel8.py','Keel.lean','profiles.py','verify_keel.py')}
    return dict(parents=par,files=files,sources=a,clock=t,guard=z,approach=l,static=d,late=i,motor=m,
            hot=b,routes=h,negative=r,contrast=obs,logic=v,bill=fees,security=s,liveGameAdvanced=False)
if __name__=='__main__':
    write='--write'in sys.argv;proof=verify(write,'--full'in sys.argv)
    f=K8/'certificate.json'
    w=(json.dumps(proof,ensure_ascii=False,indent=1)+'\n').encode()
    if write:f.write_bytes(w)
    need(f.read_bytes()==w,'changed bytes')
    print('verified',proof['bill']['ms'],proof['bill']['westMs'],sh(f))
~~~~~~
