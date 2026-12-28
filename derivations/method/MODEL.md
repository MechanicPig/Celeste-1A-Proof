# method · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

- [adversary.py](#src-adversary-py)
- [bridges.py](#src-bridges-py)
- [cases.py](#src-cases-py)
- [challenge.py](#src-challenge-py)
- [hypothesis.py](#src-hypothesis-py)
- [morecuts.py](#src-morecuts-py)
- [outside.py](#src-outside-py)
- [pricing.py](#src-pricing-py)
- [samplecuts.py](#src-samplecuts-py)
- [trybreak.py](#src-trybreak-py)
- [verify_method.py](#src-verify-method-py)
- [window.py](#src-window-py)

<a id="src-adversary-py"></a>
## adversary.py

[回到本节](README.md)

~~~~~~python
"""Re-buy two observed counterexamples from chapter start. No synthetic players.
The fitter stays untouched and its failures are required on every check."""
from trybreak import *
def new5(x,refund):
    return 2 if x==1072 else int(x>=1070 or (x>=1066 and refund))
def supplement(i,x,q,initial):
    if i==5:return new5(x,q[4]>0)
    if i==15:return q[0]
    return initial
def queries(O,V,store=False):
    rr={s[0]:s for s in inputs()};a=rr['native'];ctrl=film(a)
    rows=[];spec=[];indices=[]
    for line,v in zip(O,V,strict=True):
        n,i,k,buttons,_,_,_=line
        if len(v)==2 or v[5]>=0:continue
        t=rr[n]
        prefix=(film(t)[:t[2][i]-40-k]+[buttons]*(k+40))[:v[6]]
        receive=ctrl[:a[2][i-1]]+prefix[t[2][i-1]:]
        # First two tests end at the intended cut, the others replay
        # the incumbent's remaining inputs exactly as recorded.
        xs=[prefix,receive,ctrl[:a[2][i]],prefix+ctrl[a[2][i]:],receive+ctrl[a[2][i]:]]
        rows.extend([req(g.sim.compress(q))|dict(player=True,rows='all')for q in xs])
        spec.append([line,[digest(x)for x in xs]])
        indices.append([len(prefix),len(receive),a[2][i]])
    with Batch()as b:
        ret=[s for p in range(0,len(rows),8)for s in b.run(rows[p:p+8])]
    receipt=[]
    for j,(line,sha) in enumerate(spec):
        n,i,k,buttons,_,_,_=line
        result=ret[5*j:5*j+5]
        def scene(z):
            return [z['room'],z['stop'],z['time']//C,z['frames'][-1][1:],take(z['player']) if z.get('player')else []]
        ends=list(map(scene,result))
        def reached(z):return z['events'][-1][1:]==['entered',ROOM[i]]
        need(reached(result[0])and reached(result[2]),'cut identity')
        for m in (3,4):
            z=result[m];h=result[m-3]
            need(z['frames'][:len(h['frames'])]==h['frames'] and z['times'][:len(h['times'])]==h['times'],'not a prefix')
        if i==15:
            need(reached(result[1]) and [e[2] for e in ends[:3]]==[2077,2071,2072]
                and ends[1][3]==ends[2][3] and ends[1][4][0]==0 and ends[2][4][0]==1,'fast 10a')
        if i==5:
            need(ends[0][2]==656 and ends[0][3][:2]==[1067,-741]and ends[0][4][4]<=0,'fifth origin')
        need(all(s[1]!='cutscene'for s in ends[3:]),'unexpected new competitor')
        receipt.append(dict(name=n,cut=ROOM[i],mask=buttons,keys=sha,dates=indices[j],ends=ends))
    check(HOME/'repairs.gz',receipt,store)
    return receipt
def rawTrials():
    O,V=json.loads(gzip.open(HOME/'break.gz','rb').read())
    need(O==offers()and len(O)==len(V)==3897,'trials')
    return O,V
if __name__=='__main__':
    a=queries(*rawTrials(),store='--write'in sys.argv)
    print([(u['cut'],u['mask'],u['ends'][1][2],u['ends'][4][:2])for u in a])
~~~~~~

<a id="src-bridges-py"></a>
## bridges.py

[回到本节](README.md)

~~~~~~python
"""Splice negative controls. Same real chapter start, only concatenate inputs.
Each replacement is checked against the actual original on identical suffix keys."""
from samplecuts import *
from window import inputs
def check_one(batch,n,k,nameA,nameB,a,b,pilot=False):
    head=[a[0],b[0]]
    pre=batch.run([dict(inputs=g.sim.compress(u),player=True,time=True,rows='last',stop_on_room=False) for u in head])
    need(all(z['events'][-1]==[fbase+len(w),'entered',ROOM[k]]and z['time']%C==0 and z['stop']=='done'
             for w,z in zip(head,pre,strict=True)),'real origin')
    suffix=b[1]
    both=batch.run([dict(inputs=g.sim.compress(w+suffix),time=True,rows='all',stop_on_room=False)for w in head])
    need(both[1]['stop']==('done' if pilot else 'cutscene') and
        (both[1]['room']=='6a' if pilot else both[1]['events'][-1][1:]==['cutscene','end_city']),'source tail failed')
    divergence=next(([i+1,x[1:],y[1:]] for i,(x,y)in enumerate(zip(
        both[0]['frames'][len(head[0]):],both[1]['frames'][len(head[1]):]))if x[1:]!=y[1:]),None)
    gA,gB=(v['time']//C for v in pre)
    bEnd=both[1]['time']//C
    attempts=[[v['stop'],v['room'],v['time']//C]for v in both]
    need(gA<gB and gA+bEnd-gB==n and divergence is not None,'cost')
    need(both[0]['stop']!='cutscene' and (not pilot or both[0]['room']!='6a'),'unexpected compatible suffix')
    return dict(enter=ROOM[k],roots=[nameA,nameB],head=[gA,gB],tail=bEnd-gB,spurious=n,attempts=attempts,
       visible=[v['frames'][-1][1:]for v in pre],details=[take(v['player']) for v in pre],
       first=divergence,keys=[digest(t)for t in [*head,suffix]])
def verify(write=False):
    inv=inputs();D={r[0]:r for r in inv}
    def row(name,k):
        if type(name)==int:
            a=g.sim.expand(gated(name,k));b=g.sim.expand(gated(name,7));need(a==b[:len(a)],'early')
            return a,b[len(a):]
        z=D[name];q=film(z);u=z[2][k];return q[:u],q[u:]
    fixed=[(2880,6,'native','d0'),(2877,8,'d334','native'),(2881,19,'d115','d803'),
           (2883,2,8668,'native'),(972,3,33168,2682),(972,4,31584,588)]
    with Batch()as b:
        outs=[check_one(b,n,k,a,c,row(a,k),row(c,k),type(c)==int)for n,k,a,c in fixed]
    for v in outs[2:]:need(v['visible'][0]==v['visible'][1],'equal display')
    need([q['attempts'][0][:2]for q in outs]==[['death','6'],['death','6b'],['done','end'],['death','3'],['death','4'],['death','3b']],'negative joins')
    check(HOME/'bridges.gz',outs,write)
    return outs
if __name__=='__main__':print([(v['enter'],v['spurious'],v['attempts'][0][0])for v in verify('--write'in sys.argv)])
~~~~~~

<a id="src-cases-py"></a>
## cases.py

[回到本节](README.md)

~~~~~~python
"""Finite falsifiers for a decomposition, NOT a search for a new TAS or proof of optimality.
No live actions, no reference input, no synthetic states. Uses the existing simulator wrapper."""
from pathlib import Path
import sys
HOME=Path(__file__).resolve().parent
sys.path.insert(0,str(HOME.parent/'quartet'))
from bank import *
from decimal import Decimal
from functools import lru_cache
from collections import defaultdict
from itertools import accumulate,chain
from concurrent.futures import ThreadPoolExecutor
LOC=ROOT/'fork1/race_resume'
ROOM='1 2 3 4 3b 5 6 6a 6b 6c 7 8 8b 9 9b 10a 11 12 12a end registered'.split()
def digest(x):return hashlib.sha256(compact(x).encode('utf8')).hexdigest()
def check(file,value,write):
    body=(compact(value)+'\n').encode('utf8')
    if write:file.write_bytes(gzip.compress(body,mtime=0))
    need(gzip.open(file,'rb').read()==body,str(file))
def unpack(s):
    m=struct.unpack('<%dH'%(len(s)//4),bytes.fromhex(s))
    need(max(m)<2048,'mask')
    return g.sim.compress([keys(k) for k in m])
def native():
    r=read(LOC/'result.json')
    need(sh(LOC/'result.json')=='ccc38646551e81f431479eced52a14a3553987b88c043a93ed386fa7122ae110'
         and r['valid']and r['completed']and r['recorded_from_start']and r['native_ticks_100ns']==2887*C
         and g.ROW==g.rows_from_receipt(ROOT/r['source']),'official')
    sf=LOC/'native_splits.tsv'
    lines=[s.split()for s in sf.read_text().splitlines()[1:]]
    need([n for n,*_ in lines]==ROOM and all(d=='0' for n,f,q,d in lines),'order')
    x=[Decimal(t)*1000/17 for n,f,t,d in lines]
    need(all(int(y)==y for y in x) and x[-1]==2887,'raw chapter clock')
    return list(map(int,x)),[int(f)for n,f,t,d in lines]
@lru_cache(None)
def inventory():
    def rd(k):return json.loads(gzip.open(H/'graft'/(k+'.gz'),'rb').read())
    A=rd('drows');W=rd('dwords')
    need(len(A)==921 and len(W)==360,'donors')
    I=get('films');U=get('words')
    sel=sorted(i for f in (H/'folios').glob('cheapB*.gz')for i,*_ in json.loads(gzip.open(f,'rb').read()))
    need(len(sel)==len(set(sel))==25076,'validation')
    # Held-out proposals: sample deterministically by ID, and cover
    # every neighbouring word pair in the opening 9 transitions.
    seen=set();chosen=[]
    for k,i in enumerate(sel):
        v=I[i];pairs={(j,v[j],v[j+1])for j in range(9)}
        if pairs-seen or k%19==0:chosen.append(i)
        seen.update(pairs)
    ids={'native':g.ROW}
    WW=list(map(unpack,W))
    for i,row in enumerate(A):ids[f'd{i}']=[WW[j]for j in row]
    work={u:unpack(U[u])for i in chosen for u in I[i][:20]}
    for i in chosen:ids[f'f{i}']=[work[u]for u in I[i][:20]]
    return ids
def request(w):
    return dict(inputs=g.join(w)+['38,R'],rows='all',time=True,stop_on_room=False)
def data(name,w,v):
    if v['stop']!='cutscene' or v['events'][-1][1:]!=['cutscene','end_city']:
        return [name,v['stop'],v['room']]
    fired=[f-fbase for f,k,x in v['events']if k=='room']
    entered=[(f-fbase,x)for f,k,x in v['events']if k=='entered']
    end=v['events'][-1][0]-fbase
    need([x for t,x in entered]==ROOM[1:-1]and len(fired)==19,'route '+name)
    need(all(t==j+40 for (t,x),j in zip(entered,fired,strict=True)),'transition')
    cuts=[0]+[t for t,n in entered]+[end]
    ts=v['times'];frames=v['frames']
    need(len(ts)==len(frames)==end and v['time']==ts[-1] and end<=len(g.sim.expand(request(w)['inputs'])),'end')
    need(all(ts[u-1]%C==0 and frames[u-1][0]==u+fbase for u in cuts[1:]),'timeline')
    need(all(ts[t-1]-ts[t-41]==40*C for t,n in entered),'transition fee')
    paid=[0]+[ts[d-1]//C for d in cuts[1:]]
    at=[frames[d-1][1:]for d in cuts[1:-1]]
    if name=='native':
        a,r=native()
        need(paid==a and [k+fbase for k in cuts[:-1]]==r[:-1],'chapter control')
    return [name,paid,cuts,at]
def run(names):
    rows=inventory()
    out=[]
    with Batch()as b:
        for i in range(0,len(names),8):
            nn=names[i:i+8]
            res=b.run([request(rows[n])for n in nn])
            out.extend(data(n,rows[n],v)for n,v in zip(nn,res,strict=True))
    return out
def film(row):
    w=inventory()[row[0]]
    raw=g.sim.expand(request(w)['inputs'])
    return raw[:row[2][-1]]
def gather(write=False):
    rows=inventory()
    names=list(rows)
    print('proposals',len(names),flush=True)
    t=time.monotonic()
    with ThreadPoolExecutor(3) as pool:
        parts=list(pool.map(run,[names[i::3]for i in range(3)]))
    lookup={r[0]:r for r in chain.from_iterable(parts)}
    data=[lookup[n]for n in names]
    print(Counter(r[1]if len(r)==3 else r[1][-1] for r in data),round(time.monotonic()-t,1),flush=True)
    check(HOME/'replays.gz',data,write)
if __name__=='__main__':gather('--write'in sys.argv)
~~~~~~

<a id="src-challenge-py"></a>
## challenge.py

[回到本节](README.md)

~~~~~~python
"""Stress the proposed seam graph against slower uncompleted prefixes.
All source indices refer to Quartet self-generated input words."""
from cases import *
from entrance_check import receipt_data
@lru_cache(None)
def quartet():
    ids,words=archive()
    R=receipt_data()
    return ids,words,R
def plan(i,m=0,k=7):
    ids,W,_=quartet()
    return [W[z] for z in ids[i][m:k]]
def gated(i,k):
    return g.join(plan(i,0,k),enter_after_last=True)
def take(p):
    dx,dy=p['DashDir']
    wm=p['wallSpeedRetentionTimer']
    return [int(p['dashAttackTimer']>0 and dx==0 and dy==-1),
            int(wm>0),p['Facing'],p['moveX'],p['wallBoostTimer'],p['wasDucking'],
            p['dashAttackTimer'],dx,dy,wm,p['wallSpeedRetained']]
def inspectOne(z,i,k):
    R=quartet()[2]
    t,x,r=R[i];q=k-3
    need(z['room']==ROOM[k]and z['stop']=='done'and z['time']==t[q]*C and z['count']==r[q]
         and z['events'][-1]==[fbase+r[q],'entered',ROOM[k]]and not z['transitioning']
         and z['frames'][-1][1:3]==x[q] and z['frames'][-1][3:]==[0,-105,'Normal',1,0],'gate')
    return take(z['player'])
def distinct(k):
    ids,W,R=quartet()
    seen={};lut=[]
    for i,row in enumerate(ids):
        j=seen.setdefault(tuple(row[:k]),i)
        need(all(R[j][l][k-3]==R[i][l][k-3]for l in range(3)),'ambiguous repeated prefix')
        lut.append(j)
    return sorted(seen.values()),lut
def group(k,I):
    out=[]
    with Batch()as b:
        for j in range(0,len(I),48):
            L=I[j:j+48]
            q=[req(gated(i,k))|dict(player=True)for i in L]
            for i,z in zip(L,b.run(q),strict=True):
                out.append([i,inspectOne(z,i,k)])
    return out
def recover(k,write=False):
    I,lut=distinct(k)
    start=time.monotonic()
    with ThreadPoolExecutor(4)as workers:
        v=list(workers.map(lambda i:group(k,I[i::4]),range(4)))
    out=sorted(chain.from_iterable(v))
    need([i for i,p in out]==I,'lost response')
    print('entered',ROOM[k],len(out),Counter(tuple(q[:2])for i,q in out),round(time.monotonic()-start,1),flush=True)
    check(HOME/f'gate{k}.gz',out,write)
def layer(k):
    I,lut=distinct(k)
    p=json.loads(gzip.open(HOME/f'gate{k}.gz','rb').read())
    need([i for i,v in p]==I,'index')
    rows=dict(p)
    return [rows[i] for i in lut]
if __name__=='__main__':
    for k in map(int,[s for s in sys.argv[1:] if s.isnumeric()]):recover(k,'--write'in sys.argv)
~~~~~~

<a id="src-hypothesis-py"></a>
## hypothesis.py

[回到本节](README.md)

~~~~~~python
"""Nominal-route price hypothesis fit to the donor study.
DO NOT use as a lower bound for the game. Even a violation by a history
that goes on to die invalidates this local inequality as stated."""
def tag(i,x,y,U,W):
    if i==2:return int(x!=540)
    if i==3:return U
    if i==4:return W
    if i==5:return 2 if x==1072 else int(x>=1066)
    if i==6:return int(x<1320)
    if i==8:return 2 if y==-1205 else int(y==-1204)
    if i==9:return int(y==-1315)
    if i==15:return int(x>=3815)
    if i==19:return int(U and x<=3897)
    return 0
PAY=[[0],[120],[265,269],[405,407],[528,529],[655,657,658],[818,825],[973],
     [1149,1157,1159],[1294,1297],[1438],[1572],[1710],[1837],[1968],[2071,2072],
     [2298],[2484],[2659],[2834,2841],[2887]]
def value(i,x,y,U=0,W=0):return PAY[i][tag(i,x,y,U,W)]
~~~~~~

<a id="src-morecuts-py"></a>
## morecuts.py

[回到本节](README.md)

~~~~~~python
"""Physical split fields for the proposed fix. Cache by raw input, not price."""
from trybreak import *
from entrance_check import gate
def ask(I):
    result=[]
    with Batch()as b:
        for j in range(0,len(I),36):
            items=I[j:j+36]
            v=b.run([req(q[1])|dict(player=True)for q in items])
            for (ix,inp,i,d,x,y),t in zip(items,v,strict=True):
                need(t['stop']=='done' and t['room']==ROOM[i]and t['time']==C*d and
                     t['events'][-1]==[fbase+t['count'],'entered',ROOM[i]],'moment')
                p=t['player']
                need(p['Position']==[x,y] and p['Speed']==[0,-105],'position')
                result.append([ix,take(p),p['wallBoostDir']])
    return result
def more(write=False):
    sources=[];keys={};refs=[]
    for row in inputs():
        a=film(row);b=[]
        for i in (5,15):
            f=row[2][i]
            seq=g.sim.compress(a[:f]);key=tuple(seq)
            k=keys.setdefault(key,len(keys))
            fact=[k,seq,i,row[1][i],*row[3][i-1][:2]]
            if k==len(sources):sources.append(fact)
            else:need(sources[k]==fact,'unstable')
            b.append(k)
        refs.append(b)
    with ThreadPoolExecutor(4)as pool:
        out=sorted(chain.from_iterable(pool.map(ask,[sources[i::4]for i in range(4)])))
    need([q[0]for q in out]==list(range(len(sources))),'order')
    check(HOME/'more.gz',dict(poses=out,refs=refs,hash=digest(sources)),write)
    for i in (5,15):print(ROOM[i],Counter((x,v[0],v[4]>0 and d>0)for (_,_,t,_,x,y),(ix,v,d)in zip(sources,out,strict=True)if t==i))
if __name__=='__main__':more('--write'in sys.argv)
~~~~~~

<a id="src-outside-py"></a>
## outside.py

[回到本节](README.md)

~~~~~~python
"""Try to break the fitted adjacent-room prices, first with the remaining
opening segments in Quartet, then with untouched input IDs from folios."""
from cases import *
from challenge import quartet,distinct,gated,inspectOne,layer,take
from hypothesis import value,PAY,tag
def first(J):
    out=[]
    with Batch()as b:
        for i in range(0,len(J),25):
            nums=J[i:i+25]
            vs=b.run([req(gated(j,3))|dict(rows='all',player=True)for j in nums])
            for j,z in zip(nums,vs,strict=True):
                earlier=[]
                for f,e,n in z['events']:
                    if e!='entered':continue
                    need(n==ROOM[len(earlier)+1]and z['times'][f-fbase-1]%C==0,'heading')
                    earlier.append([z['times'][f-fbase-1]//C,*z['frames'][f-fbase-1][1:3]])
                need(len(earlier)==3,'count')
                count=len(z['frames'])
                need(count==len(z['times'])==z['frames'][-1][0]-fbase and
                     count==z.get('count',count)and z['frames'][0][0]==fbase+1,'all rows length')
                out.append([j,earlier,inspectOne(dict(z,count=count),j,3)])
    return out
def opening(write=False):
    J,K=distinct(3);L=layer(3)
    with ThreadPoolExecutor(4)as pool:
        out=sorted(chain.from_iterable(pool.map(first,[J[i::4]for i in range(4)])))
    need([k for k,*_ in out]==J and all(s==L[k]for k,seq,s in out),'repeat')
    check(HOME/'opening.gz',out,write)
def accounts():
    rr=json.loads(gzip.open(HOME/'opening.gz','rb').read())
    _,_,R=quartet()
    J,K=distinct(3);A=layer(3);B=layer(4)
    need([k for k,*_ in rr]==J,'opening IDs')
    LUT={j:q for j,q,s in rr}
    neg=defaultdict(list);which=defaultdict(list);levels=[]
    for j,(d,x,r) in enumerate(R):
        pre=LUT[K[j]]
        need(pre[-1]==[d[0],*x[0]],'connection')
        cells=[[0,0,0]]+pre[:2]+[[m,*pt]for m,pt in zip(d,x,strict=True)]
        labels=[tag(i,xx,yy,A[j][0],B[j][1])for i,(dt,xx,yy)in enumerate(cells)]
        date=[t for t,x,y in cells]
        levels.append([j,date,labels])
        for i in range(1,len(cells)):
            a=PAY[i-1][labels[i-1]];b=PAY[i][labels[i]]
            margin=date[i]-date[i-1]+a-b
            if margin<0:
                neg[i].append([margin,j,labels[i-1],labels[i],date[i-1],date[i]])
            if date[i]<b:which[i].append([date[i],b,j])
    return levels,neg,which
if __name__=='__main__':
    if '--gather'in sys.argv:opening('--write'in sys.argv)
    v,b,c=accounts()
    print(len(v),[(i,len(t),min(t))for i,t in b.items()],[(i,len(t),min(t))for i,t in c.items()])
~~~~~~

<a id="src-pricing-py"></a>
## pricing.py

[回到本节](README.md)

~~~~~~python
"""One potential per proposed class, fixed before issuing mutation probes."""
from samplecuts import *
from window import labels
from functools import lru_cache
def corrected(i,x,y,f):
    if i==2:return int(x==538 and f[1] and f[-1]>160)
    return tag(i,x,y,f[0],f[1])
@lru_cache(None)
def full():
    E,W=getdata();L,A=labels()
    Z=[]
    for (n,d,j,x),r in zip(L,W,strict=True):
        marks=[corrected(i,*s[:2],r[i-2] if i in (2,3,4)else [A[n],0])
               for i,s in enumerate(x,1)]
        Z.append([n,d,[0]+marks+[0]])
    return Z
def training():
    v,b,c=accounts();E,W=getdata()
    _,K=distinct(3)
    xy={j:(z[1][1],z[1][2])for j,z,o in json.loads(gzip.open(HOME/'opening.gz','rb').read())}
    bad=Counter();witness=[]
    for j,d,k in v:
        x,y=xy[K[j]]
        k[2]=corrected(2,x,y,E[j])
        base=d[2]-d[1]+120
        if k[2]==0 and x==538:bad[(E[j][1],E[j][-1]>160)]+=1
        if j==8668:witness=[x,y,E[j],d,k]
    return v,dict(first=len(b[2]),unique=len({K[e[1]]for e in b[2]}),dates=sorted(Counter(x[0]for x in b[2]).items()),
            misses=len(c[2]),notFast=[[list(k),v]for k,v in bad.items()],witness=witness)
def ledger(rows):
    m={};t=Counter();miss=[];curr=Counter();L=defaultdict(set)
    for n,d,w in rows:
        for i,(x,y) in enumerate(zip(w,w[1:])):
            v=d[i+1]-d[i];r=v+PAY[i][x]-PAY[i+1][y]
            curr[i]+=1
            if not r:t[i]+=1
            if r<0:miss.append([n,i,x,y,v,r])
            L[i+1].add(y);k=(i,x,y)
            if k not in m or m[k][0]>v:m[k]=[v,n,r]
    return dict(minEdges=[list(k)+v for k,v in sorted(m.items())],counts=sorted(curr.items()),
             tight=sorted(t.items()),sizes={ROOM[i]:len(u) for i,u in L.items()},bad=miss)
def projection(Z,sig):
    value={():0};states=[]
    for i in range(20):
        nxt={}
        for n,t,k,x in Z:
            a=sig(i,n,x)if i else ()
            b=sig(i+1,n,x)if i<19 else ()
            nxt[b]=min(nxt.get(b,10**9),value[a]+t[i+1]-t[i])
        value=nxt;states.append(len(nxt))
    return [value[()],sum(states[:-1])]
def hitset(rows):
    # Each label potential >=2887-suffix on a complete word, <=prefix
    # on any reachable prefix. Missing continuations impose no lower
    # requirement. Nonnegative potentials suffice for this diagnostic.
    interval=[{}for i in range(20)]
    for n,d,w in rows:
        for i in range(1,min(20,len(d))):
            l=2887-(d[-1]-d[i]) if len(d)==21 else 0
            interval[i].setdefault((l,d[i]),n)
    B=[]
    for i in range(1,20):
        s=[]
        for (l,h),n in sorted(interval[i].items(),key=lambda q:(q[0][1],-q[0][0])):
            need(l<=h,'single film')
            if not s or s[-1][1]<l:s.append([l,h,n])
        need(len(s)==len(PAY[i])and all(a[1]<b[0]for a,b in zip(s,s[1:])),'minimum labels '+ROOM[i])
        B.append([ROOM[i],s])
    return B
~~~~~~

<a id="src-samplecuts-py"></a>
## samplecuts.py

[回到本节](README.md)

~~~~~~python
"""Retrieve missing player data at exact replayed cuts, never by writing it."""
from outside import *
from window import inputs
def setup():
    ids,W,R=quartet()
    J,K=distinct(3)
    t={j:r[1]for j,r,y in json.loads(gzip.open(HOME/'opening.gz','rb').read())}
    seen={};cases=[];expected=[]
    def raw(words,ts,x,y,k):
        s=tuple(words)
        if s not in seen:
            seen[s]=len(cases);cases.append(s);expected.append([ts,x,y,k])
        else:need(expected[seen[s]]==[ts,x,y,k],'date')
        return seen[s]
    # For Quartet, first two words may be grouped because the actual
    # final count and named gateway are checked. For entire runs,
    # sample at event index, not the proposed length of a word.
    subset={};early=[]
    for j,row in enumerate(ids):
        m=row[:2]
        terms=t[K[j]]
        if m not in subset:subset[m]=raw(gated(j,2),*terms,2)
        need(expected[subset[m]][:3]==terms,'two-room index')
        early.append(subset[m])
    full=[]
    for r in inputs():
        w=film(r)
        full.append([raw(g.sim.compress(w[:r[2][k]]),r[1][k],*r[3][k-1][:2],k)for k in (2,3,4)])
    return cases,expected,early,full
def do(qs,ex,I):
    out=[]
    with Batch()as b:
        for j in range(0,len(I),40):
            sl=I[j:j+40];vs=b.run([req(list(qs[k]))|dict(player=True)for k in sl])
            for k,v in zip(sl,vs,strict=True):
                d,x,y,i=ex[k]
                need(v['time']==C*d and v['stop']=='done' and not v['transitioning']and v['room']==ROOM[i] and
                    v['frames'][-1][1:]==[x,y,0,-105,'Normal',1,0] and
                    v['events'][-1]==[fbase+v['count'],'entered',ROOM[i]],'upright '+str((k,ex[k],v['frames'][-1])))
                out.append([k,take(v['player'])])
    return out
def save(write):
    qs,ex,early,full=setup();L=list(range(len(qs)))
    with ThreadPoolExecutor(4)as pool:
        v=sorted(chain.from_iterable(pool.map(lambda i:do(qs,ex,L[i::4]),range(4))))
    need([k for k,p in v]==L,'coverage')
    print('gates',len(L),len(set(early)),Counter(x[-1]for x in ex))
    check(HOME/'players.gz',dict(tags=digest(ex),seq=digest(qs),state=[p for k,p in v],early=early,full=full),write)
def getdata():
    d=json.loads(gzip.open(HOME/'players.gz','rb').read())
    return [d['state'][i]for i in d['early']],[[d['state'][i]for i in w]for w in d['full']]
if __name__=='__main__':save('--write'in sys.argv)
~~~~~~

<a id="src-trybreak-py"></a>
## trybreak.py

[回到本节](README.md)

~~~~~~python
"""A frozen audit challenge, not an exhaustive verifier.
Alter the last few gameplay inputs of one cut on real prefixes; stop
at exactly the next entered event. Retain every price violation."""
from pricing import *
def offers():
    need(sh(HOME/'pricing.py')=='24b7878e7699559bca77257953ef768768cdfd860854c40d2ca734920558e9aa','fitted pricing')
    info={n:w for n,d,w in full()}
    data={s[0]:s for s in inputs()};seen=set();out=[]
    for n in ['native','d0','d334','d779','d389','d797','d803','d115','d103']:
        row=data[n]
        v=film(row)
        for i in [2,3,4,5,6,8,9,15,19]:
            s=row[2][i]-40
            need(s-12>=row[2][i-1],'late')
            for k in [1,2,4,7,12]:
                for btn in ['','L','R','R,G','U','D','L,J,K','R,J,K','R,G,J,K','L,G,J,K','R,X','U,X','D,X','U,R,Z','U,L,Z']:
                    tracks=v[:s-k]+[btn]*(k+40)
                    a=digest(tracks)
                    if a in seen or tracks==v[:s+40]:continue
                    seen.add(a)
                    out.append([n,i,k,btn,row[1][i-1],info[n][i-1],a])
    return out
def chunk(group,idx):
    S={n:film(r) for r in inputs() if(n:=r[0])in {t[0]for t in group}}
    H={r[0]:r[2]for r in inputs()if r[0]in S}
    output=[]
    with Batch()as b:
        for l in range(0,len(group),24):
            block=group[l:l+24];a=[]
            for n,i,k,btn,d,j,dig in block:
                z=S[n][:H[n][i]-40-k]+[btn]*(k+40)
                need(digest(z)==dig,'input')
                a.append(z)
            def send(v):return req(g.sim.compress(v))|dict(player=True)
            res=b.run([send(x)for x in a]);redo=[];again=[]
            for h,(t,row) in enumerate(zip(res,block,strict=True)):
                i=row[1]
                date=[(f-fbase,nm)for f,e,nm in t['events'] if e=='entered']
                if len(date)>=i and date[i-1][1]==ROOM[i] and date[i-1][0]<len(a[h]):
                    redo.append(h);again.append(send(a[h][:date[i-1][0]]))
            for h,response in zip(redo,b.run(again),strict=True):res[h]=response
            for h,(t,row)in enumerate(zip(res,block,strict=True)):
                n,i,k,btn,d,j,dig=row
                dates=[(f-fbase,nm)for f,e,nm in t['events']if e=='entered']
                if [s[1]for s in dates]!=ROOM[1:i+1]or dates[-1][0]!=t['count'] or t['transitioning']or t['stop']!='done':
                    output.append([t['stop'],t['room']]);continue
                x,y=t['frames'][-1][1:3];p=take(t['player'])
                need(t['time']%C==0 and t['events'][-1][1:]==['entered',ROOM[i]],'clock')
                m=corrected(i,x,y,p);u=t['time']//C
                output.append([u,x,y,m,u-PAY[i][m],u-d+PAY[i-1][j]-PAY[i][m],t['count'],p])
    return output
def audit(O,V):
    import collections
    seen=[];bad=[];entry=[];by=Counter();pairs=set()
    for o,v in zip(O,V,strict=True):
        if len(v)==2:continue
        i=o[1];by[ROOM[i]]+=1
        pairs.add((i,o[5],v[3]));seen.append((o,v))
        if v[5]<0:bad.append((o,v))
        if v[4]<0:entry.append((o,v))
    return dict(sample=len(O),eligible=len(seen),by=sorted(by.items()),negative=len(bad),early=len(entry),
       pairs=sorted(pairs),failed=sorted(Counter((ROOM[o[1]],v[5])for o,v in bad).items()),
       first=sorted(bad,key=lambda q:q[1][5])[:3],earliest=sorted(entry,key=lambda q:q[1][4])[:3])
def gather(write):
    O=offers()
    print('trials',len(O),flush=True)
    with ThreadPoolExecutor(4)as pool:
        j=[pool.submit(chunk,O[k::4],k)for k in range(4)]
        u=[p.result() for p in j]
    V=[u[k%4][k//4]for k in range(len(O))]
    check(HOME/'break.gz',[O,V],write)
    q=audit(O,V)
    print(q['eligible'],q['negative'],q['early'],q['failed'][:10],q['first'][:1])
if __name__=='__main__':gather('--write'in sys.argv)
~~~~~~

<a id="src-verify-method-py"></a>
## verify_method.py

[回到本节](README.md)

~~~~~~python
"""Method review, not another scalar game bound. Recompute the finite
potential check even in fast mode. --replay tests causal examples;
--full regenerates all fresh simulator observations from physical inputs."""
import cases,challenge,outside,samplecuts,bridges,window,morecuts,trybreak
from adversary import *
from entrance_check import receipt_data
def obj(name):return read(P/name/'certificate.json')
def price_ledger(L):
    v=obj('stair5');a=obj('arcade6');b=v['bill']
    need(sh(P/'stair5/certificate.json')=='0f508f83bb809155caab1ee80b15d85b696a9f65fa7769e910569bd9c0caa94f'
         and all(sh(P/k/'certificate.json')==x for k,x in v['parents'].items()),'baseline')
    need([b['lower'],b['upper'],b['west'],b['gap']]==[2064,2887,2145,823],'incumbent')
    need(b['terms5']==[128]*3 and obj('siphon')['first']['parts']==[83]*4,'ties')
    z=a['walk']
    need(z['main']==[691,708,715,714]and z['bypass']==[700,717,724,723]
         and z['deep']==[700,699]and z['legs']==[123,140,147,146],'held branches')
    def middle(x):
        return min(z['main'][0]+x,z['bypass'][0]+x,*z['main'][1:],*z['bypass'][1:],*z['deep'])
    sr=[middle(t) for t in (0,1,4,8,9,30,10000)]
    need(sr==[691,692,695,699,699,699,699],'sensitivity')
    need(b['east']==[710,744,748] and b['after9']==[710,791],'tail')
    prices=[104,119,207,105,128,691,344,319,47]
    cuts=[0,1,2,4,5,6,13,16,19,20]
    qt=next(t for n,t,j,x in L if n=='native')
    n,frames=native()
    need(qt==n and sum(prices)==2064 and sum(prices[:5])==b['first6']and sum(prices[:6])==b['first9'],'partition')
    def summary(steps):
        return [min((t[j]-t[i],key)for key,t,*_ in L)for i,j in zip(steps,steps[1:])]
    groups=[[ROOM[i],ROOM[j],l,n[j]-n[i],n[j]-n[i]-l,c,key]
            for i,j,l,(c,key)in zip(cuts,cuts[1:],prices,summary(cuts))]
    ws=[]
    for x in ([0,6,13,20],cuts,list(range(21))):
        q=summary(x);ws.append([x,sum(k for k,n in q),q])
    need([e[1]for e in ws]==[2880,2869,2858],'ceiling')
    solo={}
    for i in range(1,20):
        g0,a0=min((t[i],u)for u,t,*_ in L);w,v0=min((t[20]-t[i],u)for u,t,*_ in L)
        if g0+w<2887:solo[ROOM[i]]=[g0,a0,w,v0,2887-g0-w]
    need(len(solo)==7 and sum(r[4]for r in groups)==823,'partial')
    return dict(native=qt,registered=[frames[-1],L[0][2][-1]+fbase],
        groups=groups,independent=ws,cuts=solo,midGain=sr,
        window=v['security']['throughFirstTape'],claimedGameValue=False)
def gates(L,w,rows,E):
    projection_table={}
    for n,c in [('none',0),('X',1),('XY',2),('visible',7)]:
        projection_table[n]=projection(L,lambda i,key,x:tuple(x[i-1][:c]))
    for name,fn in [('bitNotX',lambda i,n,x:tuple(x[i-1][:2])if i!=19 else (w[n],)),
               ('XYandEnd',lambda i,n,x:tuple(x[i-1][:2])+((w[n],)if i==19 else ()))]:
        projection_table[name]=projection(L,fn)
    lookup={n:k for n,t,k in rows}
    projection_table['fit']=projection(L,lambda i,n,x:lookup[n][i])
    need([a[0]for a in projection_table.values()]==[2858,2871,2881,2881,2884,2887,2887],'shape study')
    # Upper-end ceilings of a prefix potential and lower ends forced by
    # complete real suffixes give simultaneous lower bounds on label counts.
    both=rows+E;u=ledger(both)
    need(not u['bad'] and len(u['minEdges'])==45,'value conflict')
    width=hitset(both)
    need(sum(len(v)for k,v in width)==sum(map(len,PAY[1:-1]))==30,'minimal finite labels')
    need(all(PAY[j][y]-PAY[j-1][x]<=fee for j1,x,y,fee,n,margin in u['minEdges']for j in [j1+1]),'edge')
    # Reconstruct shortest paths over the actual observed labelled edges;
    # all labels in these layers are reached. No sampling in this step.
    current={0:0};exact=[]
    for i in range(20):
        h={}
        for r,x,y,c,idx,delta in u['minEdges']:
            if i==r:h[y]=min(h.get(y,9999),current[x]+c)
        exact.append([h[k]for k in range(len(h))]);current=h
    need(exact[-1]==[2887]and current[0]==min(t[-1]for _,t,_ in rows),'dual')
    # Full graph alone was used to choose the initial formula.
    baseline=[]
    for n,d,p in rows:
        b=p.copy();b[2]=int(L[len(baseline)][3][1][0]!=540)
        baseline.append([n,d,b])
    need(not ledger(baseline)['bad'],'original donors')
    return dict(projections=projection_table,potential=PAY,minimum=width,labels=u,graphValues=exact)

def revised(L,early,O,V):
    # The amended predicates are fitted to the attacks, not validated
    # on a new independent route set. Keep the original faults on disk.
    extra=json.loads(gzip.open(HOME/'more.gz','rb').read())
    marks=full()
    for (n,d,j,x),(a,b),(_,_,u)in zip(L,extra['refs'],marks,strict=True):
        for i,t in ((5,a),(15,b)):
            p=extra['poses'][t][1]
            need(supplement(i,x[i-1][0],p,u[i])==u[i],'repair regression')
    # Check the same predicates at the original 5 entrance bank.
    A=json.loads(gzip.open(D/'entrances.json.gz','rb').read())
    R=quartet()[2];ids=quartet()[0]
    map5={ids[j][:5]:new5(x,bo!=0)for j,e,x,ws,bo,m,duck,up,dr in A}
    need(len(map5)==27457 and all(map5[ids[j][:5]]==k[5]for j,t,k in early),'archive regression')
    errs=[];example=[];newpairs=set();examined=0
    for row,z in zip(O,V,strict=True):
        if len(z)==2:continue
        n,i,k,btn,d,j,_=row
        u,x,y,cl,g0,margin,raw,p=z
        out=supplement(i,x,p,cl)
        newmargin=u-d+PAY[i-1][j]-PAY[i][out]
        newpairs.add((i-1,j,out));examined+=1
        if newmargin<0:errs.append([row,z])
        if margin<0:example.append([n,ROOM[i],k,btn,d,u,x,y,cl,out,margin,newmargin])
    need(not errs and examined==1948 and len(example)==6,'fitted patch')
    return dict(retested=example,pairs=sorted(newpairs),violations=errs,independentValidation=False)
def primary(live=False,all_runs=False):
    if all_runs:
        cases.gather();window.boot()
        for n in [3,4]:challenge.recover(n)
        outside.opening();samplecuts.save(False);morecuts.more(False);trybreak.gather(False)
    L,w=labels();rows=full()
    need(len(L)==2599 and all(len(q)==4 for q in L),'collection')
    films={digest(film(q))for q in L}
    need(len(films)==2597,'duplicates')
    e,initial=training()
    need(len(e)==40251 and initial['first']==206 and initial['unique']==189 and initial['misses']==206,'stress')
    need(initial['witness'][:2]==[538,-193] and initial['witness'][3][2]==265,'first failure')
    c=price_ledger(L);v=gates(L,w,rows,e)
    O,V=rawTrials()
    if live or all_runs:
        bridges.verify(False);queries(O,V,False)
    tests=audit(O,V)
    need([tests[x]for x in ('eligible','negative','early')]==[1948,6,3],'challenge')
    r=revised(L,e,O,V)
    def readz(n):return json.loads(gzip.open(HOME/n,'rb').read())
    out=list(readz('bridges.gz'));fix=readz('repairs.gz')
    need(all(v['visible'][0]==v['visible'][1]for v in out[2:]) and
        out[0]['spurious']==2880 and out[0]['attempts'][0][:2]==['death','6'],'failure traces')
    need(Counter(v['cut']for v in fix)=={'10a':3,'5':3}and
         all(v['ends'][1][2]==2071 and v['ends'][2][2]==2072 and v['ends'][4][:3]==['10a','death',2149]
             for v in fix if v['cut']=='10a')and
         all(v['ends'][0][2]==656 and v['ends'][0][3][:2]==[1067,-741] and v['ends'][3][:2]==['5','death']
             for v in fix if v['cut']=='5'),'challenge replay')
    names=['cases.py','window.py','challenge.py','outside.py','samplecuts.py','bridges.py','hypothesis.py',
           'pricing.py','morecuts.py','trybreak.py','adversary.py','verify_method.py']
    obs=['replays','window','gate3','gate4','opening','players','bridges','more','break','repairs']
    return dict(scope='finite diagnostics only',liveGameAdvanced=False,certifiedLB=2064,upper=2887,
         sources={k:sh(p)for k,p in [('sim',g.EXE),('root',g.START),('inputs',ROOT/read(LOC/'result.json')['source']),
         ('official',LOC/'result.json'),('splits',LOC/'native_splits.tsv'),('basis',P/'stair5/certificate.json'),
         ('bank',D/'bank.py'),('entrances',D/'entrances.json.gz')]},
         files={k:sh(HOME/k)for k in names+[u+'.gz'for u in obs]},
         distinct=len(films),dates=sorted(Counter(z[1][-1]for z in L).items()),ledger=c,abstract=v,initial=initial,
         splices=out,heldRule=tests,adversarial=fix,revised=r)
if __name__=='__main__':
    z=primary('--replay'in sys.argv,'--full'in sys.argv)
    f=HOME/'audit.json'
    raw=(json.dumps(z,ensure_ascii=False,indent=1)+'\n').encode()
    if '--write'in sys.argv:f.write_bytes(raw)
    need(f.read_bytes()==raw,'reproducibility')
    print('finite audit only',z['distinct'],z['abstract']['projections'],z['heldRule']['negative'],sh(f))
~~~~~~

<a id="src-window-py"></a>
## window.py

[回到本节](README.md)

~~~~~~python
"""Separate eligibility comes only from the simulator at this physical entry.
Use no information from the successor word to assign a state to a class."""
from cases import *
def inputs():return json.loads(gzip.open(HOME/'replays.gz','rb').read())
def block(rows):
    out=[]
    with Batch()as b:
        for i in range(0,len(rows),27):
            pack=rows[i:i+27]
            pre=[dict(inputs=g.sim.compress(film(z)[:z[2][-2]]),time=True,player=True,rows='last',stop_on_room=False)
                 for z in pack]
            for (n,d,ts,x),v in zip(pack,b.run(pre),strict=True):
                need(v['stop']=='done'and not v['transitioning']and v['time']==C*d[19]
                    and v['frames'][-1][1:]==x[-1]and v['events'][-1]==[fbase+ts[19],'entered','end'],'entry')
                p=v['player']
                out.append([n,p['dashAttackTimer'],*p['DashDir'],p['Facing'],p['wallSpeedRetentionTimer'],p['wallSpeedRetained'],p['wallBoostTimer']])
    return out
def boot(write=False):
    rr=inputs();inventory()
    with ThreadPoolExecutor(3)as pool:
        v=list(pool.map(block,[rr[i::3]for i in range(3)]))
    p={r[0]:r for r in chain.from_iterable(v)}
    a=[p[z[0]]for z in rr]
    print(len(a),Counter((u>0,x,y)for name,u,x,y,*extra in a))
    check(HOME/'window.gz',a,write)
def labels():
    rows=inputs()
    v=json.loads(gzip.open(HOME/'window.gz','rb').read())
    need([s[0]for s in rows]==[p[0]for p in v],'order')
    return rows,{n:int(t>0 and x==0 and y==-1)for n,t,x,y,*extras in v}
if __name__=='__main__':boot('--write' in sys.argv)
~~~~~~
