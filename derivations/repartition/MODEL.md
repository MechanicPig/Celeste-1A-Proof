# repartition · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Frontier.lean](Frontier.lean)

- [aftergate.py](#src-aftergate-py)
- [attacks6.py](#src-attacks6-py)
- [core6.py](#src-core6-py)
- [hold.py](#src-hold-py)
- [label.py](#src-label-py)
- [mini.py](#src-mini-py)
- [observe_cuts.py](#src-observe-cuts-py)
- [onebit.py](#src-onebit-py)
- [paths.py](#src-paths-py)
- [region6.py](#src-region6-py)
- [replay.py](#src-replay-py)
- [split6b.py](#src-split6b-py)
- [strikegrid.py](#src-strikegrid-py)
- [verify_partition.py](#src-verify-partition-py)
- [windows.py](#src-windows-py)

<a id="src-aftergate-py"></a>
## aftergate.py

[回到本节](README.md)

~~~~~~python
"""The test of a gate price includes attacks on its continuation, not
just arrivals. Use original input prefixes (never a state splice)."""
from attacks6 import *
def list_cross():
    jobs={tuple(k):s for k,s in plans()}
    sub=[]
    for key,(trip,e)in unpacked('target')[0]:
        if len(trip)==3:
            need(key[0]in('door','early'),'extra protocol')
            sub.append([key,jobs[tuple(key)]])
    return sub
def noted(v):
    m=W.marks(v)
    need(len(m)>=9,'intake')
    return m[8]
def actors(inputs,write=False):
    st=many(inputs,lambda k,v:noted(v))
    print('trigger',len(st),min(r[0]for r in st),flush=True)
    save('arrivals',st,write)
    return st
def follow(key,v):
    m=W.marks(v)
    j=W.marks(v)[8]
    return [v['stop'],v['room'],v['time']//C,j,m[9]if len(m)>=10 else None]
def proposals(src,st):
    visited=set();I=[]
    tails={}
    for n in ['native','d334','d0']:
        w,c=base(n)
        tails[n]=w[c[9]:c[10]]
    # Keep all alternates and *all* prefixes that reveal an earlier
    # price. No shortcut from matching velocities, X or Y.
    for i,((key,s),row)in enumerate(zip(src,st,strict=True)):
        if row[0]>1297:continue
        prefix=g.sim.expand(s)[:row[1]]
        for n,t in tails.items():
            plan=g.sim.compress(prefix+t+['']*25)
            token=digest(plan)
            if token in visited:continue
            visited.add(token)
            I.append([[i,n],plan])
    return I
def build_bridge(write=False):
    src=list_cross()
    st=actors(src,write)
    K=proposals(src,st)
    res=many(K,follow)
    for (k,_),z in zip(K,res,strict=True):need(z[3]==st[k[0]],'not the same arrival')
    print('bridge',len(res),Counter(x[0]for x in res),min((x[4][0],i)for i,x in enumerate(res)if x[4]),flush=True)
    save('follows',[[k,z]for (k,s),z in zip(K,res,strict=True)],write)
if __name__=='__main__':build_bridge('--write'in sys.argv)
~~~~~~

<a id="src-attacks6-py"></a>
## attacks6.py

[回到本节](README.md)

~~~~~~python
"""Challenge the fitted interfaces, including the previous-room action.
Retain negative examples; a death does not contribute its final read."""
from hold import *
import strikegrid
from itertools import product
def base(k):return strikegrid.seed(k)

def plans():
    # X -> left brake and fast fall before the pillar. Include spike deaths.
    for n in ('native','d0','d334'):
        raw,c=base(n)
        for right,on in product(range(-3,12),range(0,28)):
            keys=[]
            for i in range(40):
                x='R'if i<right else (''if i< -right else'L')
                keys.append(','.join(filter(None,[x,'D'if i>=on else ''])))
            yield ['drop',n,right,on],g.sim.compress(raw[:c[7]]+keys)
    # Earlier or later horizontal dash, with and without jump. Starting
    # on the floor and cancelling a frame earlier affect Y and speed.
    for n in ('d334','native','d0'):
        raw,c=base(n)
        for gap,jump,style in product(range(6,24),range(11),['R,X','R,Z','R,D,X']):
            part=raw[:c[9]-40-gap]+[style]*5
            if jump==0:part[-1]+=',J,K'
            else:part+=['R']*(jump-1)
            yield ['door',n,gap,jump,style],g.sim.compress(part+['R,J']*76)
    # Earlier super can keep the clock but clear a different height.
    for j in range(5):
        raw,c=base('d334')
        q=raw[:c[9]-49]+['R,X']*4+['R']*j+['R,J']*60
        yield ['early','d334',j],g.sim.compress(q)
    # Change a cancelled dash while approaching the car through the lower
    # lane. Previous inventory and charge age are NOT sampled independently.
    raw,c=base('d334')
    for i,j,h in product(range(27),[0,1,2,4,6,9,12],['R,D,X','R,X','R,Z','R,U,X']):
        a=raw[:c[8]+i]+[h]*4+[h]*j+['R,G,J,K']+['R,J']*40
        yield ['car','d334',i,j,h],g.sim.compress(a)
    # Delayed upward casts at high individual states from the independent
    # panel. Test 1204/39 vs 1204/40 with a real legal antecedent if present.
    seeds={}
    for k,(t,f,r,I)in enumerate(W.west()):
        x,y,u,v,mode=r[:5]
        if y<=-1194 and t<=1159:seeds.setdefault((t,y,v,mode),k)
    for k in seeds.values():
        plan=g.join(W.west()[k][3],enter_after_last=True)
        for i,d in product(range(5),['R','R,J']):
            cmd=[str(i)+','+d] if i else []
            yield ['high',k,i,d],plan+cmd+['4,U,X','1,U','7,R','4,R','1','12,J']
def extract(r):
    z=brief(r)
    need(len(z)>=8 and z[7][0]==W.marks(r)[6][0],'aligned start')
    return [z[7:10],z[10][0]if len(z)>10 else None]
def actual(r):
    q=W.marks(r);need(len(q)==9,'last gate')
    t,f=q[8][:2]
    c=r['frames'];T=r['times']
    row=[[T[i]//C,*c[i][1:5]]for i in range(f-1,len(c)) if c[i][1] is not None]
    return [row,next(x[0]for x in row if -x[2]>=1316)]
def confirm(movies):
    # Independent room replay with exactly five choices, including both
    # first-day holds at 1294. Test the old payment as a negative check.
    m=[(k,v) for k,v in movies if k[0]=='early']
    with Batch() as b:
        R=b.run([req(v)|dict(rows='all')for k,v in m])
        stamps=[actual(r) for r in R]
        need(stamps[0][0][0]==[1294,2332,-1313,243,-105]and stamps[0][1]==1296 and
             stamps[2][0][0]==[1294,2332,-1310,251,-105]and stamps[2][1]==1298,'trigger falsifier')
        raw,c=base('d334')
        r=b.run([req(g.sim.compress(raw[:c[9]-49]+['R,X']*4+['R,J']*45+raw[c[9]:]))|dict(rows='all')])[0]
        ext=[r['stop'],r['room'],r['time']//C,[(f-fbase,n)for f,k,n in r['events'] if k=='entered'][-1]]
        need(ext[2]>=2887 or r.get('detail')!='end_city','possible full improvement')
    return dict(exact=stamps,fixedFollow=ext,raw=m[0][1])
def build(write=False):
    t=list(plans())
    print('targeted tests',Counter(k[0]for k,u in t),flush=True)
    r=many(t,lambda k,z:extract(z))
    d=confirm(t)
    print('extension',d['fixedFollow'])
    print(save('target',[[[k,v]for (k,w),v in zip(t,r,strict=True)],d],write))
if __name__=='__main__':build('--write'in sys.argv)
~~~~~~

<a id="src-core6-py"></a>
## core6.py

[回到本节](README.md)

~~~~~~python
"""Construct a small independently replayable set of physical counterexamples.
NO positive claim for arbitrary continuations. The core proves a limitation
on a stated proof language. Removing samples cannot strengthen that limitation."""
from onebit import *
from itertools import groupby
import strikegrid
def compressed(p,d,w,early=1007,late=1398):
    # For each banned OR date t choose one challenge with a right deadline
    # too early even for the OR of ALL atoms surviving the left inequality.
    # Any atom that WOULD arrive on time there must fail its own left charge.
    # Retain a left witness at the smallest such t, sufficient at all later t.
    keep={0};must={};forbidden=[]
    xs=np.array([x.g for x in p],dtype='i2')
    days=np.where(d==30000,30000,d+xs)
    first=days.min(axis=0)
    for i in [7,8,9]:
        ix=np.array([j for j,x in enumerate(p)if x.i==i])
        for t in sorted({int(xs[j])for j in ix if early<xs[j]<late and not 1177<=xs[j]<=1183}):
            # If no admissible atom reaches the reference in time, use
            # the reference as the right witness directly.
            permit=ix[first[ix]>=t]
            if len(permit)==0 or min(xs[permit])>t:k=0
            else:
                z=days[:,permit].min(axis=1).astype(np.int32)-d[:,-1]-t
                k=int(z.argmax());need(z[k]>0,'OR date possible')
            keep.add(k)
            need(d[k,-1]<30000,'open right challenge')
            hit=ix[days[k,ix]<=t+int(d[k,-1])]
            for j in hit:
                need(first[j]<t,'self certificate')
                must[j]=min(must.get(j,t),t)
            forbidden.append([t,k,len(hit)])
    # Greedy compression here is *not* an optimality claim.
    def cover(bad):
        idx=~bad[sorted(keep)].any(axis=0)
        while idx.any():
            gains=bad[:,idx].sum(axis=1)
            k=int(gains.argmax());need(gains[k]>0,'uncovered')
            keep.add(k);idx&=~bad[k]
    sel=sorted(must)
    cover(days[:,sel]<np.array([must[j]for j in sel]))
    band=(xs>early)&(xs<late)
    cover((d[:,band]<0)|(d[:,band]>d[:,-1:]))
    ans=sorted(keep)
    keys=[w[k]for k in ans]
    return dict(names=keys,single=int(band.sum()),noOR=len(forbidden),guards=len(sel),
        due=[[t,ans.index(k),c]for t,k,c in forbidden])
def make_jobs(names):
    pieces={}
    for k in names:
        if isinstance(k,list)and k[0]=='target':
            pieces[tuple(k[1])]=None
    if pieces:
        for key,r in aftergate.plans():
            if tuple(key)in pieces:pieces[tuple(key)]=r
    records=[]
    for k in names:
        stopRoom=9
        if isinstance(k,str):r=request(inventory()[k])['inputs']
        elif isinstance(k[0],int):
            r=strikegrid.offer(k)
            stopRoom=min(9,k[2])
            if k[2]<=9: # do not credit a transition never priced by the probe
                stopRoom=k[2]
        elif k[0]=='target':r=pieces[tuple(k[1])]
        elif k[0]=='ridge'and k[1]>=0:
            # Do not expand the unrelated 18900 entries.
            words=get('words');ids=get('films')[k[1]]
            r=g.join([unpack(words[x])for x in ids[:10]],enter_after_last=True)
        else:r=exp(k[0],k[1])
        records.append([k,r,stopRoom])
    return records
def prune(p,d,keys):
    # Keep only the inclusion-minimal subset under this deletion order.
    # A different order may give fewer witnesses.
    use=list(range(len(keys)))
    def success(ids):
        z=d[ids]
        a=(z>=0).all(axis=0)&(z<=z[:,-1:]).all(axis=0)
        if any(1007<k.g<1398 for k,v in zip(p,a)if v):return False
        days=all_or(p,z)[0]
        return max(days['6a'])==1007 and min(days['6c'])==1398 and min(days['6b'])==1177 and max(days['6b'])==1183
    need(success(use),'compression')
    for i in use[:0:-1]:
        small=[j for j in use if j!=i]
        if success(small):use=small
    return [keys[i]for i in use]
def core(p,d,w,write=False):
    q=compressed(p,d,w);M={str(k):i for i,k in enumerate(w)}
    keys=prune(p,d[[M[str(n)]for n in q['names']]],q['names'])
    mark=['native',['target',['door','d334',14,0,'R,X']],['target',['door','d334',9,0,'R,Z']]]
    for k in mark:
        if k not in keys:keys.append(k)
    if write:save('small',make_jobs(keys),True)
    need([r[0] for r in unpacked('small')]==keys,'minimal IDs')
    return dict(kept=keys,attempt=q)
if __name__=='__main__':
    z=core(*final_data(),write='--write'in sys.argv)
    print(len(z['attempt']['names']),z['attempt']['noOR'],z['attempt']['guards'])
    print(len(z['kept']),z['kept'])
~~~~~~

<a id="src-hold-py"></a>
## hold.py

[回到本节](README.md)

~~~~~~python
"""Stress the proposed two-way 6b separator on other physical inputs.
Source banks predate this study. They were not used to fit the OR candidates.
They overlap, so this isn't a statistical generalization result."""
from windows import *
sys.path.insert(0,str(TOP.parent/'relay6'))
import western as W
# Frozen challenge (time, z interval, x interval, all endpoints inclusive).
RANGES=[
 [1177,1254,1254,2184,2188],
 [1178,1255,1256,2190,2193],
 [1179,1257,1259,2195,2199],
 [1180,1260,1262,2201,2204],
 [1181,1263,1264,2206,2210],
 [1182,1265,1267,2212,2215],
 [1183,1268,1270,2217,2220],
 [1184,1271,1272,2222,2225]]
def frozen():
    return [[t,z,x]for t,u,v,a,b in RANGES for z in range(u,v+1)for x in range(a,b+1)]
def works(n):
    if n=='ridge':return [-1]+list(W.sources()[0])
    if n=='low':return list(range(len(W.west())))
    if n=='new':return [i for i,k in enumerate(W.west())if -k[2][1]>=1170 or k[2][2]>=370]
    raise ValueError(n)
def exp(n,k):
    if n=='low':return W.proposed(k)
    if n=='ridge':return W.tape(k)
    if n=='new':
        r=W.west()[k]
        early=g.join(r[3],enter_after_last=True)
        return early+(g.ROW[8][:8] if -r[2][1]>=1170 else ['8,R,J,K','18,R,D,X','1,R,G,J','14,R,K'])
    raise ValueError(n)

@functools.lru_cache(None)
def old(kind):
    if kind=='ridge':return {r[0]:r[-1] for r in W.unpackfile('panel')}
    return {j:r[3]for j,r in enumerate(W.unpackfile('west'))}
def measure(kind,k,r):
    q=W.marks(r)
    if kind=='ridge':
        need(len(q)==10,'standard end')
    else:
        z=W.west()[k]
        need(len(q)>=8 and q[7][0]==z[0] and q[7][2:]==z[2],'original 6b')
    # The official film is not a universal entrance. Check all previously
    # measured dates and bodies, up to the divergence of new policies.
    expected=old(kind)[k]
    need((q[5:8]==expected[:3] if kind=='new' else q[5:]==expected),('old entrance',kind,k))
    fs=r['frames'];ts=r['times']
    # Three observed room profiles. Exclude nonmatching exits, never
    # extend a trajectory past death. Final arrival at 7 stored separately.
    trip=[]
    for i in range(7,min(10,len(q)+1)):
        t,j=q[i-1][:2]
        out=None;stop=len(fs)-int(r['stop']!='done')
        for f,e,y in r['events']:
            if e=='room'and f-fbase>j:
                if y==ROOM[i+1]:
                    stop=f-fbase;out=ts[stop-1]//C
                else:stop=f-fbase-1
                break
        need(t*C==ts[j-1] and j<=stop<=len(fs),'frame')
        if i<len(q):need(out is not None and out+40==q[i][0],'room cost')
        trip.append([t,out,records(fs,ts,j,stop)])
    return [trip,q[9][0]if len(q)==10 else None]

def build(kind,write=False):
    jobs=works(kind)
    W.branches();old(kind)
    items=many([(k,exp(kind,k))for k in jobs],lambda k,v:measure(kind,k,v))
    bank={};I=[]
    for k,(j,d)in zip(jobs,items,strict=True):
        I.append([k,[bank.setdefault(compact(r),len(bank))for r in j],d])
    a=save(kind,[I,list(map(json.loads,bank))],write)
    print(kind,len(I),len(bank),a,flush=True)
if __name__=='__main__':
    roots()
    print('challenges',len(frozen()),digest(frozen()),flush=True)
    for k in sys.argv[1:]:
        if k!='--write':build(k,'--write'in sys.argv)
~~~~~~

<a id="src-label-py"></a>
## label.py

[回到本节](README.md)

~~~~~~python
"""A split or an extra bit? Try fitting a price between *two* neighbours,
not absolute date and total completion. There is no dead-sample pruning."""
from region6 import *
@functools.lru_cache(None)
def prices():
    f=load_films()
    a={}
    def ins(n,Q):
        a[str(n)]=[q[2][0][2]for q in Q]+[0]*(3-len(Q))
    for k,r in f.items():ins(k,r[7:10])
    for wave in (0,1):
        for k,r in unpacked('probe'+str(wave))[2]:
            _,n,i,_,_=k
            if i<7:continue
            ins(k,(f[n][:i]+[r])[7:10])
    for n in ('ridge','low','new'):
        I,T=unpacked(n)
        for k,r,e in I:ins([n,k],[T[z]for z in r])
    for k,(r,e)in unpacked('target')[0]:ins(['target',k],r)
    return a

def contract(p,d,w,V,U,room,labels=False):
    idx=next(j for j,v in enumerate(p)if v.i==room and v.k==-1)
    col=d[:,idx]
    need((V<=U).all(),'previous and next must agree')
    rows=np.where(col!=30000)[0]
    need((V[rows]!=30000).all()and (U[col==30000]==30000).all(),'reached')
    earliest=p[idx].g+col[rows]-U[rows]
    latest=p[idx].g+col[rows]-V[rows]
    earliest=np.maximum(earliest,0)
    # Price here can be any integer in each closed interval.
    cell=defaultdict(list)
    for j,x in enumerate(rows):cell[(int(earliest[j]),int(latest[j]))].append(w[x])
    greedy=[]
    for (l,h),I in sorted(cell.items(),key=lambda q:(q[0][1],-q[0][0])):
        if not greedy or greedy[-1][1]<l:greedy.append([l,h,I[0]])
    out=dict(room=ROOM[room],cases=len(rows),nRanges=len(cell),marginal=greedy)
    if labels:
        z=prices()
        ht=np.array([z[str(w[x])][room-7] for x in rows])
        groups=[]
        for height in sorted(set(ht.tolist())):
            J=np.where(ht==height)[0]
            l=int(earliest[J].max());u=int(latest[J].min())
            groups.append([height,len(J),l,u,w[rows[J[earliest[J].argmax()]]],w[rows[J[latest[J].argmin()]]]])
        out['height']=groups
    return out

def final_data():
    p,d,w=joint()
    a,b=material(p,['target'])
    return p,np.vstack((d,normalized(a))),w+b
def test():
    p,d,w=final_data()
    y,e,Q=all_or(p,d)
    q={t:v for v,(i,t,k)in zip(Q,e)}
    for l,r in [(1177,1398),(1183,1398),(1007,1177)]:
        z=contract(p,d,w,q[l],q[r],8 if r==1177 else 9,True)
        print(l,r,z['marginal'])
        print([(h,c,a,b)for h,c,a,b,*_ in z['height']if c>=2 or a>b][:38])
        print([x for x in z['height']if x[2]>x[3]][:3])
if __name__=='__main__':test()
~~~~~~

<a id="src-mini-py"></a>
## mini.py

[回到本节](README.md)

~~~~~~python
"""Small independent refutation core. No tables from the large sweep.
Only project helpers for reading inputs and calling the C# time interface.
The result is about scalar proof partitions, not a gameplay lower bound."""
import sys, math
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'method'))
from cases import Batch,json,gzip,fbase,req,g,C,sh,native,need,ROOM,request
inf=10**8
def histories():
    path=here/'small.gz'
    need(sh(path)=='11155b37327f8345959de374233d6b6c24858ca2b0facbcafa35c846bb60190e','edited mini')
    V=json.load(gzip.open(path))
    need(len(V)==21 and V[0][1]==request(g.ROW)['inputs']and native()[0][7:11]==[973,1159,1297,1438],'control')
    need(sh(g.START)=='fd9d2345ccf1f688e13e92a4533b4e167c0244f46f306f5d722ad2a0b1afa11a'
         and sh(g.EXE)=='1118104b54b31f896e7e9266b6f65c1b4bda05f7b8efb5a4f2808cae27aecaed','basis')
    with Batch() as sim:
        replies=sim.run([req(words)|dict(rows='all')for name,words,last in V])
    corpus=[]
    for (name,words,last),z in zip(V,replies,strict=True):
        reads=z['frames'];tm=z['times']
        need(len(reads)==len(tm) and tm[-1]==z['time'] and
             all(t-v in (0,C)for t,v in zip(tm,[0]+tm[:-1])),'clock')
        entered=[(t-fbase-1,n)for t,k,n in z['events']if k=='entered']
        out=[(t-fbase-1,n)for t,k,n in z['events']if k=='room']
        need(len(entered)>=7 and [x[1]for x in entered[:10]]==ROOM[1:min(11,len(entered)+1)],'entry alignment')
        head=tm[entered[6][0]]//C-973
        def day(j):return tm[j]//C-head
        rooms=[]
        for i in range(7,10):
            if len(entered)<i or i>last:
                rooms.append((inf,inf,[]));continue
            a=entered[i-1][0]
            high=len(reads)-1-int(z['stop']!='done')
            end=inf
            if i<len(out):
                u,n=out[i]
                need(n==ROOM[i+1]and a<u,'aligned trigger')
                high=u;end=day(u)
                if i<len(entered):need(entered[i][0]==u+40 and day(entered[i][0])==end+40,'camera')
            row=[]
            for j in range(a,high+1):
                raw,x,y=reads[j][:3]
                need(raw==j+1+fbase and x!=None,'physical')
                row.append((day(j),(x,-x,-y,y)))
            rooms.append((day(a),end,row))
        tail=day(entered[9][0]) if len(entered)>=10 and not isinstance(name[0],int) else inf
        speed=reads[entered[8][0]][1:5] if len(entered)>=9 else None
        corpus.append((rooms,tail,speed))
    return corpus

def analyze(rows):
    # Column j stores the observed date of this single checkpoint,
    # with no interpolation between adjacent reads. An unfinished
    # prefix supplies no deadline to markers it did not reach.
    shots={};viable={};choices={};norm=[None if b==inf else b-1438 for r,b,v in rows]
    for m in range(3):
        def record(k,h):
            asset=[]
            for rooms,_,_ in rows:
                a,b,s=rooms[m]
                if k==-1:u=a
                elif k==-2:u=b
                else:u=next((date for date,w in s if w[k]>=h),b)
                asset.append(u)
            shots[m,k,h]=asset
        record(-1,0);record(-2,0)
        R=rows[0][0][m][2]
        for k in range(4):
            for h in range(math.floor(R[0][1][k])+1,math.floor(max(x[k]for t,x in R))+1):
                record(k,h)
        z=[v for (i,k,h),v in shots.items()if i==m]
        viable[m]=sorted({v[0]for v in z if min(v)==v[0]and all(d is None or x-v[0]<=d for x,d in zip(v,norm))})
        # No subset of earlier predicates can protect the left charge.
        # Taking the earliest hits of ALL the others is most generous to
        # the right charge. Also test every reference date, not just
        # a sample of threshold pairs or all subsets up to some size.
        feasible=[]
        for t in range(rows[0][0][m][0],rows[0][0][m][1]+1):
            q=[v for v in z if all(x>=t for x in v)]
            if q and all(d is None or any(v[k]<=t+d for v in q) for k,d in enumerate(norm)):
                feasible.append(t)
        choices[m]=feasible
    band=[v for v in shots.values()if 1007<v[0]<1398]
    need(len(shots)==1401 and len(band)==1248,'candidate grammar')
    need(max(viable[0])==1007 and not viable[1]and min(viable[2])==1398,'single plateaux')
    need(max(choices[0])==1007 and choices[1]==list(range(1177,1184))and min(choices[2])==1398,'OR plateaux')
    return [len(shots),len(band),max(choices[0]),choices[1],min(choices[2])]
def main():
    rows=histories()
    result=analyze(rows[:19])
    need(analyze(rows)==result,'extended')
    a,b,c=[rows[j] for j in (0,19,20)]
    need([r[0][2][0]for r in (a,b,c)]==[1297,1295,1293] and
        [a[2],b[2],c[2]]==[[2332,-1315,394,-105],[2332,-1315,191,-105],[2332,-1308,312,-52]],'bit witness')
    return dict(first19=result,with2more=[a[2],b[2],c[2]],scalarGap=1398-1007-2*40,
        orGap=1398-1183-40,ifLabelOnlyAt6c=1177-1007-40)
if __name__=='__main__':print(main())
~~~~~~

<a id="src-observe-cuts-py"></a>
## observe_cuts.py

[回到本节](README.md)

~~~~~~python
"""Measurement, not a completeness claim. The 1A control and every prefix
start at the same real state. Only time stamps from 'time=True' are used.
No simulated exit state is ever reused as an entrance."""
from pathlib import Path
import sys, math, functools
TOP = Path(__file__).resolve().parent
sys.path.insert(0,str(TOP.parent/'method'))
from cases import *
import numpy as np

def path(k): return TOP/(k+'.gz')
def unpacked(k):return json.loads(gzip.open(path(k),'rb').read())
def save(k,value,write):
    raw=(compact(value)+'\n').encode('utf8')
    if write:path(k).write_bytes(gzip.compress(raw,mtime=0))
    need(gzip.open(path(k),'rb').read()==raw,('record mismatch',k))
    return sh(path(k))

def roots():
    a=read(HOME/'audit.json')
    need(sh(HOME/'audit.json')=='fab7203cd1e761678b9340905988ddb2862f569e378f8c494a3b3a7ef2fe88fd','methods')
    need(sh(HOME/'replays.gz')==a['files']['replays.gz'] and sh(HOME/'cases.py')==a['files']['cases.py'],'records')
    need(sh(g.START)=='fd9d2345ccf1f688e13e92a4533b4e167c0244f46f306f5d722ad2a0b1afa11a'
         and sh(g.EXE)=='1118104b54b31f896e7e9266b6f65c1b4bda05f7b8efb5a4f2808cae27aecaed','simulator')
    need(sh(P/'keel8/certificate.json')=='e032ba3d8a246fd03c67900fcae86d8a768fb9f4be841f359bff4f3d18148e50','current')
    p=next(z['f']for z in read(g.START)['entities']if z['type']=='Celeste.Player')
    need(p['Position']==[19,144]and p['movementCounter']==[0,0]and fbase==914,'start')
    need(native()[0]==a['ledger']['native'],'splits')
    return {str(k):sh(p)for k,p in [('sim',g.EXE),('start',g.START),('old',HOME/'audit.json'),('tapes',HOME/'replays.gz'),
        ('word',H/'folios/words.gz'),('all',H/'folios/films.gz'),('donor',H/'graft/drows.gz'),('dword',H/'graft/dwords.gz'),
        ('official',LOC/'result.json'),('control',g.MOVIE),('clock',LOC/'native_splits.tsv'),('bank',P/'quartet/bank.py'),('methods',HOME/'cases.py'),
        ('bound',P/'keel8/certificate.json')]}

@functools.lru_cache(None)
def prior():
    z=json.load(gzip.open(HOME/'replays.gz'))
    d={r[0]:r for r in z}
    need(len(d)==len(z)==2599 and list(d)[0]=='native' and all(len(r)==4 for r in z),'prior census')
    return d

# The definition is a threshold on the frame observation, not rounded pixels.
# Four increasing progress variables, read *at* entered and after body steps.
# Encode ONLY their new integer record times. A partial visit never receives a
# fictitious right endpoint. Paid time is global; 0-time records are allowed.
def records(fs,ts,start,stop):
    x,y=(19,144) if not start else fs[start-1][1:3]
    first=[math.floor(a) for a in (x,-x,-y,y)]
    edge=[a for a in first]; trace=[[],[],[],[]]
    for k in range(start,stop):
        x,y=fs[k][1:3]
        for j,v in enumerate((x,-x,-y,y)):
            if v>=edge[j]+1:
                edge[j]=math.floor(v)
                trace[j].append([edge[j],ts[k]//C])
    return [first,trace]

def brief(v,expected=None):
    ts=v['times'];fs=v['frames'];e=v['events']
    need(ts and len(ts)==len(fs)and fs[0][0]==fbase+1 and fs[-1][0]==fbase+len(ts)
        and v['time']==ts[-1] and all(t-p in (0,C)for t,p in zip(ts,[0]+ts[:-1])),'clock vector')
    start=0;trip=[];pending=None;ended=False
    for f,a,n in e:
        if a not in ('entered','room','cutscene'):continue
        stop=f-fbase
        need(start<=stop<=len(ts)and fs[stop-1][0]==f,'raw index')
        if a=='entered':
            need(pending is not None and n==ROOM[len(trip)] and stop-pending==40
                 and ts[stop-1]-ts[pending-1]==40*C,'enter')
            start=stop;pending=None;continue
        if a=='cutscene' and n!='end_city':break
        if (a=='room' and (len(trip)>=19 or n!=ROOM[len(trip)+1])):break
        need(pending is None and stop>start,'dispatch')
        trip.append([0 if not start else ts[start-1]//C,ts[stop-1]//C,
                     records(fs,ts,start,stop)])
        pending=stop
        if a=='cutscene':
            need(len(trip)==20 and stop==len(ts),'finish')
            ended=True;break
    if pending is None and len(trip)<20:
        # For a change of itinerary take only an aligned pre-dispatch
        # prefix. Death frame itself cannot be a successful probe.
        stop=len(ts)
        if v['stop']!='done':stop-=1
        bad=[f-fbase-1 for f,a,n in e if a in ('room','cutscene')and f-fbase>start]
        if bad:stop=min(stop,min(bad))
        trip.append([ts[start-1]//C if start else 0,None,records(fs,ts,start,max(start,stop))])
    if expected is not None:
        need(ended and [u for u,c,x in trip]+[trip[-1][1]]==expected,'changed real receipt')
    return trip

def many(offers,run_one,workers=4,size=10):
    def worker(i):
        out=[]
        with Batch() as b:
            for lo in range(i*size,len(offers),workers*size):
                pack=offers[lo:lo+size]
                v=b.run([req(q)|dict(rows='all') for k,q in pack])
                for j,((key,s),r)in enumerate(zip(pack,v,strict=True)):
                    out.append((lo+j,run_one(key,r)))
                if i==0 and lo%1600==0:print('replayed',lo,len(offers),round(time.monotonic()-start,1),flush=True)
        return out
    start=time.monotonic()
    with ThreadPoolExecutor(workers)as pool:
        rows=sorted(chain.from_iterable(pool.map(worker,range(workers))))
    need([k for k,v in rows]==list(range(len(offers))),'complete')
    return [r for i,r in rows]

def corpus(write=False):
    ids=inventory();p=prior()
    need(list(ids)==list(p),'order')
    def one(key,v):
        need(data(key,ids[key],v)==p[key],'frozen film '+key)
        return brief(v,p[key][1])
    tapes=many([(k,request(w)['inputs'])for k,w in ids.items()],one)
    # repeated room profiles are just a lossless compression of observations
    tab={};refs=[]
    for k,s in zip(ids,tapes,strict=True):
        refs.append([k,[tab.setdefault(compact(x),len(tab))for x in s]])
    h=save('complete',[refs,[json.loads(t) for t in tab]],write)
    print('complete',len(refs),len(tab),h,flush=True)

def load_films():
    refs,T=unpacked('complete')
    p=prior();need([n for n,r in refs]==list(p),'films')
    out={}
    for n,ids in refs:
        r=[T[k]for k in ids]
        need([x[0]for x in r]+[r[19][1]]==p[n][1]and len(r)==20,'tape')
        out[n]=r
    return out

if __name__=='__main__':
    roots()
    corpus('--write'in sys.argv)
~~~~~~

<a id="src-onebit-py"></a>
## onebit.py

[回到本节](README.md)

~~~~~~python
"""Insert a two-price 6c gate, instead of charging a vertical mark a
constant amount. Costs are tested on adjacent edges, not on total runs."""
from label import *
import aftergate

def keymarks(p,d):
    def col(name):return d[:,next(i for i,x in enumerate(p)if lname(x)==name)]
    def at(name,t):
        j=next(i for i,x in enumerate(p)if lname(x)==name)
        return np.where(d[:,j]==30000,30000,d[:,j]+p[j].g-t)
    def split(t,z,x):return np.minimum(at('6b:z>='+str(z),t),at('6b:x>='+str(x),t))
    return col('6a:z<=1080'),split, col('6c:in'),col('6c:out'),col('7:in')
def manifest():
    panel=W.unpackfile('panel');west=W.unpackfile('west');actors=unpacked('arrivals')
    m={};early=[]
    def put(k,r):
        m[str(k)]=[r[0],r[2],r[3],r[4],r[5]]
    for n,t,c,f in prior().values():put(n,[t[9],c[9]]+f[8])
    for j,(k,s,t,e,r)in enumerate(panel):
        put(['ridge',k],r[3])
    for i,(s,t,e,r,b)in enumerate(west):
        if len(r)>3:put(['low',i],r[3])
    for wave in (0,1):
        for k,_ in unpacked('probe'+str(wave))[2]:
            if k[2]>=9:m[str(k)]=m[k[1]]
    T,_=unpacked('target')
    i=0
    for k,(trip,e)in T:
        if len(trip)==3:
            r=actors[i];i+=1;put(['target',k],r)
            need(r[0]==trip[2][0] and [r[2],-r[2],-r[3],r[3]]==trip[2][2][0],'where')
            if r[0]<1297:early.append([r[0],-r[3],r[4],i-1,k])
    need(len(actors)==i,'new records')
    return m,early
def one(p,d,w,verbose=False):
    L,split,D,dispatch,seven=keymarks(p,d)
    need((L>=0).all()and (dispatch<=seven).all(),'trunk')
    N=split(1177,1254,2184);E=split(1183,1268,2220)
    need((L<=N).all()and (N<=E).all() and (E<=dispatch).all(),'OR path')
    # Prices are fixed BEFORE playing each succeeding word.
    idx=np.where(D<30000)[0]
    pe=contract(p,d,w,N,dispatch,9,False)
    manifest6,early=manifest()
    R=[manifest6[str(w[k])]for k in idx]
    need(len(R)==len(manifest6)and all(r[1]==2332 for r in R),'complete joins')
    velocity=np.array([r[3]for r in R])
    y=np.array([-r[2]for r in R])
    A=1297+D[idx]
    lower=np.maximum(A-dispatch[idx],0)
    upper=A-N[idx]
    low,hi=1293,1297
    need((lower<=hi).all()and (low<=upper).all()and (lower<=upper).all(),'price domain')
    allowedSlow=lower<=low
    allowedFast=upper>=hi
    need((allowedSlow|allowedFast).all(),'two values')
    mustSlow=~allowedFast;mustFast=~allowedSlow
    boundL=int(velocity[mustSlow].max())+1
    boundH=int(velocity[mustFast].min())
    chose=np.where(velocity>=boundH,hi,low)
    G=np.full_like(D,30000)
    G[idx]=A-chose
    need(boundL<=boundH and (L<=N).all() and (N<=G).all()and (G<=dispatch).all(),'one bit')
    clash=sorted(set(y[mustFast].tolist())&set(y[mustSlow].tolist()))
    def first(mask):
        k=int(np.where(mask)[0][0])
        return [w[idx[k]],R[k],int(lower[k]),int(upper[k])]
    test=[first(mustFast&(y==1315)),first(mustSlow&(y==1315))]
    # Additional unchanged rolls from exactly the same 6c-ready word.
    F=unpacked('follows')
    st=unpacked('arrivals')
    src=aftergate.list_cross()
    proposals=aftergate.proposals(src,st)
    need([k for k,q in proposals]==[k for k,r in F],'all continuations')
    paired=[];visited=[]
    for (i,n),(stop,room,fee,r,b)in F:
        need(st[i]==r,'actual handover')
        visited.append((i,n))
        if b is None:continue
        speed=r[4];part=b[0]-r[0]
        # Arrival at 7 includes the room camera; this prices the outgoing
        # edge. A failed attempt never witnesses an expensive suffix.
        paired.append((part,speed,i,n))
        need(part>=1438-(hi if speed>=boundH else low),'new outgoing challenge')
    need(all(u>=1438-low or v>=boundH for u,v,*_ in paired),'all proposed thresholds')
    stats=[len(st),len(early),len(F),len(paired),sorted([list(k)for k in Counter(r[0] for r in paired).items()])]
    result=dict(bit=[boundL,boundH],pair=[low,hi],count=len(idx),fast=int(mustFast.sum()),slow=int(mustSlow.sum()),
        free=int((allowedSlow&allowedFast).sum()),extrema=[first(mustSlow&(velocity==boundL-1)),first(mustFast&(velocity==boundH))],
        conflict=clash,proof=test,hit=pe,selectedCount=int((chose==hi).sum()),cheapest=min(early),new=stats,
        widths=[[34,130,80,101],[34,130,76,105]],delays=[int((x!=30000).sum())for x in (L,N,E,G,dispatch,seven)])
    if verbose:print(result)
    return result
if __name__=='__main__':one(*final_data(),True)
~~~~~~

<a id="src-paths-py"></a>
## paths.py

[回到本节](README.md)

~~~~~~python
"""Vector dominance between prospective proof cuts. Each row of the
matrix is an independent challenge, not a transition in an abstract game."""
from windows import *

def order(pp,d,idx):
    # For equal paid date compare total delay to orient ties. Interchangeable
    # order of points with identical g AND identical observed date columns
    # does not affect the minimum bottleneck. No equality of player states.
    sums=d.sum(axis=0)
    return sorted(idx,key=lambda i:(pp[i].g,int(sums[i]),i))

def parents(V):
    # i may precede j iff every row has delay[i]<=delay[j].
    n=V.shape[1]
    bits=[1<<j for j in range(n)]
    out=[v-1 for v in bits]
    seen=set()
    for row in V:
        z=row.tobytes()
        if z in seen:continue
        seen.add(z)
        if (row[1:]>=row[:-1]).all():continue
        # one intersection for all columns with the same inclusive bound
        # (via masks for each value). Applies also at the +inf sentinels.
        a=row.tolist();mask={}
        for j,w in enumerate(a):mask[w]=mask.get(w,0)|bits[j]
        u=0
        for w in sorted(mask):
            u|=mask[w];mask[w]=u
        for j,w in enumerate(a):out[j]&=mask[w]
    return out

def rev(z):
    while z:
        i=z.bit_length()-1
        yield i
        z^=1<<i

def solution(p,V,edges,metric):
    g=[getattr(k,metric)for k in p]
    need(g==sorted(g) and p[0].k==p[-1].k==-1 and p[0].i<p[-1].i,'order')
    # Exact objective, not a greedy insertion. For each width reconstruct
    # a shortest list of *obligations* under it using a second pass.
    def calc(limit,record=False):
        r=1;dist=[0];pred=[None];l=0
        for j in range(1,len(g)):
            while g[l]+limit<g[j]:l+=1
            ok=edges[j]&r&~((1<<l)-1)
            if record:
                best=min(((dist[i]+1,i)for i in rev(ok)),default=(10**6,-1))
                dist.append(best[0]);pred.append(best[1])
            if ok:r|=1<<j
        return r,pred
    lo=-1;hi=g[-1]
    while hi>lo+1:
        mid=(lo+hi)//2
        if calc(mid)[0]>>(len(g)-1):hi=mid
        else:lo=mid
    r,prev=calc(hi,True)
    no,_=calc(hi-1)
    need((r>>(len(g)-1))==1 and (no>>(len(g)-1))==0,'strict bracket')
    path=[len(g)-1]
    while path[-1]:
        i=prev[path[-1]]
        need(0<=i<path[-1]and (V[:,i]<=V[:,path[-1]]).all(),'checked hop')
        path.append(i)
    path.reverse()
    # An independent reverse check of the shorter-width cut. To cross
    # from reachable to complement inside width hi-1, some row MUST
    # decrease, not just be equal. Retain the first failing record ID.
    block=[]
    for j in range(1,len(g)):
        if no>>j&1:continue
        for i in rev(no&((1<<j)-1)):
            if g[j]-g[i]>=hi:break
            bad=V[:,i]>V[:,j];w=int(bad.argmax())
            need(bad[w],'shorter route across cut')
            block.append([i,j,w])
    return dict(optimum=hi,groups=len(path)-1,chain=[[lname(p[i]),p[i].g,p[i].b]for i in path],
                gap=max(b-a for a,b in zip(g,g[1:])),
                contact=[j for j in range(1,len(g))if g[j]-g[j-1]==hi],
                shore=sum(no>>i&1 for i in range(len(g))),forbidden=len(block),block=digest(block))

def solve(pp,d,idx):
    need(pp[0].i in (0,7) and (pp[-1].i,pp[-1].g) in ((20,2887),(10,1438))
         and pp[-1].k==-1 and (d[:,0]==0).all() and (d[0,:]==0).all(),'endpoints')
    a,b=flags(d)
    o=order(pp,d,[i for i in idx if a[i]and b[i]])
    ps=[pp[i]for i in o]
    V=np.ascontiguousarray(d[:,o])
    G=parents(V)
    return dict(retained=len(o),pairs=sum(v.bit_count()for v in G),
        **{metric:solution(ps,V,G,metric)for metric in ['b','g']})

def simple(level):
    pp,d,w=graph_input(level)
    for name,idx in [('entries',[i for i,p in enumerate(pp)if p.k==-1]),('all',range(len(pp)))]:
        q=solve(pp,d,idx)
        print(level,name,q['retained'],q['pairs'],[(q[k]['optimum'],q[k]['gap'],q[k]['groups'],q[k]['forbidden'])for k in ('b','g')])
        if name=='all':print('steps',q['b']['chain'])
if __name__=='__main__':simple(int(sys.argv[1])if len(sys.argv)>1 else 3)
~~~~~~

<a id="src-region6-py"></a>
## region6.py

[回到本节](README.md)

~~~~~~python
"""Try all *disjunctions* without enumerating 2^n sets.
Only tests scalar charges on the finite challenge matrix."""
from split6b import *

def normalized(d):
    v=np.where(d==30000,30000,d-d[:,:1]).astype('i2')
    need((v[:,0]==0).all()and(v[:,-1]>=0).all(),'local anchors')
    return v
def joint():
    p,d,w=graph_input()
    u,v,y=subset(p,d,w)
    del d
    a,b=material(p,['ridge','low','new'])
    q=np.vstack((v,a))
    return u,normalized(q),y+b

def short(p,v):
    s=paths.solve(p,v,range(len(p)))
    print('kept',s['retained'])
    for c in ('b','g'):
        a=s[c]
        print(a['optimum'],a['gap'],a['chain'],a['forbidden'])
def all_or(p,d,upto=10,first_room=7):
    # A single mark can be the first of any subset of the predicates of
    # a room. Every selected one has to pay at least t. So the first of
    # ALL eligible ones is the best possible at satisfying the right bound.
    # Scan backward in the *minimum observed date* (relative to 6a).
    l=d.min(axis=0)
    days=dict();new=[];events=[]
    for i in range(first_room,upto):
        ix=[k for k,v in enumerate(p) if v.i==i]
        grouped=defaultdict(list)
        for j in ix:grouped[int(l[j])+p[j].g].append(j)
        first=np.full(len(d),30000,dtype='i2')
        heads=[];tested=[]
        # Only need to see dates of actual first hits on control.
        for t in sorted(set(grouped)|{p[j].g for j in ix},reverse=True):
            for j in grouped[t]:
                heads.append(j)
                col=d[:,j];val=np.where(col==30000,30000,col+p[j].g)
                np.minimum(first,val,out=first)
            # Keep missing at positive infinity; 30000+2834 would
            # wrap in a signed 16-bit field for end-of-chapter cuts.
            if first[0]!=t or not (first<=d[:,-1].astype(np.int32)+t).all():continue
            # A possible selector. Keep its dates and its minimal thresholds
            # for each of four nested orientations. Simplify entry/exit too.
            atom={}
            for j in heads:
                k=p[j].k
                if k not in atom or p[j].h<p[atom[k]].h:atom[k]=j
            if -1 in atom:atom={-1:atom[-1]}
            if -2 in atom and len(atom)>1:del atom[-2]
            key=sorted(atom.values())
            m=np.full(len(d),30000,dtype='i2')
            for j in key:
                z=d[:,j];np.minimum(m,np.where(z==30000,30000,z+p[j].g),out=m)
            # Removing out is valid because every mark has an out fallback.
            need((m==first).all(),'nested detectors')
            events.append([i,t,[lname(p[j])for j in key]])
            tested.append(t)
            new.append(np.where(first==30000,30000,first-t))
        days[ROOM[i]]=sorted(tested)
    return days,events,new
if __name__=='__main__':
    p,d,w=joint()
    print(d.shape)
    short(p,d)
    a,e,q=all_or(p,d)
    print('or',a['6b'])
    print([(j,b)for i,j,b in e if i==8][:20])
    print({j:[min(r),max(r),len(r)]for j,r in a.items()})
    print('end of 6a',a['6a'][-15:],'start of 6c',a['6c'][:15])
~~~~~~

<a id="src-replay-py"></a>
## replay.py

[回到本节](README.md)

~~~~~~python
"""Regenerate each set from the saved original chapter start. No edits.
Separate processes keep legacy simulator helpers' module imports isolated."""
from pathlib import Path
import sys,subprocess,time
HERE=Path(__file__).resolve().parent
def replay():
    t=time.monotonic()
    for s in ['observe_cuts','strikegrid 0 1','hold low new ridge','attacks6','aftergate','mini']:
        script,*args=s.split()
        print('rebuilding',script,round(time.monotonic()-t,1),flush=True)
        subprocess.run([sys.executable,HERE/(script+'.py'),*args],timeout=510,check=True)
    print('replay checks finished',round(time.monotonic()-t,1),flush=True)
if __name__=='__main__':replay()
~~~~~~

<a id="src-split6b-py"></a>
## split6b.py

[回到本节](README.md)

~~~~~~python
"""Constrained synthesis at 6b. All times measured, never spliced.
A potential at H that preserves equality on the control must live
inside the closed interval from every predecessor and successor.
A disjunctive cut reads the FIRST mark, not the most convenient one."""
from hold import *
import paths
def region(pp):
    return [p for p in pp if 7<=p.i<=10 and (p.i!=10 or p.k==-1)]
def material(pp,kinds):
    # Compute only the four local stages; previous/later records are
    # retained in the original archives for direct forensic checks.
    A=region(pp)
    sets=[[p for p in A if p.i==i] for i in range(7,11)]
    rows=[];keys=[];t=0
    order=[sum(map(len,sets[:j]))for j in range(4)]
    g=np.array([p.g for p in A],dtype='i2')
    for n in kinds:
        if n=='target':
            from attacks6 import plans
            M,_=unpacked(n)
            T=[];I=[]
            for k,(r,e)in M:
                I.append([k,list(range(len(T),len(T)+len(r))),e]);T.extend(r)
            expected=[k for k,v in plans()]
        else:
            I,T=unpacked(n)
            expected=[j[0]for j in W.unpackfile('panel')] if n=='ridge' else works(n)
        need([k for k,r,e in I]==expected,'new panel IDs')
        lut={}
        m=np.full((len(I),len(A)),30000,dtype='i2')
        for l,(k,r,e)in enumerate(I):
            keys.append([n,k])
            for j,x in enumerate(r):
                if (x,j)not in lut:lut[x,j]=np.array(hits(T[x],sets[j]),dtype='i2')
                m[l,order[j]:order[j+1]]=lut[x,j]
            if e is not None:m[l,-1]=e
        m-=np.where(m==30000,0,g).astype('i2')
        rows.append(m)
    return np.concatenate(rows),keys

def subset(p,d,names):
    # Every prefix that gets as far as 6a. Keep all failures.
    marks=set(region(p))
    g=[i for i,r in enumerate(p) if r in marks]
    pick=d[:,g[0]]<30000
    return region(p),np.ascontiguousarray(d[pick,:][:,g]),[n for n,w in zip(names,pick)if w]

def setup(p,d,boundary):
    by={lname(v):j for j,v in enumerate(p)}
    a,b=map(by.get,boundary)
    idx=[i for i,v in enumerate(p)if v.i==8]
    delta=d[:,idx].T
    # absolute times for each challenge, immutable missing values
    absday=np.where(delta==30000,30000,delta+np.array([p[j].g for j in idx],dtype='i2')[:,None])
    return [p[i]for i in idx],absday,d[:,a],d[:,b]

NEAR=['6a:x>=1716','6c:z>=1316']
FAR=['6a:in','7:in']
def pairs(q,S,L,R,show=False):
    # Complete enumeration by orientations for X>= and z>= on the
    # chosen band. Predicates can be nested; a dominated late threshold
    # isn't dropped when counting different solutions.
    single=[];multi=[];totals=[]
    low=[k for k,p in enumerate(q)if p.k==0]
    high=[k for k,p in enumerate(q)if p.k==2]
    earliest=np.full(len(q),30000)
    for k,m in enumerate(S):
        earliest[k]=int(np.where(m==30000,30000,m-L).min())
    need(np.all(L<=R),'bad endpoint inequality')
    N=np.where(R!=30000)[0]
    # Prefix viability is not required to test the left inequality.
    # Missing successors automatically pass just the RIGHT inequality.
    for t in sorted(set(q[i].g for i in high+low)):
        safe=np.where(earliest>=t)[0]
        local=[k for k in safe if q[k].g==t]
        if not local:continue
        latest=R[N]+t
        pending={k:np.flatnonzero(S[k,N]>latest) for k in local}
        valid=[]
        for k in local:
            if not len(pending[k]):single.append([t,lname(q[k])])
            if q[k].k not in (0,2):continue
            # Each feasible pair must contain an atom dated exactly
            # t on the control. Avoid duplicates on same-day pairs.
            other=[i for i in safe if q[i].k==2-q[k].k and (q[k].k==2 or q[i].g!=t)]
            need(all(q[i].g>=t for i in other),'control')
            if not other:continue
            idx=N[pending[k]]
            ok=(S[np.ix_(other,idx)]<=R[idx]+t).all(axis=1)
            for j in np.array(other)[ok]:
                x,y=(k,j) if q[k].k==0 else(j,k)
                valid.append([t,q[y].h,q[x].h])
        if valid:totals.append([t,len(valid)])
        multi.extend(valid)
    if show:print('found',len(single),len(multi),totals[:14])
    return sorted(multi),single
def attack(q,S,L,R,keys,candidates):
    ix={(v.k,v.h):i for i,v in enumerate(q)}
    def evidence(L,D,R,t,gap):
        k=int(gap.argmin())
        f=lambda a:int(a[k])if a[k]!=30000 else None
        return [int((gap<0).sum()),int(gap[k]),keys[k],f(L),f(D),f(R)]
    result=[]
    for t,z,x in candidates:
        D=np.minimum(S[ix[0,x]],S[ix[2,z]])
        d=np.where(D==30000,30000,D-t)
        pre=evidence(L,D,R,t,d-L)
        post=evidence(L,D,R,t,R-d)
        result.append([t,z,x,pre,post])
    return result
def screen(p,d,w,show=False):
    result={}
    for nm,ends in [('local',NEAR),('door',FAR)]:
        q,S,L,R=setup(p,d,ends)
        a=attack(q,S,L,R,w,frozen())
        h=int((L>R).sum())
        at=next((w[i] for i in np.where(L>R)[0]),None)
        result[nm]=dict(endpoints=h,both=at,seen=len(w),passed=sum(not r[3][0]and not r[4][0]for r in a),rows=a)
        if show:print(nm,h,at,result[nm]['passed'],a[0],a[-1])
    return result
if __name__=='__main__':
    p,d,w=graph_input()
    u,v,y=subset(p,d,w);print('fit',len(y))
    z,s=pairs(*setup(u,v,NEAR),show=True)
    need(z==frozen()and not s,'frozen family')
    screen(u,v,y,True)
    for n in ('low','new','ridge'):
        if not path(n).exists():continue
        print(n)
        A,B=material(p,[n])
        screen(u,A,B,True)
~~~~~~

<a id="src-strikegrid-py"></a>
## strikegrid.py

[回到本节](README.md)

~~~~~~python
"""Counterexamples to *unconditional* date inequalities. Deliberately spend
the stock even when the control would save it. No assumption of viability."""
from observe_cuts import *
@functools.lru_cache(None)
def seed(name):
    raw=g.sim.expand(request(inventory()[name])['inputs'])
    n,t,c,a=prior()[name]
    return raw[:c[-1]],c

def moves(i,wave):
    cross,back=('L','R')if i==16 else ('R','L')
    if wave==0:
        # Independent attempts to get higher or pass a column earlier.
        for h in ['U,X',cross+',U,X',cross+',X',cross+',Z,J,K',cross+',G,J,K',cross+',J,K',
                  back+',U,X',back+',Z,J,K','D,X',cross+',D,X',cross,back]:
            yield [h]*46
    elif wave==1:
        for d in (cross,back):
            for aim in ('U',d,d+',U'):
                yield [aim+',Z']*5+[d+',J,K']*14+[d+',G,J']+[d+',G,K']*16
            yield [d+',Z,J,K']*5+[d]*6+[d+',J,K']*13+[d+',U,X']*15
            yield [d+',G,J,K']+[d+',J']*9+[d+',U,Y']*13+[d+',G,J,K']*12
            yield [d+',J,K']*4+[d+',U,X']*12+[d+',G,K']*17
    else:raise ValueError(wave)
def donor(i):
    # Smallest handoff time. Among equals prefer a distinct observed
    # position/velocity or a different input. All still original starts.
    q=prior()
    return min(q,key=lambda k: (q[k][1][i], (not i or q[k][3][i-1]==q['native'][3][i-1]), k=='native',k))
def recipes(wave):
    for i in range(20):
        code='native'if not wave else donor(i)
        raw,c=seed(code);m=c[i+1]-(40 if i<19 else 0)
        for f in range(c[i]+(0 if wave==0 else 2),m,4):
            for j,h in enumerate(moves(i,wave)):
                if raw[f:f+len(h)]!=h:yield [wave,code,i,f,j]
def offer(k):
    wave,code,i,f,j=k
    h=list(moves(i,wave))[j]
    return g.sim.compress(seed(code)[0][:f]+h)

def observe(k,v):
    wave,n,i,f,j=k
    a,c=seed(n)
    es=[(x-fbase,name)for x,t,name in v['events']if t=='entered']
    need([x for x,y in es[:i]]==c[1:i+1]and [y for x,y in es[:i]]==ROOM[1:i+1],'prefix gates')
    t=prior()[n][1][i]
    fs=v['frames'];ts=v['times']
    need(len(ts)==len(fs)and (t*C==ts[c[i]-1] if i else t==0)and f>=c[i]and ts[-1]==v['time'],'prefix times')
    # Stop the analysis *at* the trigger of the next expected room.
    # At a nonmatching departure or death, use only the preceding history.
    a0=c[i];stop=len(ts)-int(v['stop']!='done');fee=None
    for x,e,y in v['events']:
        if x-fbase<=a0 or e not in ('room','cutscene'):continue
        out=x-fbase
        if ((i<19 and e=='room' and y==ROOM[i+1])or(i==19 and e=='cutscene' and y=='end_city')):
            stop=out;fee=ts[stop-1]//C
        else:stop=out-1
        break
    stop=max(a0,stop)
    need(stop<=len(ts) and all(ts[d]-(ts[d-1] if d else 0)in(0,C) for d in range(a0,stop)),'local clock')
    need(fee is None or i<19 or fee>=2887,'faster whole: '+str(k))
    return [t,fee,records(fs,ts,a0,stop)]

def build(wave,write=False):
    L=list(recipes(wave))
    need(len(set(tuple(k) for k in L))==len(L),'request keys')
    data=many([(k,offer(k))for k in L],observe)
    # Keep one real adversary for every distinct measured prefix for
    # this donor, room and wave. No state merging in the game.
    uniq={};dups=Counter()
    for k,r in zip(L,data,strict=True):
        m=(k[1],k[2],compact(r))
        uniq.setdefault(m,[k,r]);dups[uniq[m][0][2]]+=1
    h=save('probe'+str(wave),[len(L),digest(data),list(uniq.values())],write)
    print('wave',wave,len(L),len(uniq),h,flush=True)
if __name__=='__main__':
    roots()
    for a in sys.argv[1:]:
        if a.isdigit():build(int(a),'--write'in sys.argv)
~~~~~~

<a id="src-verify-partition-py"></a>
## verify_partition.py

[回到本节](README.md)

~~~~~~python
"""Method review. Does not call the game. Does NOT raise the 2072 bound.
Default: oracle check of the reduced core, plus all stored measurements.
--full: also regenerate every corpus from the same chapter start.
--write: maintenance only, writes report not input fixtures."""
from core6 import *
import mini, replay, re,subprocess
LEAN=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
def check_lean():
    src=TOP/'Frontier.lean'
    t=src.read_text(encoding='utf-8')
    names=re.findall('^theorem (\\w+)',t,re.M)
    z=subprocess.run([LEAN,'-DwarningAsError=true',src],capture_output=True,text=True,encoding='utf-8',timeout=65,check=True)
    a=z.stdout.strip().splitlines()
    need(len(a)==len(names)==12 and not z.stderr,'Lean')
    for key,row in zip(names,a):
        need(row.startswith("'Frontier."+key+"'")and 'ofReduceBool'not in row and 'sorryAx'not in row,'declaration')
        if key.endswith('Check')or key=='firstOf':need('does not depend on any axioms'in row,'closed')
    return a

def optim(p,d):
    simple=paths.solve(p,d,range(len(p)))
    days,ev,v=all_or(p,d,p[-1].i,p[0].i)
    a,b=flags(d)
    take=np.where(a&b)[0][:-1]
    good=defaultdict(set)
    for j in take:good[ROOM[p[j].i]].add(p[j].g)
    extra=[]
    for n,T in days.items():
        need(good[n]<=set(T),('OR must include singleton',n))
        extra.append([n,len(good[n]),len(T),sorted(set(T)-good[n])])
    # Sufficient to attain the bottleneck: try the retained singletons
    # and the pointwise earliest admissible disjunction at each date.
    # This DOES NOT assume that earlier is always better at an interface.
    atom=[p[i]for i in take]+[Point(i,-3,'|'.join(k),t,t-40*i) for i,t,k in ev]+[p[-1]]
    A=np.column_stack([d[:,take],np.stack(v).T,d[:,-1]])
    combo=paths.solve(atom,A,range(len(atom)))
    for bnd in [simple,combo]:
        for m in ('b','g'):
            u=bnd[m]
            need(u['chain'][0][1]==p[0].g and u['chain'][-1][1]==p[-1].g and u['optimum']==u['gap'],'unmatched bottleneck')
            # The graph check and the largest forbidden interval agree.
    return dict(single=simple,unions=combo,extra=extra,possible=days,earliest=ev)

def whole():
    s=[]
    for l in (0,1,2,3):
        p,d,w=graph_input(l)
        need(d.dtype==np.int16 and np.all((d==30000)|((d>=-2887)&(d<6000))),'numeric')
        q=optim(p,d) if l==3 else dict(single=paths.solve(p,d,range(len(p))))
        r=q['single']
        s.append([len(w),r['retained'],r['b']['optimum'],r['g']['optimum']])
    need(s==[[922,4277,109,189],[2599,3315,109,189],[6133,1500,119,199],[11085,1324,191,271]],'progression')
    need(len(p)==8355 and len(q['possible']['12a'])==14 and len(q['possible']['end'])==3,'late arrivals')
    doors=paths.solve(p,d,[j for j,z in enumerate(p)if z.k==-1])
    need([doors['b']['optimum'],doors['g']['optimum'],q['unions']['b']['optimum'],q['unions']['g']['optimum']]
          ==[345,465,111,151],'door/OR')
    need([[k,v]for k,_,_,v in q['extra']if v]==[['3',list(range(281,288))],['5',[658,661,664,665,666]],
            ['6b',list(range(1177,1185))],['10a',[2077]]],'transfer')
    return dict(candidates=len(p),waves=s,entrances=doors,**q),subset(p,d,w)
def arm(key):
    x=key['rows']
    return dict(n=key['seen'],endpointFails=key['endpoints'],example=key['both'],viable=key['passed'],
       left=min(x,key=lambda v:v[3][1]),right=min(x,key=lambda v:v[4][1]),
       passed=[r[:3]for r in x if r[3][0]==0==r[4][0]])
def check_span(p,d,expect):
    h=optim(p,d)
    f=h['single'];r=h['unions']
    need([f['b']['optimum'],f['g']['optimum'],r['b']['optimum'],r['g']['optimum']]==expect,'regional bottleneck')
    return h
def region(data,write):
    p,d,w=data
    need(sh(P/'relay6/panel.gz')=='d5da27e2c62137af9e8b804d047d24df47f3d378e9897d59b762b4982e7d3e4d'and
         sh(P/'relay6/west.gz')=='b431bf32b75c1ecb474b7a0a4520f0116e5b34311c55efd3e0d12f7d4f0f2e8d','separate archives')
    need(len(w)==8290 and len(p)==1402,'aligned observations')
    z,s=pairs(*setup(p,d,NEAR))
    need(not s and z==frozen()and digest(z)=='5628a85cdfde21623a192b2b59f9346321922f8c418a1cfc89e361fa74737c3e','fit')
    detail={}
    M=[];Y=[]
    for n,num,local,door in [('base',8290,82,82),('ridge',18901,0,82),('low',18909,0,82),('new',3703,0,82),('target',5623,0,60)]:
        v,y=(d,w)if n=='base'else material(p,[n])
        need(len(y)==num,'cohort')
        detail[n]=a={h:arm(b)for h,b in screen(p,v,y).items()}
        need([a['local']['viable'],a['door']['viable']]==[local,door],n)
        need(not a['door']['endpointFails'],'anchors')
        M.append(normalized(v));Y.extend(y)
    need(detail['ridge']['local']['endpointFails']==1255 and detail['low']['local']['endpointFails']==1,
        'disproved intermediate cuts')
    test0=check_span(p,np.vstack(M[:-1]),[211,291,130,170])
    joint=np.vstack(M);del M
    test=check_span(p,joint,[311,391,175,215])
    need(test['possible']=={'6a':list(range(973,985))+[1007],'6b':list(range(1177,1184)),'6c':[1398]},'finite dates')
    u=one(p,joint,Y)
    need(u['bit']==[326,390]and u['conflict']==[1315]and u['count']==27933 and
        u['new']==[1712,425,2658,414,[[141,392],[154,22]]],'bit')
    need(len(u['hit']['marginal'])==2 and int(max(map(max,u['widths'])))==130,'witness')
    z=core(p,joint,Y,write=False)
    need(len(z['kept'])==21 and z['attempt']['single']==1248,'compression')
    t=unpacked('target')[1]
    need(t['fixedFollow']==['death','6c',1424,[1396,'6c']] and [j for r,j in t['exact']]==[1296,1297,1298,1299,1300],'jump comparison')
    return dict(cohorts=detail,restricted=test0,refined=test,twoLabels=u,exclusion=z,
          newSuper=t['exact'],follow=t['fixedFollow'],total=len(Y),markers=len(p)-1)
def write_or_read(write):
    root=roots()
    if '--full'in sys.argv:replay.replay()
    a=check_lean()
    reduced=mini.main()
    print('Lean/core',len(a),reduced,flush=True)
    q,base=whole()
    print('global profiles',q['waves'],flush=True)
    local=region(base,write)
    print('regional refinement',local['total'],local['twoLabels']['bit'],flush=True)
    report=dict(kind='finite falsification / partition minimax, not a new time bound',
        liveGameAdvanced=False,coveredAllLegalPaths=False,retainedLB=2072,nativeUpper=2887,
        roots=root,sources={x.name:sh(x)for x in sorted(TOP.iterdir())if x.suffix in ('.py','.lean','.gz')},
        core=reduced,lean=a,globalProbe=q,local=local)
    f=TOP/'report.json'
    text=(json.dumps(report,ensure_ascii=False,indent=1)+'\n').encode()
    if write:f.write_bytes(text)
    need(f.read_bytes()==text,'report diff')
    print('repartition',sh(f))
if __name__=='__main__':write_or_read('--write'in sys.argv)
~~~~~~

<a id="src-windows-py"></a>
## windows.py

[回到本节](README.md)

~~~~~~python
"""Which *positions* could ever be independent proof boundaries?
This is a test on genuine histories. NOT a lower bound on a run."""
from observe_cuts import *
from collections import namedtuple
from bisect import bisect_left
Point=namedtuple('Point','i k h g b')
def lname(p):
    if p.k==-3:return p.h
    if p.i==20:return 'end_city'
    return ROOM[p.i]+(':'+('in' if p.k==-1 else 'out') if p.k<0 else
                 ':'+['x>=','x<=','z>=','z<='][p.k]+str(p.h if p.k%2==0 else -p.h))
def points(ref):
    # All integer levels strictly beyond the official starting observation
    # attained by dispatch. An internal mark on the last body read counts.
    for i,(a,b,(start,trace))in enumerate(ref):
        yield Point(i,-1,0,a,a-40*i)
        inside=[]
        for k,r in enumerate(trace):
            z=start[k]
            for edge,day in r:
                for h in range(z+1,edge+1):
                    inside.append(Point(i,k,h,day,day-40*i))
                z=edge
        yield from sorted(inside,key=lambda p:(p.g,p.k,p.h))
        if i<19:yield Point(i,-2,0,b,b-40*i)
    yield Point(20,-1,0,b,b-40*19)

def hits(row,spec):
    a,b,(start,trace)=row
    out=[]
    # Integer levels on the displayed coordinate, no inference about
    # subpixel occupancy or player state. Include dispatch as a fallback.
    for p in spec:
        if p.k<0:t=a if p.k==-1 else b
        elif start[p.k]>=p.h:t=a
        else:
            r=trace[p.k];j=bisect_left(r,[p.h])
            t=r[j][1] if j<len(r)else b
        out.append(t if t!=None else 30000)
    return out
def graph_input(level=3):
    # 0 native+d*, 1 + f*, 2 + local pulses, 3 + second wave.
    f=load_films()
    Pts=list(points(f['native']))
    prior_t=np.array([p.g for p in Pts],dtype=np.int16)
    group=[[j for j,p in enumerate(Pts) if p.i==i]for i in range(20)]
    S=[slice(js[0],js[-1]+1)for js in group]
    proto=[Pts[s]for s in S]
    keys=[k for k in f if level or not k.startswith('f')]
    taps=[]
    for wave in range(max(level-1,0)):
        taps+=unpacked('probe'+str(wave))[2]
    d=np.full((len(keys)+len(taps),len(Pts)),30000,dtype=np.int16)
    bank={}
    def cached(i,row):
        k=(i,id(row))
        if k not in bank:bank[k]=hits(row,proto[i])
        return bank[k]
    for r,name in enumerate(keys):
        for i,row in enumerate(f[name]):d[r,S[i]]=cached(i,row)
        d[r,-1]=f[name][-1][1]
    names={k:j for j,k in enumerate(keys)}
    for r,(z,w)in enumerate(taps,len(keys)):
        wave,n,i,u,m=z
        need(w[0]==f[n][i][0],'probe start')
        d[r,:S[i].start]=d[names[n],:S[i].start]
        d[r,S[i]]=cached(i,w)
        if i==19 and w[1]!=None:d[r,-1]=w[1]
        keys.append(z)
    need((d[0]==prior_t).all() and (d[:,0]==0).all() and (d[:,-1]>=2887).all(),'control matrix')
    # Missing +infinity is comparable to itself; do NOT subtract reference
    # time from it. This matrix is used to reject when pricing every prefix.
    miss=d==30000
    d-=prior_t
    d[miss]=30000
    return Pts,d,keys

def flags(d):
    return d.min(axis=0)>=0, (d<=d[:,-1:]).all(axis=0)
def quick(level=3):
    pp,d,w=graph_input(level);a,b=flags(d);ok=a&b
    print('histories/marks/feasible/profiles',len(w),len(pp),sum(ok),len(set(d[:,i].tobytes() for i in np.where(ok)[0])))
    cnt=Counter()
    for r in range(20):
        ix=[j for j,p in enumerate(pp)if p.i==r]
        valid=[pp[i].b for i in ix if ok[i]]
        print(ROOM[r],len(ix),str(ok[ix[0]])[0],len(valid),len(set(valid)),(min(valid),max(valid))if valid else None)
    v=[p for i,p in enumerate(pp)if ok[i]]
    gap=sorted([(y.b-x.b,lname(x),lname(y))for x,y in zip(v,v[1:])], reverse=True)
    print(gap[:7])
if __name__=='__main__':quick(int(sys.argv[1])if len(sys.argv)>1 else 3)
~~~~~~
