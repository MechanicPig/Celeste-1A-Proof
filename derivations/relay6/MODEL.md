# relay6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Relay.lean](Relay.lean)

- [allgates.py](#src-allgates-py)
- [before.py](#src-before-py)
- [duals.py](#src-duals-py)
- [evidence.py](#src-evidence-py)
- [kernel.py](#src-kernel-py)
- [Proof.inc](#src-proof-inc)
- [schedule.py](#src-schedule-py)
- [spans.py](#src-spans-py)
- [vault.py](#src-vault-py)
- [verify_relay.py](#src-verify-relay-py)
- [western.py](#src-western-py)

<a id="src-allgates-py"></a>
## allgates.py

[回到本节](README.md)

~~~~~~python
"""Complete the lower part of the 6b gate audit. Earlier counts intentionally unchanged."""
from duals import *
from vault import above
def more(write):
    allw=west()
    I=[i for i,s in enumerate(allw)if s[2][1]>-1194]
    with ThreadPoolExecutor(4)as pool:
        P=sorted(chain.from_iterable(pool.map(atgate,[I[j::4]for j in range(4)])))
    need(I==[t for t,p in P],'more')
    check(BASE/'rest.gz',P,write)
def catalog():
    v=unpackfile('duals');p=unpackfile('rest')+[[i,q]for i,q,a,b in v]
    return sorted(p)
def stat():
    d=defaultdict(list);W=west()
    for i,p in catalog():
        t,r,v,z=W[i]
        x,y,u,b,s=v[:5]
        d[s,b==-170,p['varJumpTimer']>0,tuple(round(v)for v in p['DashDir']),p['Engine.FreezeTimer']>0].append((i,-y,-b,p['dashAttackTimer']))
    for k,A in d.items():print(k,len(A),max(b for i,b,v,w in A),max(v for i,b,v,w in A),sorted(set(round(w,3)for i,b,v,w in A))[:12])
if __name__=='__main__':
    if '--more'in sys.argv:more('--write'in sys.argv)
    stat()

def verifyAll():
    from before import rise
    d=defaultdict(list);late=Counter();D=Counter();ready=defaultdict(list)
    W=west();Z=catalog()
    need([i for i,q in Z]==list(range(len(W))) and len(Z)==18909,'catalog order')
    need((1149+54)*S+pref(U2,20)<75210000 and rise(36)<54*S and (1171+27+50)<1253,'low')
    def buy(z,s,b):
        need(z*S+pref(s,20)<=72336207,'rate')
        return min((t+u+1+(17 if u==16 else 20)for t in range(b,len(s)+1)for u in range(16,21)
               if z*S+pref(s,t)+pref(U2,u)>=75210000),default=999)
    for i,p in Z:
        t,f,v,r=W[i];x,y,u,vy,m=v[:5];g=-y
        need(x==2012 and p['Position']==[x,y]and p['movementCounter']==[0,0] and 1128<=g<=1205 and
             p['Speed']==[u,vy] and p['jumpGraceTimer']==0 and p['Dashes']==1 and p['hopWaitX']==0 and
             p['Engine.FreezeTimer']==0 and p['wallSpeedRetentionTimer']<=0 and p['wallBoostTimer']<=0 and
             p['varJumpTimer']<=.2,'entrance')
        price0=999
        if m=='Dash' and vy==-170:
            k=round((.3-p['dashAttackTimer'])*60);a=above(k);ymax=g*S+pref(a,20)
            need(1<=k<=10 and abs(p['dashAttackTimer']-(.3-k*.0166667))<.000001 and
                p['DashDir'][1]<-.70 and p['DashDir'][0]>.70 and p['varJumpTimer']<=(11-k)/60,'age')
            price0=buy(g,a,11-k)
            d[k].append([g,ymax,price0,t])
            group='diagonal'
        elif p['varJumpTimer']>0:
            need(g<=1149 and vy>=-105,'variable')
            group='variable'
        elif g<=1171:
            need(vy>=-90,'low')
            group='low'
        else:
            need(m=='Normal' and p['DashDir'][1]<-.70 and p['DashDir'][0]>.70 and vy>=-85,'normal')
            price0=price(g,-vy);group='high'
        need(price0!=None,'unresolved')
        D[group]+=1
        if price0<999:
            need(t+price0>=1194,'underpayment')
            late[t+price0]+=1
            ready[(g,-vy,price0)].append([t,i])
        else:late['excluded']+=1
    need(late[1194]==183 and late['excluded']==17625,'histogram')
    return dict(gates=len(Z),kinds=sorted(D.items()),noWest=late.pop('excluded'),dates=sorted(late.items()),
      diagonal=[[k,len(a),max(z[0]for z in a),max(z[1]for z in a),min(z[2]for z in a)]for k,a in sorted(d.items())],
      nonempty=[[list(key),len(a),min(a)]for key,a in sorted(ready.items())])

def witnesses(write):
    # Re-query all tight cases with every physical frame available. The
    # goal is a pre-update support, not a closest-approach distance.
    jobs=[];wanted=[]
    for i,p,a,b in unpackfile('duals'):
        for style,rec in [(-1,a),(85041,b)]:
            if rec[-1]and rec[-1][0][0]==price(-rec[0][3],-rec[0][5]):
                jobs.append((i,style));wanted.append(rec)
    need(len(jobs)==342,'receivers')
    west();branches()
    def take(v):
        p=scan(v);n=p[-1][0][0];g,k=p[0][:2]
        q=[]
        for j in range(k,k+n+8):
            if v['times'][j]==v['times'][j-1]:continue
            f=v['frames'][j][1:]
            q.append(f)
            if len(q)==n+1:break
        need(len(q)==n+1 and q[-1][-1] and v['times'][j]==(g+n+1)*C,'real support')
        need(q[0][4]=='Normal' and q[1][4]=='Dash' and q[2][3]==-240 and
             all(r[4]in ('Normal','Dash')and 2011.5<r[0]<2080.5 and r[1]<-1127.5 for r in q[:-1])and
             q[-2][3]>=0 and q[-2][0]<2043.5 and q[-2][0]>2020.5,'actual corridor')
        return [p,q]
    data=parallel(jobs,lambda v:paid(*v),take,3)
    need([p for p,q in data]==wanted,'actual tapes')
    check(BASE/'tight.gz',[[list(k),q]for k,(p,q)in zip(jobs,data,strict=True)],write)
~~~~~~

<a id="src-before-py"></a>
## before.py

[回到本节](README.md)

~~~~~~python
"""From the floor behind the low pillar to the horizontal hyper on the middle slat.
Enumerate timing upper bounds only: first jump, U, face kick and airborne R."""
from vault import *
def walk(n,u=225000):
    return sum(max(90000,u-i*4330)+3 for i in range(n))
def startx(a):return 1700*S+S//2+walk(a)
def rise(q):
    # Unassisted vertical height after q WB reads. Above 40, full gravity.
    z=0;v=160000
    for i in range(q):
        if i>=15:v=coast(v)
        z+=v+2
    return z
def heads():
    for a in range(1,49):
        x=startx(a);z=1040*S+600+pref(J,a)
        for k in range(1,17):
            # First overhead corner below the face (1078), reached by U10.
            t=a+1+k
            if t>47:continue
            dx=(sum(10834*j+3 for j in range(1,k-10))) # age12 -> 1
            if x>=1732*S-S//2:
                yield [a,k,0,t,min(x+dx,1736*S+S//2),z+pref(U,k)]
            if x>=1727*S-S//2:
                for c in range(1,min(10,k)+1):
                    if z+pref(U,c)>=1078*S-S//2:
                        yield [a,k,c,t,min(1732*S+S//2+dx,1736*S+S//2),
                            1078*S+pref(U,k)-pref(U,c)]
def aims(limit=48):
    for a,k,c,t,x,z in heads():
        for r in range(1,limit-t):
            q=limit-t-r-1
            q=min(10,q)
            since=x+walk(r,170000)
            if since>=1813*S-S//2:raise ValueError('reach before final F0')
            first=next((j for j in range(1,q+1)if since+j*240002>=1813*S-S//2),None)
            if first==None:continue
            top=z+rise(r)
            # Earliest first overlap. N prior reads before the last update.
            # Allow free through-contact updrift even on F0; this is an upper bound.
            drift=q-first
            need=(1130*S-S//2-max(0,drift-1)*40002) if drift else 1136*S-S//2
            yield [top-need,a,k,c,t,r,q,drift,top,since]
if __name__=='__main__':
    for L in [47,48]:
        v=list(aims(L));print(L,len(v),max(v),len([z for z in v if z[0]>=0]))
        for z in sorted(v,reverse=True)[:15]:print(*z[:8],round(z[8]/S,5),round(z[9]/S,5))

def heights(h):
    # Enumerate all constant launch intervals, both gravities
    # near the apex. Positive vy denotes ascent in this routine.
    a={(0,105,True)}
    for j in range(h):
        b=set()
        for z,u,m in a:
            if j==0 or m and j<12:b.add((z+105,105,True))
            if j:
                for l in (30,15)if abs(u)<=80 else (30,):
                    b.add((z+u-l,u-l,False))
        a=b
    return [max(z for z,v,_ in a if v<=0),len(a)] if h>=5 else [None,len(a)]
def preflight():
    # Full exact integral n0: h=1..4 cannot even lose 52.5 yet.
    A=list(aims(47));B=list(aims(48))
    high=[v for v in B if v[0]>=0];extra=[v for v in high if v[8]>1136*S+6000]
    narrow=[v for v in extra if v[5]%3==0]
    assert len(A)==277 and max(A)[0]==-44958 and len(B)==404 and len(high)==13
    assert [tuple(v[1:8])for v in extra]==[(8,8,6,17,21,9,0),(8,9,6,18,19,10,0),
         (10,9,0,20,17,10,0),(11,9,0,21,16,10,0)]
    assert all(v[7]<=1 for v in high)
    assert len(narrow)==1 and narrow[0][1:8]==[8,8,6,17,21,9,0]
    # Last schedule: after forced corner at U6, remaining U7,U8.
    # Even holding one fewer WB read loses 7*15/60; no half-gravity yet.
    y21=1078*S+2*240000+21*160000-21*15000
    assert y21==1136*S+45000 and y21-105000==1135*S
    # Quarter-step lattice around the solid support after the hyper.
    lattice=[]
    for r in (16,17,19):
        j=max(z+840 for i in range(-1000,10000) if (z:=1040*S+160000*r+7500*i)-840<=1144*S+30000)
        lattice.append([r,j])
    h=[heights(j)for j in range(1,13)]
    assert [z[0]for z in h[9:]]==[795,900,1005],h
    assert max(j for r,j in lattice)<=1144*S+28600
    return dict(accel=h,rayHeads=len(list(heads())),n47=len(A),stop47=max(A),n48=len(B),
                hits=high,extra=extra,lattice=lattice,remaining=[y21,y21-105000])
~~~~~~

<a id="src-duals-py"></a>
## duals.py

[回到本节](README.md)

~~~~~~python
"""Witnesses of the two optimal launch windows. Keep all failures, too."""
from western import *
from vault import S,E,U,pref
U2=U+[30000,22500,15000,7500]
def exactCoast(v):
    a=[];u=1000*v
    # v is the actual rounded integer, not just an upper bound.
    # A later nominal 40 may be 39.99997. First 40 is exactly 40.
    while u>0:
        u-=15000 if u>40000 or u==40000 and not a else 7500
        if u>0:a.append(u)
    return a
def ceilrise(g,v):
    return g*S+pref(exactCoast(v),20)
def eligibility(g,v):
    # Necessary for a right WB against the left hanging wall with a fresh U.
    return ceilrise(g,v)+pref(U,16)>=1254*S-S//2
def price(g,v):
    # Low-peak clean Normal subgraph only. Waiting longer than the
    # ascent-supported prefix gives no higher upper bound.
    a=exactCoast(v)
    if ceilrise(g,v)>72336207:return None
    costs=set()
    for b in range(len(a)+1):
        for u in range(16,21):
            if g*S+pref(a,b)+pref(U2,u)>=75210000:
                costs.add(b+1+u+(17 if u==16 else 20))
    return min(costs,default=999)
def edge(i):
    return g.join(west()[i][3],enter_after_last=True)
def paid(i,n):
    return edge(i)+g.join(branches()[n][8:],first=8,enter_after_last=True)
KEYS=['Position','Speed','movementCounter','varJumpTimer','AutoJump','Dashes','State','DashDir','wallSpeedRetentionTimer','wallBoostTimer','dashAttackTimer','dashCooldownTimer','hopWaitX','LiftSpeed','jumpGraceTimer','Duck','Ducking','Engine.FreezeTimer']
def opened(s):return {k:s['player'][k]for k in KEYS if k in s['player']}
def atgate(jobs):
    with Batch()as b:
        out=[]
        for p in range(0,len(jobs),28):
            a=jobs[p:p+28];r=b.run([req(edge(i))|dict(player=True) for i in a])
            for i,v in zip(a,r,strict=True):
                t,f,u,w=west()[i]
                need(v['stop']=='done' and v['room']=='6b' and v['events'][-1]==[fbase+v['count'],'entered','6b']
                    and v['time']==t*C and v['frames'][-1][1:]==u,'enter gate')
                out.append([i,opened(v)])
    return out
def scan(v):
    s=marks(v);t,k=s[7][:2]
    # k is the 1-based entered time. The last active frame precedes the
    # next camera. Collapse only raw frames with a repeated native clock.
    q=[];hits=[]
    for j in range(k,len(v['times'])):
        if v['times'][j]==v['times'][j-1]:continue
        d=v['times'][j]//C-t
        if d>44:break
        f=v['frames'][j][1:]
        if f[0] is None:break
        q.append([d,*f])
        if d>=2 and f[-1] and -1288.51<q[-2][2]<-1287.49 and 2020.49<q[-2][1]<2043.51:
            hits.append(q[-2])
    return [s[7],v['stop'],v['room'],v['time']//C,s[8:],
            [r for r in q if r[0]in(1,2,18,19,20,21,35,36,40,41)],hits[:1]]
def gatherduals(write):
    W=west();branches()
    I=[i for i,w in enumerate(W)if w[2][1]<=-1194]
    O=atgate(I)
    A=parallel([(i,n)for i in I for n in(-1,85041)],lambda t:paid(*t),scan)
    out=[[i,p,*A[2*j:2*j+2]]for j,(i,p)in enumerate(O)]
    check(BASE/'duals.gz',out,write)
    print('gates',len(I),'responses',len(A))
if __name__=='__main__':gatherduals('--write'in sys.argv)
~~~~~~

<a id="src-evidence-py"></a>
## evidence.py

[回到本节](README.md)

~~~~~~python
"""Replay diagnostics. Scripts retain complete masks in named existing banks.
Fast mode rederives statements; full mode additionally reconstructs the banks of outcomes."""
from duals import *
def terrain():
    m,r,a,F=atlas()
    # Tile coordinates in world pixels at multiples of 8; second coord = minus top.
    A=[(1672,1808,1040,1176,[(1040,1040,1680,1720),(1072,1088,1696,1704),(1096,1144,1696,1728),
                            (1152,1160,1688,1728),(1168,1176,1688,1736)]),
       (1808,2016,1128,1240,[(1128,1128,1856,2016),(1136,1144,1856,1888)]),
       (2008,2088,1128,1344,[(1128,1128,2008,2032),(1272,1280,2008,2016),(1288,1312,2008,2024)])]
    for a,b,c,d,B in A:
        actual={(x,y)for x in range(a,b,8)for y in range(c,d+1,8)if (x//8,-y//8)in F}
        need(actual=={(x,y)for u,v,h,j in B for x in range(h,j,8)for y in range(u,v+1,8)},'solid corridor')
    entities=lambda n,k:sorted((e['x'],e['y'],e.get('width'))for e in r[n]['entities']if e['type']==k)
    need(entities('6a','jumpThru')==[(1640,-1128,24),(1664,-1080,32),(1816,-1136,40)] and
         entities('6b','jumpThru')==[(2024,-1288,16),(2032,-1128,32),(2152,-1288,16),(2160,-1328,16)],'boards')
    need(all(min([e['x']]+[x for x,y in e['nodes']])>=2096 for e in r['6b']['entities'] if e['type']=='zipMover'),'cars')
    need((r['6a']['x']+r['6a']['width'],r['6a']['y'],r['6b']['x'])==(2008,-1216,2008),'seam')
    return dict(windows=A,entities=[r[n]['entities']for n in ('6a','6b')],tiles=digest(sorted(F)))
def control(write):
    # A single delayed/advanced impulse is located in the *physical* native stream.
    a=raw(-1)
    need(a[1186:1190]==['J','J','J','R,U,Z']and a[1249]=='R','anchor input')
    edits=[a,a[:1186]+['R,J']*2+['R,U,Z']*60+a[1249:],a[:1188]+['R,U,Z']*61+a[1249:]]
    Q=[req(g.sim.compress(t))|dict(rows='all')for t in edits]
    idx=[1022,1023,1031,1037,1038,1059,1060,1069,1070,1071,1077,1082,1083,1102,1103,1119,1159,1160,1161,1177,1178,1194,1195,1297,1438]
    with Batch()as b:
        r=b.run(Q)
        z=r[0]
        times={t:v+1 for v,t in reversed(list(enumerate(z['times'])))}
        cuts=[times[y*C]for y in idx]
        o=b.run([req(g.sim.compress(a[:k]))|dict(player=True)for k in cuts])
        replay=[]
        for i,y,u in zip(cuts,idx,o,strict=True):
            need(u['time']==y*C and u['count']==i and u['frames'][0]==z['frames'][i-1],'re-query')
            replay.append([y,i,z['frames'][i-1][1:],opened(u)])
        Z=[]
        for x,p in zip(r,edits,strict=True):
            first=marks(x)[7][1]-40
            Z.append([digest(p),x['frames'][first-1][1:],scan(x)])
        through=b.run([request(g.ROW)])[0]
        control=data('native',g.ROW,through)
        need(control[1]==native()[0]and control[1][-1]==2887,'whole')
    check(BASE/'actual.gz',[replay,Z,control],write)
def checkControl():
    replay,z,u=unpackfile('actual')
    p={t:(r,v)for t,i,r,v in replay}
    need(native()[0]==u[1]and u[1][1:11]==[120,269,407,529,657,818,973,1159,1297,1438],'native clock')
    need(p[1022][1]['Position']==[1699,-1040] and p[1022][1]['movementCounter'][1]==0 and p[1023][0][2]<225,'takeoff')
    need(p[1037][1]['Position']==[1732,-1078] and p[1038][0][2:4]==[170,-160],'WB')
    need(p[1070][0][1:4]==[-1136,240,0] and p[1071][0][2:4]==[325,-52.5],'H')
    need(p[1082][0][1]==-1144.375 and p[1083][0][3]==-105 and p[1103][0][4]=='Dash','J')
    need(p[1119][1]['Position']==[2005,-1205] and p[1159][1]['Speed']==[91,-25],'gate')
    need(p[1177][1]['dashAttackTimer']>0 and p[1177][1]['Position']==[2020,-1254] and p[1178][0][2:4]==[170,-160],'WB2')
    need(p[1194][1]['Position']==[2043,-1288] and p[1194][0][3]>=0 and p[1195][0][-1]==1,'slat')
    need(z[1][2][0][:6]==[1158,1248,2012,-1204,91,-25] and z[2][2][0][:6]==[1159,1249,2012,-1205,90,-17]
        and all(x[2][1:3]==['death','6b'] for x in z[1:]),'failed splices')
    need([z[j][2][3]for j in range(3)]==[1438,1315,1316],'control dates')
    return dict(elapsed=[1070-1022,1194-1070,1194-1022,1297-1194],cuts=z,dates=u[1])
def profiles():
    out=unpackfile('duals')
    d=Counter();eq=defaultdict(list);priceCounts=Counter();head=[];a7=Counter()
    for i,p,a,b in out:
        ent=a[0]
        need(b[0]==ent and ent[0]==west()[i][0] and ent[2:]==west()[i][2],'head pose')
        x,y,u,v,s=ent[2:7]
        if s!='Normal':
            d[s]+=1;continue
        d['Normal']+=1
        need(x==2012 and p['Position']==[x,y]and p['Speed']==[u,v] and p['movementCounter']==[0,0]
             and p['DashDir'][1]<0 and p['DashDir'][0]>0 and p['varJumpTimer']<=0 and p['hopWaitX']==0
             and p['wallSpeedRetentionTimer']<=0 and p['jumpGraceTimer']<=0 and p['wallBoostTimer']<=0
             and p['Engine.FreezeTimer']==0 and p['Dashes']==1 and -85<=v<=160,'first state')
        fee=price(-y,-v);priceCounts[fee]+=1
        if eligibility(-y,-v):head.append((i,y,v))
        for j,q in enumerate((a,b)):
            if not q[-1]:continue
            n=q[-1][0][0]
            need(fee!=None and n>=fee and q[4]and q[4][0][0]-ent[0]>=138,'opening estimate')
            a7[n,fee,q[4][0][0]-ent[0]]+=1
            if n==fee:eq[-y,-v,n,j].append([i,ent[0],u])
    need(d=={'Dash':115,'Normal':2716}and len(out)==2831,'entrants')
    need(len(head)==237 and set((y,v)for i,y,v in head)=={(-1205,-25)},'active')
    need({k:len(w)for k,w in eq.items()}=={(1205,25,35,0):237,(1204,32,40,1):74,(1204,40,40,1):31},'windows')
    Y={t[0]:t for t in out}
    pair=[Y[k][2]for k in(15683,15686)]
    need([a[0][0:6]for a in pair]==[[1159,1249,2012,-1205,90,v]for v in (-25,-17)] and pair[0][3]==1438 and pair[1][1:4]==['death','6b',1316],'same height')
    return dict(initial=sorted(d.items()),normalCosts=sorted(priceCounts.items()),bounces=len(head),
        observations=[[list(k),len(w),min(q[1]for q in w),sorted({u for i,t,u in w})]for k,w in sorted(eq.items())],
        films=sorted(a7.items()),witness=[Y[k]for k in(15683,15686,14072,14820)])
def graph():
    W=unpackfile('west');F=unpackfile('panel');Q=unpackfile('duals')
    D,O,V,M,K=confirm(W)
    need(D=={('death','6b'):18891,('done','7'):18} and K=={1294:8,1295:2,1300:8}and
         V=={(8,-3):452,(8,-2):1741,(8,-1):2291},'west outcomes')
    need(len(F)==18901 and set(len(i[4])for i in F)=={5}and not report(F)[1],'films')
    edges=defaultdict(list)
    def adjust(u,t):
        p=potential(u,t)
        return {1149:1146,1294:1291}.get(p,p)
    def buy(c,t):
        for j,(x,y)in enumerate(zip(c,c[1:]),t):
            edges[adjust(x,j),adjust(y,j+1)].append(y[0]-x[0])
    for z in F:buy(z[4],6)
    for z in W:buy(z[3],6)
    for i,p,a,b in Q:
        for v in (a,b):buy([v[0]]+v[4],8)
    table=[[x,y,len(uu),min(uu),min(uu)+x-y]for (x,y),uu in sorted(edges.items())]
    need(len(table)==10 and min(h[-1]for h in table)==0,'pricing')
    return dict(initialFilms=len(F),priceFailure=sorted(V.items()),west=len(W),
                cheaperDeaths=sum(1 for s in W if s[3][2][0]<1149 and s[:2]==['death','6b']),
                examples=[W[i]for i in(0,5477)],feesOnSuccess=sorted(K.items()),refit=table,
                caution='Repeated edges retained. Refit includes its falsifiers, not a bound on unseen trajectories.')
if __name__=='__main__':
    control('--write'in sys.argv)
    print(checkControl()['elapsed'],profiles()['observations'],graph()['refit'])
~~~~~~

<a id="src-kernel-py"></a>
## kernel.py

[回到本节](README.md)

~~~~~~python
"""Build a kernel-checkable arithmetic cut. Lean checks the reduced calendar;
it does NOT derive move rules from C# or implement an input sampler."""
from vault import *
from before import walk,rise
from pathlib import Path
import subprocess,hashlib,re,sys
D=Path(__file__).resolve().parent
EXE=D.parents[1]/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
def sums(a):return [pref(a,k)for k in range(21)]
def table():
    tail=[[0]*21]+[sums(above(k))for k in range(1,20)]
    return f'''import Init
namespace Relay
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

-- 60000 units = 1 pixel. Clamped positive ascent integrals.
def ju : List Nat := {sums(J)}
def ru : List Nat := {sums(R)}
def out : List (List Nat) := {tail}
def vert : List Nat := {sums(U+[30000,22500,15000,7500])}
def walk : List Nat := {[walk(r,170000) for r in range(37)]}
def climb : List Nat := {[rise(r) for r in range(37)]}
def plate (z a k b : Nat) :=
  (z + ju.getD a 0 + ru.getD k 0 + 30000) / 60000 * 60000 +
    (out.getD k []).getD b 0
def indexZ (l : Nat) :=
  if l = 0 then 68640060 else if l = 1 then 68668600 else 68670000
def checkRow (l a k b : Nat) : Bool :=
  let v := plate (indexZ l) a k b
  let n := a+1+k+b
  let base := if l = 0 then 55 else 53
  let early := if l = 1 then 55 else 54
  decide (v ≤ 72336207 ∧
    (75210000 ≤ v + 2895032 → l ≠ 0 ∧ early ≤ n+17) ∧
    (75210000 ≤ v + 2925034 → base ≤ n+18) ∧
    (75210000 ≤ v + 2947536 → base ≤ n+19) ∧
    (75210000 ≤ v + 2962538 → base ≤ n+20) ∧
    (75210000 ≤ v + 2970040 → base ≤ n+21))

def check (l : Nat) :=
  (List.range 20).all fun j =>
    (List.range 19).all fun i =>
      (List.range 21).all fun b => checkRow l (j+1) (i+1) b

-- Includes early b before a new dash is possible. Such extra
-- candidates must fail to reach the high threshold cheaply too.
theorem shortCheck : check 0 = true := by decide
theorem middleCheck : check 1 = true := by decide
theorem wideCheck : check 2 = true := by decide
'''
def compilelean(src):
    p=D/'Relay.lean'
    names=re.findall(r'^theorem (\w+)',src,re.M)
    proc=subprocess.run([EXE,'-DwarningAsError=true','-j3',p],
        timeout=240,capture_output=True,encoding='utf8')
    lines=proc.stdout.strip().splitlines()
    if proc.returncode or len(lines)!=len(names)or proc.stderr:
        print(proc.returncode,proc.stdout[:1600],proc.stderr[:360])
        raise ValueError('Lean')
    for name,line in zip(names,lines,strict=True):
        assert line.startswith("'Relay."+name+"'")and 'sorryAx' not in line and 'ofReduceBool' not in line,(name,line)
        if name.endswith('Check'):assert 'does not depend on any axioms' in line,line
    return lines
def verify(write):
    p=D/'Relay.lean'
    src=table()+(D/'Proof.inc').read_text(encoding='utf8')
    names=re.findall(r'^theorem (\w+)',src,re.M)
    src+='\n'+'\n'.join('#print axioms '+name for name in names)+'\nend Relay\n'
    if write:p.write_bytes(src.encode())
    if src.encode()!=p.read_bytes():raise ValueError('kernel text')
    return compilelean(src)
if __name__=='__main__':print(verify('--write'in sys.argv))
~~~~~~

<a id="src-proof-inc"></a>
## Proof.inc

[回到本节](README.md)

~~~~~~cpp

theorem bound {l a k b : Nat} (lt : l ≤ 2) (pa : 1 ≤ a) (qa : a ≤ 20)
    (pk : 1 ≤ k) (qk : k ≤ 19) (qb : b ≤ 20) :
    checkRow l a k b = true := by
  have chk : check l = true := by
    by_cases h : l = 0
    · exact h.symm ▸ shortCheck
    by_cases j : l = 1
    · exact j.symm ▸ middleCheck
    have e : l = 2 := by omega
    exact e.symm ▸ wideCheck
  have h1 := List.all_eq_true.mp chk (a-1) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (k-1) (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 b (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel pa, Nat.sub_add_cancel pk] at h3
  exact h3

-- A landing with nonnegative vertical speed requires the last r reads
-- to be compatible with deceleration. Speed units are millipixels/sec.
def cap (k r : Nat) : Nat :=
  if k = 0 then min 105000 (15000*r)
  else if k = 1 then min 160000 (if r < 3 then 15000*r else 15000*r-5000)
  else if r < 7 then 15000*r else 160000
def sky (k len z corners drifts : Nat) : Nat :=
  z + corners*30000 + drifts*40002 +
    ((List.range len).map (fun r => cap k r + 3)).sum

theorem landCheck :
    sky 0 19 75240060 2 9 < 77250000 ∧
    sky 1 16 75240060 1 9 < 77250000 ∧
    sky 2 14 75330060 2 8 < 77250000 ∧
    sky 2 13 75450060 2 7 < 77250000 ∧
    sky 0 15 75400062 2 15 < 77250000 ∧
    sky 0 6 76440000 6 6 < 77250000 := by decide

def tail (w : Bool) (n : Nat) :=
  if w then n ≥ 17 ∨ sky 1 16 75240060 1 9 ≥ 77250000
  else n ≥ 20 ∨ sky 0 19 75240060 2 9 ≥ 77250000
theorem afterLip (w : Bool) (n : Nat) (t : tail w n) :
    (w = true → 17 ≤ n) ∧ (w = false → 20 ≤ n) := by
  have x := landCheck
  cases w <;> simp [tail] at t ⊢ <;> omega

def Lip (v u : Nat) : Prop :=
  75210000 ≤ v + vert.getD u 0
theorem loadCheck : ((List.range 21).all fun u =>
    decide ((u ≤ 15 → vert.getD u 0 ≤ 2850030) ∧
            (u = 16 → vert.getD u 0 = 2895032) ∧
            (u = 17 → vert.getD u 0 = 2925034) ∧
            (u = 18 → vert.getD u 0 = 2947536) ∧
            (u = 19 → vert.getD u 0 = 2962538) ∧
            (u = 20 → vert.getD u 0 = 2970040))) = true := by decide

theorem price (l a k b u : Nat) (lr : l ≤ 2)
    (q : checkRow l a k b = true) (vu : u ≤ 20)
    (p : Lip (plate (indexZ l) a k b) u) :
    let t := a+1+k+b+1+u
    16 ≤ u ∧ (if l = 0 then 55 else 53) ≤ t ∧
      (u = 16 → l ≠ 0 ∧ (if l = 1 then 55 else 54) ≤ t) := by
  have H := of_decide_eq_true (List.all_eq_true.mp loadCheck u (List.mem_range.mpr (by omega)))
  simp only [checkRow, decide_eq_true_eq] at q
  unfold Lip at p
  dsimp only
  have alt : u ≤ 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 ∨ u = 20 := by omega
  have f : l ≠ 0 → (if l = 0 then 55 else 53 : Nat) ≤ (if l = 1 then 55 else 54 : Nat) := by
    intro ne
    rw [if_neg ne]; split <;> omega
  rcases alt with h|h|h|h|h|h <;> omega

-- h starts with the hyper; a begins at the next jump. Clamping late
-- dates to the end of each positive-rise integral can only save time.
theorem across (h l a k b u n : Nat) (w : Bool)
    (grade : l = 0 ∧ h ≥ 11 ∨ l = 1 ∧ h ≥ 12 ∨ l = 2 ∧ h ≥ 13)
    (pa : 1 ≤ a) (qa : a ≤ 20) (pk : 1 ≤ k) (qk : k ≤ 19) (qb : b ≤ 20)
    (vu : u ≤ 20) (p : Lip (plate (indexZ l) a k b) u)
    (can : w = true → u ≤ 16) (dn : tail w n) :
    124 ≤ h+a+1+k+40+b+1+u+n ∧
    (h+a+1+k+40+b+1+u+n = 124 → w = true ∧ u = 16 ∧ n = 17) := by
  have lr : l ≤ 2 := by omega
  have x := price l a k b u lr (bound lr pa qa pk qk qb) vu p
  have y := afterLip w n dn
  rcases grade with ⟨rfl,hh⟩ | ⟨rfl,hh⟩ | ⟨rfl,hh⟩ <;>
    cases w <;> simp at x can y ⊢ <;> omega

-- Pure-up first, another up after entering the next room.
theorem horizontalCheck :
    1852*60000 + 30000 + (33*307680 + 31*40000 + 90000 + 34*3) <
      2004*60000 + 30000 + 4330*(33*34/2) := by decide

theorem twoUpCheck :
    1210*60000 + 345100 + 2160030 < 75210000 ∧
    1210*60000 + 345100 + 9*240002 < 75210000 ∧
    1210*60000 + 165010 + 10*240002 < 75210000 ∧
    1210*60000 + 2520022 < 75210000 ∧
    1210*60000 + 90003 + 2520022 < 75240060 ∧
    1210*60000 + 225009 + 2400020 < 75240060 ∧
    1210*60000 + 2625024 < 75240060 ∧
    sky 2 15 75240060 2 8 < 77250000 := by decide

theorem pure (h a k b u n : Nat) (k0 : 12 ≤ k)
    (go : h+a+(k-12) ≥ 43 ∨
        1852*60000 + 30000 + (33*307680+31*40000+90000+34*3) ≥
        2004*60000 + 30000 + 4330*(33*34/2))
    (up : u ≥ 10 ∨ 1210*60000+345100+9*240002 ≥ 75210000)
    (at10 : u = 10 → b ≥ 3 ∨ 1210*60000+165010+10*240002 ≥ 75210000)
    (at11 : u = 11 → b ≥ 1 ∨ 1210*60000+2520022 ≥ 75210000)
    (ct : u = 10 → n ≥ 14 ∨ sky 2 13 75450060 2 7 ≥ 77250000)
    (ct3 : u = 10 → b = 3 → n ≥ 16 ∨ sky 2 15 75240060 2 8 ≥ 77250000)
    (wider : u ≥ 11 → n ≥ 15 ∨ sky 2 14 75330060 2 8 ≥ 77250000)
    (tight : b+u = 12 → n ≥ 16 ∨ sky 2 15 75240060 2 8 ≥ 77250000) :
    h+a+1+k+40+b+1+u+n ≥ 125 := by
  have m := horizontalCheck
  have p := twoUpCheck
  have q := landCheck
  omega

-- Transfer from the pillar. j=0: correction, otherwise free a=9,10,11+.
def edgeX (j w : Nat) : Nat :=
  if j = 0 then 103950000 + (if w = 21 then 10860 else 0)
  else if j = 1 then 103899600 else if j = 2 then 104085600 else 104190000
def edgeY (j w : Nat) : Nat :=
  (if j = 0 then 64680060 else if j = 1 then 64545720 else
   if j = 2 then 64410720 else 64275720) + w*240000 - 3600000
def touch (j w r : Nat) :=
  (108750000 - (edgeX j w + walk.getD r 0) + 240001) / 240002
def top (j w r : Nat) := edgeY j w + climb.getD r 0
abbrev buy (t j w r : Nat) :=
  let q := min 10 (t-1-w-r)
  let d := q-touch j w r
  touch j w r ≤ q ∧
  (d = 0 ∧ top j w r ≥ 68130000 ∨ d ≥ 1 ∧ top j w r + (d-1)*40002 ≥ 67770000)
def test (j w r : Nat) :=
  decide ((j = 0 → 15 ≤ w) →
    (¬ buy 47 j w r ∧ (buy 48 j w r →
      min 10 (47-w-r) ≤ touch j w r + 1 ∧
      (top j w r > 68166000 → min 10 (47-w-r) = touch j w r ∧
        ((j = 0 ∧ w = 17 ∧ r = 21) ∨ r = 16 ∨ r = 17 ∨ r = 19)))))
theorem rowCheck : ((List.range 4).all fun j =>
    (List.range 11).all fun w =>
      (List.range 21).all fun r => test j (w+11) (r+16)) = true := by decide

theorem before (j w r t : Nat) (jx : j < 4) (lo : 11 ≤ w)
    (hi : w ≤ 21) (lr : 16 ≤ r) (hr : r ≤ 36) (cor : j = 0 → 15 ≤ w)
    (weak : t ≤ 47 → buy 47 j w r) (tight : t = 48 → buy 48 j w r) :
    48 ≤ t ∧ (t = 48 → top j w r > 68166000 →
      min 10 (47-w-r) = touch j w r ∧
        ((j = 0 ∧ w = 17 ∧ r = 21) ∨ r = 16 ∨ r = 17 ∨ r = 19)) := by
  have p := List.all_eq_true.mp rowCheck j (List.mem_range.mpr jx)
  have q := List.all_eq_true.mp p (w-11) (List.mem_range.mpr (by omega))
  have f := List.all_eq_true.mp q (r-16) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo, Nat.sub_add_cancel lr] at f
  unfold test at f
  have e := (of_decide_eq_true f) cor
  have lb : ¬ t ≤ 47 := fun x => e.1 (weak x)
  exact ⟨by omega, fun ht hy => (e.2 (tight ht)).2 hy⟩

theorem lattice (r m z : Nat) (pair : r = 16 ∨ r = 17 ∨ r = 19)
    (up : z ≤ 1040*60000+r*160000+m*7500+840)
    (dn : 1040*60000+r*160000+m*7500 ≤ z+840)
    (stand : z ≤ 68670000) : z ≤ 68668600 := by omega

theorem bridge (t h l a k b u n : Nat) (w : Bool)
    (lead : t ≥ 48)
    (grade : l = 0 ∧ h ≥ 11 ∨ l = 1 ∧ h ≥ 12 ∨ l = 2 ∧ (h ≥ 13 ∨ t ≥ 49 ∧ h ≥ 12))
    (pa : 1 ≤ a) (qa : a ≤ 20) (pk : 1 ≤ k) (qk : k ≤ 19) (qb : b ≤ 20)
    (vu : u ≤ 20) (p : Lip (plate (indexZ l) a k b) u)
    (can : w = true → u ≤ 16) (dn : tail w n) :
    172 ≤ t+h+a+1+k+40+b+1+u+n ∧
    (t+h+a+1+k+40+b+1+u+n = 172 → w = true ∧ u = 16 ∧ n = 17) := by
  have x := across (h+(t-48)) l a k b u n w (by omega) pa qa pk qk qb vu p can dn
  constructor
  · omega
  intro h0
  exact x.2 (by omega)

-- At the 6b gate. Row 1 covers v=32 and v=40; row 2 bounds v<=17.
def coastHeight (i b : Nat) : Nat :=
  let rows : List (List Nat) :=
    [[72300000,72317502,72327504,72330006,72330006],
     [72240000,72265002,72282504,72292506,72295008],
     [72300000,72309502,72311504,72311504,72311504]]
  (rows.getD i []).getD b 0
def coastPrice (i : Nat) := if i = 0 then 35 else if i = 1 then 40 else 38
def gateVote (i b u : Nat) :=
  decide (75210000 ≤ coastHeight i b + vert.getD u 0 →
    16 ≤ u ∧ (u = 16 → i = 0 ∧ coastPrice i ≤ b+1+u+17) ∧ coastPrice i ≤ b+1+u+20)
theorem gateCheck : ((List.range 3).all fun i =>
    (List.range 5).all fun b =>
      (List.range 21).all fun u => gateVote i b u) = true := by decide
theorem gate (i b u n : Nat) (w : Bool) (r : i < 3) (br : b < 5) (ur : u < 21)
    (hit : 75210000 ≤ coastHeight i b + vert.getD u 0)
    (can : w = true → u ≤ 16) (dn : tail w n) :
    coastPrice i ≤ b+1+u+n ∧ (w = true → i = 0) := by
  have e := List.all_eq_true.mp gateCheck i (List.mem_range.mpr r)
  have f := List.all_eq_true.mp e b (List.mem_range.mpr br)
  have z := List.all_eq_true.mp f u (List.mem_range.mpr ur)
  unfold gateVote at z
  have g := of_decide_eq_true z hit
  have h := afterLip w n dn
  cases w <;> simp at h can ⊢ <;> omega
~~~~~~

<a id="src-schedule-py"></a>
## schedule.py

[回到本节](README.md)

~~~~~~python
"""Independent overapproximations, non-rectangular merge checks, and guard tests."""
from vault import J,R,U,S,pref,transfers,actions
from before import walk,rise,preflight,startx
from duals import price,eligibility,ceilrise,exactCoast,U2,need
from collections import Counter
from struct import pack,unpack

def simple(j,w):
    return ([103950000+10860*(w==21),103899600,104085600,104190000][j],
            [64680060,64545720,64410720,64275720][j]+(w-15)*240000)
def supplier():
    p=preflight()
    # Check enclosing head categories, including possible later crouched correction.
    tally=Counter()
    for a in range(1,21):
        for k in range(1,17):
            w=a+1+k
            if w>21:continue
            z=1040*S+600+pref(J,a)
            x=startx(a);dx=sum(10834*n+3 for n in range(1,k-10))
            if x>=1732*S-S//2:
                j=min(3,a-8);need(j>=1,'uncorrected timing')
                xx,zz=simple(j,w)
                need(min(1736*S+S//2,x+dx)<=xx and z+pref(U,k)<=zz,'free rate')
                tally['free']+=1
            if x<1727*S-S//2:continue
            for lip in (1078,1083):
                for c in range(1,min(10,k)+1):
                    if z+pref(U,c)<lip*S-S//2:continue
                    xx,zz=simple(0,w);post=lip*S+pref(U,k)-pref(U,c)
                    need(15<=w and 1732*S+S//2+dx<=xx and post<=zz,'moved head')
                    if w==17 and post+rise(21)>1136*S+6000:
                        need(lip==1078 and k-c==2,'multiple of three')
                    tally[str(lip)]+=1
    need(startx(7)<1727*S-S//2 and startx(9)>=1732*S-S//2,'X tests')
    need(1736*S+S//2+walk(15,170000)+2400020<1813*S-S//2,'r>=16')
    need(1736*S+S//2+walk(36,170000)<1813*S-S//2,'no early board')
    # Alternative proof to the kernel: no floor division, all q and every
    # admissible drift tested separately including late openings.
    cnt=0;A={}
    for j in range(4):
        for w in range(11 if j else 15,22):
            x,z=simple(j,w)
            for r in range(16,37):
                for q in range(1,11):
                    if w+r+1+q>48:continue
                    total=w+r+1+q
                    for d in range(q):
                        cnt+=1
                        if x+walk(r,170000)+240002*(q-d)<1813*S-S//2:continue
                        bound=67770000-40002*(d-1) if d else 68130000
                        if z+rise(r)<bound:continue
                        A[j,w,r,q,d]=z+rise(r)
                        need(total==48 and d<=1,'early')
    B=[list(k)+[x]for k,x in sorted(A.items())]
    need(len(B)==13 and [(w,r,q)for j,w,r,q,d,z in B if z>68166000]==
         [(17,21,9),(18,19,10),(20,17,10),(21,16,10)],'high cells')
    return dict(phase=p,preCases=sorted(tally.items()),comparisons=cnt,arrivals=B)
def pricing():
    out=[];G=1254*S-S//2
    for z in (68640060,68668600,68670000):
        paths=list(transfers(z))
        # Sum over actual positive prefixes rather than the padded kernel table.
        best=[min([x[0]+1+i for x in paths if x[1]+pref(U2,i)>=G]or [999]) for i in range(16,21)]
        need(max(x[1]for x in paths)<=72336207 and max(x[1]for x in paths)+pref(U,15)<G,'age')
        out.append(dict(z=z,count=len(paths),maximum=max(x[1]for x in paths),minima=best,
               critical=sorted(actions(z))[:3]))
    need([v['minima']for v in out]==[[999,56,55,55,56],[55,53,54,54,55],[54,53,54,54,55]],'tariffs')
    # Collapse H12 into the wide cell without paying the time difference.
    leak=sorted(actions(68670000))[0]
    need(leak[:5]==[37,19,16,1,1205] and (12+37+17+17+40)==123,'leak test')
    def first(n):
        x,y=68640000,68670000
        while y-x>1:
            c=(x+y)//2
            if any(v[0]<=n for v in actions(c)):y=c
            else:x=c
        return y-68640000
    D=[first(n)for n in(37,38,60)]
    need(D==[28752,21250,5544],'thresholds')
    def sky(k,n,g,c,d):
        def v(t):
            if k==1:return min(160000,t*15000-(5000 if t>=3 else 0))
            if k==0 or t<7:return min(105000,t*15000)
            return 160000
        return g+30000*c+40002*d+sum(v(t)+3 for t in range(n))
    caps=[[0,19,75240060,2,9],[1,16,75240060,1,9],[2,14,75330060,2,8],
        [2,13,75450060,2,7],[2,15,75240060,2,8],[0,15,75400062,2,15],[0,6,76440000,6,6]]
    slack=[77250000-sky(*a)for a in caps]
    need(min(slack)>0 and slack[0]<40002,'post caps')
    # Earliest drift: after at least 10,7,6,6,7 movements.
    for cap,n in zip(caps,(10,7,6,6,7)):
        k,t,h,c,d=cap
        need(t-n==d and h+c*30000+(n-1)*(160003 if k else 105003)<1272*S+S//2,'drift')
    # No second normal wall tap except possibly the second movement.
    lo=[(2020*S-S//2)+i*170000-10834*i*(i-1)//2-3*i for i in range(1,17)]
    need(min(lo[1:5])>2022*S+S//2 and min(lo[5:])>2030*S+S//2 and
         75240060+5*160003<1270*S-S//2,'east of lip')
    return dict(early=out,thresholds=D,cheapWithoutJoint=leak,sky=caps,margins=slack,xmin=lo)
def clock():
    def fl(x):return unpack('<f',pack('<f',x))[0]
    dt=fl(0.0166667)
    def life(t):
        k=0;t=fl(t)
        while t>0:k+=1;t=fl(t-dt)
        return k
    need([life(x)for x in(.2,.15,.3,.25,.06)]==[12,9,18,15,4],'integer ages')
    U0=fl(1/fl(2**.5));d=fl(U0*240);e=fl(fl(U0*160)*.75)
    need(169.705<d<169.706 and 84.852<e<84.853,'aim')
    def tick(x):return fl(fl(x)-fl(900*(.5 if abs(x)<40 else 1)*dt))
    margin=10.
    # Every integer arrival in the gate table.
    for s in range(86):
        u=s
        for limit in exactCoast(s)+[0]:
            u=tick(u)
            need(u<=limit/1000 and limit/1000-u<.001 if limit else u<=0,'rounded coast')
            if limit:margin=min(margin,limit/1000-u)
    q=e
    for x in R[11:]:
        q=tick(q);need(0<=x/1000-q<.001,'oblique descent')
    need(tick(q)<=0,'end of rise')
    # One-sided rounding check for every 1/2 unit launch speed.
    y=max((fl(i/2*dt)-i/120)*S for i in range(731))
    need(y<1,'dt margin')
    return dict(dt=dt,diagonal=[d,e],unitOver=y,velocitySlack=margin)
def windows():
    A={}
    for g in range(1194,1206):
        a=[v for v in range(86)if eligibility(g,v)]
        starts=[v for v in a if v-1 not in a];ends=[v for v in a if v+1 not in a]
        A[str(g)]=list(map(list,zip(starts,ends,strict=True)))
    need([A[str(t)]for t in range(1201,1206)]==[[],[[78,85]],[[63,85]],[[38,39],[45,85]],[[19,85]]],'non-monotone')
    vals=[[h,v,ceilrise(h,v),price(h,v)]for h,v in ((1205,25),(1205,17),(1204,32),(1204,40),(1204,25))]
    need([v[-1]for v in vals]==[35,38,40,40,41],'height')
    return dict(necessary=A,examples=vals)
if __name__=='__main__':print(supplier()['preCases'],pricing()['margins'],clock(),windows()['examples'])
~~~~~~

<a id="src-spans-py"></a>
## spans.py

[回到本节](README.md)

~~~~~~python
"""Falsify proposed potentials on actual raw chapter prefixes. No state injections."""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent/'method'))
from cases import *
from hypothesis import PAY,value
def unpackfile(s):
    return json.loads(gzip.open(BASE/(s+'.gz'),'rb').read())
@lru_cache(None)
def sources():
    films=get('films'); words=get('words')
    # One ancestor per distinct six/A/B triple, kept even if it never gets to 7.
    idx={}
    for i,w in enumerate(films):idx.setdefault(tuple(w[6:9]),i)
    ids={v:films[v][:10]for v in sorted(idx.values())}
    need(len(idx)==18900,'declared panel')
    lut={j:unpack(words[j])for w in ids.values()for j in w}
    return ids,lut
def recipe(i):
    if i==-1:return g.ROW[:10]
    ids,lut=sources()
    return [lut[j]for j in ids[i]]
def tape(i):
    return g.join(recipe(i),enter_after_last=True)
def raw(i):
    return g.sim.expand(tape(i))
def marks(v):
    fs=v['frames'];ts=v['times']
    need(len(fs)==len(ts) and v['time']==ts[-1] and v['time']%C==0,'vectors')
    cuts=[];active=None
    for f,e,n in v['events']:
        if e=='room':active=f
        if e!='entered':continue
        i=len(cuts)+1
        if i>10 or ROOM[i]!=n:break
        t=f-fbase
        need(active is not None and f-active==40 and fs[t-1][0]==f and ts[t-1]-ts[t-41]==40*C and ts[t-1]%C==0,'edge')
        cuts.append([ts[t-1]//C,t,*fs[t-1][1:]])
    return cuts
def rows(v):
    c=marks(v)
    return [v['stop'],v['room'],v['time']//C,c[5:]]
def parallel(jobs,make,summarize,workers=4,sz=12):
    def work(j):
        out=[]
        with Batch() as b:
            for start in range(j*sz,len(jobs),sz*workers):
                part=jobs[start:start+sz]
                replies=b.run([req(make(x))|dict(rows='all')for x in part])
                out.extend((start+k,summarize(v))for k,v in enumerate(replies))
                if start%2400<sz and j==0 and len(jobs)>3000:
                    print('panel',start,len(jobs),round(time.monotonic()-t0,1),flush=True)
        return out
    t0=time.monotonic()
    with ThreadPoolExecutor(workers)as pool: records=sorted(chain.from_iterable(pool.map(work,range(workers))))
    need([n for n,_ in records]==list(range(len(jobs))),'lost replies')
    return [r for n,r in records]
def build(write):
    idx=[-1]+list(sources()[0])
    data=parallel(idx,tape,rows)
    paired=[[i,*s]for i,s in zip(idx,data,strict=True)]
    check(BASE/'panel.gz',paired,write)
    print('bounds',report(paired),flush=True)
def potential(s,i):return value(i,s[2],s[3],int(i==6 and s[2]<1320))
def report(P):
    cnt=Counter();bad=Counter();best={};earliest={}
    for i,m,r,g0,cuts in P:
        cnt[len(cuts)]+=1
        for j,b in enumerate(cuts):
            gb=potential(b,j+6)
            if gb not in earliest or b[0]<earliest[gb][0]:earliest[gb]=[b[0],i]
            if j==0:continue
            a=cuts[j-1];ga=potential(a,j+5)
            loss=b[0]-a[0]+ga-gb
            if loss<0:bad[j+5]+=1
            if(ga,gb)not in best or best[ga,gb][0]>loss:best[ga,gb]=[loss,i]
    return [cnt,bad,sorted(earliest.items()),sorted(best.items())]
if __name__=='__main__':build('--write'in sys.argv)
~~~~~~

<a id="src-vault-py"></a>
## vault.py

[回到本节](README.md)

~~~~~~python
"""Optimistic vertical prices. Units of 1/60000 pixels upwards; no simulator imports.
Gate between the diagonal (possibly active) and pure up; clear arcs only."""
S=60000
E=2                 # per vertical MoveV; 2/60000 pixels
J=[105000]*12+[90000,75000,60000,45000,30000,22500,15000,7500]
R=[169706]*10+[84853,69853,54853,39853,32353,24853,17353,9853,2353]
U=[240000]*10+[120000,105000,90000,75000,60000,45000]
def pref(a,n):return sum(a[:n])+E*min(n,len(a))
def coast(u):
    # max upward speed after one unforced grounded-free Normal read
    return max(0,u-15000,min(40000,u)-7500)
def chain(u):
    # First post-transition speed is integer. 39, not 40,
    # is the fastest upward read eligible for half gravity.
    u=max(0,u-15000,min(39000,u)-7500)
    a=[u]if u else []
    while (u:=coast(u))>0:a.append(u)
    return a
def above(k):
    if k<=10:return [170000]*(10-k)+R[10:]
    return chain(((R[k-1]+500)//1000)*1000)
def transfers(z):
    # ages on each side can be clamped once the corresponding
    # positive-speed calendar expires. No horizontal condition is imposed.
    for a in range(1,len(J)+1):
        f0=z+pref(J,a)
        for k in range(1,len(R)+1):
            cap=f0+pref(R,k)
            g=(cap+S//2)//S
            post=above(k)
            for b in range(max(0,11-k),len(post)+1):
                yield [a+1+k+b,g*S+pref(post,b),a,k,b,g,cap]
def skyline(z):
    d={}
    for v in transfers(z):
        n,y,*_=v
        if n not in d or y>d[n][1]:d[n]=v
    return [d[n]for n in sorted(d)]
def actions(z):
    need=1254*S-S//2
    for v in transfers(z):
        n,y,a,k,b,g,cap=v
        if y+pref(U,16)>=need:
            yield [n,a,k,b,g,cap,y,y+pref(U,16)]
if __name__=='__main__':
    for z in [1144*S,1144*S+22600,1144*S+30000]:
        d=skyline(z);u=sorted(actions(z))
        print(z,max(r[1]for r in d)/S,len(u),u[:4],max(r[1]for r in d if r[0]<=37)/S)
~~~~~~

<a id="src-verify-relay-py"></a>
## verify_relay.py

[回到本节](README.md)

~~~~~~python
"""Local proof and challenge verifier. No game connection.
--full replays every input in this study from the original start. No fallback to lucky retries.
The arithmetic proof is conditional on the physical contract in PROOF.md."""
import importlib.util
import evidence as e, allgates as gates, schedule
from spans import *
import spans, western, duals
spec=importlib.util.spec_from_file_location('relay6_kernel',BASE/'kernel.py')
kernel=importlib.util.module_from_spec(spec)
spec.loader.exec_module(kernel)
for name in ('evidence','allgates','spans','western','duals','schedule','before','vault'):
    need(Path(sys.modules[name].__file__).resolve().parent==BASE,'wrong local module '+name)
def anchors():
    anchors={
      'Player':['private const int SuperWallJumpCheckDist = 5','new Hitbox(8f, 11f, -4f, -11f)',
          'dashAttackTimer -= Engine.DeltaTime;','wallSpeedRetentionTimer -= Engine.DeltaTime;',
          'MoveV(-40f * Engine.DeltaTime);','MoveVExact(3);','MoveH(Speed.X * Engine.DeltaTime, onCollideH);',
          'MoveV(Speed.Y * Engine.DeltaTime, onCollideV);','public bool TransitionTo','ZeroRemainderY();',
          'Speed.Y = (int)Math.Round(Speed.Y);','public void Jump(bool','Speed.Y = -105f;',
          'private void SuperJump()','Speed.Y *= 0.5f;','private bool WallJumpCheck(int dir)',
          'private void SuperWallJump(int dir)','Speed.Y = -160f;','Position += new Vector2(k, -1f);',
          'private int NormalUpdate()', 'Math.Abs(Speed.Y) < 40f', 'Speed.Y = Math.Min(Speed.Y, varJumpSpeed);',
          'dashAttackTimer = 0.3f;', 'Bottom - entity.Top <= 6f','Vector2 speed = value * 240f;',
          'yield return 0.15f;', 'Speed = DashDir * 160f;', 'Speed.Y *= 0.75f;'],
      'Input':['public static Vector2 GetAimVector','Assists.ThreeSixtyDashing','Math.Sign(value.Y)).SafeNormalize()'],
      'Actor':['public bool MoveV(float','movementCounter.Y += moveV;','MidpointRounding.ToEven',
               'public bool MoveVExact(int','movementCounter.Y = 0f;', 'CollideFirstOutside<JumpThru>'],
      'Level':['public void EnforceBounds', 'player.Right > (float)bounds.Right',
               'player.Top >= (float)bounds.Top'],
      'JumpThru':['Collider = new Hitbox(width, 5f);']}
    out={}
    for name,tokens in anchors.items():
        p=KB/(name+'.cs');s=p.read_text(encoding='utf-8-sig')
        i=0;pos=[]
        for v in tokens:
            i=s.find(v,i)
            need(i>=0,'missing '+v)
            pos.append([s.count('\n',0,i)+1,v])
            i+=len(v)
        out[name]=[sh(p),pos]
    return out
def validate():
    native()
    sources={s:sh(BASE/s)for s in [
        'spans.py','western.py','duals.py','allgates.py','before.py','evidence.py',
        'vault.py','schedule.py','Proof.inc','Relay.lean','kernel.py','verify_relay.py']}
    audits={s:hashlib.sha256(gzip.open(BASE/(s+'.gz')).read()).hexdigest()
            for s in ['panel','west','duals','rest','tight','actual']}
    prev={'Stair5':'0f508f83bb809155caab1ee80b15d85b696a9f65fa7769e910569bd9c0caa94f',
          'Method':'fab7203cd1e761678b9340905988ddb2862f569e378f8c494a3b3a7ef2fe88fd'}
    need([sh(P/p)for p in('stair5/certificate.json','method/audit.json')]==list(prev.values()),'parents')
    external={str(k.relative_to(ROOT)):sh(k)for k in [g.START,e.LOC/'native_splits.tsv',e.LOC/'result.json',
        H/'folios/films.gz',H/'folios/words.gz',H/'lantern/west-roots.gz',
        P/'quartet/bank.py',P/'method/cases.py',P/'method/hypothesis.py']}
    return dict(files=sources,parents=prev,gzipContents=audits,inputs=external,original=anchors(),
        geography=e.terrain(),tools=dict(sim=sh(g.EXE),lean=sh(kernel.EXE)))
def exact():
    q=unpackfile('tight');wanted={}
    for i,p,a,b in unpackfile('duals'):
        for j,s in [(-1,a),(85041,b)]:
            if s[-1]and s[-1][0][0]==duals.price(-s[0][3],-s[0][5]):
                wanted[i,j]=s
    need([tuple(h)for h,t in q]==list(wanted) and len(wanted)==342,'successes')
    cells=defaultdict(Counter)
    for h,t in q:
        a=wanted[tuple(h)];n=len(t)-1;cut=t[n-1]
        need(a[-1][0]==[n]+cut and t[n][-1] and 2020.5<cut[0]<2043.5 and
             -1288.5<cut[1]<-1287.5 and cut[3]>=0,'launch pose')
        need(all(r[4]in ('Normal','Dash') and 2011.5<r[0]<2080.5 and r[1]<-1127.5 for r in t[:n])
            and all(not(r[3]>=0 and r[1]<=-1287.5)for r in t[:n-1])
            and t[1][4]=='Dash' and all(r[3]==-240 for r in t[2:12]),'upper channel')
        need((n==35 and t[18][2:4]==[170,-160]) or (n==40 and t[20][3]==-105),'timing')
        cells[n][tuple(cut)]+=1
    return [[n,sorted(t.items())]for n,t in sorted(cells.items())]
def result():
    table=validate()
    q=dict(upstream=schedule.supplier(),prices=schedule.pricing(),gate=schedule.windows(),numeric=schedule.clock())
    x=dict(splits=e.checkControl(),graph=e.graph(),gates=gates.verifyAll(),trials=e.profiles(),tight=exact())
    print('gates',x['gates']['gates'],'corridor exclusions',x['gates']['noWest'],'full support witnesses',x['trials']['observations'],flush=True)
    L=kernel.verify(False)
    exactChecks=['short','middle','wide','land','load','horizontal','twoUp','row','gate']
    need(len(L)==18 and [s for s in L if 'does not depend on any axioms'in s]==[
        "'Relay."+k+"Check' does not depend on any axioms"for k in exactChecks],'Lean checks')
    return dict(claim='Conditional clear-pillar to ready west slat; no new global lower bound',
       guard=table,arith=q,experiments=x,lean=L,paid=dict(floor=1022,slat=1194,lower=172,attained=172))
def verify(write=False,full=False):
    need(__debug__,'run without -O')
    if full:
        spans.build(False)
        western.buildwest(False)
        duals.gatherduals(False)
        gates.more(False)
        gates.witnesses(False)
    e.control(False)
    a=result()
    f=BASE/'certificate.json'
    v=(json.dumps(a,ensure_ascii=False,separators=(',',':'))+'\n').encode('utf8')
    if write:f.write_bytes(v)
    need(f.read_bytes()==v,'changed certificate')
    print('same certificate',sh(f),'full',full)
if __name__=='__main__':verify('--write'in sys.argv,'--full'in sys.argv)
~~~~~~

<a id="src-western-py"></a>
## western.py

[回到本节](README.md)

~~~~~~python
"""Independent challenge: earlier 6b doors, including failed attempts. No arbitrary speeds."""
from spans import *
@lru_cache(None)
def west():
    f=H/'lantern/west-roots.gz'
    need(sh(f)=='1a3154ef69f3d280812f97a120cfb1e8e7574b6cc3a72e66252c1633b299a5c3','sources')
    return json.loads(gzip.open(f).read())
@lru_cache(None)
def branches():
    F=get('films');W=get('words')
    def rw(i):return [unpack(W[j])for j in F[i][:10]]
    return {i:rw(i)for i in (75560,85041)}|{-1:g.ROW[:10]}
def proposed(i):
    return g.join(west()[i][3]+branches()[75560][8:],enter_after_last=True)
def inspectv(v):
    res=rows(v)
    # Do not read the first successor input as if it were a frame of the predecessor.
    if len(res[3])>=3:
        a,b=res[-1][2][0:2]
        f=v['frames'][b]if len(v['frames'])>b else []
        end=min(len(v['frames']),b+150)
        q=v['frames'][b:end]
        z=[r for r in q if r[1]!=None]
        y=max([r[1]for r in z],default=-1)
        res.append([f[1:],y])
    return res
def confirm(out):
    D=Counter();O=Counter();cost=Counter();M={};viol=Counter()
    for i,s in enumerate(out):
        stop,room,end,cuts,e=s
        q=west()[i]
        need(len(cuts)>=3 and cuts[2][2:]==q[2] and cuts[2][0]==q[0],'source check '+str(i))
        a,b=cuts[1:3]
        sc=b[0]-a[0]-(potential(b,8)-973)
        O[sc]+=1
        D[stop,room]+=1
        for j,ab in enumerate(cuts[1:],7):
            x=ab[0];p=potential(ab,j)
            if x<p:viol[j,x-p]+=1
            if p not in M or M[p][0]>x:M[p]=[x,i]
        if len(cuts)>=4:cost[cuts[3][0]]+=1
    return [D,O,viol,M,cost]
def buildwest(write):
    W=west();branches()
    x=parallel(list(range(len(W))),proposed,inspectv)
    check(BASE/'west.gz',x,write)
    print(confirm(x))
if __name__=='__main__':buildwest('--write'in sys.argv)
~~~~~~
