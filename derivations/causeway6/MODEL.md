# causeway6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Causeway.lean](Causeway.lean)

- [approach.py](#src-approach-py)
- [corner.py](#src-corner-py)
- [girder.py](#src-girder-py)
- [handover.py](#src-handover-py)
- [prove.py](#src-prove-py)
- [sitecheck.py](#src-sitecheck-py)
- [sprint.py](#src-sprint-py)
- [verify_causeway.py](#src-verify-causeway-py)

<a id="src-approach-py"></a>
## approach.py

[回到本节](README.md)

~~~~~~python
"""Clean high road arithmetic; no reference inputs used to produce the bounds."""
from sprint import *
def third(t):
    # Earliest possible integer contact g=1313 after 14 normal moves.
    return 1288*S+S//2+t*105003+max(0,t-14)*40002
def clocks():
    # Envelopes the central ordinary launch and the two shoulders.
    A=2043*S+S//2+run(13,325000)
    assert A<2108*S+S//2 and 2108*S+S//2-A==12701
    assert 14*210003<65*S
    assert 13*4.33<325-252 and 12*4.33<325-252
    assert third(7)<1302*S-S//2<third(8) and third(10)<1307*S-S//2<third(11)
    assert third(13)<1313*S-S//2
    M=[]
    for p in range(17,42):
        # F0 through last movement before the snap (k=P+1 ... P+10).
        z=third(p-16)
        earliest=next((p+v for v in range(1,11)if z+40002*v>=1322*S-S//2),None)
        if earliest is not None:M.append([p,z,earliest,p+12])
    assert all((p>=33 and e>=35 and n>=45)or(p>=31 and e>=38 and n>=43)for p,z,e,n in M)
    assert M[:4]==[[31,78925047,41,43],[32,79070052,38,44],
                  [33,79215057,35,45],[34,79360062,35,46]],M[:4]
    assert third(19)+40002<1328*S-S//2
    speed=[1306*S+S//2+3*145005+S//2+10*40002,1295*S+S//2+7*145005+S//2+10*40002,
           1295*S+S//2+11*145005+S//2,1306*S+S//2+7*145005+S//2]
    assert max(speed[:2])<1322*S-S//2 and max(speed[2:])<1328*S-S//2
    assert 3*200000>9*S+3*E and 180003+40001<240000
    return dict(west=A,dated=M,slot=speed)
def datebook(t0,ready):
    # Directly price all placements of the later F0, not just the simpler
    # domination inequalities in Lean. Check the two axes at the same date.
    out={};cost=Counter();w=100
    for typ,x,v in lines(t0,ready,62):
        if typ in ('plain','early','ultra','walk'):
            e=t0+v[0]+v[1] if typ=='walk'else v[2]+v[3];w=min(w,e)
            if typ=='ultra':
                q,d,s,a,n,slip,y,u=v
                assert u>=273000 and endcap(n,mul(u),R-B)==run(n,mul(u)+R-B)
        cost[typ]+=1
        if typ not in out or x>out[typ][0]:out[typ]=[x,v]
    assert w>=57 and max(a for a,b in out.values())<GO
    return dict(price=[t0,ready],top=out,count=cost,firstEffective=w)
def invoice():
    p=datebook(34,45);s=datebook(37,43)
    # A late upper return has to depart from there. Extra column
    # allowance only if a new edge correction really happened.
    late=[UP+6*400003+7*530003,SLIP+5*400003+7*530003,SLIP+12*480003]
    assert max(late)<GO and 6*400003+2*530003+4*S<65*S
    assert 18*52500-18*17//2*15001 > -23*S
    assert mul(332360)<400000 and mul(400000+R)<530000
    # Disprove specific over-relaxations, NOT the game bound.
    def miss(q):return max((x,k,v)for k,x,v in q)
    leak=miss(lines(34,45,62,S//2));prem=miss(lines(34,44,62))
    assert leak[0]>GO and leak[2][-2]<LOW and prem[0]>GO
    return dict(main=p,slow=s,late=late,notReal=dict(halfEarlier=leak,resetEarlier=prem))
def seam():
    # At the next time step, require a high Normal door at high speed.
    # Deliberately retain both the active and inactive early schedules.
    a=[];b=[]
    for o,r in [(34,45),(37,43)]:
        for s in range(r,47):
            for q in range(1,s-o-1):
                d=s-1-q-o;x,u=head(q,d)
                k=57-s
                disp=11*(u+3)+run(k-11,u-A)
                assert min(x+4*S,SLIP-(u+3))+disp<LOW
                if x+disp>=LOW:
                    assert o==34 and 8<=d<=10
                    a.append([s,q,d,x+disp,u])
                    for h in range(7,d):
                        j=d-h
                        top=1328*S+S//2+j*105003
                        assert k in (11,12)
                        if top<(1304*S-S//2)+(k-1)*169703:continue
                        if h==7 and q==2:
                            # The only such departure had a lost horizontal move.
                            assert x+disp-4*S<LOW
                            continue
                        b.append([s,q,d,h,j])
    assert b==[[46,1,10,7,3],[46,1,10,8,2]],b
    e=mul(head(1,10)[1])+R-B-5*A
    assert e<400500 and 400500+3<8*S
    assert 1304*S+5*105003+90003<1315*S-S//2
    return dict(paid=a,tight=b,latestSpeed=e)
def ramp():
    # Upper-normal 6c opening. The atlas has three distinct walls.
    # U(t) table = safe upward speed in millipixels/s before next movement.
    rows=[]
    for c in [0,1]:
        t=8+c
        vx=400000-6*A+c*R
        assert run(6,vx-A)<40*S and max(0,vx-7*A)*1+3<8*S
        assert (2364*S+S//2)+3*(vx+3)<2388*S-S//2
        assert (2332*S+(4*400003))<2362*S-S//2
        assert 2332*S+sum(377000-i*10834-3 for i in range(1,7))>2364*S+S//2
        # Hitting 1328 by read 9. Carry positive speed only if the original
        # wall speed has actually been refunded. Bound the unobstructed fall.
        arr=[1327*S+S//2-600+k*59999-k*(k+1)//2*15001-3*k for k in range(15)]
        assert arr[7]>=1326*S+S//2 and arr[8]>=1325*S+S//2 and arr[13]>=1317*S+S//2
        assert 1326*S+S//2>arr[8]
        sp=[]
        for k in range(8,14):
            p=t+k+1
            for n in (34,35):
                fall=max(0,n-p-11)
                y=min(1322*S-S//2,arr[k])-fall*(fall+1)//2*15001-fall*3
                if n==34 or k>8 or c:assert y>=1315*S+S//2
                sp.append([p,n,y])
        # Count the distinct tolls on a positive high speed.
        counts=[t+14-6-3*j for j in range(3)]+[7+2]
        assert min(counts)==9
        v=vx-9*A
        # t=22/23: at most x=2412.5; the new cast burns a movement.
        x=2412*S+S//2
        paid=x+(34-(t+14)-1)*(v+E)+S
        assert paid<2477*S-S//2
        if c:
            x35=max(x+10*(v+E)+160003,x+11*(v-A+E))
        else:
            x35=max(x+12*(v+E),2413*S+8*(vx-7*A+E)+8*160003)
        assert x35<2480*S+S//2
        rows.append(dict(stamp=t,stored=vx,vertical=arr,dashHeight=sp,counts=counts,fee34=paid,peak35=x35))
    assert sum(min(i*7499,44994)+max(i-6,0)*14999-3 for i in range(1,10))>6*S
    assert 414020+E<7*S and 34-9<26
    return rows
def trailing():
    # One day later the same velocity cap would be unsound. Allow 430.
    assert 2332*S+4*430003 < 2362*S-S//2
    v5=430000-5*A
    v6=(32*S+S//2+5*E-15*A)//5 + R
    assert v5==408350 and v6<=417020
    assert run(6,v5-A)<40*S and run(6,v6-A)>40*S
    assert run(5,v6-A)<40*S and 8*S>v6+E
    V=[v5-9*A,v6-8*A]
    C=[2412*S+S//2+(10-c)*(u+E)+S for c,u in enumerate(V)]
    X=[2412*S+S//2+(11-c)*(u+E)for c,u in enumerate(V)]
    assert max(C)<2477*S-S//2 and max(X)<2480*S+S//2
    return dict(pulse=[v5,v6],rates=V,by33=C,by34=X)
if __name__=='__main__':
    print(clocks()['west'],invoice()['late'],seam())
    print([a['peak35']for a in ramp()])
~~~~~~

<a id="src-corner-py"></a>
## corner.py

[回到本节](README.md)

~~~~~~python
"""An independent, order-preserving test after the low spring. All times paid."""
import approach as a
from girder import *

def launch(p,n):
    need(1<=p<=n,'cast time')
    u=x=0
    for i in range(1,n+1):
        if i<p:u=min(u+10834,90000)
        elif i==p:continue
        elif i<=p+10:u=169707
        elif i==p+11:u=113140
        else:u=max(u-4330,90000)
        x+=u+3
    return x
def first():
    v=a.ramp();w=a.trailing()
    cap=max([c['peak35'] for c in v]+w['by34'])
    need(cap==148827953,'eligibility')
    y=1318*a.S+a.S//2+7*185003+10*169710+sum(max(0,84857-i*7499)for i in range(12))
    need(y<1385*a.S-a.S//2,'early height')
    table=[];target=2537*a.S+a.S//2
    for t in range(9,35):
        d=max(launch(p,t)for p in range(9,t+1))
        need(d==launch(min(t,17),t) or t<33,'independent maximum')
        table.append([t,d,target-d,cap+d-target])
    need(max(x[-1]for x in table[:-1])==-967 and table[-1][-1]>0,'handover band')
    need(2480*a.S+a.S//2+launch(17,33)>=target,'coarsening check')
    return dict(early=y,maximum=cap,lines=table)

def trials():
    # Use a second, observed, 40-read spring donor as a check on distinguishing
    # the earliest bounce from the earliest proven door in the finite panel.
    base=tape(-1);trial=plan(546);alt=assemble(list(testset())[35])
    reference=g.sim.expand(base)
    need(len(reference)==1549 and len(g.sim.expand(trial))==1437,'raw')
    swap=trial+g.sim.compress(reference[1443:])
    out=[]
    with Batch() as b:
        through=b.run([request(g.ROW)])[0]
        control=data('native',g.ROW,through)
        need(control[1]==native()[0] and control[1][-1]==2887,'whole')
        for k,(inp,bounce) in enumerate([(base,1338),(trial,1332),(alt,1337),(swap,1332)]):
            r=b.run([req(inp)|dict(rows='all')])[0];t=marks(r)
            need(r['stop']=='done' and len(t)==(10 if k in (0,2) else 9),'arrival')
            j=r['times'].index(C*bounce)+1;s=r['frames'][j-1][1:]
            need(s[2:6]==[0,-185,'Normal',1] and s[0]>=2476.5,'strike')
            R={};Z=g.sim.expand(inp)
            if k in (0,1):
                tags=[1022,1023,1037,1038,1070,1071,1159,1178,1194,1195,1210,1228,1229,1230,1238,
                      1240,1251,1252,1257,1297,1303,bounce]
                qu=[r['times'].index(d*C)+1 for d in tags]
                queries=[req(g.sim.compress(Z[:l]))|dict(player=True)for l in qu]
                for d,l,f in zip(tags,qu,b.run(queries),strict=True):
                    u=f['player'];body=r['frames'][l-1][1:]
                    need(f['time']==C*d and f['frames'][-1]==r['frames'][l-1],'prefix')
                    R[d]=[l,body,{name:u[name]for name in ('Position','movementCounter','Speed','Dashes',
                       'Stamina','dashAttackTimer','dashCooldownTimer','varJumpTimer','varJumpSpeed',
                       'jumpGraceTimer','wallSpeedRetentionTimer','wallSpeedRetained','wallBoostTimer',
                       'hopWaitX','wasDucking','AutoJump','LiftSpeedGraceTime','liftSpeedTimer','DashDir')}]
                need(R[1022][2]['Position']==[1699,-1040]and R[1022][2]['movementCounter'][1]==0
                     and R[1023][1][3]==-105 and R[1037][2]['Position']==[1732,-1078]and
                     R[1038][1][2:4]==[170,-160]and R[1070][1][1:4]==[-1136,240,0]and
                     R[1071][1][2:4]==[325,-52.5]and R[1159][1][0:2]==[2012,-1205]and
                     R[1178][1][2:4]==[170,-160],'B to upper')
                start=t[7][1];end=t[8][1]-40
                film=[r['frames'][start-1][1:]]+[r['frames'][l][1:]for l in range(start,end)if r['times'][l]!=r['times'][l-1]]
                need(phase(film)==[35,63,16,34,35,36,44,46] and
                    R[1194][2]['Position']==[2043,-1288]and R[1195][1][-1]==1,'western and hyper')
                e=R[1297][2]
                need(e['Position']==[2332,-1315]and e['movementCounter']==[0,0]and e['Speed']==[[394,400][k],-105]
                   and e['jumpGraceTimer']==0 and e['Dashes']==1 and e['wallSpeedRetentionTimer']<=0
                   and e['wallBoostTimer']<=0 and not e['AutoJump']and not e['wasDucking']and e['varJumpTimer']<7/60
                   and e['varJumpSpeed']==-105 and e['dashAttackTimer']<=0,'velocity class')
                if k==0:need(film==route(0) and s[0]==2492.4167,'control slat')
                else:
                    a0,z=samples('girder');m=response(r)
                    need(m==[a0[546][0],1332,z[a0[546][2]]] and s[0]==2480.317,'spring witness')
            picks=[]
            for d in [0,17,27,28,39,48,51,60,61]:
                l=next((l for l in range(j-1,len(r['times']))if r['times'][l]==(d+bounce)*C),None)
                if l!=None:picks.append([d,r['frames'][l][1:]])
            if k in (0,2):need(t[9][0]==1438,'original delivery')
            if k==0:need(picks[2][1][0]>=2537.5 and picks[3][1][3]==-105,'official corner')
            if k==3:need(r['time']==1432*C and r['room']=='6c' and
                 r['frames'][-1][1:3]==[2564,-1392]and picks[3][1][3]<-160,'missing corner')
            out.append(dict(label=['control','546','transfer35','546+control'][k],inputs=digest(inp),spring=bounce,
                cuts=t[7:],shots=picks,landmarks=R,stop=[r['stop'],r['room'],r['time']//C]))
    return dict(native=control,exam=out)
if __name__=='__main__':
    print(first()['lines'][-2:])
    for v in trials()['exam']:print(v['label'],v['stop'],v['shots'][:4])
~~~~~~

<a id="src-girder-py"></a>
## girder.py

[回到本节](README.md)

~~~~~~python
"""Archive-derived 6c challenge: independently re-price every recorded 2nd spring input."""
from handover import *
@lru_cache(None)
def proposal():
    A=pack('ferrule/spring-roots')
    return [g.join(a,enter_after_last=True)for a in A],pack('ferrule/spring-paid')
def plan(i):
    A,B=proposal()
    k,h,*_=B[i]
    return A[k]+unpack(h)
def response(r):
    c=marks(r)
    need(len(c)==9 and r['stop']=='done','second spring entry')
    F=r['frames'];D=r['times'];t,j=c[-1][:2];v=F[-1][1:]
    need(v[2:4]==[0,-185]and 2476.49<v[0]<2499.51,'second spring')
    q=[row[1:]for k,row in enumerate(F[j:],j)if D[k]!=D[k-1]]
    return [c[7:],D[-1]//C,q]
def gatherSprings(write):
    A,B=proposal()
    R=parallel(list(range(len(B))),plan,response)
    Z=[];bodies={}
    for (i,h,t,p,fr),(c,u,q)in zip(B,R,strict=True):
        need(u==t and q[-1]==p and u-c[1][0]==len(q),'spring fee')
        Z.append([c,u,bodies.setdefault(compact(q),len(bodies))])
    print('spring offers',len(B),'body tracks',len(bodies),flush=True)
    check(HERE/'girder.gz',[Z,list(map(json.loads,bodies))],write)
def survey():
    Z,S=samples('girder')
    tmp=Counter();q1=Counter();cuts=Counter();far=defaultdict(list)
    for j,((m,e),t,i) in enumerate(Z):
        v=S[i]
        tmp[(e[3],e[5],e[6])]+=1
        if e[3]==-1315 and e[5]==-105 and e[4]>=380:
            q1[(e[0],e[4])]+=1
            k=next((l for l,x in enumerate(v,1)if x[4]=='Dash'),None)
            cuts[k]+=1
            far[len(v)].append([v[-1][0],e[4],k,j])
    print(tmp.most_common(6),q1.most_common(10),cuts.most_common(9))
    print([(j,max(t))for j,t in sorted(far.items())[:9]])
if __name__=='__main__':
    if '--replay'in sys.argv:gatherSprings('--write'in sys.argv)
    survey()
~~~~~~

<a id="src-handover-py"></a>
## handover.py

[回到本节](README.md)

~~~~~~python
"""Held-out inputs for the proposed price at 6c. Never transplant state."""
from sitecheck import *
def pack(n):return json.loads(gzip.open(H/(n+'.gz')).read())
ROOTS='ferrule/latent-roots'
PAIRS=[
('ferrule/spring-roots','ferrule/spring-doors'),
('ferrule/spring-roots','ferrule/step6-doors'),
('ferrule/under-live-roots','ferrule/under-doors'),
('ferrule/latent-roots','ferrule/last6-doors'),
('lantern/mason-roots','lantern/mason-doors')]
def parent(p):return p[-1] if len(p)==4 else p
@lru_cache(None)
def supply():
    v=[parent(p)for p in pack(ROOTS)]
    t={'n':g.ROW[9]}
    ref=[]
    for j,(a,b)in enumerate(PAIRS):
        roots=pack(a)
        for k,(i,h,day,fin)in enumerate(pack(b)):
            w=unpack(h);ref.append((parent(roots[i]),w,day,fin))
            t.setdefault((j,i),w)
    return v,list(t.values()),ref
def testset():
    a,l,cd=supply()
    yield from [(p,t)for p,t,d,x in cd]
    for j,w in enumerate(a):
        # Cross every original entry with the formal word, and all donor
        # families near the original earliest label for each altitude.
        f=pack4()[j]
        for t in l if f[0]<=1298 or j%7==0 else l[:1]:yield w,t
@lru_cache(None)
def pack4():return pack(ROOTS)
def assemble(v):
    p,t=v
    return g.join(p+[t],enter_after_last=True)+['8,R']
def summer(v):
    t=marks(v)
    need(len(t)>=9,'ancestor')
    i,j=t[7][1],t[8][1]
    b=v['frames'];d=v['times']
    cells=[[r[0]-fbase,d[s]//C,*r[1:5]] for s in range(j,len(b)) if (r:=b[s])[1]!=None
            and r[4]==-185 and b[s-1][4]!=-185]
    end=t[9]if len(t)>9 else []
    part=[b[i-1][1:]]+[b[k][1:]for k in range(i,j-40)if d[k]!=d[k-1]]
    tstamp=entry(part)
    return [t[7:9],tstamp,part[tstamp]if tstamp else [],cells,end,v['stop'],v['room']]
def collect(write):
    jobs=list(testset());v=parallel(jobs,assemble,summer)
    check(HERE/'transfers.gz',v,write)
def analyze():
    v=samples('transfers');a,l,cd=supply()
    routes=list(testset())
    need(len(routes)==len(v),'requests')
    early=[];surprises=[];delivered=[];best=defaultdict(list)
    for j,(asks,res)in enumerate(zip(routes,v)):
        (m,e),k,t,f,out,st,r=res
        if j<len(cd):
            need(out and out[0]==cd[j][2]+40,'control '+str(j))
        if k and e[0]-m[0]-k-40<63:surprises.append((j,m[0]+k,e))
        if out:
            billed=out[0]-e[0]
            s=billed+value(9,e[2],e[3])-1438
            if s<0:early.append((j,s,e,out))
            delivered.append([j,billed,e[3],out[0]])
        for _,cost,x,y,u,vv in f:
            if x>=2476.5 and -1318.51<y<-1317.49:best[cost].append([x,y,j])
    print('probes',len(v),'actual',len(delivered),'surprises',len(surprises),surprises[:2],'cheap',len(early),early[:2])
    print(Counter(tuple(d[1:])for d in delivered).most_common(7))
    return dict(length=len(v),controls=len(cd),sellers=len(a),buyers=len(l),early=early,short=surprises,
         ok=sorted(Counter(tuple(d[1:])for d in delivered).items()),receipts=[[k,len(t),max(t)]for k,t in sorted(best.items())])
if __name__=='__main__':
    if '--replay'in sys.argv:collect('--write'in sys.argv)
    a=analyze();print(a['receipts'][:8])
~~~~~~

<a id="src-prove-py"></a>
## prove.py

[回到本节](README.md)

~~~~~~python
"""Check the arithmetic without custom tactics or native deciders."""
from pathlib import Path
import re,subprocess,sys,hashlib
D=Path(__file__).resolve().parent
LEAN=D.parents[1]/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
def finish(write=False):
    file=D/'Causeway.lean'
    before=file.read_text(encoding='utf8').split('-- end-of-claims')[0].rstrip()
    names=re.findall(r'^theorem (\w+)',before,re.M)
    raw=before+'\n\n-- end-of-claims\n'+'\n'.join('#print axioms '+x for x in names)+'\nend Causeway\n'
    if write:file.write_bytes(raw.encode())
    assert file.read_bytes()==raw.encode()
    p=subprocess.run([LEAN,'-DwarningAsError=true','-j3',str(file)],capture_output=True,
                   encoding='utf8',timeout=410)
    if p.returncode or p.stderr or len(p.stdout.strip().splitlines())!=len(names):
        print(p.stdout[:2200],p.stderr[:330]);raise ValueError('proof')
    z=p.stdout.strip().splitlines()
    for name,row in zip(names,z,strict=True):
        assert row.startswith("'Causeway."+name+"'")and 'sorryAx'not in row and 'ofReduceBool'not in row
        if name.endswith('Check'):assert 'does not depend on any axioms'in row
    return z
if __name__=='__main__':print(finish('--update'in sys.argv))
~~~~~~

<a id="src-sitecheck-py"></a>
## sitecheck.py

[回到本节](README.md)

~~~~~~python
"""Whole-prefix replays to audit the upper branch. No surrogates or state edits."""
from pathlib import Path
import sys,zlib
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'relay6'))
from spans import *
def samples(name):
    return json.loads(gzip.open(HERE/(name+'.gz')).read())
def study(v):
    s=marks(v)
    need(len(s)==10 and v['stop']=='done','panel end')
    j,M=s[7][1],s[8][1]-40
    fs,ts=v['frames'],v['times']
    body=[fs[j-1][1:]]
    for k in range(j,M):
        if ts[k]!=ts[k-1]:
            need(ts[k]-ts[k-1]==C,'clock unit')
            body.append(fs[k][1:])
    need(len(body)==s[8][0]-s[7][0]-39 and fs[M-1][1:]==body[-1],'charge')
    return [s[5:],zlib.compress(compact(body).encode('utf8'),1)]
def gather(write=False):
    j=unpackfile('panel')
    src=sources()[0]
    idx=[-1]+list(src)
    need(idx==[r[0]for r in j],'index')
    q=parallel(idx,tape,study)
    tab={};v=[]
    for (s,z),r in zip(q,j,strict=True):
        need(s==r[-1],'dates')
        v.append(tab.setdefault(z,len(tab)))
    full=[json.loads(zlib.decompress(z))for z in tab]
    print('films',len(v),'distinct body tracks',len(full),flush=True)
    check(HERE/'surveys.gz',[v,full],write)
def route(i):
    x,y=samples('surveys')
    return y[x[i]]
def entry(z):
    return next((k-1 for k in range(1,len(z)) if z[k][6] and
        2020.5<=z[k-1][0]<=2043.5 and -1288.5<=z[k-1][1]<=-1287.5 and z[k-1][3]>=0),None)
def middles(z):
    return [k for k in range(1,len(z))if z[k][3]==-105 and z[k][6] and z[k-1][1]<=-1287.49
         and z[k-1][1]>=-1288.51 and 2108.49<=z[k-1][0]<=2171.51]
def phase(z):
    t=entry(z)
    if t is None:return None
    a=z[t:];j=middles(a)
    if len(j)!=1:return [t,len(a)-1,j]
    j=j[0]
    p=next((k for k in range(j+1,len(a))if a[k][4]=='Dash'),None)
    # The F0 can already be on top, followed by an immediate hyper.
    b=next((k for k in range(p+1,len(a))if a[k][3]==-52.5),None)if p else None
    m=next((k for k in range(p,b)if -1328.501<a[k][1]<-1327.499 and a[k][4]=='Dash'),None)if b else None
    c=next((k for k in range(b+1,len(a))if a[k][3]==-105),None)if b else None
    s=next((k for k in range(c+1,len(a))if a[k][4]=='Dash'),None)if c else None
    return [t,len(a)-1,j,p,m,b,c,s]
def stats():
    ids,tracks=samples('surveys')
    t=Counter();s={}
    for i in set(ids):
        z=tracks[i];key=str(phase(z))
        t[key]+=1;s.setdefault(key,i)
    print(len(t),[(k,n,s[k])for k,n in t.most_common(12)])
if __name__=='__main__':
    if '--replay'in sys.argv:gather('--write'in sys.argv)
    stats()
~~~~~~

<a id="src-sprint-py"></a>
## sprint.py

[回到本节](README.md)

~~~~~~python
"""Upper envelopes at the first eastern action. No input or witness required.
Units: 60000 per px, 1000 per px/s. Use the physical contract in HIGH.md."""
from collections import Counter
S=60000; A=4330; B=6660; R=40000; E=3
LOW=2284*S+30000; UP=2219*S+30000; SLIP=UP+S; GO=2324*S+30000
X0=2172*S+30000
def run(n,v):return n*(v+E)-A*n*(n-1)//2
def mul(u):return (u*6+4)//5+1
def head(q,d):
    # Up through d free reads, counting the first hyper. Give the
    # earliest conceivable ordinary jump after it, seven reads later.
    p=X0+q*(240000+E)+run(d,325000)+max(d-7,0)*(R+A-B)
    v=325000-(d-1)*A+(d>=8)*(R+A-B)
    return p,v
def endcap(n,v,jump):
    # Single jump at first grounded opportunity dominates delaying
    # that impulse after the collision. At most one further dash.
    if n==0:return 0
    u=v+jump
    air=run(n,u)
    after=[(n-1)*(max(325000,mul(v))+E)]
    for k in range(1,n):
        after.append(run(k,u)+(n-k-1)*(max(325000,mul(u-A*(k-1)))+E))
    return max([air]+after)
def lines(t0,ready,last,discount=0):
    # q includes paid waiting and motion before the final upper hyper or super.
    for q in range(1,last-t0+1):
        base=t0+q
        for d in range(1,last-base+1):
            x,v=head(q,d);s=base+d+1
            # No post-slat dash yet. Stop here, or touch a second floor.
            yield 'foot',x,[q,d,0]
            if x>=LOW:
                yield 'walk',x+(last-base-d)*(max(v,325000)+R+E),[q,d,0]
            if s>last or s<ready:continue
            # Convert at the high surface; no later opportunity to refill
            # there unless the trajectory goes to the late branch.
            t=last-s
            vel=mul(max(v,170000))
            yield 'ground',min(x,UP)+min(t,10)*(vel+E)+max(0,t-10)*(325000+E),[q,d,s,t,vel]
            # Air, or a premature dive off the top's forward edge.
            for slide in (0,1):
                for a in range(1,last-s+1):
                    n=last-s-a
                    z=[q,d,s,a,n,slide]
                    u=max(v,325000)
                    y=x+a*(u+E)
                    if slide:y=min(y+4*S,SLIP+(a-1)*(u+E))
                    yield 'dry',y,z
                    if y>=LOW:
                        yield 'plain',y+n*(u+R+E),z
                    # A true diagonal-down landing with a fresh multiplier.
                    u=max(v,170000)
                    y=x+(u+E)*min(11,a)+run(max(0,a-11),u-A)
                    if slide:
                        y=min(y+4*S,SLIP+(min(11,a)-1)*(u+E)+run(max(0,a-11),u-A))
                    if y<LOW-discount:continue
                    u-=A*max(0,a-11)
                    if a>=11:yield 'ultra',y+endcap(n,mul(u),R-B),z+[y,u]
                    else:yield 'early',y+n*(400000+E),z+[y,u]
def metrics(t0=34,ready=45,last=62):
    M={};c=Counter()
    for typ,y,r in lines(t0,ready,last):
        c[typ]+=1
        if typ not in M or y>M[typ][0]:M[typ]=[y,r]
    return {k:[c[k],round(v[0]/S,5),v[1]]for k,v in M.items()}
if __name__=='__main__':
    for t,r in [(34,45),(37,43)]:print(t,r,metrics(t,r))
~~~~~~

<a id="src-verify-causeway-py"></a>
## verify_causeway.py

[回到本节](README.md)

~~~~~~python
"""Offline challenge and arithmetic verifier. See HIGH and GIRDER for physical hypotheses."""
from girder import *
import subprocess, importlib.util
import sitecheck, handover, girder, corner, approach, sprint
spec=importlib.util.spec_from_file_location('causeway_lean',HERE/'prove.py')
kernel=importlib.util.module_from_spec(spec)
spec.loader.exec_module(kernel)
def pins():
    for k in ('sitecheck','handover','girder','corner','approach','sprint'):
        need(Path(sys.modules[k].__file__).resolve().parent==HERE,'local module '+k)
    need(sh(BASE/'certificate.json')=='54c64876ea8db2cc735071bc91c674f274e665dc998630749d9cdda3403ac4c3','base')
    files=[*sorted(HERE.glob('*.py')),HERE/'Causeway.lean',BASE/'spans.py',BASE/'certificate.json',
           BASE/'panel.gz',BASE/'PROOF.md',P/'method/cases.py',P/'method/hypothesis.py',P/'quartet/bank.py',
           LOC/'native_splits.tsv',LOC/'result.json',g.START,atlas.__globals__['SAVED']]
    names={ROOTS,'ferrule/spring-paid','folios/films','folios/words',*chain.from_iterable(PAIRS)}
    files.extend(H/(s+'.gz')for s in sorted(names))
    return dict(files={x.relative_to(ROOT).as_posix():sh(x)for x in files},
        payloads={k:hashlib.sha256(gzip.open(HERE/(k+'.gz')).read()).hexdigest()for k in ('surveys','transfers','girder')},
        tools=dict(lean=sh(kernel.LEAN),sim=sh(g.EXE),map=sh(atlas.__globals__['MAP'])),
        sources={k:sh(KB/(k+'.cs'))for k in ('Player','Actor','Level','Input','Spring','JumpThru','PlayerCollider')})
def terrain():
    m,r,a,F=atlas()
    need((r['6b']['x']+r['6b']['width'],r['6c']['x'],r['6c']['y'])==(2328,2328,-1456),'seams')
    q=sorted([e['x'],-e['y'],e.get('width',0)]for e in r['6b']['entities']if e['type']=='jumpThru')
    need(q==[[2024,1288,16],[2032,1128,32],[2152,1288,16],[2160,1328,16]],'slats')
    j=sorted([e['x'],-e['y']]for e in r['6c']['entities']if e['type']=='spring')
    need(j==[[2376,1328],[2488,1312]],'springs')
    body=[]
    for y in range(1288,1425,8):
        x0=2008;x1=2616;cut=[]
        for x in range(x0,x1,8):
            if (x//8,-y//8) in F:
                if not cut or cut[-1][1]!=x:cut.append([x,x])
                cut[-1][1]+=8
        body.append([y,cut])
    R=dict(body)
    for z in ([1288,2112,2152],[1320,2112,2160],[1320,2176,2216],[1328,2176,2216],
             [1304,2288,2384],[1328,2368,2384],[1336,2416,2424],[1344,2408,2424],[1312,2480,2496],
             [1392,2544,2616],[1416,2568,2616]):
        y,l,h=z
        need([l,h]in R[y],('edge',z,R[y]))
    return dict(slats=q,springs=j,solids=body)
def filmStudy():
    ids,full=samples('surveys');old=unpackfile('panel')
    need(len(ids)==len(old)==18901 and len(full)==4221 and set(ids)==set(range(len(full))),'survey count')
    costs=Counter();days=Counter();fast=Counter();fn=Counter();schedules=Counter()
    close=0; early=0
    for i,v in enumerate(full):
        f=phase(v)
        if not f:continue
        t,c,j,p,m,h,k,s=f;z=v[t:];costs[c]+=1
        need(z[0][4]=='Normal'and z[0][2]<=170 and z[0][0]<=2043.5 and z[0][3]>=0 and
            j>=16 and z[j][6]and z[j-1][0]>=2108.5 and z[j][3]==-105,'west '+str(i))
        need(all(a[4]=='Normal'and a[1]<=-1287.49 and (a[1]>-1295.5 or a[0]>=2115.5)for a in z[j:p]),'rise')
        o,r=(34,45)if p>=33 else (37,43)
        need(p>=31 and h>=o+2 and s>=r and z[o][0]<=2172.5 and m is not None and
             all(a[4]=='Dash' and a[0]>=2163.5 and 0<=a[2]<=240 for a in z[p:h]),'clock '+str(i))
        early+=int(h==p+1 and m==p)
        need(z[h-1][0]<=2172.5+4.00005*(h-1-o)and k-h>=7 and all(-1349.51<a[1]<-1303.49 for a in z[h:])and
             all(a[0]<=b[0]for a,b in zip(z[h-1:],z[h:])),'release '+str(i))
        x,vv=sprint.head(h-1-o,s-h)
        need(z[s][0]<=(x+20)/sprint.S and z[s-1][2]<=vv/1000 and s+11==c-6
             and z[s+11][1]==-1304 and z[s+11][4]=='Normal' and z[c][1]==-1314.5 and
             all(w[3]==-105 for w in z[c-5:]),'finish '+str(i))
        need(c>=63 and z[62][0]<=2323.89 and z[c][0]>=2324.5,'paid')
        close=max(close,z[62][0])
        if c==63:
            schedules[(p,h,k,s)]+=1;fast[round(z[c][2])]+=1
            need((h,s)==(36,46)and z[c][2]<=400.131,'fast seam')
    for i,idx in enumerate(ids):
        v=full[idx];f=phase(v)
        if not f:continue
        t,c=f[:2];m,e,n=old[i][4][2:]
        need(e[0]==m[0]+t+c+40 and e[2]==2332 and e[3]==-1315 and e[4]==round(v[-1][2])
             and e[5]==-105 and e[6]=='Normal','6c')
        days[c]+=1
        if c==63:fn[e[4]]+=1
    need(costs=={63:3588,64:519,65:94,66:12,67:1} and days[63]==18169 and early==2 and
         set(fast)=={390,392,394,396,398,400},'frequencies')
    return dict(distinct=len(full),distinctPrices=sorted(costs.items()),prices=sorted(days.items()),
        unclassified=len(ids)-sum(days.values()),distinctGate=sorted(fast.items()),gate=sorted(fn.items()),
        tight=sorted(schedules.items()),immediate=early,best62=close)
def springStudy():
    z,V=samples('girder')
    need(len(z)==14837 and len(V)==14751 and set(x[2]for x in z)==set(range(len(V))),'pool')
    groups=Counter();best=defaultdict(list);edges=Counter()
    for h,((m,e),f,i)in enumerate(z):
        w=V[i];n=len(w)
        need(n+e[0]==f and w[-1][2:4]==[0,-185]and w[-1][0]>=2476.5,'spring')
        if e[3]!=-1315:continue
        need(e[2]==2332 and e[5:]==[-105,'Normal',1,0]and 377<=e[4]<=430,'basis')
        p=next(k for k,r in enumerate(w,1)if r[4]=='Dash')
        cj=int(w[5][3]==-105 and w[4][3]>-104.99)
        edges[(e[0],e[4])]+=1
        if w[p][3]<0:
            groups['up']+=1;continue
        need(w[p][3]==0 and all(not r[6]and r[4]in ('Normal','Dash')for r in w)and
             all(int(r[0]+.5)<=int(s[0]+.5)for r,s in zip(w,w[1:])) and
             all(j==6 for j in range(2,p)if w[j-1][3]==-105 and w[j-2][3]>-104.99),'motion')
        need((w[4][2]==0 or w[5][2]==0) and w[7+cj][1]<=-1327.48 and w[7+cj][3]<=-59.98
             and p>=18 and w[p-1][0]>=2403.5 and w[p+1][0]>=2412.5,'roofs')
        if p<=22+cj:
            key=g.sim.expand(plan(h))[e[1]+p-1].split(',')
            need('Z'in key or 'V'in key or ('D'in key and 'X'in key),'demo binding')
            groups['low']+=1
        else:groups['late']+=1
        lower=35 if e[4]<=400 else 34
        need(n>=lower and (n>lower or w[-1][0]<=148827953/60000+.0002),'local bill')
        best[f].append((w[-1][0],h,e[0],e[4],n))
    need(groups=={'late':13066,'low':1441,'up':325}and min(best)==1332 and edges[1298,405]==1304,'bands')
    return dict(sources=len(z),distinct=len(V),sorted=sorted(groups.items()),outside=len(z)-sum(groups.values()),
       gate=sorted(edges.items()),springs=[[t,len(d),max(d)]for t,d in sorted(best.items())])
def verify(write=False,full=False):
    need(__debug__,'no -O')
    if full:
        subprocess.run([sys.executable,str(BASE/'verify_relay.py')],check=True,timeout=240)
        sitecheck.gather(False)
        handover.collect(False)
        girder.gatherSprings(False)
    a=pins()
    geo=terrain();b=filmStudy();d=springStudy();h=handover.analyze()
    need(not h['early']and not h['short'] and h['length']==28999 and h['controls']==297,'swap table')
    print('active',b['distinctPrices'],'spring',d['springs'][:3],flush=True)
    s=corner.trials()
    reach=dict(pillar=approach.clocks(),charge=approach.invoice(),seam=approach.seam(),
          ramp=approach.ramp(),late=approach.trailing(),corner=corner.first())
    L=kernel.finish(False)
    need(len(L)==20 and sum('does not depend on any axioms'in x for x in L)==11,'Lean')
    val=dict(scope='Conditional envelopes only; global bound unchanged at 2064; no game actions.',
         pins=a,map=geo,proof=reach,lean=L,empirical=dict(gate=b,spring=d,transfers=h,examples=s))
    result=HERE/'certificate.json'
    v=(compact(val)+'\n').encode('utf8')
    if write:result.write_bytes(v)
    need(v==result.read_bytes(),'reproducibility')
    print('verified',sh(result),'full',full,flush=True)
if __name__=='__main__':verify('--write'in sys.argv,'--full'in sys.argv)
~~~~~~
