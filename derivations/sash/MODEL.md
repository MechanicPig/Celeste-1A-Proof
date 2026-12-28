# sash · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Sash.lean](Sash.lean)

- [bridge.py](#src-bridge-py)
- [buy.py](#src-buy-py)
- [cast.py](#src-cast-py)
- [check_sash.py](#src-check-sash-py)
- [detour.py](#src-detour-py)
- [drift.py](#src-drift-py)
- [flare.py](#src-flare-py)
- [inlet.py](#src-inlet-py)
- [prove_movies.py](#src-prove-movies-py)
- [shop.py](#src-shop-py)
- [skate.py](#src-skate-py)
- [spokes.py](#src-spokes-py)
- [tap.py](#src-tap-py)
- [thread.py](#src-thread-py)
- [trim.py](#src-trim-py)
- [turf.py](#src-turf-py)

<a id="src-bridge-py"></a>
## bridge.py

[回到本节](README.md)

~~~~~~python
from cast import *
slot=(3813,'L',0,1,9,0)
left=turn+exitW+['10,L','6','12,J','1,K,G','3,K','40']
right=load('paired')[slot][2]
def paths():
    for i in range(1,8):
        for j in range(16,23):
            for a in range(6,10):
                for h in range(11,18):
                    yield [str(i)+',R',str(j)+',L',str(34-j-i),'1,R,X',str(a+3)+',R',str(h)+',R,J']
def pick():
    a=list(paths());z=[]
    for u,r in zip(a,local9((right+w for w in a),True,True)):
        f=r['frames'][-1]
        if r['room']=='10a' and f[6] and 3884.4<f[1]<3895.6 and -2245<f[2]< -2234:z.append(u)
    print(len(a),len(z),flush=True)
    q=[]
    for u,r in zip(z,local9((right+w+TAIL[5:]for w in z),False,True)):
        t=r['events'][-1]
        if r['stop']=='cutscene' and t[1:]==['cutscene','end_city']:
            q.append((price(r)+1968,t[2],u,r['stop']))
    print('found',len(q),sorted(q)[:3])
    pack(q,'links.json')
if __name__=='__main__':pick()
~~~~~~

<a id="src-buy-py"></a>
## buy.py

[回到本节](README.md)

~~~~~~python
from skate import *
def faster():
    v=catalog('released.json')
    for hand in ['L','R']:
        t=stand(3828)[:-1]
        for j in (0,1,2,3):
            for a in [['12,J','8,R,X','3,G,J,R'],['10,J','5,R,D,X','6,G,J,R'],['15,J','5,R,D,X','2,G,J,R']]:
                yield t+([str(j)]if j else[])+a+['1,K,'+hand]
    for k,(n,w) in v.items():yield w[:-1]
def new():
    edge(list(faster()))
    for k,(n,u) in catalog('released.json').items():
        if n>2099:print(k,n)
def fuse():
    ranks=[]
    for *q,w in read(S/'refunds.json'):
        x,f,d,b,t,l=q
        ranks.append([x,f,d,b,t,l,'-',0,w])
    for *q,n,w in read(S/'marked.json'):
        x,f,b,t,l=q
        ranks.append([x,f,0,b,t,l,'-',1,w])
    for *q,n,w in read(S/'released.json'):
        x,f,e,k=q
        ranks.append([x,f,0,0,0,0,k,e,w])
    print('rows',len(ranks));pack(sorted(ranks),'words.json')
if __name__=='__main__':new();fuse()
~~~~~~

<a id="src-cast-py"></a>
## cast.py

[回到本节](README.md)

~~~~~~python
"""Candidate inputs only, on the unchanged authentic 9b entry. Final
receipts are independently re-run beginning at the original chapter."""
import sys,itertools,json,math
from pathlib import Path
S=Path(__file__).resolve().parent
sys.path.insert(0,str(S.parent/'underpass'))
import heads_check as hc
from find import *
origin=read(D/'9b.state')['frame']
def local9(jobs,raw=False,mode=False):
    # Use documented 1-read outputs and/or short trajectories, never player writes.
    fn=lambda a:dict(inputs=a,stop_on_room=not mode,rows='all' if raw else 'last',player=True,time=True)
    yield from go(jobs,True,fn=fn,part=125)
def life(t):return max(0,math.ceil(t*60))
def mask(p):
    x=p['Position'][0]
    return x,p['Facing'][0],int(p['wasDucking']),p['wallBoostDir']if p['wallBoostTimer']>0 else 0,life(p['wallBoostTimer']),p['moveX'],life(p['wallSpeedRetentionTimer']),p['wallSpeedRetained'] if p['wallSpeedRetentionTimer']>0 else 0
arms=read(DEST/'certificate.json')['walk']
def stand(x,side='east'):
    return SIDE[side]+arms[side][str(x)]
def pack(data,fn):
    (S/fn).write_bytes((compact(data)+'\n').encode('utf8'))

def key(p):
    # Returns a potential signature, subject to full control checks in verify.py.
    x,f,d,b,t,m,l,v=mask(p)
    if x not in COLS or not t or p['hopWaitX'] or p['dashAttackTimer']>0:return
    if p['DashDir'][0] and p['DashDir'][1]>0:return
    if l and not(x==3812 and v<0 or x==3828 and v>0):return
    # Don't use the left-wall deletion lemma if a refund toward it could pay!
    if x==3812 and b<0 and l:return
    if b==m:
        if l and v*b>0:return
        return x,f,d,b,0,0
    if t==1:return
    if x==3812 and b>0:l=0
    return x,f,d,b,t,l if l>=2 else 0
def consider(group,book,other=None):
    plans=list(group)
    for w,r in zip(plans,local9(plans),strict=True):
        if not r['events'] or r['events'][-1][1:]!=['room','10a']:continue
        p=r['player'];tag=key(p)
        if tag is None:continue
        e=r['events'][-1][0]-origin
        w=sim.compress(sim.expand(w)[:e])+['40']
        n=(price(r)+40,e,w)
        book[tag]=min(book.get(tag,n),n)
        if other is not None:
            z=mask(p)
            other[z]=min(other.get(z,n),n)
    return len(plans)
def jumps(side='east',ab=False):
    for x in [3812,3813,3814,3826,3827,3828]:
        d='L'if x<=3814 else'R';e='R'if d=='L'else'L'
        c=stand(x,side)
        for duck in [0,1]:
          for advance in ([0] if not ab else [1,2,3]):
            for h in range(1,20):
                seq=['J,D' if duck else 'J']+['J']*(h-1)
                if advance:seq[-min(h,advance):]=[k+','+d for k in seq[-min(h,advance):]]
                for hold in (16,1,3,5,7,9):
                    post=['G,K']+['K']*(hold-1)+['']*(16-hold)
                    yield c+sim.compress(seq+post)
def out(book):
    print(len(book),len(set(q[:3]for q in book)))
    for x,d in itertools.product((3812,3828),(0,1)):
        print(x,d,sorted((n,w)for xx,f,k,u,n,w in book if xx==x and k==d and u==(1 if x==3812 else -1)))
def dump(book,name):
    pack([list(tag)+[n,l,w]for tag,(n,l,w) in sorted(book.items())],name+'.json')
def load(name):
    return {tuple(row[:-3]):tuple(row[-3:])for row in read(S/(name+'.json'))}
if __name__=='__main__':
    h={};hist={}
    print(consider(jumps(),h,hist))
    out(h);dump(h,'jump');dump(hist,'detail')
~~~~~~

<a id="src-check-sash-py"></a>
## check_sash.py

[回到本节](README.md)

~~~~~~python
"""Audit the conditional extension of the last-E dominance table.
--replay runs all new traces and their contrast controls from chapter start.
"""
from inlet import *
from pathlib import Path
import argparse,subprocess,re,copy
import drift,prove_movies
from interface import KB
from export import atlas,box
def kernel():
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    k=subprocess.run([exe,'-DwarningAsError=true',S/'Sash.lean'],text=True,capture_output=True,timeout=70)
    sig='immediate expired separating saturates tube angle masked compose discard prices cut count'.split()
    v=k.stdout.splitlines()
    need(k.returncode==0 and not k.stderr and not any(t in k.stdout for t in ('sorryAx','ofReduceBool'))
       and len(v)==len(sig) and all("'Sash."+n+"'"in x for n,x in zip(sig,v)),'Lean')
    return v
def contract():
    src=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    def sequence(*s):
        i=-1
        for t in s:i=src.index(t,i+1)
    sequence('if (wallBoostTimer > 0f)','wallBoostTimer -= Engine.DeltaTime;', 'if (moveX == wallBoostDir)',
             'Speed.X = 130f * (float)moveX;', 'Stamina += 27.5f;', 'wallBoostTimer = 0f;',
             'moveX = Input.MoveX.Value;','Facing = facings;','if (wallSpeedRetentionTimer > 0f)',
             'if (Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained))','Speed.X = wallSpeedRetained;',
             'wallSpeedRetentionTimer = 0f;','if (hopWaitX != 0)','base.Update();')
    sequence('private void ClimbJump()', 'if (moveX == 0)','wallBoostDir = 0 - Facing;','wallBoostTimer = 0.2f;')
    sequence('private void OnCollideH','if (wallSpeedRetentionTimer <= 0f)','wallSpeedRetained = Speed.X;',
            'wallSpeedRetentionTimer = 0.06f;','Speed.X = 0f;','dashAttackTimer = 0f;','private void OnCollideV',
            'if (DashDir.X != 0f && DashDir.Y > 0f && Speed.Y > 0f)','Speed.X *= 1.2f;','Ducking = true;')
    sequence('private int NormalUpdate()', 'if (CanDash)', 'if (Ducking && onGround)',
            'float num2 = (onGround ? 1f : 0.65f);','SaveData.Instance.Assists.LowFriction',
            '400f * num2 * Engine.DeltaTime','1000f * num2 * Engine.DeltaTime','if (WallJumpCheck(1))',
            'ClimbJump();','SuperWallJump(-1);','WallJump(-1);')
    sequence('private void DashBegin()','StartedDashing = true;','dashAttackTimer = 0.3f;',
             'beforeDashSpeed = Speed;','Speed = Vector2.Zero;','DashDir = Vector2.Zero;',
             'if (!onGround && Ducking && CanUnDuck)','Ducking = false;')
    sequence('public void BeforeUpTransition()', 'varJumpSpeed = (Speed.Y = -105f);','AutoJump = true;','dashCooldownTimer = 0.2f;')
    pattern=r'\.(?:DashDir|DashAttacking|StartedDashing)\b'
    readers=sorted(p.stem for p in KB.glob('*.cs') if re.search(pattern,p.read_text(encoding='utf-8-sig')))
    need(readers==['FakeHeart','FlyFeather','HeartGem','Player','SummitGem'],'new reader')
    need(src.count('wallBoostTimer = 0.2f;')==1 and
         'if (Math.Abs(DashDir.X) <= 0.2f)'in src and 'DashAttacking && DashDir.Y == 0f'in src,'active consumers')
    return dict(player=sh(KB/'Player.cs'),actor=sh(KB/'Actor.cs'),readers=readers,registers=sorted(FREE|COST))
def throat(F,r):
    def legal(x,y,h):return not (box(x-4,y-h,8,h)&F)
    checked=0
    for h in (6,11):
        for y in range(-2215,-2196):
            need([x for x in range(3808,3833)if legal(x,y,h)]==list(range(3812,3829)),'tube width')
            checked+=25
    for x in range(3812,3848):
        for y in range(-2236,-2196):
            for h in (6,11):
                if legal(x,y,h):need(legal(x,y-1,h),'roof during inherited angle')
    verts=[(v['x'],v['y'],v['width'])for v in r['10a']['entities']if v['type']=='jumpThru']
    need((3816,-2216,16) in verts,'slat')
    names=set(e['type']for n in ('10a','11','12','12z','12a','end')for e in r[n]['entities'])
    need(names==set(('bonfire crumbleBlock fakeWall fallingBlock jumpThru lightbeam memorial memorialTextController '
         'refill spikesDown spikesLeft spikesRight spikesUp spring strawberry wire zipMover').split()),'motion reader')
    dt=Q(fp(.0166667))
    need((145*dt+Q(1,2**18))<Q(2418,1000) and 5*2418+500<19000 and
        16*2418+500<40000,'rise')
    need(650*dt+Q(1,2**15)<Q(10834,1000),'friction')
    # Monotonic binary32 multiply. Starting remainder is exactly zero.
    need(fp(fp(161-fp(.65*1000*dt))*float(dt))>2.5 and
         Q(150166,1000)*dt-Q(1,2**19)>Q(5,2)and
         (10**9+41)*dt+4<2**31-1,'saturation')
    return dict(tests=checked,slats=verts,rooms=sorted(names),dt=str(dt),
                sat=[161,10**9],gain=2418,clock=charge,bank=bank)
def lookup(meta,data,ang,known):
    rows=data['rows']
    need([r[:8]for r in rows]==[list(k)for k in known],'profile order')
    old=read(P/'keystone/certificate.json')
    u=read(P/'portico/certificate.json')
    need(sh(B/'certificate.json')==old['underpass'] and u['parents']['keystone']==sh(P/'keystone/certificate.json')
        and all(sh(P/'portico'/n)==v for n,v in u['sources'].items()),'prices')
    before=old['coverage']['table'];hours=old['prices']['WtoE']
    need(len(before)==1036 and len({tuple(k[:6])for k in before})==1036 and hours==121,'base')
    cold={tuple(k[:3]):(k[-2],k[6])for k in before if k[3]<=18<=k[4]and k[5]==0}
    need(len(cold)==68,'quiet table')
    new=[r[:9]for r in rows]
    need(all(len(row)==15 and row[13]<=3836.5 and row[8]<=2099 for row in rows),'profile shape')
    a=ang['movies'];need(len(a)==121 and len(ang['tests'])==295,'orientation coverage')
    need([(x,f,t)for x,f,d,k,t,*_ in a if k==18]==[(x,f,t)for x,f,t,w in read(S/'f0.json')],'new dispatch')
    angled=[]
    for x,f,d,k,v,peak,j in a:
        if k==18:new.append([x,f,0,0,0,0,'F0',0,v])
        else:
            fee,canonical=cold[x,f,d]
            angled.append([x,f,d,k,v,fee,canonical])
    need(len(angled)==87 and len(new)==383 and len({tuple(i[:8])for i in new})==383,'different controls')
    need(all(a[5]==0 if a[4]=='tilt'or a[0]==3812 else a[5]==9 for a in ang['tests']),'F0 response')
    timeline=[z[-2]for z in before]+[z[-1]for z in new]
    dates=[]
    for g in range(1951,1982):
        n=sum(t<g+hours for t in timeline)
        dates.append([g,n,sum(t==g+hours for t in timeline)])
    need([1979,1419,0]in dates and [1978,1412,7]in dates and max(timeline)==2099,'strict threshold')
    z=u['substitute']
    need([z['after9'],z['after9b'],z['at2044'],z['minW'],z['minEIfWest']]==[1833,1912,1908,2039,2160],'old conditions')
    return dict(new=[row+[row[-1]+1-hours]for row in new],aliases=angled,earlier=len(before),
          total=len(timeline),clock=dates,uniform=max(timeline)+1-hours,
          post1968GuaranteedMin=z['minEIfWest']-max(timeline),newRange=[min(r[-1]for r in new),max(r[-1] for r in new)])
def audit(c):
    h=c['bridge']
    need(h['tag']==[3813,'L',0,1,12,0,'-',0] and h['visits'][1]==[['9b',1968],['10',2126],['9b',2205],['10a',2462]]and
         h['negative']['rejected']=='wrong history' and h['negative']['price']==2437 and
         all(v[2]!='10' for v in h['negative']['events'])and h['gap']==373 and h['tail']==840 and
         h['raw']==903 and h['entityCount']==9 and h['final']==[2929,3302],'W/E comparison')
    need(len(c['clocks'])==144 and all(abs(u)<1 and abs(v)>119 and a==137.5
        for _,_,_,u,v,a in c['clocks']),'late payments')
    need(len(c['dual'])==22 and all(len(set(map(tuple,z[-1])))==4 for z in c['dual']),'double clock')
    m=c['marker']
    need(m['first']==32 and [v[0][2]for v in m['after']]==[108.00001,90],'marker probe')
    need([len(c['release'][n])for n in ('forward','immediate','wide')]==[44,56,4],'unblocked')
    return dict(bridge=h,signature=sh(S/'challenges.json'),marker=m,clocks=len(c['clocks']),dual=len(c['dual']))
def mutate(m,dat,a,book,c,F,r):
    z=[]
    def negative(name,f,reason):
        try:f()
        except ValueError as e:need(reason in str(e),('other rejection',e))
        else:raise ValueError(('unnoticed',name))
        z.append([name,reason])
    fresh=dict(book)
    fresh.pop(active(3812,'L',1,1,3,0))
    negative('short held neutral',lambda:check_shape(fresh),'missing delayed refund')
    fresh=dict(book);fresh.pop(active(3828,'L',0,0,0,4,1))
    negative('marked x3828',lambda:check_shape(fresh),'missing marked')
    fresh=dict(book);fresh.pop((3814,'R',0,0,0,0,'sat',1))
    negative('charged large release',lambda:check_shape(fresh),'fast release')
    late=copy.deepcopy(dat);late['rows'][0][8]=2100
    negative('late copy',lambda:lookup(m,late,a,book),'profile shape')
    trial=copy.deepcopy(c);trial['bridge']['visits'][1].pop(1)
    negative('mere turnaround',lambda:audit(trial),'W/E comparison')
    trial=copy.deepcopy(c);trial['marker']['after'][0][0][2]=90
    negative('no delayed sale',lambda:audit(trial),'marker probe')
    negative('missing right wall',lambda:throat(F-{(479,-277)},r),'tube width')
    return z

def run(rebuild):
    m=baseline();book=directory()
    a=read(S/'actual.json');c=read(S/'challenges.json');d=read(S/'drift.json')
    _,r,at,F=atlas()
    z=dict(engine=contract(),geometry=throat(F,r),logic=kernel(),profile=check_shape(book),
           proof=lookup(m,a,d,book),tests=audit(c),reject=mutate(m,a,d,book,c,F,r))
    if rebuild:
        need(replay(m,book)==a,'replay drift')
        need(prove_movies.run()==c,'changed response')
        need(drift.check(m)==d,'changed angle')
    z['files']={n:sh(S/n)for n in ['Sash.lean','inlet.py','prove_movies.py','drift.py','check_sash.py',
                         'words.json','western.json','actual.json','challenges.json','f0.json','angles.json','drift.json']}
    z['parents']={n:sh(P/n/'certificate.json')for n in ['underpass','eastmerge','eastclock','keystone','portico','mull']}
    z['start']=sh(START);z['sim']=sh(EXE);z['liveAdvanced']=False
    return z
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--replay',action='store_true');p.add_argument('--write',action='store_true')
    args=p.parse_args();z=run(args.replay)
    if args.write:
        need(args.replay,'write requires replay')
        pack(z,'certificate.json')
    need(read(S/'certificate.json')==json.loads(compact(z)),'unexpected ledger')
    print(z['profile'],z['proof']['total'],z['proof']['clock'][-4:],z['tests']['bridge']['visits'],len(z['reject']))
~~~~~~

<a id="src-detour-py"></a>
## detour.py

[回到本节](README.md)

~~~~~~python
"""Find an actual, paid W-E inlet under 2468 with a specific live refund."""
from cast import *
def base0():return read(DIR/'certificate.json')['example']['inputs'][1][:-9]
def packpaths():
    pre=sim.expand(base0())
    for k in range(-3,5):
        a=(pre[:k] if k<0 else pre+['R']*k)
        for j in range(9,16):
            for m in range(11):
                A=a+['R,J']*j+['K']
                for u in ('R,K','K'):
                    yield A+['L,K']*m+[u]*(14-m)
def collect():
    h={};ps=list(packpaths())
    for a,v in zip(ps,local9([sim.compress(a)for a in ps],True,True)):
        if v['room']!='9b' or not any(z[1:]==['entered','10']for z in v['events']):continue
        for i in range(len(a)-14,min(len(a),len(v['frames']))):
            row=v['frames'][i]
            if not (row[6] and row[5]=='Normal'and 3811.5<=row[1]<3818.5 and -2142<row[2]<-2123):continue
            tag=round(row[1]*4),round(row[2]*256)
            w=a[:i+1]
            h[tag]=min(h.get(tag,(len(w),w)),(len(w),w))
    print('starts',len(h),flush=True)
    src=[sim.compress(a)+['1,L,X','14,U','6,L']for n,a in h.values()]
    offers={}
    for word,v in zip(src,local9(src,True,True)):
        for f in v['frames'][-7:]:
            i,x,y,_,_,act=f[:6]
            if act=='Normal' and 3811.5<=x<3816.5 and -2186.49<=y<=-2173.50:
                k=round(x*8),round(y*100),round(f[3])
                n=i-origin
                q=sim.compress(sim.expand(word)[:n])
                offers[k]=min(offers.get(k,(n,q)),(n,q))
    print('offers',len(offers),flush=True)
    goals={}
    src=[q+['12,G,J']for n,q in offers.values()]
    for a,r in zip(src,local9(src,True,True)):
        t=next((f for f,e,n in r['events']if e=='room'and n=='10a'),0)
        if not t:continue
        k=t-origin
        q=sim.compress(sim.expand(a)[:k])+['40']
        goals[tuple(q)]=q
    paths=list(goals.values());accepted=[]
    for a,r in zip(paths,local9(paths,True,True)):
        p=r['player']
        if r['room']!='10a'or r['transitioning']or r['events'][-1][1:]!=['entered','10a']or max(z[1] for z in r['frames'])>3836.5:continue
        if p['DashDir']==[0,-1]and p['dashAttackTimer']<=0 and p['hopWaitX']==0 and not p['wasDucking']:
            if mask(p)[:4]==(3813,'L',0,1) and life(p['wallBoostTimer'])>=2 and p['moveX']!=1 and p['wallSpeedRetentionTimer']<=0:
                accepted.append((price(r)+1968,life(p['wallBoostTimer']),a))
    print('keys',len(accepted),sorted(set((g,t)for g,t,a in accepted))[:20])
    if accepted:pack(sorted(accepted),'western.json')
if __name__=='__main__':collect()
~~~~~~

<a id="src-drift-py"></a>
## drift.py

[回到本节](README.md)

~~~~~~python
from inlet import *
def check(m):
    x=read(S/'f0.json');tilts=read(S/'angles.json')
    zero={(i,f):w for i,f,t,w in x}
    need(len(x)==34 and set(zero)==set(itertools.product(range(3812,3829),'LR')),'F0 incomplete')
    plain=probe.words();records=[]
    jobs=[(i,f,0,18,t,w,'zero')for i,f,t,w in x]+[(i,f,d,t,None,w,'tilt')for i,f,d,t,w in tilts]
    actual=go((HEAD+w for *_,w,k in jobs),fn=prior.flight,part=6)
    for (i,f,d,t,fee,w,k),v in zip(jobs,actual,strict=True):
        sig,peak=interface(m,v,HEAD+w,activeKind=k)
        need(sig==(i,f,d)and life(v['player']['dashAttackTimer'],timers(.3))==t and
             (fee is None or fee==price(v)),'active example')
        records.append([i,f,d,t,price(v),peak,digest([v['digestPlayer'],v['digestWorld']])])
    # Compare ordinary coast and actions chosen to exercise the old
    # direction. Only the original inputs and naturally produced states.
    experiments=[]
    for i,f,d,t,fee,w,k in jobs:
        trials=[['18']] if k=='zero'else [['18'],['3,L','1,L,J','9,R','5'],['4,R','1,R,G,J','13,R']]
        for seq in trials:
            experiments.append(((i,f,d,t),k,seq,w,plain[i,f,d,18]))
    def make(z):return dict(inputs=z,stop_on_room=False,rows='all',time=True)
    res=iter(go((HEAD+w+seq for _,k,seq,a,b in experiments for w in(a,b)),fn=make,part=7))
    observations=[]
    for tag,k,seq,a,b in experiments:
        logs=[]
        for v,word in zip((next(res),next(res)),(a,b),strict=True):
            n=len(sim.expand(HEAD+word))
            need(v['stop']=='done'and len(v['frames'][n:])==18,'short response')
            logs.append([[*row[1:],v['times'][j]-v['times'][n-1]]for j,row in enumerate(v['frames'][n:],n)])
        j=next((i+1 for i,(u,b)in enumerate(zip(*logs))if u!=b),0)
        if k=='tilt':need(j==0,('visible angle',tag,seq,j))
        elif tag[0]==3812:need(not j,'left slat')
        else:need(j==9 and logs[0][8][1]==-2217.75 and logs[1][8][1]==-2217.4167,('flat trigger',tag,j))
        observations.append([*tag,k,j,digest(logs)])
    return dict(movies=records,tests=observations)
if __name__=='__main__':
    z=check(baseline())
    print(len(z['movies']),len(z['tests']))
    pack(z,'drift.json')
~~~~~~

<a id="src-flare-py"></a>
## flare.py

[回到本节](README.md)

~~~~~~python
"""F0 on the handoff and tilted upward requests. Proposal words only."""
from cast import *
def shots():
    table={}
    for x in COLS:
        for f in 'LR':
            table[x,f]=stand(x)+['1,D,J','18,J','1,X,'+f,'43']
    return table
def optimize():
    s=[]
    for f in 'LR':
        for h in [straight,stand(3812),stand(3814),stand(3818)]:
            for d in 'LR':
                for j in range(1,19):
                    w=['D,J']+['J']*18
                    w[-j:]=['J,'+d]*j
                    s.append(h+sim.compress(w)+['1,X,'+f,'43'])
    best={}
    for a,r in zip(s,local9(s,True,True)):
        if not(r['room']=='10a' and not r['transitioning']and r['events'][-1]==[r['frames'][-1][0],'entered','10a']):continue
        q=r['player']
        if q['DashDir']!=[0,0] or not q['StartedDashing']or q['dashAttackTimer']!=.3:continue
        k=q['Position'][0],q['Facing'][0]
        t=1968+price(r)
        best[k]=min(best.get(k,(t,a)),(t,a))
    print('F0',len(best),min(best.values())[0],max(best.values())[0],flush=True)
    pack([[*k,*v]for k,v in sorted(best.items())],'f0.json')
def angles():
    book={}
    plans=[]
    for x,z,side in itertools.product(COLS,('X','Z'),'LR'):
        for n in (10,12,14,15,16,17,18):
            plans.append(stand(x)+[str(n)+',J','1,'+z,'12,'+side+',U'])
    for a,r in zip(plans,local9(plans)):
        if r['stop']!='room'or r['events'][-1][1:]!=['room','10a']:continue
        q=r['player']
        if q['dashAttackTimer']<=0 or q['DashDir'][1]!=-0.70710677 or q['wallSpeedRetentionTimer']>0:continue
        n=r['events'][-1][0]-origin;w=sim.compress(sim.expand(a)[:n])+['40']
        k=(q['Position'][0],q['Facing'][0],int(q['wasDucking']),life(q['dashAttackTimer']))
        book[k]=min(book.get(k,(n,w)),(n,w))
    print('tilts',len(book),collections.Counter(k[-1]for k in book))
    pack([[*k,w]for k,(n,w) in sorted(book.items())],'angles.json')
if __name__=='__main__':optimize();angles()
~~~~~~

<a id="src-inlet-py"></a>
## inlet.py

[回到本节](README.md)

~~~~~~python
"""Physical East handoffs. Do not use the proposal scripts in the verifier."""
import sys,struct,json,math,hashlib,itertools,collections
from pathlib import Path
S=Path(__file__).resolve().parent
sys.path.insert(0,str(S.parent/'underpass'))
import heads_check as upstream
from heads_check import HEAD,TAIL,KB,prior,runs,readframe,go,read,need,sh,price,digest,compact,sim,fp,B,P,START,EXE,ROOT
import probe
from fractions import Fraction as Q
sides=(3812,3813,3814,3826,3827,3828)
def pack(data,name):
    (S/name).write_bytes((compact(data)+'\n').encode())
def directory():
    v=read(S/'words.json')
    out={tuple(r[:8]):r[8]for r in v}
    need(len(v)==len(out)==349 and all(w[-1]=='40'for w in out.values()),'entry dictionary')
    return out
def bits(f):return struct.pack('>f',f).hex()
def timers(t):
    z=fp(t);l=[]
    while z>0:
        l.append(bits(z));z=fp(z-fp(.0166667))
    return {v:len(l)-i for i,v in enumerate(l)}
charge=timers(.2); bank=timers(.06)
def life(a,table):return 0 if a<=0 else table[bits(a)]
def active(x,f,d,b,t,l,mark=0):
    return x,f,d,b,t,l,'-',mark
def full(x,f,z=0):
    return active(x,f,0,0,0,0,z)

def signature(q):
    # From the exported player state only. World and input conditions are
    # independent requirements of the relation (interface below).
    x,y=q['Position'];f=q['Facing'][0];d=int(q['wasDucking'])
    need(3812<=x<=3828 and y==-2197 and f in 'LR'and q['dashAttackTimer']<=0 and not q['hopWaitX'],'outside family')
    R=life(q['wallBoostTimer'],charge)
    l=life(q['wallSpeedRetentionTimer'],bank)
    v=q['wallSpeedRetained'] if l else 0
    u=q['wallBoostDir'] if R else 0
    m=int(q['DashDir'][0]!=0 and q['DashDir'][1]>0)
    if R:
        need(u in (-1,1),'refund direction')
        # The first read checks old moveX before the signed wall store.
        if q['moveX']==u:
            need(not l or u*v<0,'would restore after refund')
            return active(x,f,d,u,0,0,m)
        if R==1:u=R=0
    if l:
        need(v!=0,'zero store')
        if x==3812 and v<0 and u>=0:l=0
        elif x==3828 and v>0 and u<=0:
            if l==1:l=0
        elif not u and not d and ((x==3814 and v<0)or(x==3826 and v>0)):
            need(0<abs(v)<=10**9,'unrepresentable travel')
            return x,f,d,0,0,0,('sat'if abs(v)>=161 else bits(abs(v))),m
        else:raise ValueError('uncovered live bank')
    return active(x,f,d,u,R,l,m)
def check_shape(labels):
    s=set(labels)
    clean=set()
    for x,d in itertools.product(sides,(0,1)):
        b=1 if x<3820 else -1
        clean.add(active(x,'R' if b==1 else 'L',d,b,0,0))
        for t,l in itertools.product(range(2,13),[0,2,3,4]if x==3828 else[0]):
            clean.add(active(x,'L' if b==1 else 'R',d,b,t,l))
    mark={active(x,f,0,0,0,l,1) for x,f in itertools.product(range(3812,3829),'LR')
          for l in ([0,2,3,4]if x==3828 else [0])}
    high={(x,f,0,0,0,0,'sat',m)for x,f,m in itertools.product([3814,3826],'LR',[0,1])}
    need(len(clean)==210 and clean<=s,'missing delayed refund')
    need(len(mark)==40 and mark<=s,'missing marked coast')
    need(len(high)==8 and high<=s,'missing fast release')
    raw=[k for k in s if k[6]not in ('sat','-')]
    need(len(raw)==48 and all(0<struct.unpack('>f',bytes.fromhex(k[6]))[0]<161 for k in raw),'exact values')
    more=s-clean-mark-high-set(raw)
    need(len(more)==43 and all(k[-1]and k[3] for k in more),'additional marker combinations')
    return dict(refunds=210,marked=40,mixed=len(more),fast=8,literal=len(raw))

FREE=set('Input.LastAim lastAim lastDashes canCurveDash lowFrictionStopTimer gliderBoostDir'.split())
COST=set('DashDir wallBoostTimer moveX wallSpeedRetentionTimer'.split())
def interface(meta,v,prefix,via=False,activeKind=None):
    q=v['player'];F=readframe+len(sim.expand(prefix));b=v['frames']
    free=3 if activeKind=='zero'else 0
    wait=40+free
    need(v['stop']=='done'and not v['transitioning']and v['room']=='10a' and len(sim.expand(prefix))==len(b)==len(v['times']) and
          v['time']==price(v)*170000 and v['times'][-1]-v['times'][-41]==40*170000 and
          v['events'][-2:]==[[F-wait,'room','10a'],[F,'entered','10a']]and prefix[-1]==str(wait),'transfer')
    if free:
        need(len(set(v['times'][-44:-40]))==1 and v['times'][-44]-v['times'][-45]==170000
             and len({tuple(t[1:])for t in b[-44:-40]})==1,'F0 dispatch')
    need(not any(k in ('collect','death','save_quit','cutscene','restart') for i,k,n in v['events']),'events')
    i=len(sim.expand(HEAD))-1
    entered=[n for t,k,n in v['events']if k=='entered'and t>=3032]
    need(b[i]==[3032,3564,-2044,654,90,'Normal',1,0]and v['times'][i]==1968*170000 and
         entered==(['9b','10','9b','10a']if via else ['9b','10a']),'wrong history')
    peak=max(s[1] for s in b[i:])
    need(peak<=3836.5 and peak+.501+4<3856-7,'berry')
    live={t:w[-1][1:]for t,w in v['tracked'].items()if w and w[-1][0]==F}
    need(live==meta['objects'],'new objects')
    fields=meta['fields']
    delta={k for k,u in fields['common'].items() if q[k]!=u}
    need(set(q)==set(fields['common'])|set(fields['vary'])|{'fastJump'}and len(q)==143 and
         delta<=FREE|COST|({'StartedDashing'}if free else set()),('new field',delta-FREE-COST))
    need(q['Position'][1]==-2197 and q['Speed']==[0,-105] and q['movementCounter']==[0,0]
        and q['Dashes']==1 and q['Stamina']==110 and q['StateMachine.State']==0 and q['AutoJump'] and
        q['MInput.Current']==q['MInput.Previous']==[] and q['jumpGraceTimer']==q['Engine.FreezeTimer']==0 and
        q['varJumpTimer']==q['dashCooldownTimer']==.2 and q['forceMoveXTimer']==0 and q['liftSpeedTimer']<=0
        and q['framesAlive']>=8 and q['StrawberryCollectResetTimer']<=0 and not q['StrawberryCollectIndex'],'reset contract')
    if activeKind:
        need(q['wallSpeedRetentionTimer']<=0 and q['wallBoostTimer']<=0 and q['dashAttackTimer']>0
             and not q['hopWaitX'],'not a quiet active case')
        if activeKind=='zero':
            need(q['dashAttackTimer']==.3 and q['DashDir']==[0,0]and q['StartedDashing']
                and not q['wasDucking'],'wrong F0 state')
        else:
            need(activeKind=='tilt' and abs(q['DashDir'][0])==.70710677 and q['DashDir'][1]==-.70710677
                and q['dashAttackTimer']<.3,'wrong diagonal')
        return (q['Position'][0],q['Facing'][0],int(q['wasDucking'])),peak
    return signature(q),peak
def baseline():
    a,w=upstream.source()
    k=read(B/'certificate.json')
    need(all(sh(B/n)==v for n,v in k['assets'].items()) and k['summary']['total']==1036,'previous dictionary')
    o=read(B/'replays.json')['heads']['objects']
    need(len(o)==4 and o.get('Celeste.Refill@10a#6')==[3928,-2320],'live objects')
    need(len(bank)==4 and len(charge)==12,'timers')
    return dict(fields=a['hotFields'],objects=o)
def replay(meta,book):
    check_shape(book)
    data=[];atlas=set()
    paths=[HEAD+w for w in book.values()]
    for (key,word),path,z in zip(book.items(),paths,go(paths,fn=prior.flight,part=6),strict=True):
        sig,peak=interface(meta,z,path)
        need(sig==key,(key,sig))
        p=z['player'];l=life(p['wallSpeedRetentionTimer'],bank)
        atlas.update(k for k,v in meta['fields']['common'].items()if p[k]!=v)
        row=[*key,price(z),l,bits(p['wallSpeedRetained']) if l else None,
             life(p['wallBoostTimer'],charge),p['moveX'],peak,digest([z['digestPlayer'],z['digestWorld']])]
        data.append(row)
        if len(data)%100==0:print('new 10a handoffs',len(data),flush=True)
    return dict(rows=data,vary=sorted(atlas))
if __name__=='__main__':
    b=directory()
    z=replay(baseline(),b)
    print(len(z['rows']),z['vary'])
    pack(z,'actual.json')
~~~~~~

<a id="src-prove-movies-py"></a>
## prove_movies.py

[回到本节](README.md)

~~~~~~python
"""Positive and negative tests using the same original, full chapter prefix."""
from inlet import *
from heads import turn,exitW
def readouts(jobs):
    # Every result is from a full new film, even for a one-read control.
    def query(path):
        return dict(inputs=path,player=True,time=True,rows='last',stop_on_room=False)
    for v in go((HEAD+u for u in jobs),fn=query,part=48):
        need(v['room']=='10a'and v['stop']=='done'and not v['transitioning'],'not a comparison read')
        yield v['player']
def motion(q):
    return [*q['Position'],*q['movementCounter'],*q['Speed'],q['Facing'],int(q['wasDucking']),q['Stamina']]
def demo(meta,book):
    item=active(3813,'L',0,1,12,0)
    # First attempt headed west but turned around ten raw frames before
    # dispatch. Keep it as a mandatory negative control for the room test.
    failed=HEAD+turn+exitW+['10,L','6','12,J','1,G,K','3,K','40']
    bad,=runs([prior.flight(failed)])
    need(price(bad)==2437 and interface(meta,bad,failed)[0]==active(3813,'L',0,1,9,0),'lost false positive')
    try:interface(meta,bad,failed,True)
    except ValueError as e:need(str(e)=='wrong history','different failure')
    else:raise ValueError('turn counted as W')
    date,t,west=read(S/'western.json')[0]
    need((date,t)==(2462,12),'actual west')
    east=book[item]
    branch=['2,R','20,L','12','1,R,X','9,R','13,R,J']
    act=branch+TAIL[5:]
    u=HEAD+east;w=HEAD+west
    a,b,c,d=runs([prior.flight(u),prior.flight(w),prior.expanded(u+act),prior.expanded(w+act)])
    need(interface(meta,a,u)[0]==interface(meta,b,w,True)[0]==item,'not the same key')
    need([price(z)for z in (a,b,c,d)]==[2089,2462,2929,3302],'unexpected price')
    visits=[]
    def rest(root,total):
        n=len(root['frames']);t=root['frames'][-1][0]
        v=total['frames'][n:]
        need(total['stop']=='cutscene'and total['events'][-1][1:]==['cutscene','end_city'] and
             total['frames'][:n]==root['frames'] and len(v)==903 and
             v[0][3]==10.833354 and v[1][3]==125.66666,'dead refund or incomplete ending')
        def part(a):return [[f-t,*row] for f,*row in a if f>t]
        visits.append([[i,root['times'][f-readframe-1]//170000]for f,k,i in root['events']if k=='entered'and f>=3032])
        return dict(motion=part(v),events=part(total['events']),fees=[time-root['time']for time in total['times'][n:]],
                entities={k:part(v)for k,v in total['tracked'].items()if part(v)})
    x=rest(a,c)
    need(rest(b,d)==x and len(x['entities'])==9,'changed world')
    # A control where only the old refund duration is shorter on release.
    alt=book[active(3813,'L',0,1,2,0)]
    v,=runs([prior.expanded(HEAD+alt+act)])
    # This alternative still permits the exact same read 2 refund.
    k=len(sim.expand(HEAD+alt))
    need(v['frames'][k+1][3]==125.66666 and v['stop']=='cutscene'and v['detail']=='end_city'
        and [j[1:]for j in v['frames'][k:]]==[j[1:]for j in x['motion']],'early payment control')
    need(visits==[[['9b',1968],['10a',2089]],[['9b',1968],['10',2126],['9b',2205],['10a',2462]]],'dates')
    return dict(tag=list(item),western=west,suffix=act,visits=visits,raw=len(x['motion']),
        negative=dict(rejected='wrong history',word=failed[len(HEAD):],price=price(bad),
             events=[z for z in bad['events']if z[0]>=3032]),
        signature=digest(x),entityCount=len(x['entities']),final=[price(c),price(d)],tail=price(c)-price(a),
        gap=price(b)-price(a),motion=x['motion'][:2],distinctions=sorted(prior.dif(a,b)))
def slow(book):
    ref=probe.words()
    tests=[]
    for x in sides:
        b=1 if x<3820 else -1;f='L' if b>0 else 'R';direction='R'if b>0 else'L'
        for d in (0,1):
            # A queued refund pays on t=1. A deferred one pays when the
            # PREVIOUS moveX is aligned, so delay the experiment to t=n.
            a=active(x,direction,d,b,0,0)
            tests.append(([x,d,0],ref[x,direction,d,18],book[a],['1']))
            for n in range(2,13):
                a=active(x,f,d,b,n,0)
                u=book[active(x,f,d,b,n-1,0)] if n>2 else ref[x,f,d,18]
                action=([str(n-2)]if n>2 else [])+['1,'+direction,'1']
                tests.append(([x,d,n],u,book[a],action))
    pairs=iter(readouts(path+route for tag,early,other,route in tests for path in (early,other)))
    out=[]
    for (x,d,n),a,b,w in tests:
        lo,hi=next(pairs),next(pairs)
        sign=1 if x<3820 else -1
        need(abs(lo['Speed'][0])<1 and hi['Speed'][0]*sign>119 and
             lo['Stamina']==110 and hi['Stamina']==137.5,('no split',x,d,n,motion(lo),motion(hi)))
        out.append([x,d,n,lo['Speed'][0],hi['Speed'][0],hi['Stamina']])
    return out
def overlay(book):
    old=read(B/'replays.json')['wall']
    controls=[]
    for d,t,l in itertools.product((0,1),range(2,13),(0,2,3,4)):
        key=active(3828,'R',d,-1,t,l)
        for w in old['scripts'][d]:controls.append(book[key]+w)
    it=iter(readouts(controls));temp=[]
    for d,t in itertools.product((0,1),range(2,13)):
        row=[[next(it)['Speed'][0],next(it)['Speed'][0]]for j in range(4)]
        need(row==[old['speeds'][d][i]for i in (0,2,3,4)],('right bank missed',d,t,row))
        temp.append([d,t,row])
    return temp
def marked(book):
    lab=full(3818,'R',1)
    w=book[lab];k=probe.words()[3818,'R',0,18]
    paths=[HEAD+t for t in (w,k)]
    z=runs([prior.expanded(s+['23','10,R'])for s in paths])
    b=[[v[1:]for v in a['frames'][len(sim.expand(s)):]]for s,a in zip(paths,z,strict=True)]
    need(len(b[0])==len(b[1])==33 and b[0][:31]==b[1][:31]and b[0][31][:2]==b[1][31][:2] and
          b[0][31][2]==108.00001 and b[1][31][2]==90 and b[0][32][0]!=b[1][32][0],'marker erased')
    return dict(input=list(lab),motion=['23','10,R'],first=32,matched=digest(b[0][:31]),after=[u[31:]for u in b])

def release(meta,book):
    # 240 instead of the around 170 horizontal impact in the table.
    wide={}
    for x,f in itertools.product((3814,3826),'LR'):
        d,side=('L',3812) if x==3814 else ('R',3828)
        from heads import straight
        w=read(P/'eastclock/certificate.json')['walk']['east'][str(side)]
        u=straight+w+['15,J','5,'+d+',X','1,J,'+f,'40']
        k=(x,f,0,0,0,0,'sat',0)
        z,=runs([prior.flight(HEAD+u)])
        need(interface(meta,z,HEAD+u)[0]==k and abs(z['player']['wallSpeedRetained'])==240,'big release')
        wide[k]=u
    # Exact controls at the same input cost. Test both jump choices;
    # earlier walls save values that need not agree at the end.
    trials=[[cmd]for cmd in ('1','1,J','1,G,J','1,L','1,R','1,R,G,J','1,L,G,J')]
    trials.extend([['1','5,R,J'],['1,L','10,L'],['1','1,R,G,J','9,R,J'],['1','1,L,G,J','9,L,J']])
    pairs=iter(readouts(w+seq for k,other in wide.items()for seq in trials for w in (book[k],other)))
    log=[]
    for k in wide:
        for a in trials:
            u,v=next(pairs),next(pairs)
            need(motion(u)==motion(v)and u['wallSpeedRetentionTimer']==v['wallSpeedRetentionTimer'],
                 (k,a,motion(u),motion(v)))
            log.append([*k[:2],a,motion(u),life(u['wallSpeedRetentionTimer'],bank)])
    # A single ordinary opposing input reads out the distinct smaller
    # values and is the zero-velocity wall stop for the saturated class.
    keys=[k for k in book if k[6]!='-']
    v=readouts(book[k]+['1,'+('R'if k[0]==3814 else'L')]for k in keys)
    groups=collections.defaultdict(set);observed=[]
    for k,p in zip(keys,v,strict=True):
        x,f,d,b,t,l,u,m=k
        sig=x,f,m;value=bits(abs(p['Speed'][0]))
        need((p['Speed'][0]==0)==(u=='sat')and value not in groups[sig],('value split',k,value))
        if u=='sat':need(life(p['wallSpeedRetentionTimer'],bank)==4,'no second impact')
        groups[sig].add(value)
        observed.append([x,f,u,m,value])
    return dict(forward=log,immediate=observed,wide=[[*k,u]for k,u in wide.items()])
def run():
    m=baseline();b=directory()
    z={'bridge':demo(m,b),'marker':marked(b)}
    print('actual late receipt',z['bridge']['gap'],z['marker']['first'],flush=True)
    z['clocks']=slow(b)
    print('time-sensitive comparisons',len(z['clocks']),flush=True)
    z['dual']=overlay(b)
    print('two pending fields',len(z['dual']),flush=True)
    z['release']=release(m,b)
    print('uncapped and literal',len(z['release']['forward']),len(z['release']['immediate']),flush=True)
    return z
if __name__=='__main__':pack(run(),'challenges.json')
~~~~~~

<a id="src-shop-py"></a>
## shop.py

[回到本节](README.md)

~~~~~~python
"""Constructive neighbourhoods. These are not used as bounds."""
from cast import *
def rooted(x,db,side='east',duration=10,hold=10,first=False):
    w=stand(x,side)
    d='L'if x<3820 else'R'
    a=['J']*hold+['']*(duration-hold)
    if db:a[0]='D,J'
    if x==3814 or first:
        i=duration-3
        a[i]=d+(','+a[i]if a[i]else'')
    return w+sim.compress(a)
def launch(side='east'):
    for x in [3812,3813,3814,3826,3827,3828]:
      for d in [0,1]:
        for n,h,k in [(10,5,5),(9,6,4)]+[(n,n,j) for n in range(2,20)for j in (1,11)]:
            if n<3 and x==3814:continue
            a=rooted(x,d,side,n,h)
            yield a+['1,G,K']+(['%d,K'%(k-1)]if k>1 else [])+['15']
            if n>=10:
                yield a+['2,G,K','1,G,J','12,J']
                yield a+['4,G,K','3,G,J','1,G,K','12,K']
def tailwind(seq,f,side):
    x=f[0];right=x>3820
    drift='L' if right else'R'
    a=sim.expand(seq[:-1])
    for v in ('',',J',',K'):
        yield sim.compress(a[:-1]+[drift+v])
def banks(book):
    for (x,f,d,u,t,l),(n,c,w) in book.items():
        if x!=3828 or not t:continue
        a=sim.expand(w[:-1])
        for b in range(0,7):
            for length in range(1,9):
                z=a[:]
                for i in range(len(z)-b-length,len(z)-b):
                    if 'G'not in z[i]:
                        z[i]='R'+(',J' if 'J'in z[i]else ',K' if 'K'in z[i] else '')
                yield sim.compress(z)
def report(book):
    for x in [3812,3813,3814,3826,3827,3828]:
      for d in (0,1):
        for a in ((0,2,3,4)if x==3828 else (0,)):
            v=sorted(m for xx,f,dd,b,m,u in book if dd==d and u==a and x==xx and b==(1 if x<3820 else -1))
            print(x,d,a,','.join(str(i)for i in range(13) if i not in v) or 'all','missing',flush=True)
if __name__=='__main__':
    u=load('jump')
    print(consider(launch(),u))
    print(consider(itertools.chain.from_iterable(tailwind(q[2],k,'east')for k,q in list(u.items())),u))
    print(consider(banks(dict(u)),u))
    report(u);dump(u,'spring')
~~~~~~

<a id="src-skate-py"></a>
## skate.py

[回到本节](README.md)

~~~~~~python
from turf import *
import struct
def markwords():
    yield stand(3812)+['10,J','5,L,D,X','1,J','3,R,J','4,R','1,L','40']
    a=catalog()
    for _,(n,s)in a.items():
        z=sim.expand(s[:-1])
        for j in range(62,min(96,len(z))):
            if z[j] or j>62 and not z[j-1]:continue
            for k in range(1,9):
                if z[j+k-1:j+k]!=['']:break
                yield sim.compress(z[:j]+z[j+k:])
def raw():
    for face,x in [('L',3812),('R',3828)]:
        other='R'if face=='L'else'L'
        for z in (x,x+(1 if face=='L'else -1)*3,x+(1 if face=='L'else -1)*7,x+(1 if face=='L'else -1)*12):
            head=stand(z)
            for end in 'LR':
                for n in (15,16,17,18):
                    for t in range(1,14):
                        yield head+[f'{n-t},J',f'{t},J,'+face,'1,'+end+',K']
                        h=sim.expand(head)+['J']*(n-t)+['J,'+face]*t
                        for i in (2,3,4):
                            a=h.copy()
                            if n>15 and i==4:continue
                            a[-i]+=(',G,K')
                            yield sim.compress(a)+['1,'+end+',K']
                    for k in (2,3,4):
                        yield head+[f'{n-k},J',f'{k},G,K,'+face,'1,'+end+',J']
        for n in range(8,16):
            for h in range(1,6):
                for kind in (face+',D',face,face+',U'):
                    for j in range(1,10):
                        for e in ('L','R'):
                            yield stand(x)+[f'{n},J',str(h+4)+','+kind+',X',str(j)+',G,J,'+face,'1,K,'+e]
def bits(f):return struct.pack('>f',f).hex()
def bank(p):
    x,f,d,b,t,m,l,v=mask(p)
    if not l or p['dashAttackTimer']>0 or p['hopWaitX'] or t or d:return
    if not(x==3814 and v<0 or x==3826 and v>0):return
    z=int(p['DashDir'][0]!=0 and p['DashDir'][1]>0)
    return x,f,z,'sat' if abs(v)>=161 else bits(abs(v))
def edge(gen):
    plans=list(gen)
    best={}
    for a,r in zip(plans,local9(plans),strict=True):
        if not r['events']or r['events'][-1][1:]!=['room','10a']:continue
        k=bank(r['player'])
        if k is None:continue
        j=r['events'][-1][0]-origin
        n=price(r)+1968+40
        w=sim.compress(sim.expand(a)[:j])+['40']
        best[k]=min(best.get(k,(n,w)),(n,w))
    print('sample',len(plans),len(best),'prices',min(best.values())[0],max(best.values())[0])
    print(collections.Counter(k[:3]for k in best))
    save(best,'released.json')
def make():
    h=catalog()
    considerD(markwords(),h)
    display(h);save(h,'marked.json')
    edge(itertools.chain([leave(x,d,kind=k)for x in (3812,3828)for d in 'LR'for k in range(2)],raw()))
if __name__=='__main__':make()
~~~~~~

<a id="src-spokes-py"></a>
## spokes.py

[回到本节](README.md)

~~~~~~python
"""Search straight candidates for blocked banks and delayed kicks."""
from shop import *

def variations():
    for x in [3812,3813,3814]:
        for h in [9,10,11,12]:
            for n in range(h,18):
                for first in [True,False]:
                    p=rooted(x,True,'east',n,h,first)
                    for v in [1,2,3,4]:
                        yield p+['1,G,K']+([str(v-1)+',K']if v>1 else [])+['13']
    for x in [3812]:
        for n in (8,11,12,13):
            for d in (0,1):
                p=rooted(x,d,'east',n,n,True)
                for t in range(2,12):
                    yield p+['1,G,K',str(t-1)+',K','1,K,R','12,K']
def helix():
    # Put a final neutral tap at the tick of acquisition or near it,
    # after an actual earlier tap extends the rise to reach the socket.
    for db in (False,True):
        for n in range(13,21):
          for x in (3828,3827,3826):
            s=['J,D' if db else 'J']+['J']*7+['K,G']+['K']*(n-9)
            for j in range(5):
             for k in range(6):
              for br in (0,1):
                a=s[:]
                for t in range(n-j-k,n-j):
                    a[t]=a[t]+',R'
                if br:a[-2]=a[-2]+',L'if 'R'not in a[-2]else a[-2].replace('R','L')
                yield stand(x)+sim.compress(a)+['1,G,J','7,J']
def clip():
    a=load('spring')
    print(consider(variations(),a))
    print(consider(helix(),a))
    for x in [3812,3813,3814]:
        p=rooted(x,1,'east',11,11,True)
        print(p[-4:])
    report(a);dump(a,'spiral')
if __name__=='__main__':clip()
~~~~~~

<a id="src-tap-py"></a>
## tap.py

[回到本节](README.md)

~~~~~~python
"""Neutral tap after a natural end, reacquire held jump over clear space."""
from cast import *
def roots():
    r={}
    for mode in [0,1]:
        words=list(schedules(mode))
        # Keep full passes for last receipts, use position for nominations only.
        for a,x in zip(words,local((sim.compress(q)for q in words),True),strict=True):
            for i,v in enumerate(x['frames'],1):
                if i<45 or v[6]!=1 or v[5]!='Normal' or not(3814.49<=v[1]<=3821.51 and -2137<=v[2]<=-2120):continue
                tag=(round(v[1]*16),round(v[2]*256))
                if tag not in r or i<len(r[tag]):r[tag]=a[:i]
        print(mode,len(words),len(r),flush=True)
    pack(list(r.values()),'rawHeads.json')
def top():
    src=read(S/'rawHeads.json')
    plans=[(a,z)for a in src for z in ('X','Z')]
    c=[];tab={};seen={}
    follow=lambda a,z:sim.compress(a)+['1,L,'+z,'14,U','6,L']
    for (a,z),r in zip(plans,local((follow(*t)for t in plans),True),strict=True):
        for i,x in enumerate(r['frames'][len(a)+14:len(a)+20]):
            if x[5]!='Normal' or not 3814.49<x[1]<3816.51:continue
            y=-x[2]
            for d,goal in [(0,2174),(1,2178.75)]:
                if z!=('Z'if d else 'X'):continue
                key=(abs(y-goal),y,round(x[1]))
                seen.setdefault(d,set()).add(key)
                if abs(y-goal)>.14:continue
                head=sim.expand(follow(a,z))[:len(a)+15+i]
                tag=(d,round(x[1]*20),round(y*50),i)
                if tag not in tab or len(head)<len(tab[tag]):tab[tag]=head
    for d,g in seen.items():print(d,sorted(g)[:6],flush=True)
    out=[[d,a]for (d,x,y,i),a in tab.items()];print(len(out))
    pack(out,'funded.json')
def asks():
    for d,s in read(S/'funded.json'):
        n=11-d;h=4-d
        for j in range(5,n+1):
            t=['G,J']+['J']*(h-1)+['']+['K']*(n-h-1)
            for i in range(n-j,n):
                if i>0:t[i]='L'+(','+t[i] if t[i]else '')
            yield sim.compress(s+t)
        for m in range(7):
            t=['G,J']+['J']*(h-1)+['']+['K']*(n-h-1)
            for i in range(1,1+m):t[i]='L'+(','+t[i] if t[i]else '')
            yield sim.compress(s+t)
def run():
    from shop import report
    u=load('spiral')
    print(consider(asks(),u));report(u);dump(u,'leaned')
if __name__=='__main__':
    for arg in sys.argv[1:]:globals()[arg]()
~~~~~~

<a id="src-thread-py"></a>
## thread.py

[回到本节](README.md)

~~~~~~python
from tap import *
def late():
 for d,s in read(S/'funded.json'):
    if not d:continue
    for p in range(3,10):
        for j in [7,8,9]:
            z=['G,J','J','J']+['']*(j-4)+['K']*(10-j)+['','']
            for i in range(p,len(z)):
                z[i]='L'+(','+z[i] if z[i]else'')
            yield sim.compress(s+z)
def spin(a):
    j=next(i for i,v in enumerate(a) if 'Z'in v)+15
    for z in itertools.product(('','L','R'),repeat=len(a)-j):
        if sum(v!=''for v in z)>4:continue
        yield a[:j]+list(z)
def offers(goal=2178.49,end=2178.88,fn='spins.json'):
    src=[a for d,a in read(S/'funded.json') if d]
    # also include neighbouring purchases, not just a truncated first lattice.
    allHeads=read(S/'rawHeads.json')
    shifts={}
    for a,r in zip(allHeads,local((sim.compress(t)+['1,L,Z','14,U','6']for t in allHeads),True),strict=True):
        for n,t in enumerate(r['frames'][len(a)+14:len(a)+20]):
            if goal< -t[2] <end and 3814.48<t[1]<3819.5:
                shifts.setdefault((t[1],t[2],n),a+['L,Z']+['U']*(14+n))
    words={tuple(w) for a in list(shifts.values())+(src if goal<2180 else []) for w in spin(a)}
    print('outer',len(shifts),len(words),flush=True)
    hot={}
    for a,r in zip(sorted(words),local9(map(sim.compress,sorted(words))),strict=True):
        t=r['frames'][-1];q=r['player']
        if q['Facing']=='Left' and q['Position'][0]in (3815,3816)and q['dashAttackTimer']>0 and t[5]=='Normal':
            hot.setdefault((round(t[1]*100),t[2],t[3]),list(a))
    print('spins',len(hot))
    pack(list(hot.values()),fn)
def three(): offers(2180.25,2180.375,'head3.json')
def tie():
    u=load('fin')
    def gen():
        yield stand(3826)+['1,J','1,R,J','7,J','4,R,J','6,G,K']
        for a in read(S/'head3.json'):
            for k in range(3,8):
                z=['G,J','J','']+['K']*7
                for i in range(k,10):z[i]='L,K'
                yield sim.compress(a+z)
    print(consider(gen(),u))
    from shop import report
    report(u);dump(u,'paired')
def trylate():
    for a in read(S/'spins.json'):
        for s in range(1,11):
          for j in [5,9]:
            z=['G,J','J','J']+['']*(j-4)+['K']*((12 if j==5 else 10)-j)+['']*(0 if j==5 else 2)
            for i in range(s,11):z[i]='L'+(','+z[i]if z[i]else'')
            yield sim.compress(a+z)
def final():
    u=load('leaned')
    print(consider(late(),u))
    print(consider(trylate(),u))
    from shop import report
    report(u);dump(u,'fin')
if __name__=='__main__':
    for n in sys.argv[1:]:globals()[n]()
~~~~~~

<a id="src-trim-py"></a>
## trim.py

[回到本节](README.md)

~~~~~~python
from cast import *
from bridge import slot,right
faces=[3812,3813,3814,3826,3827,3828]
def tags():
    for x in faces:
        b=1 if x<3820 else -1
        for d in (0,1):
            yield x,'R'if b>0 else'L',d,b,0,0
            for t in range(2,13):
                for l in ((0,2,3,4) if x==3828 else (0,)):
                    yield x,'L'if b>0 else'R',d,b,t,l
def trial(v):
    for (k,(n,m,a)) in v.items():
        if n<123:continue
        z=sim.expand(a[:-1])
        for i in range(62,len(z)):
            if z[i]!=''or i>62 and z[i-1]=='':continue
            for j in range(1,8):
                if z[i+j-1:i+j]!=['']:break
                yield sim.compress(z[:i]+z[i+j:])
def short():
    a=load('paired')
    book={k:a[k]for k in tags()}
    print(consider(trial(dict(book)),book))
    fresh={k:book[k]for k in tags()}
    fresh[slot]=a[slot]
    print(len(fresh),min(v[0]for v in fresh.values()),max(v[0]for v in fresh.values()))
    print([k for k,v in fresh.items()if v[0]>131][:6])
    pack([list(k)+[v[-1]]for k,v in sorted(fresh.items())],'refunds.json')
if __name__=='__main__':short()
~~~~~~

<a id="src-turf-py"></a>
## turf.py

[回到本节](README.md)

~~~~~~python
"""New last-E histories, including a real unspent diagonal."""
from cast import *
from trim import faces
def leave(x,f,h=0,kind=0):
    ray='R' if x>3820 else 'L'
    n=(15 if kind==0 else 13)+h
    return stand(x)+[f'{n},J','5,'+ray+(','if kind==0 else ',U,')+'X','1,J,'+f,'40']
def shapes(p):
    x,f,d,b,t,m,l,u=mask(p)
    if not (x in COLS and not d and p['DashDir'][0] and p['DashDir'][1]>0 and
            not p['hopWaitX'] and p['dashAttackTimer']<=0):return
    if l and not(x==3812 and u<0 or x==3828 and u>0):return
    if not t:
        if x!=3828 or l<=1:l=0
        return x,f,0,0,l
    if x not in faces or b!=(1 if x<3820 else -1):return
    if m==b:
        if l and u*b>0:return
        return x,f,b,0,0
    if t<=1:return
    if x!=3828 or l==1:l=0
    return x,f,b,t,l

def sample(which=0):
    for face,x in [('L',3812),('R',3828)]:
        opp='R'if face=='L'else'L'
        for n in range(8,19):
            for i in range(1,6):
                word=stand(x)+[str(n)+',J',str(4+i)+','+face+',D,X']
                if which==0:
                    for side in ('',','+face,','+opp):
                        for hold in (1,4,8,12,18):
                            yield word+[str(hold)+',J'+side, '20']
                            yield word+[str(hold)+',G,J'+side,'20']
                    continue
                for j in range(1,12):
                    for key in ('J','G,J','J,'+face):
                        for after in ('J,'+opp,'J,'+face,'J'):
                            yield word+[str(j)+','+key,'20,'+after]
def more(bank):
    for k,(n,a) in bank.items():
        w=sim.expand(a[:-1])
        if k[0] not in faces:continue
        for i in range(1,7):
            if any('X'in p for p in w[-i:]):break
            for z in 'RL':
                for h in (0,1):
                    yield sim.compress(w[:-i]+[z+(',J' if h else '')]*i)
def considerD(plans,tab):
    plans=list(plans)
    us=0
    for a,r in zip(plans,local9(plans),strict=True):
        if not r['events']or r['events'][-1][1:]!=['room','10a']:continue
        k=shapes(r['player'])
        if k is None:continue
        j=r['events'][-1][0]-origin
        n=price(r)+1968+40
        if k not in tab or tab[k][0]>n:tab[k]=(n,sim.compress(sim.expand(a)[:j])+['40'])
        us+=1
    print('accepted',len(plans),us,len(tab),flush=True)
def display(tab):
    print('prices',min(tab.values())[0],max(tab.values())[0])
    print('quiet missing',[(x,f,u)for x in COLS for f in 'LR'for u in ([0,2,3,4]if x==3828 else [0]) if (x,f,0,0,u)not in tab])
    for x in faces:
        print(x,[(d,[t for t in range(2,13)if(x,'L'if x<3820 else 'R',1 if x<3820 else -1,t,d)not in tab])for d in ([0,2,3,4]if x==3828 else [0])])
def save(tab,nm='tilt.json'):
    pack([list(k)+[v[0],v[1]]for k,v in sorted(tab.items())],nm)
def catalog(nm='tilt.json'):
    return {tuple(r[:-2]):tuple(r[-2:])for r in read(S/nm)}
if __name__=='__main__':
    k={}
    considerD(sample(),k)
    considerD(sample(1),k)
    considerD(more(dict(k)),k)
    save(k);display(k)
~~~~~~
