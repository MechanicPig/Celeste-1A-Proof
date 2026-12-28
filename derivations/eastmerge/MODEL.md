# eastmerge · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Dominance.lean](Dominance.lean)

- [check.py](#src-check-py)
- [heads.py](#src-heads-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""East-socket dominance, using the public offline C# interface only.

The archive is a set of witnesses, not a completeness assumption. We certify
a coupled continuation claim for these histories, *not* that every possible
9b ascent has the form of one of them. See the written simulation relation.
"""
import argparse,hashlib,subprocess,json,struct
from fractions import Fraction as Q
from heads import *
from interface import sources,KB
from export import atlas,box
from upseam import compact

ZONE=['10a','11:E','12','12a','12z','end']
def last_east(g):
    """Unbounded reachability, no prices. Even if rooms repeat, the
    suffix AFTER THE LAST E cannot ever leave this set and still win."""
    def back(a):
        seen={'end'}
        while True:
            b=seen|{u for u in a for v in a[u] if v in seen and (u,v)!=('9b','10a')}
            if b==seen:return sorted(b)
            seen=b
    keep=back(g)
    cross=sorted([u,v] for u in g for v in g[u] if u not in keep and v in keep)
    need(keep==ZONE and cross==[['9b','10a']],'new side entrance into eastern suffix')
    faux={**g,'10':g['10']+['10a']}
    need({'10','1','9b'}<=set(back(faux)),'injected bypass did not break the cut')
    return dict(keep=keep,incoming=cross,injectedWesternEntrance=len(back(faux)))

def commitment(g):
    # Directed graph, camera count only. A return to chapter start can
    # cost zero but is not a transition to a later checkpoint.
    dist={(i,j):0 if i==j else int(j!='1') if j in g[i] else 100 for i in g for j in g}
    for k,i,j in itertools.product(g,repeat=3):
        dist[i,j]=min(dist[i,j],dist[i,k]+dist[k,j])
    rem={j:dist['12',j]+dist[j,'end'] for j in g}
    keep=sorted(j for j,v in rem.items() if v<6)
    need(keep==ZONE,'expanded late cone')
    need(sorted(j for j in g if dist['10a',j]+dist[j,'10a']<=2)==['10a','11:E','9b'],
         'a new two-door detour')
    need(set(j for j in g if '11:E' in g[j])=={'10a','12','12z'},'east 11 predecessors')
    need(set(j for j in g if '10a' in g[j])=={'9b','11:E','12','12a','end'},'10a predecessors')
    need(set(j for j in g if '12z' in g[j])=={'12'},'12z not locked')
    need('10a' not in g['10'] and dist['10','10a']==2,'shorter western return')
    # Reconstructed from ReturnGate. The pay-to-go of 281 already
    # permits a return after a first 10a, with the smaller dirty toll.
    a=read(P/'returngate/certificate.json')['bill']
    after=a['postReturn'];first=a['wide']+a['east11']
    deadlines={'preEast11Long':3*37+after,'preEast11Short':9+2*37+after,
       'reenter11':a['wide']+37+after,'outsideAfter12':first+6*37}
    need(after==281 and first==159 and min(deadlines.values())==364,'toll')
    return dict(lastEast=last_east(g),roomCone=keep,viaRooms=rem,excludedMinimum=deadlines,
                deadline=363,lateCutoff=2886-363)

def chute(r,F):
    """The paid date of a straight ground U is constant on the entire
    half-pixel band, not a sample claim. Leave pre-state viability open."""
    q=r['9b']
    need(q['y']==-2192 and [(e['x'],e['width']) for e in q['entities']
          if e['type']=='jumpThru' and e['y']==-2160]==[(3808,24)],'not the 2160 board')
    need(not box(3808,-2204,24,44)&F and box(3800,-2192,8,8)<=F and box(3832,-2192,8,8)<=F,'throat')
    need(all(e['x']<3808 or e['x']>=3832 or e['id']==4 for e in q['entities']),'new hazard')
    fp=lambda x:struct.unpack('<f',struct.pack('<f',x))[0]
    dt=fp(.0166667)
    # Bound the product and local additions by 0.00002/step; no
    # multiplication by the world coordinate. Final remainder ≤ .5.
    need(0<Q(fp(dt*240))-4 and abs(Q(fp(dt*240))-4)+Q(1,2**19)<Q(2,100000),'float bounds')
    rows=[]
    for h,n in [(11,7),(6,8)]:
        # Moving up by j integers triggers iff 2*j+h > 64.
        last=4*(n-1)+1;first=4*n-1
        need(n<10 and 2*last+h<=64<2*first+h and 2160+4*n+1<2197,'entry phase')
        need(2160+4*n+1+h<=2204,'sweep out of guard')
        timer=fp(.3)
        for _ in range(n):timer=fp(timer-dt)
        rows.append(dict(height=h,moving=n,lastMax=last,firstMin=first,firstMax=4*n+1,
                         attack=timer,postU=1+n+40))
    # On the next side of the seam: 7 strictly rising updates even
    # with an immediate cut jump. Through update 9 the possible DOWN
    # displacement cannot clear the 5-pixel gap to the bottom.
    need(-105+6*15.001<0 and sum(max(0,-105+j*15.001) for j in range(9))*dt+.001<1,
         'early drop')
    return rows

def codefacts(r,F):
    patch=ROOT.parents[2]/'Everest/Celeste.Mod.mm/Patches'
    src={
      'Player':['StrawberryCollectResetTimer <= 0f','StrawberryCollectIndex = 0;',
        'if (wallSpeedRetentionTimer > 0f)','wallSpeedRetained = Speed.X;',
        'if (forceMoveXTimer > 0f)','if (wallBoostTimer > 0f)','wallBoostDir = 0 - Facing;',
        'beforeDashSpeed = Speed;','fastJump || Math.Abs(Speed.X)','if (Scene.OnInterval(0.05f))',
        'hairFlashTimer -=','level.Session.Dashes++','SaveData.Instance.Assists.Hiccups',
        'if (follower.Entity is StrawberrySeed)','Dashes = MaxDashes;','dashCooldownTimer = 0.2f;',
        'MoveV(-40f * Engine.DeltaTime);','Leader.TransferFollowers();'],
      'Level':['NewLevel = !Session.LevelFlags.Contains','Session.LevelFlags.Add(levelData.Name);',
        'Session.FurthestSeenLevel = levelData.Name;','Session.Dashes == 0',
        'Session.Level = next.Name;', 'Session.FirstLevel = false;', 'player.CleanUpTriggers();',
        'Session.DeathsInCurrentLevel = 0;', 'Session.LevelData.Spawns.ClosestTo(to)',
        'Calc.PushRandom(Session.LevelData.LoadSeed);','!UserIO.Saving','!Completed && TimerStarted',
        'player.CenterY < (float)bounds.Top','player.Bottom > (float)bounds.Bottom',
        'player.TransitionTo(playerTo, direction)','!Transitioning && Wipe == null'],
      'Actor':['private Vector2 movementCounter;', 'public Vector2 ExactPosition => Position + movementCounter;'],
      'Platform':['shakeAmount = Calc.Random.ShakeVector();','OnShake(shakeAmount - vector);'],
      'Spikes':['Calc.Random.Choose(atlasSubtextures)'],
      'JumpthruPlatform':['Calc.Random.Next(num - 2)'],
      'Session':['DashesAtLevelStart = Dashes;','LevelFlags.Contains(level)'],
      'ChangeRespawnTrigger':['session.RespawnPoint = Target;'],
      'Refill':['respawnTimer -= Engine.DeltaTime;', 'Sprite sprite = flash;', 'Sprite sprite2 = this.sprite;',
                'float y = (sprite2.Y = num);','sprite.Y = y;','if (player.UseRefill(twoDashes))'],
      'CrumblePlatform':['GetPlayerOnTop() != null','GetPlayerClimbing() == null','yield return 0.2f;'],
      'FallingBlock':['500f * Engine.DeltaTime','PlayerFallCheck()','MoveVCollideSolids('],
      'Checkpoint':['SaveData.Instance.HasCheckpoint','TurnOn(animate: false);','level.AutoSave();'],
      'ZipMover':['Scene.OnInterval(0.1f)','yield return 0.1f;','MoveTo(vector);'],
      'Strawberry':['Follower.Leader != null && Scene.OnInterval(0.08f)','player.Leader.GainFollower(Follower);',
        'obj.StrawberryCollectResetTimer = 2.5f;','session.DoNotLoad.Add(ID);',
        'Collider = new Hitbox(14f, 14f, -7f, -7f);'],
      'CS01_Ending':['level.RegisterAreaComplete();'],
      'Monocle/Scene':['actualDepthLookup[entity.depth] +=','entity.actualDepth = (double)entity.depth - value;'],
      'Monocle/EntityList':['entities.Sort(CompareDepth)','b.actualDepth - a.actualDepth'],
      'Everest/Player':['framesAlive >= 8','framesAlive < 6','GetLevelSet() != "Celeste"']}
    out={}
    for stem,snips in src.items():
        p=(patch/'Player.cs' if stem.startswith('Everest') else KB.parent/(stem+'.cs')
           if '/' in stem else KB/(stem+'.cs'))
        a=p.read_text(encoding='utf-8-sig')
        need(all(v in a for v in snips),(str(p),[v for v in snips if v not in a]))
        out[stem]=sh(p)
    # Record the possible consumers. Not a claim that "no grep hit"
    # would on its own prove noninterference.
    lookup={}
    for path in list(KB.glob('*.cs'))+list(patch.glob('*.cs')):
        s=path.read_text(encoding='utf-8-sig')
        for term in ('.GetLevelFlag(','.LevelFlags.', '.NewLevel', '.FurthestSeenLevel', '.AutoSave()'):
            if term in s:
                name=('Everest/' if path.parent==patch else '')+path.stem
                lookup.setdefault(term,{})[name]=sh(path)
    for term,hits in lookup.items():
        need(all(s.split('/')[-1] in {'BadelineOldsite','BirdNPC','Commands','IntroCrusher','NPC05_Badeline',
             'Level','ReturnMapHint','Checkpoint','CS10_Ending'} for s in hits),('unexpected reader',term,hits))
    allRooms=['10a','11','12','12a','12z','end'];inv={}
    permitted={'jumpThru','crumbleBlock','spikesUp','spikesDown','spikesLeft','spikesRight','refill','spring',
          'zipMover','strawberry','lightbeam','fallingBlock','fakeWall','wire','memorial','bonfire','memorialTextController',
          'cameraOffsetTrigger','cameraTargetTrigger','eventTrigger','goldenBerryCollectTrigger'}
    for n in allRooms:
        row=r[n]
        z=row['entities']+row['triggers'];inv[n]=dict(sorted(collections.Counter(q['type'] for q in z).items()))
        need(set(inv[n])<=permitted and all(not q.get('attrs',{}).get('winged') and not q.get('nodes')
             for q in z if q['type']=='strawberry'),('special',n))
    need(r['10a']['spawns']==[[3824,-2216]] and r['10a']['y']==-2416
         and [(q['x'],q['y']) for q in r['10a']['entities'] if q['type']=='refill']==[(3928,-2320)]
         and not box(3808,-2224,24,32)&F,'10a low socket')
    a=read(D/'9b.state');v=a['level']['session']
    hero=next(e for e in a['entities'] if e['type']=='Celeste.Player')
    leader=next(c for c in hero['c'] if c['type']=='Celeste.Leader')
    need(not leader['f']['Followers'] and v['dashes']==v['dashesAtLevelStart']==46 and
          not v['strawberries'] and not v['keys'] and v['hitCheckpoint'] and
          not set(['10']+allRooms)&set(v['levelFlags'])
          and not v['restartedFromGolden'] and not v['cassette'] and not v['heartGem'] and
          next(i for i in a['entities'] if i['type']=='Celeste.Checkpoint')['f']['triggered'],'non-quiet prefix')
    need([(e['x'],e['y'],e['attrs']['winged']) for n in ['9b','10'] for e in r[n]['entities']
          if e['type']=='strawberry']==[(3856,-2112,False)],'new collectible')
    return dict(assets=out,flagReaders=lookup,inventory=inv)

def launch(a):
    return dict(req(a),track=['JumpthruPlatform','Refill','Strawberry'])

cosmetic={'flash','hairFlashTimer','playFootstepOnLand','fastJump'}
dead={'wallSpeedRetained':'wallSpeedRetentionTimer','forceMoveX':'forceMoveXTimer','wallBoostDir':'wallBoostTimer'}
masked=cosmetic|set(dead)|{'beforeDashSpeed','StrawberryCollectResetTimer','framesAlive'}
def freeze(a,neutral=True):
    q=a['player']
    f=a['frames'][-1][0]
    need(a['room']=='10a' and a['stop']=='done' and not a['transitioning'] and
         [f,'entered','10a'] in a['events'] and a['time']%170000==0,'not an entry')
    need(not any(k in ('collect','death','restart','save_quit','cutscene') for _,k,_ in a['events']),
         'residue from nonstandard route')
    need(q['StateMachine.State']==0 and q['Position'][1]==-2197 and q['movementCounter']==[0,0]
         and q['Speed']==[0,-105] and q['Dashes']==1 and q['Stamina']==110 and q['DashDir']==[0,-1]
         and q['varJumpTimer']==q['dashCooldownTimer']==.2 and q['varJumpSpeed']==-105 and q['AutoJump']
         and q['Engine.FreezeTimer']==0 and (not neutral or q['MInput.Current']==q['MInput.Previous']==[])
         and q['currentLiftSpeed']==q['lastLiftSpeed']==[0,0] and q['liftSpeedTimer']<=0 and q['hopWaitX']==0
         and q['wallSpeedRetentionTimer']<=0 and q['wallBoostTimer']<=0 and q['forceMoveXTimer']<=0
         and q['framesAlive']>=8 and q['StrawberryCollectResetTimer']<=0 and q['StrawberryCollectIndex']==0
         and q['dashAttackTimer']>0 and q['moveX']==0 and q['jumpGraceTimer']==0,'wrong state family')
    live={k:v[-1][1:] for k,v in a['tracked'].items() if v and v[-1][0]==f}
    return live

def compare(a,b,neutral=True):
    m,n=freeze(a,neutral),freeze(b,neutral)
    need(m==n and m.get('Celeste.Refill@10a#6')==[3928,-2320] and len(m)==4,('unexpected object set',m,n))
    differences=dif(a,b)
    need(set(differences)<=masked,('unexplained player field',set(differences)-masked))
    need(price(a)<price(b) and len(a['player'])==143,'not dominated')
    # Do not assume equality of either engine digest.
    return dict(early=price(a),late=price(b),delta=price(b)-price(a),different=differences,
          world=[a['digestWorld'],b['digestWorld']],player=[a['digestPlayer'],b['digestPlayer']])

def expanded(a):
    return dict(inputs=a,stop_on_room=False,player=True,time=True,
        track=['ZipMover','FallingBlock','CrumblePlatform','Refill'])

def fork(film):
    # Must start from the common recorded 9b arrival, no new followers.
    i=len(sim.expand(HEAD))-1
    need(film['frames'][i]==[3032,3564,-2044,654,90,'Normal',1,0] and
         [3032,'entered','9b'] in film['events'] and film['times'][i]==1968*170000,'wrong fork')
    xmax=max(t[1] for t in film['frames'][i:])
    need(xmax<=3836 and xmax+.5+4<3856-7,'could touch normal berry')
    return xmax

def witness():
    # Same official chapter start on all three. Only these are used for
    # the complete suffix test, not all 68 cells.
    paths=[HEAD+E,HEAD+turn+exitW+exact+rise('R',False),HEAD+loop+exitW+exact+rise('R',False)]
    a,b,c=runs([launch(p) for p in paths])
    diffs=[compare(a,c),compare(b,c)]
    need([price(x) for x in [a,b,c]]==[2072,2438,2548] and
          set(diffs[1]['different'])=={'StrawberryCollectResetTimer','framesAlive'},'specific pair')
    Y=runs([expanded(p+TAIL) for p in paths]);facts=[];histories=[]
    for i,(head,x,y) in enumerate(zip(paths,[a,b,c],Y)):
        t=x['frames'][-1][0];raw=len(sim.expand(head))
        need(y['stop']=='cutscene' and y['events'][-1][1:]==['cutscene','end_city'] and
             y['frames'][raw-1][0]==t and price(y)-price(x)==815,'full replay')
        fork(dict(y,frames=y['frames'][:raw]))
        histories.append([[name,y['times'][f-y['frames'][0][0]]//170000] for f,e,name in x['events']
                          if f>=3032 and e=='entered'])
        drop=lambda seq:[[f-t,*rest] for f,*rest in seq if f>t]
        facts.append(dict(motion=drop(y['frames']),events=drop(y['events']),
             costs=[u-x['time'] for u in y['times'][raw:]],
             entities={k:drop(seq) for k,seq in y['tracked'].items() if drop(seq)}))
    need(facts[0]==facts[1]==facts[2] and len(facts[0]['motion'])==875,'nonmatching movie')
    film=facts[0]
    need(histories[2]==[['9b',1968],['10',2126],['9b',2205],['10a',2548]],'not a western excursion')
    return dict(inputsFrom9b=[p[len(HEAD):] for p in paths],atDoor=diffs,visits=histories,
        mark=[price(y) for y in Y],afterPaid=815,rawRows=len(film['motion']),events=film['events'],
        tracks={k:len(v) for k,v in film['entities'].items()},
        projectedFilmSHA=hashlib.sha256(compact(film).encode()).hexdigest())

def canaries():
    # Same visible input on the boundary, different age of the raw key.
    h=HEAD+E[:-1]
    x,y,u,v=runs([req(h+a+b) for b in ([],['1,J']) for a in (['40,J'],['39','1,J'])])
    d=dif(x,y)
    need(set(d)=={'Input.Jump.bufferCounter','MInput.Previous'} and x['digestWorld']==y['digestWorld']
        and x['frames']==y['frames'] and u['frames'][-1][3:5]==[0,-105] and
        v['frames'][-1][3:5]==[170,-160],'lost buffered wallbounce')
    # At the same column and with all buttons released the two postures
    # sample a DIFFERENT slat. Compare after 3 neutral moves.
    a,b=runs([req(HEAD+straight+rise('R',post)+['3']) for post in (False,True)])
    need(abs(a['frames'][-1][2]+2202.9167)<.001 and b['frames'][-1][2]==-2202.25,'lost slat distinction')
    return dict(history=d,heldNext=u['frames'][-1],freshNext=v['frames'][-1],
                neutral3=[a['frames'][-1],b['frames'][-1]])

def probe_pair(x,y,words):
    def test(word):
        return dict(inputs=word,stop_on_room=False,player=True,time=True)
    tests=[x+w for w in words]+[y+w for w in words]
    a=list(go(tests,False,test,part=len(words)))
    for w,q,r in zip(words,a[:len(words)],a[len(words):],strict=True):
        i,j=len(sim.expand(x)),len(sim.expand(y))
        need(q['time']-q['times'][i-1]==r['time']-r['times'][j-1] and
             [v[1:] for v in q['frames'][i:]]==[v[1:] for v in r['frames'][j:]] and
             (q['stop'],q['detail'],q['room'],q['transitioning'])==
             (r['stop'],r['detail'],r['room'],r['transitioning']),('unmatched motion',w))
        if 'player' in q and q['player'] and r.get('player'):
            d=dif(q,r)
            need(set(d)<=masked,('new live deviation',w,d))
            for k0,timer in dead.items():
                if k0 in d:need(q['player'][timer]<=0,'live old value')

def flight(plan):
    a=launch(plan)
    del a['rows']
    return a

def table(w):
    jobs=[(label,pair(w,*label)) for label in names()]
    plans=[x for _,ps in jobs for x in ps]
    dispatch=iter(go([p[:-1] for p in plans],part=34))
    roots=iter(go(plans,fn=flight,part=6))
    lines=[];fixed=None;xmax=0
    vary={'Position','PreviousPosition','Facing','wasDucking','highestAirY','gliderBoostTimer','dashAttackTimer'}
    for (x,f,d),ps in jobs:
        early,late=next(roots),next(roots)
        q,u=next(dispatch),next(dispatch)
        z=compare(early,late)
        need(set(dif(q,u))<=masked|{'movementCounter'},'different live state before camera')
        for src,arr in ((q,early),(u,late)):
            xmax=max(xmax,fork(arr))
            s=src['player']; t=arr['player']; delta=8 if d else 7
            need(src['transitioning'] and src['room']=='9b' and src['frames'][-1]==arr['frames'][-41] and
                 src['events'][-1][1:]==['room','10a'] and src['time']+40*170000==arr['time'] and
                 s['MInput.Current']==s['MInput.Previous']==['Up'] and s['Position']==[x,-2160-4*delta]
                 and s['Speed']==[0,-105] and s['StateMachine.State']==0,'dispatch or time')
            need(t['PreviousPosition']==[x,-2160-4*(delta-1)] and t['highestAirY']==t['PreviousPosition'][1]
                 and t['gliderBoostTimer']==(.41666633 if d else .43333304),'label does not determine trace')
            const={k:v for k,v in t.items() if k not in vary|masked}
            if fixed is None:fixed=const
            need(fixed==const,'change in invariant field')
        need([v[2] for v in early['events'] if v[1]=='entered'][-2:]==['9b','10a'] and
             [v[2] for v in late['events'] if v[1]=='entered'][-4:]==['9b','10','9b','10a'],'unintended history')
        s=early['player']
        need(s['Position'][0]==x and s['Facing']=={'R':'Right','L':'Left'}[f] and
             s['wasDucking']==d and s['dashAttackTimer']==(.16666642 if d else .18333311) and
             z['early']<=2087 and z['late']>=2523,'wrong label')
        need(early['digestWorld']!=late['digestWorld'],'review world differences')
        lines.append(dict(x=x,face=f,demo=d,**z))
    need(len(lines)==68 and len({(p['x'],p['face'],p['demo']) for p in lines})==68,'not all pairs')
    need(next(roots,None) is None and next(dispatch,None) is None,'excess response')
    return lines,dict(common=fixed,labelFields=sorted(vary),reviewed=sorted(masked),maxX=xmax)

def bindings(w,tab):
    # Positive controls for the separate UpSeam lemma. No menu bindings
    # or other inputs are mixed in with these final samples.
    def final5(mask,c):
        if not mask:return ['40']
        return [str(35+c),str(5-c)+','+mask]
    jobs=[(i,x[:-1]+final5(mask,c),y[:-1]+final5(mask,c),mask,c)
        for i,name in enumerate(names()) for x,y in [pair(w,*name)]
        for mask in ('','J','K','J,K') for c in (range(5) if mask else (0,))]
    it=iter(go([p for _,x,y,_,_ in jobs for p in (x,y)],fn=launch,part=32))
    states=set()
    for i,x,y,mask,c in jobs:
        a,b=next(it),next(it)
        z=compare(a,b,neutral=False)
        need((z['early'],z['late'],z['world'])==(tab[i]['early'],tab[i]['late'],tab[i]['world']),
             'input changes entry')
        t=a['player']; life=t['Input.Jump.bufferCounter']
        credit=sum(life>k*.0166667 for k in range(1,6))
        need(c==credit and not t['Input.Jump.consumed'] and len(t['MInput.Current'])==len(mask.split(','))*bool(mask),
             ('binding discrepancy',mask,c,life,t['MInput.Current']))
        states.add((i,tuple(t['MInput.Current']),credit))
    need(len(states)==16*68 and next(it,None) is None,'wrong binding count')
    print('checked jump boundary pairs',len(states),flush=True)

def challenges(w):
    probes=[['19'],['9,R,J','4,R,U,X','12,R'],['6,L,G,J','7,L,K','6,R','14,U,Z'],
        ['3,R','8,R,G,J','8,U,X','8,R,J'],['3,L','6,L,G,K','7,R,J','15,R,U,X'],
        ['13,D','7,L,Z','9,L,J','20'],['4,R,G,J','10,L,G,K','4,R,D,X','6,L','12,R'],
        ['20,R','13,R,Z','14,R,J'],['1,P','1,C','10','12,L,G,J','18,R'],
        ['2','1,R,K','20,L,J','11,R,G','10,R,K']]
    pairs=[pair(w,*label) for label in names()]
    for i,(x,y) in enumerate(pairs):
        probe_pair(x,y,probes)
        if i%17==16:print('matched challenge families',i+1,flush=True)
    return probes

def run(write=False,derive=False,stress=False):
    k=read(P/'landmarks/certificate.json');t=read(P/'passgraph/certificate.json')
    base=P/'returngate/certificate.json'
    need(read(base)['parent']==sh(P/'passgraph/certificate.json') and
          SCORE['valid'] and SCORE['completed'] and SCORE['recorded_from_start'] and SCORE['paid_game_ticks']==2887,
          'control or parent changed')
    m,r,at,F=atlas()
    need(sources(k,r,F,at,m)==t['native'],'source drift')
    src=codefacts(r,F);tube=chute(r,F)
    guard=commitment(read(P/'bubblegate/certificate.json')['cut']['adj'])
    dst=HERE/'certificate.json'
    if write or derive:w=book()
    else:w=read(dst)['words']
    tab,contract=table(w)
    witness0=witness();bad=canaries()
    need(witness0['mark']==[2887,3253,3363],'not the 2072/2438/2548 triple')
    short=[q['early'] for q in tab];long=[q['late'] for q in tab];saves=[q['delta'] for q in tab]
    stats=dict(pairs=len(tab),minEarly=min(short),maxEarly=max(short),minLate=min(long),maxLate=max(long),
          minSaved=min(saves),maxSaved=max(saves),deadline=guard['deadline'])
    need(stats==dict(pairs=68,minEarly=2072,maxEarly=2087,minLate=2523,maxLate=2537,
                     minSaved=437,maxSaved=462,deadline=363),'unexpected relation')
    print('prices',stats,flush=True)
    if stress:
        bindings(w,tab)
        challenges(w)
    lean=HERE/'Dominance.lean'
    t=subprocess.run([str(ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'),
         '-DwarningAsError=true',str(lean)],capture_output=True,encoding='utf8',timeout=60)
    need(t.returncode==0 and all('EastMerge.'+n in t.stdout for n in ['couple','lastDoor','eliminate','lateCone']) and
          not any(s in t.stdout+t.stderr for s in ['Lean.ofReduceBool','sorryAx']),t.stdout+t.stderr)
    print(t.stdout.strip())
    record=dict(assets=[sh(q) for q in (base,MOVIE,WEST,START,EXE,HERE/'heads.py',lean,D/'9b.plan',
                D/'9b.state',P/'bubblegate/certificate.json',P/'upseam/JumpBoundary.lean',HERE/'check.py')],
          controls=witness0,negative=bad,code=src,guard=guard,chute=tube,summary=stats,
          contract=contract,words=w,table=tab,liveAdvanced=False)
    if write:dst.write_bytes((json.dumps(record,indent=1)+'\n').encode('utf8'))
    need(read(dst)==record,'receipt discrepancy')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for k in ('write','derive','stress'):ap.add_argument('--'+k,action='store_true')
    run(**vars(ap.parse_args()))
~~~~~~

<a id="src-heads-py"></a>
## heads.py

[回到本节](README.md)

~~~~~~python
"""Construct two different actual histories, not patched room starts."""
from pathlib import Path
import sys,itertools,collections
HERE=Path(__file__).resolve().parent
P=HERE.parent
sys.path.insert(0,str(P/'passgraph'))
from films import ROOT,sh,read,need,runs,rows_from_receipt,join,START,EXE,sim,wslpath
from upseam import req
D=ROOT/'fork1/race_resume'
SCORE=read(D/'result.json')
MOVIE=ROOT/SCORE['source'];WEST=P/'landmarks/westdoor.json'
ROW=rows_from_receipt(MOVIE)
HEAD=join(ROW[:14],enter_after_last=True)
TAIL=join(ROW[15:])
E=read(D/'9b.plan')['inputs']+['40']
W=read(WEST)
WESTRAW=sim.expand(W['inputs'])[:W['localRawConsumed']]
straight=sim.compress(sim.expand(E)[:62])
turn=sim.compress(WESTRAW[:114])+['48,R','14']
loop=sim.compress(WESTRAW)+['40','84','24,R','14']
exitW=['9,L','35,L,D','15,R,Z','16,R','11,L','9','10,R,X','22,R,J',
       '15,R,U,X','35,R','6,L','5','15,U,X','16,R,G,J','20']
exact=['2,R','9,L','5','1,R','8']
def rise(face,demo):
    return ['5,U,'+('Z' if demo else 'X'),'1,'+face,('6' if demo else '5')+',U','40']
def go(plans,local=False,fn=req,part=48):
    data0=[dict(state=wslpath(D/'9b.state'))] if local else []
    plans=list(plans)
    for start in range(0,len(plans),part*10):
        w=plans[start:start+part*10]
        d=runs(data0+[{'batch':[fn(s) for s in w[i:i+part]]} for i in range(0,len(w),part)])
        for pack in d[len(data0):]:
            for r in pack['results']:
                need(r['ok'] and not r['warnings'],('bad reply',r.get('warnings')))
                yield r

def walk():
    yield []
    for n in range(1,20):
        for b in ('R','L'):
            yield [str(n)+','+b]
            for h in (1,2,3,4):
                for c in ('',',R',',L',',D'):
                    yield [str(n)+','+b,str(h)+c]

def book():
    # Local calls only choose feasible steering words. Every one must
    # subsequently be re-executed from the same authentic chapter start.
    out={}
    for source,p in [('east',straight),('west',loop+exitW)]:
        raw=sorted(walk(),key=lambda u:(len(sim.expand(u)),len(u),u))
        cols={}
        for w,a in zip(raw,go([p+w+rise('R',False) for w in raw],True),strict=True):
            if a['room']!='10a' or a['stop']!='done' or a['transitioning']:continue
            q=a['player']
            if q['wallSpeedRetentionTimer']>0 or q['wallBoostTimer']>0:continue
            x,y=q['Position']
            if y!=-2197 or q['wasDucking']:continue
            cols.setdefault(str(x),w)
        need(set(map(int,cols))==set(range(3812,3829)),('missing columns',source,sorted(cols)))
        out[source]=cols
    return out

def names():
    return itertools.product(range(3812,3829),('R','L'),(False,True))
def pair(w,x,f,d):
    return (HEAD+straight+w['east'][str(x)]+rise(f,d),HEAD+loop+exitW+w['west'][str(x)]+rise(f,d))
def price(a):return a['time']//170000
def dif(a,b):
    p,q=a['player'],b['player']
    need(set(p)==set(q),'mismatched field inventory')
    return {k:[p[k],q[k]] for k in sorted(p) if p[k]!=q[k]}
if __name__=='__main__':
    w=book();print(w)
    aa=list(go([m for row in names() for m in pair(w,*row)]))
    diff=collections.Counter()
    for row,a,b in zip(names(),aa[::2],aa[1::2],strict=True):
        diff.update(dif(a,b).keys())
        if a['transitioning'] or b['transitioning']:print('seam',row)
    print(diff)
    for k in diff:
        print(k,sorted({str(dif(a,b).get(k)) for a,b in zip(aa[::2],aa[1::2])})[:6])
~~~~~~
