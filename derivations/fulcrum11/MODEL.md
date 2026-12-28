# fulcrum11 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Fulcrum.lean](Fulcrum.lean)

- [account11.py](#src-account11-py)
- [band.py](#src-band-py)
- [Basis.lean](#src-basis-lean)
- [checkpoint11.py](#src-checkpoint11-py)
- [coast.py](#src-coast-py)
- [fulcrum.py](#src-fulcrum-py)
- [lawful.py](#src-lawful-py)
- [lever.py](#src-lever-py)
- [march11.py](#src-march11-py)
- [probe44.py](#src-probe44-py)
- [ratchet.py](#src-ratchet-py)
- [respawn-h.cpp](#src-respawn-h-cpp)
- [respawn-h.inc](#src-respawn-h-inc)
- [respawn-hard.cpp](#src-respawn-hard-cpp)
- [respawn-hard.inc](#src-respawn-hard-inc)
- [ridge_test.py](#src-ridge-test-py)
- [shutter.py](#src-shutter-py)
- [verify_fulcrum.py](#src-verify-fulcrum-py)
- [wedge.cpp](#src-wedge-cpp)
- [wide-hard.cpp](#src-wide-hard-cpp)
- [wide-hard.inc](#src-wide-hard-inc)
- [wide-split.cpp](#src-wide-split-cpp)
- [wide-split.inc](#src-wide-split-inc)

<a id="src-account11-py"></a>
## account11.py

[回到本节](README.md)

~~~~~~python
"""Offline, no hub interaction. Check all branches before claiming a price."""
from coast import *
import grant11 as pa
import struct,re
K=pa.clock11.aq.spill.portals.rails.KB
cert=g.cert
PIN='336ab2860a3d887d097653f4e4fff425f8fa4e4eb778160b99612f2b8de8febb'
def lineage():
    need(sh(P/'elbow6/certificate.json')==PIN,'parent')
    z=cert('elbow6')
    for k,v in z['parents'].items():need(sh(P/k/'certificate.json')==v,'ancestor '+k)
    for k in ['elbow6','cleft11','spout','sluice12','alcove9','keel8']:
        for n,v in cert(k)['files'].items():need(sh(P/k/n)==v,'pinned '+k+'/'+n)
    need(pa.old.security(z['bill'])==z['security'],'parent clock')
    need(g.pressure11()==g.local('heated.inc') and g.static11()==g.local('frozen.inc'),'parent codegen')
    return dict(**z['parents'],elbow6=PIN)
def phases():
    calc=pa.pulse(pa.clock11.calendar())
    need(calc==cert('cleft11')['phases']and max(calc[2][:9])==79,'phase replay')
    return calc
def refs():
    def check(k,*terms):
        p=K/(k+'.cs');b=p.read_text(encoding='utf-8-sig')
        i=0;q=[]
        for t in terms:
            if t not in b[i:]:raise ValueError('missing '+k+' '+t)
            i=b.index(t,i);q.append(1+b.count('\n',0,i));i+=len(t)
        return [k,sh(p),q]
    return [
        check('CrumblePlatform','base(position, width, 8f, safe: false)','IEnumerator Sequence()',
              'GetPlayerOnTop()','GetPlayerClimbing()','(onTop ? 1 : 3)','yield return 0.2f;',
              'float timer = 0.4f;','Collidable = false;','yield return 2f;','Collidable = true;'),
        check('Solid','GetPlayerOnTop()','CollideFirst<Player>(Position - Vector2.UnitY)','GetPlayerClimbing()',
              'entity.StateMachine.State == 1','CollideCheck(entity, Position + Vector2.UnitX)'),
        check('ZipMover','HasPlayerRider()', 'yield return 0.1f;', 'yield return null;', '2f * Engine.DeltaTime',
              'Ease.SineIn(at)', 'MoveTo(vector);', 'yield return 0.5f;'),
        check('Spikes','new Hitbox(size, 3f, 0f, -3f)','new PlayerCollider(OnCollide)',
              'private void OnCollide','case Directions.Up:', 'player.Speed.Y >= 0f && player.Bottom <= Bottom'),
        check('Player','new Hitbox(8f, 9f, -4f, -11f)','new Hitbox(8f, 4f, -4f, -6f)',
              'varJumpTimer -= Engine.DeltaTime;', 'wallSpeedRetentionTimer > 0f',
              'else if (!CollideCheck<Solid>(Position + Vector2.UnitX * Math.Sign(wallSpeedRetained)))',
              'Speed.X = wallSpeedRetained;', 'hopWaitX != 0', 'base.Update();',
              'MoveH(Speed.X','MoveV(Speed.Y','Collider = hurtbox;', 'component2.Check(this)', 'level.EnforceBounds(this)'),
        check('Player','private Vector2 LiftBoost','liftSpeed.Y = -130f;', 'public void Jump(bool','varJumpTimer = 0.2f;',
              'Speed.X += 40f','Speed.Y = -105f;', 'Speed += LiftBoost;', 'varJumpSpeed = Speed.Y;',
              'private void SuperJump()', 'Speed.X = 260f', 'Speed.X *= 1.25f;', 'private bool WallJumpCheck',
              'int num = 3;', 'num = 5;', 'return CollideCheck<Solid>(Position + Vector2.UnitX * dir * num);',
              'private void SuperWallJump','varJumpTimer = 0.25f;','Speed.X = 170f', 'Speed.Y = -160f;',
              'Speed += LiftBoost;', 'varJumpSpeed = Speed.Y;', 'private void ClimbJump()', 'Jump(particles: false, playSfx: false);'),
        check('Player','private void OnCollideH(', 'wallSpeedRetentionTimer = 0.06f;', 'dashAttackTimer = 0f;',
              'private void NormalEnd()', 'wallSpeedRetentionTimer = 0f;', 'private int NormalUpdate()',
              'Speed.Y = LiftBoost.Y;', 'MoveVExact(-i);', 'if (!onGround)', 'Math.Abs(Speed.Y) < 40f', '900f * num7 * Engine.DeltaTime',
              'Speed.Y = Math.Min(Speed.Y, varJumpSpeed);', 'if (canUnDuck && WallJumpCheck(-1))',
              'if (Facing == Facings.Left', 'ClimbJump();','private void ClimbBegin()', 'Speed.X = 0f;',
              'private void ClimbEnd()', 'wallSpeedRetentionTimer = 0f;', 'private int ClimbUpdate()', 'Speed += LiftBoost;',
              'num = -45f;', 'private void ClimbHop()', 'Speed.Y = Math.Min(Speed.Y, -120f);'),
        check('Player','private void DashBegin()', 'dashCooldownTimer = 0.2f;', 'beforeDashSpeed = Speed;',
              'private IEnumerator DashCoroutine()', 'Vector2 speed = value * 240f;', 'Speed.X *= 1.2f;',
              'Speed = DashDir * 160f;', 'Speed.Y *= 0.75f;')]
def clock():
    def single(x):return struct.unpack('<f',struct.pack('<f',x))[0]
    dt=single(.0166667)
    def ticks(t):
        n=0;x=single(t)
        while x>0:x=single(x-dt);n+=1
        return n
    weights=[ticks(x) for x in [.2,.25,.5,.16,2.]]
    need(weights[:4]==[12,15,30,10]and weights[4]>104,'durations')
    need(dt==cert('spindle')['timing']['dt']and 14<single(dt*900)<15.001,'inc')
    for i in range(105,291):
        need(single(dt*i)+2**-19<((i*1000+59)//60+1)/1000,'rate')
    jump=(160+130)
    # A genuine hot WB remains >235 through at most 15 variable updates
    # followed by fewer than four normal gravity updates.
    need(jump-4*14<=235 and 1+15+4<2*12,'heat length')
    speeds=[170]
    for _ in range(2):speeds.append(max(240,(1201*speeds[-1]+999)//1000,205))
    need(speeds==[170,240,289]and speeds[-1]<325,'carrier')
    return dict(dt=dt,timers=weights,v=speeds)
def environment():
    _,r,attr,F=g.atlas()
    z=r['11'];base=pa.sceneAudit(r,F)
    need(base==cert('cleft11')['environment'] and attr['11']['windPattern']=='None'and not attr['11']['space'] and
         [x['type'] for x in z['triggers']]==['cameraTargetTrigger'],'scene')
    ups=sorted([x['x'],-x['y'],x['width']] for x in z['entities'] if x['type']=='spikesUp'and x['x']>=3408)
    need(ups==[[3472,2440,8],[3480,2448,32],[3512,2480,32],[3544,2472,16],
        [3568,2592,24],[3592,2584,56],[3648,2560,8],[3672,2520,56],[3728,2512,24],[3736,2560,16]],'up list')
    for x,h,w in ups[:-1]:
        need(g.box(x,-h,w,1)<=F and not (x<3752 and x+w>3736 and h>=2528),'support')
    need(not F&g.box(3656,-2616,40,8)and not F&g.box(3736,-2624,16,96),'obstacles')
    # Check the integer intersection and union for every possible displacement.
    bands=[]
    for u in range(65):
        hits=[set(range(t-32,t)) for t in range(2560,2561+u)]
        both=set.intersection(*hits);anypos=set.union(*hits)
        need(both==set(range(2528+u,2560)) and anypos==set(range(2528,2560+u)),'car slab')
        bands.append(len(both))
    # A probe over one to five columns cannot meet a new tile face at
    # distances 2..5 if the player's west edge is already tile-aligned.
    choices=0
    ends=list(range(3400,3768,8))+[3696,3752]
    for x in range(3428,3749,8):
        for edge in ends:
            if edge>x-4:continue
            for d in [3,5]:
                need(not (x-4-d<edge)or x-5<edge,'same wall')
                choices+=1
    # Test the four slot maps, comparing the foreground to the tile set.
    for vehicle in [False,True]:
        for solid in [False,True]:
            a=paint(g.scene(True)if vehicle else g.corridor(),True,vehicle,solid).splitlines()
            G=set(F)
            if vehicle:G|=g.box(3736,-2560,16,32)
            if solid:G|=g.box(3656,-2616,40,8)
            cells=[''.join('1'if (i,j)in G else '0'for i in range(423,474))for j in range(-341,-294)]
            need(a[5:]==cells,'foreground')
            q=list(map(int,a[2].split()))
            need(q[0]==9+vehicle and sorted([3408+i,2704-j-3,w]for i,j,w,l in zip(*[iter(q[1:])]*4)if l==3)
                    ==ups[:9+vehicle],'floor spikes')
    prev=cert('cleft11')['receipts']
    deadline={}
    for k,n in [('wide',60),('respawn',59)]:
        earlier=prev[k]['scans']['curve']
        c=g.read(g.D/('seats-'+k+'.json'))['rows']
        need(len(earlier)==len(c) and c[n-2][7]<2616000 and c[49][7]<2598000,'old trigger')
        h=prev[k]['bands']
        need(h[n-1-49][-1]<2616000 and h[50-49][-1]<2598000,'old moving trigger')
        need(51+3*11>n+10 and 51+11+30>n+10,'side delay')
        deadline[k]=[c[n-2][7],h[n-1-49][-1],n,n+11]
    return dict(spikes=ups,nonempty=bands,left=choices,crumble=deadline)
if __name__=='__main__':
    print('lineage',len(lineage()),'phases',len(phases()[0]),clock())
    print('source',len(refs()),environment()['crumble'])
~~~~~~

<a id="src-band-py"></a>
## band.py

[回到本节](README.md)

~~~~~~python
"""Intersection of all still possible car heights. Never use a single movie phase."""
from fulcrum import *
def boxcar(s):
    # X center local. The car occupies horizontal [328,344), upper edge=144-u.
    s=change(s,'struct Map{','struct Map{\n    int rise=64;')
    s=change(s,'bool rock(int x,int f,int h)const{','''bool rock(int x,int f,int h)const{
        if(rise<32&&x>324&&x<348&&f>144&&f-h<176-rise)return true;''')
    return s
def moving(v):
    # Assign a fresh grid on every day; the previous set continues unchanged.
    return change(v,'o.d=0;', '''o.d=0;
        int hmax=h-2573;
        require(hmax>=0&&hmax<=64,"stroke");
        g.m=n<SWITCH?m:nextMap;
        g.m.rise=hmax;
        require(g.m.crumble.size()==(n<SWITCH?65:66),"domain");
        g.m.crumble.erase(g.m.crumble.end()-65,g.m.crumble.end());
        for(int shift=0;shift<=hmax;shift++)g.m.crumble.push_back(Box{328,144-shift,16,32});
        g.layout();''')
def setup(k,n):
    c=refresh(charged(maker('fpn')))
    v=paid(inject('fpn'))
    v=change(v,'Map m;m.read(s);','Map m,nextMap;m.read(s);nextMap.read(s);')
    v=moving(v).replace('SWITCH',str(71 if k=='wide'else 70))
    v=prune(v,n)
    base=g.corridor()
    terrain=paint(base,True,False,True)+paint(base,True,False,False)
    return boxcar(c),terrain,v
if __name__=='__main__':
    p=fire('h','wide',102,'static-wide-fp-104','--write'in sys.argv,setup('wide',102))
    for r in p['rows']:
        if r[0]%4==0 or r[0]in r[1:6]:print(r[0],r[6:11],r[16:])
~~~~~~

<a id="src-basis-lean"></a>
## Basis.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxRecDepth 5000
set_option maxHeartbeats 15000000
namespace Fulcrum

def key (clk heat mark : Nat) :=
  let i := 79 + clk - 1 + 12*mark + 96*heat
  if i < 145 then i else i+20

theorem keys {c t m : Nat} (cl : 1 ≤ c) (ch : c ≤ 12) (th : t ≤ 3) (mh : m ≤ 7) :
    79 ≤ key c t m ∧ key c t m < 484 ∧
      (key c t m < 145 ∨ 165 ≤ key c t m) := by
  unfold key
  dsimp only
  split <;> omega

theorem injective {c c' t t' m m' : Nat} (cl : 1 ≤ c) (ch : c ≤ 12) (mh : m ≤ 7)
    (cl' : 1 ≤ c') (ch' : c' ≤ 12) (mh' : m' ≤ 7)
    (eq : key c t m = key c' t' m') :
    c=c' ∧ m=m' ∧ t=t' := by
  unfold key at eq
  dsimp only at eq
  split at eq <;> split at eq <;> omega

theorem aligned {x wall d : Int} (small : d ≤ 5)
    (toward : 0 < d) (hit : 8*x - d < 8*wall) :
    8*x-1 < 8*wall := by omega

theorem excludeCombo {u v old wall drag a : Nat} (direct : u ≤ old)
    (fromWall : v ≤ wall) (floor : a ≤ 205 ∨ a+drag ≤ u+49 ∨ a+drag ≤ v) :
    a ≤ max 205 (max (old+49-drag) (wall-drag)) := by omega

theorem ledge {g n : Nat} (need : 2674 ≤ g + 5*n) (low : g ≤ 2618) :
    11 < n := by omega
theorem plate {t a b : Nat} (top : 60 ≤ a) (side : 51 ≤ b)
    (delay : a+11 ≤ t ∨ b+3*11 ≤ t) : 71 ≤ t := by omega
theorem plateReset {t a b : Nat} (top : 59 ≤ a) (side : 51 ≤ b)
    (delay : a+11 ≤ t ∨ b+3*11 ≤ t) : 70 ≤ t := by omega

-- Occupied intervals use local downward coordinates on the actual probe.
theorem band {r u f h : Int} (shift : 0 ≤ r) (extent : r ≤ u)
    (top : f > 144) (bottom : f-h < 176-u) :
    144-r < f ∧ f-h < 176-r := by omega

theorem phaseCover {v a : Nat} (touch : v ≤ a) (cap : a ≤ 130) :
    45+v ≤ 175 ∧ 105+v ≤ 235 ∧ 160+v ≤ 290 := by omega
theorem expires {v : Nat} (large : v ≤ 290) : v-4*14 ≤ 235 := by omega
theorem twoCasts {i j k : Nat} (ij : i+12 ≤ j) (jk : j+12 ≤ k) (window : k ≤ 20) :
    False := by omega
theorem heatCheck : 170*1201 ≤ 240000 ∧ 240*1201 ≤ 289000 ∧ 289 ≤ 325 := by decide

-- The two independent copies preserve a disjunction, not a rectangular equality.
theorem split {y v b r : Nat} (Y : y ≤ b) (V : v ≤ r) (joint : 235 < y → v ≤ 325) :
    (y ≤ 235 ∧ v ≤ r) ∨ (y ≤ b ∧ v ≤ min r 325) := by omega

abbrev Day := Nat × Nat × Nat
def step (q : Day) (b : Nat) := max b q.1 + q.2.1
def scheduled (h : Nat) : List Day → Bool
  | [] => true
  | u :: us => decide (step u h ≤ u.2.2) && scheduled u.2.2 us
inductive Run : Nat → List Day → List Nat → Prop where
 | stop (h) : Run h [] []
 | next {v h : Nat} {q : Day} {qs vs} :
     v ≤ step q h → Run v qs vs → Run h (q::qs) (v::vs)
inductive Safe : List Day → List Nat → Prop where
 | stop : Safe [] []
 | next {v : Nat} {q : Day} {qs vs} :
     v ≤ q.2.2 → Safe qs vs → Safe (q::qs) (v::vs)

theorem horizon {p h : Nat} {days actual} (trace : Run p days actual)
    (start : p ≤ h) (data : scheduled h days = true) : Safe days actual := by
  induction trace generalizing h with
  | stop => exact Safe.stop
  | @next v t q qs vs act tail ih =>
    have a := (Bool.and_eq_true _ _).mp data
    have m := of_decide_eq_true a.1
    unfold step at act m
    have b : v ≤ q.2.2 := by omega
    exact Safe.next b (ih b a.2)

theorem room {u : Nat} (coldOrHot :
    103 ≤ u ∨ 102 ≤ u ∨ 26+87 ≤ u ∨ 26+84 ≤ u) : 102 ≤ u := by omega
theorem branch {u n : Nat} (price : 102 ≤ u)
    (path : u+40+193 ≤ n ∨ 86+31+40+193 ≤ n) : 335 ≤ n := by omega
theorem chapter {d a b : Nat} (prefixPrice : 1371 ≤ d)
    (e : 344+335+47 ≤ a ∨ 344+400 ≤ a ∨ 166+582 ≤ a)
    (w : 163+628 ≤ b) :
    2097 ≤ d+min a b ∧ 2162 ≤ d+b := by omega
theorem msCheck : 2097*17 = 35649 ∧ 2887-2097=790 := by decide
~~~~~~

<a id="src-checkpoint11-py"></a>
## checkpoint11.py

[回到本节](README.md)

~~~~~~python
"""Real one-step canaries: unchanged original inputs, no game or live bridge."""
from coast import *
import touch11 as saved
def payload():
    v,c,h=saved.pairs()
    parent=g.cert('cleft11')['controls']
    for key,val in v.items():
        need(json.loads(json.dumps(val))==parent[key],'challenge generation '+key)
    return v,c,h
def project(row):
    a=row.copy();q=a[3]
    if q<2 or 23<=q<=24 or 35<=q<=58:
        a[3]=1;a[8]=min(12,a[8]);a[23]=0
    for i in [11,21,22]:a[i]=0
    return a
def parts(v,k):
    return [(a,b) for a,b in v if (b[0]<=70)==(k=='hard')]
def probe(d,k,v,hot=False):
    if hot:
        src,boards,drv=precision(102)
        # These physical samples are from later motion. Test all possible
        # positions with full inherited energy; don't use them to assume
        # an early real car. No endpoint edits.
        src=change(src,'start.add(old,pre);advance();','''power=130;pre.pad[1]=290;pre.pad[2]=12;pre.pad[3]=16;pre.pad[4]=130;
                start.add(old,pre);advance();''')
        drv=change(g.color(),'o.test=true;','o.test=true;g.start.exact=g.prepared.exact=g.swept.exact=true;')
        arg='32'
    else:
        src,boards,drv=cold('fp','wide',104)
        drv=change(g.local('hill.cpp'),'o.probing=true;','o.probing=true;g.start.exact=g.prepared.exact=g.swept.exact=true;')
        arg='wide'
    a=boards.splitlines();need(len(a)==104,'pair maps')
    b='\n'.join(a[:52]if k=='hard'else a[52:])+'\n'
    trace=d/('probes-'+k);saved.dk.sl.emit(trace,[w for pair in v for w in pair])
    x,r,s=g.build(d,src,b,drv)
    try:w=wsl(x,r,'103',arg,trace,timeout=100)
    except subprocess.CalledProcessError as err:
        save=Z/('bad-transfer-'+str(time.time_ns())+'.txt')
        save.write_text(err.stderr,encoding='utf8')
        print(err.stderr[:360])
        if 'after 'in err.stderr:
            i=int(err.stderr.split('after ')[1].split()[0])
            print('pair',v[i],flush=True)
        raise
    need(w.split()==['2','tested',str(len(v))],'one-step count')
    print(k,w.strip(),flush=True)
    return dict(src=s,trace=sh(trace),count=len(v))
def sample(write=False):
    v,c,h=payload()
    out={}
    with tempfile.TemporaryDirectory(dir=Z)as f:
        d=Path(f)
        for name,data in [('moving',h),('frozen',c)]:
            saved.dk.sl.emit(d/'whole',[w for pair in data for w in pair])
            need(sh(d/'whole')==g.cert('cleft11')['controls'][name]['hash'],'same prefixes')
        for k in ['hard','late']:
            out[k]=probe(d,k,parts(c,k))
        out['moving']=probe(d,'moving',h,True)
        need(out['hard']['count']+out['late']['count']==3060 and out['moving']['count']==523,'all')
    store(Z/'samples.json',out,write)
    return out
if __name__=='__main__':sample('--write'in sys.argv)
~~~~~~

<a id="src-coast-py"></a>
## coast.py

[回到本节](README.md)

~~~~~~python
"""While a powered wallbounce is still above 235, horizontal reserve is small.
Split the normal bin, never intersect unrelated maxima without the cool copy."""
from ratchet import *
def split(s,cap):
    return change(s, '        if(hit(stage,key,p))return;', '''        int hq=key/N;
        if(normal(hq)&&p.pad[1]>235){
            constexpr int limit='''+str(cap)+''';
            if(max({p.l,p.sl,p.sl2,p.sl3,p.sl4})>limit){
                A cold=p;
                cold.pad[1]=235;
                add(key,cold);
                for(auto u:{&p.l,&p.sl,&p.sl2,&p.sl3,&p.sl4})*u=min(limit,int(*u));
            }
        }
        if(hit(stage,key,p))return;''')
def precision(n,rule='grid',cap=325):
    s,t,v=rat('wide',n,rule)if rule!='none'else setup('wide',n)
    return split(s,cap),t,v
if __name__=='__main__':
    p=fire('split','wide',102,'static-wide-fp-104','--write'in sys.argv,precision(102))
    for r in p['rows']:
        if r[0]%5==0 or r[0]in r[1:6]:print(r[0],r[6:11],r[16:])
~~~~~~

<a id="src-fulcrum-py"></a>
## fulcrum.py

[回到本节](README.md)

~~~~~~python
"""Counterfactuals and final moving calendar. Static prefixes come from shutter."""
from shutter import *
def boost(arm,day):
    a=g.cert('spout')['motors']['64']
    return min(130,max(a['speed'][:1+min(30,max(0,day-arm-7))]))
def charged(s):
    def ch(a,b,n=1):
        nonlocal s
        s=change(s,a,b,n)
    ch('constexpr int W=','static int power=0;\nconstexpr int W=')
    ch('int ix=79+p.clk-1+12*marker+96*int(p.pad[1]);','''require(p.pad[1]<=290&&p.pad[3]<=16&&p.pad[4]<=130,"witness budget");
            int bin=(p.pad[1]>120)+(p.pad[1]>185)+(p.pad[1]>235);
            int ix=79+p.clk-1+12*marker+96*bin;''')
    ch('if(normal(q))gain=array<int,4>{2001,3084,3930,4850}[p.pad[1]];',
        'if(normal(q))gain=(1000*p.pad[1]+59)/60+1;')
    ch('p.clk=min(12,int(p.clk));p.cred=p.down=1000;',
       'p.clk=min(12,int(p.clk));p.cred=max(500,int(p.cred));p.down=1000;')
    ch('b.pad[1]=max(1,int(b.pad[1]));','b.pad[1]=185;b.pad[3]=16;')
    ch('if(x>=312)v.pad[2]=12;', '''if(x>=312){v.pad[2]=12;v.pad[4]=power;}
        int lift=x>=312?power:(p.pad[2]?int(p.pad[4]):0);
        if(!v.pad[2])v.pad[4]=0;''')
    ch('if(p.pad[2]||x>=312)v.pad[1]=max(1,int(v.pad[1]));','''if(v.pad[3])--v.pad[3];
        v.pad[1]=max({120,45+lift,int(p.pad[1])-(p.pad[3]?0:14)});''')
    ch('z.pad[1]=(x>=312||p.pad[2])?3:1;', 'z.pad[1]=160+lift;z.pad[3]=16;')
    ch('z.pad[1]=(x>=312||p.pad[2])?2:0;', 'z.pad[1]=105+lift;z.pad[3]=13;')
    return s
def paid(driver):
    driver=change(driver,'z.pad[2]=12;z.pad[1]=1;', 'z.pad[2]=12;z.pad[1]=185;z.pad[3]=16;z.pad[4]=power;')
    driver=change(driver,'v.pad[2]=12;v.pad[1]=1;', 'v.pad[2]=12;v.pad[1]=185;v.pad[3]=16;v.pad[4]=power;')
    driver=change(driver,'>>o.sky)', '>>o.sky>>power)')
    driver=change(driver,'p.pad[1]>=2)', 'p.pad[1]>185)')
    driver=change(driver,'p.pad[1]>=3)', 'p.pad[1]>235)')
    return driver
def prune(driver,n):
    driver=change(driver,'if(stage)return false;', '''if(stage)return false;
        if(x>=3453&&d>'''+str(n-11)+''')return true;''')
    return driver
def hot(p,k,n):
    src=refresh(charged(maker('fpn')))
    driver=switch(paid(inject('fpn')),k,True)
    if 'z'in p:driver=prune(driver,n)
    base=g.corridor()
    grd=paint(base,True,False,True)+paint(base,True,False,False)
    return src,grd,driver
def motion(arm,n):
    return [[d,t+13,205,sky//1000,boost(arm,d)] for d,t,s,h,sky in g.ledger(arm+8,n)]
def fire(p,k,n,path,write=False,recipe=None,prefix='warm'):
    with tempfile.TemporaryDirectory(dir=Z)as f:
        d=Path(f);t=time.monotonic()
        b,r,src=g.build(d,*(recipe or hot(p,k,n)))
        q=Z/(path+'.bin')
        cold=g.read(q.with_suffix('.json'))
        need(cold['payload']==sh(q)and cold['k']==k and cold['n']>=n-1,'feed')
        arm=cold['rows'][-1][1]
        a=motion(arm,n);cal=d/'cal'
        cal.write_bytes(('\n'.join(' '.join(map(str,u))for u in a)+'\n').encode())
        try:v=wsl(b,r,cal,'32',q,timeout=545)
        except subprocess.CalledProcessError as exc:
            dest=Z/('fail-warm-'+str(time.time_ns())+'.txt')
            dest.write_text(str(exc.stdout)+'\n'+str(exc.stderr),encoding='utf8')
            print(exc.stdout[-280:],exc.stderr[:250]);raise
        rows=[list(map(int,z.split()))for z in v.splitlines()]
        print('hot',p,k,round(time.monotonic()-t),rows[-1],flush=True)
        data=dict(p=p,k=k,n=n,src=src,feed=path,arm=arm,payload=sh(q),days=a,rows=rows)
        store(Z/f'{prefix}-{k}-{p}-{n}.json',data,write)
        return data
if __name__=='__main__':
    for x in sys.argv[1:]:
        if x.startswith('--'):continue
        k,p,n,path=x.split(':')
        v=fire(p,k,int(n),path,'--write'in sys.argv)
        for u in v['rows']:
            if u[0]%4==0 or u[0]in u[1:6]:print(u[0],u[6:11],u[16:24])
~~~~~~

<a id="src-lawful-py"></a>
## lawful.py

[回到本节](README.md)

~~~~~~python
from march11 import *
def logic(x,write=False):
    # Cross-check the actual rounded moving maxima, not an example calendar.
    k=read('Basis.lean').strip()+'\n'
    k+='def days : List Day := '+str([tuple(a)for a in x['layers']])+'\n'
    k+='theorem scheduleCheck : scheduled 0 days = true := by decide\n'
    k+='theorem motion {vs : List Nat} (p : Run 0 days vs) : Safe days vs := horizon p (Nat.le_refl 0) scheduleCheck\n'
    data=[]
    for name,t in [('wide','split'),('respawn','h')]:
        for d,_,_,_,_,_,r,_,_ in x['receipts'][name][t]['sheet']:
            data.append((d,r,x['layers'][d-52][2]))
    k+='def rises : List (Nat × Nat × Nat) := '+str(data)+'\n'
    k+='theorem dailyCheck : (rises.all fun v => decide (52 ≤ v.1 ∧ v.2.1 ≤ v.2.2)) = true := by decide\n'
    names=re.findall(r'^theorem (\w+)',k,re.M)
    k+=''.join('#print axioms '+v+'\n'for v in names)+'end Fulcrum\n'
    f=Z/'Fulcrum.lean'
    if write:f.write_bytes(k.encode())
    need(f.read_bytes()==k.encode(),'Lean data')
    q=subprocess.run([pa.ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-j3','-DwarningAsError=true',f],
        capture_output=True,encoding='utf8',timeout=160)
    ls=q.stdout.strip().splitlines()
    if q.returncode or q.stderr or len(ls)!=len(names):
        print(q.stdout[:980],q.stderr[:280]);raise ValueError('Lean')
    for n,row in zip(names,ls,strict=True):
        need(row.startswith("'Fulcrum."+n+"' ")and 'sorryAx'not in row and 'ofReduceBool'not in row,n)
        if n.endswith('Check'):need('does not depend on any axioms'in row,n)
    return dict(count=len(names),monitored=len(data),report=ls)
if __name__=='__main__':
    z=logic(inspect_all(),'--write'in sys.argv)
    print(z['count'],z['monitored'])
~~~~~~

<a id="src-lever-py"></a>
## lever.py

[回到本节](README.md)

~~~~~~python
"""New conservative hot-side controller. Keep old generated files unchanged."""
from pathlib import Path
import sys,tempfile,subprocess,json,hashlib,time
Z=Path(__file__).resolve().parent
P=Z.parent
sys.path.insert(0,str(P/'cleft11'))
import glaze11 as g
from glaze11 import need,wsl,sh,change
def read(n):return (Z/n).read_text(encoding='utf8')
def deck(k,v=97):
    a=g.ledger(49,v)
    return [[d,t+13,205,sky//1000]for d,t,s,h,sky in a]
def faces(s):
    # The interior of a missing platform does not supply a sideways impulse.
    s=change(s,'a.threeL|=z.hits(x-3,y,11);','a.threeL|=(x>=z.x+z.w+4&&z.hits(x-3,y,11));')
    s=change(s,'a.left|=z.hits(x-i,y,11);','a.left|=(x>=z.x+z.w+4&&z.hits(x-i,y,11));')
    return s
def maker(profile):
    s=g.pressure11()
    if 'f'in profile:s=faces(s)
    if 'n'in profile:
        # normal rate code: 0 no loft 120, 1 WB/spring/release 185,
        # 2 jump+lift 235, 3 WB+lift 290. Free at injection.
        s=change(s,'Q=296','Q=484')
        s=change(s,'+96*int(p.pad[1]>0);','+96*int(p.pad[1]);')
        s=change(s,'if(normal(q))gain=p.pad[1]?4850:3930;',
           'if(normal(q))gain=array<int,4>{2001,3084,3930,4850}[p.pad[1]];')
        s=change(s,'(x>=312||p.pad[2])?1:0;', '(x>=312||p.pad[2])?3:1;')
        s=change(s,'z.pad[1]=0;plan(x,f,35+charge,z,align);',
            'z.pad[1]=(x>=312||p.pad[2])?2:0;plan(x,f,35+charge,z,align);')
        s=change(s,'b.pad[0]=0;b.hot=22;','b.pad[0]=0;b.pad[1]=max(1,int(b.pad[1]));b.hot=22;')
        s=change(s,'if(x>=312)v.pad[2]=12;', '''if(x>=312)v.pad[2]=12;
        // Releasing Climb with a full vertical lift, or inheriting lift on departure.
        if(p.pad[2]||x>=312)v.pad[1]=max(1,int(v.pad[1]));''')
    return s
def ground(profile):
    v=g.corridor()
    if 'p'in profile:
        _,r,_,_=g.atlas()
        b=[[a['x']-3408,a['y']+2704-3,a['width'],3] for a in r['11']['entities']
           if a['type']=='spikesUp'and 3408<=a['x']<3736]
        y=v.splitlines();y[2]=' '.join(map(str,[len(b)]+[j for a in b for j in a]))
        v='\n'.join(y)+'\n'
    return v
def inject(profile):
    s=g.icing()
    if 'n'in profile:
        for v in ['z','v']:
            s=change(s,v+'.pad[2]=12;',v+'.pad[2]=12;'+v+'.pad[1]=1;')
    s=change(s,'int sky=0,','int a=0,b=0,c=0,e=0,f=0,s=0,k=0,j=0,stop=0,sky=0,')
    s=change(s,'if(h>=2520)front=min(front,x);','''if(h>=2520)front=min(front,x);
        if(x<=3700)a=max(a,int(p.l));
        if(x<=3652)b=max(b,int(p.l));
        if(x<=3571)c=max(c,int(p.l));
        if(x<=3452)e=max(e,int(p.l));
        if(x<=3571&&p.pad[2])f=max(f,int(p.pad[2]));
        if(x<=3452&&p.pad[2])s=max(s,int(p.pad[2]));
        if(x<=3452&&p.pad[1]>=2)k=max(k,h);
        if(x<=3452&&p.pad[1]>=3)j=max(j,h);''')
    s=change(s,'o.d=n;g.advance();','''o.a=o.b=o.c=o.e=o.f=o.s=o.k=o.j=0;
        o.d=n;g.advance();''')
    s=change(s,'<<hiLaunch<<endl;',"<<hiLaunch<<' '<<o.a<<' '<<o.b<<' '<<o.c<<' '<<o.e<<' '<<o.f<<' '<<o.s<<' '<<o.k<<' '<<o.j<<endl;")
    return s
def run(profile,k,n,write=False,base=None,prefix='probe'):
    with tempfile.TemporaryDirectory(dir=Z)as tmp:
        d=Path(tmp);t=time.monotonic()
        code,land,driver=base or (maker(profile),ground(profile),inject(profile))
        b,r,s=g.build(d,code,land,driver)
        m=deck(k,n);f=d/'seeds'
        f.write_bytes(('\n'.join(' '.join(map(str,x))for x in m)+'\n').encode())
        j=g.D/('seats-'+k+'.bin')
        try:raw=wsl(b,r,f,'32',j,timeout=520)
        except subprocess.CalledProcessError as ex:
            (Z/('first-'+str(time.time_ns())+'.txt')).write_text(str(ex.stdout)+'\n'+str(ex.stderr),encoding='utf8')
            print(ex.stdout[-370:],ex.stderr[:480]);raise
        rows=[list(map(int,l.split())) for l in raw.splitlines()]
        h=dict(src=s,profile=profile,k=k,n=n,payload=sh(j),calendar=m,rows=rows)
        print(k,profile,int(time.monotonic()-t),rows[-1],flush=True)
        dest=Z/(prefix+'-'+k+'-'+profile+'-'+str(n)+'.json')
        if write:g.record(dest,h,True)
        elif dest.exists():g.record(dest,h,False)
        return h
if __name__=='__main__':
    for pr in sys.argv[1:]:
        if pr.startswith('--'):continue
        k,p,n=pr.split(':')
        h=run(p,k,int(n),'--write'in sys.argv)
        for v in h['rows']:
            if v[0]%4==0 or v[0] in v[1:6]:print(v[0],v[6:11],v[16:])
~~~~~~

<a id="src-march11-py"></a>
## march11.py

[回到本节](README.md)

~~~~~~python
"""Independent decoding, phase and receipt checks."""
from account11 import *
import copy
sizes={'wide':104,'respawn':86}
days={'wide':102,'respawn':83}
cases={'wide':('split','grid','h','z'),'respawn':('h',)}
times={'wide':[44,26,70,87,103,0],'respawn':[44,25,69,0,0,0]}
passages={'wide':{'split':[76,87,102,0,63],'grid':[76,87,101,0,63],
        'h':[76,86,99,0,63],'z':[71,80,94,0,63]},'respawn':{'h':[0,0,0,0,63]}}
def runway(k):return 'static-%s-fp-%d'%(k,sizes[k])
def runway2(k,t):return 'warm-%s-%s-%d'%(k,t,days[k])
def headers(files):return [g.sha(x)for x in files]
def program(k,t):
    n=days[k]
    if t=='split':return precision(n)
    if t=='grid':return rat(k,n)
    if t=='h':return setup(k,n)
    if t=='z':return hot('z',k,n)
    raise ValueError('unknown')
def order(rows,start,stop,events,size):
    need([u[0]for u in rows]==list(range(start,stop+1)) and
          all(len(r)==size and min(r)>=0 and all(type(x)==int for x in r)for r in rows),'days')
    for j,day in enumerate(events,1):
        need(all(row[j]==(day if row[0]>=day else 0)for row in rows),'event '+str(j))
def invoice(k,a,b):
    n=sizes[k];v=a['rows']
    need(a['src']==headers(cold('fp',k,n))and a['k']==k and a['n']==n,'static source')
    order(v,1,n,times[k],29)
    need(all(min(r[13:16])>0 and r[10]>=2401 and r[27]<=2666 for r in v),'static boundary')
    for j in [7,11,12,14,15]+list(range(16,28)):
        need([r[j]for r in v]==sorted(r[j]for r in v),'account')
    need(len(b)==a['size']==4*n+14*sum(r[-1]for r in v),'length')
    par=cert('cleft11')['phases'][0]
    header=struct.Struct('<I')
    pos=0;count=0;log={}
    for row in v:
        t=row[0];prev=-1
        length,=header.unpack_from(b,pos);pos+=4
        need(length==row[-1]and(not length or t>=44),'header')
        ceil=2573+par[max(0,min(30,t+1-51))]
        top=0;mx=0;keep=0
        for key,l,sl,c,w,attack in struct.iter_unpack('<I5H',memoryview(b)[pos:pos+14*length]):
            cell,tail=divmod(key,240)
            x,h=divmod(cell,160);q,leg=divmod(tail,3)
            if not(prev<key and x<29 and h<=159 and (1<=q<=34 or 59<=q<=78)and
                  (not leg or 25<=q<=34)and max(l,sl)>205 and 1<=c<=12 and w<=5 and attack<=18):
                raise ValueError('code')
            if not (l<=row[16+x//6]and sl<=row[21+x//6]and h+2507<=row[27]):raise ValueError('allowance')
            prev=key;top=max(top,h+2507);mx=max(mx,l,sl);keep+=h+2507<=ceil
        pos+=length*14;count+=length
        log[t+1]=[t,length,ceil,keep,top,mx]
    need(pos==len(b) and a['payload']==hashlib.sha256(b).hexdigest(),'signature')
    need(count=={'wide':1930664,'respawn':979453}[k],'population')
    return dict(raw=count,digest=a['payload'],last=v[-1],events=times[k]),log
def calendar(phase,n):
    prev=0;table=[];terms=[]
    for d in range(52,n+1):
        i=min(30,d-51);u=phase[0][i]
        up=4001 if i<=8 else 5000
        paid=2561000 if i==1 else (2565+u)*1000
        prev=max(paid,prev)+up
        lift=min(130,max(phase[2][:i+1]))
        table.append([d,2573+u,205,prev//1000,lift])
        terms.append([paid,up,prev])
    return table,terms
def account(k,t,a,b,log,table,F):
    n=days[k];r=a['rows'];tick=passages[k][t]
    need(a['feed']==runway(k)and a['src']==headers(program(k,t))and a['payload']==b['payload'],'warm source')
    need(a['n']==n and a['arm']==44 and a['k']==k and a['p']==t and a['days']==table[:n-51],'phase')
    order(r,52,tick[2]or n,tick,24)
    hi=lo=notused=0;rows=[]
    for j,x in enumerate(r):
        d=x[0];_,upper,free,bound,power=table[j]
        need(x[9]<=x[8]<=bound and max(x[22:24])<=x[8]and x[4]==0,'y bound')
        need(x[20]<=12 and x[21]<=12,'age')
        prev,total,cut,accepted,peak,mx=log[d]
        need(prev+1==d and cut==upper and free==205,'timing')
        # Recount free small-body slots including the compulsory part of the moving solid.
        u=upper-2573
        slots=sum(1 for X in range(3720,3749) for h in range(2507,upper+1)
               if not (g.box(X-4,-h-6,8,6)&F)
               and not (t!='z' and u<32 and X>3732 and X<3756 and h<2560 and h+6>2528+u))
        hi+=accepted;lo+=slots*74;notused+=total-accepted
        need(x[15]==hi and x[11]==lo,'two manifests')
        need(x[13]>0 and x[14]>0 and (j==0 or x[13]>=r[j-1][13] and x[14]>=r[j-1][14]),'front')
        rows.append([d,peak,mx,total,accepted,slots,x[8]*1000,1000*bound,power])
    need(len(rows)==r[-1][0]-51,'sweep count')
    return dict(first=r[0],last=r[-1],moving=hi,free=lo,excluded=notused,sheet=rows,
                price=tick[2]or n+1)
def inspect_all():
    ph=phases();_,R,_,F=g.atlas()
    table,layers=calendar(ph,102)
    res={};negative={}
    def fails(label,msg,fn):
        try:fn()
        except ValueError as e:
            need(str(e)==msg,'wrong failure for '+label)
            negative[label]=msg;return
        raise ValueError('unexpected success '+label)
    for k in ['wide','respawn']:
        a=g.read(Z/(runway(k)+'.json'))
        b=(Z/(runway(k)+'.bin')).read_bytes()
        src,log=invoice(k,a,b)
        c=copy.deepcopy(a);c['rows'][41][1]=41
        fails('early-'+k,'event 1',lambda:invoice(k,c,b))
        fails('short-'+k,'length',lambda:invoice(k,a,b[:-1]))
        res[k]={'static':src}
        for t in cases[k]:
            z=g.read(Z/(runway2(k,t)+'.json'))
            item=account(k,t,z,a,log,table,F)
            res[k][t]=item
            def changed(loc,i):
                y=copy.deepcopy(z);y[loc][0][i]-=1
                return account(k,t,y,a,log,table,F)
            fails(k+t+' dates','phase',lambda:changed('days',4))
            fails(k+t+' free','two manifests',lambda:changed('rows',11))
            fails(k+t+' high','two manifests',lambda:changed('rows',15))
    return dict(phases=ph,calendar=table,layers=layers,receipts=res,rejected=negative)
def total(z):
    base=cert('elbow6')['bill']
    need([base[k]for k in ['first9','through11','after12','detour','east','after9','upper','prices11']]==
        [1371,[344,346],193,350,[710,744,748],[710,791],2887,[86,99]],'from elbow')
    need(cert('sluice12')['seams']==[113,129,116,156]and cert('sluice12')['other']==197,'post')
    need(cert('lock12')['back']['body']==31 and cert('cleft11')['graph']['cassette']==558,'alternatives')
    n=z['receipts'];r=n['respawn']
    reset=26+min(r['static']['last'][5] or sizes['respawn']+1,r['h']['price'])
    wide=n['wide']
    gate=wide['static']['last'][5]
    def tax(plain,moving,restart):
        direct=min(plain,moving,restart)+40+193
        via=min(direct,86+31+40+193)
        E=[min(base['through11'])+via+47,344+400,166+582]
        W=[121+min(174+via+47,174+400,521),135+148+345]
        need(min(W)==628,'west back')
        return [direct,E,W,1371+min(min(E),163+min(W))]
    stages=[tax(*a)[-1]for a in [(97,86,99),(97,102,99),(103,102,99)]+
            [(gate,wide[t]['price'],reset)for t in ['z','h','grid','split']]+[(gate,130,reset),(130,130,reset),(130,130,130)]]
    need(stages==[2081,2092,2094,2089,2094,2096,2097,2098,2105,2112],'impact')
    price=min(gate,wide['split']['price'])
    direct,E,W,low=tax(gate,price,reset)
    fees=dict(base,ordinary=direct,prices11=[price,reset],after9=[min(E),791],east=E,westWays=W,lower=low,
              ms=17*low,gap=2887-low)
    need([price,reset,direct,E,low,fees['ms'],fees['gap'],fees['west']]==
          [102,110,335,[726,744,748],2097,35649,790,2162],'end')
    vel=pa.old.security(fees)
    f=pa.ROOT/'fork1/race_resume/result.json'
    u=g.read(f)
    need(sh(f)==vel['official'] and u['valid']and u['completed']and u['recorded_from_start'] and
         [u[k]for k in ('slot','map','side','paid_game_ticks','native_ticks_100ns')]==
          [14,'Celeste/1-ForsakenCity','A',2887,2887*170000],'upper')
    return dict(bill=fees,security=vel,ablation=stages)
if __name__=='__main__':
    d=inspect_all()
    print(len(d['rejected']),total(d)['bill'])
~~~~~~

<a id="src-probe44-py"></a>
## probe44.py

[回到本节](README.md)

~~~~~~python
"""Paired diagnostic, not another input claim. Toggle only lethal contact."""
from shutter import *
def test(p,write=False):
    k='wide';n=48
    recipe=cold('fp',k,n)
    v=recipe[1].splitlines()
    if p=='off':
        for j in (2,54):v[j]='0'
    elif p=='zip':
        for j in (2,54):v[j]='1 328 141 16 3'
    elif p=='stationary':
        for j in (2,54):
            q=list(map(int,v[j].split()))
            items=[r for r in zip(*[iter(q[1:])]*4)if r[0]!=328]
            v[j]=' '.join(map(str,[len(items)]+[x for r in items for x in r]))
    elif p!='all':raise ValueError(p)
    ds=(recipe[0],'\n'.join(v)+'\n',recipe[2])
    with tempfile.TemporaryDirectory(dir=Z) as f:
        d=Path(f);binary,grid,src=g.build(d,*ds)
        q=d/'records'
        out=wsl(binary,grid,str(n),k,q,timeout=160)
        r=[list(map(int,x.split()))for x in out.splitlines()]
        j=next(x for x in r if x[1])
        print(p,j[0],j[7],j[16:21],flush=True)
        save=dict(src=src,rows=r,tape=sh(q))
        store(Z/f'pilot-{p}.json',save,write)
        return j[0]
if __name__=='__main__':
    print([test(p,'--write'in sys.argv)for p in ['off','zip','stationary','all']])
~~~~~~

<a id="src-ratchet-py"></a>
## ratchet.py

[回到本节](README.md)

~~~~~~python
"""Disallow same-wall refunds immediately compounded with a left corner jump."""
from band import *
def law(s,rule):
    # At x == 4 mod 8 the *left edge* is aligned. Any left wall test
    # must therefore see something at -1 as well as at -3/-5.
    cond='x==292' if rule=='plate' else '(x&7)==4'
    ins='z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));'
    return change(s,ins,ins+'''
            if('''+cond+'''&&!grace&&!align&&p.sl>p.l){
                int u=max({fixed,int(v.l)-base,int(p.l)+49-base});
                z.l=min(int(z.l),cap(u));
            }''')
def rat(k,n,rule='grid'):
    s,t,v=setup(k,n)
    return law(s,rule),t,v
if __name__=='__main__':
    for x in sys.argv[1:]:
        if x.startswith('--'):continue
        k,p,n,path=x.split(':')
        v=fire(p,k,int(n),path,'--write'in sys.argv,rat(k,int(n),p))
        for r in v['rows']:
            if r[0]%4==0 or r[0]in r[1:6]:print(r[0],r[6:11],r[16:])
~~~~~~

<a id="src-respawn-h-cpp"></a>
## respawn-h.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Meter {
    int a=0,b=0,c=0,e=0,f=0,s=0,k=0,j=0,stop=0,sky=0,d=0,end=0,lid=0,ridge=0,west=0,gate=0,low=0,step=0;
    int front=4000,summit=4000,high=0,apex=0,speed=0;
    long long load=0;
    bool test=false;
    void note(int& x){if(!x)x=d;}
    bool charge(int x,int h,int stage,A p){
        if(!d||test)return false;
        if(x<3428||x>3748)note(lid);
        if(x<=3571&&h>=2616)note(ridge);
        if(x<=3452&&h>=2600)note(west);
        if(!stage&&h>sky)return true;
        if(h>=2674){note(gate);return true;}
        if(stage)return false;
        if(x>=3453&&d>72)return true;
        if(h>=2520)front=min(front,x);
        if(x<=3700)a=max(a,int(p.l));
        if(x<=3652)b=max(b,int(p.l));
        if(x<=3571)c=max(c,int(p.l));
        if(x<=3452)e=max(e,int(p.l));
        if(x<=3571&&p.pad[2])f=max(f,int(p.pad[2]));
        if(x<=3452&&p.pad[2])s=max(s,int(p.pad[2]));
        if(x<=3452&&p.pad[1]>185)k=max(k,h);
        if(x<=3452&&p.pad[1]>235)j=max(j,h);
        if(x<=3452)apex=max(apex,h);
        if(h>=2616)summit=min(summit,x);
        high=max(high,h);
        speed=max(speed,int(p.l));
        if(h<2507&&d>0)note(low);
        return false;
    }
}o;
static bool margin(int,int){return false;}
static bool hit(int stage,int k,A p){
    return o.charge(k%W+3408,2704-k/W%Y,stage,p);
}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.lid);}
static void offer(Game& g,int x,int h,int v){
    int i=x-3408,f=2704-h;
    if(g.at(i,f).inside)return;
    for(int q=1;q<=78;q++){
        if(35<=q&&q<=58)continue;
        A z{};
        z.r=INF;z.l=v;z.pad[2]=12;z.pad[1]=185;z.pad[3]=16;z.pad[4]=power;z.grace=5;z.attack=18;z.saveL(v);z.saveR(INF);
        z.rx=z.lx=z.cred=z.down=1000;
        z.clk=q==1?12:17+age(q);
        if(q==1)z.fall=240;
        auto put=[&](){g.start.add(adr(i,f,q),z);o.load++;};
        put();
        if(flat(q)){
            z.leg=1;z.fall=170;put();z.leg=2;z.fall=240;put();
        }
    }
}
int hiLaunch=0;
static int issue(Game& g,ifstream& stream,bool apply,int ceiling){
    int count=0;stream.read((char*)&count,4);
    require(bool(stream)&&count>=0&&count<1000000,"packet size");
    for(int j=0;j<count;j++){
        int key;stream.read((char*)&key,4);
        uint16_t a[5];stream.read((char*)a,10);
        require(bool(stream),"row");
        if(!apply)continue;
        int u=key/3/80,x=u/160+3720,y=u%160+2507,q=key/3%80,leg=key%3;
        if(y>ceiling)continue;
        int i=x-3408,f=2704-y;
        require(x<=3748&&y<=2666&&!g.at(i,f).inside&&q>=1&&q<=78,"column");
        A v{};v.r=INF;v.l=a[0];
        v.saveL(a[1]);v.saveR(INF);
        v.clk=q==1?a[2]:17+age(q);
        v.grace=a[3];v.attack=a[4];v.leg=leg;
        if(leg)v.fall=leg==1?170:240;
        v.rx=v.lx=v.cred=v.down=1000;v.pad[2]=12;v.pad[1]=185;v.pad[3]=16;v.pad[4]=power;
        g.start.add(adr(i,f,q),v);++hiLaunch;
    }
    return count;
}
int main(int argc,char**argv){
    require(argc==5,"map dates mode [probe]");
    ifstream s(argv[1]);Map m,nextMap;m.read(s);nextMap.read(s);
    auto p=make_unique<Game>(m,126,atoi(argv[3]));auto&g=*p;
    ifstream slips(argv[4],ios::binary);
    int at=0;
    g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.swept.exact=g.prepared.exact=true;
    ifstream a(argv[2]);int n,h,v;
    while(a>>n>>h>>v>>o.sky>>power){
        o.d=0;
        int hmax=h-2573;
        require(hmax>=0&&hmax<=64,"stroke");
        g.m=n<70?m:nextMap;
        g.m.rise=hmax;
        require(g.m.crumble.size()==(n<70?65:66),"domain");
        g.m.crumble.erase(g.m.crumble.end()-65,g.m.crumble.end());
        for(int shift=0;shift<=hmax;shift++)g.m.crumble.push_back(Box{328,144-shift,16,32});
        g.layout();
        while(at<n-1){
            at++;
            issue(g,slips,at==n-1,h);
        }
        if(v>0)for(int x=3720;x<=3748;x++)for(int y=2507;y<=h;y++)offer(g,x,y,v);
        o.a=o.b=o.c=o.e=o.f=o.s=o.k=o.j=0;
        o.d=n;g.advance();
        cout<<n<<' '<<o.ridge<<' '<<o.west<<' '<<o.gate<<' '<<o.lid<<' '<<o.low<<' '<<o.front<<' '<<o.summit<<' '
            <<o.high<<' '<<o.apex<<' '<<o.speed<<' '<<o.load<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<' '<<hiLaunch<<' '<<o.a<<' '<<o.b<<' '<<o.c<<' '<<o.e<<' '<<o.f<<' '<<o.s<<' '<<o.k<<' '<<o.j<<endl;
        if(o.gate)break;
    }
}
~~~~~~

<a id="src-respawn-h-inc"></a>
## respawn-h.inc

[回到本节](README.md)

~~~~~~cpp
// Baton: permissive time-indexed controller, based on Stride.
// Every price is independent of witness inputs. The old branch that
// dropped a live varJumpSpeed on F0 is available as a negative control.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
#include <smmintrin.h>
using namespace std;

static void require(bool yes,const char* why){if(!yes){cerr<<why<<endl;exit(3);}}
static int power=0;
constexpr int W=360, Y=328, LO=4, HI=356, N=Y*W, Q=484, INF=32767;
// q=0,1 normal incl Climb without/with stock; q=2 F0; q=3..12 U; q=13..22 diagonally up.
// 23/24 hot WB or spring; 25..34 other dashes. 35..48: launch/recent
// jump up to age 6; 49..56: launch/recent hyper up to age 3.
bool up(int q){return q>=3&&q<=12;}
bool diag(int q){return q>=13&&q<=22;}
bool flat(int q){return q>=25&&q<=34;}
bool hot(int q){return q==23||q==24||q==51||q==52;}
bool stuck(int q){return q>=59;}
bool normal(int q){return q<2||hot(q)||(q>=35&&q<59);}
bool locked(int q){return (q>=35&&q<59)||hot(q);}
bool stock(int q){return q==1||q==24||(q>=35&&q<59&&q%2==0);}
int rate(int q){return q>=49||hot(q)?7:q>=35?7-(q-35)/2:0;}
int tier(int k,bool full){return k==0?int(full):35+2*(7-k)+int(full);}
int age(int q){return stuck(q)?1+(q-59)%10:q==2?0:q>=25?q-24:(q-3)%10+1;}
int adr(int x,int f,int q=0){return (q*Y+f)*W+x;}
int cap(int u){return u>2400?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>2400?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    uint16_t fall,down,leg,pad[5];
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?sr2:0;sr2=right?sr3:0;sr3=right?sr4:0;sr4=0;
        sl=left?sl2:0;sl2=left?sl3:0;sl3=left?sl4:0;sl4=0;
    }
    // clk=1+min(11,age), plus 16 if a phase still in Dash has charge.
    bool grow(A t){
        struct Pair{__m128i x,y,z;};
        const auto a=bit_cast<Pair>(*this),b=bit_cast<Pair>(t);
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),176);
        auto e=_mm_max_epu16(a.y,b.y);
        auto f=_mm_max_epu16(a.z,b.z);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        change=_mm_or_si128(change,_mm_xor_si128(a.z,f));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e,f});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==48 && offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11);
A combine(A a,A b){a.grow(b);return a;}
static bool hit(int,int,A);
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static void bump(int f);
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j>=79&&(j<145||j>=165))return 1;if(j<79)return j;if(j>=165)return (j-165)%2;if(j>=145)return 25+(j-145)%10;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
struct Table{
    int stage=0;
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        if(hit(stage,key,p))return;
        arc++;
        int k=key/N;require(k<53||k>=59,"reserved tier");
        if(flat(k)){
            require(p.leg<=2,"leg");
            if(p.leg)key=key%N+N*(145+(p.leg-1)*10+k-25);
        }else p.leg=0;
        if(normal(k)){
            p.clk=min(12,int(p.clk));p.fall=240;
            int marker=p.pad[0]?1+p.pad[0]:int(p.grace>0);
            require(p.pad[1]<=290&&p.pad[3]<=16&&p.pad[4]<=130,"witness budget");
            int bin=(p.pad[1]>120)+(p.pad[1]>185)+(p.pad[1]>235);
            int ix=79+p.clk-1+12*marker+96*bin;
            if(ix>=145)ix+=20;
            require(ix<Q&&p.pad[0]<=6&&p.clk>=1,"jump lock");
            key=key%N+N*ix;
        }
        auto &u=m[key];
        bool unseen=testing&&!u.clk;
        if(u.grow(p)){
            if(unseen)touched.push_back(key);
            revised++;
            if(!queued[key]){queued[key]=1;list.push_back(key);}
        }
    }
    void clear_test(){
        for(int k:touched){m[k]={};queued[k]=0;}
        touched.clear();list.clear();
    }
    void all(){
        list.clear();
        for(int i=0;i<int(m.size());++i)if(m[i].clk){
            list.push_back(i);queued[i]=1;
        }
    }
    template<class F> void drain(F op){
        for(int i:list){
            queued[i]=0;
            int x=i%W,f=(i/W)%Y,q=unpack(i/N);
            op(x,f,q,m[i]); if(exact)m[i]={};
        }
        list.clear();
    }
};
struct Box{int x,y,w,h;
    bool hits(int X,int F,int k) const{return x<X+4&&X-4<x+w&&y<F&&F-k<y+h;}
};
struct Map{
    int rise=64;
    int room,bx,by,left,right,foot,sx,sy,gx,gy;
    vector<Box> plates,spikes,springs,crumble;
    array<string,47> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==51,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
        if(rise<32&&x>324&&x<348&&f>144&&f-h<176-rise)return true;
        for(int y=(f-h+24)/8;y<=(f-1+24)/8;y++)
            for(int i=(x-4+24)/8;i<=(x+3+24)/8;i++)if(tiles[y][i]=='1')return true;
        return false;
    }
    bool plate(int x,int f,int h)const{
        for(auto &b:plates)if(b.hits(x,f,h))return true;
        return false;
    }
    bool onPlate(int x,int f)const{
        for(auto &b:plates)if(b.y==f&&b.hits(x,f+1,6))return true;
        return false;
    }
    bool bot(int x,int f)const{return rock(x,f+1,6)||onPlate(x,f);}
    bool spike(int x,int f)const{
        for(auto &b:spikes)if(b.hits(x,f,6))return true;
        return false;
    }
};
struct Cell{
    int xl=0,xr=0;
    bool barb=false;bool threeR=false,threeL=false,edge=false,inside=false,stand=false,ground=false,charge=false,
         wall=false,right=false,left=false,blockedR=false,blockedL=false,mayR=false,mayL=false,
         slip=false,optional=false,spring=false,snap=false,drift=false;
    int bar=0; bool lip=false,near=false;
    unsigned corner=0;
};
struct Game{
    Map m;
    vector<Cell> cells;
    Table start,prepared,swept;
    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){layout();}
    void layout(){
        cells.assign(N,Cell{});
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=a.ground;
            for(auto b:m.spikes)if(y==b.y+3&&b.hits(x,y,6)&&!(mode&512))a.barb=true;
            a.blockedR=m.rock(x+1,y,6);
            a.blockedL=m.rock(x-1,y,6);
            a.mayR=(!a.stand&&m.rock(x+1,y,11))||a.blockedR;
            a.mayL=(!a.stand&&m.rock(x-1,y,11))||a.blockedL;
            a.xl=a.blockedL||x==LO?x:at(x-1,y).xl;
            for(int s:{y-1,y})if(m.bot(x,s)||m.rock(x,s,11)){
                    for(int i=-4;i<=4;i++)if(!m.bot(x+i,s))a.slip=true;
                }
                // Corrections that finish here vertically can originate
            // in contact with a ceiling at this very height.
            for(int i=1;i<=5;i++){
                a.left|=m.rock(x-i,y,a.stand?6:11);
                a.right|=m.rock(x+i,y,a.stand?6:11);
            }
            a.wall=a.left||a.right;
            a.threeR=m.rock(x+3,y,a.stand?6:11);
            a.threeL=m.rock(x-3,y,a.stand?6:11);
            for(int h:{6,11})if(m.rock(x,y,h)&&!m.rock(x,y+1,h)){
                for(int d:{-1,1})for(int j=1;j<=5;j++)if(!m.rock(x+d*j,y,h)){
                    a.corner|=1u<<(d*j+5);break;
                }
            }
            for(int i=0;i<4;i++)a.snap|=m.bot(x,y+i);
            a.drift=m.plate(x,y,11);
            for(auto &z:m.plates)if(z.hits(x,y,11)&&y<=z.y+6)a.bar=max(a.bar,y-z.y);
            for(auto &z:m.springs)if(z.hits(x,y,11))a.spring=true;
            for(auto &z:m.crumble){
                a.threeR|=z.hits(x+3,y,11);
                a.threeL|=(x>=z.x+z.w+4&&z.hits(x-3,y,11));
                for(int i=1;i<=5;i++){
                    a.left|=(x>=z.x+z.w+4&&z.hits(x-i,y,11));
                    a.right|=z.hits(x+i,y,11);
                }
                a.wall=a.left||a.right;
                if(z.hits(x,y-1,11))a.optional=true;
                if(x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y-5&&y<=z.y+z.h+15)a.lip=true;
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
                if(y<=z.y&&y>=z.y-3&&z.hits(x,z.y+1,6))a.snap=true;
                if((y==z.y||y==z.y+1)&&z.hits(x,z.y+1,6))a.slip=true;
                for(int h:{6,11}){
                    if(!z.hits(x,y,h)){
                        if(z.hits(x+1,y,h))a.mayR=a.lip=true;
                        if(z.hits(x-1,y,h))a.mayL=a.lip=true;
                    }
                    if(z.hits(x,y,h)&&!z.hits(x,y+1,h))a.corner=2047;
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+19)
                        a.corner=2047;
                }
            }
        }
        for(int y=0;y<Y;y++)for(int x=HI;x>=LO;x--){
            auto &a=at(x,y);
            if(y>3&&y<Y-4)for(int k=-3;k<=3;k++)
                for(int j=max(LO,x-5);j<=min(x+5,HI);j++)
                    if(at(j,y+k).wall)a.near=true;
            a.xr=a.blockedR||x==HI?x:at(x+1,y).xr;
        }
        // Ignore every possible slat/spring band when pricing the
        // remaining vertical distance to the socket. No x cost here.
        for(int f=5;f<Y;f++){
            int d=f-5;
            for(auto &s:m.plates)d-=clamp(f-(s.y-2),0,20);
            for(auto &s:m.springs)d-=clamp(f-(s.y-3),0,22);
            ceiling[f]=max(0,(d*1000-1000+4000)/4001);
        }
    }
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        if(margin(x,f))return;
        if(f>m.sy)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(normal(q)){
            p.clk=min(12,int(p.clk));p.cred=max(500,int(p.cred));p.down=1000;
            p.fall=240;
            if(at(x,z-1).stand||at(x,z).optional)p.pad[0]=0;
        }
        start.add(adr(x,z,q),p);
    }
    void rise(int x,int f,int q,A p){
        submit(x,f,q,p);
        auto &a=at(x,max(0,f));
        if(a.spring){
            A b=p;
            b.r=b.l=0;b.pad[0]=0;b.pad[1]=185;b.pad[3]=16;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2835:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        if(normal(q))gain=(1000*p.pad[1]+59)/60+1;
        int u=gain+p.cred;
        int down=p.down+((q<2||flat(q))?((1000*p.fall+59)/60+2):0);
        if(normal(q))down=p.pad[0]?0:5002;
        int y0=f-u/1000,y1=f+down/1000;
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            v.down=min(1000,down+(f-y)*1000);
            if(a.stand||at(x,max(0,y-1)).stand||a.ground||a.slip||a.corner)v.down=1000;
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
            int riseMin=up(q)?4:diag(q)?2:hot(q)?1:locked(q)&&rate(q)>=5?1:0;
            if(normal(q))riseMin=p.pad[0]>=4?1:0;
            if((riseMin>0||(mode&2097152))&&f-y<riseMin&&!at(x,max(0,y-1)).stand&&!a.optional&&!a.inside)continue;
            if(over){
                A c=v;c.cred=max(500,int(c.cred));
                for(auto b=a.corner;b;b&=b-1)rise(clamp(x+countr_zero(b)-5,LO,HI),y,q,c);
            }
            if(under){v.cred=max(500,int(v.cred));v.rx=v.lx=1000;}
            if(under)for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
            else if(!a.inside)rise(x,y,q,v);
        }
        if((flat(q)&&p.leg==0)||stuck(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
            corrected.down=1000;
            corrected.rx=corrected.lx=1000;
            if(b.mayR)corrected.r=max(p.r,p.sr);
            if(b.mayL)corrected.l=max(p.l,p.sl);
            if(b.lip&&(b.mayR||b.mayL))for(int i=x-1;i<=x+1;i++)for(int j=f-4;j<=f+4;j++)
                rise(clamp(i,LO,HI),j,q,corrected);
            // Horizontal wall correction: dy<=4 instead of normal
            // vertical motion. Failed vertical prealignment permitted.
            for(int d:{-1,1})if(d<0?b.mayL:b.mayR)
                for(int h:{6,11})if(!m.rock(x,f,h)&&m.rock(x+d,f,h))
                    for(int v:{-1,1})for(int i=1;i<=4;i++){
                        int y=f+v*i;
                        if(m.rock(x+d,y,h)||!m.rock(x+d,y-v,h))continue;
                        int k=f;
                        while(k!=y&&!m.rock(x,k+v,h)&&!(v>0&&m.onPlate(x,k)))k+=v;
                        int z=m.rock(x+d,k,h)?x:clamp(x+d,LO,HI);
                        A t=corrected;t.clearWall();rise(z,k,q,t);
                    }
        }
    }
    void sweep(int x,int f,int q,A p){
        auto &o=at(x,f);
        if(q==2||up(q)||(stuck(q)&&q<69)){swept.add(adr(x,f,q),p);return;}
        int l=o.xl,r=o.xr;
        int east=p.rx+reach(p.r),west=p.lx+reach(p.l);
        if(!(mode&1)){l=max(l,x-west/1000);r=min(r,x+east/1000);}
        eastern(x,f,east/1000,r);
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            if(tick>5&&!(mode&8388608)&&e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(tick>5&&!(mode&8388608)&&e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            if(tick>10&&!(mode&131072)){
                if(e<0&&!a.mayL){
                    v.sr=min<int>(205,v.sr);v.sr2=min<int>(205,v.sr2);v.sr3=min<int>(205,v.sr3);v.sr4=0;
                }
                if(e>0&&!a.mayR){
                    v.sl=min<int>(205,v.sl);v.sl2=min<int>(205,v.sl2);v.sl3=min<int>(205,v.sl3);v.sl4=0;
                }
            }
            if(e>=0&&a.mayR){
                v.saveR(p.r);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedR)v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.saveL(p.l);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedL)v.l=p.l;
            }
            swept.add(adr(i,f,q),v);
        }
    }
    void plan(int x,int f,int q,A p,bool air=true){
        auto &a=at(x,f);

        if(a.snap||a.drift||a.stand)p.down=1000;
        auto put=[&](int y,A u){prepared.add(adr(x,y,q),u);};
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
        int before=p.cred;
        if(a.drift)p.cred=air?1000:min(1000,before+667);
        // If MoveVExact(3) hits the first pixel it may zero a positive
        // residue without changing the physical coordinate.
        if(a.ground)p.cred=max(500,int(p.cred));
        put(f,p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
            A v=p;v.cred=1000;put(f+i,v);
        }
        if(a.drift){
            int n=max(1,air?a.bar:0);
            for(int i=1;i<=n;i++){
                if(at(x,f-i).inside)break;
                if(!air&&before+667<1000)break;
                A v=p;v.cred=air?1000:before+667-1000;
                if(at(x,f-i).ground)v.cred=max(500,int(v.cred));
                put(f-i,v);
            }
        }
    }
    void begin(int x,int f,int source,A p){
        int ago=(p.clk&15)-1,t=min(11,ago+1);
        auto &a=at(x,f);
        bool active=!normal(source);
        bool floor=!p.pad[0]&&!a.barb&&a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
        charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.sr);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        v.hot=v.late=0;if(v.pad[0])--v.pad[0];
        if(v.pad[2])--v.pad[2];
        if(x>=312){v.pad[2]=12;v.pad[4]=power;}
        int lift=x>=312?power:(p.pad[2]?int(p.pad[4]):0);
        if(!v.pad[2])v.pad[4]=0;
        // Releasing Climb with a full vertical lift, or inheriting lift on departure.
        if(v.pad[3])--v.pad[3];
        v.pad[1]=max({120,45+lift,int(p.pad[1])-(p.pad[3]?0:14)});
        if(v.lease)v.lease--;
        if(v.late)v.late--;
        if(v.attack)v.attack--;
        v.grace=last;v.clk=t+1;
        v.fall=min(240,int(p.fall)+16);
        if(locked(source)||up(source)||diag(source)||stuck(source)||source==2)v.fall=16;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.pad[0]=0;c.fall=0;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}
            plan(x,f,2,c,false);
        }
        if(source==2){
            auto b=v;b.fall=0;b.clk=2+16*int(charge);
            b.r=max(170,int(v.r));b.l=max(170,int(v.l));
            plan(x,f,13,b);
            // F4: down-diagonal, straight down, horizontal including
            // a possible flattening of the diagonal at take-off.
            b.r=max(205,scale(v.r));b.l=max(205,scale(v.l));
            b.fall=170;b.leg=1;plan(x,f,25,b);
            b.l=b.r=0;b.fall=240;b.leg=2;plan(x,f,25,b);
            b.r=max(240,a.ground?scale(v.r):int(v.r));
            b.l=max(240,a.ground?scale(v.l):int(v.l));
            b.fall=0;b.leg=0;plan(x,f,25,b);
            b.r=b.l=0;b.clearWall();b.attack=17;
            plan(x,f,3,b);
        }else if(active&&age(source)<10){
            A b=v;
            if(flat(source)){b.fall=p.fall;}
            b.clk+=16*int(charge);
            plan(x,f,source+1,b,flat(source)&&!p.leg);
        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                plan(x,f,1,z,false);
            }
        }
        if((p.attack&&a.wall)||(mode&8)){
            A z=c;z.pad[0]=6;z.pad[1]=160+lift;z.pad[3]=16;z.fall=0;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,false);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||(flat(source)&&!p.leg));
        if(canL||canR||launch||align){
            int fixed=(active&&launch?260:205);
            A z=c;z.fall=0;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));
            z.pad[0]=6;z.pad[1]=105+lift;z.pad[3]=13;plan(x,f,35+charge,z,align);
            if(active&&launch){
                z.r=z.l=325;z.pad[0]=0;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.pad[0]=0;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            z.down=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=z.down=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void advance(){
        tick++;
        if(mode&16)start.all();
        start.drain([&](int x,int f,int q,A a){
            begin(x,f,q,a);
            if(x>=324&&f>=80&&f<=191)
                for(int j=1;j<=4;j++)if(!at(x,f-j).inside){
                    A v=a;v.cred=v.down=1000;
                    begin(x,f-j,q,v);
                }
        });
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,24>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la>>a.fall>>a.down>>a.leg){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<316,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                start.add(old,pre);advance();
                auto v=start.m[k];
                if((normal(q)||flat(q))&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&start.m[ix].leg==a.leg&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }
                if((y<=5?!tops[x]:!a.le(v)||v.leg!=a.leg)){
                    cerr<<"sample "<<m.room<<" t="<<t<<" prev "<<old%W<<" "<<old/W%Y<<" "<<old/N<<" now "<<x<<" "<<y<<" "<<q<<" after "<<checks<<endl;
                    print(pre);print(a);print(v);exit(5);
                }
                checks++;
                start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
};
~~~~~~

<a id="src-respawn-hard-cpp"></a>
## respawn-hard.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
int here[5],wall[5],fresh,top; // cumulative west allowance
#include <map>
ofstream payload;
map<int,A> packet;
struct Data {
    int d=0,last=0,arm=0,rock=0,gate=0,ridge=0,cap=0,done=0;
    int height=0,left=4000,summit=4000,peak=0,bottom=4000,sweep=0;
    bool probing=false;
    void note(int& x){if(!x)x=d;}
    bool touch(int x,int g,int stage,int q,A p){
        if(!d||probing)return false;
        if(x<3428||x>3748)note(cap);
        if(g>=2674){note(done);return true;}
        if(x>=3732&&g>=2518&&!stage)note(arm);
        if(x<=3571&&g>=2616)note(ridge);
        if(x<=3452&&g>=2600)note(gate);
        if(g>=2507&&x==3660)note(rock);
        if(stage)return false;
        if(x>=3720&&g>=2507){
            require(x<=3748&&g<=2666,"upper aperture");
            if(max(p.l,p.sl)>205&&d>=44){
                int family=normal(q)?1:q;
                int ix=(((x-3720)*160+(g-2507))*80+family)*3+(flat(q)?p.leg:0);
                packet[ix].grow(p);
            }
            int j=(x-3720)/6;
            here[j]=max(here[j],int(p.l));wall[j]=max(wall[j],int(p.sl));
            int z=(q==2?scale(p.l):max(int(p.l),int(p.sl)));
            fresh=max(fresh,z);top=max(top,g);
        }
        bottom=min(bottom,g);
        if(g>=2520){
            left=min(left,x);
            if(g>=2616)summit=min(summit,x);
        }
        int h=g*1000+max(0,2*int(p.cred)-1000);
        height=max(height,h);
        if(g>=2507&&g<=2519&&x==3660)peak=max(peak,int(p.l));
        if(x<=3571) sweep=max(sweep,int(p.l));
        // No upward lift on the still branch. Include spring + slat.
        return max(2464000,(g+1)*1000)+4001*(last-d)<2507000;
    }
}o;
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.cap);}
static bool hit(int stage,int key,A p){
    return o.touch(3408+key%W,2704-key/W%Y,stage,key/N,p);
}
int main(int argc,char**argv){
    require(argc==5,"map horizon mode [pairs]");
    ifstream in(argv[1]);Map m,nextMap;m.read(in);nextMap.read(in);int n=atoi(argv[2]);
    string k(argv[3]);o.last=n;
    auto e=make_unique<Game>(m,n,32);auto&g=*e;
    g.prepared.stage=1;g.swept.stage=2;
    payload.open(argv[4],ios::binary);
    require(bool(payload),"payload");
    g.start.exact=g.prepared.exact=g.swept.exact=true;
    A v{};v.rx=v.lx=v.cred=v.down=500;v.lease=12;v.clk=1;
    if(k=="respawn"){v.clk=12;g.start.add(adr(312,272,1),v);}
    else{
        require(k=="wide"||k=="wall"||k=="armed","root");
        if(k!="wall")v.attack=18;
        if(k!="armed"){v.saveR(INF);v.saveL(INF);}
        for(int x=300;x<=316;x++)g.start.add(adr(x,283,36),v);
    }
    for(int i=1;i<=n;i++){
        packet.clear();if(i==70){g.m=nextMap;g.layout();}
        o.d=i;g.advance();
        int cnt=packet.size();
        payload.write((char*)&cnt,4);
        for(auto const&[j,v]:packet){
            auto put=[&](int a){uint16_t w=uint16_t(a);payload.write((char*)&w,2);};
            payload.write((char*)&j,4);
            put(v.l);put(v.sl);put(min(12,int(v.clk)));put(v.grace);put(v.attack);
        }
        require(bool(payload),"write");
        cout<<i<<' '<<o.arm<<' '<<o.rock<<' '<<o.ridge<<' '<<o.gate<<' '<<o.done<<' '<<o.cap<<' '
            <<o.height<<' '<<o.left<<' '<<o.summit<<' '<<o.bottom<<' '<<o.peak<<' '<<o.sweep<<' '
            <<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc;
        for(int j:here)cout<<' '<<j;
        for(int j:wall)cout<<' '<<j;
        cout<<' '<<fresh<<' '<<top<<' '<<cnt<<endl;
    }
}
~~~~~~

<a id="src-respawn-hard-inc"></a>
## respawn-hard.inc

[回到本节](README.md)

~~~~~~cpp
// Baton: permissive time-indexed controller, based on Stride.
// Every price is independent of witness inputs. The old branch that
// dropped a live varJumpSpeed on F0 is available as a negative control.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
#include <smmintrin.h>
using namespace std;

static void require(bool yes,const char* why){if(!yes){cerr<<why<<endl;exit(3);}}
constexpr int W=360, Y=328, LO=4, HI=356, N=Y*W, Q=213, INF=32767;
// q=0,1 normal incl Climb without/with stock; q=2 F0; q=3..12 U; q=13..22 diagonally up.
// 23/24 hot WB or spring; 25..34 other dashes. 35..48: launch/recent
// jump up to age 6; 49..56: launch/recent hyper up to age 3.
bool up(int q){return q>=3&&q<=12;}
bool diag(int q){return q>=13&&q<=22;}
bool flat(int q){return q>=25&&q<=34;}
bool hot(int q){return q==23||q==24||q==51||q==52;}
bool stuck(int q){return q>=59;}
bool normal(int q){return q<2||hot(q)||(q>=35&&q<59);}
bool locked(int q){return (q>=35&&q<59)||hot(q);}
bool stock(int q){return q==1||q==24||(q>=35&&q<59&&q%2==0);}
int rate(int q){return q>=49||hot(q)?7:q>=35?7-(q-35)/2:0;}
int tier(int k,bool full){return k==0?int(full):35+2*(7-k)+int(full);}
int age(int q){return stuck(q)?1+(q-59)%10:q==2?0:q>=25?q-24:(q-3)%10+1;}
int adr(int x,int f,int q=0){return (q*Y+f)*W+x;}
int cap(int u){return u>2400?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>2400?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    uint16_t fall,down,leg,pad[5];
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?sr2:0;sr2=right?sr3:0;sr3=right?sr4:0;sr4=0;
        sl=left?sl2:0;sl2=left?sl3:0;sl3=left?sl4:0;sl4=0;
    }
    // clk=1+min(11,age), plus 16 if a phase still in Dash has charge.
    bool grow(A t){
        struct Pair{__m128i x,y,z;};
        const auto a=bit_cast<Pair>(*this),b=bit_cast<Pair>(t);
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),176);
        auto e=_mm_max_epu16(a.y,b.y);
        auto f=_mm_max_epu16(a.z,b.z);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        change=_mm_or_si128(change,_mm_xor_si128(a.z,f));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e,f});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==48 && offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11);
A combine(A a,A b){a.grow(b);return a;}
static bool hit(int,int,A);
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static void bump(int f);
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j<79)return j;if(j>=165)return (j-165)%2;if(j>=145)return 25+(j-145)%10;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
struct Table{
    int stage=0;
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        if(hit(stage,key,p))return;
        arc++;
        int k=key/N;require(k<53||k>=59,"reserved tier");
        if(flat(k)){
            require(p.leg<=2,"leg");
            if(p.leg)key=key%N+N*(145+(p.leg-1)*10+k-25);
        }else p.leg=0;
        if(normal(k)){
            int z=(p.grace>0)+2*int(p.hot>0||p.late>0);
            if(k<2&&p.fall)key=key%N+N*(165+8*((p.fall-1)/40)+2*z+k);
            else if(z)key=key%N+N*(79+22*(z-1)+lane(k));
        }
        auto &u=m[key];
        bool unseen=testing&&!u.clk;
        if(u.grow(p)){
            if(unseen)touched.push_back(key);
            revised++;
            if(!queued[key]){queued[key]=1;list.push_back(key);}
        }
    }
    void clear_test(){
        for(int k:touched){m[k]={};queued[k]=0;}
        touched.clear();list.clear();
    }
    void all(){
        list.clear();
        for(int i=0;i<int(m.size());++i)if(m[i].clk){
            list.push_back(i);queued[i]=1;
        }
    }
    template<class F> void drain(F op){
        for(int i:list){
            queued[i]=0;
            int x=i%W,f=(i/W)%Y,q=unpack(i/N);
            op(x,f,q,m[i]); if(exact)m[i]={};
        }
        list.clear();
    }
};
struct Box{int x,y,w,h;
    bool hits(int X,int F,int k) const{return x<X+4&&X-4<x+w&&y<F&&F-k<y+h;}
};
struct Map{
    int room,bx,by,left,right,foot,sx,sy,gx,gy;
    vector<Box> plates,spikes,springs,crumble;
    array<string,47> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==51,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
        for(int y=(f-h+24)/8;y<=(f-1+24)/8;y++)
            for(int i=(x-4+24)/8;i<=(x+3+24)/8;i++)if(tiles[y][i]=='1')return true;
        return false;
    }
    bool plate(int x,int f,int h)const{
        for(auto &b:plates)if(b.hits(x,f,h))return true;
        return false;
    }
    bool onPlate(int x,int f)const{
        for(auto &b:plates)if(b.y==f&&b.hits(x,f+1,6))return true;
        return false;
    }
    bool bot(int x,int f)const{return rock(x,f+1,6)||onPlate(x,f);}
    bool spike(int x,int f)const{
        for(auto &b:spikes)if(b.hits(x,f,6))return true;
        return false;
    }
};
struct Cell{
    int xl=0,xr=0;
    bool barb=false;bool threeR=false,threeL=false,edge=false,inside=false,stand=false,ground=false,charge=false,
         wall=false,right=false,left=false,blockedR=false,blockedL=false,mayR=false,mayL=false,
         slip=false,optional=false,spring=false,snap=false,drift=false;
    int bar=0; bool lip=false,near=false;
    unsigned corner=0;
};
struct Game{
    Map m;
    vector<Cell> cells;
    Table start,prepared,swept;
    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){layout();}
    void layout(){
        cells.assign(N,Cell{});
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=a.ground;
            for(auto b:m.spikes)if(y==b.y+3&&b.hits(x,y,6)&&!(mode&512))a.barb=true;
            a.blockedR=m.rock(x+1,y,6);
            a.blockedL=m.rock(x-1,y,6);
            a.mayR=(!a.stand&&m.rock(x+1,y,11))||a.blockedR;
            a.mayL=(!a.stand&&m.rock(x-1,y,11))||a.blockedL;
            a.xl=a.blockedL||x==LO?x:at(x-1,y).xl;
            for(int s:{y-1,y})if(m.bot(x,s)||m.rock(x,s,11)){
                    for(int i=-4;i<=4;i++)if(!m.bot(x+i,s))a.slip=true;
                }
                // Corrections that finish here vertically can originate
            // in contact with a ceiling at this very height.
            for(int i=1;i<=5;i++){
                a.left|=m.rock(x-i,y,a.stand?6:11);
                a.right|=m.rock(x+i,y,a.stand?6:11);
            }
            a.wall=a.left||a.right;
            a.threeR=m.rock(x+3,y,a.stand?6:11);
            a.threeL=m.rock(x-3,y,a.stand?6:11);
            for(int h:{6,11})if(m.rock(x,y,h)&&!m.rock(x,y+1,h)){
                for(int d:{-1,1})for(int j=1;j<=5;j++)if(!m.rock(x+d*j,y,h)){
                    a.corner|=1u<<(d*j+5);break;
                }
            }
            for(int i=0;i<4;i++)a.snap|=m.bot(x,y+i);
            a.drift=m.plate(x,y,11);
            for(auto &z:m.plates)if(z.hits(x,y,11)&&y<=z.y+6)a.bar=max(a.bar,y-z.y);
            for(auto &z:m.springs)if(z.hits(x,y,11))a.spring=true;
            for(auto &z:m.crumble){
                a.threeR|=z.hits(x+3,y,11);
                a.threeL|=(x>=z.x+z.w+4&&z.hits(x-3,y,11));
                for(int i=1;i<=5;i++){
                    a.left|=(x>=z.x+z.w+4&&z.hits(x-i,y,11));
                    a.right|=z.hits(x+i,y,11);
                }
                a.wall=a.left||a.right;
                if(z.hits(x,y-1,11))a.optional=true;
                if(x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y-5&&y<=z.y+z.h+15)a.lip=true;
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
                if(y<=z.y&&y>=z.y-3&&z.hits(x,z.y+1,6))a.snap=true;
                if((y==z.y||y==z.y+1)&&z.hits(x,z.y+1,6))a.slip=true;
                for(int h:{6,11}){
                    if(!z.hits(x,y,h)){
                        if(z.hits(x+1,y,h))a.mayR=a.lip=true;
                        if(z.hits(x-1,y,h))a.mayL=a.lip=true;
                    }
                    if(z.hits(x,y,h)&&!z.hits(x,y+1,h))a.corner=2047;
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+19)
                        a.corner=2047;
                }
            }
        }
        for(int y=0;y<Y;y++)for(int x=HI;x>=LO;x--){
            auto &a=at(x,y);
            if(y>3&&y<Y-4)for(int k=-3;k<=3;k++)
                for(int j=max(LO,x-5);j<=min(x+5,HI);j++)
                    if(at(j,y+k).wall)a.near=true;
            a.xr=a.blockedR||x==HI?x:at(x+1,y).xr;
        }
        // Ignore every possible slat/spring band when pricing the
        // remaining vertical distance to the socket. No x cost here.
        for(int f=5;f<Y;f++){
            int d=f-5;
            for(auto &s:m.plates)d-=clamp(f-(s.y-2),0,20);
            for(auto &s:m.springs)d-=clamp(f-(s.y-3),0,22);
            ceiling[f]=max(0,(d*1000-1000+4000)/4001);
        }
    }
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        if(margin(x,f))return;
        if(f>m.sy)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,stock(q)),p);
            if(stock(q))start.add(adr(x,z,0),p);
        }
        start.add(adr(x,z,q),p);
        // A supporting column does not require nonnegative vy at
        // next read. Never force a refill: include the spent copy.
        if(stock(q))start.add(adr(x,z,q-1),p);
    }
    void rise(int x,int f,int q,A p){
        submit(x,f,q,p);
        auto &a=at(x,max(0,f));
        if(a.spring){
            A b=p;
            b.r=b.l=0;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2835:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        int u=gain+p.cred;
        int down=p.down+((q<2||flat(q))?((1000*p.fall+59)/60+2):0);
        if(mode&128)down=5002;
        int y0=f-u/1000,y1=f+down/1000;
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            v.down=min(1000,down+(f-y)*1000);
            if(a.stand||at(x,max(0,y-1)).stand||a.ground||a.slip||a.corner)v.down=1000;
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
            int riseMin=up(q)?4:diag(q)?2:hot(q)?1:locked(q)&&rate(q)>=5?1:0;
            if((riseMin>0||(mode&2097152))&&f-y<riseMin&&!at(x,max(0,y-1)).stand&&!a.optional&&!a.inside)continue;
            if(over){
                A c=v;c.cred=max(500,int(c.cred));
                for(auto b=a.corner;b;b&=b-1)rise(clamp(x+countr_zero(b)-5,LO,HI),y,q,c);
            }
            if(under){v.cred=max(500,int(v.cred));v.rx=v.lx=1000;}
            if(under)for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
            else if(!a.inside)rise(x,y,q,v);
        }
        if((flat(q)&&p.leg==0)||stuck(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
            corrected.down=1000;
            corrected.rx=corrected.lx=1000;
            if(b.mayR)corrected.r=max(p.r,p.sr);
            if(b.mayL)corrected.l=max(p.l,p.sl);
            if(b.lip&&(b.mayR||b.mayL))for(int i=x-1;i<=x+1;i++)for(int j=f-4;j<=f+4;j++)
                rise(clamp(i,LO,HI),j,q,corrected);
            // Horizontal wall correction: dy<=4 instead of normal
            // vertical motion. Failed vertical prealignment permitted.
            for(int d:{-1,1})if(d<0?b.mayL:b.mayR)
                for(int h:{6,11})if(!m.rock(x,f,h)&&m.rock(x+d,f,h))
                    for(int v:{-1,1})for(int i=1;i<=4;i++){
                        int y=f+v*i;
                        if(m.rock(x+d,y,h)||!m.rock(x+d,y-v,h))continue;
                        int k=f;
                        while(k!=y&&!m.rock(x,k+v,h)&&!(v>0&&m.onPlate(x,k)))k+=v;
                        int z=m.rock(x+d,k,h)?x:clamp(x+d,LO,HI);
                        A t=corrected;t.clearWall();rise(z,k,q,t);
                    }
        }
    }
    void sweep(int x,int f,int q,A p){
        auto &o=at(x,f);
        if(q==2||up(q)||(stuck(q)&&q<69)){swept.add(adr(x,f,q),p);return;}
        int l=o.xl,r=o.xr;
        int east=p.rx+reach(p.r),west=p.lx+reach(p.l);
        if(!(mode&1)){l=max(l,x-west/1000);r=min(r,x+east/1000);}
        eastern(x,f,east/1000,r);
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            if(tick>5&&!(mode&8388608)&&e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(tick>5&&!(mode&8388608)&&e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            if(tick>10&&!(mode&131072)){
                if(e<0&&!a.mayL){
                    v.sr=min<int>(205,v.sr);v.sr2=min<int>(205,v.sr2);v.sr3=min<int>(205,v.sr3);v.sr4=0;
                }
                if(e>0&&!a.mayR){
                    v.sl=min<int>(205,v.sl);v.sl2=min<int>(205,v.sl2);v.sl3=min<int>(205,v.sl3);v.sl4=0;
                }
            }
            if(e>=0&&a.mayR){
                v.saveR(p.r);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedR)v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.saveL(p.l);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedL)v.l=p.l;
            }
            swept.add(adr(i,f,q),v);
        }
    }
    void plan(int x,int f,int q,A p,bool air=true){
        auto &a=at(x,f);

        if(a.snap||a.drift||a.stand)p.down=1000;
        auto put=[&](int y,A u){prepared.add(adr(x,y,q),u);};
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
        int before=p.cred;
        if(a.drift)p.cred=air?1000:min(1000,before+667);
        // If MoveVExact(3) hits the first pixel it may zero a positive
        // residue without changing the physical coordinate.
        if(a.ground)p.cred=max(500,int(p.cred));
        put(f,p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
            A v=p;v.cred=1000;put(f+i,v);
        }
        if(a.drift){
            int n=max(1,air?a.bar:0);
            for(int i=1;i<=n;i++){
                if(at(x,f-i).inside)break;
                if(!air&&before+667<1000)break;
                A v=p;v.cred=air?1000:before+667-1000;
                if(at(x,f-i).ground)v.cred=max(500,int(v.cred));
                put(f-i,v);
            }
        }
    }
    void begin(int x,int f,int source,A p){
        int ago=(p.clk&15)-1,t=min(11,ago+1);
        auto &a=at(x,f);
        bool active=!normal(source);
        bool floor=!a.barb&&a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.sr);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        if(v.hot)v.hot--;
        if(v.lease)v.lease--;
        if(v.late)v.late--;
        if(v.attack)v.attack--;
        v.grace=last;v.clk=t+1;
        v.fall=min(240,int(p.fall)+16);
        if(locked(source)||up(source)||diag(source)||stuck(source)||source==2)v.fall=16;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.fall=0;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}
            plan(x,f,2,c,false);
        }
        if(source==2){
            auto b=v;b.fall=0;b.clk=2+16*int(charge);
            b.r=max(170,int(v.r));b.l=max(170,int(v.l));
            plan(x,f,13,b);
            // F4: down-diagonal, straight down, horizontal including
            // a possible flattening of the diagonal at take-off.
            b.r=max(205,scale(v.r));b.l=max(205,scale(v.l));
            b.fall=170;b.leg=1;plan(x,f,25,b);
            b.l=b.r=0;b.fall=240;b.leg=2;plan(x,f,25,b);
            b.r=max(240,a.ground?scale(v.r):int(v.r));
            b.l=max(240,a.ground?scale(v.l):int(v.l));
            b.fall=0;b.leg=0;plan(x,f,25,b);
            b.r=b.l=0;b.clearWall();b.attack=17;
            plan(x,f,3,b);
        }else if(active&&age(source)<10){
            A b=v;
            if(flat(source)){b.fall=p.fall;}
            b.clk+=16*int(charge);
            plan(x,f,source+1,b,flat(source)&&!p.leg);
        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                auto cut=[&](A h,int v){
                     if(tick<=145)return h;

                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };
                if(tick<=12)plan(x,f,49+charge,z,false);
                int k=rate(source);
                if(hot(source)){
                    if(tick<=145)plan(x,f,23+charge,z,false);
                    // -160 ... -130 -> at least 105.007, or a new action.
                    A d=cut(z,source>=51?240:170);
                    if(!(mode&4194304))plan(x,f,49+charge,d,false);
                    plan(x,f,tier(7,charge),d,false);
                }else{
                    int lo=(k<=3&&a.near)?0:max(0,k-1);
                    int hi=(k<=3&&a.near)?3:k;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    if(p.lease&&k<7)plan(x,f,tier(7,charge),z,false);
                    if(p.lease&&k<=3)plan(x,f,tier(4,charge),z,false);
                    if(k<=3&&a.near){
                        A h=z;h.r=h.l=160;plan(x,f,49+charge,h,false);
                        h.hot=h.late=h.attack=h.grace=0;h.lease=12;h.r=h.l=205;
                        plan(x,f,tier(7,charge),h,false);
                    }
                }
                if(p.hot){
                    A h=cut(z,170);h.late=h.attack=h.lease=0;
                    plan(x,f,23+charge,h,false);
                }
                if(p.late){
                    A h=cut(z,240);h.late=max(1,int(h.late));h.hot=h.lease=0;
                    plan(x,f,51+charge,h,false);
                }
            }
        }
        if((p.attack&&a.wall)||(mode&8)){
            A z=c;z.fall=0;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,false);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||(flat(source)&&!p.leg));
        if(canL||canR||launch||align){
            int fixed=(active&&launch?260:205);
            A z=c;z.fall=0;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));
            plan(x,f,35+charge,z,align);
            if(active&&launch){
                z.r=z.l=325;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            z.down=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=z.down=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void advance(){
        tick++;
        if(mode&16)start.all();
        start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,24>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la>>a.fall>>a.down>>a.leg){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<316,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                start.add(old,pre);advance();
                auto v=start.m[k];
                if((normal(q)||flat(q))&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&start.m[ix].leg==a.leg&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }
                if((y<=5?!tops[x]:!a.le(v)||v.leg!=a.leg)){
                    cerr<<"sample "<<m.room<<" t="<<t<<" prev "<<old%W<<" "<<old/W%Y<<" "<<old/N<<" now "<<x<<" "<<y<<" "<<q<<" after "<<checks<<endl;
                    print(pre);print(a);print(v);exit(5);
                }
                checks++;
                start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
};
~~~~~~

<a id="src-ridge-test-py"></a>
## ridge_test.py

[回到本节](README.md)

~~~~~~python
from lever import *
def observe(s):
    s=change(s,'struct Meter {','''int focus[5]={},vx[5],hg[5],sl[5],phase[5],rem[5],signs[5],mask[5];
struct Meter {''')
    s=change(s,'    return o.charge(k%W+3408,2704-k/W%Y,stage,p);','''    int x=k%W+3408,h=2704-k/W%Y;
    if(!o.d||stage||o.charge(x,h,stage,p))return o.charge(x,h,stage,p);
    int w=x>=3720?0:x>=3700?1:x>=3652?2:x>=3572?3:4;
    if(focus[w]<p.l||(focus[w]==p.l&&h>hg[w])){
        focus[w]=p.l;vx[w]=x;hg[w]=h;sl[w]=p.sl;rem[w]=p.clk;
        phase[w]=k/N;signs[w]=p.grace;mask[w]=p.pad[1]*100+p.pad[2];
    }
    return false;''')
    s=change(s,'o.d=n;g.advance();','fill_n(focus,5,0);o.d=n;g.advance();')
    s=change(s,"<<o.j<<endl;","""<<o.j;
        for(int i=0;i<5;i++)cout<<' '<<focus[i]<<' '<<vx[i]<<' '<<hg[i]<<' '<<sl[i]<<' '<<phase[i]<<' '<<rem[i]<<' '<<signs[i]<<' '<<mask[i];
        cout<<endl;""")
    return s
def diagnostic(p,n):
    return run(p,'wide',n,True,(maker(p),ground(p),observe(inject(p))),'focus')
if __name__=='__main__':
    d=diagnostic('fpn',69)
    for r in d['rows']:
        i=max(range(24,64,8),key=lambda j:r[j]);print(r[0],*r[i:i+8],r[40:43])
~~~~~~

<a id="src-shutter-py"></a>
## shutter.py

[回到本节](README.md)

~~~~~~python
"""Mandatory solid before crumble can be gone. Two maps, one monotone switch."""
from lever import *
def paint(s,spikes=True,motor=False,rock=False):
    v=s.splitlines()
    if spikes:
        _,r,_,_=g.atlas()
        a=[(t['x']-3408,2704+t['y']-3,t['width'],3)for t in r['11']['entities']
          if t['type']=='spikesUp'and 3408<=t['x']<=(3736 if motor else 3735)]
        v[2]=' '.join(map(str,[len(a)]+[b for p in a for b in p]))
    t=list(map(int,v[4].split()))
    need(t[1:5]==[248,88,40,8],'crumble')
    if rock:
        v[4]=' '.join(map(str,[t[0]-1]+t[5:]))
        idx=5+3+88//8;x=3+248//8
        r=v[idx]
        need(r[x:x+5]=='00000','solid plate')
        v[idx]=r[:x]+'11111'+r[x+5:]
    return '\n'.join(v)+'\n'
def refresh(s):
    return change(s,'cells(N),horizon(lim),mode(what){','''cells(N),horizon(lim),mode(what){layout();}
    void layout(){
        cells.assign(N,Cell{});''')
def switch(s,key,hot=False):
    # The on-top-trigger fee is enough through t=70 or t=69.
    day=71 if key=='wide'else 70
    at='o.d=n;g.advance();'if hot else'o.d=i;g.advance();'
    v=change(s,at,('if(' + ('n' if hot else 'i')+'=='+str(day)+'){g.m=nextMap;g.layout();}\n        ')+at)
    v=change(v,'Map m;m.read(s);' if hot else 'Map m;m.read(in);',
             'Map m,nextMap;m.read(s);nextMap.read(s);' if hot else 'Map m,nextMap;m.read(in);nextMap.read(in);')
    return v
def cold(p,k,n):
    base=g.scene(True)
    scene=paint(base,'p'in p,True,True)+paint(base,'p'in p,True,False)
    h=switch(g.kiosk(),k)
    v=refresh(g.static11())
    if 'f'in p:v=faces(v)
    return v,scene,h
def store(f,v,save=False):
    raw=(json.dumps(v,ensure_ascii=False,separators=(',',':'))+'\n').encode()
    if save:f.write_bytes(raw)
    need(f.read_bytes()==raw,'changed '+f.name)
def coldscan(p,k,n,write=False,recipe=None,prefix='static'):
    with tempfile.TemporaryDirectory(dir=Z)as f:
        d=Path(f);t=time.monotonic()
        b,r,src=g.build(d,*(recipe or cold(p,k,n)))
        out=d/'payload'
        try:v=wsl(b,r,str(n),k,out,timeout=548)
        except subprocess.CalledProcessError as exc:
            dest=Z/('fail-cold-'+str(time.time_ns())+'.txt')
            dest.write_text(str(exc.stdout)+'\n'+str(exc.stderr),encoding='utf8')
            print(exc.stdout[-280:],exc.stderr[:250]);raise
        rows=[list(map(int,z.split()))for z in v.splitlines()]
        print('cold',p,k,round(time.monotonic()-t),rows[-1],flush=True)
        a=Z/f'{prefix}-{k}-{p}-{n}.bin'
        if write:a.write_bytes(out.read_bytes())
        need(sh(a)==sh(out),'payload changed')
        data=dict(p=p,k=k,n=n,src=src,size=a.stat().st_size,payload=sh(out),rows=rows)
        store(a.with_suffix('.json'),data,write)
        return data
if __name__=='__main__':
    for x in sys.argv[1:]:
        if x.startswith('--'):continue
        k,p,n=x.split(':')
        a=coldscan(p,k,int(n),'--write'in sys.argv)
        for u in a['rows']:
            if u[0]%10==0 or u[0]in u[1:7]:print(u[:13],u[-3:])
~~~~~~

<a id="src-verify-fulcrum-py"></a>
## verify_fulcrum.py

[回到本节](README.md)

~~~~~~python
"""Offline full ledger. --redo stages have separate runtimes and never overwrite runs."""
from lawful import *
import argparse,checkpoint11
def wedge():
    s,t,v=program('wide','split')
    v=v.split('int main(int argc')[0]
    # Keep the same main/shapes; this test has its own entry point.
    # Unused functions stay linked under -Werror.
    v=v.replace('static int issue(', '[[maybe_unused]] static int issue(').replace('static void offer(', '[[maybe_unused]] static void offer(')
    with tempfile.TemporaryDirectory(dir=Z)as f:
        b,r,tags=g.build(Path(f),s,t,v+read('wedge.cpp'))
        raw=wsl(b,r,timeout=60)
    hits=[list(map(int,x.split()))for x in raw.splitlines()]
    need(hits==[[1,1,0],[0,1,1],[546,595,595,595],[650,601,325,325]],('wedge test',hits))
    return dict(impl=tags,checks=hits)
def verify(write=False):
    need(__debug__,'no optimization')
    par=lineage();timing=clock();source=refs();env=environment()
    v=inspect_all()
    print('programs',sum(len(v)for v in cases.values())+2,'mutants',len(v['rejected']),flush=True)
    h=total(v);w=wedge()
    print('split',w['checks'][-1],'charge',h['bill']['prices11'],'lower',h['bill']['lower'],flush=True)
    logicProof=logic(v)
    need([logicProof['count'],logicProof['monitored']]==[21,83],'kernel')
    samples=g.read(Z/'samples.json')
    need([samples[k]['count']for k in ('hard','late','moving')]==[1697,1363,523]and
         samples['moving']['trace']==cert('cleft11')['controls']['moving']['hash'],'original films')
    datafiles=[runway(k)+ext for k in days for ext in ('.bin','.json')]+[
            runway2(k,t)+'.json'for k,tests in cases.items()for t in tests]
    modules=['lever','shutter','fulcrum','band','ratchet','coast','checkpoint11','account11','march11','lawful']
    need(all(Path(sys.modules[m].__file__).resolve().parent==Z for m in modules),'imports')
    files=datafiles+[m+'.py'for m in modules]+['verify_fulcrum.py','wedge.cpp','Basis.lean','Fulcrum.lean','samples.json']
    expose={}
    for k,t in [('wide','hard'),('respawn','hard'),('wide','split'),('respawn','h')]:
        pr=cold('fp',k,sizes[k]) if t=='hard'else program(k,t)
        for suf,z in zip(['inc','txt','cpp'],pr,strict=True):
            f=Z/(k+'-'+t+'.'+suf)
            if write:f.write_bytes(z.encode())
            need(f.read_bytes()==z.encode(),'exposed '+str(f))
            expose[f.name]=sh(f)
    out=dict(parents=par,files={**{p:sh(Z/p)for p in files},**expose},clock=timing,sources=source,
              geometry=env,**v,**h,controls=samples,domain=w,logic=logicProof,liveGameAdvanced=False)
    cp=Z/'certificate.json'
    buf=(json.dumps(out,indent=1,ensure_ascii=False)+'\n').encode()
    if write:cp.write_bytes(buf)
    need(cp.read_bytes()==buf,'receipt changed')
    print('verified',out['bill']['ms'],out['bill']['westMs'],sh(cp),flush=True)
    return out
def redo(what):
    if what in ['cleft11','elbow6']:
        name={'cleft11':'verify_cleft.py','elbow6':'verify_elbow.py'}[what]
        subprocess.run([sys.executable,str(P/what/name)],check=True,timeout=450)
    elif what=='samples':checkpoint11.sample()
    elif what in sizes:coldscan('fp',what,sizes[what])
    else:
        k,t=what.split(':')
        need(t in cases[k],'selection')
        fire(t,k,days[k],runway(k),False,program(k,t))
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--redo')
    args=parser.parse_args()
    if args.redo:redo(args.redo)
    verify(args.write)
~~~~~~

<a id="src-wedge-cpp"></a>
## wedge.cpp

[回到本节](README.md)

~~~~~~cpp
// Synthetic domain checks only. These are deliberately not input claims.
int main(int argc, char** argv){
    require(argc==2,"grid");
    ifstream in(argv[1]); Map m; m.read(in);
    // First motion phase. Only the original roof belongs to the envelope.
    m.rise=0;m.crumble={Box{328,144,16,32}};
    auto ptr=make_unique<Game>(m,102,32);auto&g=*ptr;
    g.tick=52;
    cout<<g.at(330,145).inside<<' '<<g.at(330,144).ground<<' '<<g.at(330,138).ground<<endl;
    cout<<g.at(292,104).blockedL<<' '<<g.at(292,104).threeL<<' '<<g.at(291,104).stand<<endl;
    auto&out=g.prepared;out.stage=1;out.exact=true;
    for(int j=0;j<4;j++){
        A p{};p.l=(j==3?550:0);p.saveL(550);p.pad[1]=120;
        p.clk=12;p.grace=j==2?5:0;p.rx=p.lx=p.cred=p.down=500;
        g.begin(292+(j==1),104,1,p);
        int high=0;
        out.drain([&](int,int,int q,A v){
            if(normal(q)&&v.pad[0])high=max(high,int(v.l));
        });
        cout<<high<<' ';
    }
    cout<<endl;
    A p{};p.l=650;p.saveL(601);p.pad[1]=279;p.pad[3]=4;p.clk=12;
    g.start.add(adr(291,84,1),p);
    int a=0,b=0,c=0,d=0;
    g.start.drain([&](int,int,int,A v){
        if(v.pad[1]==235){a=v.l;b=v.sl4;}
        if(v.pad[1]==279){c=v.l;d=v.sl4;}
    });
    cout<<a<<' '<<b<<' '<<c<<' '<<d<<endl;
    return 0;
}
~~~~~~

<a id="src-wide-hard-cpp"></a>
## wide-hard.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
int here[5],wall[5],fresh,top; // cumulative west allowance
#include <map>
ofstream payload;
map<int,A> packet;
struct Data {
    int d=0,last=0,arm=0,rock=0,gate=0,ridge=0,cap=0,done=0;
    int height=0,left=4000,summit=4000,peak=0,bottom=4000,sweep=0;
    bool probing=false;
    void note(int& x){if(!x)x=d;}
    bool touch(int x,int g,int stage,int q,A p){
        if(!d||probing)return false;
        if(x<3428||x>3748)note(cap);
        if(g>=2674){note(done);return true;}
        if(x>=3732&&g>=2518&&!stage)note(arm);
        if(x<=3571&&g>=2616)note(ridge);
        if(x<=3452&&g>=2600)note(gate);
        if(g>=2507&&x==3660)note(rock);
        if(stage)return false;
        if(x>=3720&&g>=2507){
            require(x<=3748&&g<=2666,"upper aperture");
            if(max(p.l,p.sl)>205&&d>=44){
                int family=normal(q)?1:q;
                int ix=(((x-3720)*160+(g-2507))*80+family)*3+(flat(q)?p.leg:0);
                packet[ix].grow(p);
            }
            int j=(x-3720)/6;
            here[j]=max(here[j],int(p.l));wall[j]=max(wall[j],int(p.sl));
            int z=(q==2?scale(p.l):max(int(p.l),int(p.sl)));
            fresh=max(fresh,z);top=max(top,g);
        }
        bottom=min(bottom,g);
        if(g>=2520){
            left=min(left,x);
            if(g>=2616)summit=min(summit,x);
        }
        int h=g*1000+max(0,2*int(p.cred)-1000);
        height=max(height,h);
        if(g>=2507&&g<=2519&&x==3660)peak=max(peak,int(p.l));
        if(x<=3571) sweep=max(sweep,int(p.l));
        // No upward lift on the still branch. Include spring + slat.
        return max(2464000,(g+1)*1000)+4001*(last-d)<2507000;
    }
}o;
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.cap);}
static bool hit(int stage,int key,A p){
    return o.touch(3408+key%W,2704-key/W%Y,stage,key/N,p);
}
int main(int argc,char**argv){
    require(argc==5,"map horizon mode [pairs]");
    ifstream in(argv[1]);Map m,nextMap;m.read(in);nextMap.read(in);int n=atoi(argv[2]);
    string k(argv[3]);o.last=n;
    auto e=make_unique<Game>(m,n,32);auto&g=*e;
    g.prepared.stage=1;g.swept.stage=2;
    payload.open(argv[4],ios::binary);
    require(bool(payload),"payload");
    g.start.exact=g.prepared.exact=g.swept.exact=true;
    A v{};v.rx=v.lx=v.cred=v.down=500;v.lease=12;v.clk=1;
    if(k=="respawn"){v.clk=12;g.start.add(adr(312,272,1),v);}
    else{
        require(k=="wide"||k=="wall"||k=="armed","root");
        if(k!="wall")v.attack=18;
        if(k!="armed"){v.saveR(INF);v.saveL(INF);}
        for(int x=300;x<=316;x++)g.start.add(adr(x,283,36),v);
    }
    for(int i=1;i<=n;i++){
        packet.clear();if(i==71){g.m=nextMap;g.layout();}
        o.d=i;g.advance();
        int cnt=packet.size();
        payload.write((char*)&cnt,4);
        for(auto const&[j,v]:packet){
            auto put=[&](int a){uint16_t w=uint16_t(a);payload.write((char*)&w,2);};
            payload.write((char*)&j,4);
            put(v.l);put(v.sl);put(min(12,int(v.clk)));put(v.grace);put(v.attack);
        }
        require(bool(payload),"write");
        cout<<i<<' '<<o.arm<<' '<<o.rock<<' '<<o.ridge<<' '<<o.gate<<' '<<o.done<<' '<<o.cap<<' '
            <<o.height<<' '<<o.left<<' '<<o.summit<<' '<<o.bottom<<' '<<o.peak<<' '<<o.sweep<<' '
            <<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc;
        for(int j:here)cout<<' '<<j;
        for(int j:wall)cout<<' '<<j;
        cout<<' '<<fresh<<' '<<top<<' '<<cnt<<endl;
    }
}
~~~~~~

<a id="src-wide-hard-inc"></a>
## wide-hard.inc

[回到本节](README.md)

~~~~~~cpp
// Baton: permissive time-indexed controller, based on Stride.
// Every price is independent of witness inputs. The old branch that
// dropped a live varJumpSpeed on F0 is available as a negative control.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
#include <smmintrin.h>
using namespace std;

static void require(bool yes,const char* why){if(!yes){cerr<<why<<endl;exit(3);}}
constexpr int W=360, Y=328, LO=4, HI=356, N=Y*W, Q=213, INF=32767;
// q=0,1 normal incl Climb without/with stock; q=2 F0; q=3..12 U; q=13..22 diagonally up.
// 23/24 hot WB or spring; 25..34 other dashes. 35..48: launch/recent
// jump up to age 6; 49..56: launch/recent hyper up to age 3.
bool up(int q){return q>=3&&q<=12;}
bool diag(int q){return q>=13&&q<=22;}
bool flat(int q){return q>=25&&q<=34;}
bool hot(int q){return q==23||q==24||q==51||q==52;}
bool stuck(int q){return q>=59;}
bool normal(int q){return q<2||hot(q)||(q>=35&&q<59);}
bool locked(int q){return (q>=35&&q<59)||hot(q);}
bool stock(int q){return q==1||q==24||(q>=35&&q<59&&q%2==0);}
int rate(int q){return q>=49||hot(q)?7:q>=35?7-(q-35)/2:0;}
int tier(int k,bool full){return k==0?int(full):35+2*(7-k)+int(full);}
int age(int q){return stuck(q)?1+(q-59)%10:q==2?0:q>=25?q-24:(q-3)%10+1;}
int adr(int x,int f,int q=0){return (q*Y+f)*W+x;}
int cap(int u){return u>2400?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>2400?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    uint16_t fall,down,leg,pad[5];
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?sr2:0;sr2=right?sr3:0;sr3=right?sr4:0;sr4=0;
        sl=left?sl2:0;sl2=left?sl3:0;sl3=left?sl4:0;sl4=0;
    }
    // clk=1+min(11,age), plus 16 if a phase still in Dash has charge.
    bool grow(A t){
        struct Pair{__m128i x,y,z;};
        const auto a=bit_cast<Pair>(*this),b=bit_cast<Pair>(t);
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),176);
        auto e=_mm_max_epu16(a.y,b.y);
        auto f=_mm_max_epu16(a.z,b.z);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        change=_mm_or_si128(change,_mm_xor_si128(a.z,f));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e,f});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==48 && offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11);
A combine(A a,A b){a.grow(b);return a;}
static bool hit(int,int,A);
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static void bump(int f);
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j<79)return j;if(j>=165)return (j-165)%2;if(j>=145)return 25+(j-145)%10;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
struct Table{
    int stage=0;
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        if(hit(stage,key,p))return;
        arc++;
        int k=key/N;require(k<53||k>=59,"reserved tier");
        if(flat(k)){
            require(p.leg<=2,"leg");
            if(p.leg)key=key%N+N*(145+(p.leg-1)*10+k-25);
        }else p.leg=0;
        if(normal(k)){
            int z=(p.grace>0)+2*int(p.hot>0||p.late>0);
            if(k<2&&p.fall)key=key%N+N*(165+8*((p.fall-1)/40)+2*z+k);
            else if(z)key=key%N+N*(79+22*(z-1)+lane(k));
        }
        auto &u=m[key];
        bool unseen=testing&&!u.clk;
        if(u.grow(p)){
            if(unseen)touched.push_back(key);
            revised++;
            if(!queued[key]){queued[key]=1;list.push_back(key);}
        }
    }
    void clear_test(){
        for(int k:touched){m[k]={};queued[k]=0;}
        touched.clear();list.clear();
    }
    void all(){
        list.clear();
        for(int i=0;i<int(m.size());++i)if(m[i].clk){
            list.push_back(i);queued[i]=1;
        }
    }
    template<class F> void drain(F op){
        for(int i:list){
            queued[i]=0;
            int x=i%W,f=(i/W)%Y,q=unpack(i/N);
            op(x,f,q,m[i]); if(exact)m[i]={};
        }
        list.clear();
    }
};
struct Box{int x,y,w,h;
    bool hits(int X,int F,int k) const{return x<X+4&&X-4<x+w&&y<F&&F-k<y+h;}
};
struct Map{
    int room,bx,by,left,right,foot,sx,sy,gx,gy;
    vector<Box> plates,spikes,springs,crumble;
    array<string,47> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==51,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
        for(int y=(f-h+24)/8;y<=(f-1+24)/8;y++)
            for(int i=(x-4+24)/8;i<=(x+3+24)/8;i++)if(tiles[y][i]=='1')return true;
        return false;
    }
    bool plate(int x,int f,int h)const{
        for(auto &b:plates)if(b.hits(x,f,h))return true;
        return false;
    }
    bool onPlate(int x,int f)const{
        for(auto &b:plates)if(b.y==f&&b.hits(x,f+1,6))return true;
        return false;
    }
    bool bot(int x,int f)const{return rock(x,f+1,6)||onPlate(x,f);}
    bool spike(int x,int f)const{
        for(auto &b:spikes)if(b.hits(x,f,6))return true;
        return false;
    }
};
struct Cell{
    int xl=0,xr=0;
    bool barb=false;bool threeR=false,threeL=false,edge=false,inside=false,stand=false,ground=false,charge=false,
         wall=false,right=false,left=false,blockedR=false,blockedL=false,mayR=false,mayL=false,
         slip=false,optional=false,spring=false,snap=false,drift=false;
    int bar=0; bool lip=false,near=false;
    unsigned corner=0;
};
struct Game{
    Map m;
    vector<Cell> cells;
    Table start,prepared,swept;
    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){layout();}
    void layout(){
        cells.assign(N,Cell{});
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=a.ground;
            for(auto b:m.spikes)if(y==b.y+3&&b.hits(x,y,6)&&!(mode&512))a.barb=true;
            a.blockedR=m.rock(x+1,y,6);
            a.blockedL=m.rock(x-1,y,6);
            a.mayR=(!a.stand&&m.rock(x+1,y,11))||a.blockedR;
            a.mayL=(!a.stand&&m.rock(x-1,y,11))||a.blockedL;
            a.xl=a.blockedL||x==LO?x:at(x-1,y).xl;
            for(int s:{y-1,y})if(m.bot(x,s)||m.rock(x,s,11)){
                    for(int i=-4;i<=4;i++)if(!m.bot(x+i,s))a.slip=true;
                }
                // Corrections that finish here vertically can originate
            // in contact with a ceiling at this very height.
            for(int i=1;i<=5;i++){
                a.left|=m.rock(x-i,y,a.stand?6:11);
                a.right|=m.rock(x+i,y,a.stand?6:11);
            }
            a.wall=a.left||a.right;
            a.threeR=m.rock(x+3,y,a.stand?6:11);
            a.threeL=m.rock(x-3,y,a.stand?6:11);
            for(int h:{6,11})if(m.rock(x,y,h)&&!m.rock(x,y+1,h)){
                for(int d:{-1,1})for(int j=1;j<=5;j++)if(!m.rock(x+d*j,y,h)){
                    a.corner|=1u<<(d*j+5);break;
                }
            }
            for(int i=0;i<4;i++)a.snap|=m.bot(x,y+i);
            a.drift=m.plate(x,y,11);
            for(auto &z:m.plates)if(z.hits(x,y,11)&&y<=z.y+6)a.bar=max(a.bar,y-z.y);
            for(auto &z:m.springs)if(z.hits(x,y,11))a.spring=true;
            for(auto &z:m.crumble){
                a.threeR|=z.hits(x+3,y,11);
                a.threeL|=(x>=z.x+z.w+4&&z.hits(x-3,y,11));
                for(int i=1;i<=5;i++){
                    a.left|=(x>=z.x+z.w+4&&z.hits(x-i,y,11));
                    a.right|=z.hits(x+i,y,11);
                }
                a.wall=a.left||a.right;
                if(z.hits(x,y-1,11))a.optional=true;
                if(x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y-5&&y<=z.y+z.h+15)a.lip=true;
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
                if(y<=z.y&&y>=z.y-3&&z.hits(x,z.y+1,6))a.snap=true;
                if((y==z.y||y==z.y+1)&&z.hits(x,z.y+1,6))a.slip=true;
                for(int h:{6,11}){
                    if(!z.hits(x,y,h)){
                        if(z.hits(x+1,y,h))a.mayR=a.lip=true;
                        if(z.hits(x-1,y,h))a.mayL=a.lip=true;
                    }
                    if(z.hits(x,y,h)&&!z.hits(x,y+1,h))a.corner=2047;
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+19)
                        a.corner=2047;
                }
            }
        }
        for(int y=0;y<Y;y++)for(int x=HI;x>=LO;x--){
            auto &a=at(x,y);
            if(y>3&&y<Y-4)for(int k=-3;k<=3;k++)
                for(int j=max(LO,x-5);j<=min(x+5,HI);j++)
                    if(at(j,y+k).wall)a.near=true;
            a.xr=a.blockedR||x==HI?x:at(x+1,y).xr;
        }
        // Ignore every possible slat/spring band when pricing the
        // remaining vertical distance to the socket. No x cost here.
        for(int f=5;f<Y;f++){
            int d=f-5;
            for(auto &s:m.plates)d-=clamp(f-(s.y-2),0,20);
            for(auto &s:m.springs)d-=clamp(f-(s.y-3),0,22);
            ceiling[f]=max(0,(d*1000-1000+4000)/4001);
        }
    }
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        if(margin(x,f))return;
        if(f>m.sy)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,stock(q)),p);
            if(stock(q))start.add(adr(x,z,0),p);
        }
        start.add(adr(x,z,q),p);
        // A supporting column does not require nonnegative vy at
        // next read. Never force a refill: include the spent copy.
        if(stock(q))start.add(adr(x,z,q-1),p);
    }
    void rise(int x,int f,int q,A p){
        submit(x,f,q,p);
        auto &a=at(x,max(0,f));
        if(a.spring){
            A b=p;
            b.r=b.l=0;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2835:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        int u=gain+p.cred;
        int down=p.down+((q<2||flat(q))?((1000*p.fall+59)/60+2):0);
        if(mode&128)down=5002;
        int y0=f-u/1000,y1=f+down/1000;
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            v.down=min(1000,down+(f-y)*1000);
            if(a.stand||at(x,max(0,y-1)).stand||a.ground||a.slip||a.corner)v.down=1000;
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
            int riseMin=up(q)?4:diag(q)?2:hot(q)?1:locked(q)&&rate(q)>=5?1:0;
            if((riseMin>0||(mode&2097152))&&f-y<riseMin&&!at(x,max(0,y-1)).stand&&!a.optional&&!a.inside)continue;
            if(over){
                A c=v;c.cred=max(500,int(c.cred));
                for(auto b=a.corner;b;b&=b-1)rise(clamp(x+countr_zero(b)-5,LO,HI),y,q,c);
            }
            if(under){v.cred=max(500,int(v.cred));v.rx=v.lx=1000;}
            if(under)for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
            else if(!a.inside)rise(x,y,q,v);
        }
        if((flat(q)&&p.leg==0)||stuck(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
            corrected.down=1000;
            corrected.rx=corrected.lx=1000;
            if(b.mayR)corrected.r=max(p.r,p.sr);
            if(b.mayL)corrected.l=max(p.l,p.sl);
            if(b.lip&&(b.mayR||b.mayL))for(int i=x-1;i<=x+1;i++)for(int j=f-4;j<=f+4;j++)
                rise(clamp(i,LO,HI),j,q,corrected);
            // Horizontal wall correction: dy<=4 instead of normal
            // vertical motion. Failed vertical prealignment permitted.
            for(int d:{-1,1})if(d<0?b.mayL:b.mayR)
                for(int h:{6,11})if(!m.rock(x,f,h)&&m.rock(x+d,f,h))
                    for(int v:{-1,1})for(int i=1;i<=4;i++){
                        int y=f+v*i;
                        if(m.rock(x+d,y,h)||!m.rock(x+d,y-v,h))continue;
                        int k=f;
                        while(k!=y&&!m.rock(x,k+v,h)&&!(v>0&&m.onPlate(x,k)))k+=v;
                        int z=m.rock(x+d,k,h)?x:clamp(x+d,LO,HI);
                        A t=corrected;t.clearWall();rise(z,k,q,t);
                    }
        }
    }
    void sweep(int x,int f,int q,A p){
        auto &o=at(x,f);
        if(q==2||up(q)||(stuck(q)&&q<69)){swept.add(adr(x,f,q),p);return;}
        int l=o.xl,r=o.xr;
        int east=p.rx+reach(p.r),west=p.lx+reach(p.l);
        if(!(mode&1)){l=max(l,x-west/1000);r=min(r,x+east/1000);}
        eastern(x,f,east/1000,r);
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            if(tick>5&&!(mode&8388608)&&e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(tick>5&&!(mode&8388608)&&e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            if(tick>10&&!(mode&131072)){
                if(e<0&&!a.mayL){
                    v.sr=min<int>(205,v.sr);v.sr2=min<int>(205,v.sr2);v.sr3=min<int>(205,v.sr3);v.sr4=0;
                }
                if(e>0&&!a.mayR){
                    v.sl=min<int>(205,v.sl);v.sl2=min<int>(205,v.sl2);v.sl3=min<int>(205,v.sl3);v.sl4=0;
                }
            }
            if(e>=0&&a.mayR){
                v.saveR(p.r);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedR)v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.saveL(p.l);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedL)v.l=p.l;
            }
            swept.add(adr(i,f,q),v);
        }
    }
    void plan(int x,int f,int q,A p,bool air=true){
        auto &a=at(x,f);

        if(a.snap||a.drift||a.stand)p.down=1000;
        auto put=[&](int y,A u){prepared.add(adr(x,y,q),u);};
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
        int before=p.cred;
        if(a.drift)p.cred=air?1000:min(1000,before+667);
        // If MoveVExact(3) hits the first pixel it may zero a positive
        // residue without changing the physical coordinate.
        if(a.ground)p.cred=max(500,int(p.cred));
        put(f,p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
            A v=p;v.cred=1000;put(f+i,v);
        }
        if(a.drift){
            int n=max(1,air?a.bar:0);
            for(int i=1;i<=n;i++){
                if(at(x,f-i).inside)break;
                if(!air&&before+667<1000)break;
                A v=p;v.cred=air?1000:before+667-1000;
                if(at(x,f-i).ground)v.cred=max(500,int(v.cred));
                put(f-i,v);
            }
        }
    }
    void begin(int x,int f,int source,A p){
        int ago=(p.clk&15)-1,t=min(11,ago+1);
        auto &a=at(x,f);
        bool active=!normal(source);
        bool floor=!a.barb&&a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.sr);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        if(v.hot)v.hot--;
        if(v.lease)v.lease--;
        if(v.late)v.late--;
        if(v.attack)v.attack--;
        v.grace=last;v.clk=t+1;
        v.fall=min(240,int(p.fall)+16);
        if(locked(source)||up(source)||diag(source)||stuck(source)||source==2)v.fall=16;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.fall=0;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}
            plan(x,f,2,c,false);
        }
        if(source==2){
            auto b=v;b.fall=0;b.clk=2+16*int(charge);
            b.r=max(170,int(v.r));b.l=max(170,int(v.l));
            plan(x,f,13,b);
            // F4: down-diagonal, straight down, horizontal including
            // a possible flattening of the diagonal at take-off.
            b.r=max(205,scale(v.r));b.l=max(205,scale(v.l));
            b.fall=170;b.leg=1;plan(x,f,25,b);
            b.l=b.r=0;b.fall=240;b.leg=2;plan(x,f,25,b);
            b.r=max(240,a.ground?scale(v.r):int(v.r));
            b.l=max(240,a.ground?scale(v.l):int(v.l));
            b.fall=0;b.leg=0;plan(x,f,25,b);
            b.r=b.l=0;b.clearWall();b.attack=17;
            plan(x,f,3,b);
        }else if(active&&age(source)<10){
            A b=v;
            if(flat(source)){b.fall=p.fall;}
            b.clk+=16*int(charge);
            plan(x,f,source+1,b,flat(source)&&!p.leg);
        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                auto cut=[&](A h,int v){
                     if(tick<=145)return h;

                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };
                if(tick<=12)plan(x,f,49+charge,z,false);
                int k=rate(source);
                if(hot(source)){
                    if(tick<=145)plan(x,f,23+charge,z,false);
                    // -160 ... -130 -> at least 105.007, or a new action.
                    A d=cut(z,source>=51?240:170);
                    if(!(mode&4194304))plan(x,f,49+charge,d,false);
                    plan(x,f,tier(7,charge),d,false);
                }else{
                    int lo=(k<=3&&a.near)?0:max(0,k-1);
                    int hi=(k<=3&&a.near)?3:k;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    if(p.lease&&k<7)plan(x,f,tier(7,charge),z,false);
                    if(p.lease&&k<=3)plan(x,f,tier(4,charge),z,false);
                    if(k<=3&&a.near){
                        A h=z;h.r=h.l=160;plan(x,f,49+charge,h,false);
                        h.hot=h.late=h.attack=h.grace=0;h.lease=12;h.r=h.l=205;
                        plan(x,f,tier(7,charge),h,false);
                    }
                }
                if(p.hot){
                    A h=cut(z,170);h.late=h.attack=h.lease=0;
                    plan(x,f,23+charge,h,false);
                }
                if(p.late){
                    A h=cut(z,240);h.late=max(1,int(h.late));h.hot=h.lease=0;
                    plan(x,f,51+charge,h,false);
                }
            }
        }
        if((p.attack&&a.wall)||(mode&8)){
            A z=c;z.fall=0;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,false);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||(flat(source)&&!p.leg));
        if(canL||canR||launch||align){
            int fixed=(active&&launch?260:205);
            A z=c;z.fall=0;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));
            plan(x,f,35+charge,z,align);
            if(active&&launch){
                z.r=z.l=325;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            z.down=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=z.down=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void advance(){
        tick++;
        if(mode&16)start.all();
        start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,24>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la>>a.fall>>a.down>>a.leg){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<316,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                start.add(old,pre);advance();
                auto v=start.m[k];
                if((normal(q)||flat(q))&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&start.m[ix].leg==a.leg&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }
                if((y<=5?!tops[x]:!a.le(v)||v.leg!=a.leg)){
                    cerr<<"sample "<<m.room<<" t="<<t<<" prev "<<old%W<<" "<<old/W%Y<<" "<<old/N<<" now "<<x<<" "<<y<<" "<<q<<" after "<<checks<<endl;
                    print(pre);print(a);print(v);exit(5);
                }
                checks++;
                start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
};
~~~~~~

<a id="src-wide-split-cpp"></a>
## wide-split.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Meter {
    int a=0,b=0,c=0,e=0,f=0,s=0,k=0,j=0,stop=0,sky=0,d=0,end=0,lid=0,ridge=0,west=0,gate=0,low=0,step=0;
    int front=4000,summit=4000,high=0,apex=0,speed=0;
    long long load=0;
    bool test=false;
    void note(int& x){if(!x)x=d;}
    bool charge(int x,int h,int stage,A p){
        if(!d||test)return false;
        if(x<3428||x>3748)note(lid);
        if(x<=3571&&h>=2616)note(ridge);
        if(x<=3452&&h>=2600)note(west);
        if(!stage&&h>sky)return true;
        if(h>=2674){note(gate);return true;}
        if(stage)return false;
        if(x>=3453&&d>91)return true;
        if(h>=2520)front=min(front,x);
        if(x<=3700)a=max(a,int(p.l));
        if(x<=3652)b=max(b,int(p.l));
        if(x<=3571)c=max(c,int(p.l));
        if(x<=3452)e=max(e,int(p.l));
        if(x<=3571&&p.pad[2])f=max(f,int(p.pad[2]));
        if(x<=3452&&p.pad[2])s=max(s,int(p.pad[2]));
        if(x<=3452&&p.pad[1]>185)k=max(k,h);
        if(x<=3452&&p.pad[1]>235)j=max(j,h);
        if(x<=3452)apex=max(apex,h);
        if(h>=2616)summit=min(summit,x);
        high=max(high,h);
        speed=max(speed,int(p.l));
        if(h<2507&&d>0)note(low);
        return false;
    }
}o;
static bool margin(int,int){return false;}
static bool hit(int stage,int k,A p){
    return o.charge(k%W+3408,2704-k/W%Y,stage,p);
}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.lid);}
static void offer(Game& g,int x,int h,int v){
    int i=x-3408,f=2704-h;
    if(g.at(i,f).inside)return;
    for(int q=1;q<=78;q++){
        if(35<=q&&q<=58)continue;
        A z{};
        z.r=INF;z.l=v;z.pad[2]=12;z.pad[1]=185;z.pad[3]=16;z.pad[4]=power;z.grace=5;z.attack=18;z.saveL(v);z.saveR(INF);
        z.rx=z.lx=z.cred=z.down=1000;
        z.clk=q==1?12:17+age(q);
        if(q==1)z.fall=240;
        auto put=[&](){g.start.add(adr(i,f,q),z);o.load++;};
        put();
        if(flat(q)){
            z.leg=1;z.fall=170;put();z.leg=2;z.fall=240;put();
        }
    }
}
int hiLaunch=0;
static int issue(Game& g,ifstream& stream,bool apply,int ceiling){
    int count=0;stream.read((char*)&count,4);
    require(bool(stream)&&count>=0&&count<1000000,"packet size");
    for(int j=0;j<count;j++){
        int key;stream.read((char*)&key,4);
        uint16_t a[5];stream.read((char*)a,10);
        require(bool(stream),"row");
        if(!apply)continue;
        int u=key/3/80,x=u/160+3720,y=u%160+2507,q=key/3%80,leg=key%3;
        if(y>ceiling)continue;
        int i=x-3408,f=2704-y;
        require(x<=3748&&y<=2666&&!g.at(i,f).inside&&q>=1&&q<=78,"column");
        A v{};v.r=INF;v.l=a[0];
        v.saveL(a[1]);v.saveR(INF);
        v.clk=q==1?a[2]:17+age(q);
        v.grace=a[3];v.attack=a[4];v.leg=leg;
        if(leg)v.fall=leg==1?170:240;
        v.rx=v.lx=v.cred=v.down=1000;v.pad[2]=12;v.pad[1]=185;v.pad[3]=16;v.pad[4]=power;
        g.start.add(adr(i,f,q),v);++hiLaunch;
    }
    return count;
}
int main(int argc,char**argv){
    require(argc==5,"map dates mode [probe]");
    ifstream s(argv[1]);Map m,nextMap;m.read(s);nextMap.read(s);
    auto p=make_unique<Game>(m,126,atoi(argv[3]));auto&g=*p;
    ifstream slips(argv[4],ios::binary);
    int at=0;
    g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.swept.exact=g.prepared.exact=true;
    ifstream a(argv[2]);int n,h,v;
    while(a>>n>>h>>v>>o.sky>>power){
        o.d=0;
        int hmax=h-2573;
        require(hmax>=0&&hmax<=64,"stroke");
        g.m=n<71?m:nextMap;
        g.m.rise=hmax;
        require(g.m.crumble.size()==(n<71?65:66),"domain");
        g.m.crumble.erase(g.m.crumble.end()-65,g.m.crumble.end());
        for(int shift=0;shift<=hmax;shift++)g.m.crumble.push_back(Box{328,144-shift,16,32});
        g.layout();
        while(at<n-1){
            at++;
            issue(g,slips,at==n-1,h);
        }
        if(v>0)for(int x=3720;x<=3748;x++)for(int y=2507;y<=h;y++)offer(g,x,y,v);
        o.a=o.b=o.c=o.e=o.f=o.s=o.k=o.j=0;
        o.d=n;g.advance();
        cout<<n<<' '<<o.ridge<<' '<<o.west<<' '<<o.gate<<' '<<o.lid<<' '<<o.low<<' '<<o.front<<' '<<o.summit<<' '
            <<o.high<<' '<<o.apex<<' '<<o.speed<<' '<<o.load<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<' '<<hiLaunch<<' '<<o.a<<' '<<o.b<<' '<<o.c<<' '<<o.e<<' '<<o.f<<' '<<o.s<<' '<<o.k<<' '<<o.j<<endl;
        if(o.gate)break;
    }
}
~~~~~~

<a id="src-wide-split-inc"></a>
## wide-split.inc

[回到本节](README.md)

~~~~~~cpp
// Baton: permissive time-indexed controller, based on Stride.
// Every price is independent of witness inputs. The old branch that
// dropped a live varJumpSpeed on F0 is available as a negative control.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
#include <smmintrin.h>
using namespace std;

static void require(bool yes,const char* why){if(!yes){cerr<<why<<endl;exit(3);}}
static int power=0;
constexpr int W=360, Y=328, LO=4, HI=356, N=Y*W, Q=484, INF=32767;
// q=0,1 normal incl Climb without/with stock; q=2 F0; q=3..12 U; q=13..22 diagonally up.
// 23/24 hot WB or spring; 25..34 other dashes. 35..48: launch/recent
// jump up to age 6; 49..56: launch/recent hyper up to age 3.
bool up(int q){return q>=3&&q<=12;}
bool diag(int q){return q>=13&&q<=22;}
bool flat(int q){return q>=25&&q<=34;}
bool hot(int q){return q==23||q==24||q==51||q==52;}
bool stuck(int q){return q>=59;}
bool normal(int q){return q<2||hot(q)||(q>=35&&q<59);}
bool locked(int q){return (q>=35&&q<59)||hot(q);}
bool stock(int q){return q==1||q==24||(q>=35&&q<59&&q%2==0);}
int rate(int q){return q>=49||hot(q)?7:q>=35?7-(q-35)/2:0;}
int tier(int k,bool full){return k==0?int(full):35+2*(7-k)+int(full);}
int age(int q){return stuck(q)?1+(q-59)%10:q==2?0:q>=25?q-24:(q-3)%10+1;}
int adr(int x,int f,int q=0){return (q*Y+f)*W+x;}
int cap(int u){return u>2400?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>2400?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    uint16_t fall,down,leg,pad[5];
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?sr2:0;sr2=right?sr3:0;sr3=right?sr4:0;sr4=0;
        sl=left?sl2:0;sl2=left?sl3:0;sl3=left?sl4:0;sl4=0;
    }
    // clk=1+min(11,age), plus 16 if a phase still in Dash has charge.
    bool grow(A t){
        struct Pair{__m128i x,y,z;};
        const auto a=bit_cast<Pair>(*this),b=bit_cast<Pair>(t);
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),176);
        auto e=_mm_max_epu16(a.y,b.y);
        auto f=_mm_max_epu16(a.z,b.z);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        change=_mm_or_si128(change,_mm_xor_si128(a.z,f));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e,f});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==48 && offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11);
A combine(A a,A b){a.grow(b);return a;}
static bool hit(int,int,A);
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static void bump(int f);
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j>=79&&(j<145||j>=165))return 1;if(j<79)return j;if(j>=165)return (j-165)%2;if(j>=145)return 25+(j-145)%10;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
struct Table{
    int stage=0;
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        int hq=key/N;
        if(normal(hq)&&p.pad[1]>235){
            constexpr int limit=325;
            if(max({p.l,p.sl,p.sl2,p.sl3,p.sl4})>limit){
                A cold=p;
                cold.pad[1]=235;
                add(key,cold);
                for(auto u:{&p.l,&p.sl,&p.sl2,&p.sl3,&p.sl4})*u=min(limit,int(*u));
            }
        }
        if(hit(stage,key,p))return;
        arc++;
        int k=key/N;require(k<53||k>=59,"reserved tier");
        if(flat(k)){
            require(p.leg<=2,"leg");
            if(p.leg)key=key%N+N*(145+(p.leg-1)*10+k-25);
        }else p.leg=0;
        if(normal(k)){
            p.clk=min(12,int(p.clk));p.fall=240;
            int marker=p.pad[0]?1+p.pad[0]:int(p.grace>0);
            require(p.pad[1]<=290&&p.pad[3]<=16&&p.pad[4]<=130,"witness budget");
            int bin=(p.pad[1]>120)+(p.pad[1]>185)+(p.pad[1]>235);
            int ix=79+p.clk-1+12*marker+96*bin;
            if(ix>=145)ix+=20;
            require(ix<Q&&p.pad[0]<=6&&p.clk>=1,"jump lock");
            key=key%N+N*ix;
        }
        auto &u=m[key];
        bool unseen=testing&&!u.clk;
        if(u.grow(p)){
            if(unseen)touched.push_back(key);
            revised++;
            if(!queued[key]){queued[key]=1;list.push_back(key);}
        }
    }
    void clear_test(){
        for(int k:touched){m[k]={};queued[k]=0;}
        touched.clear();list.clear();
    }
    void all(){
        list.clear();
        for(int i=0;i<int(m.size());++i)if(m[i].clk){
            list.push_back(i);queued[i]=1;
        }
    }
    template<class F> void drain(F op){
        for(int i:list){
            queued[i]=0;
            int x=i%W,f=(i/W)%Y,q=unpack(i/N);
            op(x,f,q,m[i]); if(exact)m[i]={};
        }
        list.clear();
    }
};
struct Box{int x,y,w,h;
    bool hits(int X,int F,int k) const{return x<X+4&&X-4<x+w&&y<F&&F-k<y+h;}
};
struct Map{
    int rise=64;
    int room,bx,by,left,right,foot,sx,sy,gx,gy;
    vector<Box> plates,spikes,springs,crumble;
    array<string,47> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==51,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
        if(rise<32&&x>324&&x<348&&f>144&&f-h<176-rise)return true;
        for(int y=(f-h+24)/8;y<=(f-1+24)/8;y++)
            for(int i=(x-4+24)/8;i<=(x+3+24)/8;i++)if(tiles[y][i]=='1')return true;
        return false;
    }
    bool plate(int x,int f,int h)const{
        for(auto &b:plates)if(b.hits(x,f,h))return true;
        return false;
    }
    bool onPlate(int x,int f)const{
        for(auto &b:plates)if(b.y==f&&b.hits(x,f+1,6))return true;
        return false;
    }
    bool bot(int x,int f)const{return rock(x,f+1,6)||onPlate(x,f);}
    bool spike(int x,int f)const{
        for(auto &b:spikes)if(b.hits(x,f,6))return true;
        return false;
    }
};
struct Cell{
    int xl=0,xr=0;
    bool barb=false;bool threeR=false,threeL=false,edge=false,inside=false,stand=false,ground=false,charge=false,
         wall=false,right=false,left=false,blockedR=false,blockedL=false,mayR=false,mayL=false,
         slip=false,optional=false,spring=false,snap=false,drift=false;
    int bar=0; bool lip=false,near=false;
    unsigned corner=0;
};
struct Game{
    Map m;
    vector<Cell> cells;
    Table start,prepared,swept;
    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){layout();}
    void layout(){
        cells.assign(N,Cell{});
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=a.ground;
            for(auto b:m.spikes)if(y==b.y+3&&b.hits(x,y,6)&&!(mode&512))a.barb=true;
            a.blockedR=m.rock(x+1,y,6);
            a.blockedL=m.rock(x-1,y,6);
            a.mayR=(!a.stand&&m.rock(x+1,y,11))||a.blockedR;
            a.mayL=(!a.stand&&m.rock(x-1,y,11))||a.blockedL;
            a.xl=a.blockedL||x==LO?x:at(x-1,y).xl;
            for(int s:{y-1,y})if(m.bot(x,s)||m.rock(x,s,11)){
                    for(int i=-4;i<=4;i++)if(!m.bot(x+i,s))a.slip=true;
                }
                // Corrections that finish here vertically can originate
            // in contact with a ceiling at this very height.
            for(int i=1;i<=5;i++){
                a.left|=m.rock(x-i,y,a.stand?6:11);
                a.right|=m.rock(x+i,y,a.stand?6:11);
            }
            a.wall=a.left||a.right;
            a.threeR=m.rock(x+3,y,a.stand?6:11);
            a.threeL=m.rock(x-3,y,a.stand?6:11);
            for(int h:{6,11})if(m.rock(x,y,h)&&!m.rock(x,y+1,h)){
                for(int d:{-1,1})for(int j=1;j<=5;j++)if(!m.rock(x+d*j,y,h)){
                    a.corner|=1u<<(d*j+5);break;
                }
            }
            for(int i=0;i<4;i++)a.snap|=m.bot(x,y+i);
            a.drift=m.plate(x,y,11);
            for(auto &z:m.plates)if(z.hits(x,y,11)&&y<=z.y+6)a.bar=max(a.bar,y-z.y);
            for(auto &z:m.springs)if(z.hits(x,y,11))a.spring=true;
            for(auto &z:m.crumble){
                a.threeR|=z.hits(x+3,y,11);
                a.threeL|=(x>=z.x+z.w+4&&z.hits(x-3,y,11));
                for(int i=1;i<=5;i++){
                    a.left|=(x>=z.x+z.w+4&&z.hits(x-i,y,11));
                    a.right|=z.hits(x+i,y,11);
                }
                a.wall=a.left||a.right;
                if(z.hits(x,y-1,11))a.optional=true;
                if(x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y-5&&y<=z.y+z.h+15)a.lip=true;
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
                if(y<=z.y&&y>=z.y-3&&z.hits(x,z.y+1,6))a.snap=true;
                if((y==z.y||y==z.y+1)&&z.hits(x,z.y+1,6))a.slip=true;
                for(int h:{6,11}){
                    if(!z.hits(x,y,h)){
                        if(z.hits(x+1,y,h))a.mayR=a.lip=true;
                        if(z.hits(x-1,y,h))a.mayL=a.lip=true;
                    }
                    if(z.hits(x,y,h)&&!z.hits(x,y+1,h))a.corner=2047;
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+19)
                        a.corner=2047;
                }
            }
        }
        for(int y=0;y<Y;y++)for(int x=HI;x>=LO;x--){
            auto &a=at(x,y);
            if(y>3&&y<Y-4)for(int k=-3;k<=3;k++)
                for(int j=max(LO,x-5);j<=min(x+5,HI);j++)
                    if(at(j,y+k).wall)a.near=true;
            a.xr=a.blockedR||x==HI?x:at(x+1,y).xr;
        }
        // Ignore every possible slat/spring band when pricing the
        // remaining vertical distance to the socket. No x cost here.
        for(int f=5;f<Y;f++){
            int d=f-5;
            for(auto &s:m.plates)d-=clamp(f-(s.y-2),0,20);
            for(auto &s:m.springs)d-=clamp(f-(s.y-3),0,22);
            ceiling[f]=max(0,(d*1000-1000+4000)/4001);
        }
    }
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        if(margin(x,f))return;
        if(f>m.sy)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(normal(q)){
            p.clk=min(12,int(p.clk));p.cred=max(500,int(p.cred));p.down=1000;
            p.fall=240;
            if(at(x,z-1).stand||at(x,z).optional)p.pad[0]=0;
        }
        start.add(adr(x,z,q),p);
    }
    void rise(int x,int f,int q,A p){
        submit(x,f,q,p);
        auto &a=at(x,max(0,f));
        if(a.spring){
            A b=p;
            b.r=b.l=0;b.pad[0]=0;b.pad[1]=185;b.pad[3]=16;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2835:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        if(normal(q))gain=(1000*p.pad[1]+59)/60+1;
        int u=gain+p.cred;
        int down=p.down+((q<2||flat(q))?((1000*p.fall+59)/60+2):0);
        if(normal(q))down=p.pad[0]?0:5002;
        int y0=f-u/1000,y1=f+down/1000;
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            v.down=min(1000,down+(f-y)*1000);
            if(a.stand||at(x,max(0,y-1)).stand||a.ground||a.slip||a.corner)v.down=1000;
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
            int riseMin=up(q)?4:diag(q)?2:hot(q)?1:locked(q)&&rate(q)>=5?1:0;
            if(normal(q))riseMin=p.pad[0]>=4?1:0;
            if((riseMin>0||(mode&2097152))&&f-y<riseMin&&!at(x,max(0,y-1)).stand&&!a.optional&&!a.inside)continue;
            if(over){
                A c=v;c.cred=max(500,int(c.cred));
                for(auto b=a.corner;b;b&=b-1)rise(clamp(x+countr_zero(b)-5,LO,HI),y,q,c);
            }
            if(under){v.cred=max(500,int(v.cred));v.rx=v.lx=1000;}
            if(under)for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
            else if(!a.inside)rise(x,y,q,v);
        }
        if((flat(q)&&p.leg==0)||stuck(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
            corrected.down=1000;
            corrected.rx=corrected.lx=1000;
            if(b.mayR)corrected.r=max(p.r,p.sr);
            if(b.mayL)corrected.l=max(p.l,p.sl);
            if(b.lip&&(b.mayR||b.mayL))for(int i=x-1;i<=x+1;i++)for(int j=f-4;j<=f+4;j++)
                rise(clamp(i,LO,HI),j,q,corrected);
            // Horizontal wall correction: dy<=4 instead of normal
            // vertical motion. Failed vertical prealignment permitted.
            for(int d:{-1,1})if(d<0?b.mayL:b.mayR)
                for(int h:{6,11})if(!m.rock(x,f,h)&&m.rock(x+d,f,h))
                    for(int v:{-1,1})for(int i=1;i<=4;i++){
                        int y=f+v*i;
                        if(m.rock(x+d,y,h)||!m.rock(x+d,y-v,h))continue;
                        int k=f;
                        while(k!=y&&!m.rock(x,k+v,h)&&!(v>0&&m.onPlate(x,k)))k+=v;
                        int z=m.rock(x+d,k,h)?x:clamp(x+d,LO,HI);
                        A t=corrected;t.clearWall();rise(z,k,q,t);
                    }
        }
    }
    void sweep(int x,int f,int q,A p){
        auto &o=at(x,f);
        if(q==2||up(q)||(stuck(q)&&q<69)){swept.add(adr(x,f,q),p);return;}
        int l=o.xl,r=o.xr;
        int east=p.rx+reach(p.r),west=p.lx+reach(p.l);
        if(!(mode&1)){l=max(l,x-west/1000);r=min(r,x+east/1000);}
        eastern(x,f,east/1000,r);
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            if(tick>5&&!(mode&8388608)&&e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(tick>5&&!(mode&8388608)&&e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            if(tick>10&&!(mode&131072)){
                if(e<0&&!a.mayL){
                    v.sr=min<int>(205,v.sr);v.sr2=min<int>(205,v.sr2);v.sr3=min<int>(205,v.sr3);v.sr4=0;
                }
                if(e>0&&!a.mayR){
                    v.sl=min<int>(205,v.sl);v.sl2=min<int>(205,v.sl2);v.sl3=min<int>(205,v.sl3);v.sl4=0;
                }
            }
            if(e>=0&&a.mayR){
                v.saveR(p.r);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedR)v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.saveL(p.l);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedL)v.l=p.l;
            }
            swept.add(adr(i,f,q),v);
        }
    }
    void plan(int x,int f,int q,A p,bool air=true){
        auto &a=at(x,f);

        if(a.snap||a.drift||a.stand)p.down=1000;
        auto put=[&](int y,A u){prepared.add(adr(x,y,q),u);};
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
        int before=p.cred;
        if(a.drift)p.cred=air?1000:min(1000,before+667);
        // If MoveVExact(3) hits the first pixel it may zero a positive
        // residue without changing the physical coordinate.
        if(a.ground)p.cred=max(500,int(p.cred));
        put(f,p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
            A v=p;v.cred=1000;put(f+i,v);
        }
        if(a.drift){
            int n=max(1,air?a.bar:0);
            for(int i=1;i<=n;i++){
                if(at(x,f-i).inside)break;
                if(!air&&before+667<1000)break;
                A v=p;v.cred=air?1000:before+667-1000;
                if(at(x,f-i).ground)v.cred=max(500,int(v.cred));
                put(f-i,v);
            }
        }
    }
    void begin(int x,int f,int source,A p){
        int ago=(p.clk&15)-1,t=min(11,ago+1);
        auto &a=at(x,f);
        bool active=!normal(source);
        bool floor=!p.pad[0]&&!a.barb&&a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
        charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.sr);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        v.hot=v.late=0;if(v.pad[0])--v.pad[0];
        if(v.pad[2])--v.pad[2];
        if(x>=312){v.pad[2]=12;v.pad[4]=power;}
        int lift=x>=312?power:(p.pad[2]?int(p.pad[4]):0);
        if(!v.pad[2])v.pad[4]=0;
        // Releasing Climb with a full vertical lift, or inheriting lift on departure.
        if(v.pad[3])--v.pad[3];
        v.pad[1]=max({120,45+lift,int(p.pad[1])-(p.pad[3]?0:14)});
        if(v.lease)v.lease--;
        if(v.late)v.late--;
        if(v.attack)v.attack--;
        v.grace=last;v.clk=t+1;
        v.fall=min(240,int(p.fall)+16);
        if(locked(source)||up(source)||diag(source)||stuck(source)||source==2)v.fall=16;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.pad[0]=0;c.fall=0;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}
            plan(x,f,2,c,false);
        }
        if(source==2){
            auto b=v;b.fall=0;b.clk=2+16*int(charge);
            b.r=max(170,int(v.r));b.l=max(170,int(v.l));
            plan(x,f,13,b);
            // F4: down-diagonal, straight down, horizontal including
            // a possible flattening of the diagonal at take-off.
            b.r=max(205,scale(v.r));b.l=max(205,scale(v.l));
            b.fall=170;b.leg=1;plan(x,f,25,b);
            b.l=b.r=0;b.fall=240;b.leg=2;plan(x,f,25,b);
            b.r=max(240,a.ground?scale(v.r):int(v.r));
            b.l=max(240,a.ground?scale(v.l):int(v.l));
            b.fall=0;b.leg=0;plan(x,f,25,b);
            b.r=b.l=0;b.clearWall();b.attack=17;
            plan(x,f,3,b);
        }else if(active&&age(source)<10){
            A b=v;
            if(flat(source)){b.fall=p.fall;}
            b.clk+=16*int(charge);
            plan(x,f,source+1,b,flat(source)&&!p.leg);
        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                plan(x,f,1,z,false);
            }
        }
        if((p.attack&&a.wall)||(mode&8)){
            A z=c;z.pad[0]=6;z.pad[1]=160+lift;z.pad[3]=16;z.fall=0;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,false);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||(flat(source)&&!p.leg));
        if(canL||canR||launch||align){
            int fixed=(active&&launch?260:205);
            A z=c;z.fall=0;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));
            if((x&7)==4&&!grace&&!align&&p.sl>p.l){
                int u=max({fixed,int(v.l)-base,int(p.l)+49-base});
                z.l=min(int(z.l),cap(u));
            }
            z.pad[0]=6;z.pad[1]=105+lift;z.pad[3]=13;plan(x,f,35+charge,z,align);
            if(active&&launch){
                z.r=z.l=325;z.pad[0]=0;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.pad[0]=0;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            z.down=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=z.down=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void advance(){
        tick++;
        if(mode&16)start.all();
        start.drain([&](int x,int f,int q,A a){
            begin(x,f,q,a);
            if(x>=324&&f>=80&&f<=191)
                for(int j=1;j<=4;j++)if(!at(x,f-j).inside){
                    A v=a;v.cred=v.down=1000;
                    begin(x,f-j,q,v);
                }
        });
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,24>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la>>a.fall>>a.down>>a.leg){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<316,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                start.add(old,pre);advance();
                auto v=start.m[k];
                if((normal(q)||flat(q))&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&start.m[ix].leg==a.leg&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }
                if((y<=5?!tops[x]:!a.le(v)||v.leg!=a.leg)){
                    cerr<<"sample "<<m.room<<" t="<<t<<" prev "<<old%W<<" "<<old/W%Y<<" "<<old/N<<" now "<<x<<" "<<y<<" "<<q<<" after "<<checks<<endl;
                    print(pre);print(a);print(v);exit(5);
                }
                checks++;
                start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
};
~~~~~~
