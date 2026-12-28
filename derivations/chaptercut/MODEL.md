# chaptercut · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[ChapterCut.lean](ChapterCut.lean)

- [check.py](#src-check-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Global first-discovery cut. No fixed route, adjacent-room assumption or
physics speed cap. Compare against the original map exported a second way."""
import argparse,collections,hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'optimality/upseam'))
from upseam import EXE,REPO,read,need,wslpath
SAVED=ROOT/'game/map/Celeste_1-ForsakenCity_A.json'
def digest(x):return hashlib.sha256(x).hexdigest()
def source_basis():
    directory=ROOT.parents[1]/'local/kb_views/<local-view>/reference/celeste-source/Celeste'
    # Pin the named vanilla-to-cut interfaces. These guards make version
    # drift visible; they are not a substitute for the argument in README.
    guards={
     'Level':['if (player.Top >= (float)bounds.Top && player.Bottom < (float)bounds.Bottom',
              'NextLevel(player.Center - Vector2.UnitY * 12f, -Vector2.UnitY)',
              'player.Left = bounds.Left;','player.Right = bounds.Right;',
              'cameraAt = Calc.Approach(cameraAt, 1f, Engine.DeltaTime / NextTransitionDuration)',
              'public float NextTransitionDuration = 0.65f;','Session.Level = next.Name;',
              'if (!TimerStarted && !InCutscene)','if (!Completed && TimerStarted)',
              '!Transitioning && Wipe == null','Session.FirstLevel = false;','Engine.TimeRate = 1f;',
              'new Player(Session.RespawnPoint.Value, spriteMode)'],
     'MapData':['return GetAt(position);','if (level.Check(at))'],
     'LevelData':['at.X >= (float)Bounds.Left','at.Y < (float)Bounds.Bottom'],
     'Player':['InControl && !Dead && StateMachine.State != 9 && EnforceLevelBounds',
               'GoldenStrawberryEntryLevel = goldenStrawb.ID.Level'],
     'HeartGem':['area.Mode != AreaMode.Normal || area.ID == 9'],
     'EventTrigger':['case "end_city":','new CS01_Ending(player)'],
     'CS01_Ending':['level.RegisterAreaComplete();'],
     'Cassette':['level.Session.RespawnPoint = level.GetSpawnPoint(nodes[1]);','player.StartCassetteFly(nodes[1], nodes[0]);'],
     'ForsakenCitySatellite':['new HeartGem('],
     'ChangeRespawnTrigger':['GetSpawnPoint(Target)','session.RespawnPoint = Target;'],
     'LevelExit':['GoldenStrawberryEntryLevel'],
     'NPC01_Theo':['Level.StartCutscene(','Level.EndCutscene();'],
     'GoldBerryCollectTrigger':['public class GoldBerryCollectTrigger : Trigger'],
     'Strawberry':['if (player.CollideCheck<GoldBerryCollectTrigger>() || (Scene as Level).Completed)']}
    result={}
    for n,terms in guards.items():
        p=directory/(n+'.cs');s=p.read_text(encoding='utf-8-sig')
        need(all(t in s for t in terms),('review source bridge for',n,[t for t in terms if t not in s]))
        result[n]=digest(p.read_bytes())
    return result
def graph(m,cap=None):
    rr=sorted(m['rooms'],key=lambda a:a['name']);n=len(rr)
    def over(a,b,k,w):return a[k]<b[k]+b[w] and b[k]<a[k]+a[w]
    def ygap(a,b):return max(0,a['y']-(b['y']+b['height']),b['y']-(a['y']+a['height']))
    def edge(a,b):return over(a,b,'y','height') or (over(a,b,'x','width') and (cap is None or ygap(a,b)<=cap))
    ids=[r['name'] for r in rr];s=ids.index('1');end=ids.index('end');dist={s:0};parent={s:None};q=collections.deque([s])
    while q:
        u=q.popleft()
        for v in range(n):
            if u!=v and edge(rr[u],rr[v]) and v not in dist:
                dist[v]=dist[u]+1;parent[v]=u;q.append(v)
    need(len(dist)==n,'disconnected supergraph')
    path=[end]
    while path[-1]!=s:path.append(parent[path[-1]])
    path=[ids[i] for i in path[::-1]]
    for i in range(n):
        for j in range(n):
            if edge(rr[i],rr[j]):need(dist[j]<=dist[i]+1,'bad global potential')
    return rr,[dist[i] for i in range(n)],s,end,path,[ids[i] for i in range(n) if i!=end and edge(rr[i],rr[end])]
def make():
    m=read(SAVED);rr,d,s,e,p,prev=graph(m);n=len(rr)
    need(m['sid']=='Celeste/1-ForsakenCity' and m['side']=='A' and n==38,'different map')
    sq=lambda r:[r[k] for k in ('x','y','width','height')]
    endings=[(r['name'],z['attrs']['event']) for r in rr for z in r['triggers'] if z['type']=='eventTrigger']
    need(endings==[('end','end_city')],'more completion triggers')
    sp=[(r['name'],x,y) for r in rr for x,y in r['spawns']]
    need(all(r['x']<=x-4 and x+4<=r['x']+r['width'] and r['y']<=y-11 and y<r['y']+r['height']
             for r in rr for x,y in r['spawns']),'respawn outside room')
    need(all(r['spawns'] for r in rr),'missing respawn')
    arrivals=[r['name'] for r in rr if r['name']!='end' and
              max(r['y'],rr[e]['y'])<min(r['y']+r['height'],rr[e]['y']+rr[e]['height'])]
    need(not arrivals and prev==['10a','12a','9b','9c'],'end overlap changed')
    # Heart/optional script, cassette, NPC and golden restart provenance.
    special={}
    for r in rr:
        for x in r['entities']:
            if x['type'] in ('goldenBerry','memorialTextController','cassette','npc','birdForsakenCityGem'):
                special.setdefault(x['type'],[]).append([r['name'],x])
    gp=graph(m,140)
    report=dict(mapSHA=digest(SAVED.read_bytes()),sourceBasis=source_basis(),rooms=n,spawns=len(sp),
                types=sorted({z['type'] for r in rr for z in r['entities']}),
                triggerTypes=sorted({z['type'] for r in rr for z in r['triggers']}),
                special=special,firstDoorPotential=dict(zip([r['name'] for r in rr],d)),
                relaxedPath=p,relaxedNeighborsOfEnd=prev,requiredFirstDiscoveries=d[e],
                non12aUpwardRiseStrictlyGreaterIfPreviousTopClamped={
                    r['name']:r['y']-(rr[e]['y']+rr[e]['height'])-36 for r in rr
                    if r['name'] in prev and r['name']!='12a'},
                conservativeInteriorUpdatesEach=37,chapterLower=d[e]*37,
                conditionalOnly_verticalGap140=dict(doors=gp[1][gp[3]],path=gp[4],endSources=gp[5]))
    code=('''/- Generated from the original 1A map. No route list or velocity cap. -/
import End52
namespace ChapterCut
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
structure Box where
  x : Int
  y : Int
  w : Int
  h : Int
def rect : Array Box := #['''+
          ',\n'.join('⟨'+','.join(map(str,sq(r)))+'⟩' for r in rr)+'''\n]
def fee : Array Nat := #['''+','.join(map(str,d))+''']
abbrev Room := Fin '''+str(n)+'''
def getR (i : Room) : Box := rect[i.val]'(by decide +revert)
def pot (i : Room) : Nat := fee[i.val]'(by decide +revert)
def edge (a b : Room) : Bool := Id.run do
  let p := getR a
  let q := getR b
  return (p.x < q.x+q.w && q.x < p.x+p.w) ||
         (p.y < q.y+q.h && q.y < p.y+p.h)
theorem step : ∀ a b : Room, edge a b = true → pot b ≤ pot a+1 := by decide
def start : Room := ⟨'''+str(s)+''',by decide⟩
def finish : Room := ⟨'''+str(e)+''',by decide⟩
theorem endpoints : pot start=0 ∧ pot finish=8 := by decide
-- hi is the maximum potential ever visited in the current valid attempt.
-- A free reload to ANY already visited room cannot grow that maximum.
inductive FirstVisits : Nat → Nat → Prop where
  | init : FirstVisits 0 0
  | back {n hi} : FirstVisits n hi → FirstVisits n hi
  | first {n hi} (a b : Room) : FirstVisits n hi → pot a ≤ hi →
      edge a b = true → FirstVisits (n+1) (max hi (pot b))
theorem budget {n hi} (z : FirstVisits n hi) : hi ≤ n := by
  induction z with
  | init => decide
  | back _ ih => exact ih
  | first a b _ par h ih =>
    have hb := step a b h
    omega
theorem globalCut {n hi paid} (z : FirstVisits n hi) (reached : pot finish ≤ hi)
    (interior : 37*n ≤ paid) : 296 ≤ paid := by
  have a := budget z
  have b := endpoints.2
  omega
-- Inverse one-update query. Centres can be half-integers, so use twice
-- their coordinates. Antecedent on previous height is EXPLICIT: no
-- claim here about arbitrary unbounded scripted displacement.
theorem requiredFinalRise {top prev2 now2 : Int} (bounded : 2*(top-24) ≤ prev2)
    (lookup : now2-24 < 2*(-3028)) : 2*(top+3028-36) < prev2-now2 := by omega
end ChapterCut
#print axioms ChapterCut.step
#print axioms ChapterCut.globalCut
''')
    return m,report,code
def check(write=False,export=True):
    m,d,code=make();env=dict(os.environ,PYTHONUTF8='1',PYTHONDONTWRITEBYTECODE='1')
    sp=spec_from_file_location('basecheck',ROOT/'optimality/endvalue/check.py');mod=module_from_spec(sp);sp.loader.exec_module(mod)
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        tmp=Path(t)
        if export:
            p=tmp/'new-map.json'
            subprocess.run(['wsl.exe','--exec','env','CELESTE_SIM_MAPS='+wslpath(REPO/'maps'),
                            wslpath(EXE),'map','Celeste/1-ForsakenCity','--side','A','--out',wslpath(p)],
                           capture_output=True,text=True,check=True,timeout=45)
            second=read(p)
            need({(a['name'],a['x'],a['y'],a['width'],a['height']) for a in m['rooms']}==
                 {(a['name'],a['x'],a['y'],a['width'],a['height']) for a in second['rooms']},'different native rectangle set')
            for r in m['rooms']:
                q=next(a for a in second['rooms'] if a['name']==r['name'])
                need(all(r[k]==q[k] for k in ('spawns','entities','triggers')),'different native scripts/spawns')
        src=HERE/'ChapterCut.lean';dest=HERE/'certificate.json'
        if write:src.write_text(code,encoding='utf-8');dest.write_text(json.dumps(d,indent=1)+'\n',encoding='utf-8')
        need(src.read_text(encoding='utf-8')==code and read(dest)==d,'changed certificate')
        env['LEAN_PATH']=t
        mod.lean(['-o',tmp/'End52.olean',ROOT/'optimality/end52/End52.lean'],env)
        print(mod.lean([src],env),end='')
    print('global projection doors',d['requiredFirstDiscoveries'],'interior paid updates',d['chapterLower'],
          'conditional 140px only',d['conditionalOnly_verticalGap140']['doors'])
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true');ap.add_argument('--no-export',action='store_true')
    a=ap.parse_args();check(a.write,not a.no_export)
~~~~~~
