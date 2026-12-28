# arcade6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Arcade.lean](Arcade.lean)

- [arc_logic.py](#src-arc-logic-py)
- [arc_receipts.py](#src-arc-receipts-py)
- [arc_test.py](#src-arc-test-py)
- [ArcLaw.lean](#src-arclaw-lean)
- [bridge8.py](#src-bridge8-py)
- [brine.py](#src-brine-py)
- [Budget.lean](#src-budget-lean)
- [canopy.py](#src-canopy-py)
- [cap6c.py](#src-cap6c-py)
- [cape.cpp](#src-cape-cpp)
- [coast.py](#src-coast-py)
- [delivery.py](#src-delivery-py)
- [dry.cpp](#src-dry-cpp)
- [dryb.py](#src-dryb-py)
- [entrydry.py](#src-entrydry-py)
- [gallery.py](#src-gallery-py)
- [lag.py](#src-lag-py)
- [pedestal.py](#src-pedestal-py)
- [sill.cpp](#src-sill-cpp)
- [tolls.py](#src-tolls-py)
- [vault.cpp](#src-vault-cpp)
- [vault8.py](#src-vault8-py)
- [verify_arcade.py](#src-verify-arcade-py)

<a id="src-arc-logic-py"></a>
## arc_logic.py

[回到本节](README.md)

~~~~~~python
"""Construct required heights backwards, then check the inequalities in Lean."""
from tolls import *
def target(w,f,b):
    if f:
        need(b<35,'post budget')
        return 1323000 if b==34 else 1451000
    if b<=33:return 1450000
    return 1328000 if w else (1322000 if b==34 else 1317000 if b==35 else 1304000)
def backward(w,f):
    lim=34 if f else 74
    out=[[target(w,f,0)]*12]
    for b in range(1,lim+1):
        def invert(k,a):
            z=out[-1][k]-a
            if not w:return z
            l,h=0,z
            while l+1<h:
                x=(l+h)//2
                if addPlate(x)>=z:h=x
                else:l=x
            need(addPlate(h)>=z>addPlate(h-1),'inverse')
            return h
        t=[invert(k+1,4001)for k in range(10)]
        t.append(invert(11,3170))
        t.append(min(t[-1],invert(0,0)))
        out.append([min(u,target(w,f,b))for u in t])
    return out
def demand(A,lo):
    # Reject <=lo-1, inclusive. Late spike and rescue windows
    # are truncated on their own calendars, not on chapter date.
    cuts=[]
    for k,v in A['profiles'].items():
        fee=A['offset'][k];price=lo-fee
        if price>0:
            for n,h,_,_,_ in v['cells']:
                b=price-n-1
                if b>=0:cuts.append([k,n,h,b])
    cuts.append(['late',0,1378,19])
    need(max(x[-1]for x in cuts)<=34,'post cap')
    return cuts
def fmt(t):
    return '[\n  '+',\n  '.join(json.dumps(r,separators=(',',':'))for r in t)+']'
def section(A):
    text=[part('Budget.lean')]
    ledger={};budget=A['joint']-1
    for w,f,key in [(False,True,'post'),(False,False,'lower'),(True,False,'higher')]:
        tab=backward(w,f)
        flags=('true'if w else'false')+' '+('true'if f else'false')
        text.append('def '+key+' : Rows := '+fmt(tab))
        text.append(f'theorem {key}Check : check {flags} {key} {len(tab)-1} = true := by decide')
        runs=[];hits=[]
        if f:
            for name,n,j,b in demand(A,budget+1):
                m=min(tab[b])
                need(m>1000*j,('inverse entry',name,n,j,b,m))
                runs.append((b,1000*j,[]))
                hits.append([name,n,j,b,m])
        else:
            for z in A['lift']:
                l=z['rows'][w]['reach']
                b=budget-z['fee'];base=l[0];tape=[]
                for i,v in enumerate(z['rate']):
                    need(l[i]<target(w,f,b-i),'earlier stop')
                    tape.append((v,l[i+1]))
                n=b-len(tape);m=min(tab[n])
                need(0<=n<=74 and m>l[len(tape)],('inverse hot',w,z['day'],n,m,l[len(tape)]))
                runs.append((b,base,tape))
                hits.append([z['day'],n,l[len(tape)],m])
        ledger[key]=hits
        def output(b,h,l):return f'({b},{h},{l})'
        name=key+'Tests'
        text.append(f'def {name} : List (Nat × Nat × Tape) := [\n  '+',\n  '.join(output(*t)for t in runs)+']')
        check=f'decide (a.1 ≤ {len(tab)-1}) && guardRun {flags} {key} a.2.2 a.1 a.2.1'
        text.append(f'theorem {key}Cuts : ({name}.all fun a => {check}) = true := by decide')
        text.append(f"""theorem {key}Price {{l : Tape}} {{n h b x : Nat}}
    (cin : (b,x,l) ∈ {name}) (a : h ≤ x)
    (t : Warm {flags} l n h) : b < n := by
  have p := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp {key}Cuts (b,x,l) cin)
  exact reject {key}Check t a (of_decide_eq_true p.1) p.2""")
    return text,ledger
def compileA(text,ledger,write):
    words='\n'.join(text)
    names=re.findall(r'^theorem (\w+)',words,re.M)
    data=(words+'\n'+'\n'.join('#print axioms '+x for x in names)+'\nend Arcade\n').encode()
    p=PATH/'Arcade.lean'
    if write:p.write_bytes(data)
    need(p.read_bytes()==data,'lean source')
    t=subprocess.run([ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-DwarningAsError=true',p],
         text=True,capture_output=True,encoding='utf8',timeout=145)
    lines=t.stdout.splitlines()
    if t.returncode or t.stderr:print(t.stdout[:1800],t.stderr[:490])
    need(not t.returncode and not t.stderr and len(lines)==len(names)and 'sorryAx'not in t.stdout and
         'ofReduceBool'not in t.stdout and all(l.startswith("'Arcade."+k+"'")for k,l in zip(names,lines,strict=True)),'Lean')
    for name in names:
        if name.endswith(('Check','Cuts')):need('does not depend on any axioms'in lines[names.index(name)],'axioms')
    return dict(inverse=ledger,log=lines)
def prove(A,write=False):
    text,ledger=section(A)
    text.append(part('ArcLaw.lean'))
    return compileA(text,ledger,write)
~~~~~~

<a id="src-arc-receipts-py"></a>
## arc_receipts.py

[回到本节](README.md)

~~~~~~python
"""Independent map guards, profile checks and replay pins."""
from pedestal import *
import brine, bridge8, coast, pier6, harbor, entrydry, lag, delivery
import merge6 as old
PIN='27cab4da99d152f81f9c4b6be4cf3784b825a47a8a4231ade26dc9187be9c469'
def previous():
    v=cert('tidelock')
    need(sh(HERE/'certificate.json')==PIN,'Tidelock pin')
    for k,h in v['files'].items():need(sh(HERE/k)==h,'ancestor file '+k)
    need(old.ancestry()==v['parents'] and old.sources()==v['physical'],'parent physics')
    _,r,_,F=atlas()
    need(old.geography(r,F)==v['geometry'],'parent terrain')
    for k,s in old.account().items():need(v[k]==s,'parent '+k)
    return dict(v['parents'],tidelock=PIN)
def physical():
    kb=old.parent.hem.terms3.aq.spill.portals.rails.KB
    req=[
      ('Actor',['protected bool TrySquishWiggle','Position + vector','data.TargetPosition + vector2']),
      ('Actor',['public bool MoveVExact','Vector2 targetPosition = Position','TargetPosition = targetPosition']),
      ('Solid',['public override void MoveVExact','float top = Top;', 'Y += move;', 'entity.Bottom - top',
                'entity.MoveVExact(moveV, entity.SquishCallback, this);','entity.MoveVExact(move);']),
      ('Player',['protected override void OnSquish','Position = data.TargetPosition;', 'Position = position;',
                 'TrySquishWiggle(data, 3, 5)']),
      ('Spring',['new Hitbox(16f, 6f, -8f, -6f)', 'player.SuperBounce(Top);']),
      ('Level',['Vector2 playerTo = player.Position;', 'playerTo.Y--;','playerTo += direction',
                'while (!player.TransitionTo(playerTo, direction)']),
      ('Player',['public bool TransitionTo','if (Position == target)','ZeroRemainderY();',
                'Speed.Y = (int)Math.Round(Speed.Y);'])]
    out=[]
    for name,terms in req:
        f=kb/(name+'.cs')
        t=f.read_text(encoding='utf-8-sig')
        edges=old.parent.hem.terms3.pl.order(t,terms)
        out.append([name,sh(f),edges])
    return out
def walls(r,F):
    free=lambda x,g,h=6:not box(x-4,-g-h,8,h)&F
    def block(x0,x1,h0,h1):return all(not free(x,g)for x in range(x0,x1+1)for g in range(h0,h1+1))
    for k,b in [('7zb',[656,-1392,384,180]),('s0',[1688,-1528,320,232]),('6c',[2328,-1456,320,180])]:
        need([r[k][n] for n in ('x','y','width','height')]==b,'lookup '+k)
    need(block(1032,1051,1195,1395)and free(1047,1194) and 1040+8-1==1047 and
         1194+5+5.5<1212 and 1051-1032>5,'far west')
    for x in range(2320,2330):
        for h in (6,11):
            need([j for j in range(1298,1402)if free(x,j,h)]==list(range(1304,1377-h)),'side clearance')
    # Before 93, no secondary movement of the cars. Even the last
    # plate before then cannot have fired at height 1269.
    need(1211000+15*4001<1291000 and 1211000+14*4001<1269000,'side s0')
    need(1379+14*5<1451 and 1254-8>=1245 and 1259+5*5<1304,'height')
    pops=sorted([e['x'],-e['y']] for e in r['6c']['entities'] if e['type']=='spring')
    need(pops==[[2376,1328],[2488,1312]],'springs')
    for x,g in pops:
        need(block(x-11,x+11,g-11,g-1)and free(x,g),'spring wall')
    need(1320+5<1328 and 1317+10<1328 and 1322+5<1328,'one launch')
    need(r['6b']['spawns']==[[2016,-1128],[2320,-1304],[2016,-1312]]and not r['6b']['triggers'],'spawns')
    costs=[]
    for x in range(2005,2032):
        for f in range(-1210,-1122):
            for a in (x,max(x,2012)):
                c=[(a-i)**2+(f-j)**2 for i,j in r['6b']['spawns']]
                costs.append(min(c[1:])-c[0])
    need(min(costs)==3680 and len(costs)==4752,'closest')
    return dict(wiggle=pressure(F),springs=pops,west=[1032,1051,1195,1395],
                s0=[15,1211000+15*4001],positions=len(costs),gapSq=min(costs))
def files():
    return {k:read(PATH/(k+'.json')) for k in ('extra','east108','river','pier','upper','brine','lag','inlet')}
def checksets(z):
    plans={'extra':[source(),landscape(),bridge8.wrap()],'east108':[source(),landscape(),driver()],
           'inlet':[entrydry.coreB(),entrydry.emptyB(),entrydry.entries()],
           'lag':[lag.lagSource(),lag.emptyB(),part('dry.cpp')],
           'river':[harbor.portSource(),harbor.fixed(),harbor.portDriver()],
           'pier':[pier6.nextSource(),pier6.fixed(),pier6.src()],
           'upper':[pier6.nextSource(),pier6.fixed(),pier6.resp().replace('n>=77','n>=1')],
           'brine':[brine.textB(),brine.emptyB(),brine.openB()]}
    out={}
    for k,s in plans.items():
        a=z[k];rows=a['rows'];sz=len(rows[0])
        begin,end,width={'extra':(1,123,12),'east108':(1,108,12),'river':(78,149,18),'brine':(1,47,12),
                         'inlet':(1,47,12),'lag':(1,47,12)}.get(k,(1,46,18))
        need(a.get('source',a.get('src'))==[sha(t)for t in s],'changed program '+k)
        need([x[0]for x in rows]==list(range(begin,end+1))and sz==width and
             all(len(x)==width and all(type(n)==int and n>=0 for n in x)for x in rows),'schedule '+k)
        cols=[10,11]if sz==12 else [10,11,12,14,16,17]
        for i in cols:
            b=[x[i]for x in rows];need(b==sorted(b),'cumulative '+k)
        if k=='extra':
            need(a['head']==[123,20090,20090] and rows[-1][5:8]==[2023,1210,872] and
                 all(x[5]<=2023 and x[6]<=1210 and x[7]<=872 for x in rows),'last delivery')
        elif k=='east108':
            base=read(HERE/'door.json')
            need(rows[:104]==base['rows']and a['head']==[108,20090,20090] and a['prefix']==base['trace'],'east prefix')
            need(a['bytes']==4*108+52*sum(x[1]for x in rows) and
                 all(x[5]<=2031 and x[6]<=1210 and x[7]<=877 for x in rows),'east support')
        elif k in ('brine','lag','inlet'):
            need(all(x[5]==x[6]==0 for x in rows)and rows[-1][1]>0,'cold crop')
            need(all(r[8]==93*r[7] and (not r[1]or r[3]==701) for r in rows),'pulse count')
            if k=='inlet':
                need(all(r[7]==1175 and r[8]==109275 for r in rows),'early packet')
                need(rows[-1][1]==32 and rows[31][2]==1309,'early crossing')
        else:
            ancestor={'river':'harbor','pier':'quay-41','upper':'esc-42'}[k]
            t=read(HERE/(ancestor+'.json'))['rows']
            need(rows[:len(t)]==t,'common '+k)
            need(a['door']==sh(HERE/'gate.dat')and a['kind']==k,'payload')
            need(all(r[9]==0 for r in rows)and rows[-1][3]>0,'roof')
            if k=='river':
                need(rows[-1][1:10]==[85,93,145,91,102,0,78,141,0]and rows[-1][14]==269003,'chronology')
        out[k]=[rows[0],rows[-1]]
    return out
if __name__=='__main__':
    print([(n,len(e))for n,h,e in physical()])
    _,r,_,F=atlas();print(walls(r,F))
    print(checksets(files()))
~~~~~~

<a id="src-arc-test-py"></a>
## arc_test.py

[回到本节](README.md)

~~~~~~python
"""Test a subset of actual C# transitions against both transfer functions.
No sample is used to prune, or to prove absence of an input."""
from arc_receipts import *
import docktest as dk

def admissions(temp,T,y):
    dk.sl.splits['6b']=(8,1159,[0,1,6,10,16,20,25,32,38,43,51,60,65,71,75,86,90])
    out=dk.readback(temp,'6b',T,y)
    need(out==cert('tidelock')['controls']['positive'],'parent positives')
    rows=[list(map(int,t.split()))for t in (temp/'6b.usable').read_text().splitlines()]
    paid=[]
    # Use even the histories that will come back down later.
    # Every paid tick gets the later (more restrictive) sign checks.
    for a,b in zip(rows[::2],rows[1::2],strict=True):
        if all(2012<=u[1]<=2324 and 1211<=-u[2]<=1370 for u in (a,b)):
            paid.extend((a,b))
    p=temp/'post'
    dk.emit(p,paid)
    s=entrydry.entries()
    s=change(s,'require(argc==4','require(argc==5')
    s=change(s,'    for(int x=2012;x<=2324;x++)', '''    ifstream left(argv[4]);g.probes(left);require(left.eof(),"partial");return 0;
    for(int x=2012;x<=2324;x++)''')
    b,g,c=build(temp,entrydry.coreB(),entrydry.emptyB(),s)
    try:r=wsl(b,g,'47','all',p,timeout=60)
    except subprocess.CalledProcessError as err:
        print(err.stderr[:390],flush=True);raise
    need(r.split()==['16','tested',str(len(paid)//2)],'post controller')
    return dict(cases=len(paid)//2,program=c,trace=sh(p),prefix=out['stamps'])
def seam(T,y):
    raw=dk.film.sim.expand(T[8])
    shots={tuple(T[8]):0}
    for c in (86,90,94,98,100,102,103,104,105,106,107,108,109):
        for key in ['','R','L','U','R,J','R,K','R,G,J','D','R,D','R,X','R,D,Z','R,U,X','R,U,Z']:
            shots.setdefault(tuple(dk.film.sim.compress(raw[:c]+[key]*46)),0)
    reports=dk.batches('6b',list(shots))
    inputs=[]
    for plan,rep in zip(shots,reports,strict=True):
        e=[v[0]-2163 for v in rep['events']if v[1:]==['room','6c']]
        if not e:continue
        p=dk.film.sim.compress(dk.film.sim.expand(plan)[:e[0]])
        inputs.extend((p,p+['40']))
    reports=dk.batches('6b',inputs+[T[8]+['40']+T[9]])
    need(reports[-1]['events'][-1]==[2423,'room','7']and
         reports[-1]['time']==239*170000 and
         y['times'][2423-read(dk.film.START)['frame']-1]==1398*170000,'trunk')
    rows=[]
    for a,b in zip(reports[:-1:2],reports[1:-1:2],strict=True):
        p,q=a['player'],b['player']
        n=a['events'][-1][0]
        need(b['events'][-1]==[n+40,'entered','6c']and b['time']==a['time']+40*170000,'transition')
        x,f=p['Position']
        need(q['Position']==[max(2332,x),f]and q['movementCounter']==[0,0]and
             q['Speed']==list(map(round,p['Speed']))and q['Dashes']==1,'integer seam')
        timers=['dashCooldownTimer','dashAttackTimer','dashRefillCooldownTimer','varJumpTimer',
                'varJumpSpeed','StateMachine.State','DashDir','wallSpeedRetentionTimer']
        need(all(p[k]==q[k]for k in timers),'shared clocks')
        rows.append([n-2163,a['time']//170000,x,f,p['movementCounter'],p['Speed'],q['Speed'],
                     q['dashCooldownTimer'],q['dashAttackTimer']])
    return dict(testCount=len(shots),landings=len(rows),unique=len(set(map(str,rows))),samples=rows,
                warm=sum(r[-2]>0 for r in rows))
def test():
    T,y,marks=dk.sl.root()
    with tempfile.TemporaryDirectory(dir=PATH)as tmp:
        a=admissions(Path(tmp),T,y)
    return dict(marks=marks,readback=a,handoff=seam(T,y))
if __name__=='__main__':
    v=test()
    h=v['handoff']
    print(v['readback']['cases'],h['testCount'],h['landings'],h['unique'],h['warm'])
    print(h['samples'][0],next((r for r in h['samples']if r[-2]>0),None))
~~~~~~

<a id="src-arclaw-lean"></a>
## ArcLaw.lean

[回到本节](README.md)

~~~~~~lean
-- Source of the terminal guards. A last spring at 1328 starts its
-- paid suffix at H <= 1336 without a carried fast step.
theorem upperSpring {p f s : Nat} (jump : f ≤ 10*p) (rest : p ≤ s+1)
    (travel : 115000 ≤ 4001*f+3170*s) : 33 ≤ p+f+s := by omega
theorem lowerSpring {p f s : Nat} (jump : f ≤ 10*p) (rest : p ≤ s+1)
    (travel : 131000 ≤ 4001*f+3170*s) : 37 ≤ p+f+s := by omega
theorem highPop {j d : Nat} (time : 0 < d) (steps : d ≤ 2)
    (fromAbove : 1328 ≤ j+1+5*d ∨ 1328 ≤ 1320+5*(d-1)) :
    1317 ≤ j ∧ (d = 1 → 1322 ≤ j) := by omega
theorem warmTerminal {h n : Nat} (w : Bool)
    (pillar : (if w then 1328000 else 1304000) ≤ h)
    (way : 1450000 ≤ h ∨ 36 ≤ n ∨ (35 ≤ n ∧ 1317000 ≤ h) ∨ (34 ≤ n ∧ 1322000 ≤ h)) :
    req w false n ≤ h := by
  cases w <;> simp only [req, Bool.false_eq_true, ↓reduceIte] at * <;>
    (repeat' first | omega | split)
theorem afterDoor {h n : Nat}
    (way : 1451000 ≤ h ∨ 35 ≤ n ∨ (34 ≤ n ∧ 1323000 ≤ h)) :
    req false true n ≤ h := by
  simp only [req, ↓reduceIte]
  repeat' first | omega | split

-- The phase-0 trigger is already paid. No old variable jump can sustain
-- more than 185 by first ordinary step 33, even allowing seam rounding.
theorem decay {n v : Nat} (h : 33 ≤ n)
    (before : v + 14*(n-24) ≤ 291 ∨ v ≤ 185) : v ≤ 185 := by omega
theorem activeCap {d h : Nat} (dates : d ≤ 26)
    (start : h ≤ 1213) : 1160+20+5 < 1197 ∧ h+11*5 < 1269 ∧ d+4 ≤ 30 := by omega
theorem capGain {x p : Nat} (debt : x+p ≤ 1283000) (start : 1269000 ≤ x) :
    min 1289000 (x+6000) + p ≤ min 1289000 (x+p+6000) := by omega

theorem westWall {g e : Nat} (low : g ≤ 1194) (last : e ≤ g+5)
    (request : 2424 < e*2+11) : False := by omega
theorem toS0 {t k h : Nat} (first : 77 ≤ t)
    (cover : h ≤ 1211000+k*4001 ∨ 16 ≤ k)
    (door : 1291000 ≤ h) : 93 ≤ t+k := by omega
theorem clampSplit {a b g e : Nat} (date : 102 ≤ a) (high : 1254 ≤ g)
    (later : a ≤ b) (fall : g ≤ e+8*(b-a)) : 1245 ≤ e ∨ 104 ≤ b := by omega
theorem westAgain {t g : Nat} (start : 101 ≤ t) (arrival : g ≤ 1215+5*(t-101)) :
    g ≤ 1225 ∨ 104 ≤ t := by omega
theorem bypass {x : Nat}
    (pay : 3*37+14+335 ≤ x ∨ 3*37+16+335 ≤ x ∨ 480 ≤ x ∨
           5*37+16+259 ≤ x ∨ 5*37+335 ≤ x ∨ 6*37+259 ≤ x) : 460 ≤ x := by omega

def crop : Nat → Nat
  | 0 => 1259000
  | n+1 => enter true (crop n) + 5000
theorem cropCheck : ((List.range 8).all fun i => decide (crop i < 1304000)) = true := by decide
theorem spill {i : Nat} (h : 1304000 ≤ crop i) : 8 ≤ i := by
  by_cases k : i < 8
  · have a := of_decide_eq_true (List.all_eq_true.mp cropCheck i (List.mem_range.mpr k))
    omega
  · omega
theorem joint {x : Nat}
    (charge : ((85+16+67 ≤ x ∨ 92+15+67 ≤ x ∨ 102+67 ≤ x ∨ 105+67 ≤ x) ∨
               (104+64 ≤ x ∨ 102+66 ≤ x ∨ 170 ≤ x ∨ 141+8+20 ≤ x) ∨
               (77+26+70 ≤ x ∨ 109+59 ≤ x ∨ 168 ≤ x))) : 168 ≤ x := by omega
theorem beforeNine {m : Nat}
    (d : 123+168+120+280 ≤ m ∨ 140+168+120+280 ≤ m ∨
      38+3*37-2+168+120+280 ≤ m ∨ 4*37-2+168+120+280 ≤ m ∨
      123+77+40+460 ≤ m ∨ 38+5*37-2+8+19+40+412 ≤ m ∨
      6*37-2+8+19+40+412 ≤ m) : 691 ≤ m := by omega
theorem entire {g m q : Nat} (seg : 691 ≤ m) (fees : 653+m+q ≤ g)
    (paths : 675 ≤ q ∨ 787 ≤ q) : 2019 ≤ g := by omega
theorem westFirst {g m q : Nat} (seg : 691 ≤ m) (fees : 653+m+q ≤ g)
    (path : 159+628 ≤ q) : 2131 ≤ g := by omega
~~~~~~

<a id="src-bridge8-py"></a>
## bridge8.py

[回到本节](README.md)

~~~~~~python
"""Use the cumulative relaxation solely to bound the maximum X on
eastward passage. No transposition of old date labels into the rider table."""
from canopy import *
def wrap():
    s=driver()
    s=change(s,'n<=115','n<=140')
    s=change(s,'g.swept.exact=true','g.swept.exact=false')
    s=change(s,'o.start(g.tick+1);','o.read=g.tick+1;')
    s=change(s,'o.writes[key].grow(p);','o.writes[key].grow(p);')
    s=s[:s.index('        out.write')]+s[s.index('        cout<<o.read'):]
    return s
def late(write):
    with tempfile.TemporaryDirectory(dir=PATH)as p:
        t=Path(p)
        a,g,s=build(t,source(),landscape(),wrap())
        begin=time.monotonic()
        v=wsl(a,g,'123',t/'unused',timeout=507)
        h,*rows=[list(map(int,z.split())) for z in v.splitlines()]
        print('bridge',h,rows[-1],round(time.monotonic()-begin),flush=True)
        q=dict(src=s,head=h,rows=rows);dest=PATH/'extra.json'
        record(dest,q,write)
        return q
if __name__=='__main__':late('--write'in sys.argv)
~~~~~~

<a id="src-brine-py"></a>
## brine.py

[回到本节](README.md)

~~~~~~python
"""The last climb over both moving blocks. Extra western starts daily."""
from dryb import *
def textB():
    s=coreB()
    for a,b in [('if(tick<=14)plan','if(tick<=80)plan'),('if(tick<=26)plan','if(tick<=80)plan'),
                ('if(tick<=30)return','if(tick<=80)return')]:
        s=change(s,a,b)
    return s
def openB():
    s=part('dry.cpp')
    s=change(s,'Game>(m,n,32)','Game>(m,n,32|131072|8388608)')
    s=change(s,'&&j<=10','')
    s=change(s,'mmin=j?1216+5*(j-1):1211','mmin=1211')
    return s
def brine(write=False):
    with tempfile.TemporaryDirectory(dir=PATH)as t:
        b,r,s=build(Path(t),textB(),emptyB(),openB())
        a=time.monotonic()
        z=wsl(b,r,'47','all',timeout=521)
        u=[list(map(int,x.split()))for x in z.splitlines()]
        print('brine',round(time.monotonic()-a),u[-1],flush=True)
        h=dict(source=s,rows=u)
        record(PATH/'brine.json',h,write)
        return h
if __name__=='__main__':
    h=brine('--write'in sys.argv)
    print([x[:7]for x in h['rows']if x[1]or x[0]%10==0])
~~~~~~

<a id="src-budget-lean"></a>
## Budget.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192
namespace Arcade

-- w = high gate (with slats), f = after crossing to 6c.
-- Terminal demands already discount one unit at the side transition
-- on the combined (f = false) route. The sole dry 6c uses zero residue.
def req (w f : Bool) (n : Nat) : Nat :=
  if f then
    if 35 ≤ n then 0 else if 34 ≤ n then 1323000 else 1451000
  else if 36 ≤ n then (if w then 1328000 else 1304000)
  else if 35 ≤ n then (if w then 1328000 else 1317000)
  else if 34 ≤ n then (if w then 1328000 else 1322000)
  else 1450000

theorem rev (w f : Bool) {a b : Nat} (h : a ≤ b) : req w f b ≤ req w f a := by
  cases w <;> cases f <;> simp only [req, Bool.false_eq_true, ↓reduceIte] <;>
    (repeat' first | omega | split)

abbrev Rows := List (List Nat)
def cell (m : Rows) (t k : Nat) : Nat := (m.getD t []).getD k 0
def slat (x s : Nat) :=
  if s ≤ x+6000 then min (s+1000) (x+6000)
  else if s ≤ x+19000 then min (s+1000) (x+1000)
  else 0
def enter (w : Bool) (x : Nat) :=
  if w then max x (max (slat x 1288000) (slat x 1328000)) else x
theorem slatMono (s : Nat) {x y : Nat} (h : x ≤ y) : slat x s ≤ slat y s := by
  unfold slat
  split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))
theorem inc (w : Bool) {x y : Nat} (h : x ≤ y) : enter w x ≤ enter w y := by
  have := slatMono 1288000 h
  have := slatMono 1328000 h
  unfold enter
  split <;> omega

def edges (k : Nat) : List (Nat × Nat) :=
  if k < 10 then [(k+1,4001)] else
  if k = 10 then [(11,3170)] else [(11,3170),(0,0)]

inductive Can (w f : Bool) : Nat → Nat → Nat → Prop where
  | stop {n k h : Nat} : req w f n ≤ h → Can w f n k h
  | step {k h a j u n : Nat} : (j,a) ∈ edges k → u ≤ enter w h + a →
        Can w f n j u → Can w f (n+1) k h

def check (w f : Bool) (r : Rows) (limit : Nat) :=
  (List.range (limit+1)).all fun b => (List.range 12).all fun k =>
    decide (cell r b k ≤ req w f b) &&
    (if b = 0 then true else (edges k).all fun e =>
      decide (e.1 < 12 ∧ enter w (cell r b k - 1) + e.2 < cell r (b-1) e.1))

theorem demand {w f : Bool} {r : Rows} {n k h lim : Nat}
    (ok : check w f r lim = true) (p : Can w f n k h)
    (valid : k < 12) {b : Nat} (d : n ≤ b) (s : b ≤ lim) : cell r b k ≤ h := by
  have test (t j : Nat) (a : t ≤ lim) (e : j < 12) :=
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp
      (List.all_eq_true.mp ok t (List.mem_range.mpr (by omega))) j (List.mem_range.mpr e))
  induction p generalizing b with
  | stop h0 =>
    exact Nat.le_trans (of_decide_eq_true (test b _ s valid).1) (Nat.le_trans (rev w f d) h0)
  | @step k h a j u n mem small _ ih =>
    have pass := (test b k s valid).2
    rw [if_neg (by omega)] at pass
    have step := of_decide_eq_true (List.all_eq_true.mp pass (j,a) mem)
    have q := ih step.1 (b:=b-1) (by omega) (by omega)
    have absurd (bad : h < cell r b k) : False := by
      have z : h ≤ cell r b k - 1 := by omega
      have m := inc w z
      exact Nat.not_le_of_lt step.2 (Nat.le_trans q (Nat.le_trans small (Nat.add_le_add_right m _)))
    exact Nat.le_of_not_lt absurd

abbrev Tape := List (Nat × Nat)
-- A pair (gain, cap) in the unrestricted warm-up. Only 'gain' is
-- a premise for a player; the proof supplies and verifies 'cap'.
inductive Warm (w f : Bool) : Tape → Nat → Nat → Prop where
  | stop {n h : Nat} {l : Tape} : req w f n ≤ h → Warm w f l n h
  | ordinary {n h k : Nat} : Can w f n k h → k < 12 → Warm w f [] n h
  | step {n h v y u : Nat} {l : Tape} : u ≤ enter w h + v →
               Warm w f l n u → Warm w f ((v,y)::l) (n+1) h

def guardRun (w f : Bool) (r : Rows) : Tape → Nat → Nat → Bool
 | [], b, x => decide (x < req w f b) &&
     (List.range 12).all fun k => decide (x < cell r b k)
 | (v,y)::l, b, x => decide (x < req w f b ∧ enter w x + v ≤ y) &&
     guardRun w f r l (b-1) y

theorem reject {w f : Bool} {r : Rows} {lim n h : Nat} {l : Tape}
    (ok : check w f r lim = true) (p : Warm w f l n h)
    {b x : Nat} (small : h ≤ x) (s : b ≤ lim)
    (safe : guardRun w f r l b x = true) : b < n := by
  induction p generalizing b x with
  | @stop n h l v =>
    by_cases z : n ≤ b
    · have m := rev w f z
      cases l with
      | nil =>
        have a := of_decide_eq_true ((Bool.and_eq_true _ _).mp safe).1
        omega
      | cons p ps =>
        obtain ⟨t, u⟩ := p
        have a := of_decide_eq_true ((Bool.and_eq_true _ _).mp safe).1
        omega
    · omega
  | @ordinary n h k u j =>
    have t := (Bool.and_eq_true _ _).mp safe
    have m := of_decide_eq_true (List.all_eq_true.mp t.2 k (List.mem_range.mpr j))
    by_cases a : n ≤ b
    · have := demand ok u j a s
      omega
    · omega
  | @step n h v y u l a _ ih =>
    have t := (Bool.and_eq_true _ _).mp safe
    have m := of_decide_eq_true t.1
    have z := inc w small
    have q := ih (b:=b-1) (x:=y) (by omega) (by omega) t.2
    omega
~~~~~~

<a id="src-canopy-py"></a>
## canopy.py

[回到本节](README.md)

~~~~~~python
"""Last rise of 6c. Generate the same generous physics in the final opening."""
import sys
from pathlib import Path
PATH=Path(__file__).resolve().parent
sys.path.insert(0,str(PATH.parent/'tidelock'))
from tide import *
def part(k):return (PATH/k).read_text(encoding='utf-8')
def room():
    _,r,_,F=atlas()
    x,y=2456,-1480
    h=[17,x,y,4,164,5,0,162,-1000,-1000]
    rows=[' '.join(map(str,h)),'0','0','0','0']
    for j in range(-3,25):
        rows.append(''.join('1'if (307+i,-185+j)in F else'0'for i in range(-3,25)))
    return '\n'.join(rows)+'\n'
def kernel():
    s=code()
    for a,b in [('W=400','W=192'),('Y=248','Y=192'),('HI=396','HI=188'),
                ('s.size()==56','s.size()==28'),('array<string,37>','array<string,28>'),
                ('y<240','y<175'),('diag(q)?(m.room==7?2835:2830):','diag(q)?2835:'),
                ('hot(q)?(m.room==2?3084:2667):','hot(q)?hotLimit(tick):'),
                ('static bool margin(int x,int f);','static bool margin(int x,int f);\nstatic int hotLimit(int);'),
                ('if(hot(source)){','if(hot(source)){\n                    if(tick<=14)plan(x,f,23+charge,z,false);'),
                ('h.late=min(6,int(h.late));','h.late=min(6,int(h.late));'),
                ('if(m.room==7&&tick<=10)','if(tick<=12)')]:
        s=change(s,a,b)
    return s
def trial(jobs):
    with tempfile.TemporaryDirectory(dir=PATH)as path:
        b,r,s=build(Path(path),kernel(),room(),part('sill.cpp'))
        for j in jobs:
            z=wsl(b,r,j,timeout=95)
            print(j,z.strip(),flush=True)
if __name__=='__main__':trial(sys.argv[1:])
~~~~~~

<a id="src-cap6c-py"></a>
## cap6c.py

[回到本节](README.md)

~~~~~~python
from canopy import *
def static6():
    _,r,_,F=atlas()
    h=[14,2304,-1480,28,316,8,0,144,-1000,-1000]
    rows=[' '.join(map(str,h)),'0','0','0','0']
    for j in range(-3,25):
        rows.append(''.join('1'if (288+i,-185+j)in F else'0'for i in range(-3,45)))
    return '\n'.join(rows)+'\n'
def coldSrc():
    s=code()
    for a,b in [('W=400','W=336'),('Y=248','Y=168'),('HI=396','HI=332'),
        ('s.size()==56','s.size()==48'),('array<string,37>','array<string,28>'),('y<240','y<158'),
        ('diag(q)?(m.room==7?2835:2830):','diag(q)?2835:'),
        ('hot(q)?(m.room==2?3084:2667):','hot(q)?thermal(tick):'),
        ('static bool margin(int x,int f);','static bool margin(int x,int f);\nstatic int thermal(int);'),
        ('if(m.room==7&&tick<=10)','if(tick<=12)'),
        ('h.late=min(6,int(h.late));','h.late=max(1,int(h.late));'),
        ('auto cut=[&](A h,int v){','auto cut=[&](A h,int v){\n                     if(tick<=90)return h;'),
        ('if(hot(source)){','if(hot(source)){\n                    if(tick<=32)plan(x,f,23+charge,z,false);')]:
        s=change(s,a,b)
    return s
def localJob(spec):
    with tempfile.TemporaryDirectory(dir=PATH)as t:
        d=Path(t)
        b,r,s=build(d,coldSrc(),static6(),part('cape.cpp'))
        for k,begin,end,supply,heat in spec:
            f=d/'calendar';h=[]
            for n in range(begin,end+1):
                m=supply.get(n,[])
                h.append(' '.join(map(str,[n,heat(n),len(m)]+[a for v in m for a in v])))
            f.write_bytes(('\n'.join(h)+'\n').encode())
            a=time.monotonic()
            z=wsl(b,r,f,timeout=522)
            rows=[list(map(int,l.split()))for l in z.splitlines()]
            print('complete',k,round(time.monotonic()-a),rows[-1],flush=True)
            yield k,dict(program=s,launch=sh(f),config=h,rows=rows)

if __name__=='__main__':
    for k,v in localJob([('U',0,43,{0:[(2332,2564,1336,1340)]},lambda t:3084)]):
        print([a[:7]for a in v['rows']if a[0]%8==0 or a[0] in a[1:6]])
~~~~~~

<a id="src-cape-cpp"></a>
## cape.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Log{
    bool test=false;
    int day=0,west=0,gate=0,peak=0,award=0,high=0,entry=0,heat=0,finish=0,err=0,expiry=0;
    void note(int& x){if(!x)x=day;}
    bool bill(int x,int g,bool end){
        if(test)return false;
        if(x<=2356&&g>=1406){note(west);return true;}
        if(x>=2413&&g>=1368)note(high);
        if(x>=2541&&g>=1392)note(award);
        if(!end)return false;
        if(g<1336||x<2332)return true;
        if(g>=1451){note(gate);return true;}
        peak=max(peak,g);
        return false;
    }
}o;
static int thermal(int){return o.heat;}
static void bump(int){o.err++;}
static bool hit(int stage,int key,A){
    if(!stage)return false;
    return o.bill(key%W+2304,1480-key/W%Y,false);
}
static bool margin(int x,int f){return o.bill(x+2304,1480-f,true);}
static void eastern(int,int,int,int){}
static void start(Game&g,int l,int r,int a,int b){
    for(int x=l;x<=r;x++)for(int h=a;h<=b;h++){
        int i=x-2304,f=1480-h;
        if(g.at(i,f).inside)continue;
        for(int q=0;q<=78;q++){
            if(q>=53&&q<59)continue;
            A v{};v.rx=v.lx=v.cred=v.down=1000;
            v.r=v.l=INF;v.grace=5;v.attack=v.hot=v.late=24;v.lease=15;
            v.saveR(INF);v.saveL(INF);v.clk=normal(q)?12:17+age(q);
            if(q<2)v.fall=240;
            if(q==2||up(q)||(stuck(q)&&q<69))v.clearWall();
            if(up(q)||(stuck(q)&&q<69))v.r=v.l=0;
            auto put=[&](){g.start.add(adr(i,f,q),v);o.entry++;};
            put();
            if(flat(q)){
                v.leg=1;v.fall=170;put();
                v.leg=2;v.r=v.l=0;v.fall=240;v.clearWall();put();
            }
        }
    }
}
int main(int argc,char**argv){
    require(argc==3||argc==4,"map calendar [pairs]");
    ifstream in(argv[1]);Map m;m.read(in);
    auto g=make_unique<Game>(m,80,32|131072|8388608);
    g->prepared.stage=1;g->swept.stage=2;
    if(argc==4){
        o.test=true;o.heat=3084;
        ifstream probe(argv[3]);g->probes(probe);return 0;
    }
    g->start.exact=g->prepared.exact=g->swept.exact=true;
    ifstream schedule(argv[2]);
    int day,n,heat;
    while(schedule>>day>>heat>>n){
        o.day=day;o.heat=heat;
        if(g->start.list.size()){g->advance();require(!o.err,"clip");}
        for(int j=0;j<n;j++){
            int l,r,a,b;schedule>>l>>r>>a>>b;
            require(2332<=l&&l<=r&&r<=2612&&a>=1336&&b<=1378,"seed");
            start(*g,l,r,a,b);
        }
        cout<<day<<' '<<o.gate<<' '<<o.west<<' '<<o.high<<' '<<o.award<<' '<<o.peak<<' '
            <<o.entry<<' '<<g->start.list.size()<<' '<<g->rows<<' '<<g->start.arc<<endl;
        if(o.gate)break;
    }
}
~~~~~~

<a id="src-coast-py"></a>
## coast.py

[回到本节](README.md)

~~~~~~python
"""Keep all arrivals other than unmodelled west excursions.
Re-use the old 6a payload and compare the complete common period."""
from canopy import *
from harbor import *
import pier6
def coast(k,write=False):
    n={'river':149,'pier':46,'upper':46}[k]
    with tempfile.TemporaryDirectory(dir=PATH)as t:
        b,r,s={'river':compileH,'pier':pier6.buildQ,'upper':pier6.buildR}[k](Path(t))
        q=HERE/'gate.dat';a=time.monotonic()
        z=wsl(b,r,q,'chron',str(n),timeout=571)
        v=[list(map(int,x.split()))for x in z.splitlines()]
        print('elapsed',round(time.monotonic()-a),k,v[-1],flush=True)
        h=dict(source=s,door=sh(q),kind=k,rows=v)
        record(PATH/(k+'.json'),h,write)
        return h
if __name__=='__main__':
    for x in sys.argv[1:]:
        if x=='--write':continue
        z=coast(x,'--write'in sys.argv)
        print([r[0:14]for r in z['rows'][-8:]],flush=True)
~~~~~~

<a id="src-delivery-py"></a>
## delivery.py

[回到本节](README.md)

~~~~~~python
"""Repeat the original calendar to 108, compare the entire common prefix."""
from canopy import *
def repeat(write=False):
    with tempfile.TemporaryDirectory(dir=PATH)as p:
        d=Path(p)
        b,g,s=compileT(d)
        t=time.monotonic()
        q=d/'slips'
        z=wsl(b,g,'108',q,timeout=563)
        head,*rows=[list(map(int,x.split()))for x in z.splitlines()]
        print('east',round(time.monotonic()-t),head,rows[-1],flush=True)
        base=read(HERE/'door.json')
        need(rows[:104]==base['rows'],'different prefix rows')
        slab=(HERE/'gate.dat').read_bytes()
        raw=q.read_bytes()
        need(raw.startswith(slab),'different prefix bytes')
        v=dict(src=s,trace=sh(q),prefix=sh(HERE/'gate.dat'),bytes=len(raw),days=108,head=head,rows=rows)
        record(PATH/'east108.json',v,write)
        return v
if __name__=='__main__':repeat('--write'in sys.argv)
~~~~~~

<a id="src-dry-cpp"></a>
## dry.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Meter {
    int day=0,gate=0,high=0,low=0,front=0,left=0,pre=0,crown=0;
    int loads=0,points=0,west=0;
    bool after(int x,int f,int stage){
        if(!day)return false;
        int X=x+1984,h=1416-f;
        if(h>=1379&&!crown)crown=day;
        if(X>=2325){
            if(!gate)gate=day;
            if(stage==1&&!pre)pre=day;
            high=max(high,h+5*int(stage!=0));
            low=max(low,2000-h+5*int(stage!=0));
            return true;
        }
        if(!stage&&X<2012){if(!left)left=day;return true;}
        if(!stage)front=max(front,X);
        return false;
    }
}o;
static bool margin(int x,int f){
    return o.after(x,f,0)||1416-f<1211;
}
static void bump(int){if(!o.crown)o.crown=o.day;}
static void eastern(int,int,int,int){}
static bool hit(int stage,int key,A){return o.after(key%W,key/W%Y,stage);}
static void freeStart(Game&g,int i,int f,bool plan){
    if(g.at(i,f).inside)return;
    o.points++;
    for(int q=0;q<=78;q++){
        if(53<=q&&q<=58)continue;
        A v{};
        v.rx=v.lx=v.cred=v.down=1000;
        v.r=v.l=INF;v.grace=5;v.attack=v.hot=v.late=24;v.lease=15;
        v.saveR(INF);v.saveL(INF);
        v.clk=normal(q)?12:17+age(q);
        if(q<2)v.fall=240;
        if(q==2||up(q)||(stuck(q)&&q<69))v.clearWall();
        if(up(q)||(stuck(q)&&q<69))v.r=v.l=0;
        auto put=[&](){
            int j=adr(i,f,q);g.start.add(j,v);
            if(plan)g.prepared.add(j,v);
            o.loads++;
        };
        put();
        if(flat(q)){
            v.leg=1;v.fall=170;put();
            v.leg=2;v.r=v.l=0;v.fall=240;v.clearWall();put();
        }
    }
}
int main(int argc,char**argv){
    require(argc==4,"map n mode");
    ifstream in(argv[1]);Map m;m.read(in);
    int n=atoi(argv[2]);
    auto p=make_unique<Game>(m,n,32);auto&g=*p;
    string mode=argv[3];
    require(n>=1&&n<=70&&(mode=="all"||mode=="bare"||mode=="wide"),"control");
    bool exact=mode!="wide";
    g.start.exact=g.swept.exact=g.prepared.exact=exact;
    g.prepared.stage=1;g.swept.stage=2;
    for(int x=2012;x<=2324;x++)for(int h=1211;h<=1215;h++)
        freeStart(g,x-1984,1416-h,false);
    for(int j=0;j<n;j++){
        // West-clamp histories: optimistic delivery after first
        // crossing 1211. Give even the cost of immediate release.
        if(mode!="bare"&&j<=10){
            int mmin=j?1216+5*(j-1):1211;
            int mmax=min(1258,1215+5*j);
            for(int x=2012;x<=2017;x++)for(int h=mmin;h<=mmax;h++)freeStart(g,x-1984,1416-h,true);
        }
        o.day=j+1;g.advance();
        cout<<o.day<<' '<<o.gate<<' '<<o.high<<' '<<o.low<<' '<<o.front<<' '<<o.pre<<' '<<o.crown<<' '
            <<o.points<<' '<<o.loads<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<endl;
    }
}
~~~~~~

<a id="src-dryb-py"></a>
## dryb.py

[回到本节](README.md)

~~~~~~python
"""Last crossing of the lower ceiling past all horizontal mover grants."""
from canopy import *
def emptyB():
    _,r,_,F=atlas()
    x,y=1984,-1416
    # 2012..2324, pad left for returning corrections, no load after x2325
    h=[16,x,y,28,341,8,0,205,-1000,-1000]
    def pack(l):return ' '.join(map(str,[len(l)]+[v for row in l for v in row]))
    b=[[l['x']-x,l['y']-y,l['width'],5]for l in r['6b']['entities']if l['type']=='jumpThru']
    rows=[' '.join(map(str,h)),pack(b),'0','0','0']
    for j in range(-3,29):
        rows.append(''.join('1'if (248+i,-177+j)in F else'0'for i in range(-3,45)))
    return '\n'.join(rows)+'\n'
def coreB():
    s=code()
    for a,b in [('W=400','W=352'),('Y=248','Y=224'),('HI=396','HI=348'),
        ('s.size()==56','s.size()==48'),('array<string,37>','array<string,32>'),('y<240','y<214'),
        ('diag(q)?(m.room==7?2835:2830):','diag(q)?2835:'),
        ('if(m.room==7&&tick<=10)','if(tick<=14)'),
        ('h.late=min(6,int(h.late));','h.late=max(1,int(h.late));'),
        ('auto cut=[&](A h,int v){','auto cut=[&](A h,int v){\n                     if(tick<=30)return h;'),
        ('if(hot(source)){','if(hot(source)){\n                    if(tick<=26)plan(x,f,23+charge,z,false);')]:
        s=change(s,a,b)
    return s
def runB(n,k,write=False):
    with tempfile.TemporaryDirectory(dir=PATH)as t:
        b,r,s=build(Path(t),coreB(),emptyB(),part('dry.cpp'))
        a=time.monotonic()
        z=wsl(b,r,str(n),k,timeout=542)
        u=[list(map(int,x.split()))for x in z.splitlines()]
        print('elapsed',round(time.monotonic()-a),k,u[-1],flush=True)
        h=dict(source=s,kind=k,rows=u)
        q=PATH/f'dry-{k}-{n}.json'
        if write or q.exists():record(q,h,write)
        return h
if __name__=='__main__':
    h=runB(int(sys.argv[1]),sys.argv[2],'--write'in sys.argv)
    print([x[:7]for x in h['rows']if x[1]or x[0]%10==0])
~~~~~~

<a id="src-entrydry-py"></a>
## entrydry.py

[回到本节](README.md)

~~~~~~python
"""Cold cut with a second union ONLY for immediate western clamps.
Day three and later are invoiced by the independent pier."""
from dryb import *
def entries():
    s=part('dry.cpp')
    s=change(s,'mode!="bare"&&j<=10','mode!="bare"&&j==0')
    s=change(s,'int mmin=j?1216+5*(j-1):1211;', 'int mmin=1211;')
    return change(s,'mmax=min(1258,1215+5*j);','mmax=1225;')
def run(write=False):
    with tempfile.TemporaryDirectory(dir=PATH)as t:
        b,r,s=build(Path(t),coreB(),emptyB(),entries())
        a=time.monotonic()
        z=wsl(b,r,'47','all',timeout=548)
        u=[list(map(int,x.split()))for x in z.splitlines()]
        print('start',round(time.monotonic()-a),u[-1],flush=True)
        h=dict(source=s,rows=u)
        record(PATH/'inlet.json',h,write)
        return h
if __name__=='__main__':
    h=run('--write'in sys.argv)
    print([x[:7]for x in h['rows']if x[1]or x[0]%10==0])
~~~~~~

<a id="src-gallery-py"></a>
## gallery.py

[回到本节](README.md)

~~~~~~python
from canopy import *
def land():
    _,r,_,F=atlas()
    y=-1480
    h=[17,2392,y,4,244,5,0,168,-1000,-1000]
    rows=[' '.join(map(str,h)),'0','0','0','0']
    for j in range(-3,25):
        rows.append(''.join('1'if (299+i,-185+j)in F else'0'for i in range(-3,33)))
    return '\n'.join(rows)+'\n'
def local():
    s=kernel()
    for a,b in [('W=192','W=256'),('HI=188','HI=252'),('s.size()==28','s.size()==36')]:
        s=change(s,a,b)
    return s
def cast():
    return part('sill.cpp').replace('2456','2392').replace('2492','2428')
def probe(jobs):
    with tempfile.TemporaryDirectory(dir=PATH)as path:
        b,r,s=build(Path(path),local(),land(),cast())
        for j in jobs:
            z=wsl(b,r,j,timeout=235)
            print(j,z.strip(),flush=True)
if __name__=='__main__':probe(sys.argv[1:])
~~~~~~

<a id="src-lag-py"></a>
## lag.py

[回到本节](README.md)

~~~~~~python
"""Don't assume the newly delivered west postures are out of old resources:
restart the sign grace intervals from the LAST priced start day."""
from dryb import *
def lagSource():
    s=coreB()
    for a,b in [('tick>5&&','tick>14&&'),('tick>10&&','tick>19&&'),
                ('if(tick<=14)plan','if(tick<=19)plan'),('if(tick<=26)plan','if(tick<=35)plan'),
                ('if(tick<=30)return','if(tick<=39)return')]:
        s=s.replace(a,b)
    need(s.count('tick>14&&')==2 and 'tick>19&&' in s,'sign grace')
    return s
def lag(write=False):
    with tempfile.TemporaryDirectory(dir=PATH)as t:
        b,r,s=build(Path(t),lagSource(),emptyB(),part('dry.cpp'))
        a=time.monotonic()
        z=wsl(b,r,'47','all',timeout=534)
        u=[list(map(int,x.split()))for x in z.splitlines()]
        print('lag',round(time.monotonic()-a),u[-1],flush=True)
        h=dict(source=s,rows=u)
        record(PATH/'lag.json',h,write)
        return h
if __name__=='__main__':
    h=lag('--write'in sys.argv)
    print([x[:7]for x in h['rows']if x[1]or x[0]%10==0])
~~~~~~

<a id="src-pedestal-py"></a>
## pedestal.py

[回到本节](README.md)

~~~~~~python
"""Carry the dash calendar across the side exit unless a spring resets it."""
from canopy import *
def pressure(F):
    def clear(x,g,h):return not (box(x-4,-g-h,8,h)&F)
    # Consider *every* possibly pushed x, not just the middle of the car.
    for x in range(2212,2253):
        need(all(clear(x,g,11)for g in range(1134,1198)),'shaft')
    for x in range(2253,2263):
        need(all(not clear(x,g,6)for g in range(1147,1186)),'solid right')
    cases=[]
    for top in range(1160,1181):
        for x in range(2253,2260):
            # The first wiggle checks near current height (<=1146).
            # Even granting arrival at the second wiggle loop, the first
            # successful offset must then be at dy=0, or none exists.
            offsets=[(i,j)for i in range(4)for j in range(6)if i or j]
            for h in (6,11):
                # check exact collision with the fixed pixel rectangle, not rail tiles
                good=lambda x,y:clear(x,y,h)and not (2212<x<2260 and y<top and y+h>top-16)
                z=next(([x+i*u,top-j*v]for i,j in offsets for u in (1,-1)for v in (1,-1)
                    if good(x+i*u,top-j*v)),None)
                need(z==([2252,top]if x<=2255 else None),'wiggle')
                cases.append([top,x,h,z])
    need(1146+3+5<1160,'outside rider')
    return dict(shaft=[2212,2252,1134,1197],side=[2253,2262,1147,1185],
                first=1146+5,tests=len(cases),second=sum(q[3]!=None for q in cases))
def addPlate(x):
    u=x
    for z in (1288000,1328000):
        if x>=z-19000:u=max(u,min(x+1000,z+1000))
        if x>=z-6000:u=max(u,min(x+6000,z+1000))
    return u
def gain(v):
    return max(4001,min(5000,(2000*v+59)//60-4000+2))
def rising(H,rates,high):
    a=[1000*H]*12
    out=[max(a)]
    for t in range(80):
        b=list(map(addPlate,a))if high else a
        if t<len(rates):
            a=[max(b)+rates[t]]*12
        else:
            a=[b[11],*(x+4001 for x in b[:10]),max(b[10],b[11])+3170]
        out.append(max(a))
    return out
def firstBand(line,g):
    return next(n for n,v in enumerate(line)if v>=1000*g)
def billDay(d,H,rate):
    rows=[]
    # If final direct event at day 1 is before the update, that
    # rider pose already costs 93; after the update it also costs 93.
    fee=max(93,91+d)
    for k in [0,1]:
        line=rising(H,rate,k)
        low,mid,high,end=[firstBand(line,max(g,1328*k)) for g in (1304,1317,1322,1450)]
        lengths=[low+40,low+36,mid+35,high+34,end]
        rows.append(dict(route=k,dates=[low,mid,high,end],price=[p+fee for p in lengths],
                         min=fee+min(lengths),reach=line))
    return dict(day=d,base=H,fee=fee,rate=rate,rows=rows,total=min(t['min']for t in rows))
def motor(rails):
    lo,hi=rails['samples']
    s=rails['velocity']
    need(len(hi)==31 and s[:11]==[5,13,21,28,36,44,51,59,66,73,80]and hi[18]==20
         and hi==sorted(hi) and len(s)==30 and s[20]>130,'samples')
    out=[]
    for d in range(1,30):
        top=1161 if d<=26 else 1166
        p=[[i,top+hi[i],hi[min(30,d+4)]-lo[max(0,i-2)]]for i in range(max(0,d-8)+1)]
        H=max(a+b for i,a,b in p)if d<=28 else 1226
        band=rising(H,[5000]*12,True)[:12]
        need(max(band)<=1283000 and (d>26 or max(band)<1269000),'credit')
        # Regions d=9..18 stay <=240. Later, charge separately
        # for the local peak, decay tail and cooled calendar.
        v=240 if d<=18 else min(291,162+max(s[:d-8]))
        rate=[]if d<=8 else [gain(min(v,291-14*max(0,n-24)))for n in range(1,33)]
        z=billDay(d,H,rate)
        out.append(dict(**z,velocity=v,unsettled=band,advances=p if d<29 else []))
    return out
if __name__=='__main__':
    print(pressure(atlas()[3]))
    a=motor(cert('flume')['tower']['rails'])
    for h in a:
        if h['total']<=168:print(h['day'],h['base'],h['total'],[v['price']for v in h['rows']])
~~~~~~

<a id="src-sill-cpp"></a>
## sill.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Clock{
    int tick=0,least=0,warm=0,goal=0,peak=0,peakX=0,after=0,dash=0;
} o;
static int hotLimit(int k){
    if(k<=o.warm)return 4835;
    return 3084;
}
static void bump(int){}
static void eastern(int,int,int,int){}
static bool hit(int,int,A){return false;}
static bool margin(int x,int f){
    int X=x+2456,h=1480-f;
    if(h>=1451){
        if(!o.goal)o.goal=o.tick;
        return true;
    }
    if(h<o.least||X<2492)return true;
    o.peak=max(o.peak,h);
    o.peakX=max(o.peakX,X);
    return false;
}
static int fill(Game&g,int bottom,int top){
    int count=0;
    for(int x=2492;x<=2564;x++)for(int h=bottom;h<=top;h++){
        int i=x-2456,f=1480-h;
        if(g.at(i,f).inside)continue;
        for(int q=0;q<=78;q++){
            if(53<=q&&q<59)continue;
            A v{};
            v.rx=v.lx=v.cred=v.down=1000;
            v.r=v.l=INF;v.grace=5;v.attack=v.hot=v.late=18;v.lease=12;
            v.saveR(INF);v.saveL(INF);
            v.clk=normal(q)?12:17+age(q);
            if(q<2)v.fall=240;
            if(q==2||up(q)||(stuck(q)&&q<69))v.clearWall();
            if(up(q)||(stuck(q)&&q<69))v.r=v.l=0;
            auto put=[&](){g.start.add(adr(i,f,q),v);count++;};
            put();
            if(flat(q)){
                v.leg=1;v.fall=170;put();
                v.leg=2;v.r=v.l=0;v.fall=240;v.clearWall();put();
            }
        }
    }
    return count;
}
int main(int argc,char**argv){
    require(argc==3,"map and parameters");
    ifstream in(argv[1]); Map m;m.read(in);
    int lo,hi,cut,w,mask;
    require(sscanf(argv[2],"%d,%d,%d,%d,%d",&lo,&hi,&cut,&w,&mask)==5,"params");
    auto ptr=make_unique<Game>(m,65,32|mask);
    auto&g=*ptr;
    o.least=cut;o.warm=w;
    g.start.exact=g.prepared.exact=g.swept.exact=true;
    auto count=fill(g,lo,hi);
    vector<int> front;
    while(g.tick<64&&!o.goal){
        o.tick=g.tick+1;g.advance();
        front.push_back(o.peak);
    }
    cout<<count<<' '<<o.goal<<' '<<g.rows<<' '<<o.peakX<<"  ";
    for(int v:front)cout<<v<<' ';
    cout<<endl;
}
~~~~~~

<a id="src-tolls-py"></a>
## tolls.py

[回到本节](README.md)

~~~~~~python
"""Combine only dates that can coexist. Min-plus DAG across movement cuts."""
from arc_receipts import *
def east(n,j,q):
    # Height j is an upper bound. True 6c entry has zero Y residue.
    dry=firstBand(q,1451-j)
    top=34+(j<=1322)
    return [n,j,dry,top,n+min(40,top,dry)]
def window(a,k,q,limit):
    col=2 if k in ('inlet','lag','brine') else 10
    dep=1 if k=='brine' else 3
    terms=[]
    for x in a['rows']:
        if x[0]>limit:break
        need(bool(x[col])==bool(x[dep]),'activation '+k)
        if x[col]:
            need(1299<=x[col]<=1370 and (col==2 or x[11]==701),'east cap '+k)
            terms.append(east(x[0],x[col],q))
    need(len(terms)>0 and terms[-1][0]==limit,'no price '+k)
    return dict(cells=terms,coarse=limit+1+firstBand(q,1451-1378),
                cost=min([y[-1]for y in terms]+[limit+1+firstBand(q,1451-1378)]))
def ledger(z):
    checksets(z)
    q=rising(0,[],False)
    dry={k:window(z[k],k,q,n)for k,n in [('inlet',46),('river',149),('pier',43),('upper',45)]}
    before={'inlet':85+firstBand(q,1211-1153),'river':0,'pier':102+2,'upper':102}
    quotes={k:v['cost']+before[k]for k,v in dry.items()}
    need(1254-8>=1245 and 1215+5*9>=1258,'west range')
    # A low west re-entry or an unusually late no-motor opener.
    part=dry['inlet']['cost']
    need(before['inlet']==101 and 1215+2*5<=1225,'last cut')
    crop=rising(1259,[5000]*9,True)[:9]
    need(firstBand(crop,1304)==8 and firstBand(q,1451-1378)==20,'crop support')
    quotes.update(lowWest=102+part,late=105+part,lateLoad=109+59,
        ride=85+8-1+firstBand(q,1211-1158)+part,load=77+26+70,outer=141+8+20)
    rail=cert('flume')['tower']['rails']
    charges=motor(rail)
    quotes['rise']=min(j['total']for j in charges)
    price=min(quotes.values())
    return dict(clock=q,profiles=dry,offset=before,totals=quotes,lift=charges,crop=crop,joint=price)
def paths():
    # The free edge to 1 consumes no letter of a word. Only remove
    # the west jump for a FIRST visit, not for the later copies.
    adj=cert('landmarks')['projection']
    omitted={('6b','7z'),('s0','7z'),('s0','6c')}
    stack=[('6b',())];seen=set(stack);found=[]
    for v,p in stack:
        for u in adj[v]:
            if (v,u)in omitted:continue
            q=p if u=='1'else p+(u,)
            if len(q)>5:continue
            if u=='6c':found.append(list(q));continue
            if (u,q)not in seen:stack.append((u,q));seen.add((u,q))
    return sorted(found,key=lambda p:(len(p),p))
def orbits():
    a=cert('aqueduct')
    forms=paths()
    need(len(forms)==31 and forms[:8]==a['walks']['moves']and
         all(x[-2:]==['6b','6c']for x in forms[1:]),'bypass graph')
    v=a['bill']['from7']
    need(v==280 and a['walks']['minimum']==360 and cert('isthmus')['lease']['wash']==14,'common leg')
    need(a['bill']['other6b']==[443,480,444],'other lengths')
    need((1211000+14*4001<1269000)and 1211000+15*4001<1291000,'s0 charge')
    tail=min(360,15+40+v)
    bills=[]
    for path in forms:
        if len(path)==1:continue
        n=len(path);first=path[0]
        if first=='7zb':
            bills.append([path,'wall',None]);continue
        if n==3:
            need(first in ('s0','6a'),'first label')
            z=3*37+(14 if first=='6a'else 93-77)+tail
        elif n==4:z=480
        elif first=='s0':z=5*37+259+93-77
        else:
            need(n==5 and first=='6a' and 's1' not in path,'last case')
            z=5*37+tail
        bills.append([path,first,z])
    many=6*37+259
    price=min([e[2]for e in bills if e[2]is not None]+[many])
    return dict(rows=bills,far=many,minimum=price,tail=tail)
def routes(J):
    tab=orbits()
    origins=cert('tidelock')['routes']
    a=origins['before']
    q=cert('siphon')['joint']['alternatives']
    need(a==[123,140,147,146] and len(q)==42 and
         all('7zb'not in x and x[-2:]==['6a','6b']for x in q if len(x)<=5),'entrances')
    simple=[n+J+120+280 for n in a]
    turns=[n+77+40+tab['minimum']for n in a]
    deep=origins['deep']
    m=min(simple+turns+deep)
    return dict(legs=a,main=simple,bypass=turns,other=tab,deep=deep,mid=m)
def finish(m):
    x=cert('tidelock')['bill'].copy()
    need(x['lower']==2013 and x['upper']==2887 and x['first6']==653 and
         x['after9']==[675,787] and x['segment']==[158,159],'outer costs')
    nine=653+m
    e,w=[nine+t for t in x['after9']]
    x.update(mid=m,first9=nine,fork=[nine+t for t in x['segment']],lower=e,west=w,
             ms=17*e,westMs=17*w,gap=2887-e)
    return x
def result(z):
    a=ledger(z);r=routes(a['joint']);b=finish(r['mid'])
    return dict(movement=a,walk=r,bill=b,limits=old.security(b))
if __name__=='__main__':
    q=result(files())
    print(q['movement']['totals'],q['walk']['main'],q['walk']['bypass'],q['bill'])
~~~~~~

<a id="src-vault-cpp"></a>
## vault.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
static_assert(offsetof(A,pad)==38);
struct Watch{
    int t=0,win=0,west=0,fail=0,high=0,reach=0,peak=0,corner=0,over=0;
    int first=0,hot=0,horizon=0,n=0,edge=0;
    bool test=false;
    void note(int& v){if(!v)v=t;}
    void inspect(int x,int h){
        if(x<=2356&&h>=1406)note(west);
        if(x>=2405&&h>=1368)note(high);
        if(x>=2541&&h>=1392)note(corner);
    }
} mtr;
static Game* ptr;
static int thermal(int k){
    int j=mtr.hot+k;
    if(mtr.hot==0)return 3084;
    return max(3084, (max(0,290-14*max(0,j-24))*1000+59)/60+2);
}
static bool hit(int stage,int key,A){
    if(mtr.test||!mtr.t||!stage)return false;
    int x=key%W+2120,h=1480-key/W%Y;
    mtr.inspect(x,h);return false;
}
static void bump(int){}
static void eastern(int,int,int,int){}
static bool margin(int,int){return false;}
static bool gateway(int x,int f,int q,A p){
    int X=x+2120,h=1480-f;
    if(mtr.test)return false;
    require(p.pad[0]>=1&&p.pad[0]<=3,"lost room mask");
    if(h<1336)return true;
    mtr.inspect(X,h);
    if(X<=2356&&h>=1406)return true;
    if(X<2148||X>2612){
        if(!ptr->at(x,f).inside)mtr.note(mtr.edge);
        return true;
    }
    if(X>=2325&&(p.pad[0]&1)){
        if(h>=1374)mtr.note(mtr.fail);
        mtr.note(mtr.first);
        if(h<=1378){
            A a=p;a.pad[0]=2;int held=q;
            if(normal(q)&&!stock(q))q++;
            if(!normal(q))a.clk=17+age(q);
            a.rx=a.lx=a.down=a.cred=500;
            a.r=cap(a.r+1);a.l=cap(a.l+1);
            if(q<2)a.fall=min(int(a.fall)+1,240);
            a.grace=0;
            int u=max(x,2332-2120);
            ptr->submit(u,f,q,a);
            if(locked(q)){
                a.fall=max(1,int(a.fall));
                ptr->submit(u,f,1,a);
            }
            q=held;
        }
    }
    if(X<2325?!(p.pad[0]&1):X<2332||!(p.pad[0]&2))return true;
    if(h>=1451){mtr.note(mtr.win);return true;}
    mtr.peak=max(mtr.peak,h);mtr.reach=max(mtr.reach,X);
    return false;
}
static void fill(Game&g,int xlo,int xhi,int vmin,int vmax){
    for(int x=xlo;x<=xhi;x++)for(int h=vmin;h<=vmax;h++){
        int i=x-2120,f=1480-h;
        if((x>=2325&&x<2332)||g.at(i,f).inside)continue;
        for(int q=0;q<=78;q++){
            if(q>=53&&q<59)continue;
            A v{};v.rx=v.lx=v.cred=v.down=1000;
            v.r=v.l=INF;v.grace=5;v.attack=v.hot=v.late=24;v.lease=15;
            v.saveR(INF);v.saveL(INF);v.clk=normal(q)?12:17+age(q);
            if(q<2)v.fall=240;
            if(q==2||up(q)||(stuck(q)&&q<69))v.clearWall();
            if(up(q)||(stuck(q)&&q<69))v.r=v.l=0;
            auto put=[&](){g.start.add(adr(i,f,q),v);mtr.n++;};
            put();
            if(flat(q)){
                v.leg=1;v.fall=170;put();
                v.leg=2;v.r=v.l=0;v.fall=240;v.clearWall();put();
            }
        }
    }
}
int main(int argc,char**argv){
    require(argc==3||argc==4,"map parameters [test]");
    int lo,hi,b,t,hot,n;
    require(sscanf(argv[2],"%d,%d,%d,%d,%d,%d",&lo,&hi,&b,&t,&hot,&n)==6,"spec");
    ifstream in(argv[1]);Map m;m.read(in);
    auto g=make_unique<Game>(m,n,32);ptr=g.get();
    g->prepared.stage=1;g->swept.stage=2;
    mtr.hot=hot;
    if(argc==4){
        mtr.test=true;ifstream probe(argv[3]);g->probes(probe);return 0;
    }
    g->start.exact=g->prepared.exact=g->swept.exact=true;
    fill(*g,lo,hi,b,t);
    while(g->tick<n&&!mtr.win){
        mtr.t=g->tick+1;g->advance();auto& c=mtr;
        cout<<c.t<<' '<<c.first<<' '<<c.high<<' '<<c.corner<<' '<<c.west<<' '<<c.fail<<' '
            <<c.win<<' '<<c.peak<<' '<<c.reach<<' '<<c.edge<<' '<<c.n<<' '
            <<g->rows<<' '<<g->start.arc<<endl;
    }
}
~~~~~~

<a id="src-vault8-py"></a>
## vault8.py

[回到本节](README.md)

~~~~~~python
"""High corridor. Two consecutive rooms after the last upward cut."""
from canopy import *
def vaulted():
    _,r,_,F=atlas()
    x,y=2120,-1480
    h=[17,x,y,4,500,8,0,144,-1000,-1000]
    rows=[' '.join(map(str,h)),'0','0','0','0']
    for j in range(-3,25):
        rows.append(''.join('1'if (265+i,-185+j)in F else'0'for i in range(-3,67)))
    return '\n'.join(rows)+'\n'
def style():
    s=code()
    for a,b in [('W=400','W=512'),('Y=248','Y=168'),('HI=396','HI=508'),
      ('s.size()==56','s.size()==70'),('array<string,37>','array<string,28>'),
      ('y<240','y<158'),('diag(q)?(m.room==7?2835:2830):','diag(q)?2835:'),
      ('hot(q)?(m.room==2?3084:2667):','hot(q)?thermal(tick):'),
      ('static bool margin(int x,int f);','''static bool margin(int x,int f);
static int thermal(int);
static bool gateway(int,int,int,A);'''),
      ('        if(margin(x,f))return;', '''        if(gateway(x,f,q,p))return;
        if(margin(x,f))return;'''),
      ('void begin(int x,int f,int source,A p){','''void begin(int x,int f,int source,A p){
        p.pad[0]=(x+m.bx<2325?1:2);'''),
      ('if(m.room==7&&tick<=10)','if(tick<=14)'),
      ('h.late=min(6,int(h.late));','h.late=max(1,int(h.late));'),
      ('auto cut=[&](A h,int v){','auto cut=[&](A h,int v){\n                     if(tick<=90)return h;'),
      ('if(hot(source)){','if(hot(source)){\n                    if(tick<=32)plan(x,f,23+charge,z,false);')]:
        s=change(s,a,b)
    # pad[0] holds a bit mask; merging by MAX is an error here.
    return change(s,'auto f=_mm_max_epu16(a.z,b.z);','''auto f=_mm_max_epu16(a.z,b.z);
        f=_mm_blend_epi16(f,_mm_or_si128(a.z,b.z),8);''')
def calc(parameters,write=False):
    with tempfile.TemporaryDirectory(dir=PATH)as t:
        b,r,s=build(Path(t),style(),vaulted(),part('vault.cpp'))
        for job in parameters:
            a=time.monotonic()
            z=wsl(b,r,job,timeout=500)
            data=[list(map(int,line.split()))for line in z.splitlines()]
            print('elapsed',round(time.monotonic()-a),job,data[-1],flush=True)
            q=dict(program=s,job=job,rows=data)
            name=PATH/('v'+job.replace(',','-')+'.json')
            if write or name.exists():record(name,q,write)
            yield q
if __name__=='__main__':
    for z in calc([a for a in sys.argv[1:]if a!='--write'],'--write'in sys.argv):
        print([r[:9]for r in z['rows'] if r[0]%10==0 or r[0] in r[1:7]])
~~~~~~

<a id="src-verify-arcade-py"></a>
## verify_arcade.py

[回到本节](README.md)

~~~~~~python
"""Offline checks for Arcade. No game control. No imported solution."""
from arc_logic import *
import arc_test, copy

def perturb(z,d):
    out={}
    def expect(k,msg,fn):
        try:fn()
        except ValueError as e:
            need(msg in str(e),('wrong error',k,str(e)));out[k]=str(e);return
        raise ValueError('not rejected: '+k)
    def row(k,ix,field,v,err):
        x=copy.deepcopy(z);x[k]['rows'][ix][field]=v
        expect((k+'/'+str(ix)+'/'+str(field)),err,lambda:checksets(x))
    row('river',0,1,81,'common')
    row('river',-1,8,142,'chronology')
    row('pier',-2,9,33,'roof')
    row('upper',39,1,8,'common')
    row('inlet',4,7,1174,'pulse count')
    row('inlet',18,5,1,'cold crop')
    row('inlet',31,2,1308,'early crossing')
    row('lag',30,6,5,'cold crop')
    row('east108',103,5,2025,'east prefix')
    row('east108',106,5,2032,'east support')
    row('extra',111,7,878,'last delivery')
    x=copy.deepcopy(z);x['upper']['rows'].pop()
    expect('truncated upper','schedule',lambda:checksets(x))
    x=copy.deepcopy(z);x['pier']['source']=x['river']['source']
    expect('wrong driver','changed program',lambda:checksets(x))
    x=copy.deepcopy(z);x['river']['door']='stale'
    expect('old payload','payload',lambda:checksets(x))
    _,rooms,_,F=atlas()
    def puncture(name,x,y,err):
        tile=box(x,y,8,8)
        need(len(tile)==1 and tile<=F,'not a tile '+name)
        expect(name,err,lambda:walls(rooms,F-tile))
    puncture('upper spring',2376,-1328,'spring wall')
    puncture('far gate',1040,-1208,'far west')
    puncture('closing seam',2320,-1304,'side clearance')
    puncture('side escape',2256,-1168,'solid right')
    expect('false crush','shaft',lambda:pressure(F|box(2224,-1176,8,8)))
    expect('unchecked overshoot','east cap',lambda:window(z['brine'],'brine',d['clock'],46))
    p=copy.deepcopy(d);p['profiles']['pier']['cells'][37-29][1]+=1
    expect('pier 37','inverse entry',lambda:section(p))
    p=copy.deepcopy(d);p['lift'][24]['rows'][1]['reach'][32]+=1000
    expect('warm excess','inverse hot',lambda:section(p))
    p=copy.deepcopy(d);p['joint']+=1
    # One extra day first goes beyond the post table's 34-day
    # validity. Test the lower price conflict *within* the table too.
    expect('one more','post cap',lambda:section(p))
    late=[(k,u[0])for k,v in p['profiles'].items()for u in v['cells']if 168-p['offset'][k]-u[0]>34]
    need(late==[('inlet',32),('pier',29)],'outside post')
    for k,_ in late:p['profiles'][k]['cells'].pop(0)
    expect('one more (remaining)','inverse entry',lambda:section(p))
    expect('unsafe signed range','scope',lambda:old.security(dict(finish(691),west=2193)))
    return out

def diagnostics(z,m):
    q=m['clock']
    variants={k:window(z[k],k,q,n)for k,n in [('lag',46),('brine',43)]}
    need([u['cost']for u in variants.values()]==[66,63]and z['brine']['rows'][43][2]==1375,'overgrant')
    v=m['profiles']['pier']['cells'][37-29]
    need(v==[37,1355,27,34,64]and q[26]==95870 and q[26]+1355000<1451000<=q[26]+1356000,'late mark')
    oldprice=cert('tidelock')['book']['tail'][1355-1277]
    need(oldprice[-1]==26,'counterprice')
    base=m['lift'][24];reach=base['rows'][1]['reach']
    relaxed=billDay(25,base['base']+5,base['rate'])
    need(base['base']==1211 and reach[51]==1449263 and relaxed['total']<168,'cap sensitivity')
    v2=m['lift'][0];noGrant=billDay(1,v2['base'],v2['rate'])
    # Keeping the old empirical 34 after a low doorway loses a tick.
    need(noGrant['rows'][0]['dates'][0]==39 and v2['fee']+39+34==166,'spring sensitivity')
    return dict(delivery=variants,hinge=v,old=oldprice,warm=[base['base'],reach[51],relaxed['total']],
                spring=[39,166],badDay44=z['brine']['rows'][43][2])
def audit(write):
    parents=previous()
    _,r,_,F=atlas()
    lay=walls(r,F);env=physical()
    z=files();evidence=checksets(z)
    x=result(z);a=x['movement'];w=x['walk'];b=x['bill']
    need(a['joint']==168 and [a['totals'][s]for s in ('pier','upper','inlet','rise','outer')]==
         [168,168,168,168,169],'minimum bills')
    need(w['main']==[691,708,715,714]and w['bypass']==[700,717,724,723]and w['deep']==[700,699] and
         sum(s[2]is None for s in w['other']['rows'])==12,'door invoice')
    need([b[k]for k in ('first9','lower','west','ms','westMs','gap')]==[1344,2019,2131,34323,36227,868],'stage')
    v=ROOT/'fork1/race_resume/result.json';p=read(v)
    need(sh(v)==x['limits']['official']and p['valid']and p['completed']and
         p['recorded_from_start'] and p['native_ticks_100ns']==b['upper']*170000 and
         p['paid_game_ticks']==2887 and not p['strict_target_met'],'upper')
    print('prices',w['main'],w['bypass'],b['gap'],flush=True)
    tests=perturb(z,a);more=diagnostics(z,a)
    law=prove(a,write)
    need(len(law['log'])==33 and [len(law['inverse'][k])for k in ('post','lower','higher')]==[50,29,29],
         'proof count')
    print('Lean',len(law['log']),'negative',len(tests),flush=True)
    positive=arc_test.test()
    h=positive['handoff']
    need([positive['readback']['cases'],h['testCount'],h['landings'],h['unique'],h['warm']]==
         [2169,170,154,35,28],'positive cases')
    modules=['verify_arcade','arc_receipts','arc_test','arc_logic','tolls','pedestal','brine','bridge8',
             'entrydry','coast','delivery','dryb','lag','canopy']
    paths=[k+'.py' for k in modules]+[k+'.json' for k in z]+['dry.cpp','Budget.lean','ArcLaw.lean','Arcade.lean']
    need(all(Path(sys.modules[k].__file__).parent==PATH for k in modules[1:]),'imports')
    return dict(parents=parents,files={k:sh(PATH/k)for k in paths},physical=env,geometry=lay,
            evidence=evidence,**x,logic=law,negative=tests,contrast=more,checks=positive,
            liveGameAdvanced=False)
def full(k):
    need(k in ('river','pier','upper','inlet','east108','lag','brine','extra'),'which replay')
    if k in ('river','pier','upper'):return coast.coast(k)
    return {'inlet':entrydry.run,'east108':delivery.repeat,'lag':lag.lag,'brine':brine.brine,
            'extra':lambda:bridge8.late(False)}[k]()
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--replay')
    a=ap.parse_args()
    if a.replay:
        need(not a.write,'read only')
        full(a.replay);print('matched',a.replay,flush=True)
    else:
        z=audit(a.write)
        p=PATH/'certificate.json'
        data=(json.dumps(z,ensure_ascii=False,indent=1)+'\n').encode()
        if a.write:p.write_bytes(data)
        need(p.read_bytes()==data,'certificate')
        print('verified',z['bill']['ms'],z['bill']['westMs'],len(z['negative']),len(z['logic']['log']),
              z['checks']['readback']['cases'],sh(p))
~~~~~~
