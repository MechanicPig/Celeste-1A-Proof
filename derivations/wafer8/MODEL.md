# wafer8 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Wafer.lean](Wafer.lean)

- [Crumb.lean](#src-crumb-lean)
- [layers8.py](#src-layers8-py)
- [verify_wafer.py](#src-verify-wafer-py)
- [wafer.py](#src-wafer-py)
- [wafer_geo.py](#src-wafer-geo-py)

<a id="src-crumb-lean"></a>
## Crumb.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Wafer

theorem shortSlot (g h : Int)
    (slot : 1856 ≤ g) (step : g ≤ h + 4) : 1850 < h := by omega

theorem noLanding (x y : Int)
    (side : 2536 ≤ x)
    (wall : x ≥ 2525 → y ≥ 1672)
    (bottom : y < 1672) : False := by omega

theorem noEarlyDrop (b F endY n : Int)
    (b0 : b ≤ 1000*F) (move : 1000*endY ≤ b + 4001*n)
    (hole : 115 ≤ endY) (bad : 1000*F + 4001*n < 115000) :
    False := by omega

theorem rightBound (x r n gain endX : Int)
    (pay : 72000 * (endX-x-7*n) ≤ gain)
    (short : gain ≤ r)
    (cut : r < 72000*(341-x-7*n))
    (success : 341 ≤ endX) : False := by omega

-- No uniqueness of the represented state is part of this argument.
inductive Carries (α : Type) (step : α → α → Prop) (mark : α → Prop) : α → Prop where
  | finish {s} : mark s → Carries α step mark s
  | move {s t} : step s t → Carries α step mark t → Carries α step mark s

theorem necessary {α : Type} (step : α → α → Prop) (finish chosen : α → Prop)
    (goal : ∀ s, finish s → chosen s)
    (edge : ∀ s t, step s t → chosen t → chosen s) {p}
    (path : Carries α step finish p) : chosen p := by
  induction path with
  | finish g => exact goal _ g
  | move e _ h => exact edge _ _ e h

theorem prefixAlive (k n : Nat) (live : Nat → Prop)
    (small : k ≤ 46) (covers : 48 ≤ n) (test : ∀ j, j ≤ n → live j) :
    live k := by apply test; omega

theorem layers (a b c d : Prop)
    (go : a) (ab : a → b) (bc : b → c) (cd : c → d) (reject : ¬d) : False :=
    reject (cd (bc (ab go)))

theorem tariff (west tower drop next fin : Int)
    (w : 256 ≤ west) (r : 56 ≤ tower) (d : 47 ≤ drop)
    (n : 10 ≤ next) (f : 29 ≤ fin) :
    668 ≤ west+30+tower+drop+next+fin+6*40 := by omega
~~~~~~

<a id="src-layers8-py"></a>
## layers8.py

[回到本节](README.md)

~~~~~~python
from wafer import *
posts=WAF/'oven'
def rim8(s):
    # A valid east door crosses the last wall through the 1768..1786 corridor.
    # Physical vertical reaches, all movement phases after day d.
    return chan.inject(s,'    census(0,x);',r'''    int n=stopAt-day;
    if(n<=24){
        int right=max(1950,int(a.r));for(int w:a.wr)right=max(right,w);
        int scale=n<=12?148:179;
        if(right<HI && (341-x-7*n)*72000LL>1LL*scale*n*(2*right+246*(n+1)))return;
    }
    // No bonus below the 1856 support before the 1784 slat.
    if(y<115&&max(y+1,50)*1000+4001*n<115000)return;
    census(0,x);''')
def bake6(k):
    if k=='thin46':
        z,_=bake6('firm')
        return Scheme('cookie',46,z.mode,z.source),'head46'
    if k=='cookie':
        z,_=bake6('firm');return Scheme('cookie',46,z.mode,z.source),'firm'
    if k=='plane':return taste(38),None
    if k=='slow':return taste(39),None
    if k=='steam':n,m,c=48,64,0
    if k=='dish':n,m,c=48,64,'thin'
    if k=='firm':n,m,c=48,64,'wide'
    u=taste(n,m)
    s=rim8(u.source)
    if c:s=su.pcode(s,'wafer'+c)
    return Scheme('throat',n,m,s),dict(steam=None,dish='steam',firm='dish')[k]
su.rules['waferthin']=r'''
    if(day<=9)flags|=1+2+4;
    if(x<220&&y>=40&&y<116){
        flags|=2+4;
        if(channel>=1120)flags|=1+8;
    }
    if(x>=150&&y>=90){
        flags|=1+2+4+128;
        if(channel>=1100)flags|=8+32;
    }
'''
su.rules['waferwide']=r'''
    flags|=1+2+4+128;
    if(x>90||day<7||channel>=1500)flags|=8+32;
    if(x>=190)flags|=16;
'''
def aperture46(write=False):
    import struct
    f=posts/'head46.bin';v=(posts/'firm.bin').read_bytes()
    k=0
    for i in range(1,49):
        n=struct.unpack_from('<I',v,k)[0]
        need(n<8000000,'length')
        k+=4*(n+1)
        if i==46:hi=k
    need(k==len(v),'payload')
    if write:
        with f.open('xb')as z:z.write(v[:hi])
    need(f.read_bytes()==v[:hi],'all 46')
    return [hi,k,sh(f)]
def cook8(key,model=bake6,kind='both',san=False):
    if key=='thin46':aperture46()
    z,p=model(key)
    r=go(key,z,gravure,p,posts,kind,san,timeout=540)
    return r
def cooking(args,model=bake6):
    phase='both';ubsan=False
    for t in args:
        if t in ('both','make','check','read','test'):phase=t;continue
        if t=='san':ubsan=True;continue
        if phase=='test':
            a,p=model(t);w=trial8(t,a,1,posts/(p+'.bin')if p else None)
            print([j for j in w.splitlines() if j.startswith('Goal')],flush=True)
        else:cook8(t,model,phase,ubsan)
if __name__=='__main__':cooking(sys.argv[1:])
~~~~~~

<a id="src-verify-wafer-py"></a>
## verify_wafer.py

[回到本节](README.md)

~~~~~~python
"""Four dated panels at the red east cut; keep the full room graph."""
from wafer_geo import *
import argparse,struct
wafer_parent='d5dd4d1240e8f28e0937a1c571db4363b1cf089c3caf43bf7c3cb8b0ec5b851e'
wafer_names=('steam','dish','firm','thin46')
def seal8():
    v=cert('gantry12a')
    need(sh(D0/'certificate.json')==wafer_parent and v['raw']==[2333,2415],'parent')
    for k,d in v['files'].items():need(sh(D0/k)==d,'parent file '+k)
    need(v['bill']==accounts_12a()['bill'],'bill')
    parents={**v['parents'],'gantry12a':wafer_parent}
    for k in ('anchor8','tunnel6a','iris1','capstan','keel8','channel6'):
        parents[k]=sh(P/k/'certificate.json')
    for k,d in parents.items():need(sh(P/k/'certificate.json')==d,'ledger '+k)
    return parents
def sets8():
    wire=aperture46()
    all8={};total=[0,0,0]
    for k in wafer_names:
        sc,prev=bake6(k)
        row=chan.row(posts,k,sc,posts/(prev+'.bin')if prev else None)
        a=row['entry']['data'];b=row['checked']['checks']
        need(a['roots'][1]==559*150 and sc.ticks==(46 if k=='thin46'else 48),'panels')
        need(bool(a['first'])==(k!='thin46'),'terminal check')
        total=[x+y for x,y in zip(total,b,strict=True)]
        if k=='thin46':
            need(a['roots']==[0,83850,0]and a['slots']==0 and b==[863056962,863056962,0],'absence')
            # This is not a check performed by just discarding the last two
            # *answers*: every day record of the 46-day forward run is new.
            need((posts/'thin46.bin').read_bytes()==bytes(4*46),'no successful projections')
        all8[k]=row
    need([q['entry']['data']['first']for q in all8.values()]==[39,41,47,0],'sensitivity')
    # First full-horizon attempt gave the verifier two trailing records.
    # The second run has an independently valid input file and agrees in
    # every generated output; do not reuse the first run's audit.
    a=read(posts/'cookie.entry.json');b=all8['thin46']['entry']
    need(a['incoming']==sh(posts/'firm.bin')and a['incoming']!=b['incoming'],'negative length')
    for ext in ('out','bin','gz'):
        need(sh(posts/('thin46.'+ext))==sh(posts/('cookie.'+ext)),'forward disagreement')
    return dict(prefix=wire,rows=all8,checks=total)
def tails8(discount=47):
    return [(('@','7z','8z','8zb',s),'wafer',discount)for s in ('8','7','9z')]
def via8(spec):
    b=anchor.before
    w='7z 8z 8zb 8 8b 9'
    z=b.build(spec);p=b.sweep(z)
    t=b.tight(z,p,w)
    return sum(c+f for _,c,f,_ in t),t
def receipt8():
    base=anchor.afloat(186)
    need(anchor.before.duel(base)['root']==cert('ridge6c')['dfa']['root'],'old prices')
    a=base+tails8()
    new=anchor.before.duel(a);Y=via8(a)
    need(new['proof']['result']==[636,636,636]and via8(base)[0]==636 and Y[0]==668,'scope')
    need(via8(base+tails8(46))[0]==667,'negative')
    return dict(fees=tails8(),price=Y,dual=new['proof']['result'],alternatives=new['root'])
def validate_wafer(write=False):
    f=WAF/'certificate.json'
    need(not(write and f.exists()),'sealed')
    claims=receipt8()
    g=record8();p=seal8();r=sets8()
    lean=chan.panes.proofs(write,WAF,'Crumb.lean','Wafer')
    K='Level Player Actor Spring Refill JumpThru Spikes WallBooster ZipMover'.split()
    z={k:sh(KB/(k+'.cs'))for k in K}
    inputs={k:sh(WAF/k)for k in ('wafer.py','layers8.py','wafer_geo.py','verify_wafer.py','Crumb.lean','Wafer.lean')}
    x=json.loads(json.dumps(dict(parents=p,files=inputs,sources=z,geometry=g,logic=lean,account=claims,
                 layers=r,bill=cert('gantry12a')['bill'],gameAdvanced=False)))
    keep(f,x,write)
    print('Wafer',claims['price'][0],claims['dual'],r['checks'],len(lean),sh(f))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    p.add_argument('--arcs',choices=wafer_names)
    p.add_argument('--sanitize',action='store_true')
    t=p.parse_args()
    if t.arcs:
        need(not t.write,'audit')
        cook8(t.arcs,kind='read',san=t.sanitize)
    else:validate_wafer(t.write)
~~~~~~

<a id="src-wafer-py"></a>
## wafer.py

[回到本节](README.md)

~~~~~~python
"""How expensive can the eastern closure be for a history that crossed 8z's upper slot?"""
from pathlib import Path
import sys
sys.setrecursionlimit(max(6500,sys.getrecursionlimit()))
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'gantry12a'))
from verify_gantry_upper import *
import gate_top12
WAF=Path(__file__).resolve().parent
def gravure(tag=None):
    b=atlas()[1]['8zb']
    spikes=[(t['x']-2352,t['y']+1904-3,t['width'],3)for t in b['entities'] if t['type']=='spikesUp']
    return tile(2352,1904,spikes)
def pattern(s):
    s=between(s,'inline int boardAt(', 'inline bool lip(','''inline int boardAt(int x,int){
        return x>=141&&x<=171?48:284;
}
''')
    s=between(s,'    if((x>92&&x<116','    for(int b=(y-h0')
    s=between(s,'    if(y>240)return;', '    Meta &m=at(x,y);','''    if(y>=248||x<28)return;
    req(x<=340&&y>=12,"headroom");
    if(x>=215&&x<=249&&y>=89&&y<=139)a.charged=1;
''')
    s=between(s,'    const int g=2920-y;','    trans[2]++;','''    const int g=1904-y;
    census(0,x);census(1,y);
    if(x>=140)census(2,x);if(x>=144)census(3,y);
    if(x>=220)census(4,x);
    if(x>=200)census(5,a.r);if(x>=210&&a.charged)census(6,x);
    if(x>=88&&y>=92)census(7,int(a.r));
    if(x>=132&&y>=125)census(8,int(a.r));
    if(x>=148&&g>=1856)census(9,int(a.r));
'''.replace(');if(',');\n    if('))
    s=s.replace('421','341').replace('x<10','x<20').replace('if(b<10)','if(b<20)')
    return compress_arcs(pipe(s,130,10))
def mass(z=0):
    # g=1844..1874 -> y=30..60. Both clocks & stocks on exit, reset
    # from the only western spawn also included.
    src=su.coldBody()
    src=src[src.index('constexpr char entryType='):src.index('#ifndef PROFILE')]
    src=su.overlay(src,[
      ('for(int x=44;x<=92;x++)for(int y=125;y<=129;y++){','''for(int x=28;x<=68;x++)for(int y=30;y<=60;y++){
        if(rock(x,y))continue;
        for(int c:{0,1}){'''),
      ('a.charged=1','a.charged=c'),('a.kick=9;','a.kick=0;'),
      ('a.u=a.d=240*YS;','a.u=290*YS;a.d=240*YS;'),
      ('            b.vy(170*YS);','            b.u=170*YS;b.d=0;')])
    return src[:src.rfind('}')]+ '}\n}\n'
def taste(n=32,mode=64,gate=None):
    v=pattern(fixed12())
    v=between(v,'constexpr char entryType=', '#ifndef PROFILE',gate or mass())
    return Scheme('wafer8',n,mode,v)
def trial8(tag,s,watch=1,base=None):
    old=gate_top12.D0;gate_top12.D0=WAF
    try:return hist(tag,s,watch,base,grid=gravure)
    finally:gate_top12.D0=old
if __name__=='__main__':
    for k in sys.argv[1:]:
        n,mode=map(int,k.split('_'))
        r=trial8('trial'+k,taste(n,mode))
        print([q[:60]for q in r.splitlines()if q.startswith('Goal')])
~~~~~~

<a id="src-wafer-geo-py"></a>
## wafer_geo.py

[回到本节](README.md)

~~~~~~python
"""Consequences checked on full global solid tiles. No image sampling."""
from layers8 import *
def open8(F,x,g,h=6):
    return not any((u,v)in F for u in range((x-4)//8,(x+3)//8+1)
                    for v in range((-g-h)//8,(-g-1)//8+1))
def record8():
    M,r,_,F=atlas()
    b=r['8zb']
    def dims(v):return [v[i] for i in ('x','y','width','height')]
    need(dims(b)==[2376,-1888,320,216] and dims(r['8z'])==[2056,-1888,320,304],'west')
    need(b['spawns']==[[2384,-1856],[2688,-1768]],'spawns')
    need([a['type']for a in b['triggers']]==['cameraTargetTrigger'],'no change')
    need(dims(r['8'])==[2696,-1856,320,180]and dims(r['9z'])==[2696,-2048,320,192]and
         dims(r['7'])==[2536,-1672,320,216],'destinations')
    def band(x,a=1657,c=1906,h=6):
        return [g for g in range(a,c+1)if open8(F,x,g,h)]
    # Anchor's western ceiling and the second obstruction. Even if
    # the adjacent higher tiles have empty space beyond the roof.
    need(all(band(x)==list(range(1856,1867))for x in range(2368,2388)),'portal')
    need(all(max(band(x))==1850 for x in range(2421,2444)),'next throat')
    need(all(max(band(x))<=1874 for x in range(2380,2693)),'roof')
    need(all(band(x)==list(range(1768,1787))for x in range(2677,2697)),'east hole')
    # Check the maximum body ranges at the new room and the whole upper shield:
    # there is no free up-escape above an ignored row; lateral wiggle checks
    # use the same rock tests as the controller.
    need(all(not open8(F,x,g)for x in range(2372,2701) for g in range(1875,1907)),'strip')
    # Below the map: at x>=2525 the bottom is solid as far as the
    # possible next falling step. At x<2525 the room below is absent.
    need(all(not open8(F,x,g) for x in range(2525,2693)for g in range(1648,1672)),'basement')
    for v in r.values():
        x,y,w,h=dims(v)
        need(x>=2525 or x+w<=2380 or y>=-1636 or y+h<=-1672,'left below')
    spawns=b['spawns']
    d=lambda x,y,t:(x-t[0])**2+(y-t[1])**2
    f=min(d(x,-g,spawns[1])-d(x,-g,spawns[0])
          for x in range(2360,2433) for g in range(1835,1886))
    need(f>0,'respawn')
    t=[a for a in b['entities']if a['type']not in ('strawberry','spikesUp','spikesDown')]
    need(sorted((a['type'],a['x'],a['y'],a.get('width',0))for a in t)==
         [('jumpThru',2496,-1856,24),('refill',2584,-1792,0)],'items')
    hz=[[a['type'],a['x'],a['y'],a.get('width')]for a in b['entities']if a['type'].startswith('spikes')]
    need(len(hz)==8,'spikes')
    need(all(X+5<2493 or X-5>2523 or -g<1825 or -g>1870 for _,X,g,w in hz),'board clear')
    need(all(X+w<=2489 or X>=2527 or -g<1825 or -g>1870 for _,X,g,w in hz),'blockers')
    # Refill 16x16, collision body at most 11 high. Check a superset.
    crystals=[]
    for x in range(200,261):
        for y in range(75,157):
            if x-4<240 and x+4>224 and y>104 and y-11<120:
                need(215<=x<=249 and 89<=y<=139,'crystal support')
                crystals.append((x,y))
    loans=[]
    for a in r['8z']['entities']:
        if a['type']=='zipMover':
            need(all(xx==a['x'] for xx,yy in a['nodes']),'horizontal force')
            loans.append([a['x'],a['y'],a['nodes']])
    need(len(loans)==1,'motors')
    floors=set()
    for x in range(2380,2693):
        for g in range(1780,1864):
            if open8(F,x,g)and not open8(F,x,g-1):floors.add(g)
    need(floors=={1784,1856},'low snap')
    tags=[sum(open8(F,x,g,h)for x in range(2380,2421)for g in range(1844,1875))for h in (6,11)]
    return dict(portal=[2368,2387,1856,1866],roof=[2421,2443,1850],last=[2677,2696,1768,1786],
            active=tags,hazards=hz,rider=loans,spawn=f,crystals=len(crystals),floors=sorted(floors),
            tiles=hashlib.sha256(gravure().encode()).hexdigest())
if __name__=='__main__':print(record8())
~~~~~~
