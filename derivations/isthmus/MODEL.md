# isthmus · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Isthmus.lean](Isthmus.lean)

- [audit.py](#src-audit-py)
- [chain.py](#src-chain-py)
- [cut.py](#src-cut-py)
- [gates.py](#src-gates-py)
- [inverse.py](#src-inverse-py)
- [meter.py](#src-meter-py)

<a id="src-audit-py"></a>
## audit.py

[回到本节](README.md)

~~~~~~python
"""Replayable 1A isthmus certificate. Default read-only; no game bridge."""
from cut import *
import cut,chain,gates,meter,inverse
import argparse,subprocess
from copy import deepcopy

def lean():
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    p=subprocess.run([str(exe),'-DwarningAsError=true',str(C/'Isthmus.lean')],
          capture_output=True,text=True,encoding='utf8',timeout=90)
    names='shore stripe monoP monoD cover lease addDebt meter joint middle tally lastEast arithmetic'.split()
    lines=p.stdout.splitlines()
    need(not p.returncode and all(not q in p.stdout+p.stderr for q in ('sorryAx','Lean.ofReduceBool')) and
        len(lines)==len(names) and all("'Isthmus."+n+"'" in l for l,n in zip(lines,names)),p.stdout+p.stderr)
    return lines
def challenge(view):
    m,r,at,F=atlas();k=read(P/'landmarks/certificate.json')
    checks=[]
    def reject(fn,msg):
        try:fn()
        except ValueError as e:need(msg in str(e),('wrong test',str(e),msg))
        else:raise ValueError('accepted fault '+msg)
        checks.append(msg)
    for name,target,message in [('6','6b','lower bypass'),('7zb','7z','lower bypass'),
         ('6b','7','upper bypass'),('7z','9','9 chain')]:
        h=deepcopy(k['projection']);h[name].append(target)
        reject(lambda:paths(h),message)
    reject(lambda:roof6(F-{(290,-173)},r,k),'6b lintel')
    reject(lambda:script(F-{(172,-144)},r,read(P/'passgraph/certificate.json')['clock']),'long divider')
    reject(lambda:gates.beforeD(F,r,grids(F-{(212,-134)},r)),'bar changed')
    # The pilot enumerated snap supports down to -1058, not the
    # entire seam band. Preserve the counterfactual and price delta.
    need(view['pre']['support']['6'][-4:]==[-1056,-1048,-1040,-1032],'short floor list')
    roots=tuple(view['pre']['support']['6'])
    capped=tuple(s for s in roots if s<=-1058)
    affected=[]
    for z,a,b,f,total in view['pre']['offers']:
        oldA=view['pre']['firstB']+max(0,gates.down(-1159,-z,capped)-1)
        oldB=b+max(0,gates.down(-1127,-z,capped)-1)-max(0,gates.down(-1127,-z,roots)-1)
        if (oldA,oldB)!=(a,b):affected.append([z,oldA,oldB,a,b])
    need(len(affected)==20 and affected[0]==[1029,63,63,61,61],'missed floor regression')
    # Let the old long, non-coincident clocks be mixed into the new ledger.
    # This mutation is caught by re-inverting the values, not by replay.
    new=deepcopy(view)
    new['late']['table'][0][1]+=1
    reject(lambda:inverse.find(new),'upward convolution')
    altered=deepcopy(view)
    altered['pre']['offers'][31][1]+=1
    reject(lambda:inverse.find(altered),'downward convolution')
    # One additional advance before the lock removes our proof; not a path.
    extra=view['talk']['final']+4001
    need(extra>=1152000>view['talk']['final'],'stale lock bound')
    return dict(rejected=checks,oneExtraFreeRead=extra,oldSupportCounterfactual=affected)

def parents():
    names=['landmarks','passgraph','baton','spindle','ridge','passage','arch','underpass','returngate','bubblegate']
    z={n:read(P/n/'certificate.json')for n in names}
    hashes={n:sh(P/n/'certificate.json') for n in names}
    for k,h in z['spindle']['parents'].items():
        need(h==sh(P/k/'certificate.json'),'stale middle')
    for k,h in z['arch']['rail']['parents'].items():
        need(h==sh(P/k/'certificate.json'),'stale last')
    need(z['underpass']['bound']['sources']['arch/chapter.json']==sh(P/'arch/chapter.json')
          and z['underpass']['bound']['bill']['old']==111 and z['underpass']['summary']['total']==1036,
          'not the same bill')
    need(z['spindle']['timing']['dt']==dt and z['spindle']['timing']['waits']==[6,9,10,12,30]
         and z['spindle']['sections']['rooms']['6c']==[2328,-1456,320,180]
         and z['spindle']['sections']['rooms']['6b']==[2008,-1384,320,288],'spindle scope')
    need(z['arch']['rail']['bill']['first12']==148 and z['passage']['bill']['E'][1:]==[435,484] and
          z['arch']['rail']['bill']['first11E']==232,'branch normalization')
    need(z['baton']['bill']['startTo6']==547 and z['spindle']['bill']['first9']==490 and
         z['spindle']['bill']['coil']==135,'cheap skeleton')
    need(all(sh(KB/(n+'.cs'))==h for n,h in z['spindle']['sources'].items()),'source')
    need([rate(i) for i in [40,160,185,240,290,352]]==[1000,3000,3167,4001,5000,6000],'float margins')
    return hashes
def prices(bill):
    a=read(P/'underpass/certificate.json')
    rows=a['table']
    gate=bill['WtoE']
    out=[[w,sum(y[-2]<w+gate for y in rows)]for w in range(1954,1982)]
    need(out[-1]==[1981,1036] and out[-2]==[1980,1032] and max(y[-2]for y in rows)==2099,
         'price transfer')
    need(bill['lower']==1621 and bill['lowerMs']==27557 and bill['westOnly']==1740 and
        bill['upper']==2887 and min(bill['midStandard'],bill['midOrbit'])==513 and
        bill['firstFork']==1209,'ledger')
    return out
def build():
    parent=parents()
    v=chain.main()
    need(v['pre']['convolution']==[95,117,109]and v['late']['best']==[86,67,72]
         and v['lease']['wash']==14 and v['talk']['final']==1150082,'stage change')
    v['clock']=meter.framework()
    v['logic']=lean()
    v['inverse']=inverse.find(v)
    v['postSpring']=inverse.raw_clocks(v)
    v['challenges']=challenge(v)
    v['removals']=prices(v['bill'])
    v['parents']=parent
    v['impl']={n:sh(C/n)for n in ('audit.py','chain.py','cut.py','gates.py','inverse.py','meter.py','Isthmus.lean')}
    v['films']=meter.control()
    v['liveAdvanced']=False
    print('intersections',v['closures']['walls'],v['closures']['last'],'doors in controls',v['films']['transfers'])
    print('paired rows',v['inverse']['handoffs'],'rejected changes',len(v['challenges']['rejected']))
    print(v['bill'])
    return v
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    opt=ap.parse_args()
    v=build()
    path=C/'certificate.json'
    if opt.write:path.write_bytes((json.dumps(v,ensure_ascii=False,indent=1)+'\n').encode('utf8'))
    need(v==read(path),'certificate drift')
    print('isthmus verified')
~~~~~~

<a id="src-chain-py"></a>
## chain.py

[回到本节](README.md)

~~~~~~python
"""Check the time and geometry partitions on both sides of the handoffs."""
from cut import *
import cut,gates,meter
def ledge(F,r,old):
    # One vertical mover, with or without a pending hop displacement.
    s=old['timing'];need(s['waits']==[6,9,10,12,30] and s['rail']['48'][1]==3,'wrong rise clock')
    # Derive outward rounding from the native easing phases.
    import subprocess
    path=P/'gateway/zipaudit.ps1'
    samples=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(path)],
        capture_output=True,encoding='utf8',check=True,timeout=30).stdout)
    high=[math.ceil(48*Q(j['e'])+Q(33,64))for j in samples if j['s']==2]
    need(len(high)==31 and high[15]<=16 and max(high)<=49,'first sweep')
    # r full reads before the last carrier event. Permit r+2 phase
    # advances, 2 old changes of suffix credit and 15 additional phases.
    # Every unspent advance thereafter costs no more than 3.
    lease=[]
    for i in range(61):
        phase=min(30,i+2+15)
        z=1166+high[phase]+6
        need(z<=1199+3*i,'grant exceeds line')
        lease.append([i,phase,z])
    # Regardless of age or reopening, a contiguous 15-phase window
    # cannot cross both the peak and trough of the lease in a way
    # that would credit a second rise (wait at endpoints).
    need(max(lease[t][2]for t in range(61))<=1226,'highest exit credit')
    # Pre-crediting ascent before a capped plate is generally wrong.
    # Maintain [height + future positive offsets] while the pointer
    # could be pending. Index 12 is the main step after the last
    # possible offset read; do not require slack after that point.
    bands=[[1199000,1226000]]
    for j in range(12):
        l,u=bands[-1]
        need(1130000+55000<=l and u+7000<=1290000,('plate ate future rise',j))
        bands.append([gates.above(v,5000,(1128,1288,1328))for v in (l,u)])
    need(bands[11][1]==1283000 and bands[12][1]>1283000,'lifetime counterfactual')
    p=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    hop=p[p.index('private void ClimbHop()'):p.index('private bool SlipCheck(')]
    need('forceMoveX = 0;' in hop and 'forceMoveXTimer = 0.2f;' in hop and
         'climbHopSolidPosition = climbHopSolid.Position;' in hop and
         'else if (climbHopSolid != null && climbHopSolid.Position != climbHopSolidPosition)' in p,
         'follow reset')
    # Last real use of a moving block is too far below the eastern sill.
    # 1288 slats are X-disjoint. Slat 1328 cannot overlap either.
    wash=gates.up(1226,1304,(1288,1328),5000)
    need(wash>=14 and max(j[1]+j[3] for j in old['sections']['facts']['6b'] if j[0]=='zipMover')<=2256,'lift wash')
    need(r['6b']['spawns']==[[2016,-1128],[2320,-1304],[2016,-1312]] and
         r['6c']['spawns']==[[2336,-1304]] and
         not r['6b']['triggers'] and not r['6c']['triggers'],'respawn')
    need(not any(q['type']in ('jumpThru','zipMover','fallingBlock')for q in r['6c']['entities'])
         and min(e['y']for e in r['6c']['entities']if e['type']=='spring')==-1328,'static spring')
    return dict(pulse=high,perDate=lease,wash=wash,credit=1199,program=sh(path),prepaidBands=bands)

def free_vertical(h,t,s):
    row=[h]
    while row[-1]<t:
        u=row[-1]
        row.append(max(u,min(s+2,u+7) if u>=s-19 else u)+6)
    return row
def detour(r,k,g):
    # Price special six-door path from 6c around the upper bank.
    need([r[n]['y']for n in ('6c','7z','8z')]==[-1456,-1584,-1888] and
         k['conditionedRoof']['7z']['minUpFoot']==-1587 and
         k['conditionedRoof']['7z']['upFloorXRanges']==[[2164,2188]],'red route')
    for n in ('7z','8z'):
        q=r[n]
        need(not q['triggers'] and sorted({-u['y']for u in q['entities']if u['type']=='jumpThru'})
             ==([1416,1520]if n=='7z'else [1608,1856]),'ledges')
        actuators=sorted([u['type'],u['x'],u['y'],u['height']]for u in q['entities']if u['type']in
                        ('fallingBlock','zipMover','spring','npc'))
        need(actuators==([]if n=='7z'else [['fallingBlock',2280,-1816,16],['zipMover',2216,-1768,32]]),'lifts')
    # Even before triggering the moving block, reach of the rider must
    # have been touched. Only the lower slat can affect this prefix.
    early=free_vertical(1451,1579,1520)
    late=free_vertical(1590,1725,1608)
    need((len(early)-1,len(late)-1)==(20,21),'alt price')
    return dict(before8z=early,trigger8z=late,cost=6*40+20+21+23)
def short(g,first,end,limit,omit):
    found=[];stack=[(first,())];seen=set(stack)
    for u,a in stack:
        for v in g[u]:
            if (u,v)in omit:continue
            path=a if v=='1' else a+(v,)
            if len(path)>limit:continue
            if v==end:found.append(list(path))
            elif (v,path)not in seen:stack.append((v,path));seen.add((v,path))
    return sorted(found,key=lambda t:(len(t),t))

def cases(g,via):
    a=short(g,'6','6b',3,early)
    need(a==[['6a','6b']],'lower orbit')
    b=short(g,'6b','6c',2,middle)
    need(b==[['6c']],'mid orbit')
    t=short(g,'6c','9',7,last)
    need(t[0]==['7','8','8b','9'] and len(t[1])==6,'trunk')
    costs=[]
    for v in t:
        # All paid doors here are ordinary cameras.
        need(v[-2:]==['8b','9'] and v[-3]=='8' and not set(v)&{'6zb','s1','11z','10a','10'},'special clock')
        n=len(v)
        if n==4:
            why='direct';value=40+95+68+68 # plus body out of 6c
        elif n==7:
            why='long';value=7*40+23
        elif v==['7z','8z','8zb','8','8b','9']:
            why='sides';value=via
        elif ['7','8','8b','9']==v[-4:] and v[-5]=='6c':
            why='late';value=6*40+36+28+23
        elif v[:2]==['7','8']:
            why='early';value=6*40+36+23+12
        else:raise ValueError(v)
        costs.append([v,why,value])
    need(all(val>=302 for _,why,val in costs[1:]),'short enough to change cap')
    # 8+ transitions allow just the old rate on the rest and the
    # 23-body universal price from the LAST 8b, entered from 8.
    need(7*37+61>=302 and len(t)==27,'long tail')
    return dict(into6b=a,into6c=b,after6c=costs,cap=302)
def ledger(pre,later):
    s=read(P/'spindle/certificate.json')
    t=read(P/'baton/certificate.json')['bill']['firstSix']
    need([v[1]for v in t]==[57,64,58,35,54,51]and
         [v[3]for v in t]==[95,104,112,91,111,117]and s['bill']['coil']==135,'base')
    # Keep previous reload charges and all slack on the first socket.
    start=[min(n+40-(2 if name=='1' else 0),retry,around)for name,n,_,retry,around,old in t]
    need(start==[95,104,98,75,94,91],'early')
    low=pre['price'];climb=min(later['best'])
    # Non-direct after first 6b: first 6c -> 7 from -1378 or lower
    # costs at least 12 (even a restart costs 28). The other room
    # words are separately priced at >=302. This last estimate
    # does not depend on when the vertical vehicle was triggered.
    reroute=low+40+gates.afterD(1097)+3*37+min(302,4*40+12+36+28+23)
    main=low+3*40+climb+55+40+28+40+28+40
    mid=min(main,reroute)
    need(s['calendarPeaks'][0][-1]==1664036 and s['calendarPeaks'][1][-1]==1804543 and
         s['calendarPeaks'][3][-1]==2186006,'upstream horizon')
    coil=min(59+2*40,4*37,28+27+21+2*38,34+40+28+40)
    arch=read(P/'arch/chapter.json')
    west=read(P/'underpass/certificate.json')['bound']['bill']
    need((arch['E'],west['West'],west['WtoE'])==(409,524,115) and
        read(P/'ridge/certificate.json')['bill']['first11East']==84,'old tail')
    # 11E: charge all 46 live; retain 2 off on a reload.
    # 12/12a unchanged, includes all other routes to first end.
    east11=min(46+40,28+19+38)
    trunk=min(east11+148,74+57+104)
    east=min(139+trunk+40,435,484)
    # 10->9b and 9b->10a, ordinary. In a 3-door route only
    # the first room is sharpened. 11z case remains independent.
    beforeE=min(min(15,28)+40+min(24,28)+40,5+40+2*37,4*37)
    west=min(beforeE+east,567)
    fork=sum(start)+mid+coil
    return dict(start=start,first6=sum(start),first6b=low+40+gates.afterD(1097),
         midStandard=main,midOrbit=reroute,to9=mid,first9=sum(start)+mid,coil=coil,firstFork=fork,
         E=east,post11=trunk,W=west,WtoE=beforeE,priceMatch=2099+1-beforeE,
         westCut=2887-west,eastCut=2887-east,upper=2887,westOnly=fork+west,
         lower=fork+min(east,west),lowerMs=17*(fork+min(east,west)))
def main():
    m,r,a,F=atlas();k=read(P/'landmarks/certificate.json')
    result=cut.main()
    s=read(P/'spindle/certificate.json')
    result['lease']=ledge(F,r,s)
    result['pre']=gates.beforeD(F,r,result['gates'])
    result['late']=gates.house()
    result['via']=detour(r,k,k['projection'])
    result['paths']=cases(k['projection'],result['via']['cost'])
    result['bill']=ledger(result['pre'],result['late'])
    return result
if __name__=='__main__':
    m=main();print(m['lease']['wash'],m['bill'])
~~~~~~

<a id="src-cut-py"></a>
## cut.py

[回到本节](README.md)

~~~~~~python
"""Directed isthmus before the first 9. Check the geometry at the
time of horizontal movement, not merely at the sampled destination.
Opaque branches are kept unless cut is proved for this history.
"""
import sys,math,struct,itertools,collections,json
from fractions import Fraction as Q
from pathlib import Path
C=Path(__file__).resolve().parent
P=C.parent
sys.path.insert(0,str(P/'passgraph'))
from export import atlas,sh,box,need,read,ROOT
from interface import KB,sources,cuts,clockproof
fp=lambda a:struct.unpack('<f',struct.pack('<f',a))[0]
dt=Q(fp(.0166667)); E=Q(1,2**18)
def rate(u):
    z=dt*u+E; a=int(z)
    return math.ceil((a+min(1,2*(z-a)))*1000)
def script(F,r,pk):
    # Before the first 6b there is no s1. The only early entrance
    # to the component is a normal 5->6; the old lift is dissipated.
    west=['6','6a','6z','6zb','7zb']
    need(not any(e['type'] in ('zipMover','fallingBlock','birdForsakenCityGem','heartGem')
                 for n in west for e in r[n]['entities']),'new lift')
    need(pk['preLock']==4 and pk['firstReleaseReads']==1 and pk['freshCooldown']==11,'Theo timing')
    n=r['6zb']
    need([(q['type'],q['x'],q['y']) for q in n['entities']]==
         [('crumbleBlock',680,-1184),('bonfire',784,-1056),('npc',760,-1056)] and
         not n['triggers'],'talk room')
    need(box(752,-1056,96,8)<=F and not box(744,-1080,104,24)&F,'floor drift')
    # Check every core height including an already overlapping body.
    feet=[]
    for h in (6,11):
      for x in range(748,845):
        for y in range(-1064,-1051):
            if box(x-4,y-h+1,8,h)&F:feet.append(y)
    need(min(feet)==-1056,'higher talk')
    p=fp(.25);hold=0
    while p>0:hold+=1;p=fp(p-dt)
    need(hold==15 and dt*450>7 and dt*900>14 and rate(240)==4001,'Dummy gravity')
    # v is a bound for upward speed. At 40 gravity jumps, hence
    # the second (below-threshold) branch cannot be omitted.
    v=240;z=1057000+4*4001
    steps=[]
    for i in range(1,64):
        v=max(0,185 if i<=hold else 0,v-14,min(v,40)-7)
        if v==0:break
        z+=rate(v);steps.append([i,v,z])
    need(v==0 and z+4001<1152000,'top not closed')
    need(box(1376,-1152,32,336)<=F,'long divider')
    # Even an unconstrained walk under the whole divider is too low to
    # return to a dispatcher. No side exits past source floor -1028.
    need(816000+(z+4001-1057000)+1000<1028000,'walk under')
    # Keep the complementary doors in the graph: a normal left departure
    # is not ruled out by the script analysis.
    return dict(lowFoot=min(feet),heightDuringLock=steps,final=z+4001,
                coverage=west,oldBound=-pk['scriptFootFloor'])
def ray(F,x0,goal,low,high):
    a=[]
    for y in range(low,high+1):
        x=x0
        while x<goal and not (box(x-3,y-6,8,6)&F):x+=1
        a.append(x+6)
    rows=[]
    for k,group in itertools.groupby(enumerate(a,low),lambda z:z[1]):
        g=list(group);rows.append([g[0][0],g[-1][0],k])
    return rows
def stopped(F,x0,goal,low,high):
    rows=ray(F,x0,goal,low,high)
    need(max(k for a,b,k in rows)<goal,('uncapped side',x0,goal,rows))
    return dict(start=x0,threshold=goal,bands=rows)
def roof6(F,r,k):
    a=r['6b']
    need([a[j]for j in ('x','y','width','height')]==[2008,-1384,320,288] and
        box(2000,-1392,336,16)<=F and not a['triggers'],'6b lintel')
    need(sorted((e['x'],e['y'],e.get('width'),e['nodes'][0])for e in a['entities']if e['type']=='zipMover')==
          [(2096,-1152,32,[2160,-1152]),(2216,-1160,40,[2216,-1208])] and
          min(e['y']for e in a['entities']if e['type']=='jumpThru')==-1328,'roof assist')
    old=k['conditionedRoof']['6b']
    need(old['admittedExtra']==[2324] and old['upFloorXRanges']==[[2324,2324]],'no old clamp')
    # No rise into the cap by any CHECKED 8x6 placement in this band.
    # Include an entry already clamped one pixel inside a wall at either side.
    need(all(box(x-4,y-6,8,6)&F for x in range(2002,2334)for y in range(-1390,-1370)),'open throat')
    need(min(y for x,y in a['spawns'])>-1378 and
         -1370-6>-1379 and -1378>-1379,'first step')
    # A main sweep at a height where leaving the room sideways is possible
    # (including *without* taking the door) must be at -1370 or lower.
    return dict(ceiling=[2000,-1392,336,16],inlet=-1378,
            outsideFirst=-1370,after=-1376,needs=-1379,oldClamp=2324)
def geometry(F,r,k):
    # Geo facts needed only before the named cuts.
    need(k['sourceBeforeH']['6zb']['preHorizontal'][1]==982 and
        k['sourceBeforeH']['7zb']['preHorizontal'][1]==1046,'pre sweep')
    need(box(1024,-1416,16,224)<=F and box(1040,-1392,8,192)<=F and
         box(2000,-1528,16,176)<=F and box(2368,-1856,16,408)<=F and
         box(2528,-1720,16,272)<=F and box(2824,-1704,16,272)<=F,'side curtains')
    need(max(max(e['x'],e['nodes'][0][0])+e['width']for e in r['s0']['entities']if
         e['type']=='zipMover')==1896 and
         not any(e['type']in ('zipMover','fallingBlock','npc')for e in r['7zb']['entities']),
        'distant shove')
    need(k['conditionedRoof']['7']['upFloorXRanges']==[[2716,2732]] and
         k['conditionedRoof']['6c']['upFloorXRanges']==[[2596,2612]],'different top')
    rays=dict(
      talkOrdinary=stopped(F,982,1608,-1213,-1023),
      lowerPocket=stopped(F,1042,1680,-1398,-1200),
      rightFromHeart=stopped(F,1694,1992,-1544,-1470),
      intoSixB=stopped(F,2014,2314,-1224,-1085),
      satelliteUp=stopped(F,2012,2320,-1536,-1379),
      satelliteSide=stopped(F,2012,2320,-1536,-1290),
      upperRed=stopped(F,2382,2528,-1685,-1576),
      upperBlue=stopped(F,2702,3008,-1868,-1690))
    need(max(e[2] for e in rays['satelliteUp']['bands'])<2024,'bad s0 band')
    need(max(e[2]for e in rays['intoSixB']['bands'])==2298 and
         k['sourceBeforeH']['6a']['preHorizontal'][1]==2014,'east reception moved')
    # s0->7z has a *short* side lookup, not the long sweep to 6c.
    # A sealed column around the room boundary handles that case.
    need(all(box(x-4,y-6,8,6)&F for x in range(1998,2021)
            for y in range(-1536,-1352)),'satellite high gap')
    cap=roof6(F,r,k)
    return dict(rays=rays,roof=cap)
def grids(F,r):
    # The bars are five native columns wide so a successful +5 corner
    # adjustment cannot get from one bank to the other without a visit.
    bars={}
    def intervals(x,start,end):
        good=[j for j in range(start,end+1) if not box(x-4,j-6,8,6)&F]
        return [[v[0],v[-1]] for _,a in itertools.groupby(enumerate(good),lambda t:t[1]-t[0])
                if (v:=[j for i,j in a])]
    for name,a,b,y,Y in [('A',1376,1380,-1248,-990),('B',1456,1460,-1248,-990),
              ('C',1604,1608,-1248,-990),('D',1699,1703,-1239,-1001),
              ('E',1887,1891,-1239,-1001),('F',2314,2318,-1416,-1074)]:
        bars[name]=[a,b,y,Y,[intervals(x,y,Y)for x in range(a,b+1)]]
    return bars
def walk(g,stop,omit,source='1'):
    seen={source};todo=[source];cuts=set()
    for n in todo:
        for v in g[n]:
            if (n,v)in omit:continue
            if v in stop:cuts.add((n,v))
            elif v not in seen:todo.append(v);seen.add(v)
    return sorted(seen),[list(x)for x in sorted(cuts)]
early={('6zb','6a'),('6zb','6b'),('7zb','6b'),('7zb','s0')}
middle={('6b','7z'),('s0','7z'),('s0','6c')}
last={('7','7a'),('7','8z'),('7','8zb'),('8z','7'),('8zb','8b'),('7a','8b'),('9z','8b')}
def paths(g):
    h,u=walk(g,{'6b','s0'},early)
    need(u==[['6a','6b']] and not set(h)&{'6c','7','s1','9','7z'},'lower bypass')
    need([n for n in h if '6a' in g[n]and (n,'6a')not in early]==['6'],'not initial')
    j,v=walk(g,{'6c'},middle)
    need(v==[['6b','6c']] and not set(j)&{'7','7z','8','9'},'upper bypass')
    # Late paths truncated at their FIRST 9. Don't use early or middle
    # omissions for any path after the relevant first visit.
    e,t=walk(g,{'9'},last,source='6c')
    need(t==[['8b','9']] and [k for k in e if '8b' in g[k]and(k,'8b')not in last]==['8'],'9 chain')
    first6=walk(g,{'6b','s0','6a'},early)
    need(first6[1]==[['6','6a']],'first 6a must be the horizontal door')
    preIt=walk(g,{'6c','7z'},middle)
    need(preIt[1]==[['6b','6c']],'must see 6c before 7z')
    return dict(pre=h,walls=u,second=j,last=v,before9=e,to9=t,first6a=first6[0],preRed=preIt[0])

def main():
    m,r,a,F=atlas()
    k=read(P/'landmarks/certificate.json');base=read(P/'passgraph/certificate.json')
    need(sources(k,r,F,a,m)==base['native'] and cuts(r,a,F,k)==base['geometry'],'original export or cuts')
    w=script(F,r,base['clock'])
    d=geometry(F,r,k)
    trails=paths(k['projection'])
    return dict(talk=w,geometry=d,gates=grids(F,r),closures=trails)
if __name__=='__main__':
    v=main();print(v['talk']['final'],v['geometry']['rays'])
    for n,s in v['gates'].items():print(n,s[:4],s[4][0])
    print(v['closures'])
~~~~~~

<a id="src-gates-py"></a>
## gates.py

[回到本节](README.md)

~~~~~~python
"""1A middle: heights in thousandths of a pixel. Net direction
assumptions are never made about the samples BETWEEN gates."""
from cut import *
from functools import lru_cache

# H=-F-2min(r,0); B=F+2max(r,0).
def above(a,speed,slats):
    z=a+speed
    for y in slats:
        s=1000*y
        if a>=s-19000:z=max(z,min(a+1000,s+2000)+speed)
        if a>=s-7000:z=max(z,min(a+7000,s+2000)+min(4001,speed))
    return z
def below(a,ledges):
    return 4001+max([a]+[min(a+3000,1000*(s+1))for s in ledges if a>=1000*(s-3)])
def first(a,t,trans):
    u=0
    while a<t:
        a=trans(a);u+=1
        need(u<190,'bad envelope')
    return u
@lru_cache(None)
def up(a,t,plates=(),speed=4001):
    return first(a*1000,t*1000,lambda h:above(h,speed,plates))
@lru_cache(None)
def down(a,t,supports):
    return first(a*1000,t*1000,lambda b:below(b,supports))
def start6():
    # Even the highest possible first position gets its slat for free.
    # t=0 starts with no fast ticks; <=11 cannot request.
    env=[{11:1042000}]
    for t in range(1,50):
        v={}
        for a,h in env[-1].items():
            cost=3000 if a>=10 else 4001
            key=min(11,a+1)
            v[key]=max(v.get(key,0),h+cost)
            if a==11 and t>11:v[0]=h
        env.append(v)
    peaks=[max(x.values())for x in env]
    # Independent convolution over legal number of casts and number of fast reads.
    for t,q in enumerate(peaks):
        shape=[1042000+(t-c)*3000+1001*min(10*c,max(0,t-11-2*c+1))
               for c in range(t+1)]
        need(max(shape)==q,('clock drift',t,max(shape),q))
    return peaks

def surfaces(F,r):
    out={}
    for n in ('6','6a'):
        x=r[n]['x']
        hi=x+r[n]['width']
        slots=set()
        for y in range(-1240,-1024):
            if any(not box(i-4,y-6,8,6)&F and box(i-4,y-5,8,6)&F for i in range(x-12,hi+13)):
                slots.add(y)
        for e in r[n]['entities']:
            if e['type']in ('dashBlock','jumpThru'):slots.add(e['y'])
        out[n]=sorted(v for v in slots if -1205<=v<=-1025)
    return out
def beforeD(F,r,grid):
    # Ordered row conditions. Never rely on meeting a particular x at
    # the END of an update. Cost of two consecutive parts permits one
    # shared read unless separated by a real paid camera move.
    expect=dict(A=[[-1248,-1152]],B=[[-1248,-1160],[-1114,-1032]],
        C=[[-1248,-1128]],D=[[-1058,-1040]],E=[[-1239,-1144]],F=[[-1416,-1416],[-1370,-1304]])
    for n,expected in expect.items():
        need(grid[n][-1]==[expected]*5,('bar changed',n))
    need([v[:2] for v in grid.values()]==[[1376,1380],[1456,1460],[1604,1608],[1699,1703],[1887,1891],[2314,2318]],'bad cuts')
    need(r['6']['spawns']==[[1312,-1040],[1304,-1120],[1608,-1128]] and
        [(t['type'],t['nodes']) for t in r['6']['triggers']]==[('changeRespawnTrigger',[[1304,-1136]])] and
        r['6a']['spawns'][0]==[1624,-1128],'other start')
    need(sorted((e['x'],e['width'],e['y'])for e in r['6']['entities']if e['type']=='jumpThru')==
        [(1304,24,-1040),(1504,40,-1072),(1512,16,-1112),(1560,32,-1120)] and
        sorted((e['x'],e['width'],e['y'])for e in r['6a']['entities']if e['type']=='jumpThru')==
        [(1640,24,-1128),(1664,32,-1080),(1816,40,-1136)],'extra slat')
    s=surfaces(F,r);u=tuple(s['6']);v=tuple(s['6a'])
    peaks=start6()
    A,B=[next(i for i,h in enumerate(peaks)if h>=y*1000) for y in (1152,1160)]
    # From last respawn (perch at most 1120) the 28-paid mask itself
    # pays for most of these. Keep the old two-read discount for this case.
    reset=[28+up(1122,y)-2 for y in (1152,1160)]
    A=min(A,reset[0]);B=min(B,reset[1])
    # The additional cost to 6a below its normal entrance is not
    # inherited from the old independent lower bound. Charge it here.
    south=down(-1152+1,-1114,u)
    table=[]
    for z in range(1029,1203):
        # Upper B or A, low B and C. The low B line spends one
        # possible shared read at each internal cut. min x at the
        # door is 1613, strictly after C.
        ac=B+max(0,down(-1160+1,-z,u)-1)
        bc=A+south-1+max(0,up(1115,max(1128,z),(1120,))-1)
        if z<1128:bc+=max(0,down(-1127,-z,u)-1)
        # 6a starts with zero residues. Allow ALL support heights here.
        drop=down(-z,-1058,v)
        table.append([z,ac,bc,drop,40+min(ac,bc)+max(0,drop-1)])
    # Separate ordinary reload 6a. Closed camera exactly once at 6.
    reloadA=40+min(A+south-1+up(1115,1128,(1120,))-1,B)+28+max(0,down(-1127,-1058,v)-1)-2
    # If we have gone away and come back before first 6b, there
    # are at least three preceding paid transitions to this last 6a.
    other=3*37+max(0,down(-1029,-1058,v)-1)-2
    normal=min(z[-1] for z in table)
    cost=min(normal,reloadA,other)
    return dict(support=s,clocks=peaks,firstA=A,firstB=B,south=south,reset=reset,
        offers=table,convolution=[normal,reloadA,other],price=cost)
def afterD(x):
    # At and to the east of the LAST D section only the 1136 board
    # can accelerate a rise. The ceiling-normal walk cannot overlap
    # the west slat at 1699 before returning to D.
    return up(1059,max(1144,x),(1136,))

def schedule(slow,limit=60):
    # Unrestricted at the interface: grant any dash age, any stock,
    # all steering. No slat adjustment in 6c. Arbitrary dash interrupt.
    m=[0]*12;peak=[0]
    for i in range(1,limit+1):
        m=[m[11]]+[z+4001 for z in m[:10]]+[max(m[10:])+slow]
        peak.append(max(m))
    return peak
def candidates():
    out=[];calendar=schedule(3170)
    for f in range(1277,1379):
        # Grant strong motion FOREVER before the last spring. The last
        # actual lift transfer can precede a later launch re-writing the
        # strong timer, so age of contact alone does not bound varJump.
        # After spring any old variable is overwritten. New ages free.
        H=[max((f+1)*1000+5000*i,1340000+calendar[i])for i in range(60)]
        want=next(i for i,h in enumerate(H)if h>=1451000)
        out.append([f,want,H[want-1],H[want]])
    return out
def house():
    # Height cut at first 6c. No extra cost for any horizontal.
    # Last contact r buys at most 1199+5r, validated in diagram().
    rows=candidates()
    def leg(k,j):
        goal=max(1304,j)
        bars=(1128,1288,1328)
        passive=up(k+1,goal,bars)
        moving=up(1199,goal,bars,5000)
        reset=28+max(0,min(up(1313,goal,bars,5000),moving)-2)
        return passive,moving,reset
    seams=[];best=[999]*3
    for k in range(1097,1211):
        cost=afterD(k)
        winners=[(10000,-1)]*3
        for j,a,*_ in rows:
            for i,v in enumerate(leg(k,j)):
                winners[i]=min(winners[i],(v+min(a,31),j))
        best=[min(b,cost+t)for b,(t,j)in zip(best,winners)]
        seams.append([k,cost]+[v for z in winners for v in z])
    return dict(cTail=rows,table=seams,best=best)
if __name__=='__main__':
    m,r,_,F=atlas();early=beforeD(F,r,grids(F,r));late=house()
    print({k:v for k,v in early.items()if k not in ('offers','clocks')})
    print(min(early['offers'],key=lambda s:s[-1]),late['best'])
    print('direct',early['price']+3*40+min(late['best'])+231)
~~~~~~

<a id="src-inverse-py"></a>
## inverse.py

[回到本节](README.md)

~~~~~~python
"""Second implementation: preimages of individual upward/downward
deadline maps, including the upper-integer tie. No calls to forward
operators when computing a preimage."""
from cut import *
from functools import cache
import gates

@cache
def prev(t,marks,v):
    # Unconditional move or a plate step in thresholds, t positive.
    minimum=t-v
    for s in marks:
        limit=1000*s+2000
        if t<=limit+v:
            minimum=min(minimum,max(s*1000-19000,t-1000-v))
        low=min(v,4001)
        if t<=limit+low:
            minimum=min(minimum,max(s*1000-7000,t-7000-low))
    return minimum
@cache
def prevDown(t,roots):
    # B' = 4001 + max(B, floor-snap bounds).
    z=t-4001
    return min([z]+[max(b*1000-3000,z-3000)for b in roots if z<=b*1000+1000])

@cache
def inverse(t,marks=(),v=4001):
    row=[1000*t]
    for i in range(65):
        old=row[-1]
        x=prev(old,marks,v) if v else prevDown(old,marks)
        if v:func=lambda a:gates.above(a,v,marks)
        else:func=lambda a:gates.below(a,marks)
        need(func(x-1)<old<=func(x),'inverse round')
        row.append(x)
    return row

def price(a,t,marks=(),v=4001):
    return next(i for i,x in enumerate(inverse(t,marks,v))if x<=a*1000)
def find(view):
    pre=view['pre'];post=view['late']
    A,B,drop=pre['firstA'],pre['firstB'],pre['south']
    s=tuple(pre['support']['6']);z=tuple(pre['support']['6a'])
    need(price(-1151,-1114,s,0)==drop and price(1122,1152)+26==pre['reset'][0]
            and price(1122,1160)+26==pre['reset'][1],'early')
    early=[]
    for d in range(1029,1203):
        passage=price(-1159,-d,s,0)
        high=B+max(0,passage-1)
        low=(A+(drop-1)+max(0,price(1115,max(1128,d),(1120,))-1)+
             max(0,price(-1127,-d,s,0)-1))
        fall=price(-d,-1058,z,0)
        early.append([d,high,low,fall,40+min(high,low)+max(0,fall-1)])
    need(early==pre['offers'],'downward convolution')
    # Reverse dry runs of the contact and no-contact envelopes.
    barriers=(1128,1288,1328)
    landing={f:min(t,31)for f,t,_,_ in post['cTail']}
    cross=[]
    for a in range(1097,1211):
        lo=price(1059,max(a,1144),(1136,))
        deals=[[]for j in range(3)]
        for b,t in landing.items():
            target=max(1304,b)
            up1=price(a+1,target,barriers)
            up2=price(1199,target,barriers,5000)
            die=28+max(0,min(up2,price(1313,target,barriers,5000))-2)
            for d,w in zip(deals,(up1,up2,die),strict=True):d.append((w+t,b))
        cross.append([a,lo]+[x for d in deals for x in min(d)])
    need(cross==post['table'],'upward convolution')
    return dict(dates=len(early),handoffs=len(cross)*len(landing),crossingsChecked=len(cross)*len(landing)*3,
          predecessors=dict(fullLift=inverse(1304,(1288,1328),5000)[:15],paid=inverse(1144,(1136,))[:20]))

def raw_clocks(view):
    # Solve the fast/slow budget without the age table: either no
    # cast, or m requests. At most 10 initial fast steps and a slow
    # update immediately before each request, except a request at t=1.
    s=gates.schedule(3170)
    for t in range(len(s)):
        est=max(4001*min(10,t)+3170*max(0,t-10),0)
        for c in range(1,(t+11)//12+1):
            for active in (0,1):
                first=1+active
                if first+12*(c-1)>t:continue
                k=min(10*(c+active),t-2*c+(1-active))
                est=max(est,k*4001+(t-c-k)*3170)
        need(s[t]==est,('post-spring schedule',t,s[t],est))
    for f,n,b,a in view['late']['cTail']:
        need(max((f+1)*1000+(n-1)*5000,1340000+s[n-1])==b<1451000 and
            max((f+1)*1000+n*5000,1340000+s[n])==a>=1451000,'rise price')
    return s
if __name__=='__main__':
    import chain
    data=chain.main()
    print(find(data),raw_clocks(data)[30:32])
~~~~~~

<a id="src-meter-py"></a>
## meter.py

[回到本节](README.md)

~~~~~~python
"""Check the no-double-use lemma's engine premises and actual chapter films.
No scene clocks or intermediate states are supplied by this program."""
from cut import *
sys.path.insert(0,str(P/'eastmerge'))
import heads as film

def require_lines(path,lines):
    src=path.read_text(encoding='utf-8-sig')
    need(all(t in src for t in lines),('code',path,[s for s in lines if s not in src]))
    return sh(path)
def framework():
    mon=KB.parent/'Monocle'
    patch=ROOT.parents[2]/'Everest/Celeste.Mod.mm/Patches'
    checks={
      KB/'Player.cs':['Tag = Tags.Persistent;', 'public bool TimePaused', 'if (varJumpTimer > 0f)',
        'varJumpTimer = 0.25f;', 'if (!onGround && DummyGravity)','private int DummyUpdate()',
        'Speed.Y = Calc.Approach(Speed.Y, 160f, 900f * num * Engine.DeltaTime);',
        'Speed.Y = Math.Min(Speed.Y, varJumpSpeed);',
        'varJumpSpeed = (Speed.Y = -185f);','public IEnumerator DummyWalkToExact',
        'Speed.Y = -120f;', 'climbHopSolidPosition = climbHopSolid.Position;',
        'if (forceMoveXTimer > 0f)','if (Math.Abs(DashDir.Y) < 0.1f)',
        'if (Speed.Y == 0f && Speed.X != 0f)', 'if (InControl && !Dead && StateMachine.State != 9 && EnforceLevelBounds)'],
      KB/'Actor.cs':['base.Update();','liftSpeedTimer -= Engine.DeltaTime;','public float LiftSpeedGraceTime = 0.16f;'],
      KB/'NPC01_Theo.cs':['new Rectangle(-8, -8, 88, 8)','yield return PlayerApproachRightSide(player',
        'entity.StateMachine.State = 0;'],
      KB/'NPC.cs':['player.StateMachine.State = 11;','yield return player.DummyWalkToExact('],
      KB/'TalkComponent.cs':['entity.OnGround()', 'entity.StateMachine.State == 0'],
      KB/'Level.cs':['public bool Transitioning => transition != null;', 'Session.FirstLevel = false;',
        'if (InCredits || Session.Area.ID == 8 || TimerStopped)', 'TimeSpan.FromSeconds(Engine.RawDeltaTime).Ticks',
        'if (!Completed && TimerStarted)','Session.Time += ticks;','OnEndOfFrame += () =>',
        'transition = new Coroutine(TransitionRoutine(next, direction));','float cameraAt = 0f;',
        'while (!player.TransitionTo(playerTo, direction) || cameraAt < 1f)',
        'cameraAt = Calc.Approach(cameraAt, 1f, Engine.DeltaTime / NextTransitionDuration);',
        'public float NextTransitionDuration = 0.65f;', 'player.OnTransition();','transition = null;'],
      KB/'HeartGem.cs':['bool completeArea = !IsFake && (area.Mode != AreaMode.Normal || area.ID == 9);','level.TimerStopped = true;'],
      KB/'Tags.cs':['TransitionUpdate = new BitTag("transitionUpdate");','Persistent = new BitTag("persistent");'],
      mon/'Engine.cs':['RawDeltaTime = (float)gameTime.ElapsedGameTime.TotalSeconds;',
        'if (FreezeTimer > 0f)','this.scene.BeforeUpdate();','this.scene.Update();','this.scene.AfterUpdate();'],
      patch/'Level.cs':['Session.Area.GetLevelSet() == "Celeste"', 'while (orig.MoveNext())','yield return orig.Current;'],
      patch/'Player.cs':['framesAlive >= 8']}
    sha={str(x.parent.name)+'/'+x.name:require_lines(x,g)for x,g in checks.items()}
    a=(KB/'Level.cs').read_text(encoding='utf-8-sig')
    z=a.index('public override void Update()')
    gram=['UpdateTime();','if (Overlay != null)','UpdateTime();','if (SkippingCutscene)',
          'else if (FrozenOrPaused)','else if (!Transitioning)','base.Update();',
          'foreach (Entity item4 in base[Tags.TransitionUpdate])','transition.Update();']
    for word in gram:z=a.index(word,z)+len(word)
    z=a.index('while (!player.TransitionTo(')
    need(z<a.index('yield return null;',z)<a.index('cameraAt = Calc.Approach(',z)
           <a.index('player.OnTransition();',z)<a.index('transition = null;',z),'reordered camera')
    need(a.count('TimerStarted = false;')==1 and a.count('TimerStopped = true;')==0 and
         'Tags.TransitionUpdate' not in (KB/'Player.cs').read_text(encoding='utf-8-sig'),'unexpected reset')
    writes=sorted(s.stem for s in KB.glob('*.cs')if '.TimerStopped = true;' in s.read_text(encoding='utf-8-sig'))
    need(writes==['BadelineBoost','CS10_Ending','CS10_Farewell','HeartGem'],'new stopper')
    c=fp(0);inc=fp(dt/fp(.65));counter=[]
    while c<1:
        c=fp(c+inc);counter.append(c)
        need(len(counter)<=40,'camera')
    need(len(counter)==39 and counter[-2]<1,'duration')
    return dict(hashes=sha,stoppers=writes,cameraIncrements=len(counter),
            penultimate=counter[-2],charges=1+len(counter))

def control():
    # D,F labels are *physical* positions in the proof. These positive
    # figures use the independently saved simulator motions as a sanity check.
    t=film.SCORE
    need((t['map'],t['side'],t['slot'],t['native_ticks_100ns'])==('Celeste/1-ForsakenCity','A',14,490790000)
         and t['recorded_from_start'] and t['completed'] and t['valid'],'not the recorded upper')
    q=read(P/'underpass/certificate.json')['example']
    w=[film.join(film.ROW)]+[film.HEAD+v+film.TAIL for v in q['inputs']]
    gen=film.runs([dict(inputs=a,time=True,stop_on_room=False)for a in w])
    zero=read(film.START)['frame'];examples=[]
    for v,c in zip(gen,[2887,2895,3278],strict=True):
        need(v['stop']=='cutscene' and v['events'][-1][1:]==['cutscene','end_city'] and v['time']==c*170000,'movie')
        def cost(i):
            if i==zero:return 0
            need(v['times'][i-zero-1]%170000==0 and v['frames'][i-zero-1][0]==i,'units')
            return v['times'][i-zero-1]//170000
        doors=[(n,f)for f,k,n in v['events']if k=='room']
        enter=[(n,f)for f,k,n in v['events']if k=='entered']
        same=[];prev=zero
        for (n,i),(l,j) in zip(doors,enter,strict=True):
            need(n==l and i>prev and j-i==40 and all(cost(s)==cost(i)+s-i for s in range(i+1,j+1)),
                 ('nonmatching camera',n,i,j))
            same.append([n,i-prev,cost(i)-cost(prev),j-i,cost(j)])
            prev=j
        for i in range(zero+1,v['frames'][-1][0]+1):
            paid=cost(i)-cost(i-1)
            need(paid in (0,1) and (paid==1 or (i>zero+1 and
              v['frames'][i-zero-1][1:3]==v['frames'][i-zero-2][1:3])),'free motion')
        ex=[[n,g]for n,t,a,h,g in same]
        examples.append(dict(doors=same,end=c-cost(prev),bill=c,unpaid=len(v['frames'])-c))
        if c==2887:
            need(ex[5:14]==[['6',818],['6a',973],['6b',1159],['6c',1297],['7',1438],
                ['8',1572],['8b',1710],['9',1837],['9b',1968]],'timing sample')
            txt=(ROOT/t['splits_file']).read_text(encoding='utf-8-sig').strip().splitlines()
            native=[[row[0],round(float(row[2])*1000)]for row in map(str.split,txt[2:-1])]
            need(native==[[n,17*g]for n,g in ex],'native split mismatch')
            m,r,a,F=atlas()
            seen=[]
            for name,(x0,x1,y0,y1,columns) in grids(F,r).items():
                poses=[]
                for raw,x,y,*_ in v['frames']:
                    if not 1792<=raw<=2273 or not x0-.5<=x<=x1+.5:continue
                    # In these rows ExactPosition is separated from
                    # the half-pixel by more than the binary32 error.
                    need(max(abs(round(x)-x),abs(round(y)-y))<.499,'ambiguous control')
                    X,Y=round(x),round(y)
                    need(x0<=X<=x1 and any(l<=Y<=h for l,h in columns[X-x0]),('lost control',name))
                    poses.append([raw,cost(raw),X,Y])
                need(poses,('empty section',name))
                seen.append([name,poses])
            need([t[0][1]for _,t in seen]==sorted(t[0][1]for _,t in seen),'cut order')
            examples[-1]['sampledSections']=seen
    return dict(snap=sh(film.START),sim=sh(film.EXE),native=sh(film.D/'result.json'),plan=sh(film.MOVIE),
        split=sh(ROOT/t['splits_file']),examples=examples,transfers=sum(len(v['doors'])for v in examples))
if __name__=='__main__':
    print(framework()['charges'])
    print(control()['transfers'])
~~~~~~
