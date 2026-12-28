# passgraph · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[PassGraph.lean](PassGraph.lean)

- [check.py](#src-check-py)
- [export.py](#src-export-py)
- [films.py](#src-films-py)
- [interface.py](#src-interface-py)
- [pass.cpp](#src-pass-cpp)
- [passlean.py](#src-passlean-py)
- [spine.py](#src-spine-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Offline checker. The default reads the certificate; it never runs
the shortest-path solver. --derive also derives it and compares bytes.
--write derives, verifies, and only then publishes the four files."""
import argparse,json,subprocess,tempfile,zlib,hashlib
from pathlib import Path
from export import HERE,ROOT,collect,atlas,need,read,sh
import interface,spine,passlean,films
from upseam import wslpath

def build(write=False,derive=False,variants=False,challenge=False):
    prev=ROOT/'optimality';k=read(prev/'landmarks/certificate.json')
    old=read(prev/'shaftgate/certificate.json')['bill']
    need(old['parts']==[213,502,136,54,98,13] and old['lower']==1016 and old['upper']==2887,'old bill')
    m,rs,attrs,F=atlas();native=interface.sources(k,rs,F,attrs,m)
    geometry=interface.cuts(rs,attrs,F,k)
    data,rooms=collect();ph=interface.phases(rs,rooms);prefix=spine.run(rs,k)
    clock=interface.clockproof(rs,prefix)
    print('map/source OK',native['nativeGrid'],'zip pairs',ph['phasePairs'],'pre-6',prefix['parts'],flush=True)
    word=HERE/'potential.zlib';stat=HERE/'certificate.json';src=HERE/'PassGraph.lean';cells=HERE/'gallery.json'
    with tempfile.TemporaryDirectory(dir=HERE) as b:
        r=Path(b);exe=r/'pass';dat=r/'world.dat';raw=r/'prices.bin';ct=r/'controls.txt'
        dat.write_bytes(data.encode('ascii'))
        def wsl(*args):
            subprocess.run(['wsl.exe','--exec',*[wslpath(q) if isinstance(q,Path) else q for q in args]],
                           check=True,timeout=180)
        wsl('g++','-std=c++20','-O3','-Wall','-Wextra','-Werror',HERE/'pass.cpp','-o',exe)
        def go(tag,file):
            o=r/(tag+'.txt')
            wsl(exe,dat,o,tag,file)
            return [row.split() for row in o.read_text(encoding='ascii').splitlines()]
        def exits(ls):
            return {p[1]:int(p[2]) for p in ls if p[0]=='first'}
        tests=films.replay(ct);points=go('control',ct)
        checks={t[1]+'>'+t[2]:int(t[3]) for t in points if t[0]=='control'}
        need(checks=={n:d['cost']-40 for n,d in tests['words'].items()} and
             sum(checks.values())==tests['proofSamples'],'unpriced C# trace')
        print('full-film and western fork; integer projections OK',tests['proofSamples'],flush=True)
        if write or derive:
            prices=exits(go('build',raw))
            if not write:need(raw.read_bytes()==zlib.decompress(word.read_bytes()),'different derived prices')
        else:
            raw.write_bytes(zlib.decompress(word.read_bytes()))
        report=go('check',raw)
        def nums(t):return list(map(int,t[1:]))
        size=nums(report[0]);w,e,cap,count,total=nums(report[1])
        need(size[2:]==[40,28] and size==nums(points[0]) and cap==max(w,e),'graph identity')
        if derive or write:need(prices=={'10':w,'10a':e},'different solver result')
        arcs=[nums(t) for t in report if t[0]=='arc']
        labels={t[1]:list(map(int,t[2:])) for t in report if t[0]=='room'}
        need(sum(v[1] for v in labels.values())==count and sum(v[2] for v in arcs)==total and
             all(maxi<=c and amount for op,c,amount,maxi in arcs) and {op for op,c,u,mx in arcs}==set(range(13)),
             'missing motion class')
        need(set(labels)==set(rooms) and labels['10'][0]==w and labels['10a'][0]==e,'terminal coverage')
        gm=next(nums(t) for t in report if t[0]=='gallery');table={}
        for t in report:
            if t[0]!='cell':continue
            f,l,h,g=nums(t);row=table.setdefault(str(f),[])
            need(l==(row[-1][1]+1 if row else 1620) and l<=h and (not row or row[-1][2]!=g),'cell gap')
            row.append([l,h,g])
        need(set(table)==set(map(str,range(-1202,-1028))) and all(r[-1][1]==1698 for r in table.values())
             and min(gm)>0,'unclosed gallery')
        gallery=dict(band=geometry['admission'],expanded=sum(h-l+1 for row in table.values() for l,h,v in row),
            intervals=sum(map(len,table.values())),interiorArcs=gm[0],exitArcs=gm[1],resetCeiling=gm[2],
            nativeControl=tests['words']['6a>6b'],controlRow=table['-1176'])
        need(gallery['nativeControl']['start']==[1620,-1176] and table['-1176'][0][-1]<=gallery['nativeControl']['cost'],
             'control outside the bound')
        print('dual labels, outgoing inequalities, targets:',count,total,w,e,flush=True)
        if challenge:
            neg=subprocess.run(['wsl.exe','--exec',wslpath(exe),wslpath(dat),wslpath(r/'negative.txt'),
                'challenge',wslpath(raw)],timeout=180,capture_output=True,text=True,encoding='utf8')
            need(neg.returncode==1 and 'Bellman failure ' in neg.stderr and
                 ' by 1' in neg.stderr,('expected one-step interior failure',neg.stderr))
            print('negative control rejected:',neg.stderr.strip(),flush=True)
        if variants:
            for op in ('open','37','plain','air'):print('comparison only',op,exits(go(op,'unused')),flush=True)
        rest=min(e+old['clean'],w+74+old['wide'])
        need(old['clean']<=74+old['wide'],'east return bill')
        lower=prefix['total']+rest+sum(old['parts'][3:])
        bill=dict(startTo6=prefix['total'],west=w,east=e,from6ToEast11=rest,
            suffix=old['parts'][3:],lower=lower,lowerMillis=lower*17,officialUpper=old['upper'])
        need(1016<lower<=2887 and [old['clean'],old['wide']]==[136,99],'branch composition')
        f=r/'PassGraph.lean';body=passlean.lean(bill,prefix,arcs);f.write_bytes(body.encode('utf8'))
        t=subprocess.run([str(ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'),
                '-DwarningAsError=true',str(f)],timeout=120,capture_output=True,encoding='utf8')
        need(t.returncode==0 and 'PassGraph.join' in t.stdout and all(z not in t.stdout+t.stderr for z in
              ['sorryAx','Lean.ofReduceBool']),t.stdout+t.stderr)
        print(t.stdout.strip())
        tab=(json.dumps(table,ensure_ascii=False,indent=1)+'\n').encode('utf8')
        record=dict(native=native,geometry=geometry,zip=ph,prefix=prefix,clock=clock,controls=tests,gallery=gallery,
            lowerCertificate=dict(baseVertices=size[0],baseEdges=size[1],worldSHA=sh(dat),rawSHA=sh(raw),
                nondefault=count,cap=cap,arcs=arcs,inequalities=total,roomRanksAndLabelCounts=labels,
                gallerySHA=hashlib.sha256(tab).hexdigest(),kernelSHA=sh(f)),
            bill=bill,liveAdvanced=False)
        if write:
            word.write_bytes(zlib.compress(raw.read_bytes(),7));cells.write_bytes(tab);src.write_bytes(body.encode('utf8'))
            stat.write_bytes((json.dumps(record,ensure_ascii=False,indent=1)+'\n').encode('utf8'))
        need(raw.read_bytes()==zlib.decompress(word.read_bytes()) and read(cells)==table and
             read(stat)==json.loads(json.dumps(record)) and src.read_text(encoding='utf8')==body,'record changed')
        print('gallery',gallery['expanded'],'->',gallery['intervals'],'whole:',bill,flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for flag in ('write','derive','variants','challenge'):parser.add_argument('--'+flag,action='store_true')
    build(**vars(parser.parse_args()))
~~~~~~

<a id="src-export-py"></a>
## export.py

[回到本节](README.md)

~~~~~~python
"""Original integer pre-11 world; no archive movie used to make an edge.
Emit a compact, inspectable input file for a room-by-room geometric DP."""
import sys,json,math
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'optimality/turngate'))
from turngeom import need,atlas,read,sh,box
def collect():
    m,rs,at,F=atlas();K=read(ROOT/'optimality/landmarks/certificate.json');A=K['projection']
    stops=['10','10a'];order=['1']
    for n in order:
        if n not in stops:
            for nn in A[n]:
                if nn not in order:order.append(nn)
    need(len(order)==30 and '11z' not in order,'unpriced cassette')
    rooms={};data=[];emit=lambda *v:data.append(' '.join(map(str,v)))
    emit(len(F));data+=['%d %d'%z for z in sorted(F)]
    emit(len(order));idx=order.index
    for n in order:
        r=rs[n];l,t,w,h=(r[k] for k in ('x','y','width','height'));b=t+h
        edges=[] if n in stops else A[n]
        ex=[rs[q] for q in edges if rs[q]['y']<b and t<rs[q]['y']+rs[q]['height']]
        xmin=min([l]+[q['x'] for q in ex])-24
        xmax=max([l+w]+[q['x']+q['width'] for q in ex])+24
        zones=[];sl=[];floors=[];zs=r['entities']
        mv=[];follow=0
        for e in zs:
            x,y=e['x'],e['y'];ww=e.get('width',0);hh=e.get('height',0);k=e['type']
            if k=='zipMover':
                xx,yy=e['nodes'][0];xx0,xx1=sorted((x,xx));yy0,yy1=sorted((y,yy))
                # 2 scene reads. Ease.SineIn has slope <=pi/2, rate <=2.
                # +1 for integral/float quantization on each move.
                follow=max(follow,0 if yy==y else 2*(math.ceil(abs(yy-y)*.053)+1))
            elif k=='fallingBlock':
                xx0=xx1=x;yy0=y
                # Cannot fall through the first original solid tile (may
                # fall through a dashBlock entity, deliberately omitted).
                yy1=b+20
                for j in range(math.ceil((y+hh)/8),math.ceil((b+24)/8)):
                    if any((i,j) in F for i in range(x//8,(x+ww-1)//8+1)):
                        yy1=min(yy1,j*8-hh);break
                need(yy1>=yy0,'embedded falling block')
                follow=max(follow,6)
            else:
                if k=='jumpThru':sl.append((x-5,x+ww+5,y))
                if k in ('jumpThru','dashBlock','crumbleBlock'):floors.append((x-6,x+ww+6,y,y))
                continue
            q=(xx0-14,xx1+ww+14,yy0-14,yy1+hh+22)
            zones.append(q);mv.append((q,xx1-xx0,yy1-yy0,x,y,xx if k=='zipMover' else x,yy if k=='zipMover' else yy1,ww,hh,k))
        # Modes are selected by actual updates SINCE THIS room loaded.
        # Early bounds include four free entity reads and shorten both
        # compulsory waits. Beyond 32 paid reads grant the whole stroke.
        cuts=[(a,a+1) for a in range(0,30,2)]+[(30,None)]
        stage=[];rates=[];settled={}
        for age,agehi in cuts:
            zz=[];extent=[];up=down=0
            for q,dx,dy,x,y,tx,ty,ww,hh,k in mv:
                if agehi is None:
                    xm,ym=dx,dy
                else:
                    clock=agehi+4
                    if k=='zipMover':
                        # 1-cos(pi*p/2) <= pi^2*p^2/8; the polynomial
                        # uses 1.24 (strict upper bound) and one more pixel.
                        p=min(1,max(0,clock-4)*.033334)
                        xm=min(dx,math.ceil(1.24*dx*p*p)+1)
                        ym=min(dy,math.ceil(1.24*dy*p*p)+1)
                    else:
                        u=max(clock-9,0);xm=0
                        ym=min(dy,3*u+1,math.ceil(.071*u*(u+1))+1)
                xe=x+xm*((tx>x)-(tx<x));ye=y+ym*((ty>y)-(ty<y))
                z=(min(x,xe)-14,max(x,xe)+ww+14,min(y,ye)-14,max(y,ye)+hh+22)
                zz.append(z);extent.append((xm,ym))
                if k=='zipMover' and dy:
                    a=2*(math.ceil(dy*.053)+1)
                    down=max(down,a);up=max(up,a)
                if k=='fallingBlock' and ym:down=max(down,6)
            for e in zs:
                if e['type']!='spring':continue
                x,y=e['x'],e['y'];dx=dy=0
                for (m,*_), (mx,my) in zip(mv,extent):
                    xl,xh,yl,yh=m
                    if xl-10<=x<=xh+10 and yl-10<=y<=yh+10:dx=max(dx,mx);dy=max(dy,my)
                zz.append((x-15-dx,x+15+dx,y-13-dy,y+20+dy))
            for z in zz:settled.setdefault(z,age)
            rates.append([age,up,down]);stage.append(zz)
        for e in zs:
            if e['type']!='spring':continue
            x,y=e['x'],e['y'];dx=dy=0
            for (xl,xh,yl,yh),sx,sy,*_ in mv:
                if xl-10<=x<=xh+10 and yl-10<=y<=yh+10:dx=max(dx,sx);dy=max(dy,sy)
            zones.append((x-15-dx,x+15+dx,y-13-dy,y+20+dy))
        trig=[]
        for e in r['triggers']:
            if e['type']=='changeRespawnTrigger':
                x,y=e['x'],e['y'];ww,hh=e['width'],e['height'];target=e.get('nodes',[[x+ww/2,y+hh/2]])[0]
                ds=[(a-target[0])**2+(b1-target[1])**2 for a,b1 in r['spawns']]
                for i,c in enumerate(ds):
                    if c<=min(ds)+1:trig.append((x-5,x+ww+5,y-2,y+hh+12,i))
            need(e['type']!='respawnTargetTrigger','late spawn override')
        cert=K['roof'][n];roof=cert['upFloorXRanges'] if cert['ok'] else []
        opaque=n=='6zb'
        if opaque:
            theos=[e for e in zs if e['type']=='npc'];need(len(theos)==1 and (theos[0]['x'],theos[0]['y'])==(760,-1056),'Theo activation')
        yl=min([t-52]+[q[2]-4 for q in zones]);yh=max([b+44]+[q[3]+4 for q in zones])
        need(t<0 or n=='1','unexpected positive-coordinate chamber')
        need(yl<t-32 and yh>b+40 and all(xmin<=z[0] and z[1]<=xmax for z in zones),'outer intervals')
        emit(n,l,t,w,h,xmin,xmax,yl,yh,6+follow,int(opaque),int(n in stops),int(at[n].get('disableDownTransition',False)))
        emit(len(r['spawns']),*sum(r['spawns'],[]))
        emit(len(edges),*[idx(q) for q in edges]);emit(int(cert['ok']),cert.get('minUpFoot',yl-1),
            cert.get('survivingFootAtLeast',yl-1),len(roof),*sum(roof,[]))
        for ss in (zones,sl,floors,trig):emit(len(ss));data+=[' '.join(map(str,p)) for p in ss]
        ray=K['sourceBeforeH'][n]
        emit(*ray['preHorizontal'],ray['riseAfterMain'],ray['fallAfterMain'])
        emit(len(settled));data+=[' '.join(map(str,(*z,age))) for z,age in settled.items()]
        clocked=any(x!=stage[-1] for x in stage)
        horizon=30 if clocked else 0
        arm=int(clocked and all(row[-1]=='zipMover' for row in mv))
        dy=max([0]+[row[2] for row in mv if row[-1]=='zipMover'])
        # The unsigned per-read debit is at most the displacement over
        # two scene reads, not the sum of two independent rounded maxima.
        # The first t+4 scene updates include at most t advancing steps.
        rates=[min(dy,math.floor(dy*min(.106,.0056*(i+1))+1.04)) if dy else 0
               for i in range(horizon+1)]
        if dy:rates[-1]=min(dy,math.floor(dy*.106+1.04))
        fall=6 if any(row[-1]=='fallingBlock' for row in mv) else 0
        emit(arm,fall,horizon,*rates)
        rooms[n]=dict(zones=zones,slats=sl,body=6,follow=follow,respawnTriggers=trig,opaque=opaque,
            stages=len(settled),clipAt=horizon,rates=rates,arm=arm,downExtra=fall)
    return '\n'.join(data)+'\n',rooms
if __name__=='__main__':
    d,r=collect();(HERE/'world.dat').write_text(d,encoding='ascii');print('world rooms',len(r),len(d))
~~~~~~

<a id="src-films-py"></a>
## films.py

[回到本节](README.md)

~~~~~~python
"""Positive controls only. Replay real prefixes with the documented C#
serve API, not an edited snapshot or quantized x,y interpolation."""
from export import need,read,sh,ROOT
import sys
sys.path.insert(0,str(ROOT/'optimality/upseam'))
from upseam import runs,wslpath,rows_from_receipt,join,START,EXE
from oracle import sim

def physical(state):
    return next(z['f']['Position'] for z in state['entities'] if z['type']=='Celeste.Player')

def replay(out):
    D=ROOT/'fork1/race_resume';score=read(D/'result.json');stored=ROOT/score['source']
    need([score[k] for k in ('map','side','slot','completed','valid','recorded_from_start','native_ticks_100ns',
         'paid_game_ticks')]==['Celeste/1-ForsakenCity','A',14,True,True,True,490790000,2887],'wrong control')
    words=rows_from_receipt(stored);west=ROOT/'optimality/landmarks/westdoor.json'
    w=read(west);wr=sim.expand(w['inputs'])[:w['localRawConsumed']]
    names=[s.split()[0] for s in (D/'native_splits.tsv').read_text(encoding='utf8').splitlines()[1:]]
    need(names[:16]=='1 2 3 4 3b 5 6 6a 6b 6c 7 8 8b 9 9b 10a'.split(),'unexpected room sequence')
    def request(p):
        return dict(inputs=p,stop_on_room=False,player=True,time=True,track=['ZipMover','FallingBlock'])
    z,other=runs([request(join(words)),request(join(words[:14],enter_after_last=True)+sim.compress(wr)+['40'])])
    need(z['stop']=='cutscene' and z['events'][-1][1:]==['cutscene','end_city'] and
         z['time']==2887*170000 and other['stop']=='done' and other['room']=='10' and
         other['time']==2126*170000,'chapter control')
    raw0=read(START)['frame']
    need(z['frames'][0][0]==raw0+1 and z['times'][0]==170000,'start phase')
    def index(res):
        return {n:(f,res['times'][f-raw0-1]//170000) for f,k,n in res['events'] if k=='entered'}
    table=index(z);table.update({'1':(raw0,0),'10':index(other)['10']})
    clock={};positions={};inq=[];memo=[]
    for j,n in enumerate(names[:16]):
        state=D/(n+'.state');real=read(state);frame,g=table[n]
        need(frame==real['frame'],'entry frame')
        positions[n]=physical(real)
        if j:
            f=frame-raw0-1
            need(z['frames'][f][1:3]==positions[n] and [frame-40,'room',n] in z['events'] and
                 z['times'][f]-z['times'][f-40]==40*170000,'camera and socket: '+n)
            clock[n]=[frame-40,frame,g]
        if not 6<=j<=14:continue
        need(words[j]==read(D/(n+'.plan'))['inputs'],'plan mismatch')
        inq.append(dict(state=wslpath(state)));memo.append(None)
        for target,raw,result in [(names[j+1],sim.expand(words[j]),z)]+([('10',wr,other)] if j==14 else []):
            for k in range(1,len(raw)+1):
                i=frame-raw0-1+k
                if result['times'][i]==result['times'][i-1]:
                    need(result['frames'][i][1:3]==result['frames'][i-1][1:3],'unpaid displacement')
                    continue
                need(result['times'][i]-result['times'][i-1]==170000,'not a single paid update')
                inq.append(dict(inputs=sim.compress(raw[:k]),rows='last',stop_on_room=False,time=True,player=True))
                memo.append((n,target,result['frames'][i],result['times'][i]//170000-g,k==len(raw)))
    positions['10']=other['player']['Position']
    # The fork demonstration is a second, independently selected word
    # from exactly the same chapter-start parent.
    groups={}
    for tag,r in zip(memo,runs(inq),strict=True):
        if tag is None:continue
        n,target,ref,c,door=tag
        need(r['stop']=='done' and r['frames'][-1]==ref and r['time']==c*170000 and
             bool(r['transitioning'])==door,('first disagreement',n,target,ref,r.get('frames'),r['time'],c))
        ls=groups.setdefault((n,target),[positions[n]])
        need(len(ls)==c,'wrong paid step index')
        ls.append(r['player']['Position'])
        if door:need(r['events'][-1][1:]==['room',target],'other edge chosen')
    lines=[];bills={};gates=[];crest=[]
    for (n,target),ps in groups.items():
        got=table[target][1]-table[n][1];need(got==len(ps)-1+40,(n,target,got,len(ps)))
        lines.append(f'{n} {target} {len(ps)} '+' '.join(f'{x} {y}' for x,y in ps+[positions[target]]))
        bills[n+'>'+target]=dict(start=ps[0],atDispatch=ps[-1],ready=positions[target],cost=got)
        if n=='6a':
            gates=[[table[n][1]+i,x,y] for i,(x,y) in enumerate(ps) if 1699<=x<=1703]
            crest=[[table[n][1]+i,x,y] for i,(x,y) in enumerate(ps) if 1887<=x<=1891]
            need(gates and all(-1058<=f<=-1040 for _,x,f in gates),'authentic gate')
            need(crest and crest[0][0]>gates[-1][0] and all(f<=-1144 for _,x,f in crest),'authentic crest')
    out.write_text('\n'.join(lines)+'\n',encoding='ascii')
    moves={}
    for name,ls in z['tracked'].items():
        source=name.split('@')[1].split('#')[0]
        if source not in names[:15]:continue
        f=table[source][0]
        need(all(row[1:]==ls[0][1:] for row in ls if row[0]<=f),'mover advanced during camera')
        moves[name]=[ls[0],next((row for row in ls if row[1:]!=ls[0][1:]),None)]
    return dict(exe=sh(EXE),start=sh(START),official=sh(D/'result.json'),word=sh(stored),west=sh(west),
        admitted=clock,gates=gates,crest=crest,proofSamples=len(inq)-9,words=bills,motion=moves,price=2887,
        points=sh(out),endEvent=z['events'][-1])
if __name__=='__main__':
    import pathlib
    a=replay(pathlib.Path(__file__).resolve().parent/'controls.txt')
    print(a['proofSamples'],a['gates'],a['endEvent'])
~~~~~~

<a id="src-interface-py"></a>
## interface.py

[回到本节](README.md)

~~~~~~python
"""Interface facts for the original map. No movie is used as an exclusion."""
import json,math,subprocess
from fractions import Fraction as Q
from export import ROOT,read,need,box,sh
from mapaudit import KB,verify
from motion import source_basis,loaded_spawns

def sources(k,rs,F,attrs,m):
    P=ROOT/'optimality'
    base=read(P/'gateway/certificate.json')
    need(verify(m,attrs,F)==base['geometry'] and loaded_spawns(rs,F)==base['respawnAudit'],'map coverage')
    need(source_basis()==base['source'],'controller/patch drift')
    for n,h in k['source']['originalCS'].items():need(sh(KB/(n+'.cs'))==h,n)
    extra={
      'Monocle/Calc':['Vector2.DistanceSquared(list[0], to)'],
      'Monocle/StateMachine':['State = updates[state]();','currentCoroutine.Update();'],
      'Monocle/Coroutine':['if (waitTimer > 0f)','waitTimer -='],
      'Monocle/ComponentList':['LockMode = LockModes.Locked;','toAdd.Add(component);','component.Update();'],
      'Celeste/Level':['transition = new Coroutine(TransitionRoutine(next, direction));',
         'Engine.DeltaTime / NextTransitionDuration','while (!player.TransitionTo(playerTo, direction) || cameraAt < 1f)',
         'base[Tags.TransitionUpdate]','OnEndOfFrame += () =>','Session.LevelData.Spawns.ClosestTo(to)',
         'if (transition != null)','TimerStopped = false;','if (!Completed && TimerStarted)'],
      'Celeste/MapData':['return GetAt(position);','return !transitionTarget.Dummy;'],
      'Celeste/FallingBlock':['yield return 0.2f;','500f * Engine.DeltaTime','level.Bounds.Bottom + 16'],
      'Celeste/ZipMover':['if (!HasPlayerRider())','yield return 0.1f;','2f * Engine.DeltaTime','MoveTo(vector);','yield return 0.5f;'],
      'Celeste/Platform':['MoveVExactCollideSolids','CollideFirst<Solid>(Position + Vector2.UnitY * num)',
          'LiftSpeed.Y = moveV / Engine.DeltaTime;'],
      'Celeste/Player':['Speed.Y = -160f;', 'Speed.Y = -105f;', 'new Hitbox(8f, 6f, -4f, -6f)',
         'yield return 0.15f;','dashCooldownTimer = 0.2f;','climbHopSolid.Position - climbHopSolidPosition',
         'if (Speed.Y == 0f && Speed.X != 0f)','DummyGravity = true;','Position += new Vector2(-j, -1f);',
         'if (InControl && !Dead && StateMachine.State != 9 && EnforceLevelBounds)',
         'DummyGravity = true;', 'private int DummyUpdate()', 'varJumpTimer -= Engine.DeltaTime;',
         'if (!onGround && DummyGravity)', 'if (Speed.Y >= 0f)', 'public bool UseRefill(bool twoDashes)'],
      'Celeste/NPC01_Theo':['new Rectangle(-8, -8, 88, 8)','PlayerApproachRightSide(player'],
      'Celeste/NPC':['side * 12','PlayerApproach(entity, turnToFace: true, 48f)'],
      'Celeste/TalkComponent':['entity.OnGround()','entity.Bottom < Entity.Y','entity.StateMachine.State == 0'],
      'Celeste/HeartGem':['area.Mode != AreaMode.Normal || area.ID == 9'],
      'Celeste/Refill':['if (player.UseRefill(twoDashes))'],
      'Celeste/DashBlock':['return DashCollisionResults.Rebound;'],
      'Celeste/JumpThru':['new Hitbox(width, 5f)'],
      'Celeste/ChangeRespawnTrigger':['Target = SceneAs<Level>().GetSpawnPoint(Target);'],
    }
    hashes={}
    for k0,tokens in extra.items():
        f=KB.parent/(k0+'.cs');s=f.read_text(encoding='utf-8-sig')
        need(all(t in s for t in tokens),(k0,[t for t in tokens if t not in s]))
        if k0.split('/')[-1] in ('FallingBlock','ZipMover','Solid','Platform'):
            need('Tags.TransitionUpdate' not in s,'review room loading')
        hashes[k0]=sh(f)
    return dict(native=hashes,pack=base['geometry']['packSHA'],nativeGrid=base['geometry']['nativeTileChecks'],
        parents={n:sh(P/n/'certificate.json') for n in ('gateway','landmarks','bubblegate','turngate','shaftgate')})

def clockproof(rs,prefix):
    p5=prefix['components'][-1];ready,reload=p5['offers']
    need(p5['room']=='5' and ready['active']>=28 and ready['paid']==p5['paid'] and
         min(reload['paid'],3*37)-ready['paid']>=28,'alternative 5 calendar')
    # No new lift origin in the two static rooms. The above 28-read tail
    # begins no later than the last possible pickup or force reference.
    for n in ('6','6a'):
        need({e['type'] for e in rs[n]['entities']}<={
          'checkpoint','fakeWall','dashBlock','refill','jumpThru','strawberry','wire',
          'spikesRight','spikesUp'},'unexpected clean cast provider')
    need(Q(16,100)<Q(ready['active']-3,60),'old lift still live')
    need({e['type'] for e in rs['6zb']['entities']}=={'npc','crumbleBlock','bonfire'},'Theo impulse')
    # A negative Y speed implies !onGround at the next player's ground
    # sample. Allow more than the real 0.25 s hold and round EACH remaining
    # displacement in the player's favour.
    v=290;tail=[]
    while v>0:
        v-=14 if v>=40 else 7
        if v>0:tail.append(math.ceil(Q(16667,10**6)*v))
    top=-1064-(4+17+1)*5-sum(tail)
    need(top==-1235 and len(tail)==23,'different walk envelope')
    return dict(standard5MinimumBody=ready['active'],nonstandard5Credit=28,
        freshCooldown=11,dashFastReads=10,unlockedUpper=290,
        preLock=4,variableGift=17,gravityTail=tail,firstReleaseReads=1,scriptFootFloor=top)

def phases(rs,world):
    # Reconstruct the two integral sweeps independently of the C++ age
    # code. Include both possible roundings near a cell boundary.
    data=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(ROOT/'optimality/gateway/zipaudit.ps1')],
        capture_output=True,text=True,check=True,timeout=25).stdout)
    fwd=[Q(z['e']) for z in data if z['s']==2];ret=[Q(z['e']) for z in data if z['s']==.5]
    need([len(fwd),len(ret)]==[31,121],'wrong phases')
    def possible(d,t):
        return (max(0,math.ceil(d*t-Q(33,64))),min(d,math.floor(d*t+Q(33,64))))
    paircount=0;checks=0;totalCars=0;falls=0
    for n,meta in world.items():
        r=rs[n]
        for idx,(x,y) in enumerate(r['spawns']):
            # An unpaid intro cannot change to a different respawn.
            for l,h,t,b,j in meta['respawnTriggers']:
                need(not (l<=x<=h and t<=y<=b) or idx==j,('free respawn switch',n))
        for obj in r['entities']:
            if obj['type']=='fallingBlock':
                falls+=1
                need(obj['x']%8==obj['width']%8==obj['height']%8==obj['y']%8==0,'off-grid fall')
            if obj['type']!='zipMover':continue
            totalCars+=1;dx,dy=[abs(q-obj[k]) for q,k in zip(obj['nodes'][0],('x','y'))]
            dseq=fwd+[Q(1)]*5+[1-t for t in ret]+[Q(0)]*5+fwd[:3]
            # Maximum over every pair of old/new readings, both directions.
            seq=[possible(dy,t) for t in dseq]
            for i,(a,b) in enumerate(seq):
                for j in range(max(i-2,0),i+1):
                    cap=meta['rates'][min(i,meta['clipAt'])]
                    l,h=seq[j];paircount+=1
                    need(max(b-l,h-a)<=cap,(n,dy,i,j,cap,'tracker delta'))
            for t,e in enumerate(fwd[:-1]):
                k=2*(t//2)+1
                for d in (dx,dy):
                    checks+=1
                    cap=min(d,math.ceil(1.24*d*min(1,k*.033334)**2)+1)
                    need(possible(d,e)[1]<=cap,(n,d,t,cap,'stage'))
    return dict(rooms=len(world),zipMovers=totalCars,fallingBlocks=falls,phasePairs=paircount,
        earlyEnclosures=checks,polynomialMargins=[1240,106,5600])

def cuts(rs,at,F,k):
    A=k['projection'];s=set();u='1';order=['1','2','3','4','3b','5','6'];shores=[]
    for target in order[1:]:
        todo=['1'];s={'1'};ins=set()
        for p in todo:
            for v in A[p]:
                if v==target:ins.add(p)
                elif v not in s:s.add(v);todo.append(v)
        need(ins=={u} and not s.intersection({'end','s1','6zb','11z'}),target)
        shores.append([target,sorted(s)]);u=target
    need(k['firstFrontiers']['6']==[dict(source='5',dest='6',mode='U',floorX=[[1308,1324]],
          readyFloorY=[-1036,-1033],integerProvedBeforeThisFirstGate=True)],'first 6 seed')
    need(rs['6']['spawns'][0]==[1312,-1040] and rs['6a']['spawns']==[[1624,-1128],[2000,-1128]],'unknown restart')
    bank=set(shores[-1][1])|{'6','6a'}
    cuts=sorted([n,v] for n in bank for v in A[n] if v not in bank)
    need(cuts==[['6','6z'],['6','6zb'],['6a','6b']] and
         [n for n in bank if '6a' in A[n]]==['6'],'unpriced bypass')
    def nearest(n,x,y):
        d=[(x-u)**2+(y-v)**2 for u,v in rs[n]['spawns']]
        need(d[0]+2<min(d[1:]),('different spawn',n,x,y))
    for x in range(1308,1325):
        for y in range(-1036,-1032):nearest('6',x,y)
    # Full-width critical ray on a DIRECT 6 -> 6a transfer. No mover or
    # spring can push the avatar after selecting this particular door.
    for n in ('6','6a'):
        need(not {e['type'] for e in rs[n]['entities']}&{'npc','spring','fallingBlock','zipMover','birdForsakenCityGem'},'external impulse')
    need({e['type'] for e in rs['6a']['triggers']}=={'cameraTargetTrigger'},'changed checkpoint')
    need(k['sourceBeforeH']['6']==dict(preHorizontal=[1290,1622],riseAfterMain=15,fallAfterMain=11),'different ray')
    far=[]
    for y in range(-1202-13,-1029+18):
        x=1622
        while x<2010 and not (box(x-3,y-6,8,6)&F):x+=1
        far.append(x+6)
    need(max(far)==1698,'west admission not covered')
    for y in range(-1202,-1028):
        for x in range(1620,1699):nearest('6a',x,y)
    r=rs['6a'];L,T,W,H=[r[k] for k in ('x','y','width','height')];B=T+H
    need((L,T,W,H)==(1616,-1216,392,192) and rs['6b']['x']==2008,'different gallery')
    # No down-lookup target in the body band. At a continuing read,
    # F<=B+15. At the next query add a main 5 and a floor snap 3.
    low=B+15+5+3;high=T-18-5
    for a in rs.values():
        if a['x']<L+W and L<a['x']+a['width']:
            need(a['y']>low+12 or a['y']+a['height']<=B,'silent continuation below 6a')
    openings=[]
    # First check was too coarse: the originally proposed 1890..1894
    # straddles the end of the ledge at 1892. Preserve that counterexample.
    edge={x:max(f for f in range(high,low+1) if not (box(x-4,f-6,8,6)&F)) for x in range(1890,1895)}
    need(list(edge.values())==[-1144,-1144,-1128,-1128,-1128],'east lip split')
    for x0 in (1699,1887):
        cols=[]
        for x in range(x0,x0+5):
            ok=[f for f in range(high,low+1) if not (box(x-4,f-6,8,6)&F)]
            need(ok==list(range(min(ok),max(ok)+1)),'multiple slots')
            cols.append([min(ok),max(ok)])
        need(len(set(map(tuple,cols)))==1,'unequal neighbouring windows')
        openings.append([x0,x0+4,*cols[0]])
    need(openings==[[1699,1703,-1058,-1040],[1887,1891,-1239,-1144]],openings)
    return dict(firstShores=shores,first6Count=68,bank=sorted(bank),firstDeparture=cuts,
                preSweepRows=len(far),admission=[1620,max(far),-1202,-1029],
                microBand=[high,low],obligatoryOnDirectCrossing=openings,splitControl=list(edge.values()),
                minimumReturnRise=openings[0][2]-openings[1][3])
~~~~~~

<a id="src-pass-cpp"></a>
## pass.cpp

[回到本节](README.md)

~~~~~~cpp
// A permissive spatial transfer model, not a port of Player.Update.
// The state is a horizontal free interval of the actual 8x6 core, the
// integer foot row, and the remaining vertical movement in this read.
#include <bits/stdc++.h>
using namespace std;
constexpr int FREE=0, VERT=1, TRANS=2, REENTER=3, SAVE=4, TICK=5, DOWN=6, SNAP=7, STRANS=8, SREENTER=9, TALK=10, SLAT=11, ARM=12, INF=10000000;
constexpr int UNARMED=62, SCRIPT=63, HEART=64, DRIFT=32;
struct Rect {int a,b,c,d; bool has(int l,int h,int f)const{return a<=h&&l<=b&&c<=f&&f<=d;}};
struct Node {int r,f,a,b;bool air,stable;int minage=0;bool wake=false;};
struct R {string name;int L,T,W,H,A,Z,P,Q,bud,op,goal,noD,roof,minup,minstay;
 vector<pair<int,int>> spawn,ux;vector<int> outs;vector<Rect> zones,plates;
 vector<array<int,3>> sl;vector<pair<Rect,int>> trig;vector<vector<int>> rows;
 vector<int> hubs,rates;int plo,phi,afterUp,afterDown,arm,fall,horizon; vector<pair<Rect,int>> stages;
 int start()const{return arm?UNARMED:0;}
 map<int,pair<int,int>> rays;
 int right()const{return L+W;} int bot()const{return T+H;}
};
vector<R> rs;vector<Node> vs;vector<vector<pair<int,int>>> E;map<string,int> ID;
set<pair<int,int>> tiles;int C=37, SC=28;
int fl(int a){return a>=0?a/8:-((-a+7)/8);}
bool solid(int x,int y){return tiles.count({fl(x),fl(y)})!=0;}
bool blocked(int x,int y,int h=6){
 int a=fl(x-4),b=fl(x+3),c=fl(y-h),d=fl(y-1);
 for(int i=a;i<=b;i++)for(int j=c;j<=d;j++)if(tiles.count({i,j}))return true;
 return false;
}
int node(int r,int f,int a,int b,bool air,bool stable=false){
 vs.push_back({r,f,a,b,air,stable});E.emplace_back();return int(vs.size())-1;
}
void arc(int u,int v,int k){if(u!=v)E[u].push_back({v,k});}
int findat(int r,int x,int y){
 auto &n=rs[r];y=clamp(y,n.P,n.Q);x=clamp(x,n.A,n.Z);
 auto &row=n.rows[y-n.P];
 return *lower_bound(row.begin(),row.end(),x,[](int u,int x){return vs[u].b<x;});
}
template<class F> void rowrange(int r,int y,int a,int b,F fn){
 if(a>b)return;
 auto &n=rs[r];y=clamp(y,n.P,n.Q);a=clamp(a,n.A,n.Z);b=clamp(b,n.A,n.Z);
 auto &row=n.rows[y-n.P];auto it=lower_bound(row.begin(),row.end(),a,[](int u,int x){return vs[u].b<x;});
 for(;it!=row.end()&&vs[*it].a<=b;++it)fn(*it);
}
void input(const char *p){
 ifstream in(p);int nf,nr;in>>nf;while(nf--){int i,j;in>>i>>j;tiles.insert({i,j});}
 in>>nr;rs.resize(nr);for(int id=0;id<nr;id++){
  R&n=rs[id];in>>n.name>>n.L>>n.T>>n.W>>n.H>>n.A>>n.Z>>n.P>>n.Q>>n.bud>>n.op>>n.goal>>n.noD;ID[n.name]=id;
  if(n.op)n.P-=220;
  int s;in>>s;n.spawn.resize(s);for(auto &[x,y]:n.spawn)in>>x>>y;
  in>>s;n.outs.resize(s);for(auto &v:n.outs)in>>v;
  in>>n.roof>>n.minup>>n.minstay>>s;n.ux.resize(s);for(auto &[a,b]:n.ux)in>>a>>b;
  auto rect=[&](Rect&q){in>>q.a>>q.b>>q.c>>q.d;};
  in>>s;n.zones.resize(s);for(auto &q:n.zones)rect(q);
  in>>s;n.sl.resize(s);for(auto &q:n.sl)in>>q[0]>>q[1]>>q[2];
  in>>s;n.plates.resize(s);for(auto &q:n.plates)rect(q);
  in>>s;n.trig.resize(s);for(auto &[q,i]:n.trig){rect(q);in>>i;}
  in>>n.plo>>n.phi>>n.afterUp>>n.afterDown>>s;n.stages.resize(s);for(auto &[q,age]:n.stages){rect(q);in>>age;}
  in>>n.arm>>n.fall>>n.horizon;
  if(!in||n.horizon>30||n.horizon<0||n.Q<n.P||n.Z<n.A)throw runtime_error("bad stage header");
  n.rates.resize(n.horizon+1);for(int &v:n.rates)in>>v;
 }
 if(!in)throw runtime_error("bad original-world encoding");
}
bool anyOwnerBelow(int x,int f,int ht){
 for(auto &n:rs)if(n.L<=x&&x<n.right()&&2*n.T<=2*f-ht+24&&2*f-ht+24<2*n.bot())return true;
 return false;
}
void raster(int r){
 auto &n=rs[r];n.rows.resize(n.Q-n.P+1);
 // Cache the horizontal body mask until either end of the 6px vertical
 // rectangle changes tile row. Rectangle truncation is exact pre-11.
 pair<int,int> last={-9999,-9999};vector<tuple<int,int,bool>> spans;
 for(int y=n.P;y<=n.Q;y++){
  pair<int,int> key={fl(y-6),fl(y-1)};bool edge=(y==n.P||y==n.Q);
  if(key!=last||edge||y==n.P+1){
   last=key;spans.clear();int a=n.A;bool v=true;
   for(int x=n.A;x<=n.Z+1;x++){
    bool w=(edge||x==n.A||x==n.Z||!blocked(x,y));
    if(x>n.A&&(x==n.Z+1||w!=v||(!w&&x-a>=16))){
     spans.emplace_back(a,x-1,v);a=x;
    }v=w;
   }
  }
  for(auto [a,b,free]:spans){
   bool ok=a<=n.right()-1&&b>=n.L&&y>=n.T-18&&y>=n.minstay;
   // A normal, bound-checked body below its room can keep receiving
   // reads ONLY when the down branch doesn't dispatch or kill. Test a
   // superset of legal stances and all possibly blocking solid entities.
   if(ok&&y>n.bot()&&y<n.Q){
    ok=false;
    for(int x=max(a,n.L);x<=min(b,n.right()-1)&&!ok;x++)for(int h:{6,11}){
     bool down=!n.noD&&anyOwnerBelow(x,y,h);
     bool obstruct=blocked(x,y+4,h);
     for(auto&q:n.zones)obstruct|=q.has(x,x,y);
     for(auto&q:n.plates)obstruct|=(q.a<=x&&x<=q.b&&q.c-4<=y&&y<=q.d+96);
     if(obstruct||(!down&&y-h<=n.bot()+4))ok=true;
    }
   }
   n.rows[y-n.P].push_back(node(r,y,a,b,free,ok));
  }
 }
 for(auto&[q,g]:n.stages){int j=node(r,0,q.a,q.b,false,false);vs[j].minage=g;n.hubs.push_back(j);}
}
bool floorFree(const R&n,int l,int h,int y){
 if(l<=n.A||h>=n.Z||y>=n.Q-3||y<=n.P+3)return true;
 // Up to three free downward pixels near an actual top; treating every
 // lattice top as eligible is deliberately cheap. Local dynamic tops
 // not on the lattice are covered separately.
 if(fl(y+3)>fl(y)){
  // A successful sweep down from above needs a new leading-edge contact;
  // if the legacy pose is embedded in any solid it can only walk into an
  // unblocked one (the first blocked step ends the sweep).
  int j=fl(y+3); for(int i=fl(l-4);i<=fl(h+3);i++)if(tiles.count({i,j}))return true;
 }
 for(auto &p:n.plates)if(p.a<=h&&l<=p.b&&p.c-3<=y&&y<p.d)return true;
 for(auto q:n.sl)if(q[0]<=h&&l<=q[1]&&q[2]-3<=y&&y<q[2])return true;
 return false;
}
void paths(int r){
 auto &n=rs[r];if(n.goal)return;
 for(auto &row:n.rows)for(int i:row){
  int y=vs[i].f,a=vs[i].a,b=vs[i].b;bool air=vs[i].air;
  if(n.op){
   // After a possible talk: no room confinement between reads, free
   // SAME-FOOT snap to any NPC approach target. Dummy still sweeps V.
   for(int x:{712,748,772,808})arc(i,findat(r,x,y),SNAP);
  }
  for(int d:{-1,1})if(y+d>=n.P&&y+d<=n.Q){
   rowrange(r,y+d,a-5,b+5,[&](int j){
    if(!vs[j].air)return;
    arc(i,j,d<0?VERT:DOWN);
    int l=max(a,vs[j].a),h=min(b,vs[j].b);if(l>h)return;
    if(d==1&&floorFree(n,l,h,y))arc(i,j,FREE);
    if(d==-1)for(auto s:n.sl)if(s[0]<=h&&l<=s[1]&&s[2]<y&&y<=s[2]+15)
     arc(i,j,y<=s[2]+6?FREE:SLAT);
   });
  }
  if(!air)rowrange(r,y,a-1,b+1,[&](int j){if(vs[j].air)arc(i,j,FREE);});
  if(a<n.L+4)arc(i,findat(r,n.L+4,y),FREE);
  if(b>n.right()-4)arc(i,findat(r,n.right()-4,y),FREE);
  if(y<n.T-13)for(int h:{6,11})if(y<n.T-24+h)
   rowrange(r,n.T-24+h,a,b,[&](int j){arc(i,j,FREE);});
  for(int k=0;k<(int)n.stages.size();k++)if(n.stages[k].first.has(a,b,y)){
   if(n.stages[k].second==0)vs[i].wake=true;
   arc(i,n.hubs[k],FREE);arc(n.hubs[k],i,FREE);
  }
  for(auto &[q,k]:n.trig)if(q.has(a,b,y))arc(i,findat(r,n.spawn[k].first,n.spawn[k].second),SAVE);
 }
}
pair<int,int> rayrange(R &n,int f){
 auto it=n.rays.find(f);if(it!=n.rays.end())return it->second;
 int l=n.plo-6,h=n.phi+6;
 for(int y=f-n.afterDown-2;y<=f+n.afterUp+2;y++){
  int x=n.phi;
  while(x<n.Z&&!blocked(x+1,y))++x;
  h=max(h,x+6);
  x=n.plo;
  while(n.A<x&&!blocked(x-1,y))--x;
  l=min(l,x-6);
 }
 return n.rays[f]={l,h};
}
// For the selected next room an accepted camera transfer keeps the
// transverse coordinate. Allow obstacle-free movement, but not a free
// change to the farthest respawn in the destination.
void land(int u,int dest,char mode,int a,int b,int y,int fee=TRANS){
 auto &d=rs[dest]; if(d.goal){arc(u,d.rows[0][0],fee);return;}
 if(mode=='U')y=min(y,d.bot()-5);
 if(mode=='D')y=max(y,d.T+12);
 a=clamp(a,d.L+(mode=='R'?4:0),d.right()-(mode=='L'?5:1));
 b=clamp(b,d.L+(mode=='R'?4:0),d.right()-(mode=='L'?5:1));
 y=clamp(y,d.T,d.bot()-1);
 rowrange(dest,y,a,b,[&](int j){arc(u,j,fee);});
 // Squared distance differences are affine in x. An interval can
 // straddle a Voronoi boundary, so don't just pick its midpoint.
 for(int s=0;s<(int)d.spawn.size();s++){
  auto [x0,y0]=d.spawn[s];bool can=true;
  for(auto [x1,y1]:d.spawn){
   long long x=x1>x0?a:b;
   long long diff=(x-x0)*(x-x0)+(y-y0)*(y-y0)-(x-x1)*(x-x1)-(y-y1)*(y-y1);
   if(diff>2){can=false;break;}
  }
  if(can)arc(u,findat(dest,x0,y0),fee==STRANS?SREENTER:REENTER);
 }
}
map<tuple<int,int,char,int>,int> afterHub;
void emit(int i,int r,int dest,char k,int a,int b,int y){
 if(a>b)return;
 land(i,dest,k,a,b,y);
 // Entity order can move the player after the lookup (before loading).
 // All such actual movers are in these spatially local, wide boxes.
 auto &n=rs[r];
 for(int h=0;h<(int)n.zones.size();h++)if(n.zones[h].has(a,b,y)){
  auto key=make_tuple(r,dest,k,h);auto z=afterHub.find(key);
  if(z==afterHub.end()){
   int j=node(r,y,a,b,false,false);afterHub[key]=j;
   // Include transitive overlapping local pushes, independently of depth.
   set<int>seen{h};vector<int>ls{h};
   for(unsigned ix=0;ix<ls.size();ix++){
    Rect p=n.zones[ls[ix]];
    for(int t=0;t<(int)n.zones.size();t++){Rect q=n.zones[t];if(!seen.count(t)&&p.a<=q.b&&q.a<=p.b&&p.c<=q.d&&q.c<=p.d){seen.insert(t);ls.push_back(t);}}
    for(int f=p.c;f<=p.d;f++)land(j,dest,k,p.a,p.b,f);
   }
  }
  arc(i,afterHub[key],FREE);
 }
}
void ports(int r){
 auto &n=rs[r];if(n.goal)return;
 for(auto &row:n.rows)for(int i:row){
  int y=vs[i].f,a=vs[i].a,b=vs[i].b;
  for(int q:n.outs){
   auto &d=rs[q];
   for(int h:{6,11}){
    if(y-h>=n.T&&y<n.bot()&&2*d.T<=2*y-h&&2*y-h<2*d.bot()){
     auto [lo,hi]=rayrange(n,y);
     if(d.L>=n.right())emit(i,r,q,'R',max({a,n.right()-3,d.L-8,lo}),min({b,d.right()-9,hi}),y);
     if(d.right()<=n.L)emit(i,r,q,'L',max({a,d.L+8,lo}),min({b,n.L+3,d.right()+7,hi}),y);
     if(n.op&&d.L>=n.right()){
      int l=max({a,n.right()-3,d.L-8}),h=min(b,d.right()-9);
      if(l<=h)land(i,q,'R',l,h,y,STRANS);
     }
     if(n.op&&d.right()<=n.L){
      int l=max(a,d.L+8),h=min({b,n.L+3,d.right()+7});
      if(l<=h)land(i,q,'L',l,h,y,STRANS);
     }
    }
    int l=max({a,n.L+4,d.L}),rr=min({b,n.right()-4,d.right()-1});if(l>rr)continue;
    if(2*y-h<2*n.T&&2*d.T<=2*y-h-24&&2*y-h-24<2*d.bot()){
     if(!n.roof)emit(i,r,q,'U',l,rr,y);
     else if(y>=n.minup)for(auto [ll,hh]:n.ux)emit(i,r,q,'U',max(l,ll),min(rr,hh),y);
    }
    if(!n.noD&&y>n.bot()&&2*d.T<=2*y-h+24&&2*y-h+24<2*d.bot())emit(i,r,q,'D',l,rr,y);
   }
   if(y==n.Q&&!n.noD&&n.Q<=d.bot()+8){
    int l=max(n.L+4,d.L),rr=min(n.right()-4,d.right()-1);
    if(l<=rr)for(int f=max(y,d.T);f<=d.bot()+5;f++)emit(i,r,q,'D',l,rr,f);
   }
  }
 }
}
using Key=uint64_t;
Key code(int i,int age=0,int full=0,int extra=0){
 return (((Key)i<<6)|age)<<12 | (full<<4)|extra;
}
struct Pose {int i,a,q,d;};
Pose pose(Key k){return {(int)(k>>18),int(k>>12&63),int(k>>4&255),int(k&15)};}
// Reuse the inactive motor-clock field for the obligatory first 6 and
// a consecutive 6a. No motor, spring or scripted player state there.
// 51..41 initial cooldown; 25 ready; 40..31 fast; 30 recovery.
bool timeless=false,plain=false,uncapped=false;
bool calendar(int r,int t){
 return (rs[r].name=="6"||rs[r].name=="6a")&&(t==25||(t>=30&&t<=51));
}
int later(int t){return t==41||t==30||t==25?25:t-1;}
template<class F> void successors(Key key,F add){
 auto [i,t,z,x]=pose(key);const auto &v=vs[i];const auto &n=rs[v.r];
 int q=z%DRIFT,heart=z&HEART;
 bool script=t==SCRIPT,sleep=t==UNARMED,cycle=calendar(v.r,t);int age=sleep||script||cycle?0:t;
 int follow=sleep?0:n.rates[age],step=(heart?6:5)+follow,down=max(0,n.fall-follow);
 if(cycle&&!(t>=31&&t<=40)){step=3;down=2;}
 bool cast=cycle&&t==25&&!q&&!x;
 if(sleep&&v.wake)add(code(i,0,z,x),0,ARM);
 if(n.op&&!script&&748<=v.b&&v.a<=844&&-1064<=v.f&&v.f<=-1052)add(code(i,SCRIPT,z,x),0,TALK);
 if((v.stable||script)&&(z!=heart||x||t<n.horizon||script||cycle)){
  if(v.stable)add(code(i,cycle?later(t):(sleep?UNARMED:min(t+1,n.horizon)),heart),1,TICK);
  if(v.stable&&cast)add(code(i,40),1,TICK);
  if(script)add(code(i,SCRIPT,heart),1,TICK);
 }
 for(auto [j,k]:E[i]){
  if(!script&&(k==SNAP||k==STRANS||k==SREENTER))continue;
  // Native locked walks retain gravity and provide no vertical launch.
  // The chamber has no carrier, one-way or spring. The bound includes
  // the first release read. Histories through s1 retain the older grant.
  if(!uncapped&&script&&!heart&&vs[j].r==v.r&&vs[j].f< -1235)continue;
  if(age<vs[j].minage&&k!=TRANS&&k!=REENTER&&k!=SAVE)continue;
  if(k==DOWN&&x<down)add(code(j,t,z,x+1),0,k);
  else if(k==VERT||k==DOWN){if(q<step)add(code(j,t,z+1,x),0,k);}
  else if(k==FREE||k==SNAP)add(code(j,t,z,x),0,k);
  else if(k==SLAT){if(!(z&DRIFT))add(code(j,t,z|DRIFT,x),0,k);}
  else {
   auto &dest=rs[vs[j].r];
   bool reload=k==REENTER||k==SREENTER;
   int next=(reload||k==SAVE||timeless)?dest.horizon:dest.start();
   int cam=(n.name=="6zb"||n.name=="s1"||dest.name=="6zb"||dest.name=="s1")?min(C,37):C;
   if(cycle&&k==TRANS&&n.name=="6"&&dest.name=="6a"){
    add(code(j,later(t)),cam,k);
    if(cast)add(code(j,40),cam,k);
   }else add(code(j,next,dest.name=="s1"?HEART:heart),k==SAVE?SC:cam+(reload?SC:0),k);
  }
 }
}
// Boundary is the entire first-6 socket, including the most favourable
// occupant of any hidden-state fibre. A reload cannot pick an arbitrary
// second location: at this socket only spawn 0 can be closest.
map<Key,int> seeds(){
 map<Key,int> out;int r=ID.at("6");
 for(int f=-1036;f<=-1033;f++)for(int x=1308;x<=1324;x++){
  int i=findat(r,x,f);
  out[code(i,51)]=0;
  // A nonstandard visit in 5 is independently at least 28 above
  // the direct minimum. Do NOT charge this if its provenance is clean.
  out[code(i)]=plain?0:28;
 }
 auto [x,y]=rs[r].spawn.at(0);out.emplace(code(findat(r,x,y)),SC);
 return out;
}
struct Sol {
 vector<Key> key; vector<int> dist,par,edge; unordered_map<Key,int> where;
 map<int,pair<int,int>> ans;
};
Sol solve(const map<Key,int>&starts,const set<int>&terminal){
 Sol s; vector<vector<int>> buckets(4000);int left=terminal.size(),cap=3998;
 auto put=[&](Key k,int t,int parent,int reason){
  if(t>cap)return;
  auto [it,ok]=s.where.emplace(k,(int)s.key.size());int j=it->second;
  if(ok){s.key.push_back(k);s.dist.push_back(INF);s.par.push_back(-1);s.edge.push_back(-1);}
  if(t>=s.dist[j])return;
  s.dist[j]=t;s.par[j]=parent;s.edge[j]=reason;buckets.at(t).push_back(j);
 };
 for(auto [k,t]:starts)put(k,t,-1,-1);
 for(int t=0;t<=cap;t++)for(size_t b=0;b<buckets[t].size();b++){
  int j=buckets[t][b];if(s.dist[j]!=t)continue;
  auto [i,g,q,x]=pose(s.key[j]);int r=vs[i].r;
  if(terminal.count(r)){
   if(!s.ans.count(r)){s.ans[r]={t,j};if(!--left)cap=t;}
   continue;
  }
  successors(s.key[j],[&](Key k,int c,int why){put(k,t+c,j,why);});
 }
 if(left)throw runtime_error("unsettled real destination");
 return s;
}
void path(ofstream&o,const Sol&s,int id,bool verbose=false){
 vector<int>p;for(;id>=0;id=s.par[id])p.push_back(id);reverse(p.begin(),p.end());
 int last=-1;
 for(int k:p){
  auto [i,age,q,x]=pose(s.key[k]);auto&v=vs[i];int t=s.dist[k];
  if(last!=v.r||s.edge[k]==SAVE||(verbose&&(s.edge[k]==TICK||vs[i].minage||s.edge[k]==ARM||s.edge[k]==TALK))){
   o<<rs[v.r].name<<':'<<t;
   if(!rs[v.r].goal)o<<'@'<<v.a<<".."<<v.b<<','<<v.f<<'['<<age<<']';
   o<<' ';last=v.r;
  }
 }o<<'\n';
}

void varint(ostream& o, Key x){
 while(x>=128){o.put((x&127)|128);x>>=7;}o.put(x);
}
Key number(istream& in){
 Key u=0;
 for(int i=0;i<=56;i+=7){
  int x=in.get();if(x<0)throw runtime_error("short certificate");
  u|=Key(x&127)<<i;if(!(x&128))return u;
 }
 throw runtime_error("bad varint");
}
// Potentials at or above the two target prices can all be replaced
// with the same cap. A sequence of actions is NOT a lower certificate.
void saveDual(const Sol &s,const char *name){
 int w=s.ans.at(ID.at("10")).first,e=s.ans.at(ID.at("10a")).first;
 int cap=max(w,e);vector<pair<Key,int>> a;
 for(size_t j=0;j<s.dist.size();j++)if(s.dist[j]<cap)a.emplace_back(s.key[j],s.dist[j]);
 sort(a.begin(),a.end());
 ofstream f(name,ios::binary);varint(f,w);varint(f,e);varint(f,a.size());Key prev=0;
 for(auto [k,d]:a){varint(f,k-prev);varint(f,d);prev=k;}
 if(!f)throw runtime_error("certificate write");
}
// Rebuild the graph in a fresh invocation; NO Dijkstra or predecessor
// data in this mode. Unlisted cells, including whole unvisited rooms, get
// rank cap. All edges from those cells automatically satisfy the inequality.
void audit(ofstream&o,const char*name,bool challenge=false){
 ifstream f(name,ios::binary);
 int w=number(f),e=number(f),cap=max(w,e);
 if(min(w,e)<1||cap>=3999)throw runtime_error("bad targets");
 auto count=number(f);if(count>100000000)throw runtime_error("bad domain");
 unordered_map<Key,int> p;p.reserve(count);Key k=0;
 for(Key j=0;j<count;j++){
  k+=number(f);int d=number(f);auto [i,t,z,x]=pose(k);
  if(i<0||i>=(int)vs.size()||k!=code(i,t,z,x)||d<0||d>=cap)throw runtime_error("bad key/value");
  auto &r=rs[vs[i].r];
  if(t>r.horizon&&!(r.op&&t==SCRIPT)&&!(r.arm&&t==UNARMED)&&!calendar(vs[i].r,t))throw runtime_error("bad age");
  if(z>=2*HEART||x>6||!p.emplace(k,d).second)throw runtime_error("bad/duplicated label");
 }
 if(f.peek()!=-1)throw runtime_error("extra labels");
 auto rank=[&](Key k){auto it=p.find(k);return it==p.end()?cap:it->second;};
 for(auto [key,d]:seeds())if(rank(key)>d)throw runtime_error("bad first-6 boundary");
 if(challenge){
  // Negative regression control. Raise the price of ONE nonterminal
  // zero-cost successor of a seed. The control harness must reject it.
  // This copy exists only in the verifier, not in any game or simulator.
  auto seed=seeds();Key change=UINT64_MAX;
  for(auto [key,d]:seed)if(d==0)successors(key,[&](Key k,int c,int){
   if(c==0&&!seed.count(k)&&rank(k)==0)change=min(change,k);
  });
  if(change==UINT64_MAX)throw runtime_error("no negative control");
  p.at(change)=1;
 }
 vector<int> first(rs.size(),cap),nkeys(rs.size());
 map<pair<int,int>,pair<long long,int>> stats;
 long long total=0;
 for(auto [key,d]:p){
  auto [i,t,z,x]=pose(key);int r=vs[i].r;
  first[r]=min(first[r],d);++nkeys[r];
  if(rs[r].goal){
   if(d<(rs[r].name=="10"?w:e))throw runtime_error("bad target label");
   continue;
  }
  successors(key,[&](Key next,int c,int kind){
   int dv=rank(next)-d;
   if(dv>c)throw runtime_error("Bellman failure "+to_string(key)+"->"+to_string(next)+" by "+to_string(dv-c));
   auto &s=stats[{kind,c}];s.first++;s.second=max(s.second,dv);total++;
  });
 }
 o<<"audited "<<w<<' '<<e<<' '<<cap<<' '<<count<<' '<<total<<'\n';
 for(auto [op,v]:stats)o<<"arc "<<op.first<<' '<<op.second<<' '<<v.first<<' '<<v.second<<'\n';
 for(size_t i=0;i<rs.size();i++)o<<"room "<<rs[i].name<<' '<<first[i]<<' '<<nkeys[i]<<'\n';
}
// Reverse room table. This part is not needed for the chapter bound.
// Only at a western admission which keeps this visit in 6a up to 6b,
// no prior s1. No need to preserve spent/unused grounded charges here.
void gallery(ofstream &o){
 int a=ID.at("6a"),b=ID.at("6b");const auto& n=rs[a];
 if(n.arm||n.horizon||n.fall||n.op||n.rates.at(0)||!n.trig.empty())throw runtime_error("different gallery");
 unordered_map<Key,vector<pair<Key,int>>> rev;
 unordered_map<Key,int> d;priority_queue<pair<int,Key>> q;
 auto put=[&](Key k,int v){
  auto [i,ok]=d.emplace(k,v);if(ok||i->second>v){i->second=v;q.push({-v,k});}
 };
 for(auto &row:n.rows)for(int i:row)for(int bit:{0,DRIFT})for(int j=0;j<=5;j++){
  Key u=code(i,0,bit+j);
  successors(u,[&](Key v,int c,int why){
   auto r=vs[pose(v).i].r;
   if(r==a)rev[v].emplace_back(u,c);
   if(r==b&&why==TRANS)put(u,c);
  });
 }
 while(!q.empty()){
  auto [nv,k]=q.top();q.pop();if(d.at(k)!=-nv)continue;
  auto it=rev.find(k);if(it!=rev.end())for(auto [u,c]:it->second)put(u,c-nv);
 }
 auto val=[&](Key k){auto it=d.find(k);return it==d.end()?3999:min(it->second,3999);};
 unsigned long long na=0,nd=0;
 for(auto &[v,back]:rev)for(auto [u,c]:back){
  if(val(u)>val(v)+c)throw runtime_error("gallery interior");
  na++;
 }
 for(auto &row:n.rows)for(int i:row)for(int bit:{0,DRIFT})for(int j=0;j<=5;j++){
  Key u=code(i,0,bit+j);
  successors(u,[&](Key v,int c,int why){
   if(vs[pose(v).i].r==b&&why==TRANS){
    if(val(u)>c)throw runtime_error("gallery dispatch");
    ++nd;
   }
  });
 }
 auto [x,y]=n.spawn[0];int reload=SC+val(code(findat(a,x,y)));
 o<<"gallery "<<na<<' '<<nd<<' '<<reload<<'\n';
 // Each row reports horizontal intervals on which this relaxed value is
 // constant. Includes ghost/clamp states; not a claim all X are feasible.
 for(int f=-1202;f<=-1029;f++){
  int l=1620,cur=-1;
  for(int x=1620;x<=1699;x++){
   int price=x>1698?-1:min(reload,val(code(findat(a,x,f))));
   if(price!=cur){
    if(cur>=0)o<<"cell "<<f<<' '<<l<<' '<<x-1<<' '<<cur<<'\n';
    l=x;cur=price;
   }
  }
 }
}
// Constrain each read to the actual integer body sampled after the
// paid tick (not Math.Round of the exact/subpixel coordinates). These
// are independent positive controls and play no part in graph building.
void replay(ofstream& out,const char* name){
 ifstream f(name);string a,b;int length,cases=0;
 set<Key> fromSix;
 while(f>>a>>b>>length){
  int r=ID.at(a),d=ID.at(b);int x,y;
  vector<int> required;
  for(int k=0;k<=length;k++){
   if(!(f>>x>>y))throw runtime_error("malformed control");
   required.push_back(findat(k==length?d:r,x,y));
  }
  set<Key> frontier{code(required[0],rs[r].start())};
  if(a=="6")frontier={code(required[0],51)};
  if(a=="6a")frontier=fromSix;
  for(int k=1;k<length;k++){
   bool last=k==length-1;
   set<Key> next;
   unordered_set<Key> seen(frontier.begin(),frontier.end());
   vector<Key> todo(frontier.begin(),frontier.end());
   for(size_t z=0;z<todo.size();z++){
    auto u=todo[z]; auto [i,t,q,extra]=pose(u);
    if(i==required[k]&&!last&&vs[i].stable&&(t==UNARMED||t==rs[r].horizon))
     next.insert(code(i,t,q&HEART)); // retained for a redundant paid self-loop
    successors(u,[&](Key v,int cost,int op){
     if(!cost&&seen.insert(v).second)todo.push_back(v);
     else if(i==required[k]&&op==TICK&&!last)next.insert(v);
     else if(i==required[k]&&last&&op==TRANS&&vs[pose(v).i].r==d&&
             (rs[d].goal||pose(v).i==required[length]))next.insert(v);
    });
   }
   if(next.empty())throw runtime_error("uncovered "+a+"->"+b+" at paid "+to_string(k));
   frontier=move(next);
  }
  if(a=="6")fromSix=frontier;
  ++cases;out<<"control "<<a<<' '<<b<<' '<<length-1<<'\n';
 }
 if(cases!=10)throw runtime_error("expected both forks");
}
int operation(int ac,char**av){
 if(ac!=5)return 2;
 string task=av[3];C=task=="37"?37:40;SC=28;
 input(av[1]);
 for(int r=0;r<(int)rs.size();r++)raster(r);
 for(int r=0;r<(int)rs.size();r++)paths(r);
 for(int r=0;r<(int)rs.size();r++)ports(r);
 long long edges=0;for(auto &v:E){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());edges+=v.size();}
 ofstream out(av[2]);out<<"size "<<vs.size()<<' '<<edges<<' '<<C<<' '<<SC<<'\n';
 if(task=="check"){audit(out,av[4]);gallery(out);}
 else if(task=="challenge")audit(out,av[4],true);
 else if(task=="control")replay(out,av[4]);
 else if(task=="build"||task=="open"||task=="37"||task=="plain"||task=="air"){
  timeless=task=="open";plain=task=="plain";uncapped=task=="air";
  set<int> target={ID.at("10"),ID.at("10a")};
  auto s=solve(seeds(),target);
  for(int dest:target){auto [d,id]=s.ans.at(dest);out<<"first "<<rs[dest].name<<' '<<d<<' ';path(out,s,id);}
  if(task=="build")saveDual(s,av[4]);
 }else throw runtime_error("unknown action");
 if(!out)throw runtime_error("report write");
 return 0;
}
int main(int ac,char**av){
 try{return operation(ac,av);}
 catch(const exception& ex){cerr<<ex.what()<<'\n';return 1;}
}
~~~~~~

<a id="src-passlean-py"></a>
## passlean.py

[回到本节](README.md)

~~~~~~python
"""Kernel side: finite calendar, caps, path induction, case accounting.
The graph-to-arc maxima are checked by the separate binary-label reader."""
def lean(bill,spine,arcs):
    cs=[];prices=[]
    for room in spine['components']:
        for z in room['offers']:
            cs.append('⟨%s⟩'%','.join(str(x) for x in
                (z['active']-1,z['delay'],room['slow'],z['minimumGain'],z['fee'],room['paid'])))
        prices.append(str(room['paid']))
    ops=','.join('(%d,%d)'%(m,c) for _,c,_,m in arcs)
    w,e=bill['west'],bill['east'];total=bill['lower']
    return '''import Init
set_option maxHeartbeats 10000000
set_option maxRecDepth 250000
namespace PassGraph
-- Within the first five direct visits the best possible calendar
-- before the claimed earliest action. Test each number of paid casts.
structure Offer where
  n : Nat
  delay : Nat
  slow : Nat
  required : Nat
  reload : Nat
  price : Nat
def test (o : Offer) : Bool :=
  let requests := (o.n - o.delay + 11) / 12
  let a := (List.range (requests+1)).all fun d =>
    let fast := min (10*d) (o.n+1-o.delay-2*d)
    let gain := if o.slow == 5000 then 5000*o.n else
      o.slow*(o.n-d-fast) + 4001*fast
    decide (gain < o.required)
  a && decide (o.price ≤ o.n+1-2+40+o.reload ∧ o.price ≤ 3*37)
def offers : List Offer := ['''+','.join(cs)+''']
theorem calendars : offers.all test = true := by decide

-- The entries are (largest positive difference, operator fee).
def bounds : List (Nat × Nat) := ['''+ops+''']
theorem envelope : bounds.all (fun p => decide (p.1 ≤ p.2)) = true := by decide
inductive Route : Nat → Nat → Prop where
  | start {p g : Nat} : p ≤ g → Route p g
  | step {p g p' m c : Nat} : Route p g → (m,c) ∈ bounds →
      p' ≤ p+m → Route p' (g+c)
  | cheap {p g p' c : Nat} : Route p g → p' ≤ p → Route p' (g+c)
theorem potentials {p g : Nat} (run : Route p g) : p ≤ g := by
  induction run with
  | start h => exact h
  | @step a g b m c _ h _ ih =>
    have h1 := List.all_eq_true.mp envelope (m,c) h
    have h2 : m ≤ c := by simpa using h1
    omega
  | cheap _ _ _ => omega
theorem fiveColumns (prev next x : Int) (h : prev < x) (k : x ≤ next)
    (move : next ≤ prev+5) : x ≤ next ∧ next ≤ x+4 := by omega
theorem gallery (low high : Int) (h : -1058 ≤ low) (k : high ≤ -1144) :
    86 ≤ low - high := by omega
''' + f'''
theorem join (before p paid turn after : Nat)
    (prefixCost : {'+'.join(prices)} ≤ before) (run : Route p paid)
    (fork : ({e} ≤ p ∧ 136 ≤ turn) ∨ ({w} ≤ p ∧ 74+99 ≤ turn))
    (upper : 54+min 98 111+13 ≤ after) :
    {total} ≤ before+paid+turn+after := by
  have h := potentials run
  rcases fork with l|l <;> omega
theorem scale : {total} * 17 = {total*17} ∧ {total} < 2887 := by decide
end PassGraph
#print axioms PassGraph.calendars
#print axioms PassGraph.potentials
#print axioms PassGraph.join
'''
~~~~~~

<a id="src-spine-py"></a>
## spine.py

[回到本节](README.md)

~~~~~~python
"""Six compulsory, priced climbs. Integer inequalities in thousandths of a
pixel; do NOT run this calendar past a real side transition or new lift."""
import math,struct
from fractions import Fraction as Q
from export import need

def compress(f,bands):
    return f-sum(max(0,min(f,b)-a) for a,b in bands)

def height(n,delay,slow):
    # A cast's request carries no primary lift. No more than 10 fast
    # moves per request, and none before the initial cooldown. This
    # intentionally permits recharge even when there's no floor at all.
    # Each COMPLETE inter-cast interval has at least one slow read too.
    return max((n-d)*slow+min(10*d,max(0,n-delay-2*d+1))*(4001-slow)
               for d in range((max(n-delay,0)+11)//12+1))

def calendar(delay,slow):
    # Independent expansion of a resettable, arbitrarily refillable
    # controller. It may use the slow rate even on a cancelled fast read.
    bank={(delay,0):0};out=[0]
    for n in range(1,100):
        new={}
        for (wait,fast),z in bank.items():
            k=(max(0,wait-1),max(0,fast-1))
            new[k]=max(new.get(k,0),z+(4001 if fast else slow))
            if not wait:new[11,10]=max(z,new.get((11,10),0))
        bank=new
        out.append(max(bank.values()))
        need(out[-1]==height(n,delay,slow),('calendar',delay,slow,n))
    return out

def run(rs,k):
    f32=lambda x:struct.unpack('<f',struct.pack('<f',x))[0]
    dt=f32(.0166667);dtq=Q(dt)
    # Wait/update chronology; compare integer potential margins to a
    # conservative binary32 additive error, not a fitted trajectory.
    tic={}
    for w in (.15,.2):
        a=f32(w);n=0
        while a>0:n+=1;a=f32(a-dt)
        tic[str(w)]=n
    need(tic=={'0.15':9,'0.2':12},'different controller step')
    for speed,limit in ((160,3000),(185,3170),(190,3335),(240,4001)):
        d=dtq*speed+Q(1,2**18)
        need(max(math.floor(d),math.floor(d)+min(1,2*(d%1)))<=Q(limit,1000),
             'potential allowance')
    # The only zip before first 5 has a rise of eight. Before taking
    # integer motion, MoveToY reports an unrounded speed, not 1/dt.
    need((8*Q(22,7)*dtq+Q(1,128))/dtq<30,'small lift')
    plan=('1','2','3','4','3b','5','6');costs=[];out=[]
    for j,n in enumerate(plan[:-1]):
        nn=plan[j+1];r=rs[n];cert=k['roof'][n]
        gate=k['firstFrontiers'][nn]
        need(len(gate)==1 and gate[0]['source']==n and gate[0]['mode']=='U' and
             cert['ok'] and cert['targets']==[nn],'not a single certified upward gate')
        a=144 if j==0 else k['firstFrontiers'][n][0]['readyFloorY'][0]
        b=min(f for x,f in r['spawns'])
        target=r['y']+5
        es=r['entities'];blocks=[e for e in es if e['type']=='zipMover']
        need(not any(e['type'] in ('fallingBlock','npc','birdForsakenCityGem','cassette') for e in es),'other force')
        need(len(blocks)==int(n in ('4','5')),'new car')
        intervals=[];extra=0
        for e in es:
            y=e['y']
            if e['type']=='jumpThru':intervals.append([y-1,y+15])
            if e['type']=='spring':intervals.append([y-8,y+11])
        if n=='4':
            car=blocks[0]
            need([car['y'],car['height'],car['nodes'][0][1]]==[-472,16,-480],'different small car')
            intervals.append([-493,-436]);extra=8
        if n=='5':
            car=blocks[0]
            need([car['x'],car['y'],car['width'],car['nodes']]==[1128,-760,32,[[1128,-840]]] and
                 [e['x'] for e in es if e['type']=='spring']==[1320],'spring might ride')
            # Leg after LAST contact in this visit, including its own
            # read. At most 80-H more upward travel when the offset is
            # H; allow 10 px of stale pre-contact follow. For no
            # contact this start is strictly more favourable as well.
            need(min(a,b)>=-760 and sorted(set(map(tuple,intervals)))==[(-904,-885),(-753,-737)],'wrong 5 opening')
            a=b=-852;extra=10
        bands=[]
        for l,h in sorted(intervals):
            if bands and l<=bands[-1][1]:bands[-1][1]=max(h,bands[-1][1])
            else:bands.append([l,h])
        slow={'1':3000,'2':3170,'3':3000,'4':3335,'3b':3335,'5':5000}[n]
        visits=[]
        for origin,start,delay,fee in [('ready',a,11 if 0<j<5 else 0,0),('reload',b,0,28)]:
            if j==0 and origin=='reload':fee=0
            need(start-1>=target,'source already above target')
            goal=1000*(compress(start-1,bands)-compress(target,bands)-extra)
            table=calendar(delay,slow) if slow<5000 else [5000*i for i in range(100)]
            steps=next(i for i,u in enumerate(table) if u>=goal)
            need(1<steps<80 and table[steps-1]<goal<=table[steps],'calendar failed')
            visits.append(dict(mode=origin,start=start,delay=delay,minimumGain=goal,credit=extra,
                 boundOneBefore=table[steps-1],boundAt=table[steps],active=steps,fee=fee,
                 paid=steps-2+40+fee))
        best=min(3*37,*[v['paid'] for v in visits])
        costs.append(best)
        out.append(dict(room=n,destination=nn,bands=bands,target=target,slow=slow,offers=visits,paid=best))
    return dict(clock=tic,components=out,parts=costs,total=sum(costs))
~~~~~~
