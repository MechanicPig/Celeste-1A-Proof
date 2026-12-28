# keystone · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Keystone.lean](Keystone.lean)

- [west.py](#src-west-py)

<a id="src-west-py"></a>
## west.py

[回到本节](README.md)

~~~~~~python
"""Cost of the W detour, with and without access to the vertical lift.
Uses the already certified Underpass tags; no new history is assumed
interchangeable merely because the actor has the same position."""
import sys,subprocess
from pathlib import Path
K=Path(__file__).resolve().parent;P=K.parent;V=P/'viaduct';U=P/'underpass'
sys.path.insert(0,str(V))
from terrain import ROOT,KB,need,read,sh,box,atlas,dt,json
import meter,cut,gates
def kernel():
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    p=subprocess.run([str(exe),'-DwarningAsError=true',str(K/'Keystone.lean')],
        capture_output=True,encoding='utf8',timeout=90)
    words='shutter returnLate two other dominate price thresholds'.split()
    lines=p.stdout.splitlines()
    need(not p.returncode and not p.stderr and all(t not in p.stdout for t in ['sorryAx','Lean.ofReduceBool'])
         and len(lines)==len(words)and all("'Keystone."+s+"'" in l for s,l in zip(words,lines)),p.stdout+p.stderr)
    return lines
def delay(r,F,old):
    cars=lambda n:[(v['x'],v['y'],v['width'],v['height'],v['nodes'])for v in r[n]['entities']if v['type']=='zipMover']
    need(cars('10')==[(3480,-2216,48,16,[[3480,-2264]])]and
         cars('9b')==[(3576,-2120,24,32,[[3640,-2120]])]and
         all(e['type']in ('jumpThru','crumbleBlock','zipMover','spikesLeft','spikesRight','wire')for e in r['10']['entities']),
         'car')
    need(box(3544,-2216,24,88)<=F and
         all(box(x-4,f-6,8,6)&F for x in range(3552,3557)for f in range(-2215,-2132)),'missing shutter')
    need(r['9']['y']==-2088 and r['11']['y']+r['11']['height']==-2416 and
        -2197-6*13-18>-2416 and -2197+6*13+12<-2088,'early side route')
    b=read(P/'bubblegate/certificate.json')['tenRight']
    need(b['downColumns']==[[3580,3612]] and b['firstDownFootOverrun']<=11 and
         old['bound']['paths']==[['11:W','9b','10a'],['9','9b','10a'],['9b','10a']],'door')
    z=(KB/'ZipMover.cs').read_text(encoding='utf-8-sig')
    i=z.index('private IEnumerator Sequence()')
    for word in ('if (!HasPlayerRider())','yield return 0.1f;','float at = 0f;',
        'yield return null;','at = Calc.Approach(at, 1f, 2f * Engine.DeltaTime);','MoveTo(vector);'):
        i=z.index(word,i)+len(word)
    need('TransitionUpdate'not in z,'early runner')
    t=cut.fp(.1);series=[]
    while t>0:series.append(t);t=cut.fp(t-dt)
    need(len(series)==6,'motor clock')
    # First five: normal or WB; east strip of 10 has just the one board.
    need([e['y'] for e in r['10']['entities']if e['type']=='jumpThru'and e['y']>=-2260]==[-2208]
         and 160*dt+1<4 and 40*dt+1<2 and 240*dt+1<6,'per-axis caps')
    high=[4*j+1 for j in range(5)]
    need(max(high)<19 and 3528+5+5<3552 and 3556+5<3580,'early sighting')
    rider=6;motion=rider+len(series)+2
    gain=8*(16-motion+1)
    need((motion,gain)==(14,24) and gain<2216-2191 and gain+8>=25,'sill')
    return dict(wall=[3544,-2216,24,88],witness=[3552,3556],preSweep=high,waits=series,
        earliestRider=rider,earliestMotion=motion,maxReturnBy16=gain,required=25,
        oneEarly=gain+8,lowerCar=17)
def payment(old):
    levels=[2128000,2160000]
    inputs=old['bound']['profile'];cold=[2126000];hot=[2126000]
    need(inputs['low'][13:]==[-2123988,-2119987] and
         old['bound']['drop10']['maxima']==[5253179,15002534],'fall')
    for line,step in [(cold,4001),(hot,5000)]:
        while line[-1]<2187000:
            h=line[-1]
            z=gates.above(h,step,(2040,2088,2088,2104,2128,2160))
            # Independent reduction to just the upper two on this domain.
            opts=[h+step]
            for s in levels:
                if s<=h+19000:opts.append(min(s+2000,h+1000)+step)
                if s<=h+7000:opts.append(min(s+2000,h+7000)+4001)
            need(max(opts)==z,'omitted slat')
            line.append(z)
    need(hot==inputs['high']and cold[12:]==[2186006,2190007],'cold rise')
    charge=[]
    for k in range(15,29):
        rise=len(cold if k<=16 else hot)-1
        cost=k+40+min(28,14+rise-1)+40
        charge.append([k,rise,cost])
    low=min(min(t[-1]for t in charge),28+40+24+40,7+40+2*37,4*37)
    need(low==121,'budget')
    return dict(cold=cold,hot=hot,charges=charge,reload10=132,three=121,many=148,WtoE=low)
def rules(table,fee):
    prices=[z[-2]for z in table]
    need(len(set(tuple(z[:6])for z in table))==len(prices)==1036 and
         max(prices)==2099 and all(z[-1]==z[-2]+1-115 for z in table),'tags')
    result=[[*z[:-1],z[-2]+1-fee] for z in table]
    grid=[]
    for w in range(min(x[-1]for x in result)-1,max(x[-1]for x in result)+3):
        a=sum(v<w+119 for v in prices);b=sum(v<w+fee for v in prices)
        ties=sum(v==w+fee for v in prices)
        need(b==sum(w>=z[-1]for z in result),'row threshold')
        grid.append([w,a,b,ties])
    need(fee==121,'tariff')
    need([1978,1023,1032,4]in grid and [1979,1028,1036,0]in grid and
         any(u[:3]==[1968,760,813]for u in grid),'strict vs tie')
    return dict(grid=grid,table=result,uniform=max(x[-1]for x in result))
def finish():
    m,r,a,F=atlas()
    old=read(U/'certificate.json');v=read(V/'certificate.json');t=v['ledger']
    need(sh(U/'certificate.json')==v['base']['links']['underpass'] and
         (t['lower'],t['fork'],t['east'],t['west'])==(1664,1252,1664,1783) and
         all(sh(V/n)==h for n,h in v['local'].items()),'skeleton')
    prev=read(P/'isthmus/certificate.json')
    need(sh(P/'isthmus/certificate.json')==v['base']['ist']and
        all(sh(KB/(name+'.cs'))==h for name,h in read(P/'spindle/certificate.json')['sources'].items()) and
        old['bound']['sources']['passage/certificate.json']==sh(P/'passage/certificate.json'),'changed premises')
    stamps=dict(player=meter.require_lines(KB/'Player.cs',['public override bool IsRiding(Solid solid)',
        'public void BeforeDownTransition()','Speed.Y = Math.Max(0f, Speed.Y);',
        'return CollideCheck(solid, Position + Vector2.UnitX * (float)Facing);']),
      solid=meter.require_lines(KB/'Solid.cs',['if (entity.IsRiding(this))','entity.LiftSpeed = LiftSpeed;']),
      motor=sh(KB/'ZipMover.cs'),coroutine=sh(KB.parent/'Monocle'/'Coroutine.cs'))
    need(stamps['motor']==v['physics']['ZipMover']and stamps['coroutine']==v['physics']['Coroutine'],'different mover')
    barrier=delay(r,F,old);price=payment(old);tags=rules(old['table'],price['WtoE'])
    challenges=[]
    def reject(fn,code):
        try:fn()
        except ValueError as ex:need(code in str(ex),('false response',ex))
        else:raise ValueError(('unexpected success',code))
        challenges.append(code)
    reject(lambda:delay(r,F-{(444,-277)},old),'missing shutter')
    reject(lambda:rules(old['table'][:-1],121),'tags')
    reject(lambda:rules(old['table'],120),'tariff')
    win=old['example']
    need(meter.control()==prev['films']and win['visits'][1][-3:]==[['10',2126],['9b',2205],['10a',2463]]
        and win['cost']['delta']==383 and win['result']==[2895,3278]and win['raw']==875,'control')
    w=min(price['WtoE']+412,567)
    need((w,2887-w,1252+w)==(533,2354,1785),'last')
    return dict(stamps=stamps,source=sh(K/'west.py'),lean=sh(K/'Keystone.lean'),logic=kernel(),
        base=sh(V/'certificate.json'),underpass=sh(U/'certificate.json'),barrier=barrier,prices=price,
        coverage=tags,challenge=challenges,replay=win['result'],gate=[1252,412,w,1664,1785,2354],
        liveAdvanced=False)
if __name__=='__main__':
    v=finish();dst=K/'certificate.json'
    if '--write'in sys.argv:dst.write_bytes((json.dumps(v,indent=1)+'\n').encode())
    need(read(dst)==v,'new output')
    print(v['gate'],v['coverage']['grid'][-4:],v['prices']['cold'][-2:])
~~~~~~
