# cleft12 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Cleft.lean](Cleft.lean)

- [alarm.py](#src-alarm-py)
- [c12after.py](#src-c12after-py)
- [c12chart.py](#src-c12chart-py)
- [c12cold.py](#src-c12cold-py)
- [c12hull.py](#src-c12hull-py)
- [c12limits.py](#src-c12limits-py)
- [c12low.py](#src-c12low-py)
- [c12real.py](#src-c12real-py)
- [c12register.py](#src-c12register-py)
- [c12sales.py](#src-c12sales-py)
- [chainC.py](#src-chainc-py)
- [cleft.py](#src-cleft-py)
- [cleft_bill.py](#src-cleft-bill-py)
- [cleft_coast.py](#src-cleft-coast-py)
- [cleft_dial.py](#src-cleft-dial-py)
- [cleft_first.py](#src-cleft-first-py)
- [cleft_judge.py](#src-cleft-judge-py)
- [cleft_spool.py](#src-cleft-spool-py)
- [clockface.py](#src-clockface-py)
- [contact.py](#src-contact-py)
- [dry.py](#src-dry-py)
- [eastern.py](#src-eastern-py)
- [fallrate.py](#src-fallrate-py)
- [firn.py](#src-firn-py)
- [flank.py](#src-flank-py)
- [Gates.lean](#src-gates-lean)
- [highrun.py](#src-highrun-py)
- [keelC.py](#src-keelc-py)
- [lamina.py](#src-lamina-py)
- [larch.py](#src-larch-py)
- [listings.py](#src-listings-py)
- [records.py](#src-records-py)
- [roller.py](#src-roller-py)
- [sight.py](#src-sight-py)
- [squall.py](#src-squall-py)
- [stand.py](#src-stand-py)
- [stitch.py](#src-stitch-py)
- [stressC.py](#src-stressc-py)
- [ticket.py](#src-ticket-py)
- [verify_cleft12.py](#src-verify-cleft12-py)

<a id="src-alarm-py"></a>
## alarm.py

[回到本节](README.md)

~~~~~~python
"""Reask which of the two upper triggers can be active (and how) while the others are unshifted."""
from cleft import *
from functools import cache
@cache
def shelfC(plan):
    sc,n,j,*more=plan.split('.');j=int(j);n=int(n);c=chan.inject;w=yp.tw
    s=w.switchT(w.beaconT(3 if sc=='M' else 4,n))
    if j:
        w.lanternT('flash3',True)
        s=w.su.pcode(s,['','roll12','fan12','proofT'][j])
    s=c(s,w.table12(n+1,24),w.table12(n+1,29 if sc=='M' else 13))
    s=c(c(s,'Meta rooms[64]','Meta rooms[74]'),'Choices choose[3][62]','Choices choose[3][73]')
    s=c(s,'const int roll=min(6,offset());','const int roll=min(3,offset());')
    s=zeroF(s,7);s=safeW(tiltL(s))
    s=c(s,'void settle(int x,int y,int q,Sky a){',r'''int alarmC[100][8][6];
void settle(int x,int y,int q,Sky a){''')
    s=c(s,'''        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;''',r'''        int t=day+(q==N);
        auto &line=alarmC[t][(x==220)*4+2*q+!!a.charged];
        line[0]++;line[1]=max(line[1],int(a.wl[0]));
        line[2]=max(line[2],int(a.d));line[3]=max(line[3],int(a.l));
        line[4]=max(line[4],int(a.grace));line[5]=max(line[5],y);
        terminal();''')
    s=c(s,'        if(victory>=0){goal();',r'''        for(int key=0;key<8;key++)if(int* v=alarmC[day][key];v[0]){
            cout<<"Watch "<<day<<" "<<key;
            for(int i=0;i<6;i++)cout<<" "<<v[i];
            cout<<endl;
        }
        if(victory>=0){goal();''')
    return n,int(more[0])if more else 64,s,yp.t.geom12()
if __name__=='__main__':
    for u in sys.argv[1:]:drillC(u,shelfC)
~~~~~~

<a id="src-c12after-py"></a>
## c12after.py

[回到本节](README.md)

~~~~~~python
"""A fixed vertical transfer cannot yield a floor observation *of this tick*.
The moving block is x<=116: a positive move to its east is pure following,
and occurs after OnGround, while a previously reached static floor blocks it.
"""
from c12low import *
def afterC(plan,red=False):
    src,f=plan.split('_');f=int(f)
    if src[0]in'WPQT': n,m,s,g=sweepC(src,red)
    else:n,m,s,g=gateLowC(src,red)
    c=chan.inject
    if f&1:s=c(s,'if((!t.floor&&!support)||a.d<0||(!optional&&t.poison))continue;',r'''if(optional&&x>116)continue;
            if((!t.floor&&!support)||a.d<0||(!optional&&t.poison))continue;''')
    if f&2:s=c(s,'    return key;',r'''    if(x<=225)key|=K(a.kick>0)<<54;
    return key;''')
    if f&4:s=c(s,'    return key;',r'''    if(x>=118&&x<218)key|=K(a.i1+2*a.leg)<<48;
    return key;''')
    return n,m,s,g
if __name__=='__main__':
    for x in sys.argv[1:]:drillC(x,afterC)
~~~~~~

<a id="src-c12chart-py"></a>
## c12chart.py

[回到本节](README.md)

~~~~~~python
"""Record all unsatisfied offers after issuing the price deadlines."""
from c12after import *
def chartC(s,slot):
    u='void early(int x,int y,int q,Sky a){'
    k='''    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}'''
    if slot:s=between(s,'void terminal(){','void early(','''void terminal(){exits++;}
''')
    s=chan.inject(s,u,r'''int largestU[136][100][2][10]{};
int countsU[136][100][2][10]{};
''' +u)
    s=chan.inject(s,k,r'''    terminal();
    int h=clamp(height-2700,0,99);
    req(x>=421&&q<10&&l>=0&&l<=134,"cross day");
    int mark=!!a.mark||q==S;
    auto &j=largestU[l][h][mark][q];
    j=max(j,u);countsU[l][h][mark][q]++;''')
    tail=r'''    for(int i=0;i<136;i++)for(int j=0;j<100;j++)for(int k=0;k<2;k++)for(int q=0;q<10;q++){
        int c=countsU[i][j][k][q];
        if(c)cout<<"O "<<i<<' '<<2700+j<<' '<<k<<' '<<q<<' '<<largestU[i][j][k][q]<<' '<<c<<endl;
    }
'''
    stop='    cout<<"Cleared "'if slot else '    if(recordArcs)finishArcs(src->z.size());'
    s=chan.inject(s,stop,tail+stop)
    return s
def highSpot(plan):
    n,m,s,b=dialJudgeC(plan)
    return n,m,chartC(s,True),b
def spotC(plan):
    n,m,s,b=afterC(plan)
    return n,m,chartC(s,False),b
if __name__=='__main__':
    for arg in sys.argv[1:]:
        if arg.split(':')[1].startswith("A"):
            if not segmentsC(arg,highSpot):break
        else:drillC(arg,spotC)
~~~~~~

<a id="src-c12cold-py"></a>
## c12cold.py

[回到本节](README.md)

~~~~~~python
"""Joint final approach from the left-stone chamber. Entries are
obligations to audit, NOT a statement that these pairs are attainable."""
from c12hull import *
SHELVES={
 (120,0):[(2750,1190),(2752,1094),(2759,989)],
 (120,1):[(2754,825)],
 (121,0):[(2757,1380),(2759,1229),(2761,1138),(2764,1020),(2766,985)],
 (121,1):[(2752,1103),(2754,1009),(2756,946)],
 (122,0):[(2757,1441),(2760,1380),(2762,1229),(2764,1133),(2766,1016),(2768,960)],
 (122,1):[(2756,1003),(2758,926)],
 (123,0):[(2760,1440),(2761,1261),(2762,1260),(2764,1140)],
 (123,1):[(2758,931)],
 (124,0):[(2763,1260),(2764,1221)]
}
DIAG={120:(2764,989),121:(2762,1138)}
def ashC(plan):
    n,m,s,g=dialJudgeC(plan)
    r=['    bool ink=a.mark||q==S;']
    for (l,k),pairs in SHELVES.items():
        w='||'.join(f'(height<={h}&&u<={v})'for h,v in pairs)
        r.append(f'    if(l=={l}&&ink=={k}&&({w}))lift=false;')
    for l,(h,v)in DIAG.items():
        r.append(f'    if(l=={l}&&!ink&&q==B&&height<={h}&&u<={v})lift=false;')
    return n,m,chan.inject(s,'    if(!((unsigned(left)','\n'.join(r)+'\n    if(!((unsigned(left)'),g
def witnessC(u,k,h,t,price=2796000):
    # Different verifier: deterministic transitions, bulk sort instead
    # of incremental pruning. Time horizon n-1 on running bodies.
    v=max(u+4,325)
    if k:v=-(-v*1201//1000)
    x=1000*max(3829,3828-(-16667*u//10**6))
    states={(0,True,max(h,2744)*1000,x,v)}
    rows=[];m=133-t
    for day in range(1,m+1):
        table=set()
        for s,j,H,X,V in states:
            # near, or a plain continuation beyond all low surfaces
            layers=[(True,min(3891000,X))]
            if X>3891000:layers.append((False,X))
            for near,x in layers:
                def put(s1,j1,dh,dx,new):
                    z=max(H+dh,2744000)
                    if z+(m-day)*4001<price:return
                    p=-(-(dx*1000)//60)+2
                    h1=max(x,min(x,3891000)+2000)+p
                    h1=max(h1,min(h1+6000,3891000))
                    table.add((s1,j1,z,h1,new))
                if s==1:
                    new=-(-V*1201//1000)
                    put(3,j or near,0,new,new)
                if s==0:put(1,j or near,0,0,V)
                if 1<=s<=2:put(2,j or near,4001,0,V)
                put(3 if s else 0,j or near,3000,max(326,V),max(326,V))
                if j or near:put(3 if s else 0,near,2000,V+49,V+49)
        rows.append(max([0]+[z[3]for z in table]))
        states=set()
        tallest={}
        for s,j,h1,a,w in sorted(table,reverse=True):
            if w>tallest.get((s,j,h1),-1):
                tallest[s,j,h1]=w
                states.add((s,j,h1,a,w))
    return rows
def lineC():
    need(all(qbase.atW(x,h,b)for b in (6,11)for x in range(3790,3847)for h in range(2757,2767)),'B seam')
    need(all(qbase.atW(x,h,b)for b in (6,11)for x in range(3890,4133)for h in range(2744,2798)),'east low gap')
    need(sorted([j['x'],j['y'],j['width'],j['height']]for j in qbase.case("12a","zipMover"))==
         [[3840,-2816,16,24],[4104,-2840,24,32]],'cars')
    need(not any(not qbase.atW(x,h,body)for x in range(3828,4095) for h in range(2760,2782)for body in (6,11)),'open apron')
    z=expandC(800,13,False,False);need(max(z)<4095000,'not fast')
    # From a true B in the expensive band. A live B performs at most
    # nine more full displacement updates. The last four steps are
    # priced after a fall to v<=170. Earlier resets earn more steps
    # but cannot give two new purchases inside this window.
    fast={}
    for t,(h,v)in DIAG.items():
        n=134-t;m=n-1
        need((h+5*3)<2782,'sixth')
        # at time 6 even starting at 3828, six displacements east at
        # 800 finish far to the east of the last available surface.
        need(3828+6*13>3890 and (v+4)*16667<20*10**6,'direct')
        # cap covers actions after the old direction has stopped.
        # old B has no pending mark; only one new multiplication through read 13.
        x=1000*max(3829,3828-(-16667*v//10**6))
        lines=[]
        for j in range(10):
            p=x+j*yb.dxY(v+4)
            # Extra west bonuses, even if not reached. All old
            # direction travel at h>=2760 stays outside the low board.
            a=max(p,3891000)
            k=m-j
            for i in range(1,k+1):
                z=yb.grossY(326+i*49)
                a+=yb.dxY(z)
            lines.append(a)
        need(max(lines)<4095000,'end of old direction')
        fast[t]=lines
    return fast
def checkHullC():
    results=[]
    for (t,k),offers in SHELVES.items():
        for h,v in offers:
            n=134-t
            earliest=(2782000-1000*h+4000)//4001
            need(n<=14 and earliest+10>=n and h*1000+n*4001<2840000,'no warm')
            values,passed,_=shortRun(v,k,h,n)
            need(not passed and witnessC(v,k,h,t)==values,'coupled price')
            # A low approach can walk past 4095; do NOT discard it
            # on that account. It still needs an eastern face for the
            # last grab trigger. Buy the remote static wall separately.
            lowPrice=2798000-4001
            east,_,_=shortRun(v,k,h,n,fee=lowPrice)
            need(max(east)<4127000 and witnessC(v,k,h,t,lowPrice)==east,'remote face')
            results.append([t,k,h,v,values,east])
    diag=lineC()
    low=expandC(503,17,False,False)
    need(max(low)<4095000 and 2744000+18*4001<2840000 and
         2744000+9*4001<2782000,'western')
    return dict(coupled=results,diag=diag,low=low)
if __name__=='__main__':
    print(checkHullC()['diag'])
    for line in sys.argv[1:]:
        if not segmentsC(line,ashC):break
~~~~~~

<a id="src-c12hull-py"></a>
## c12hull.py

[回到本节](README.md)

~~~~~~python
"""Support-function candidate for arrivals with ≤14 updates after a paid seam."""
from ticket import *
def shortRun(v,mark,h,n,up=3000,boot=2000,bonus=8,tax=2,edge=3890,lower=1,central=1,fee=2796000):
    # n updates to rider; m=n−1 updates to the pre-observation.
    m=n-1;mul=yb.grossY;dx=yb.dxY
    x0=max(3828,3827+(16667*v+999999)//10**6)
    z0=max(325,v+4)
    if mark:z0=mul(z0)
    # option = 0 (prior to buy), 1 (F0 paid, U or multiplier available),
    # 2 (free continuation of U), 3 (spent).
    A={(0,1,max(2744,h)*1000):[(1000*(x0+1),z0)]}
    wall=1000*(edge+1)
    xs=[];win=[];width=0
    for t in range(1,m+1):
        B={}
        def put(x,u,H,op,allowed):
            H=max(H,2744000)
            if H+4001*(m-t)<fee:return
            b=B.setdefault((op,allowed,H),[])
            if any(a>=x and v>=u for a,v in b):return
            b[:]=[(a,v)for a,v in b if a>x or v>u];b.append((x,u))
        for (op,j,H),states in A.items():
            for a,u in states:
                for x,near in ((a,False),(min(a,wall),True)):
                    if x<=wall and not near:continue
                    def shift(r):
                        d=max(x,min(x,wall)+1000*tax)+dx(r)
                        return max(d,min(wall,d+1000*(bonus-tax)))
                    if op==0:put(shift(0),u,H,1,j or near)
                    if op==1:
                        r=mul(u);put(shift(r),r,H,3,j or near)
                    if op in (1,2):put(shift(0),u,H+4001,2,j or near)
                    # normal, or cancel an existing main direction
                    nex=0 if not op else 3
                    r=max(326,u)
                    put(shift(r),r,H+up,nex,j or near)
                    if j or near:
                        r=max(326,u+49);put(shift(r),r,H+boot,nex,near)
        xs.append(max((x for l in B.values()for x,_ in l),default=0))
        if xs[-1]>=(4095000 if t<m else 4098000):win.append((t,xs[-1]))
        width=max(width,sum(map(len,B.values())))
        A=B
    return xs,win,width
def readBids(tag='spr6'):
    return [tuple(map(int,l.split()[1:]))for l in (CX/(tag+'.ccout')).read_text().splitlines() if l.startswith('Ray ')]
def summary(**kw):
    for t,index,mark,top,u,count in readBids():
        if index!=2:continue
        xs,win,z=shortRun(u,mark,top,134-t,**kw)
        print(t,mark,top,u,xs[-2:],z,'risk' if win else '-')
if __name__=='__main__':summary()
~~~~~~

<a id="src-c12limits-py"></a>
## c12limits.py

[回到本节](README.md)

~~~~~~python
"""Movement rate and squeeze-y invariants checked away from the search."""
from ticket import *
from contact import *
def rampChecks():
    f=yp.tw.fp
    dt=f(.0166667); j=f(300*dt)
    need(j>5 and f(160+j)>165,'do not silently treat +5 as exact')
    live={16:240.};trials=0;largest=0;interval=[]
    for day in range(1,133):
        nextStates={0:160.}
        for k,u in live.items():
            for sense in (1,-1):
                v=min(240.,max(160.,f(u+sense*j)))
                w=min(16,max(0,k+sense))
                need(0<=w<=16 and 60*v<=60*(160+w*5)+1,'cap drift')
                gap=round((v-(160+5*w))*65536);largest=max(largest,gap)
                need(gap<=day,'one ulp')
                nextStates[w]=max(nextStates.get(w,0.),v);trials+=1
        live=nextStates
        interval.append(max(round((v-160-5*k)*65536)for k,v in live.items()))
    need(largest>0,'single precision exposed')
    return dict(steps=trials,ulp=largest,history=interval)
def motesC():
    # Actual rectangular solids, not player-expanded columns.
    found=0
    for left,right,top,h,last in bounds:
        for t in range(last+1):
            for a in range((left+4+24)//8,(right-5+24)//8+1):
                for b in range((top+t+24)//8,(top+t+h-1+24)//8+1):
                    need(grid()[b][a]!='1','tile clash')
                    found+=1
    need(116-4>0 and 188-148>2*5 and (136-72-42)>=22,'isolated')
    left=[(x,y)for x in range(111,122)for y in range(12,246)
          if y+5>136 and y-7<72+85+11]
    need(min(y for _,y in left)-8>=111 and max(y for _,y in left)+8<=204 and
         min(x for x,_ in left)-6>=102 and max(x for x,_ in left)+6<=130,'pair band')
    return dict(tested=found,potential=len(left))
if __name__=='__main__':print(motesC(),rampChecks()['ulp'])
~~~~~~

<a id="src-c12low-py"></a>
## c12low.py

[回到本节](README.md)

~~~~~~python
"""Climber-trigger campaigns: charge and descent, including the
duration of the ascent prior to the first lever."""
from clockface import *
def gateLowC(plan,red=False):
    # b, grant, y, wait, tags, flags
    b,grant,y,wait,key,flags=map(int,plan.split('.'))
    need(28<=b<=48 and grant in (0,1,2,3),'date')
    n,m,s,g=sweepC('P.'+str(key)+'.vapor.69',False)
    k=b-28;c=chan.inject
    s=c(s,'    int l=day+28;',f'    int l=day+{b};')
    if k:
        s=c(s,'    if(day>=90){',f'    if(day>={90-k}){{')
        s=c(s,'4001*(106-day)','4001*('+str(106-k)+'-day)')
        s=c(s,'3+4*(90-day)<2752','3+4*('+str(90-k)+'-day)<2752')
        n-=k
    s=c(s,'for(int y=160;y<=170;++y)',f'for(int y={y};y<=170;++y)')
    if grant!=3:
        s=c(s,'a.grace=5;a.jump=11;a.high=14;a.half=11;', 'a.grace=0;a.jump=11;a.high=0;a.half=11;')
        s=c(s,'a.r=170*XS;a.l=HI;a.u=160*YS;a.d=240*YS;',f'a.r=170*XS;a.l=170*XS;a.u=160*YS;a.d={(150 if grant==0 else 205)*60};')
        s=c(s,'else for(int i=0;i<4;i++)a.wl[i]=HI;','else for(int i=0;i<4;i++)a.wl[i]=320*XS;')
    if grant==0:
        s=c(s,'a.either();a.mark=tag;a.charged=0;', 'a.either();a.mark=tag&0;a.charged=0;')
        s=c(s,'a.attack=a.extra=a.i2=18;','a.attack=0;a.extra=a.i2=18;')
    if grant>0:s=c(s,'a.charged=0;a.clk=12;a.refund=12;','a.charged=1;a.clk=12;a.refund=12;')
    if grant==2:s=c(s,'a.attack=a.extra=a.i2=18;', 'a.attack=0;a.extra=a.i2=18;')
    if wait<24:
        s=c(s,'for(int j=1;j<=24;++j)',f'for(int j=1;j<={wait};++j)')
        s=c(s,'    if(held&&(x!=116||y<137||y>170))return;', '''    if(held&&(x!=116||y<137||y>170))return;
    if(!held&&day==13&&x==116&&y>=137&&y<=(a.i1?165:170))return;''')
    if flags&1:
        s=c(s,'    return key;',r'''    if(x<=164&&y>=125)key|=K(a.kick>0)<<54;
    return key;''')
    if red:
        s=c(s,'''        drive();if(day==12){
            bool v=recordArcs;recordArcs=false;pauseRoll();recordArcs=v;
        }''','        drive();if(day==12)pauseRoll();')
        s=yp.td.guardT(s)
    return n,m,s,g
if __name__=='__main__':
    for u in sys.argv[1:]:drillC(u,gateLowC)
~~~~~~

<a id="src-c12real-py"></a>
## c12real.py

[回到本节](README.md)

~~~~~~python
"""Positive and negative input probes, unmodified start and original full paths."""
from records import *
def routeProbes():
    g=qbase.g
    movie=g.join(g.ROW)
    h=ROOT/'host_port'/'hawser'
    i,w=read(h/'control.json')['elevator18.head']
    seq=json.loads(yl.gzip.decompress((h/'roots.gz').read_bytes()))[i][3]
    p=g.join(seq,enter_after_last=True)
    pieces=lambda seq:['1'+(','+t if t else '')for t in g.sim.expand(seq)]
    a=pieces(w);lit=pieces(movie)
    need(len(g.sim.expand(p))==2863 and len(a)==88 and a[74:77]==['1,L,J','1,R,G,K','1,R,K'],'hotel')
    proof=read(qbase.QT/'z.json');stamp=proof['times']
    end=lambda t:stamp.index(t*170000)+1
    dates=range(2539,2549)
    tests=[movie]+[lit[:end(t)]for t in dates]+[p+a[:75-d]+['1,L,J']*d+['1,R,G,K','15,L']for d in range(1,10)]
    reqs=[dict(inputs=x,time=True,player=True,stop_on_room=False,track=['ZipMover'])for x in tests]
    full,*small=g.runs(reqs)
    need(full['frames']==proof['frames'] and full['times']==stamp and
        full['events'][-1][1:]==['cutscene','end_city']and full['times'][-1]==2887*170000,'reference')
    dateSamples=[full['frames'][end(t)-1]for t in (2484,2527,2543,2548,2619,2659,2794,2834)]
    fall=[];rate=160.
    single=yp.tw.fp;dv=single(300*single(.0166667))
    for j,t in enumerate(dates):
        r=small[j];z=r['frames'][-1]
        need(r['frames']==full['frames'][:end(t)]and r['times'][-1]==t*170000,'original prefix')
        u=r['player']['maxFall']
        if t>=2540:
            inc='D'in lit[end(t)-1].split(',')and full['frames'][end(t)-2][4]>=160
            rate=max(160,single(rate+dv*(1 if inc else -1)))
            need(z[4]==u and single(u)==rate and 0<=u-(160+5*(6-abs(2546-t)))<1/60,'maxFall')
        fall.append([t,z,u])
    need(fall[2][1][3]==0 and fall[4][1][3]==0 and fall[6][1][3]>181 and
        any(a[2]>(160+(a[0]-2540)*5)for a in fall if a[0]>2540),'retention')
    traces=[]
    for d,c in enumerate(small[len(dates):],1):
        prev,nextp=c['frames'][-17:-15]
        rail=c['tracked']['Celeste.ZipMover@12a#6']
        first=next((f for f,x,y in rail if y!=-2840),None)
        cap=2863+75-d
        origin=small[len(dates)]
        need(len(c['frames'])==cap+d+16 and c['times'][-16]==2732*170000 and c['frames'][:cap]==origin['frames'][:cap] and
            (c['frames']==origin['frames'] if d==1 else c['frames'][cap]!=origin['frames'][cap]),'same entry')
        need((nextp[5]=='Climb')==(d<=4)and round(nextp[1])==4100 and nextp[3]==0 and
             (first==nextp[0]+10 if d<=4 else first is None),'pre-observation')
        traces.append([d,prev,nextp,first,rail[-1]])
    return dict(roots=[sh(g.START),sh(h/'control.json'),sh(h/'roots.gz')],trajectory=sh(qbase.QT/'z.json'),
         evidence=dateSamples,fall=fall,passenger=traces,live=False)
def checkProbes(write=False):
    r=routeProbes();yl.keep(CC/'physical.json',r,write)
    return r
if __name__=='__main__':
    v=checkProbes('write' in sys.argv);print(v['passenger'][1],v['passenger'][6])
~~~~~~

<a id="src-c12register-py"></a>
## c12register.py

[回到本节](README.md)

~~~~~~python
"""Scalar re-execution of the low lever coverage."""
from chainC import *
from keelC import bellC
def lowNames():
    return {
        'L0':('M.48.64','observe0b',None),
        'L1':('M.48.205','observe1b','L0'),
        'L2':('M.48.253',None,'L1'),
        'LR':('R.22.64',None,None)
    }
def lowWatch(q):
    z,b,v=lowNames()[q]
    n,m,s,g=bellC(z)
    if b is None:
        s=chan.inject(s,'        terminal();\n        auto &u=bell','        auto &u=bell')
    return n,m,yl.redH(s),g,b,v
def observations():
    def results(q):return [[int(i)for i in l.split()[1:]]for l in (CC/(q+'.out')).read_text().splitlines()if l.startswith('Side ')]
    need(not results('LR'),'R through 48')
    offers=results('L2');need(min(l[0]for l in offers)==28 and max(l[0]for l in offers)==48,'lever')
    for u in offers:
        t,j,count,g,vy,d,v,l,rB,lB,cd,gr,hot,jump,strong,mark=u
        need(count>0 and 28<=t<=48 and rB==gr==strong==0 and j<4,'t%d'%t)
        if t<=36:
            need(g+(3 if j<2 else 0)<=(2760 if t<30 else 2770),'P and Q headroom')
            need(g<=2764 and d<=7504 and max(l,lB)<=1000 and hot==mark==jump==0 and not(j%2),'spent')
        if j%2:
            need(t>=38 and g<=2770 and hot==0,'charged')
        if t<=44:need(max(l,lB)<=1450 and d<=10801,'deposit')
    return offers
if __name__=='__main__':
    for q in sys.argv[2:]:
        enterC(q,sys.argv[1],recipe=lowWatch)
    print(len(observations()))
~~~~~~

<a id="src-c12sales-py"></a>
## c12sales.py

[回到本节](README.md)

~~~~~~python
from c12after import *
from c12register import *
def salesC():
    return {
      'branchP':('P.0.vapor_1',None,'ground2'),
      'branchT':('37.3.137.24.0.0_1',None,'ground2'),
      'branchQ':('Q.0.vapor_1',None,'ground2'),
    }
def seatC(name):
    plan,tag,last=salesC()[name]
    n,m,s,g=afterC(plan,True)
    if name=='branchP':
        s=chan.inject(s,'    if(!((unsigned(left)', '''    if(l==116&&height<=2732&&!a.mark&&q==R&&u<=503)lift=false;
    if(!((unsigned(left)''')
    return n,m,s,g,tag,last
if __name__=='__main__':
    for q in sys.argv[2:]:
        enterC(q,sys.argv[1],recipe=seatC)
~~~~~~

<a id="src-chainc-py"></a>
## chainC.py

[回到本节](README.md)

~~~~~~python
"""Additional read-only verification coupons for body 12."""
from records import *
from clockface import *
def creditC():
    return {
       'return':(dialDryC,'R1.112.0.0.3',None,None),
       'ground0':(sweepC,'W.0.plain.64','glen0b',None),
       'ground1':(sweepC,'W.0.hill.64','glen1b','ground0'),
       'ground2':(sweepC,'W.0.vapor.64','glen2b','ground1'),
    }
def clerkC(name):
    f,z,tag,last=creditC()[name]
    if f==sweepC:n,m,s,g=f(z,True)
    else:
        n,m,s,g=f(z)
        s=yl.redH(s)
    return n,m,s,g,tag,last
if __name__=='__main__':
    for q in sys.argv[2:]:
        enterC(q,sys.argv[1],recipe=clerkC)
~~~~~~

<a id="src-cleft-py"></a>
## cleft.py

[回到本节](README.md)

~~~~~~python
"""Shift the unknown seam down towards the last irreversible west-wall tooth."""
from pathlib import Path
import sys,inspect
from types import FunctionType
CD=Path(__file__).resolve().parent
sys.path.insert(0,str(CD.parent/'foundry6'))
from fbase import *
import or_deep as od, or_dates as ot, or_receipt as osr, or_bill as ob, or_pure as ou
import ty_ledger as yl, ty_bound as yb, ty_layers as yp, ty_trade as yt, ty_bill as ybill
import qbase
from fzero import zeroF
from fverify import safeW,tiltL
CX=CD/'trial';CX.mkdir(exist_ok=True)
CC=CD/'certs';CC.mkdir(exist_ok=True)
def priorC():
    need(sh(FD/'certificate.json')=='72ae7e50ede3c651f7e1101c6f94786fbc7c2d09cbf8bb9821f9990f97981a68','seal')
    return cert('foundry6')
def drillC(text,make):
    name,plan,*prior=text.split(':')
    n,m,s,g,*foot=make(plan)
    return od.trialsH(name,n,m,s,folder=CX,lens=name.endswith('b'),hist=name.endswith('h'),prior=CX/(prior[0]+'.bin')if prior else None,footprint=g,extra=foot[0]if foot else None,timeout=502)
if __name__=='__main__':
    print(priorC()['bill'])
    print([(w,k[1])for w,k in osr.CO.items()])
~~~~~~

<a id="src-cleft-bill-py"></a>
## cleft_bill.py

[回到本节](README.md)

~~~~~~python
"""Do not award the price of an interface until every competing word pays it."""
from cleft import *
def routeC(slot=112):
    ordinary=slot+15; paid=slot+23
    high=slot+96
    k=high-1
    need([k-slot,k-ordinary,k-paid]==[95,80,72],'same trace')
    direct=80+high
    redos=80+slot+26+75
    old=ob.doorsO()
    need(old==cert('oriel12')['loops'],'same words')
    rows=[]
    for word,cause,v in old['rows']:
        j=len(word)-1
        if v is None:
            need(cause=='not below','adjacency')
            rows.append([word,None,'not adjacent']);continue
        if j==4:
            if word[1]=='11:E':
                need(cause=='renewed','lower return')
                price=160+15+40+75
            elif word[1]=='12a':
                need(cause=='first east','repeat')
                price=160+slot+17
            else:
                need(word[1]=='12z'and cause=='shutter','cold term')
                price=160+82+53
        elif j==6:
            need(cause=='length','calendar six')
            if word[1]=='11:E':
                if word.count('12a')==1:price=240+15+37
                else:
                    need(word==['12','11:E','12','12a','12','12a','end'],'first east before retread')
                    price=240+15+40+17
            elif word[1]=='12a':price=240+slot
            else:
                need(word[1]=='12z','west')
                price=240+82
        else:price=v
        need(price>=v,'historical')
        rows.append([word,price,cause])
    actual=[x for _,x,_ in rows if x is not None]
    need(len(rows)==110 and len(actual)==90,'total')
    least=min(direct,redos,min(actual),9*37)
    return dict(doors=rows,minimum=min(actual),camera=80,reset=redos,ordinary=direct,
               thresholds=[slot,ordinary,paid],directConflict=[95,80,72],cost=least)
def marketC(slot=112):
    previous=priorC()
    t=previous['bill'];p=routeC(slot)
    delta=p['cost']-276
    need(previous['arms']==cert('oriel12')['arms'] and previous['official'][-2]==['12','end',276,350,74],'seam basis')
    arms=[[v+delta*int(i in (0,3))for i,v in enumerate(row)]for row in previous['arms']]
    mins=[min(row)for row in arms];lo,w=[t['first9']+p for p in mins]
    rows=[[a,b,x+delta*int(a=='12'),y,d-delta*int(a=='12')]for a,b,x,y,d in previous['official']]
    need([sum(i[j]for i in rows)for j in (2,3,4)]==[lo,2887,2887-lo],'account')
    film=read(ROOT/'fork1/race_resume/result.json')
    need(all(film[k] for k in ['valid','completed','recorded_from_start']) and [film[k]for k in
          ['map','side','slot','paid_game_ticks','native_ticks_100ns']]==['Celeste/1-ForsakenCity','A',14,2887,2887*170000],'native')
    cost=dict(t,lower=lo,west=w,after9=mins,ms=17*lo,westMs=17*w,gap=2887-lo)
    return dict(prior=t,arms=arms,bill=cost,official=rows,loops=p,
                gameAdvanced=False,recorded=sh(ROOT/'fork1/race_resume/result.json'))
if __name__=='__main__':print('price sensitivity only:',[(k,routeC(k)['cost']) for k in range(110,115)])
~~~~~~

<a id="src-cleft-coast-py"></a>
## cleft_coast.py

[回到本节](README.md)

~~~~~~python
"""Joint price filters; t-e continuous for the lift date, t-b neck, t0 early door."""
from stitch import *
def demandC(s,t=112,k=127,w=135,mask=7,spell=False):
    need(0<w<=135 and 0<k<=127 and 100<=t<=112,'budgets')
    a=','.join(map(str,yp.P0Y))
    h=','.join(map(str,cert("sieve")["upperRooms"]["sensor"][:15]))
    s=between(s,'    int needZ=', '    terminal();', f'''    int rise=max(0,(int(a.ay)+a.u+1)/Q);
    if(dash(q)&&q!=F&&a.u>=0&&a.d>=0)rise=max(rise,4);
    int height=2920-y+rise;
    constexpr int after[]={{{h}}};
    auto head=[&](int z){{
        if(z<2)return 0;
        if(z>14)return max(2744,height)*1000+4001*z;
        return max(2744,height)*1000+after[z];}};
    constexpr int required[]={{{a}}};
    int u=(max(int(a.r),int(a.wr[0]))+5)/6;
    bool left=l<{t};
    bool neck=head({k}-1-l)>=2797000;
    bool lift=u>=required[clamp({w}-1-l,0,25)]&&head({w}-1-l)>=2798000;
    if(!a.mark&&q!=S){{
        if({w}-1-l<=17&&u<=460)lift=false;
        if({w}-1-l<=14&&u<=750)lift=false;
    }}
    if(!(unsigned(left)+2u*unsigned(neck)+4u*unsigned(lift)&{mask}u))return;
'''.replace('!(unsigned(left)+2u*unsigned(neck)+4u*unsigned(lift)&','!((unsigned(left)+2u*unsigned(neck)+4u*unsigned(lift))&'))
    return s
def shakeC(plan):
    k,p,f,t,b,w,mask,*tail=plan.split('.')
    n,m,s,g=stitchC('.'.join([k,p,f]+tail))
    return n,m,demandC(s,*map(int,(t,b,w,mask))),g
if __name__=='__main__':
    for x in sys.argv[1:]:drillC(x,shakeC)
~~~~~~

<a id="src-cleft-dial-py"></a>
## cleft_dial.py

[回到本节](README.md)

~~~~~~python
"""Two credited movements: the first request from the seam, and the first possible 2744 reset."""
from cleft_judge import *
from fallrate import *
import functools
@functools.cache
def thresholdsC():
    rows=[]
    for j in range(21):
        if j<2:rows.append(5000);continue
        a,b=0,5000
        while b-a>=2:
            u=(a+b)//2
            if max(yb.tunnelY(u,j,1,False))<4095000:a=u
            else:b=u
        rows.append(b)
    return rows
def dialC(s,t=112,k=127,w=135,kind=3):
    s=demandC(s,t,k,w)
    c=chan.inject
    if kind&1:
        s=c(s,'        if(z>14)return max(2744,height)*1000+4001*z;\n        return max(2744,height)*1000+after[z];',r'''        if(z>15)return max(2744,height)*1000+4001*z;
        int fast=min(z-1,10);
        int neat=max(3170*z,1+4001*fast+3170*(z-1-fast));
        return max(2744000+after[z-1],height*1000+neat);''')
    if kind&2:
        rows=','.join(map(str,thresholdsC()))
        s=c(s,'    if(!a.mark&&q!=S){',f'''    if(!a.mark&&q!=S){{
        constexpr int fresh[]={{{rows}}};
        if({w}-1-l<=20&&u<fresh[clamp({w}-1-l,0,20)])lift=false;''')
    return s
def dialDryC(plan):
    a,p,flags,detail,kind=plan.split('.')
    n,m,s,g=stitchC('.'.join([a,p,flags]))
    return n,m,dialC(rampC(s,int(detail)),kind=int(kind)),g
def dialJudgeC(plan):
    law,b,w=plan.split('~') if '~'in plan else (plan,127,135)
    make=squallC if law[0]=='J'else highsC
    n,m,s,g=make(law)
    return n,m,dialC(s,k=int(b),w=int(w)),g
if __name__=='__main__':
    for u in sys.argv[1:]:
        if u.split(':')[1][0] in 'SR':drillC(u,dialDryC)
        elif not segmentsC(u,dialJudgeC):break
~~~~~~

<a id="src-cleft-first-py"></a>
## cleft_first.py

[回到本节](README.md)

~~~~~~python
"""Initial open pilot — no certificate attached. East split into horizontal, neck and lift demands."""
from dry import *
def firstC(plan):
    k,p,z,*args=plan.split('.');z=int(z);p=int(p)
    h=p+23;n,m,s=yp.hallY(k,h)
    b=(h-3)-n
    if k[0]in'ABJ':s=yt.boardY(s)
    s=between(s,'void early(int x,int y,int q,Sky a){','void census(','''void early(int x,int y,int q,Sky a){
    int l=day+DAY_BASE;
    int needZ=L0+15-l;
    int top=2921-y;
    bool risk=l<L0 || (needZ>=2 && max(2744,top)*1000+4001*(needZ+1)>=2797000);
    if(!risk){
        constexpr int required[]={EXP};
        int u=max(int(a.r),int(a.wr[0]));
        if(l>L0+6&&max(2744,top)*1000+4001*(L0+23-l)<2797000)return;
        if((u+5)/6<required[clamp(L0+22-l,0,25)])return;
    }
    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}
'''.replace('EXP',','.join(map(str,yp.P0Y))).replace('L0',str(p)).replace('DAY_BASE',str(b)))
    # caution: if true L+k==L0+14 with L≥L0, still need ℓ<=L0+12 by k>=2.
    c=chan.inject
    if z&1:s=zeroF(s,7)
    if z&2:s=safeW(tiltL(s))
    if z&4:
        s=c(s,'if(!cell.in[1]&&!a.ground)for','if(!cell.in[1]&&!grace)for')
        s=c(s,'            bool shortWall=active.i1&&rock(x-sign*3,y);','            if(grace&&(q==F||q==R))break;\n            bool shortWall=active.i1&&rock(x-sign*3,y);')
        s=c(s,'    return key;', '    key|=K(a.grace)<<57;\n    return key;')
    return n,int(args[0])if args else m,s,yp.t.geom12()
if __name__=='__main__':
    for u in sys.argv[1:]:
        drillC(u,firstC)
~~~~~~

<a id="src-cleft-judge-py"></a>
## cleft_judge.py

[回到本节](README.md)

~~~~~~python
from squall import *
from cleft_coast import *
def judgeC(plan):
    law,b,w=plan.split(':') if ':'in plan else (plan,127,135)
    make=squallC if law[0]=='J' else highsC
    n,m,s,g=make(law)
    s=demandC(s,k=int(b),w=int(w))
    s=between(s,'void terminal(){','void early(','''void census(int key,int x);
void terminal(){
    exits++;
    if(exits<=5)cerr<<"n "<<exits<<" @ "<<day<<" ";
}
''')
    c=chan.inject
    s=c(s,'    terminal();\n    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}','''    terminal();
    if(exits<=5) {cout<<"Bid "<<day<<" ";print(address(x,y,q,a,0),a);cout<<endl;}
    if(neck) census(5,1);
    if(lift) census(6,1);
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}''')
    s=chan.inject(s,'    if(x>=325&&g>=2712)census(5,x);','')
    s=chan.inject(s,'    if(x>=325&&a.charged)census(6,x);','')
    return n,m,s,g
if __name__=='__main__':
    for x in sys.argv[1:]:
        if not segmentsC(x,judgeC):break
~~~~~~

<a id="src-cleft-spool-py"></a>
## cleft_spool.py

[回到本节](README.md)

~~~~~~python
"""Exact carry tapes for a staged scalar verification. Each row is a
separate job, not a restart with a fresh (more generous) actor."""
from eastern import *
from c12cold import ashC
from larch import larchC
import struct,hashlib
from functools import lru_cache
def setsC():
    return [
        ('spr','25.23.7',larchC,[('1',23),('2',33),('3',42),('4',48),('5',54),('7',68)]),
        ('blue','B2.112.7',highsC,[('1',30),('2',40),('3',49),('5',63)]),
        ('wisp','J.112.3',squallC,[('1',33),('2',42),('3',46),('4',60)]),
    ]
@lru_cache(None)
def chapterC(plan,make):
    return make(plan)
def scanTapeC(key,lo,high,body,inlet,hist,consumed):
    n,m,s,grid=body
    t0=time.monotonic()
    snap=key+'.sky'; blob=key+'.ccout'; src=key+'.cpp'
    place=CC/src; yl.depositH(place,s.encode(),hist=='save')
    target=CC/(key+'.entry.json');d=CC/blob
    if hist=='save':yl.depositH(d,(CX/blob).read_bytes(),True)
    text=d.read_bytes().decode()
    nums=text.splitlines();tag=nums.pop().split()
    need(len(tag)==10 and tag[::2]==['Cleared','red','tainted','support','terminal']and
        int(tag[1])>0 and tag[3::2]==['0']*4,'flagged '+key)
    steps=[list(map(int,y.split()))for y in nums]
    need([a[0]for a in steps]==list(range(lo,high+1)) and all(len(a)==20 for a in steps)
        and all(a[4]==b[1]for a,b in zip(steps,steps[1:])),'sequence'+key)
    start=steps[0][1];last=steps[-1][4]
    old=CX/(inlet+'.sky')if inlet else '-'
    def book(p,day,expect):
        with p.open('rb')as f:
            need(struct.unpack('<II',f.read(8))==(day,expect),'trace head '+key)
            need(p.stat().st_size==8+64*expect,'width '+key)
        return sh(p)
    origin=None
    if inlet:
        need(lo==1+consumed["right"]and start==consumed['last'],'capsule')
        origin=consumed['outgoing']
        need(read(CC/(inlet+'.entry.json'))==consumed,'metadata')
        if old.exists()or hist!='read':need(book(old,lo-1,start)==origin,'replay source')
    else: need(lo==1 and not consumed,'origin')
    output=None
    if high<n:
        movie=CX/snap
        output=book(movie,high,last)if movie.exists()or hist=='save' else read(target)['outgoing']
        need(len(output)==64,'digest')
    if hist=='test':
        with tempfile.TemporaryDirectory(dir=CX)as temp:
            path=Path(temp);f=path/'g';f.write_bytes(grid.encode())
            try:
                exe=chan.hall.compile(path,s)
                a=wsl(exe,f,str(n),str(m),'0','-','-',str(lo),str(high),old,path/'out',timeout=543)
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
                log=CX/f'check-{key}-{time.time_ns()}.log'
                log.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
                print(log.name);raise
            need(a==text,'mismatch '+key)
            if output:
                need(book(path/'out',high,last)==output,'join hash')
                if not movie.exists():(path/'out').rename(movie)
    first=next((a[0]for a in steps if a[15]),None)
    charge=dict(left=lo,right=high,blocks=n,code=sh(place),grid=yl.digestH(grid.encode()),bill=sh(d),mode=m,
            first=start,last=last,fromKey=inlet,incoming=origin,outgoing=output,open=first,
            peak=max(max(a[1:5])for a in steps),hits=int(tag[1]))
    yl.keep(target,charge,hist=='save')
    if hist!='read':print(key,charge['peak'],charge['hits'],round(time.monotonic()-t0,2),flush=True)
    return charge
def tapesC(act='read',which=()):
    out={}
    for stem,plan,make,parts in setsC():
        need(parts,'parts')
        if which and not any(w.startswith(stem)for w in which):continue
        lo=1;old=prev=None
        n,m,s,b=chapterC(plan,make)
        for tag,hi in parts:
            key=stem+tag
            if which and key not in which:
                if hi>max(h for t,h in parts if stem+t in which):break
                prev=read(CC/(key+'.entry.json'))
            else:
                body=chapterC('A2.112.7',ashC) if hi==n and stem=='spr' else chapterC(plan,eastC if hi==n else make)
                need(body[:2]==(n,m) and body[3]==b,'same stage')
                prev=scanTapeC(key,lo,hi,body,old,act,prev)
                out[key]=prev
            old=key;lo=hi+1
        if not which:need(lo==n+1 and prev['outgoing']==None,'full window')
    if which:need(set(out)==set(which),'stage list')
    return out
if __name__=='__main__':tapesC(sys.argv[1],sys.argv[2:])
~~~~~~

<a id="src-clockface-py"></a>
## clockface.py

[回到本节](README.md)

~~~~~~python
from eastern import *
from functools import cache
def sweepC(plan,red=False):
    k,p,tag,*more=plan.split('.')
    p=int(p);need(k in ('P','Q','T','W'),'left water')
    q='P'if k=='W'else k
    n,m,s,g=awakeC(q+'.112.3')
    s=dialC(s)
    c=chan.inject
    if red:
        s=c(s,'''        drive();if(day==12){
            bool v=recordArcs;recordArcs=false;pauseRoll();recordArcs=v;
        }''','        drive();if(day==12)pauseRoll();')
    if k=='W':
        s=c(s,'for(int y=160;y<=170;++y)','for(int y=137;y<=170;++y)')
        s=c(s,'a.charged=0;a.clk=12;a.refund=12;', 'a.charged=1;a.clk=12;a.refund=12;')
    if tag!='vapor':
        tmp=yp.td.colorT('    if(day<=6)key|=K(inlet)<<63;','vapor')
        dst=yp.td.colorT('    if(day<=6)key|=K(inlet)<<63;',tag)
        s=c(s,tmp,dst)
    if more:m=int(more[0])
    s=sunsetC(s,132-n,112)
    if p&1:
        s=c(s,'    return key;',r'''    if(x>=96){
        key|=K(a.wr[0]>0)<<53;
        key|=K(a.leg+2*a.i1)<<50;
        key|=K(a.d>=0)<<47;
    }
    return key;''')
    if p&2:
        s=c(s,'    return key;',r'''    if(x>=80&&x<164){
        key|=K(clamp((int(max(a.r,a.wr[0]))-1050)/242,0,14))<<56;
        key|=K(a.d>=0)<<48;
    }
    return key;''')
    if p&4:
        s=c(s,'    return key;',r'''    if(x>=128&&x<315&&y>=142){
        key|=K(min(16,(max(0,int(a.d))+899)/900))<<41;
        key|=K(bool(a.jump))<<37;
    }
    return key;''')
    if red:s=yp.td.guardT(s)
    return n,m,s,g
if __name__=='__main__':
    for k in sys.argv[1:]:drillC(k,sweepC)
~~~~~~

<a id="src-contact-py"></a>
## contact.py

[回到本节](README.md)

~~~~~~python
"""Map and interval obligations specific to the folded high-rock histories."""
from flank import *
import struct
def stockC():
    def rows(k):
        a=(CC/(k+'.out')).read_text().splitlines()
        return [[int(j)for j in w.split()[1:]] for w in a if w.startswith('Watch ')]
    need(not rows('Rfirst'),'spawn')
    cases=rows('A2');flags=[]
    for q in range(8):
        r=[a for a in cases if a[1]==q]
        need(r and all(len(v)==8 and v[2]>0 and v[0]<=80 for v in r),'shape')
        p=min(v[0] for v in r)
        flags.append([p,q,len(r),sum(v[2]for v in r),*[max(v[i]for v in r)for i in range(3,7)]])
        for t,i,count,borrow,d,v,g,y in r:
            need(g==0 and t>=(64 if q<4 else 71)+(3 if q%2 else 0),'class')
            need(y<=(82 if i<4 else 114),'high side')
            if q<2:
                need(t>=66+3*(i%2),'normal vs C')
                if t<=69:need(d+901<=130*60 and max(borrow,v,130*6)+240<=300*6,'spr distinct')
            if q%4<2:
                need(d+901<=205*60 and max(borrow,v,130*6)+240<=400*6,'upper charge')
            else:need(borrow==v==0 and d<=80*60+2,'climb')
    # At the two normal pre-observations there is no floor.
    floors=[]
    for x,t in ((116,170),(148,82),(220,114)):
        for y in range(137 if x==116 else 12,t+1):
            for h in (6,11):
                if active(x,y,h,(0,0,0)):continue
                need(not active(x,y+1,h,(0,0,0))and not lip(x,y),'no fresh floor')
                floors.append((x,y,h))
    return dict(rows=cases,transfers=flags,floorChecks=len(floors))
def clockC():
    # independent conversion to single precision at both products.
    def single(x):return struct.unpack('f',struct.pack('f',x))[0]
    dt=single(.0166667);need(dt!=single(1/60) and dt==4473933/268435456,'engine delta')
    f=v=t=0;rise=[0]*13
    for j in range(13,56):
        v=min(160,single(v+single(500*dt)))
        f=single(f+single(v*dt));n=round(f);f=single(f-n)
        need(0<=n<=3,'step')
        t+=n;rise.append(t)
    need(rise==yp.tw.shift_table(55,0)and rise[118-64-1]==85 and rise[118-69-1]==72,'room clock')
    need(rise[:50]==yp.tw.machineT()['clock'],'compatibility')
    # Spatial isolation of late pair queries in the upright frame.
    audit=0;behind=0
    for d in range(54):
        for i in range(1,3):
            left,right,y,h,hi=bounds[i]
            new=y+h+min(hi,rise[d]);old=y+h+min(hi,rise[max(0,d-1)])
            for x in range(left+1,right):
                if tile(x,new+11,11):behind+=1
                for height in (6,11):
                    for head in range(old,new):
                        if tile(x,head+height,height):continue
                        for pushed in range(head+1,new+1):
                            need(not tile(x,pushed+height,height),'solid stop')
                            audit+=1
    need(behind>0 and audit>0,'static overhang and open column')
    return dict(days=rise,lanes=audit,blockedOrigins=behind)
def squashC():
    # Toe x and Y before launch. Body placements must be free of the pusher
    # as well as of world solids; all other stones have bottom <=176.
    f=232;spot=0;escaped=set();fatal=0
    for x in range(93,116):
        for h in (6,11):
            need(not tile(x,f,h) and tile(x,f+1,h),'flat floor')
            for dist in range(64,73):
                for dy in range(1,4):
                    to=160+dist+h
                    if to-dy>f or to<=f:continue
                    for canDuck in ([True,False] if h==11 else [False]):
                        hh=6 if canDuck else h
                        def free(z,p):return not active(z,p,hh,(dist,-1,-1))
                        spot+=1
                        end=None
                        if canDuck:
                            if free(x,f):end=(x,f)
                            elif free(x,to):end=(x,to)
                        if not end:
                            end=next(((x+i*d,y+j*s)for y in (f,to)for i in range(4)for j in range(6)
                                      for d in (1,-1)for s in (1,-1)if (i or j)and free(x+i*d,y+j*s)),None)
                        if not end:fatal+=1;continue
                        need(92<=end[0]<=116 and end[1]==232,'squeeze outcome')
                        escaped.add(end[0])
    # Existing 140 #6 board tests extended to every translation.
    old=yb.jamCheckY();other=0
    for d in range(43,86):
        for h in (6,11):
            need(2848-d-h+3<2808,'past the plate');other+=1
    # At X=116 the hitbox overlaps neither of the adjacent solids.
    need(not set(range(93,116))&set(range(117,148)),'single push')
    need(spot>0 and fatal and len(escaped)==25,'complete')
    return dict(count=spot,fatal=fatal,positions=sorted(escaped),board=len(old),later=other)
def verifyMapC():
    n=0
    for x in range(12,421):
        for y in range(12,241):
            for h in (6,11):
                need(qbase.atW(x+3400,2920-y,h)!=tile(x,y,h),'tiles');n+=1
    moving=qbase.case("12","fallingBlock")
    need(sorted((v['x']-3404,v['x']-3396+v['width'],v['y']+2920,v['height'])for v in moving)==[r[:4]for r in bounds],'slabs')
    need(sorted((a['x']-3403,a['x']-3397+a['width'],a['y']+2920)for a in qbase.case("12","jumpThru"))==list(boards),'plates')
    ok,blocked,nil,skip=flankC();need(ok and not blocked and not nil and not skip,'lip')
    return dict(body=n,drop=ok,blocked=blocked,clock=clockC(),squeeze=squashC(),triggers=stockC())
if __name__=='__main__':
    out=verifyMapC();print(out['squeeze'],out['triggers']['transfers'][:3])
~~~~~~

<a id="src-dry-py"></a>
## dry.py

[回到本节](README.md)

~~~~~~python
from cleft import *
import re
def dryC(plan):
    k,h,z,*args=plan.split('.');h=int(h);z=int(z)
    n,m,s=yp.hallY(k,h+3)
    if k[0]in'ABJ':s=yt.boardY(s)
    s=between(s,'void early(int x,int y,int q,Sky a){','void census(','''void early(int x,int y,int q,Sky a){
    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}
''')
    s=re.sub(r'    if\(day<\d+&&\(x<231.*?return;\n','',s)
    s=between(s,'    if(day>='+str(n-14)+'){','    int n=stopAt-day;')
    c=chan.inject
    if z&1:s=zeroF(s,7)
    if z&2:s=safeW(tiltL(s))
    if z&4:
        s=c(s,'if(!cell.in[1]&&!a.ground)for','if(!cell.in[1]&&!grace)for')
        s=c(s,'            bool shortWall=active.i1&&rock(x-sign*3,y);','            if(grace&&(q==F||q==R))break;\n            bool shortWall=active.i1&&rock(x-sign*3,y);')
        s=c(s,'    return key;', '    key|=K(a.grace)<<57;\n    return key;')
    return n,int(args[0])if args else m,s,yp.t.geom12()
if __name__=='__main__':
    for u in sys.argv[1:]:
        drillC(u,dryC)
~~~~~~

<a id="src-eastern-py"></a>
## eastern.py

[回到本节](README.md)

~~~~~~python
"""Buyer invoice for short cold contacts. A candidate posture next to the
vertical mover is not the prior observation that decides whether to board."""
from listings import *
def shortC(s,law=3):
    may=''
    if law&1:may+='''    if(l==121&&height<=2781&&u<=530)neck=false;
'''
    if law&2:may+='''    if(!a.mark&&q!=S&&height<=2764&&(
       (l==121&&u<=966)||(l==122&&u<=990)||(l==123&&u<=1110)))lift=false;
'''
    return chan.inject(s,'    if(!((unsigned(left)',may+'    if(!((unsigned(left)')
def eastC(plan):
    n,m,s,g=dialJudgeC(plan)
    return n,m,shortC(s),g
def frozenC():
    # independently replay yb.tunnelY with all motor shifts and velocities
    # identically 0 and the original 49,326,1.201.
    f=yb.tunnelY
    book={k:[0]*31 for k in ('speed','high','low')}
    return FunctionType(f.__code__,dict(f.__globals__,calY=lambda:book))
def coldCensus():
    receipts=[];f=frozenC()
    for l,u in ((121,966),(122,990),(123,1110)):
        n=134-l
        xs=f(u,n-1,1,False)
        assert max(xs[:-1])<4095000 and xs[-1]<4098000
        receipts.append([l,u,n,xs])
    return receipts
if __name__=='__main__':
    print([v[:3]+[v[3][-1]]for v in coldCensus()])
    for k in sys.argv[1:]:
        if not segmentsC(k,eastC):break
~~~~~~

<a id="src-fallrate-py"></a>
## fallrate.py

[回到本节](README.md)

~~~~~~python
"""The downward cap is itself a resource. Reuse a spare *static* kick field."""
from cleft_coast import *
def rampC(s,detail=0):
    c=chan.inject
    need('inline bool bouncing(int,int){return false;}' in s and 'constexpr char entryType=' in s,'no spring')
    s=c(s,'jump=half=high=0;kick&=128;', 'jump=half=high=0;')
    s=c(s,'if(high)high--;if(kick&127)kick--;','if(high)high--;')
    s=between(s,'    if(p.jump||p.high||p.half||','    prepare(x,y,N,b);\n}',r'''    if(p.jump||p.high||p.half){
        for(int n:{105*YS,160*YS,3150}){
            int count=n==105*YS?p.jump:n==160*YS?p.high:p.half;
            if(!count)continue;
            Sky c=b;c.u=max(int(b.u),n);c.d=min(int(b.d),-n);
            (n==105*YS?c.jump:n==160*YS?c.high:c.half)=count-1;
            prepare(x,y,N,c);
        }
    }
''')
    s=c(s,'b.d=min(240*YS,int(p.d)+901);',r'''b.d=min({240*YS,int(p.d)+901,
            max((160+5*int(p.kick))*YS+1,int(p.d)-899)});''')
    s=c(s,'    if(a.d>=0&&a.leg){','''    a.kick=(a.d>=160*YS)?min(16,int(a.kick)+1):max(0,int(a.kick)-1);
    if(a.d>=0&&a.leg){''')
    # Grounded grip or dash updates bypass this count; returning to N from
    # those modes first resets to 160.
    s=c(s,'    w.ageJump();w.either();','    w.ageJump();w.either();w.kick=0;')
    s=c(s,'w.tall();w.ageJump();w.zap();w.refund=w.hop=0;','w.tall();w.ageJump();w.zap();w.refund=w.hop=w.kick=0;')
    s=c(s,'Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();','Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();a.kick=16;')
    if detail&1:s=c(s,'    return key;',r'''    if(x>=144&&x<=268&&y>=136&&a.kick>0)key|=K(1)<<62;
    return key;''')
    if detail&2:s=c(s,'    return key;',r'''    if(x>=155&&x<=260&&y>=144&&a.wr[0]){
        key&=~(K(15)<<38);
        key|=K(!!a.wr[1]+2*!!a.wr[2]+4*!!a.wr[3])<<38;
    }
    return key;''')
    return s
def plainC(plan):
    r,k=plan.rsplit('.',1)
    n,m,s,g=shakeC(r)
    return n,m,rampC(s,int(k)),g
if __name__=='__main__':
    for x in sys.argv[1:]:drillC(x,plainC)
~~~~~~

<a id="src-firn-py"></a>
## firn.py

[回到本节](README.md)

~~~~~~python
"""Last active supplier checks for the upstairs."""
from cleft import *
def firnC(plan):
    tag,l,h,t,*more=plan.split('.')
    x=int(more[0])if more else 0;f=int(more[1])if len(more)>1 else 0
    n,m,s,g,z=osr.narrowO(f'{tag}.{l}.{h}.{t}.{x}.0.{f}')
    if f&4:s=zeroF(s,7)
    if f&8:s=safeW(tiltL(s))
    return n,m,s,g,z
def coldC(plan):
    k,n,*more=plan.split('.')
    f,y=osr.CO[k];z=y.split('.')
    z[2 if k!='permit' else 0]=n
    if more:z[3 if k!='permit' else 1]=more[0]
    n,m,s,b,g=f('.'.join(z));i=int(more[1])if len(more)>1 else 0
    if i&4:s=zeroF(s,7)
    if i&8:s=safeW(tiltL(s))
    return n,m,s,b,g
if __name__=='__main__':
    for u in sys.argv[1:]:drillC(u,firnC if len(u.split(':')[1].split('.')[0])==1 else coldC)
~~~~~~

<a id="src-flank-py"></a>
## flank.py

[回到本节](README.md)

~~~~~~python
"""Landing audit independent of the precomputed fast map."""
from cleft import *
from functools import cache
from itertools import product
bounds=((92,116,136,24,72),(116,148,32,40,85),(188,220,72,32,72))
boards=((29,59,224),(109,123,112),(325,347,208))
def lip(x,y):
    return any(a<=x<=b and f==y for a,b,f in boards)
@cache
def grid():
    return yp.t.geom12().splitlines()[13:]
@cache
def tile(x,y,h):
    return any(grid()[j][(x+20)//8:(x+27)//8+1].count('1') for j in range((y-h+24)//8,(y+23)//8+1))
def active(x,y,h,s):
    return tile(x,y,h) or any(d>=0 and l<x<r and t+d<y<t+d+a+h for (l,r,t,a,_),d in zip(bounds,s))
def lanes(x,y,h):
    areas=[]
    for l,r,t,a,L in bounds:
        areas.append((-1,)+tuple(k for k in range(max(0,y-t-h-a+1),min(L,y-t)+1)) if l-4<x<r+4 else (-1,))
    return product(*areas)
def flankC():
    cases=blocked=0;faults=[];skips=[]
    for h in (6,11):
        candidates=set()
        for x in range(12,421):
            for y in range(12,241):
                if not tile(x,y,h) and (tile(x,y+1,h) or lip(x,y)):
                    if any(not tile(x+s,y+1,h)and not lip(x+s,y)for s in (-4,-3,-2,-1,1,2,3,4)):
                        candidates.add((x,y))
        for l,r,t,a,d in bounds:
            for z in range(d+1):
                for x in (*range(l+1,l+5),*range(r-4,r)):
                    if not tile(x,t+z,h):candidates.add((x,t+z))
        for x,y in sorted(candidates):
            for k in lanes(x,y,h):
                if active(x,y,h,k)or not(active(x,y+1,h,k)or lip(x,y)):continue
                for s in (-1,1):
                    j=next((j for j in range(1,5)if not active(x+s*j,y+1,h,k)and not lip(x+s*j,y)),None)
                    if j is None:continue
                    cases+=1
                    a=next(i for i in range(1,j+1)if not active(x+s*i,y+1,6,k)and not lip(x+s*i,y))
                    b=next((i for i in range(1,j+1)if active(x+s*i,y,h,k)),j+1)-1
                    if b<j:
                        blocked+=1
                        if b==0:faults.append([x,y,h,*k,s,j])
                    if b>a:skips.append([x,y,h,*k,s,j,a,b])
    return cases,blocked,faults,skips
if __name__=='__main__':
    a,b,f,s=flankC();print(a,b,len(f),len(s),f[:5],s[:5])
~~~~~~

<a id="src-gates-lean"></a>
## Gates.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 48000000
set_option maxRecDepth 16000
namespace Cleft

/- A proof receiver need not solve suffix equality.
A set of marked observations transmitted at each time is guaranteed to contain
the projected states of real successes if every omission propagates a debt.
The letter P is the assignment of a predecessor to a time-indexed projection. -/
theorem requiredProjection {S : Type} {P : S → Prop} {r : S → Prop}
    {moves : Nat → S} {fin : Nat}
    (absent : ∀ i, i < fin → ¬P (moves i) → r (moves (i+1)))
    (step : ∀ i, i < fin → r (moves i) → r (moves (i+1)))
    (settled : ¬r (moves fin)) :
    ∀ i, i < fin → P (moves i) := by
  intro i hi
  apply Classical.byContradiction
  intro gone
  have spread : ∀ j, i < j → j ≤ fin → r (moves j) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro l u
      by_cases w : j=i
      · subst j
        exact absent i hi gone
      · exact step j (by omega) (ih (by omega) (by omega))
  exact settled (spread fin hi (Nat.le_refl _))

/- The body may be an early passenger or may continue on the inert board.
A conceivable observation is not an obligatory activation. -/
theorem publish {S : Type} {seen boarded valid paid : S → Prop}
    (notice : ∀ s, boarded s → seen s)
    (take : ∀ s, seen s → paid s)
    (leave : ∀ s, ¬boarded s → valid s) (s : S) :
    (boarded s ∧ paid s) ∨ (¬boarded s ∧ valid s) := by
  by_cases h : boarded s
  · exact Or.inl ⟨h,take s (notice s h)⟩
  · exact Or.inr ⟨h,leave s h⟩

-- Unit 2^(-16); one unit of error per Normal update.
def U (k t : Nat) := 10485760 + 327680*k + t
theorem press (f f' k t : Nat) (h : f ≤ U k t)
    (dv : f' ≤ f+327681) (cap : f' ≤ 15728640) :
    f' ≤ U (min 16 (k+1)) (t+1) := by
  unfold U at *
  omega
theorem release (f f' k t : Nat) (h : f ≤ U k t)
    (dv : f' ≤ 10485760 ∨ f' + 327679 ≤ f) : f' ≤ U (k-1) (t+1) := by
  unfold U at *
  omega
theorem allowance (f k t : Nat) (h : f ≤ U k t) (time : t ≤ 132) :
    60*f ≤ 65536*(60*(160+5*k)+1) := by
  unfold U at *
  omega
theorem fifth (t : Nat) (p : t ≤ 5) :
    160 + t*5 ≤ 185 ∧ 160+t*5<240 := by omega

-- Last eastward passage: the measurements refer to one trajectory.
theorem crossing (d l : Nat) (one : d ≤ l) (finish : l ≤ 111) :
    d ≤ 118 := by omega
theorem neckDate (d l k : Nat) (start : d+15 ≤ l+k) (limit : l+k ≤ 126) :
    d ≤ 111 := by omega
theorem motorDate (d l a : Nat) (start : d+16 ≤ l+a) (limit : l+a ≤ 134) :
    d ≤ 118 := by omega
theorem lag (h n : Nat) (near : 2782000 ≤ 2764000 + n*4001)
    (first : n+10 ≤ h) : 15 ≤ h := by omega
theorem lateBase :
    2731000+16*4001 < 2798000 ∧
    2737000+15*4001 < 2798000 ∧
    2744000+52690 < 2797000 := by decide

-- With a late cold up-request at least one of the five reads would be
-- neither a request nor an up-read. Without a request all five are slow.
theorem seam (i j : Nat) (cut : i+j=4) (move : 1 ≤ i) :
    2781000+1+3170*i+4001*j < 2797000 ∧
    2781000+5*3170 < 2797000 := by omega
theorem gap (x : Nat) (cap : 1000*x ≤ 4096292) : x < 4098 := by omega
theorem buyFrom (n : Nat)
    (x : Nat → Nat)
    (pre : ∀ i, i+1<n → 1000*x i < 4095000)
    (last : 1000*x (n-1) ≤ 4096292)
    (rider : (∃ i, i+1<n ∧ 4095≤x i) ∨ 4098 ≤ x (n-1)) : False := by
  rcases rider with ⟨i,hi,tx⟩ | tail
  · have := pre i hi
    omega
  · have := gap _ last
    omega

-- Oriel describes a joint rejection window, not three independent prices.
theorem joint (l k a r : Nat) (has : Prop)
    (door : 112 ≤ l) (neck : 127 ≤ l+k) (step : has → 135 ≤ l+a)
    (upper : r ≤ 95 → r ≤ k+80 → (has → r ≤ a+72) → False) :
    208 ≤ l+r := by
  apply Classical.byContradiction
  intro denied
  exact upper (by omega) (by omega) (fun h => by have := step h; omega)
theorem alternate :
    288 ≤ 80+112+26+75 ∧ 288 ≤ 160+15+40+75 ∧
    288 ≤ 160+112+17 ∧ 288 ≤ 160+82+53 ∧
    288 ≤ 240+15+37 ∧ 288 ≤ 240+15+40+17 ∧ 288 ≤ 7*37+37 := by decide

theorem preFalling (g d : Nat) (h : g ≤ 2768) (time : d ≤ 14) :
    1000*g + 4001*d < 2840000 := by omega
theorem lowLeft : 2744000 + 4001*13 < 2798000 := by decide
theorem shoulder (n i : Nat) (cap : n ≤ 13) (next : 2 ≤ i)
    (delay : i + 12 ≤ n) : False := by omega
theorem spikeFloor {floor shifted : Prop} (hit : floor → ¬shifted)
    (motion : shifted) : ¬floor := by
  intro h
  exact hit h motion
theorem tiers (d : Nat) (earliest : 28 ≤ d) :
    (28 ≤ d ∧ d ≤ 29) ∨ (30 ≤ d ∧ d ≤ 36) ∨ 37 ≤ d := by omega
theorem coldFly (h : Nat) (base : 2760 ≤ h) (v : Nat) (fast : 800 ≤ v) :
    3890 < 3828+5*13 ∧ 78000000 < 6*16666*v ∧ 2760 ≤ h := by omega

theorem remote (x y p : Nat)
    (last : 2798000 ≤ y + 4001)
    (floor : y ≤ p) (weak : 2793999 ≤ p → 1000*x ≤ 4115759) :
    2793999 ≤ p ∧ x < 4127 := by omega
theorem staticLane (g : Nat) (h : g ≤ 2795) :
    g+2+11 ≤ 2808 ∧ g+11 < 2808 := by omega
theorem ceilingBand (l n h : Nat) (equation : l+n=134)
    (early : (120 ≤ l ∧ h ≤ 2764) ∨ (122 ≤ l ∧ h ≤ 2768))
    (touch : Nat) (op : 2782000 ≤ 1000*h+4001*touch) :
    n < touch+10 ∧ 1000*h+4001*n < 2840000 := by omega
theorem supplyDate (d : Nat) (cin : 64 ≤ d) :
    (64 ≤ d ∧ d ≤ 69) ∨ (70 ≤ d ∧ d ≤ 80) ∨ 81 ≤ d := by omega
theorem buyer (a b c d : Nat)
    (first : 1651 ≤ a)
    (word : (606 ≤ b ∧ 288 ≤ c) ∨ 939 ≤ b+c ∨ 1044 ≤ b+c ∨
            (791 ≤ b ∧ 288 ≤ c) ∨ 1050 ≤ b+c ∨ 1229 ≤ b+c ∨ 1032 ≤ b+c)
    (act : a+b+c ≤ d) : 2545 ≤ d := by omega
theorem viaWest (a b c : Nat)
    (arrival : 1651 ≤ a)
    (cover : 962 ≤ b ∨ 1007 ≤ b ∨ 1112 ≤ b ∨ 1015 ≤ b ∨ 986 ≤ b ∨ 1165 ≤ b ∨ 968 ≤ b)
    (result : a+b ≤ c) : 2613 ≤ c := by omega
theorem native : 2545*17=43265 ∧ 2613*17=44421 ∧ 2887-2545=342 ∧ 2887*17=49079 := by decide
~~~~~~

<a id="src-highrun-py"></a>
## highrun.py

[回到本节](README.md)

~~~~~~python
"""Stagewise upper-rock pilot. Allow a new unpriced inlet after the observed front."""
from lamina import *
def extraC(s):
    c=chan.inject
    s=c(s,'void bank(int x,int y,int q,Sky b){','''Tank phase56;
void bank(int x,int y,int q,Sky b){''')
    s=c(s,'        choice(x,h,5,0,b,[&](Sky w){paid(x,h,q,w,j&&floor,j);});','''        K z=address(x,h,q,b,3);
        if(j>0)z|=K(floor?2:1)<<17+4+8+1+8;
        phase56.put(z,b,parent);'''.replace('<<17+4+8+1+8','<<38'))
    s=c(s,'    masks();','    masks();phase56.wipe();')
    idx=s.index('    for(size_t i=firstTab.z.size();')
    return s[:idx]+'''    for(auto &v:phase56.z){
        K k=v.id;int x=X(k),y=Y(k),q=phase(k),t=k>>38&3;
        inlet=k>>63;parent=v.prev;
        choice(x,y,5,0,v.a,[&](Sky b){paid(x,y,q,b,t==2,t>0);});
    }
'''+s[idx:]
def purchaseC(s,kind,price,shift):
    c=chan.inject
    A=(kind=='A')
    start=64 if A else 69
    # 0 at t0: spent; t1 admits retained; t2 admits all ceiling controls
    s=c(s,'void launch(){\n    blank=false;','''void supply(int slot){
    chart=233;
    blank=false;''')
    old='''        src->put(address(x,y,q,a,0),a,0);
    }
}
#ifndef PROFILE'''
    s=c(s,old,r'''        if(slot==0)a.charged=0;
        if(slot<2){
            a.grace=0;
            a.d=min<int>(int(a.d),205*YS);
            for(int i=0;i<4;i++)a.wl[i]=min<int>(int(a.wl[i]),400*XS);
        }
        if(slot<0)src->put(address(x,y,q,a,0),a,0);
        else{inlet=0;parent=0;bank(x,y,q,a);}
    }
}
void launch(){blank=false;}
#ifndef PROFILE''')
    s=c(s,'void drive(){','void supply(int slot);\nvoid drive(){')
    i=s.index('    for(size_t i=firstTab.z.size();')
    t=(1 if A else 3) if shift else 1
    late=(4 if A else 6) if shift else 1
    return s[:i]+f'''    if(day=={t})supply(0);
    if(day=={late})supply(1);
    if(day=={82-start})supply(2);
'''+s[i:]
def highsC(plan):
    a,p,z,*args=plan.split('.')
    z=int(z);n,m,s,g=plateC(a+'.'+p+'.3')
    kind=a[0]
    need(kind in 'AB','upper campaigns')
    s=yp.tw.rainT(s)
    s=purchaseC(s,kind,int(p),z&1)
    if z&2:s=extraC(s)
    if z&4:
        s=chan.inject(s,'    return key;',r'''    if(y>=152&&x>=135){
        key|=K(clamp((int(max(a.r,a.wr[0]))-1140)/292,0,11))<<56;
        key|=K(a.d>=0)<<60;
        if(x<231)key|=K(a.wr[0]>0)<<61;
    }
    return key;''')
    return n,int(args[0])if args else m,s,g
def segmentsC(text,make=highsC):
    tag,plan,begin,end,*more=text.split(':')
    lo,hi=int(begin),int(end)
    n,m,s,g=make(plan)
    t=time.monotonic()
    dst=CX/(tag+'.ccout')
    need(not dst.exists()and not(CX/(tag+'.sky')).exists(),'used label')
    previous=CX/(more[0]+'.sky') if more else '-'
    with tempfile.TemporaryDirectory(dir=CX) as path:
        p=Path(path);board=p/'board';board.write_text(g,encoding='utf-8')
        try:
            exe=chan.hall.compile(p,s)
            a=wsl(exe,board,str(n),str(m),'0','-','-',str(lo),str(hi),previous,p/'out',timeout=508)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as exc:
            log=CX/f'{tag}-{time.time_ns()}.fail'
            log.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf-8')
            print(tag,log.name,str(exc.stderr)[:409],str(exc.stdout)[-289:],flush=True);return False
        if hi<n:(p/'out').replace(CX/(tag+'.sky'))
        dst.write_bytes(a.encode())
        print(tag,round(time.monotonic()-t,1),a.splitlines()[-2:],flush=True)
    return True
if __name__=='__main__':
    for x in sys.argv[1:]:
        if not segmentsC(x):break
~~~~~~

<a id="src-keelc-py"></a>
## keelC.py

[回到本节](README.md)

~~~~~~python
"""Endogenous first *low* candidate. Keep every cheaper prefix alive even after a possible earlier activation."""
from records import *
def bellC(plan):
    k,n,f=plan.split('.');n=int(n);f=int(f);c=chan.inject
    s=yp.td.statT(3 if k=='M'else 4)
    s=standC(safeW(tiltL(zeroF(s,7))))
    # Lower queries. Inlets are N (pre-contact, t+1), or C at t.
    a=s.index('    if(!permitted(x,y,q,a))return;',s.index('void settle('))
    s=s[:a]+r'''    if(x==116 && y<=170 && (q==C||(q==N&&a.d>=0)) && day+int(q==N)<=stopAt){
        terminal();
        auto &u=bell[day+int(q==N)][(q==C)*2+int(a.charged)];
        u[0]++;u[1]=max(u[1],2920-y);u[2]=max(u[2],int(a.u));u[3]=max(u[3],int(a.d));
        u[4]=max(u[4],int(a.r));u[5]=max(u[5],int(a.l));
        u[6]=max(u[6],int(a.wr[0]));u[7]=max(u[7],int(a.wl[0]));u[8]=max(u[8],int(a.clk));
        u[9]=max(u[9],int(a.grace));u[10]=max(u[10],int(a.attack));
        u[11]=max(u[11],int(a.jump));u[12]=max(u[12],int(a.high));u[13]=max(u[13],int(a.mark));
    }
'''+s[a:]
    s=between(s,'    census(0,x);','    trans[2]++;','''    census(0,x);
    // 2696 may be obtained for free, no higher plate below the required foot.
    if(max(2697,g+1)*1000+4001*(stopAt-day)<2750000)return;
''')
    s=c(s,'void settle(int x,int y,int q,Sky a){','int bell[80][4][14];\nvoid settle(int x,int y,int q,Sky a){')
    s=c(s,'        if(victory>=0){goal();','''        for(int i=0;i<4;i++)if(bell[day][i][0]){
            cout<<"Side "<<day<<' '<<i;
            for(auto j:bell[day][i])cout<<' '<<j;
            cout<<endl;
        }
        if(victory>=0){goal();''')
    return n,f,s,yp.t.geom12()
if __name__=='__main__':
    for u in sys.argv[1:]:drillC(u,bellC)
~~~~~~

<a id="src-lamina-py"></a>
## lamina.py

[回到本节](README.md)

~~~~~~python
"""Two-dimensional overlap for upper 6 with lower 21. #9 separately."""
from stand import *
def atlasC(s,kind):
    c=chan.inject
    need(kind in 'ABJ','atlas')
    # At most 118-64-1=53 moving opportunities, 85 rows of translation.
    # Earliest #9 at 69, giving at most 48 opportunities, 72 rows.
    # In the low squeeze episode the previous activation of either upper
    # stone, and extra waiting before squeeze, must NOT be forgotten.
    rate=','.join(map(str,yp.tw.shift_table(53,0)))
    age='53' if kind=='J'else 'max(0,min(53,day-1))'
    s=between(s,'inline int far(){','bool blank;',f'''inline int far(){{
    constexpr int ages[]={{{rate}}};
    return ages[{age}];
}}
inline int farAt(int i){{return i==1?far():i?min(far(),72):72;}}
Meta rooms[234][H+4][W];
''')
    # code 1-73 lower; 74-159 left; 160-232 right; 233 initial top pair.
    for a,b in (('117+s;','160+s;'),('chart<117','chart<160'),('chart==160','chart==233'),('chart<=160','chart<=233'),('chart!=160','chart!=233'),('chart=160;','chart=233;'),('far()?0:160;', 'far()?0:233;'),('selectT[3][5][73]','selectT[3][5][86]'),('(i?42:72)','(i==1?85:72)'),('[i?far():72]','[farAt(i)]'),('int width=i?stop:72;','int width=farAt(i);')):
        need(a in s,'syntax '+a)
        s=s.replace(a,b)
    make=s.index('        Meta &a=at(x,y);')
    part=s[s.index('        a.floor=',make):s.index('\n    }\n    precompute();',make)]
    s=c(s,'inline Meta &at(int x,int y){return rooms[chart][y][x];}', '''void makeEntry(Meta &a,int x,int y);
std::unordered_map<uint64_t,Meta> cached;
inline Meta &at(int x,int y){
    if(chart<=233)return rooms[chart][y][x];
    req(x>=102&&x<=130&&y>=111&&y<=204,"joint query");
    uint64_t k=uint64_t(chart)*H*W+y*W+x;
    auto [p,newEntry]=cached.try_emplace(k);
    if(newEntry)makeEntry(p->second,x,y);
    return p->second;
}''')
    s=c(s,'       if(chart==233){','''       if(chart>233){
           if(block(0,(chart-234)/86,x,y,h0)||block(1,(chart-234)%86,x,y,h0))return true;
       }else if(chart==233){''')
    s=c(s,part,'        makeEntry(a,x,y);')
    s=c(s,'void precompute();','void makeEntry(Meta &a,int x,int y){\n'+part+'\n}\nvoid precompute();')
    s='#include <unordered_map>\n'+s
    i=s.index('inline void choice(')
    j=s.index('\n}\nvoid bank(',i)
    s=s[:j]+r'''
    if(far()>42 && x>=116-radius && x<=116+radius){
        auto &p=selectT[0][ph][72][y];
        auto &q=selectT[1][ph][far()][y];
        for(int i=0;i<p.n;i++)for(int k=0;k<q.n;k++){
            chart=234+(p.code[i]-1)*86+q.code[k]-74;
            Sky b=a;if(fit(x,y,b))f(b);
        }
    }'''+s[j:]
    return s
if __name__=='__main__':
    for k in ['A0','B1','J']:
        n,m,s,g=awakeC(k+'.112.3')
        s=atlasC(s,k[0]);print(k,len(s))

def plateC(plan):
    n,m,s,g=awakeC(plan)
    return n,m,atlasC(s,plan[0]),g
~~~~~~

<a id="src-larch-py"></a>
## larch.py

[回到本节](README.md)

~~~~~~python
"""Early #6: do not offer a rapidly falling normal at the price of a Climb.
Keep the pointer apart in the high-speed descent.
"""
from eastern import *
def larchC(plan):
    j,h,f=map(int,plan.split('.'))
    n,m,s,g=highsC("A2.112.7")
    c=chan.inject
    s=sunsetC(s,64,112)
    s=between(s,'    if(day==1)supply(0);','    for(auto &v:phase56.z){',r'''    if(day==1||day==3)supply(0);
    if(day==4||day==6||day==11)supply(1);
    if(day==18)supply(2);
''')
    s=c(s,'        if(slot==0)a.charged=0;',r'''        if(day<=6){
            if((day==1||day==4)?q==N:q==C)continue;
            if(q==N){
                a.d=min<int>(a.d,130*YS);
                for(int i=0;i<4;i++)a.wl[i]=min<int>(a.wl[i],300*XS);
            }
        }
        if(slot==0)a.charged=0;''')
    # Up to absolute date 73: uncharged t66-73 d max 8,405 and
    # charged t69-73 d max 6,603. Insert expansive N from abs 70.
    s=c(s,'day==4||day==6||day==11','day==4||day==6||day==7')
    s=c(s,'    if(y<=169){','''    if(y<=169){
        if(day<=STEPS && x>=90 && y>=91 && !dash(q)){
            key|=K(a.d>=0)<<60;
            if(a.d>=0&&a.d<8100)key|=K(1)<<47;
        }'''.replace('STEPS',str(j)))
    if f&1:
        s=c(s,'    if(y>=152&&x>=135){','''    if(day<=AT && y<=169 && y>=82){
        key|=K(bool(a.kick))<<62;
    }
    if(y>=152&&x>=135){'''.replace('AT ',str(j)+' '))
    if f&2:
        s=c(s,'    if(y>=152&&x>=135){','''    if(day<=AT && y<=169) key|=K(a.charged)<<21;
    if(y>=152&&x>=135){'''.replace('AT ',str(h)+' '))
    if f&4:
        s=c(s,'    return key;',r'''    if(day<=DAY && x>=90 && y>95 && (x<135||y<152)){
        key|=K(clamp((int(max(a.r,a.wr[0]))-1150)/350,0,6))<<56;
        key|=K(a.wr[0]>0)<<61;
    }
    return key;'''.replace('DAY ',str(h)+' '))
    if f&8:
        s=c(s,'    return key;',r'''    if(x>=158&&x<=228&&y>=155){
        key|=K(a.wr[0]>0)<<61;
        key|=K(a.d>=8700)<<49;
    }
    return key;''')
    return n,m,s,g
if __name__=='__main__':
    for x in sys.argv[1:]:
        if not segmentsC(x,larchC):break
~~~~~~

<a id="src-listings-py"></a>
## listings.py

[回到本节](README.md)

~~~~~~python
from cleft_dial import *
def listedC(plan):
    n,m,s,g=dialJudgeC(plan)
    s=between(s,'void terminal(){','void early(','''struct Offer { int n,top=0,u=0; };
Offer ticket[180][2][18][3];
void terminal(){exits++;}
''')
    s=chan.inject(s,'    terminal();\n    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}',r'''    if(exits==0){cout<<"Gap "<<l<<" ";print(address(x,y,q,a,0),a);cout<<endl;}
    terminal();
    for(int i=0;i<3;i++)if(i==0?left:i==1?neck:lift){
        auto &j=ticket[l][a.mark||q==S][clamp((height-2712)/5,0,17)][i];
        j.n++;j.u=max(j.u,u);j.top=max(j.top,height);
    }
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}''')
    s=chan.inject(s,'    cout<<"Cleared "',r'''    for(int l=0;l<180;l++)for(int i=0;i<3;i++)for(int km=0;km<=1;km++)for(auto &p:ticket[l][km]){
        auto &v=p[i];if(!v.n)continue;
        cout<<"Ray "<<l<<" "<<i<<" "<<km<<" "<<v.top<<" "<<v.u<<" "<<v.n<<endl;
    }
    cout<<"Cleared "''')
    return n,m,s,g
if __name__=='__main__':
    for k in sys.argv[1:]:
        if not segmentsC(k,listedC):break
~~~~~~

<a id="src-records-py"></a>
## records.py

[回到本节](README.md)

~~~~~~python
"""Always reconstruct scalar forward checks on the way to a date claim."""
from alarm import shelfC
from roller import rollerC,lipC
from cleft_dial import *
def specsC():
    return {
      'radius':(rollerC,'M',None,None),
      'back':(lipC,'14',None,None),
      'Rfirst':(shelfC,'R.54.0',None,None),
      'A0':(shelfC,'M.80.0','wat0b',None),
      'A1':(shelfC,'M.80.1','wat1b','A0'),
      'A2':(shelfC,'M.80.2',None,'A1'),
      'slip':(firstC,'S0.112.3','albb',None),
      'fold':(firstC,'S1.112.3','balb','slip'),
      'rise':(awakeC,'S2.112.3','porb','fold'),
      'walk':(awakeC,'S3.112.3','thr3b','rise'),
      'pull':(stitchC,'S3.112.11','laceb','walk'),
      'lock':(stitchC,'S3.112.27','kerfb','pull'),
      'last':(dialDryC,'S3.112.63.3.3',None,'lock')
    }
def recipeC(q):
    f,plan,tag,p=specsC()[q]
    n,m,s,g=f(plan)
    if q in ('A2','Rfirst'):
        # publish the aggregate of ALL observations, not only the first
        s=chan.inject(s,'line[5]=max(line[5],y);\n        terminal();','line[5]=max(line[5],y);')
    s=yl.redH(s)
    return n,m,s,g,tag,p
def enterC(q,action='read',sec=518,recipe=recipeC,fn=None):
    f=yl.readProofY
    call=FunctionType(f.__code__,dict(f.__globals__,YA=CC,TP=CX))
    return call(q,recipe,action,fn,sec)
if __name__=='__main__':
    for q in sys.argv[2:]:
        enterC(q,sys.argv[1])
~~~~~~

<a id="src-roller-py"></a>
## roller.py

[回到本节](README.md)

~~~~~~python
from cleft import *
def rollerC(plan):
    need(plan=='M','one hatch')
    s=yp.td.statT()
    s=between(s,'    census(0,x);','    trans[2]++;','''    census(0,x);
    census(1,g);
    census(2,max(int(a.r),int(a.wr[0])));
    census(3,max(int(a.l),int(a.wl[0])));
    if(day>=6&&max({int(a.r),int(a.wr[0]),int(a.l),int(a.wl[0])})>1000*XS){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
    }
''')
    return 37,64,s,yp.t.geom12()
if __name__=='__main__':drillC('radius:M',rollerC)

def lipC(plan):
    t=int(plan)
    s=yp.td.statT()
    s=between(s,'    census(0,x);','    trans[2]++;','''    census(0,x);
    census(1,2920-g);
    census(2,max(int(a.r),int(a.wr[0])));
    census(3,max(int(a.l),int(a.wl[0])));
''')
    s=chan.inject(s,'    if(y>240)return;',r'''    if(y>=240){
        terminal();
        if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
        return;
    }''')
    return t,64,s,yp.t.geom12()
~~~~~~

<a id="src-sight-py"></a>
## sight.py

[回到本节](README.md)

~~~~~~python
"""Frontier diagnostic only."""
import numpy as np,sys
from pathlib import Path
def see(tag):
 p=Path(__file__).resolve().parent/'trial'/(tag+'.sky')
 v=np.memmap(p,np.int16,mode='r',offset=8).reshape(-1,32)
 x=v[:,0]&511;y=(v[:,0].astype(np.uint16)>>9)|((v[:,1]&1)<<7)
 q=(v[:,1]>>1)&15
 u=np.maximum(v[:,8],v[:,16]);l=v[:,9]
 ch=(v[:,29]&255)
 print(tag,len(v))
 for lo,hi in [(124,152),(153,164),(165,179),(180,218),(219,220),(221,238),(239,268),(269,314),(315,324),(325,340),(341,370)]:
  a=np.where((x>=lo)&(x<=hi))[0]
  if len(a):
   i=a[u[a].argmax()]
   j=a[(x[a].astype(float)-y[a]+u[a].astype(float)*.04).argmax()]
   t=lambda r:(int(x[r]),int(y[r]),int(q[r]),int(u[r]/6))
   print(lo,len(a)//1000,t(i),t(j))
for k in sys.argv[1:]:see(k)
~~~~~~

<a id="src-squall-py"></a>
## squall.py

[回到本节](README.md)

~~~~~~python
"""Last low squish: separate normal controls at y=232 from a post-contact floor."""
from highrun import *
def sunsetC(s,base,p):
    d=p+6-base
    return chan.inject(s,'if(x<=164&&max(g,2697)+3+4*n<2752)return;',f'''if(x<=164&&max(g,2697)+3+4*({d}-day)<2752)return;''')
def squallC(plan):
    k,p,z,*f=plan.split('.');z=int(z);p=int(p)
    n,m,s,g=plateC('J.'+str(p)+'.3');c=chan.inject
    s=sunsetC(s,72,p)
    if z&1:
        s=c(s,'for(int y=227;y<=233;y++)for(int x=90;x<=118;x++)','for(int y=232;y<=232;y++)for(int x=92;x<=116;x++)')
        s=c(s,'a.freeX();a.freeY();a.fresh(HI);','a.freeX();a.zeroY();a.fresh(HI);')
    s=c(s,'    return key;',r'''    if(y>=144&&x>=140){
        key|=K(clamp((int(max(a.r,a.wr[0]))-1140)/250,0,13))<<56;
        key|=K(a.d>=0)<<60;
        if(x<=230)key|=K(a.wr[0]>0)<<61;
    }
    if(y<=145){
        key&=~((K(1)<<21)|(K(1)<<62));
        if(q<=C)key&=~(K(63)<<22);
    }
    return key;''')
    if z&4:
        # first entered age no later than instant high trigger threshold plus
        # 48 after low squeeze (proof requires an extra backward pass).
        s=c(s,'return ages[53];','return ages[min(53,day+16)];')
    s=yp.tw.rainT(s)
    if z&2:s=extraC(s)
    return n,int(f[0])if f else m,s,g
if __name__=='__main__':
    for x in sys.argv[1:]:
        if not segmentsC(x,squallC):break
~~~~~~

<a id="src-stand-py"></a>
## stand.py

[回到本节](README.md)

~~~~~~python
"""At main X an airborne strictly downward short body in an ordinary free head column has to grow back (no jump grace)."""
from cleft_first import *
def standC(s,strict=1):
    c=chan.inject
    s=c(s,'void pose(int x,int f,int q,Sky a){',r'''bool mightHaveGrace;
void pose(int x,int f,int q,Sky a){''')
    # Within one bank call; no intervening join. A fifth airborne update may still carry grace here.
    s=c(s,'bool grace=gr||b.grace;', 'bool grace=gr||b.grace;mightHaveGrace=grace;')
    a='    else if(a.d>0&&!a.ground)a.leg=1;'
    r=r'''    else if(a.d>0&&!a.ground){
        if(!mightHaveGrace&&a.i1){
            Sky b=a;b.tall();
            firstTab.put(address(x,f,q,b,1),b,parent);
            if(a.u<0)return;
            a.d=0;
        }
        a.leg=1;
    }'''
    s=c(s,a,r)
    s=c(s,'    if(ph==1)key|=K(bool(a.ground))<<29;', '''    if(ph==1)key|=K(bool(a.ground))<<29;
    if(ph==1&&x>=139&&x<=241&&y>=132&&y<=210)key|=K(a.i1)<<54;''')
    return s
def awakeC(plan):
    n,m,s,g=firstC(plan)
    return n,m,standC(s),g
if __name__=='__main__':
    for u in sys.argv[1:]:drillC(u,awakeC)
~~~~~~

<a id="src-stitch-py"></a>
## stitch.py

[回到本节](README.md)

~~~~~~python
from stand import *
def stitchC(plan):
    a,p,flags,*tail=plan.split('.')
    f=int(flags)
    n,m,s,g=awakeC(f'{a}.{p}.3')
    c=chan.inject
    key=''
    if f&1:key+=r'''    if(x>=115 && x<=270 && y>=136){
        if(a.d>=0) key|=K(min(16,(a.d+899)/900))<<42;
        key|=K(!!a.leg)<<50;
        key|=K(!!a.i1)<<51;
    }
'''
    if f&2:key+=r'''    if(x>=153&&x<=241&&y>=149&&y<=210){
        key|=K(min(4,int(a.grace)))<<38;
        key|=K(bool(a.refund))<<41;
        key|=K(bool(a.high))<<48;
        key|=K(bool(a.extra))<<49;
    }
'''
    if f&4:key+=r'''    if(day>=8&&day<=33){
        key|=K(min(11,int(a.clk)))<<38;
        key|=K(bool(a.refund))<<49;
        if(x<142)key|=K(bool(a.leg)+2*bool(a.i1))<<50;
    }
'''
    if f&8:key+=r'''    if(x>=292&&y>=134){
        key|=K(min(11,int(a.clk)))<<38;
        key|=K(bool(a.d>=0))<<42;
        key|=K(a.leg+2*a.i1)<<50;
        key|=K(bool(a.extra))<<49;
    }
'''
    if f&16:
        need(a=='S3','channel')
        s=c(s,'if(channel>=1000)key|=K(min(20,channel/140))<<56;', '''if(channel>=830){
        key|=K(clamp((channel-780)/52,1,31))<<56;
        key|=K(a.wr[0]>0)<<52;
    }''')
    if f&32:key+=r'''    if(y>=136&&x>=120){
        key|=K(min(7,(a.jump+1)/2))<<53;
        key|=K(bool(a.half))<<61;
    }
'''
    s=c(s,'    return key;',key+'    return key;')
    return n,int(tail[0])if tail else m,s,g
if __name__=='__main__':
    for x in sys.argv[1:]:drillC(x,stitchC)
~~~~~~

<a id="src-stressc-py"></a>
## stressC.py

[回到本节](README.md)

~~~~~~python
"""Hold the mask and cell key constant. Test only an arrival law, not whether a complete refresh succeeds."""
from records import *
def nocapC():
    n,m,s,g,_,_=recipeC('last')
    s=chan.inject(s,'''b.d=min({240*YS,int(p.d)+901,
            max((160+5*int(p.kick))*YS+1,int(p.d)-899)});''','b.d=min(240*YS,int(p.d)+901);')
    return n,m,s,g
def noinkC():
    return dialDryC('S3.112.63.3.1')
def checkSoloC(tag,act):
    n,m,s,g=nocapC()if tag=='slope'else recipeC('last')[:4]
    if tag=='blind':
        n,m,raw,g=noinkC()
        s=yl.redH(raw)
    need(tag in ('slope','blind','mask','unset'),'test kind')
    if tag in ('slope','blind','unset'):
        table='lock'
        expected='last'
    else:
        table='pull'
        expected='lock'
        n,m,s,g,_,_=recipeC(expected)
    key=CC/(tag+'.control')
    witness=CC/(expected+'.out')
    base=(CC/(expected+'.cpp')).read_text()
    if tag=='mask':need(base==s,'counter')
    if tag in ('slope','blind'):need(s!=base and (CC/'lock.gz').exists(),'test')
    poison=CC/(expected+'.gz')
    source=CC/(table+'.gz')
    armed=tag=='mask'
    if act=='read':
        a=read(key)
    else:
        with tempfile.TemporaryDirectory(dir=CX)as path:
            p=Path(path);grid=p/'g';grid.write_bytes(g.encode())
            exe=chan.hall.compile(p,s)
            f=p/'mask';f.write_bytes(yl.gzip.decompress(source.read_bytes()))
            if armed:
                b=yl.gzip.decompress(poison.read_bytes())
                # Keep all lengths, exchange all watched stamps for an unused
                # but in-domain tag. Use distinct columns.
                import struct
                v=bytearray(b);i=0
                for _ in range(n):
                    r,=struct.unpack_from('<I',v,i);i+=4
                    need(r<5000000,'shape')
                    for j in range(r):struct.pack_into('<I',v,i+4*j,11000000+j)
                    i+=4*r
                need(i==len(v),'extent')
                (p/'broken').write_bytes(v)
            try:out=wsl(exe,grid,str(n),str(m),'0',p/'broken'if armed else '-',f,timeout=495)
            except subprocess.CalledProcessError as er:
                need(er.returncode==5 and 'failed clearance 'in er.stderr,'must be real rejection')
                cost=int(er.stderr.split('failed clearance ')[1].split()[0])
                a=dict(accepted=False,tick=cost,prior=yl.digestH((er.stdout or '').encode()),rejection=er.stderr.strip())
            else:
                a=dict(accepted=True,tick=n,prior=yl.digestH(out.encode()),rejection=None)
    print(tag,a['accepted'],a['tick'],flush=True)if act!='read'else None
    if tag=='unset':
        need(a['accepted']and a['prior']==sh(witness),'unchanged')
    else:need(not a['accepted'] and 1<=a['tick']<=n,'ablation was inconclusive '+tag)
    a.update(candidate=yl.digestH(s.encode()),original=sh(CC/(expected+'.cpp')),mask=sh(source))
    yl.keep(key,a,act=='mark')
    return a
if __name__=='__main__':
    for q in sys.argv[2:]:checkSoloC(q,sys.argv[1])
~~~~~~

<a id="src-ticket-py"></a>
## ticket.py

[回到本节](README.md)

~~~~~~python
"""Independent uncompressed horizontal clocks. No permit/tail labels."""
from eastern import *
from fractions import Fraction as Rat
def expandC(v,n,late=False,live=True,inks=49):
    # Deliberately invert loop orders vs. upstream tunnelY.
    factor=lambda a:-(-1201*a//1000)
    x=max(3828,3827-(-16667*v//10**6))
    v0=max(325,v+4)
    if late:v0=factor(v0)
    # plane consists of [next-dash clock,jump allowance,x+res+0.5,speed].
    front={(0,1,1000*(x+1),v0)}
    motor=yb.calY()
    steps=[]
    for tick in range(1,n+1):
        g=max(0,tick-7) if live else 0
        lift=factor(motor['speed'][g])
        edge=1000*(1+max(3890,3868+motor['high'][g]))
        wall=(3862+motor['high'][g])*1000 if g else 0
        table=set()
        for d,m,p,u in front:
            charge=10 if d<0 else max(0,d-1)
            for touch in (True,False):
                if not touch and p<=edge:continue
                h=max(wall,min(p,edge) if touch else p)
                can=int(touch or m)
                allowed=max(u,326+factor(lift))
                kinds=[(allowed,allowed,charge,can)]
                if d==-1:
                    f=max(240,factor(u));kinds.append((f,f,10,can))
                if d==0:kinds.append((0,u+lift,-1,can))
                if can:
                    f=max(u+inks+lift,allowed);kinds.append((f,f,charge,int(touch)))
                for vel,cap,r,s in kinds:
                    new=max(min(h,edge)+2000,h)+2-(-vel*1000//60)
                    table.add((r,s,max(new,min(edge,new+6000)),cap))
        steps.append(max(x for _,_,x,_ in table))
        # skyline sort on each independent pair, not a fieldwise join
        winners={};front=set()
        for d,m,x,u in sorted(table,reverse=True):
            if winners.get((d,m),-1)<u:
                winners[d,m]=u;front.add((d,m,x,u))
    return steps
def towerC():
    base=yb.windY()
    clocks=[]
    for j in range(2,21):
        for active,T in ((False,thresholdsC()),(True,yp.P0Y)):
            if T[j]<=0:continue
            v=T[j]-1
            values=expandC(v,j,active)
            need(values==yb.tunnelY(v,j,1,active) and max(values[:-1])<4095000 and values[-1]<4100000,'range')
            clocks.append([j,v,int(active),values])
    for j,v in ((14,750),(17,460)):
        row=expandC(v,j)
        need(row==yb.tunnelY(v,j,1,False)and max(row)<4095000,'two extra guards')
    chart=yb.calY()
    need(chart['high'][13]<=22 and 3868+chart['high'][13]<=3890,'west bank')
    need(2792*1000+20*4001<2891000,'band')
    bids=coldCensus()
    for p,u,n,vals in bids:
        need(expandC(u,n-1,live=False)==vals and max(vals[:-1])<4095000 and vals[-1]<4098000,'prior')
    need(chart['high'][2]==0 and chart['high'][3]>0 and 2764000+4001*4<2782000 and 5+7+3>=13,'lag')
    blind=expandC(966,12,live=False)
    need(4095000<=blind[-1]<4098000 and blind[-1]==4096292,'strict side slit')
    # omit transmission credit, not coincident maxima.
    need(max(3828,3827-(-16667*530//1000000))+5<3844,'pure slit')
    need(2781000+5*3170<2797000 and 2781000+1+3*4001+3170<2797000,'no affordable turn')
    for body in (6,11):
        for x in range(3828,3837):
            need(not qbase.atW(x,2787,body),'head stop')
    return dict(curves=clocks,fresh=thresholdsC(),last=bids,old=yp.P0Y,lag=chart,blind=blind)
def rateC():
    def envelope(n,s):
        vals=[]
        for count in range((n-2)//12+2):
            days=list(range(n-1-12*(count-1),n,12))+[n]
            need(count==len(days)-1,'turn')
            u=Rat(s)
            for l,r in zip([0]+days,days):
                dx=r-l-int(r<n);need(dx>=0,'clock')
                u=(u+41*dx)*Rat(1201,1000)
            radius=8-(-(u*16667)//1000000)
            vals.append([days,u.numerator,u.denominator,radius])
        return vals
    M,R=envelope(133-37,1000),envelope(133-26,325)
    rad=max(u[-1]for u in M+R)
    need(rad<=272 and 3820+rad+8<4144 and 3412-rad-8>=3088,'radius')
    sensor=cert('sieve')['upperRooms']['sensor'][:15]
    need(sensor==[min(10,i)*4001+3170*max(0,i-10)for i in range(15)],'free rise')
    gate=[]
    for z in range(2,16):
        a=min(10,z-1)
        cap=max(z*3170,1+4001*a+3170*(z-1-a))
        for j in range((z-1)//12+2):
            p=min(z-j,10*j);need(j+p<=z and j+p*4001+3170*(z-p-j)<=cap,'double request')
        gate.append(cap)
    need(2731000+16*4001<2798000 and 2737000+15*4001<2798000 and 2744000+sensor[-1]<2797000,'late d')
    return dict(M=M,R=R,radius=rad,head=gate,open=sensor)
if __name__=='__main__':
    print(rateC()['radius'],len(towerC()['curves']))
~~~~~~

<a id="src-verify-cleft12-py"></a>
## verify_cleft12.py

[回到本节](README.md)

~~~~~~python
"""Offline Cleft 12 verifier. No game control or network.
Default: rebuild proofs and questions and verify saved evidence.
--check: additionally compile and re-execute each traversal and control.
--job names: only rerun the indicated traversals.
"""
from c12sales import *
from cleft_spool import tapesC,setsC
from c12real import checkProbes
from c12limits import *
from c12cold import checkHullC
from stressC import checkSoloC
from cleft_bill import marketC,routeC
def stationsC():
    jobs={}
    for entries,fun in ((specsC,recipeC),(creditC,clerkC),(lowNames,lowWatch),(salesC,seatC)):
        for k in entries():
            need(k not in jobs,'unique')
            jobs[k]=fun
    return jobs
def slotsC():
    return [stem+t for stem,plan,_,parts in setsC() for t,_ in parts]
def rerunC(names):
    jobs=stationsC();labels=slotsC()
    need(names and set(names)<=set(labels+list(jobs)),'names')
    for k in names:
        if k in jobs:enterC(k,'test',recipe=jobs[k])
    cuts=[k for k in names if k in labels]
    if cuts:tapesC('test',cuts)
def salesBookC(mode):
    d={};stamps=set()
    for k,recipe in stationsC().items():
        v=d[k]=enterC(k,mode,recipe=recipe)
        path=(CC/(k+'.cpp')).read_text(encoding='utf8')
        stamps.add(path[path.index('unsigned stamp('):path.index('bool permitted(')].split('return x+(y<<9)+(k<<17);')[0])
        if v['prior']:
            before=d[v['prior']]
            need(v['world']==before['world'] and v['n']<=before['n']and
                v['masks'][v['prior']]==before['masks'][v['prior']],'matching observation')
        summary=v['summary']
        need(summary['Cleared']>0 and (k in v['masks'])==(0<summary['terminal']),'projection')
        if k in v['masks']:need(summary['support']==v['masks'][k][2] and summary['red']>0,'active support')
    closed=[k for k,v in d.items()if v['summary']['terminal']==0]
    need(set(closed)==set('radius back Rfirst A2 last return L2 LR branchP branchQ branchT'.split()),'positive coverage')
    need(len(stamps)==1 and len(d)==24 and len({v['world'] for v in d.values()})==1,'shared conventions')
    return d
def timedBookC(mode):
    a=tapesC(mode)
    need(list(a)==slotsC()and len(a)==14,'timelines')
    for stem,plan,_,parts in setsC():
        seq=[a[stem+t]for t,_ in parts]
        need(seq[0]['first']==0 if stem!='wisp' else seq[0]['first']>0,'first supply '+stem)
        need(len({k['grid'] for k in seq})==len({k['mode'] for k in seq})==len({k['blocks'] for k in seq})==1,'same clock')
        need(seq[0]['incoming']==None and seq[-1]['outgoing']==None and seq[-1]['last']==0,'full')
        need(len(set(k['code']for k in seq[:-1]))==1,'same prefix')
        for x,y in zip(seq,seq[1:]):
            need(x['last']==y['first'] and x['right']+1==y['left'] and x['outgoing']==y['incoming'],'joined')
    return a
def faultsC(mode):
    d={k:checkSoloC(k,mode)for k in ('slope','blind','mask','unset')}
    need([d[k]['tick']for k in ('slope','blind','mask')]==[112,114,111],'control dates')
    return d
def archiveC():
    allowed=('.md','.lean','.py','.log','.cpp','.txt')
    seq=[p for p in CD.iterdir()if p.is_file()and p.suffix in allowed]+[p for p in CC.iterdir()if p.is_file()]
    return {p.relative_to(CD).as_posix():sh(p)for p in sorted(seq)}
def totalC(mode):
    write=(mode=='write');target=CD/'certificate.json'
    need(not write or not target.exists(),'frozen')
    act='test'if mode=='check'else'read'
    result=marketC()
    # Is a deeper search on the very same branch even capable of paying?
    curve=[[k,routeC(k)['cost']]for k in (110,111,112,113,114,115,160)]
    need([c for k,c in curve]==[286,287,288,289,290,290,290]and
         ['12','11:E','12','12a','end']in [w for w,v,_ in routeC(160)['doors']if v==290],'sensitivity')
    result['priceOnly']=curve
    need(result['prior']==priorC()['bill']and result['bill']['upper']==2887 and result['bill']['lower']==2545 and
         result['bill']['west']==2613 and result['loops']['minimum']==289 and result['loops']['cost']==288,'posted')
    ancestors=['foundry6','oriel12','truss12','terrace12','delta12','sieve','arc12a','iris1','lock12','sluice12']
    parent={name:sh(CD.parent/name/'certificate.json')for name in ancestors}
    print('offline',result['bill']['lower'],flush=True)
    d=salesBookC(act)
    print('ground/observation',sum(k['summary']['Cleared']for k in d.values()),flush=True)
    a=timedBookC(act)
    need({w['grid']for w in a.values()}=={k['world']for k in d.values()},'world')
    print('stages',sum(w['hits']for w in a.values()),flush=True)
    facts=dict(timing=rateC(),side=towerC(),map=verifyMapC(),cells=motesC(),ramp=rampChecks(),
        firstLow=observations(),hull=checkHullC())
    trials=faultsC(act)
    # Enforce the actual upper dates instead of using the probes as a lemma.
    need([v[0]for v in facts['map']['triggers']['transfers']]==[66,69,64,67,72,75,71,74],'dates')
    need(len(facts['hull']['coupled'])==27 and max(max(r[-1])for r in facts['hull']['coupled'])==4115759,'east control')
    proof=chan.panes.proofs(False,CD,'Gates.lean','Cleft')
    probes=checkProbes(False)
    need(len(proof)==29 and len(probes['passenger'])==9 and len(probes['fall'])==10,'validation')
    obj=dict(parents=parent,measured=facts,claims=proof,controls=trials,example=probes,
        ground=d,staged=a,files=archiveC(),**result)
    if mode!='preview':yl.keep(target,obj,write)
    return obj
if __name__=='__main__':
    args=sys.argv[1:]
    if args[:1]==['--job']:rerunC(args[1:])
    elif args==['--probe']:faultsC('test')
    elif args==['--names']:print(' '.join(list(stationsC())+slotsC()))
    else:
        need(args in ([],['--check'],['--write'],['--preview']),'option')
        mode=args[0][2:]if args else'read'
        v=totalC(mode)
        print('preview' if mode=='preview'else sh(CD/'certificate.json'),v['bill'])
~~~~~~
