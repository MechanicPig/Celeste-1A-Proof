# chicane6c · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Chicane.lean](Chicane.lean)

- [arrival6.py](#src-arrival6-py)
- [bb_tickets.py](#src-bb-tickets-py)
- [birth6.py](#src-birth6-py)
- [brakeB.py](#src-brakeb-py)
- [brakeFixed.py](#src-brakefixed-py)
- [carrier6.py](#src-carrier6-py)
- [chicane_bill.py](#src-chicane-bill-py)
- [corner6c.py](#src-corner6c-py)
- [cove6.py](#src-cove6-py)
- [docker6b.py](#src-docker6b-py)
- [gateB.py](#src-gateb-py)
- [gauge6.py](#src-gauge6-py)
- [harbor6.py](#src-harbor6-py)
- [hatch6.py](#src-hatch6-py)
- [landing6.py](#src-landing6-py)
- [leaseB.py](#src-leaseb-py)
- [margin6.py](#src-margin6-py)
- [marina.py](#src-marina-py)
- [Plate.lean](#src-plate-lean)
- [pockets6.py](#src-pockets6-py)
- [pointer6.py](#src-pointer6-py)
- [quay6.py](#src-quay6-py)
- [riser6c.py](#src-riser6c-py)
- [scopeB.py](#src-scopeb-py)
- [settling6.py](#src-settling6-py)
- [sills.py](#src-sills-py)
- [slack6.py](#src-slack6-py)
- [space6b.py](#src-space6b-py)
- [steamB.py](#src-steamb-py)
- [stream_no.py](#src-stream-no-py)
- [surveyB.py](#src-surveyb-py)
- [thermal.py](#src-thermal-py)
- [threads6.py](#src-threads6-py)
- [tier6.py](#src-tier6-py)
- [verify_chicane.py](#src-verify-chicane-py)
- [warm6.py](#src-warm6-py)
- [warmBasin.py](#src-warmbasin-py)

<a id="src-arrival6-py"></a>
## arrival6.py

[回到本节](README.md)

~~~~~~python
from landing6 import *
def union6(k,j=204):
    rows=grid6c('paid',j)+grid6c('old',j)
    if k in (0,1,2,5):
        rows+=cold_quay(j)+grid6c('still',j)
    return shrink(rows)
def arrivals(k,j=204):
    idx,m=map(int,k.split('_'))
    z=hot_set(idx,j-22-fees6[idx],m)
    return bind6(z,union6(idx,j),fees6[idx],j),sillmap
if __name__=='__main__':billjobs(sys.argv[1:],arrivals,'arrivals')
~~~~~~

<a id="src-bb-tickets-py"></a>
## bb_tickets.py

[回到本节](README.md)

~~~~~~python
from warmBasin import *
def hot_tickets(j,kind):
    names={1:[('basin37_67_1',136),('basin37_67_2',136),
                 ('thermal32_67_1_5000_235',150),
                 ('thermal32_67_1_550_290_290_0_10',150)],
           2:[('basin37_67_3',140),('basin37_67_4',140)]}
    packets=gather6c(names[kind],deadline=j,w=8)
    return shrink([*packets,(174 if kind==1 else 178,1296,1378,32,1250)])
def basic_bay(n=204,m=3,k=1,hot=0):
    return issue6c(hot_tickets(n,k),n,m,hot)
def screen_bay(tag):
    a=basic_bay(*map(int,tag.split('_')))
    return probe('wind'+tag,a,grid=harbor_grid,dest=CN6,seconds=405)
if __name__=='__main__':
    for k in sys.argv[1:]:screen_bay(k)
~~~~~~

<a id="src-birth6-py"></a>
## birth6.py

[回到本节](README.md)

~~~~~~python
from slack6 import *
def born6():
    # Actual restart at X=2320,g=1304 is Normal, with no movement or previous timer.
    # Also permit a 240 speed uncertainty both ways.
    z=spot6b(19,67,2)
    s=between(z.source,'constexpr char entryType=', '#ifndef PROFILE','''constexpr char entryType='R';
void launch(){
    Sky a{};a.fresh(240*XS);a.vy(0);a.freeX();a.freeY();
    a.either();a.clk=12;a.charged=1;a.grace=5;
    src->put(address(208,104,N,a,0),a,0);
}
''')
    z=Scheme('rebirth',19,67,s)
    return bind6(z,union6(1),163,204)
if __name__=='__main__':
    stream_cut(berth,'birth',born6(),sillmap,sys.argv[1]if len(sys.argv)>1 else 'both')
~~~~~~

<a id="src-brakeb-py"></a>
## brakeB.py

[回到本节](README.md)

~~~~~~python
from leaseB import *
def brakeB(d=20,m=67,a=1,w=30000,n=800):
    z=strictB(d,m,a,w,n)
    s=z.source.replace('day>4','day>=1')
    return Scheme('brakeB',d,m,s)
if __name__=='__main__':
    for k in sys.argv[1:]:
        trialB('brake'+k,brakeB(*map(int,k.split('_'))))
~~~~~~

<a id="src-brakefixed-py"></a>
## brakeFixed.py

[回到本节](README.md)

~~~~~~python
from brakeB import *
def loopB(m=67,a=0,w=30000,n=800):
    z=brakeB(0,m,a,w,n)
    return Scheme('brakeF',0,m,z.source.replace('day>=1','day>=0'))
def speedB(k):
    s=loopB(*map(int,k.split('_')))
    return seal.craft('free'+k,s,95,sillmap,False,435,CN6)
if __name__=='__main__':
    for k in sys.argv[1:]:speedB(k)
~~~~~~

<a id="src-carrier6-py"></a>
## carrier6.py

[回到本节](README.md)

~~~~~~python
"""Uphill ejection and pressure calendars. All heights are positive upwards."""
from pockets6 import *
def squish6():
    _,_,_,F=atlas()
    def shape(x,y,h,G):
        return open8(F,x,y,h) and not (2212<x<2260 and y<G and y+h>G-16)
    def first(x,y,h,G):
        for dx in range(4):
            for dy in range(6):
                if dx+dy==0:continue
                for i in (1,-1):
                    for j in (1,-1):
                        p=(x+i*dx,y-j*dy)
                        if shape(*p,h,G):return p
    hist=Counter();outcomes=[]
    for x in range(2213,2260):
        for g in range(1120,1208):
            for h in (6,11):
                if not open8(F,x,g,h)or open8(F,x,g+1,h):continue
                for G in range(max(1160,g+1),1209):
                    # Deliberately allow arbitrary clear starts for both the
                    # initial posture and its crouched variant.
                    for posture in sorted({6,h}):
                        sample=(x,g,h,G,posture)
                        tries=[]
                        for call,start in enumerate((g,G)):
                            a=first(x,start,posture,G)
                            if a:
                                need(a[1]<=G,('wiggle',sample,call,a))
                                tries.append(a)
                                hist[str(call)]+=1
                                break
                        if not tries:hist['no']+=1
                        outcomes.append([sample,tries])
    # Unobstructed columns between the moving objects. At g>=1150
    # a six-high body cannot be placed against the right side of V.
    need(all(open8(F,x,g,11)for x in range(2196,2213)for g in range(1100,1238)),'flat')
    need(all(not open8(F,2260,g)for g in range(1147,1209)),'far face')
    return dict(samples=len(outcomes),hist=dict(hist),
          hash=hashlib.sha256(json.dumps(outcomes,separators=(',',':')).encode()).hexdigest())
def age6():
    # Calendar index = paid updates AFTER re-selecting the latest low cut.
    # q=11 can buy a request without movement; 0..9 can take the fast tick.
    c=[1216000]*12;cap=[]
    for i in range(26):
        cap.append(max(c))
        d=[plus(v,[1288])for v in c]
        c=[d[-1]]+[v+4001 for v in d[:10]]+[max(d[-2:])+3170]
    med=lambda n:next(i for i,x in enumerate(cap)if x>=1000*n)
    need([med(n)for n in (1243,1307)]==[7,23],'inlets')
    return cap
def bill_gate6():
    rows=cert('arcade6')['movement']['lift']
    rail=cert('flume')['tower']['rails']
    hi,lo=rail['samples'][1],rail['samples'][0]
    need(len(hi)==len(lo)==31 and hi[-1]==lo[-1]==48,'zip')
    need(max(hi[i]-lo[max(0,i-2)]for i in range(31))<=6,'lag')
    need(max(hi[i]-lo[max(0,i-14)]for i in range(31))<=32,'old hop')
    need(max(rail['velocity'][:10])==73,'early')
    pts=[]
    for d in range(9,30):
        r=rows[d-1]
        need(r['day']==d and r['fee']+18==109+d,'credit')
        cost=109+d
        premium=min(1215,r['base'])*1000
        q=premium;arms=[q]
        # Until first crossing 1243, no useful board bonus. Until 1307,
        # only the 1288 slat. Allow the looser old rates, no stock check.
        lo=999;we=999;eb=999;pre=999
        for j in range(1,40):
            gain=r['rate'][j-1] if j<=len(r['rate'])else 4001
            q=plus(q,[1288,1328])+gain
            arms.append(q)
            if q>=1243000:lo=min(lo,j)
            if q>=1307000:we=min(we,j)
            if q>=1304000:eb=min(eb,j)
            if j<=13 and q>=1264000:pre=min(pre,j)
        need(we>=17 and cost+we>=150,'left gate')
        need(lo>=(13 if d<=18 else 6)and cost+lo>=(136 if d<=18 else 140),'right gate')
        # The arm may retain a charged speed acquired before the cut.
        pts.append([d,cost,premium,lo,we,eb,pre,arms[:14]])
    # For a surviving pre-motion credit, check the age cost before
    # and after 1264 independently, including earlier upper excursions.
    w=[0]*152
    for d,c,p,lo,we,eb,pre,row in pts:
        for j in range(1,14):
            # 1288 drift is on the west; cannot be used while g is still
            # in the right bay. Both cases below use the no-board profile.
            z=min(p+5000*j,rows[d-1]['rows'][0]['reach'][j])//1000
            w[c+j]=max(w[c+j],z)
    p6=[[i,x]for i,x in enumerate(w)if x>=1243]
    need(dict(p6)==timeP(),'pointer profile')
    for t,h in p6:
        need(t>=140 and (t>=143 or h<=1254)and(t>=145 or h<=1263)and(t>=147 or h<=1273),'slots')
    return dict(arms=pts,hop=p6,cold=age6())
if __name__=='__main__':print(squish6(),bill_gate6()['hop'])
~~~~~~

<a id="src-chicane-bill-py"></a>
## chicane_bill.py

[回到本节](README.md)

~~~~~~python
"""Certificate assembly: aperture split, timed ticket coverage, all room words."""
from settling6 import *
import verify_wafer as waf8
import gauge6 as sample6
def powered6():
    def paid(height,items):
        a=height
        for rate in items:a=plus(a,[1288])+rate
        return a
    # If a normal lease is still useful *after* the A arrival, at
    # most eleven actions from and including its assignment have run.
    need(paid(1255993,[4001]*11)<1307000<=paid(1255994,[4001]*11),'charge')
    low=[]
    for j in range(11):
        low.append(paid(1258994,[4001]*j+[0]+[4001]*(10-j)))
    need(max(low)<1307000<=max(paid(1258995,[4001]*j+[0]+[4001]*(10-j))for j in range(11)),'charge and second dash')
    need(1215000+4*5000+5*4001<1255994,'five hot')
    need(1215000+7*5000+2*4001<1258995,'eight hot')
    need(1215000+8*5000<1255994,'no reset')
    # Even when a multiplier and a +40 are purchased in the worst order.
    need(1201*(325+5*41)<650000 and 148*(325+2*41)<65000,'bill of heat')
    need(1201*1201<1480000 and 148*(250)<40000,'carry')
    # Any previously armed ordinary hot remaining time is now precharged.
    wash=1226000+3000
    for i in range(24):wash=plus(wash,[1288,1328])+5000
    need(wash<1371000 and 291-9*14<170,'wash')
    # Pointer and lateral assistance checks, in end-of-update milli-height.
    pipe=[1208000+2001+5*5000+7*4001,1215000+12*4001,1158000+12*5000+32000]
    need(max(pipe)<1264000 and 1215+9*5<1264 and 1215+12*5<=1275,'pointer')
    need(2228+3*(7+5+2)<=2273 and 400*4473933<7*2**28,'span')
    need(10*4473933*100>16*2**28 and 12*4473933*10>2*2**28,'timer')
    need(5*4473933*10<2**28,'grip')
    return dict(lease=low,pointer=pipe,steady=wash,arms=[325,650,400])
def all_bays():
    # Lists deliberately do not have to be minimal. Oversized proposals are
    # admissible only after proving that they themselves reject early arrival.
    groups={'pay':cold_quay(),'still':grid6c('still'),'paid':grid6c('paid'),
        'old':grid6c('old'),'far':slack_sched('far'),'cap':slack_sched('cap')}
    for k,v in groups.items():
        for d,l,h,x,u in v:
            need(1<=d<=182 and 1296<=l<=h<=1378 and 12<=x<100 and 1<=u<=5000,('ticket',k))
    return groups
def base6():
    for k in range(12):
        if k in (0,3):yield k,land_group,'land'
        elif k in (1,6,7):yield k,arrivals,'arrivals'
        else:yield k,last6,'last'
def tasks6():
    # Named cases permit both certificate inspection and true scalar reruns.
    yield 'top',eaves6,'c20',cove(20),stamp6
    yield 'spawn',berth,'birth',born6(),sillmap
    for g in ('A','B','bay3'):
        s,h=pad6(g)
        yield 'cold'+g,berth,'pay204'+g,s,h
    for key in fade6:yield 'fade'+str(key),berth,'step'+str(key),age_panel6(key),sillmap
    for t in ('still','paid','old','far','cap'):
        s,h=(last6 if t in ('cap','far')else land_group)(t+'_3')
        yield t,berth,('last'if t in ('cap','far')else'land')+'204'+t+'_3',s,h
    for k,f,pre in base6():
        suffix=str(k)+'_67'
        s,h=f(suffix)
        yield 'hand'+str(k),berth,pre+'204'+suffix,s,h
def check_bays():
    pay=all_bays();sigs={}
    price={};packs={}
    for k in range(12):
        hot=k not in fade6
        names=['paid','old']+([]if hot else ['pay','still'])
        for p,keys in backstop6.items():
            if k in keys:names+=[p]
        if k in (0,3):names=['paid'if hot else 'still']
        rowset=(grid6c(names[0]) if k in(0,3)else
            shrink(union6(k)+slack_sched(names[-1]))if names[-1]in ('cap','far')else union6(k))
        need(all(any(r in pay[x]for x in names)for r in rowset),'coverage')
        if not hot:need(fade6[k]+age_panel6(k).ticks+1>=33,'cool')
        price[str(k)]=dict(sources=names,offers=len(rowset),fee=fees6[k],cold=not hot)
        need(1<=len(rowset)<=400,'gifts')
        packs['hand'+str(k)]=bind6(export6(k),rowset,fees6[k])
    need(all(r in sum([pay[q]for q in ['pay','still','paid','old']],[])for r in union6(1)),'restart')
    for name,folder,wire,z,h in tasks6():
        if name in packs:need(z==packs[name],'predicate identities')
        if name in pay:need(z==issue6c(pay[name],204,3,int(name in ('paid','old','far'))),'bays')
        sigs[name]=[z.ticks,z.mode,wire,hashlib.sha256(h(z.tag).encode()).hexdigest()]
    return dict(prices=price,slots=pay,sigs=sigs)
def packages6():
    total=0;allq={}
    for name,folder,key,z,_ in tasks6():
        if name=='top':
            r=chan.row(folder,key,z)
            need(r['entry']['data']['first']==r['checked']['checks'][2]==0,'C cut')
        else:r=verified(folder,key,z)
        total+=r['checked']['checks'][0]
        allq[name]=r
    need(len(allq)==26,'cases')
    return dict(rows=allq,arcs=total)
def pass6():
    # Use only on an actual complete charged history from K onwards.
    b=anchor.before
    anchor_spec=anchor.afloat(186)+waf8.tails8()
    slots=anchor_spec+[(('@','6b','6c','7'),'cove',21)]
    override={'upper':284,'reverseAgain':21}
    whole=b.duel(b.bump(slots,override))
    g=whole['proof']['result']
    need(g==[654,654,654]and b.check_turn(whole['proof'])==whole['proof']['stats'],'product')
    v=whole12(237,base=738+157+g[0])
    price=v['bill']
    price['mid']=price['toK']+g[0]
    price['fork']=[price['first9']+x for x in price['segment']]
    need([v['upper_guard'],price['first6'],price['toK'],price['first9'],price['after9'],
          price['lower'],price['west'],price['gap']]==[2502,738,157,1549,[802,884],2351,2433,536],'payments')
    need(price['first6']+price['mid']==price['first9']and price['west']<v['upper_guard'],'safe')
    check={}
    for p in ('upper','reverseAgain','cove','wafer'):
        pay=b.bump(slots,override)
        check[p]=b.menu(b.build(pay,changes={p:dict(upper=266,reverseAgain=3,cove=15,wafer=0)[p]}))[0]
        need(check[p][0]<654,'unpriced '+p)
    check['plus2']=b.duel(b.bump(slots,dict(override,upper=286)))['proof']['result']
    need(check['plus2']==[655,656,655],'next')
    # Recheck the wide counts on the earlier arm, not just one witness.
    cert0=cert('arcade6')['walk']['other']
    need(cert0['minimum']>0,'bypass')
    short=[p for p,kind,c in cert0['rows'] if len(p)<=3 and kind!='wall']
    need({tuple(q)for q in short}=={('6a','6b','6c'),('s0','6b','6c')},'short')
    turns=[101+40+4*37+21,101+40+3*37+14+21,112+40+3*37+21]
    need(min(turns)>=284 and 1211+10*5<1269,'other')
    reset=146+26+min(1+33,37)
    need(reset>=204 and 137+26==163,'respawn')
    return dict(dfa=whole,checks=check,orbits=turns,restart=reset,**v)
if __name__=='__main__':
    print(pass6()['bill']);print(powered6());print(packages6()['arcs']);print(len(check_bays()['sigs']))
~~~~~~

<a id="src-corner6c-py"></a>
## corner6c.py

[回到本节](README.md)

~~~~~~python
"""Right-hand chamber in 6c. Seed every already-entered stance and phase."""
from riser6c import *
sys.path.insert(0,str(CN6.parent/'wafer8'))
import wafer
def cut6(n=28,w=30000,east=0,rem=0,sky=130,v=290):
    start=wafer.mass()
    start=su.overlay(start,[('x=28;x<=68;x++)for(int y=30;y<=60','x=172;x<=220;x++)for(int y=97;y<=101'),
        ('a.fresh(HI);',f'a.r={east or w};a.l={w};'),('a.wr[i]=a.wl[i]=HI;',f'a.wr[i]={east or w},a.wl[i]={w};'),
        ('a.u=290*YS;',f'a.u={v}*YS;')])
    z=ascent(n,v,mode=1,source=start)
    s=su.overlay(z.source,[
      ('a.u<=14400&&a.d<=14400&&a.d>=-14400','a.u<=17400&&a.d<=14400&&a.d>=-17400'),
      ('constexpr int heat=0*YS;',f'constexpr int heat={sky}*YS;'),
      ('return day<=0?heat:0;',f'return day<={rem}?heat:0;'),
      ('return day<=0+extra?heat:0;',f'return day<={rem}+extra?heat:0;')])
    return Scheme('corner',n,1,s)
if __name__=='__main__':
    for k in sys.argv[1:]:
        s=cut6(*map(int,k.split('_')))
        t=tryc('corner'+k,s,1)
        print([j for j in t.splitlines()if j.startswith('Goal')][:1])
~~~~~~

<a id="src-cove6-py"></a>
## cove6.py

[回到本节](README.md)

~~~~~~python
from corner6c import *
eaves6=CN6/'vault'
eaves6.mkdir(exist_ok=True)
def cove(n=22,mode=1):
    # All inherited non-special jumps have |rise|<=185. The 120
    # rebound is enclosed as a lease with floor 105 and ceiling 185.
    s=cut6(n,30000,0,0,0,290).source
    s=su.overlay(s,[('a.kick=0;','a.kick=11;'),('c.d=min(int(b.d),-n);','c.d=min(int(b.d),-(n==185*YS?105*YS:n));')])
    return Scheme('cove6',n,mode,s)
def covejob(k,phase='both',san=False):
    return go(k,cove(int(k[1:])),stamp6,None,eaves6,phase,san,timeout=510)
if __name__=='__main__':
    for k in sys.argv[1:]:
        if k[0]=='R':
            seq=tryc('edge'+k,cove(int(k[1:])),1)
            print([j for j in seq.splitlines()if j.startswith('Goal')][:1])
        else:covejob(k)
~~~~~~

<a id="src-docker6b-py"></a>
## docker6b.py

[回到本节](README.md)

~~~~~~python
"""Earliest affordable side delivery (X=2325) from either 6b aperture."""
from surveyB import *
def port_body(shape):
    # Follow all the way through horizontal, vertical and both corner corrections.
    # The map is a single real grid here. No dash-block or spring yet.
    s=widen6(shape.source)
    s=su.overlay(s,[
      ('void settle(int x,int y,int q,Sky a){\n    if(x>=213){early(x,y,q,a);return;}\n','void settle(int x,int y,int q,Sky a){\n'),
      ('if(x>=213){early(x,y,q,a);return;}','if(x>=330){early(x,y,q,a);return;}'),
      ('x<=212,"ceiling"', 'x<=329,"ceiling"'),
      ('if(x+hi>=213&&p.edge[h0][1]>=213)early(213,y,q,a);','if(x+hi>=330&&p.edge[h0][1]>=330)early(330,y,q,a);'),
      ('min({213,x+hi,','min({330,x+hi,'),
      ('if(b>=213){early(213,y,q,a);','if(b>=330){early(330,y,q,a);'),
      ('if(x>=213){early(x,f,q,a);return;}','if(x>=330){early(x,f,q,a);return;}'),
      ('    if(false){','    if(x>=213){early(x,y,q,a);return;}\n    if(false){')])
    return s
def storecurve(s,metric='right'):
    C=r'''static int wallet[9][5];
void early(int x,int y,int q,Sky a){
    int h=1408-y;
    int r=max({0,int(a.r),int(a.wr[0])});
    int l=max({0,int(a.l),int(a.wl[0])});
    int k=clamp((h-1296)/10,0,8);
    wallet[k][0]=max(wallet[k][0],r);wallet[k][1]=max(wallet[k][1],l);
    wallet[k][2]=max(wallet[k][2],x);
    wallet[k][3]=max(wallet[k][3],h);
    wallet[k][4]=max(wallet[k][4],int(a.u));
    if(history)gauge[9]=max(gauge[9],q);
    gauge[0]=max(gauge[0],r);
    gauge[1]=max(gauge[1],l);
    gauge[2]=max(gauge[2],x);
    gauge[3]=max(gauge[3],h);
    gauge[4]=max(gauge[4],int(a.u));
    if(a.charged)gauge[5]=max(gauge[5],r);
    if(h>=1350)gauge[6]=max(gauge[6],r);
    if(h>=1364)gauge[7]=max(gauge[7],r);
    gauge[8]=max(gauge[8],-h+1500);
}
'''
    s=between(s,'void early(int x,int y,int q,Sky a){','void census(',C)
    s=chan.inject(s,'        drive();',r'''        for(auto &row:wallet)fill(row,row+5,0);
        drive();
        for(auto &row:wallet)if(row[2]){
            cout<<"v "<<day;
            for(auto z:row)cout<<' '<<z;
            cout<<'\n';
        }''')
    return s
def spot6b(n,m=67,edge=1,peak=30000):
    z=brakeB(n,m,edge,peak,5000)
    return Scheme('spot',n,m,port_body(z))
def dock6(k,base=spot6b,pfx='dock'):
    z=base(*map(int,k.split('_')))
    z=Scheme('cost',z.ticks,z.mode,storecurve(z.source))
    t=probe(pfx+k,z,grid=sillmap,dest=CN6,hist=False,seconds=490)
    a=[list(map(int,t.split()))for t in t.splitlines()if t[0].isdigit()and int(t.split()[7])]
    print([[r[0]]+r[5:14]for r in a[:15:2]],flush=True)
if __name__=='__main__':
    for k in sys.argv[1:]:dock6(k)
~~~~~~

<a id="src-gateb-py"></a>
## gateB.py

[回到本节](README.md)

~~~~~~python
"""A/B cool aperture launch. Not required to have a specified previous amount of dash."""
from scopeB import *
def coolmass(which=0,peak=30000):
    # Highest nonzero horizontal or stored speed entry: g0+4 (horizontal correction).

    s=sillmass(which,peak,170)
    s=chan.inject(s,'        a.mark=0;\n        src->put(address(x,y,N', '''        bool head=y==(edge?161:97);
        bool next=y==(edge?162:98);
        if(head||next){
            auto v=a;v.mark=0;v.clk=1;
            if(!head){
                v.vy(0);
                for(int age=1;age<=10;age++){
                    v.clk=age;
                    src->put(address(x,y,R,v,0),v,0);
                    src->put(address(x,y,L,v,0),v,0);
                }
            }
            v.vx(0);v.zap();v.vy(240*YS);
            for(int age=1;age<=10;age++){
                v.clk=age;
                src->put(address(x,y,U,v,0),v,0);
                v.vy(0);src->put(address(x,y,T,v,0),v,0);
                v.vy(240*YS);
            }
            continue;
        }
        a.mark=0;
        src->put(address(x,y,N''')
    return s
def cooler(n=20,m=3,which=0,peak=30000):
    return sills(n,m,which,peak,170,body=coolmass(which,peak))
if __name__=='__main__':
    for k in sys.argv[1:]:
        trialB('split'+k,cooler(*map(int,k.split('_'))))
~~~~~~

<a id="src-gauge6-py"></a>
## gauge6.py

[回到本节](README.md)

~~~~~~python
"""Independent injections use simulator output only as one-step tests, never
as start states or as a coverage premise."""
from arrival6 import *
from collections import Counter
def lift6(x,x0,y0):
    n=max(0,m.S.clocks(x['varJumpTimer'])-1);boot=n and x['varJumpSpeed']in (-185,-120)
    # Preserve the exact speed and timer of the discontinuous vertical lease.
    if boot:
        x={**x,'varJumpTimer':0}
    b=m.S.real(x)
    if boot:b[31]=n
    b[0]-=x0;b[1]+=y0
    return b
def check_anchor6():
    tape=g.sim.expand(g.join(g.ROW))
    r=g.runs([dict(inputs=g.sim.compress(tape),time=True,stop_on_room=False)])[0]
    need(r['time']==2887*170000 and r['events'][-1][1:]==['cutscene','end_city'],'full')
    cache=read(CN6/'run-prior.json')
    ledger=[]
    for ind,room in enumerate(('6a','6b','6c'),7):
        p=read(m.game(room))['frame']-read(g.START)['frame']
        u=g.sim.expand(g.ROW[ind]);w=cache[ind-7]
        need(tape[p:p+len(u)]==u and r['frames'][p:p+len(u)]==w['frames'],'entry '+room)
        ledger.append([room,p,len(u),w['time']//170000])
    return ledger
def test_rows6(k):
    west=k=='6b'
    x0,y0,j,m0=(2112,1408,8,66) if west else (2320,1472,9,0)
    base=read(CN6/'run-prior.json')[j-7]
    keys=['','L','R','U','D','R,D','R,J','J','K','G','R,G','L,G','R,K','L,K','U,G',
          'R,G,K','L,G,K','R,G,J','L,G,J','U,Z','U,X','R,Z','L,Z','R,X','L,X',
          'L,U,X','R,U,X','R,D,X','L,D,X','R,D,Z','R,U,Z','R,X,J','R,G,U,J','U,X,J']
    a=g.sim.expand(g.ROW[j])
    times=[i//170000 for i in base['times']]
    jobs=[];order=[]
    for i in range(m0,len(a)):
        if i and times[i]==times[i-1]:continue
        for z,q in enumerate(dict.fromkeys([a[i],*keys])):
            jobs.append(dict(inputs=g.sim.compress(a[:i]+[q]),time=True,player=True,rows='last'))
            order.append((i,z,q))
    runs={};prev={};stat=Counter();segments=[]
    for ((i,z,q),r)in zip(order,m.bat(k,jobs),strict=True):
        d=times[i]
        need(r['time']==d*170000,'event scale')
        if r['stop']=='room':
            need(r['detail']==('6c'if west else '7'),'terminal')
            b=[213 if west else 276,95 if west else 21,0]+[0]*32
            stat['door']+=1
        elif r['stop']=='death':
            need(z,'control must stay alive');stat['hazard']+=1;continue
        else:
            need(r['stop']=='done','status')
            p=r['player']
            need(p['liftSpeedTimer']<=0,'no other lift')
            b=lift6(p,x0,y0)
            if west and (b[0]<32 or b[1]>180 or (b[0]<100 and b[1]>101) or (b[0]<125 and b[1]>165)):
                stat['outside']+=1;need(z,'cut');continue
            if not west and b[31]:stat['spring']+=1
        if not z:
            prev[d]=b;segments.append([i,d,*b[:3]])
        if not (before:=prev.get(d-1)):continue
        if before[7]>0 or before[11]>0:stat['track']+=1
        if before[31]:stat['hold']+=1
        t=[d,0,*before,*b]
        need(len(t)==72,'schema')
        runs.setdefault(tuple(t),[i,q])
    return dict(rows=list(map(list,runs)),cuts=list(runs.values()),control=segments,stats=dict(stat))
def build_film6():
    return dict(archive=check_anchor6(),rooms={k:test_rows6(k)for k in ('6b','6c')})
def explore_code(k,flag='keep'):
    if k=='6b':
        z=spot6b(55)
        s=chan.inject(m.probe_code(z.source),'if(w.y<=EV){','if(w.x>=213){')
    else:
        z=port6a(55)
        s=chan.inject(m.probe_code(z.source),'if(w.y<=EV){','if(w.y<=21){')
    if flag=='hold':s=chan.inject(s,'if(p.jump||p.high||p.half||(p.kick&127))','if(false)')
    if flag=='align':s=chan.inject(s,'if((q==F||q==R)&&y>py&&y<=py+6)','if(false&&y==py)')
    if flag=='drift':s=chan.inject(s,'if(a.ground||a.u<0||!overlay(x,f,1))','if(true)')
    if flag=='restore':s=chan.inject(s,'if(!t.poison&&b.clk>=6)a.charged=1;', 'if(false)a.charged=1;')
    if flag=='deposit':s=chan.inject(s,'val=max(val,w[0]);','val=val;')
    if flag=='bounce':s=chan.inject(s,'if(int py=bowl(x,y);py&&a.d>=0){','if(int py=bowl(x,y);false&&py&&a.d>=0){')
    return s,z.mode
def probe_rows6(k,tag,rows):
    s,b=explore_code(k,tag)
    fcn=harbor_grid if k=='6c' else sillmap
    with tempfile.TemporaryDirectory(dir=CN6)as f:
        d=Path(f);grid=d/'map';p=d/'tests'
        grid.write_bytes(fcn().encode())
        p.write_bytes(''.join(' '.join(map(str,[i,*v]))+'\n'for i,v in enumerate(rows)).encode())
        try:y=wsl(chan.hall.compile(d,s),grid,p,str(b),'full')
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            log=CN6/f'gauge-{time.time_ns()}.log'
            log.write_text(str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print(k,log.name,str(err.stderr)[:435]);raise
        a=y.strip().splitlines()[-1].split()
        got=list(map(int,a[1::2]))
        miss=[int(t.split()[1])for t in y.splitlines() if t.startswith('miss ')]
        print(k,tag,got,flush=True)
        if got[0]!=len(rows)or got[1]!=len(miss)or (got[1]==0)!=(tag=='keep'):
            log=CN6/f'gauge-{time.time_ns()}.log'
            log.write_text(y,encoding='utf8')
            print(log.name,y[:510],flush=True)
            raise ValueError([k,tag])
        return dict(count=got,miss=miss)
def gauge6(films=False,write=False,keys=('6b','6c'),more=True):
    f=CN6/'gauge.json'
    if films or write:keep(f,build_film6(),write and not f.exists())
    data=read(f)
    report={}
    for k in keys:
        tags=['keep']+((['drift','align']if k=='6b'else['bounce','hold','deposit'])if more else [])
        report[k]={t:probe_rows6(k,t,data['rooms'][k]['rows'])for t in tags}
    return dict(ledger=data['archive'],checks=report,sha256=sh(f))
if __name__=='__main__':
    gauge6('--films'in sys.argv,'--write'in sys.argv,tuple(k for k in sys.argv if k in ('6b','6c'))or ('6b','6c'),'--short'not in sys.argv)
~~~~~~

<a id="src-harbor6-py"></a>
## harbor6.py

[回到本节](README.md)

~~~~~~python
"""Future on 6c. Keep the genuine two spring triggers and both states of the dash brick."""
from hatch6 import *
def harbor_grid(t=None):return stamp6()
def harbor_bodies(v=670,h=1350,xmax=22,low=1299,hot=0):
    # For samples only. Room position x is X-2320.
    s=wafer.mass()
    s=su.overlay(s,[
        ('x=28;x<=68;x++)for(int y=30;y<=60;y++)',f'x=12;x<={xmax};x++)for(int y={1472-h};y<={1472-low};y++)'),
        ('a.fresh(HI);',f'a.fresh({v}*XS);'),('a.wr[i]=a.wl[i]=HI;',f'a.wr[i]=a.wl[i]={v}*XS;'),
        ('a.u=290*YS;',f'a.u={290 if hot else 170}*YS;'),
        ('a.high=14;a.kick=0;',f'a.high=14;a.kick=0;')])
    return s
def harbor6(z,entry):
    s=z.source
    s=between(s,'constexpr char entryType=', '#ifndef PROFILE',entry)
    s=between(s,'inline bool bouncing(', 'struct Meta{',r'''inline int bowl(int x,int y){
    if(x>=45&&x<=67&&y>=138&&y<=155)return 138;
    if(x>=157&&x<=179&&y>=154&&y<=171)return 154;
    return 0;
}
''')
    s=su.overlay(s,[('    for(int b=(y-h0+24)', '''    if(!blank&&x>-4&&x<28&&y>32&&y-h0<56)return true;
    for(int b=(y-h0+24)'''),
        ('if(x<85||y>211)return;','if(x<12||y>211)return;'),
        ('if(x<78)return;', 'if(x<7)return;'),('if(b<77)continue;', 'if(b<7)continue;'),
        ('max(g+1,1321)','max(g+1,1337)'),
        ('if(bouncing(x,y)&&a.d>=0){','if(int py=bowl(x,y);py&&a.d>=0){'),
        ('b.kick=11;', 'b.kick=(b.kick&128)+11;'),
        ('for(int t=152;t<=156;t++)','for(int t=py-1;t<=py+1;t++)'),
        ('    // A real obstruction', '''    if(!blank&&x==28&&s==-1&&y>32&&y<=66){
        Sky b=a;b.vx(120*XS);b.vy(120*YS);b.nojump();
        b.attack=b.i2=b.extra=b.refund=0;b.kick=128+9;
        swept(x,y,N,b);
    }
    // A real obstruction'''),
        ('    s.zeroY();\n    if(n>0){', '''    s.zeroY();
    if(!blank&&x<28&&f>=32&&f<=67){
        Sky b=s;b.vx(0);b.vy(120*YS);b.nojump();
        b.attack=b.i2=b.extra=b.refund=0;b.kick=128+9;
        use(b);emit(x,f,N,b);use(s);
    }
    if(n>0){''')])
    return s
def port6a(n=44,v=670,h=1350,m=0,hot=0,xmax=0,lo=1299):
    cap=xmax or max(12,4+howmany(n,v))
    z=hatch(n,500,0,m,hot)
    return Scheme('port6a',n,m,harbor6(z,harbor_bodies(v,h,cap,lo,hot)))
def testPort(k):
    a=port6a(*map(int,k.split('_')))
    return probe('harbor'+k,a,grid=harbor_grid,dest=CN6,seconds=415)
if __name__=='__main__':
    for k in sys.argv[1:]:testPort(k)
~~~~~~

<a id="src-hatch6-py"></a>
## hatch6.py

[回到本节](README.md)

~~~~~~python
"""Last east move beyond X=2404 into the low or high gap; origin (2320,-1472)."""
from cove6 import *
def howmany(n,v):
    if v>=5000:return 178
    return (v+59)//60+7
def hmass(v,height=0):
    a=wafer.mass()
    cond={
      0:'if(y<57||y>215)continue;',
      1:'if(y<137||y>215)continue;',
      2:'if(y<57||y>111)continue;',
      3:'if(y<97||y>111)continue;',
      4:'if(y<137||y>171)continue;'}[height]
    return su.overlay(a,[('x=28;x<=68;x++)for(int y=30;y<=60;y++){',f'x=85;x<={84+howmany(0,v)};x++)for(int y=57;y<=215;y++){{\n        {cond}'),
        ('a.fresh(HI);',f'a.fresh({v}*XS);'),('a.wr[i]=a.wl[i]=HI;',f'a.wr[i]=a.wl[i]={v}*XS;'),
        ('a.high=14;a.kick=0;', 'a.high=14;a.kick=11;')])
def hatch(n=40,v=750,band=0,mode=0,hot=False,launch=None):
    s=cove(n).source
    s=between(s,'constexpr char entryType=','#ifndef PROFILE',launch or hmass(v,band))
    s=between(s,'    if(y>101||x<172)return;', '    Meta &m=at(x,y);','''    if(x<85||y>211)return;
    req(x<=324&&y>=12,"headroom");
''')
    s=between(s,'    const int g=1472-y;', '    trans[2]++;',r'''    const int g=1472-y;
    int left=stopAt-day;
    if(x<172||g<1371){
        if(left<22)return;
        if(g>1370&&x<172&&1371+8*(left-22)<g)return;
    }
    if(max(g+1,1321)+5*left<1451)return;
    census(0,x);census(1,g-1255);
    if(x>=172)census(2,g-1255);
    if(a.charged)census(3,g-1255);
    if(x>=245)census(4,g-1255);
''')
    # 2488 (168) floor spring at 1312 (160); on contact allow both outcomes.
    s=su.overlay(s,[('inline bool bouncing(int,int){return false;}','inline bool bouncing(int x,int y){return x>=157&&x<=179&&y>=154&&y<=171;}'),
        ('for(int t=137;t<=139;t++)','for(int t=152;t<=156;t++)'),
        ('    if(x<10)return;','    if(x<78)return;'),('if(b<10)continue;','if(b<77)continue;')])
    if hot:
        s=su.overlay(s,[('constexpr int heat=0*YS;', 'constexpr int heat=130*YS;'),
            ('n+lease(n==160*YS?15:12)','n+(n==185*YS?0:lease(n==160*YS?15:12))')])
    return Scheme('hatch',n,mode,s)
def play6(k):
    sc=hatch(*map(int,k.split('_')))
    return probe('hatch'+k,sc,grid=stamp6,dest=CN6)
if __name__=='__main__':
    for k in sys.argv[1:]:play6(k)
~~~~~~

<a id="src-landing6-py"></a>
## landing6.py

[回到本节](README.md)

~~~~~~python
"""Embed all price panels as finite oriented demands. Filming is not a premise."""
from threads6 import *
fees6=[150,136,136,140,140,150,140,143,140,143,145,147]
def grid6c(k,j=204):
    # The emitter timestamps arrivals at the first playable 6c state.
    if k in ('still','paid'):
        return hot_tickets(j,1 if k=='still' else 2)
    return jet6c(j)
def jet6c(j):
    ns=[(32,6),(33,7),(32,8),(32,9),(30,10),(28,11)]
    s=gather6c([(f'rope{n}_67_{i}',fees6[i]) for n,i in ns],deadline=j,w=8)
    return shrink(s+[(173,1296,1378,35,1550)])
def hot_set(k,n,m):
    if k==1 or k==3:
        # Regular inherited hot and even the long unheated lease.
        a=bpanel(n,m,k)
        return Scheme('regular',n,m,a.source.replace('a.high=0;a.kick=11;', 'a.high=0;a.kick=14;'))
    if k==2:return cover6(n,m,2,350,241,240,0,14)
    if k<6:return bpanel(n,m,k)
    return rope(n,m,k)
def land_group(k,j=204):
    group,idx=k.split('_')
    if group in ('still','paid','old'):
        return issue6c(grid6c(group,j),j,int(idx),int(group!='still')),harbor_grid
    v=int(group)
    cls='still' if v in (0,1,2,5)else 'paid' if v<6 else 'old'
    T=fees6[v]
    z=hot_set(v,j-22-T,int(idx))
    return bind6(z,grid6c(cls,j),T,j),sillmap
if __name__=='__main__':billjobs(sys.argv[1:],land_group,'land')
~~~~~~

<a id="src-leaseb-py"></a>
## leaseB.py

[回到本节](README.md)

~~~~~~python
from gateB import *
def tagcode(s,limit):
    # Only the branch that really demands an outstanding WB handle.
    s=chan.inject(s, '            c.kick|=p.kick&128;',f'''            c.kick|=p.kick&128;
            if(n==160*YS){{
                c.r=cl(c.r,{limit}*XS);c.l=cl(c.l,{limit}*XS);
                if(c.r+c.l<0)continue;
                for(int i=0;i<4;i++){{
                    c.wr[i]=cl(c.wr[i],{limit}*XS);c.wl[i]=cl(c.wl[i],{limit}*XS);
                }}
            }}''')
    return s
def strictB(d=20,m=3,a=1,w=30000,n=800):
    z=cooler(d,m,a,w)
    return Scheme('slits',d,m,tagcode(z.source,n))
if __name__=='__main__':
    for k in sys.argv[1:]:
        trialB('bound'+k,strictB(*map(int,k.split('_'))))
~~~~~~

<a id="src-margin6-py"></a>
## margin6.py

[回到本节](README.md)

~~~~~~python
from arrival6 import *
def margin_member(key,n,m,v):
    if key==5:return cover6(n,m,1,v,290,290,0,10)
    if key==2:return cover6(n,m,2,v,241,240,0,14)
    if key==4:return cover6(n,m,2,v,290,290,4,14)
    if key==8:return pointer_bound(n,m,1243,1254,v,116,4)
    if key==9:return pointer_bound(n,m,1243,1263,v,116,4)
    if key==10:return pointer_bound(n,m,1228,1273,v,161,2)
    if key==11:return pointer_bound(n,m,1228,1275,v,161,0)
    raise ValueError(key)
def mport(k,j=204):
    key,m,v=map(int,k.split('_'))
    T=fees6[key]
    z=margin_member(key,j-22-T,m,v)
    return bind6(z,union6(key,j),T,j),sillmap
if __name__=='__main__':billjobs(sys.argv[1:],mport,'margin')
~~~~~~

<a id="src-marina-py"></a>
## marina.py

[回到本节](README.md)

~~~~~~python
"""Transfer by time-dependent, non-equivalent sets at X=2325. No cloning of early and later extrema."""
from harbor6 import *
from docker6b import *
import re
def pes(x,k):return (x+k-1)//k*k
def gather6c(inputs,first=119,deadline=205,w=16,h=0):
    rows=set()
    for name,base in inputs:
        raw=(CN6/(name+'.out')).read_text(encoding='ascii').splitlines()
        for ln in raw:
            if not ln.startswith('v '):continue
            d,r,l,x,y,u=map(int,ln.split()[1:]);d+=base
            # raw records assign by the containing band, h is padding in height
            lo=1296+min(8,(y-1296)//10)*10
            if d+21>=deadline:continue
            x=max(12,x-208)
            v=min(5000,pes((max(r,l)+5)//6+1,w))
            rows.add((d,lo,y+h,x,v))
    return shrink(sorted(rows))
def shrink(rows):
    out=[]
    for d,lo,hi,x,v in sorted(rows,key=lambda p:(p[0],p[1],-p[2],-p[3],-p[4])):
        if not any(t<=d and y<=lo<=hi<=z and X>=x and V>=v for t,y,z,X,V in out):
            out.append((d,lo,hi,x,v))
    return out
def draft(j=205):
    return gather6c([('dock45_67_1',135),('dock56_67_2',119)],deadline=j)
def text6c(s,rows,first):
    # Set up one virtual calendar vertex per day, disjoint from every physical phase.
    shift=s[s.index('        Sky a{};a.either();',s.index('void launch(){')):s.index('#ifndef PROFILE')].split('        }\n    }\n}\n}')[0]
    need(shift.endswith('src->put(address(x,y,T,b,0),b,0);\n'),'body')
    shift=re.sub(r'src->put\(address\(x,y,(\w),(\w),0\),\w,0\);',r'bank(x,y,\1,\2);',shift)
    need(shift.count('bank(')==12 and shift.count('555*XS')==2,'central')
    shift=su.overlay(shift,[('a.charged=c;a.freeX();a.freeY();','a.charged=1;a.zeroX();a.zeroY();'),
        ('a.grace=5;','a.grace=0;')]).replace('555*XS','p[4]*XS')
    table=',\n'.join('{%d,%d,%d,%d,%d}'%(d-first+1,lo,hi,x,v)for d,lo,hi,x,v in rows)
    last=max(r[0]for r in rows)-first+1
    z='''void issue(){
    constexpr int tickets[][5]={
'''+table+'''
    };
    for(const auto &p:tickets)if(day==p[0]){
        blank=false;
        for(int x=12;x<=p[3];x++)for(int y=1472-p[2];y<=1472-p[1];y++){
            blank=false;
            if(rock(x,y))continue;
'''+shift+'''        }
        }
    }
}
'''
    s=between(s,'void launch(){','#ifndef PROFILE','''void launch(){
    Sky credit{};credit.either();
    src->put(address(6,160,N,credit,0),credit,0);
}
''')
    s=chan.inject(s,'void bank(int x,int y,int q,Sky b){',f'''void issue();
void bank(int x,int y,int q,Sky b){{
    if(x==6){{
        if(day<{last})firstTab.put(address(6,160,N,b,1),b,parent);
        issue();return;
    }}''')
    s=chan.inject(s,'void drive(){',z+'void drive(){')
    s=chan.inject(s,'void horizontal(int x,int y,int q,Sky a){','''void horizontal(int x,int y,int q,Sky a){
    if(x==6){lastTab.put(address(x,y,q,a,2),a,parent);return;}''')
    s=chan.inject(s,'void vertical(int x,int f,int q,Sky a){','''void vertical(int x,int f,int q,Sky a){
    if(x==6){dst->put(address(x,f,q,a,0),a,parent);return;}''')
    return s
def issue6c(rows,j=205,m=0,hot=0):
    first=min(r[0]for r in rows)
    n=j-1-first
    need(n>21 and max(r[0]for r in rows)+21<j,'dates')
    s=port6a(n,555,1350,m,hot).source
    s=text6c(s,rows,first)
    return Scheme('Dates',n,m,s)
def walk6c(k,rows=None,tag='walk'):
    j,m,hot=map(int,k.split('_'))
    rr=rows if rows is not None else draft(j)
    z=issue6c(rr,j,m,hot)
    print(tag,k,'tenders',len(rr),min(rr),max(rr),flush=True)
    t=probe(tag+k,z,grid=harbor_grid,dest=CN6,seconds=510)
    return t
if __name__=='__main__':
    for k in sys.argv[1:]:walk6c(k)
~~~~~~

<a id="src-plate-lean"></a>
## Plate.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Chicane

structure Offer where
  date : Int
  loG : Int
  hiG : Int
  east : Int
  wallet : Int

def Accept (t : Offer) (day g x speed : Int) : Prop :=
  t.date ≤ day ∧ t.loG ≤ g ∧ g ≤ t.hiG ∧ x ≤ t.east ∧ speed ≤ t.wallet

-- Only the one-sided coverage implication is needed.
theorem ticket (t : Offer) (day g x speed v : Int)
    (fits : Accept t day g x speed)
    (suffix : t.loG ≤ g → g ≤ t.hiG → x ≤ t.east → speed ≤ t.wallet →
        204 ≤ t.date + v) : 204 ≤ day + v := by
  obtain ⟨price, low, high, pos, carry⟩ := fits
  have ok := suffix low high pos carry
  omega

theorem activate (day first d j v : Int)
    (start : first ≤ d) (atGate : day ≥ d)
    (cheap : day + v ≤ 203) (atCall : j = d-first+1) (next : v ≥ 1) :
    1 ≤ j ∧ j ≤ 203-first ∧ j + v - 1 ≤ 203-first := by omega

theorem calendar (n t day eft : Int) (early : t ≤ day)
    (exclusion : ∀ k, 0 ≤ k → k ≤ n → t + k + eft ≥ 204)
    (side : day > t+n → 204 ≤ day+eft) : 204 ≤ day+eft := by
  by_cases cut : day ≤ t+n
  · have valid := exclusion (day-t) (by omega) (by omega)
    omega
  · exact side (by omega)

theorem lastAffordable (t actual localDay v : Int) (before : t ≤ actual)
    (c : 21 ≤ v) (late : 182-t < localDay) : 204 ≤ actual + localDay + v := by omega

theorem decay (passed expiry a : Int)
    (pass : passed ≥ 33) (old : expiry ≤ 24)
    (slope : a ≤ 291-14*(passed-expiry)) : a ≤ 165 := by omega

theorem grip (r high : Int) (age : r ≤ 12)
    (press : high ≤ 1215000+r*4001) : high < 1264000 := by omega

theorem lastCharge (high s n : Int)
    (reset : 1 ≤ s) (ago : s ≤ 6) (days : n ≤ 12)
    (rise : high ≤ 1208000+2001+5000*(s-1)+4001*(n+1-s)) :
    high < 1264000 := by omega

theorem farCarry (high n : Int) (days : n ≤ 12)
    (touched : high ≤ 1158000 + 32000 + n*5000) : high < 1264000 := by omega

theorem lastThree (x t : Int) (low : 10 ≤ t) (age : t ≤ 12)
    (distance : x ≤ 2228+(13-t)*14) : x ≤ 2273 := by omega

theorem noStart (h k : Int) (needRise : 1255994 ≤ h)
    (steps : k ≤ 8) (start : h ≤ 1215000+k*5000) : False := by omega

theorem hotStep (h a b : Int) (rate : h ≤ 1215000+5000*a+4001*b)
    (window : a+b ≤ 9) :
    (1255994 ≤ h → 5 ≤ a) ∧ (1258995 ≤ h → 8 ≤ a) := by omega

theorem warmX (v m : Int)
    (first : m ≤ 5)
    (bound : 1000*v ≤ 1201*(325+41*m)) : v < 650 := by omega

theorem warmTwo (v m : Int)
    (first : m ≤ 2)
    (bound : 100*v ≤ 148*(325+41*m)) : v < 650 := by omega

theorem crossC (old cur : Int)
    (gap : old ≤ 1370) (step : cur ≤ old+5) (exitCond : 1371 ≤ cur) :
    1371 ≤ cur ∧ cur ≤ 1375 := by omega

theorem lateDelivery (e a c : Int) (toGate : 146 ≤ e) (settle : 26 ≤ a)
    (vertical : 34 ≤ c) : 204 ≤ e+a+c := by omega

theorem direct (t u v : Int) (ticketed : 204 ≤ t + u + v) :
    284 ≤ t+40+u+40+v := by omega

theorem detours (a b c : Int)
    (fare : 101 ≤ a) (v : 21 ≤ c)
    (extra : (4*37 ≤ b) ∨ (14+3*37 ≤ b) ∨ (112+3*37 ≤ a+b)) :
    284 ≤ a+40+b+c := by omega

inductive Walk (α : Type) (edge : α → α → Int → Prop) : α → α → Int → Prop where
  | init (s) : Walk α edge s s 0
  | last {s t v x y} : Walk α edge s t x → edge t v y → Walk α edge s v (x+y)

theorem lower {α : Type} (f : α → Int) (edge : α → α → Int → Prop)
    (directed : ∀ a b c, edge a b c → f b ≤ f a + c)
    (s t : α) (n : Int) (w : Walk α edge s t n) : f t ≤ f s + n := by
  induction w with
  | init => omega
  | last _ e p =>
    have ok := directed _ _ _ e
    omega

theorem total (first k vend east west : Int)
    (a : 738 ≤ first) (b : 157 ≤ k) (c : 654 ≤ vend)
    (d : 802 ≤ east) (e : 884 ≤ west) :
    2351 ≤ first+k+vend+east ∧ 2433 ≤ first+k+vend+west := by omega
~~~~~~

<a id="src-pockets6-py"></a>
## pockets6.py

[回到本节](README.md)

~~~~~~python
"""Cross-check the protected components using full chapter tile coordinates."""
from space6b import *
from wafer_geo import open8
import itertools
def box6():
    _,r,_,F=atlas()
    def geom(k):return [r[k][s]for s in ('x','y','width','height')]
    expected={'6a':[1616,-1216,392,192],'6b':[2008,-1384,320,288],'6c':[2328,-1456,320,180],
              '7z':[2008,-1584,320,200],'7':[2536,-1672,320,216],'7zb':[656,-1392,384,180],
              's0':[1688,-1528,320,232]}
    need(all(geom(k)==v for k,v in expected.items()),'adjacent cameras')
    for v in r.values():
        x,y,w,h=geom(v['name'])
        need(x+w<=2328 or x>=2648 or y>=-1207 or y+h<=-1276,'bottom pit')
    need(r['6b']['spawns']==[[2016,-1128],[2320,-1304],[2016,-1312]]
          and r['6c']['spawns']==[[2336,-1304]] and not r['6b']['triggers']and not r['6c']['triggers'],'spawns')
    V={'jumpThru','crumbleBlock','zipMover','refill','dashBlock','spikesUp','spikesDown','spikesLeft',
       'spikesRight','wire','spring','fakeWall'}
    actuators=[]
    for k in ('6b','6c'):
        for item in r[k]['entities']:
            t=item['type']
            need(t in V,'surprise')
            if t in ('spikesDown','spikesUp','spikesRight','spikesLeft','wire','fakeWall'):
                if t.startswith('spikes')and k=='6b':need(-item['y']<=1192,'board blockers')
                continue
            actuators.append([t,item['x'],item['y'],item.get('width',0),item.get('height',0),item.get('nodes',[])])
    need(sorted(actuators)==sorted([
        ['jumpThru',2024,-1288,16,0,[]],['jumpThru',2152,-1288,16,0,[]],
        ['jumpThru',2160,-1328,16,0,[]],['jumpThru',2032,-1128,32,0,[]],
        ['zipMover',2096,-1152,32,16,[[2160,-1152]]],
        ['zipMover',2216,-1160,40,16,[[2216,-1208]]],
        ['dashBlock',2320,-1440,24,24,[]],
        ['spring',2376,-1328,0,0,[]],['spring',2488,-1312,0,0,[]]
        ]),'geometry')
    def free(x,g,h=6):return open8(F,x,g,h)
    def require_wall(x0,x1,g0,g1):
        need(not any(free(x,g)for x in range(x0,x1+1)for g in range(g0,g1+1)),'mask '+str((x0,x1,g0,g1)))
    def band(x,lo,hi,h=6):return [g for g in range(lo,hi+1) if free(x,g,h)]
    barriers=[
     # West bay / left elbow / lower fill / right pocket
     [2109,2147,1307,1383],[2148,2163,1307,1327],[2173,2211,1307,1327],
     [2197,2211,1243,1327],[2229,2243,1227,1263],[2229,2324,1227,1227],
     # The last rise in 6c
     [2477,2491,1371,1455],[2541,2612,1371,1391],[2613,2644,1260,1456],
     [2492,2595,1451,1456]]
    for b in barriers:require_wall(*b)
    ltau=[]
    for g in [1307,1308,1309,1310,1311]:
        need([x for x in range(2144,2212)if free(x,g)]==list(range(2164,2173)),'left roof')
    for g in range(1243,1251):
        need([x for x in range(2212,2237)if free(x,g)]==list(range(2212,2229)),'right shaft')
    for g in range(1371,1376):
        need([x for x in range(2492,2645)if free(x,g)]==list(range(2492,2541)),'right cut')
    # The small overlaid left and right bays are part of the component.
    def inside(x,g):
        return (2144<=x and g>=1307)or (2212<=x and g>=1243)or (2237<=x and g>=1228)
    pop=[sum(inside(x,g)and free(x,g,h)for x in range(2144,2325)for g in range(1228,1384))for h in (6,11)]
    # Actual low lip. No clear column leads up to the high opening within 6b.
    for x in range(2319,2333):
        for h in (6,11):
            need(band(x,1276,1408,h)==list(range(1304,1377-h)),('E',x,h))
            if x<=2324:ltau.append([x,h,len(band(x,1276,1408,h))])
    # Earliest westward query from 6c. The same body must fit through
    # the seven adjacent columns and cannot emerge on the far side of s0.
    for x in range(2326,2333):
        need(band(x,1260,1450)==list(range(1304,1371))+list(range(1416,1435)),'paired')
    repay=[]
    for g in [*range(1304,1371),*range(1416,1435)]:
        w=max(x for x in range(2016,2332) if not free(x,g))
        repay.append([g,w+1])
    need(min(x for y,x in repay)>=2052,'no overshoot')
    # Left of expansion barrier remains the old room. Only X=2332 can be
    # forced by the 4px camera pad. Both hitboxes fit if they did before.
    for x in range(2325,2332):
        for g in range(1299,1379):
            for h in (6,11):
                if free(x,g,h):need(free(2332,g,h),'pad')
    for x in range(2380,2477):
        need(not any(free(x,g)for g in range(1451,1457)),'no earlier top')
    c=sorted({x for x in range(2332,2645)for g in range(1451,1457)if free(x,g)})
    need(c==list(range(2596,2613)),'ceiling portal')
    return dict(bounds=expected,entities=actuators,masks=barriers,region=pop,lip=ltau,
                west=repay,ceiling=c,
                tags=[hashlib.sha256(fn().encode()).hexdigest()for fn in (sillmap,harbor_grid)])
if __name__=='__main__':print(box6()['region'])
~~~~~~

<a id="src-pointer6-py"></a>
## pointer6.py

[回到本节](README.md)

~~~~~~python
from bb_tickets import *
def pointer_bound(n=22,m=67,low=1243,high=1263,v=5000,xmax=116,rem=4,vy=290):
    z=cover6(n,m,2,v,vy,290,rem,14)
    s=chan.inject(z.source,'for(int x=edge?100:52;x<=(edge?116:60);x++)',f'for(int x=100;x<={xmax};x++)')
    s=between(s,'      for(int y=edge?', '        if(rock(x,y))continue;',f'      for(int y={1408-high};y<={1408-low};y++){{\n')
    return Scheme('lastpointer',n,m,s)
def timeP():
    r=cert('arcade6')['movement']['lift']
    ans={}
    for entry in r[8:]:
        d=entry['day']
        p=entry['fee']+18
        for j in range(1,14):
            h1=entry['rows'][0]['reach'][j]//1000
            h2=min(entry['base'],1215)+5*j
            if min(h1,h2)<1243:continue
            ans[p+j]=max(ans.get(p+j,0),min(h1,h2))
    return ans
if __name__=='__main__':
    for k in sys.argv[1:]:dock6(k,pointer_bound,'thread')
~~~~~~

<a id="src-quay6-py"></a>
## quay6.py

[回到本节](README.md)

~~~~~~python
"""Demand-guided fee. Transfer picks a jointly covering box, never the Cartesian
product of charges from several later boxes."""
from steamB import *
from stream_no import *
berth=CN6/'receipts'
def cold_quay(j=204):
    return shrink(draft(j)+[(176,1296,1378,33,1450)])
def bind6(z,rows,T,j=204):
    # Instant exits before H or before the main vertical phase are far overflows,
    # newly witnessed heights/time tags are NOT paid in that case.
    demand=',\n'.join('{%d,%d,%d,%d,%d}'%(d-T,lo,hi,x,v)for d,lo,hi,x,v in rows)
    need(z.ticks==j-T-1-21,'span')
    s=chan.inject(z.source,'void early(int x,int y,int q,Sky a){',r'''void early(int x,int y,int q,Sky a){
    constexpr int rates[][5]={
'''+demand+r'''
    };
    int g=1408-y,xx=max(12,x-208),v=max({0,int(a.r),int(a.l),int(a.wr[0]),int(a.wl[0])});
    if(x>=213&&x<330)for(const auto& t:rates)
        if(t[0]<=day&&g>=t[1]&&g<=t[2]&&xx<=t[3]&&v<=6*(t[4]-1))return;''')
    return Scheme('quay',z.ticks,z.mode,s)
def pad6(k,j=204):
    rows=cold_quay(j)
    if k.startswith('bay'):
        return issue6c(rows,j,int(k[3:]or 3)),harbor_grid
    if k.startswith('A')or k.startswith('B'):
        arm=int(k[0]=='B')
        d=[135,119][arm]
        return bind6(spot6b(j-d-22,int(k[1:]or 67),1+arm),rows,d,j),sillmap
    raise KeyError(k)
def screen6(k,model=pad6,group='pay',cut=204):
    s,grid=model(k,cut)
    return probe(group+str(cut)+k,s,grid=grid,dest=CN6,seconds=515)
def billjobs(args,model=pad6,group='pay',cut=204):
    mode='test';san=False
    for k in args:
        if k in ('test','both','make','read','check'):mode=k;continue
        if k=='san':san=True;continue
        if k.startswith('J'):cut=int(k[1:]);continue
        if mode=='test':screen6(k,model,group,cut)
        else:
            s,grid=model(k,cut)
            stream_cut(berth,group+str(cut)+k,s,grid,mode,san)
if __name__=='__main__':billjobs(sys.argv[1:])
~~~~~~

<a id="src-riser6c-py"></a>
## riser6c.py

[回到本节](README.md)

~~~~~~python
"""Last mandatory ascent in 6c. Price disjoint starts, not known inlets."""
from pathlib import Path
import sys
sys.setrecursionlimit(max(6500,sys.getrecursionlimit()))
CN6=Path(__file__).resolve().parent
sys.path.insert(0,str(CN6.parent/'gantry12a'))
from verify_gantry_upper import *
# Origin (2320,-1472). x=172..220, f=97..101.
def stamp6(tag=None):return tile(2320,1472)
def ascent(n=33,v=240,w=30000,mode=1,source=None):
    s=air_gate(start=2911,heat=0,rem=0,n=n)
    s=between(s,'inline int boardAt(','inline bool lip(','inline int boardAt(int,int){return 310;}\n')
    s=between(s,'            // DashUpdate aligns','        }else normal(x,y', '            inDash(x,y,a,q,grace);\n')
    s=between(s,'void prepare(int x,int f,int q,Sky a){','// Unknown di', '''void prepare(int x,int f,int q,Sky a){
    settleSnap(x,f,q,a);
}
''')
    s=between(s,'    if(y>129)return;','    Meta &m=at(x,y);','''    if(y>101||x<172)return;
    req(x>=172&&x<=324&&y>=12,"ascent");
''')
    s=between(s,'    const int g=3040-y;','    trans[2]++;',f'''    const int g=1472-y;
    if(g+1+(stopAt-day)*{4 if v<=240 else 5}<1450)return;
    census(0,x);census(1,g-1370);
    if(x>=244)census(2,g-1370);
    if(a.charged)census(3,g-1370);
    if(x>=275)census(4,g-1370);
''')
    # A preceding hot speed is not a permanent lease. Broad at first.
    a=source or begin(2911+28,2915+28,x0=172,x1=220,up=v*60,veast=w,vwest=w)
    s=between(s,'constexpr char entryType=', '#ifndef PROFILE',a)
    return Scheme('ascent',n,mode,s)
def tryc(k,v,histmode=0):
    import gate_top12
    old=gate_top12.D0;gate_top12.D0=CN6
    try:return hist(k,v,histmode,grid=stamp6)
    finally:gate_top12.D0=old
if __name__=='__main__':
    tryc('slab',ascent(),1)
~~~~~~

<a id="src-scopeb-py"></a>
## scopeB.py

[回到本节](README.md)

~~~~~~python
from sills import *
import gate_top12
def tailB(sc,cap):
    s=su.overlay(sc.source,[('void early(int x,int y,int q,Sky a){',f'''void early(int x,int y,int q,Sky a){{
    if(max(int(a.wr[0]),int(a.r))<{cap}*XS)return;''')])
    return Scheme('tailB',sc.ticks,sc.mode,s)
def trialB(tag,sc,cap=5000,p=None,watch=1):
    old=gate_top12.D0;gate_top12.D0=CN6
    try:
        t=hist(tag,tailB(sc,cap),watch,p,seconds=220,grid=sillmap)
        print([j for j in t.splitlines()if j.startswith('Goal')])
    finally:gate_top12.D0=old
def pilotB(k):
    return trialB('hi'+k,sills(*map(int,k.split('_'))))
if __name__=='__main__':
    for k in sys.argv[1:]:pilotB(k)
~~~~~~

<a id="src-settling6-py"></a>
## settling6.py

[回到本节](README.md)

~~~~~~python
"""Independent prefix deadline: do not infer expiry from a successful billed run."""
from birth6 import *
fade6={0:17,1:13,2:13,5:17}
def export6(k):
    t=182-fees6[k]
    return full_board(k)if k in (2,4,5,8,9,10,11)else hot_set(k,t,67)
def age_panel6(k):
    q=export6(k)
    return Scheme('cooling',32-fade6[k],q.mode,q.source)
def age_job6(idx,phase='both',san=False):
    stream_cut(berth,'step'+str(idx),age_panel6(idx),sillmap,phase,san)
if __name__=='__main__':
    for k in sys.argv[1:]:age_job6(int(k))
~~~~~~

<a id="src-sills-py"></a>
## sills.py

[回到本节](README.md)

~~~~~~python
"""Trial upper aperture fixed points. Origin (2112,-1408)."""
from cove6 import *
import anchor_seal as seal
def sillmap(t=None):return tile(2112,1408)
def sillmass(which,peak=30000,v=240,endA=1311,endB=1247):
    ss=wafer.mass()
    loops=f"""for(int edge=0;edge<=1;edge++){{
      if({which}&&{which}!=edge+1)continue;
      for(int x=edge?100:52;x<=(edge?116:60);x++)
      for(int y=edge?{1408-endB}:{1408-endA};y<=(edge?165:101);y++){{"""
    ss=su.overlay(ss,[
        ('for(int x=28;x<=68;x++)for(int y=30;y<=60;y++){',loops),
        ('a.fresh(HI);',f'a.fresh({peak});'),('a.wr[i]=a.wl[i]=HI;',f'a.wr[i]=a.wl[i]={peak};'),
        ('a.u=290*YS;',f'a.u={v}*YS;')])
    return ss+'}\n'
def sills(n=0,mode=1,which=0,peak=30000,v=240,add='',body=None):
    s=fixed12()
    s=between(s,'inline int boardAt(', 'inline bool lip(','''inline int boardAt(int x,int y){
    if(x>=45&&x<=67&&y<=100)return 80;
    if(x>=37&&x<=59)return 120;
    return 304;
}
''')
    s=between(s,'    if((x>92&&x<116','    for(int b=(y-h0')
    s=between(s,'    if(y>240)return;', '    Meta &m=at(x,y);','''    if(x<52||y>165||(x<100&&y>101))return;
    req(y>=12&&x<=212,"ceiling");
''')
    s=between(s,'    const int g=2920-y;','    trans[2]++;',add)
    s=s.replace('421','213').replace('if(x<10)return;','if(x<40)return;').replace('if(b<10)continue;','if(b<40)continue;')
    s=between(s,'constexpr char entryType=','#ifndef PROFILE',body or sillmass(which,peak,v))
    s=pipe(s,0,0)
    return Scheme('sill',n,mode,s)
def runS(key,m,which=0,peak=30000):
    u=sills(0,m,which,peak)
    return seal.craft(key,u,210,sillmap,False,325,CN6)
if __name__=='__main__':
    for k in sys.argv[1:]:
        runS('test'+k,*map(int,k.split('_')))
~~~~~~

<a id="src-slack6-py"></a>
## slack6.py

[回到本节](README.md)

~~~~~~python
from carrier6 import *
backstop6={'cap':(2,5),'far':(4,8,9,10,11)}
def slack_sched(key,j=204):
    return extra_price(backstop6[key],j=j)
def last6(k,j=204):
    t,m=k.split('_')
    if t in backstop6:return issue6c(slack_sched(t,j),j,int(m),int(t=='far')),harbor_grid
    key=int(t)
    s=full_board(key,int(m),j)
    family=next(u for u,keys in backstop6.items()if key in keys)
    return bind6(s,shrink(union6(key,j)+slack_sched(family,j)),fees6[key],j),sillmap
if __name__=='__main__':billjobs(sys.argv[1:],last6,'last')
~~~~~~

<a id="src-space6b-py"></a>
## space6b.py

[回到本节](README.md)

~~~~~~python
"""Compute one compatible reply schedule for the stronger cost criterion.
These reports are proposals only. The proofs re-run the whole relation against
the final schedule, and canonical inputs are not consulted by the scheduler."""
from margin6 import *
def reserve_spec(key,m=67):
    rate=650 if key==5 else 400
    return (key,m,rate)
def full_board(key,m=67,j=204):
    idx,mode,v=reserve_spec(key,m)
    return margin_member(key,j-22-fees6[key],mode,v)
def spill_surface(key,m=67,j=204):
    name=f'wallet{key}_{m}'
    z=full_board(key,m,j)
    a=Scheme('report',z.ticks,z.mode,storecurve(z.source))
    return probe(name,a,grid=sillmap,dest=CN6,hist=False,seconds=510)
def surface(keys,source=67,j=204):
    return gather6c([(f'wallet{k}_{source}',fees6[k])for k in keys],deadline=j,w=8)
def extra_price(keys,source=67,j=204):
    have=union6(8,j)
    z=surface(keys,source,j)
    return shrink([p for p in z if not any(t<=p[0]and g<=p[1]and h>=p[2]and x>=p[3]and v>=p[4] for t,g,h,x,v in have)])
if __name__=='__main__':
    for k in sys.argv[1:]:spill_surface(int(k))
~~~~~~

<a id="src-steamb-py"></a>
## steamB.py

[回到本节](README.md)

~~~~~~python
from warm6 import *
def refine6b(n=36,m=67,edge=2,rem=0,peak=30000,regular=235,wall=330,hA=1310,hB=1246):
    s=springB(n,m,edge,peak,rem,130,regular,hA,hB).source
    s=tagcode(s,wall).replace('day>4','day>=1')
    # A second intake for strong post wallbounce jumps; every phase may carry
    # the reserve, but consuming it does not grant simultaneous unbounded X.
    entry=sillmass(edge,wall*6,290,1311,1247)
    a=entry[entry.index('    for(int edge='):].rstrip()[:-1]
    p=s.index('#ifndef PROFILE')
    i=s[:p].rstrip().rindex('}')
    return Scheme('steamB',n,m,s[:i]+a+'\n}\n'+s[p:])
if __name__=='__main__':
    for k in sys.argv[1:]:dock6(k,refine6b,'steam')
~~~~~~

<a id="src-stream-no-py"></a>
## stream_no.py

[回到本节](README.md)

~~~~~~python
"""When *no* event is expected, stream layer dimensions; use the unmodified
scalar proof verifier with the unique all-zero coloring. This is not an oracle:
it fails as soon as any physical row would require a positive label."""
from cove6 import *
import struct
def blank_code(s):
    return chan.inject(s.source,'        if(dst->z.empty()&&!recordArcs)break;','')
def stream_cut(dest,k,z,grid,phase='both',san=False,limit=510):
    out=dest/(k+'.entry.json')
    if phase in ('make','both'):
        need(not out.exists(),'old')
        dest.mkdir(exist_ok=True)
        src=blank_code(z)
        with tempfile.TemporaryDirectory(dir=dest.parent) as f:
            d=Path(f);r=d/'map'
            r.write_bytes(grid(z.tag).encode())
            t=time.monotonic()
            try:
                raw=wsl(chan.hall.compile(d,src),r,str(z.ticks),str(z.mode),'0',timeout=limit)
                need(raw.splitlines()[-1]=='excluded '+str(z.ticks),'positive '+raw.splitlines()[-1][:186])
                u=[list(map(int,line.split()[:5]))for line in raw.splitlines() if line[0].isdigit()]
                need(len(u)==z.ticks and u[0][1]>0,'days')
                body=raw[:raw.index('excluded ')]
                bits=bytearray()
                for i,ct,a,b,_ in reversed(u):
                    body+=f'V {i-1} {ct} 0 0 0 0\n'
                    for n in (b,a,ct):
                        bits+=struct.pack('<I',n)+bytes((n+7)//8)
                body+=f'root 0 {u[0][1]}\n'
                stats,_=chan.hall.lens(body,z.ticks)
                dat=dest/(k+'.out');tint=dest/(k+'.gz');mask=dest/(k+'.bin')
                for p in (dat,tint,mask):need(not p.exists(),p.name)
                mask.write_bytes(bytes(4*z.ticks));dat.write_bytes(body.encode())
                tint.write_bytes(gzip.compress(bits,compresslevel=2,mtime=0))
                meta=dict(**chan.header(z),incoming=None,stream=chan.hall.old.bodyhash(src),
                   producer=sh(dat),plain=hashlib.sha256(bits).hexdigest(),bits=sh(tint),projection=sh(mask),data=stats)
                keep(out,meta,True)
                print(k,'stream',round(time.monotonic()-t,1),stats['roots'],stats['peak'],flush=True)
            except Exception as err:
                r=dest/('fail-'+k+'-'+str(time.time_ns())+'.log')
                r.write_text(str(err)+'\n'+str(getattr(err,'stderr',''))+'\n'+str(getattr(err,'stdout',locals().get('raw'))),encoding='utf8')
                print('see',r.name,flush=True)
                raise
    if phase!='make':
        go(k,z,grid,None,dest,'check'if phase=='both'else phase,san,timeout=limit)
        return verified(dest,k,z)
def verified(dest,k,z):
    row=chan.row(dest,k,z)
    a=row['entry'];d=a['data'];r=d['roots']
    need(a['stream']==chan.hall.old.bodyhash(blank_code(z)),'stream')
    bits=gzip.decompress((dest/(k+'.gz')).read_bytes())
    need(d['first']==d['slots']==r[0]==r[2]==0 and r[1]>0,'positive bit')
    need(all(not any(bits[b:f])for b,f,n in chan.layers(bits,z.ticks)),'zero')
    need((dest/(k+'.bin')).read_bytes()==bytes(4*z.ticks),'mask')
    return row
if __name__=='__main__':
    k='pilot20'
    dir=CN6/'proof-demo'
    z=cove(20)
    stream_cut(dir,k,z,stamp6)
    for ext in ('out','gz','bin','checked.json'):
        need(sh(dir/(k+'.'+ext))==sh(eaves6/('c20.'+ext)),'original '+ext)
    print('identical c20')
~~~~~~

<a id="src-surveyb-py"></a>
## surveyB.py

[回到本节](README.md)

~~~~~~python
from brakeB import *
def widen6(s):
    # Include the two upper half-bays to the left and right of the gates.
    # X=2144..2163 g>=1307 / x>=2237 g>=1228.
    return su.overlay(s,[
        ('if(x<52||y>165||(x<100&&y>101))return;', '''
    if(x<32||y>180||(x<125&&y>165)||(x<100&&y>101))return;'''),
        ('if(x<40)return;','if(x<25)return;'),('if(b<40)continue;','if(b<25)continue;')])
def survey(z):
    s=widen6(z.source)
    s=between(s,'    terminal();\n    if(victory<0)', 'void census(','''    int v=max(int(a.r),int(a.wr[0]));
    int h=1408-y;
    gauge[0]=max(gauge[0],h);
    gauge[1]=max(gauge[1],v);
    gauge[2]=max(gauge[2],x);
    if(h>=1330)gauge[3]=max(gauge[3],v);
    if(h>=1350)gauge[4]=max(gauge[4],v);
    if(h>=1363)gauge[5]=max(gauge[5],v);
    if(a.charged)gauge[6]=max(gauge[6],v);
    gauge[7]=max(gauge[7],int(a.l));
    if(v>=6000)gauge[8]=max(gauge[8],h);
    gauge[9]=max(gauge[9],q);
}
''')
    return Scheme('survey',z.ticks,z.mode,s)
def profile6(k,shape=brakeB,sx='survey'):
    s=survey(shape(*map(int,k.split('_'))))
    t=probe(sx+k,s,grid=sillmap,dest=CN6,hist=False,seconds=440)
    a=[list(map(int,z.split()))for z in t.splitlines()if z[0].isdigit()and int(z.split()[5])]
    print([j[:1]+j[5:12]for j in a[::3]],flush=True)
if __name__=='__main__':
    for k in sys.argv[1:]:profile6(k)
~~~~~~

<a id="src-thermal-py"></a>
## thermal.py

[回到本节](README.md)

~~~~~~python
from quay6 import *
def cover6(n,m=67,edge=1,v=5000,vy=235,hot=0,rem=0,life=0,boost=130,sp=0,cap=0):
    p=235 if rem or vy>170 or hot else 170
    cold=hot==0
    lim=vy
    top=1306 if edge==1 else 1242
    dawn=top+max(4,(vy+59)//60)
    s=springB(n,m,edge,min(30000,v*6),rem,130,lim,dawn if edge==1 else 1311,dawn if edge==2 else 1247).source
    if dawn-top<5:
        z=sillmass(edge,30000,170)
        # Highest non-carrying case is a near-tie pure U, interdict no direction.
        z=between(z,'        a.mark=0;', '            b.vy(240*YS);', '''        for(int age=1;age<=10;age++){
            Sky b=a;b.clk=age;b.vx(0);b.zap();
''')
        b=z[z.index('    for(int edge='):].rstrip()[:-1]
        k=s[:s.index('#ifndef PROFILE')].rstrip().rindex('}')
        s=s[:k]+b+'\n}\n'+s[s.index('#ifndef PROFILE'):]
    # Heat on the initial handles only when activation is over.
    s=s.replace('day>4','day>=1')
    s=su.overlay(s,[
        ('a.high=14;a.kick=0;',f'a.high=14;a.kick={life};') if dawn-top==5 else
        ('a.high=14;a.kick=0;\n        a.u='+str(vy)+'*YS;',f'a.high=14;a.kick={life};\n        a.u={vy}*YS;'),
        ('constexpr int heat=130*YS;',f'constexpr int heat={boost}*YS;'),
        ('Sky c=b;c.u=max(int(b.u),n+lease(n==160*YS?15:12));c.d=min(int(b.d),-n);',f'''Sky c=b;
            int hot={hot}*YS;
            int ext={int(rem>0)}?lease(n==160*YS?15:12):0;
            c.u=max(int(b.u),n==185*YS?hot:n+ext);
            c.d=min(int(b.d),n==185*YS?-3150:-n);''')])
    if cap:s=tagcode(s,cap)
    if sp:
        s=chan.inject(s,'    for(int edge=0;', '    for(int edge=0;')if s.count('    for(int edge=0;')==1 else s
    return Scheme('thermal',n,m,s)
if __name__=='__main__':
    for k in sys.argv[1:]:dock6(k,cover6,'thermal')
~~~~~~

<a id="src-threads6-py"></a>
## threads6.py

[回到本节](README.md)

~~~~~~python
from pointer6 import *
def rope(n=32,m=67,k=6):
    # Force-then-coast suppliers.
    init,to,v,x,rest={
        6:(1243,1254,5000,116,4), # date >=140 through 142
        7:(1243,1263,5000,116,4), # date >=143
        8:(1243,1254,350,116,4),
        9:(1243,1263,350,116,4),
        10:(1243,1273,350,155,2), # >=145
        11:(1243,1275,350,155,0), # >=147
    }[k]
    if k>=8:return pointer_bound(n,m,init,to,v,x,rest)
    z=pointer_bound(n,m,init,to,v,x,rest)
    # No simultaneously fast vertical/large horizontal carry after the
    # last charge (a high WB would have erased the horizontal wallet).
    s=su.overlay(z.source,[('int hot=290*YS;', 'int hot=235*YS;'),
                              ('a.u=290*YS;', 'a.u=235*YS;'),
                              ('a.high=14;a.kick=14;','a.high=0;a.kick=14;')])
    return Scheme('xcharge',n,m,s)
if __name__=='__main__':
    for k in sys.argv[1:]:dock6(k,rope,'rope')
~~~~~~

<a id="src-tier6-py"></a>
## tier6.py

[回到本节](README.md)

~~~~~~python
"""Kinematic right sky cut in 6c. Compare stock, height and passage cost."""
from riser6c import *
def lip6(n,cap=5000,mode=1,gate=0,xlo=172,xhi=220,asp=240,heat=0,grace=5):
    z=ascent(n,240,mode=mode)
    s=between(z.source,'constexpr char entryType=', '#ifndef PROFILE',begin(
        2939,2943,x0=xlo,x1=xhi,up=asp*60,veast=cap*6,vwest=cap*6))
    s=s.replace('a.grace=5;',f'a.grace={grace};') if grace!=5 else s
    if gate==1:
        s=chan.inject(s,'for(int c=0;c<=1;c++)','for(int c=1;c<=1;c++)')
    if gate==2:s=chan.inject(s,'for(int c=0;c<=1;c++)','for(int c=0;c<=0;c++)')
    if gate==3:s=chan.inject(s,'for(int c=0;c<=1;c++)','for(int c=1;c<=1;c++)')
    if gate!=0:
        s=chan.inject(s,'if(q==U)w.vy(240*YS);','''if(q==U)w.vy(240*YS);
                if(q==U||q==T){if(c)continue;w.vx(0);w.zap();}''')
    if gate==3:s=between(s,'            for(int q:{U,B,L,T}', '        }\n    }\n}\n')
    return Scheme('tier6',n,mode,s)
def sel6(k):
    vals=list(map(int,k.split('_')))
    return lip6(*vals)
if __name__=='__main__':
    for k in sys.argv[1:]:
        z=sel6(k)
        a=tryc('tier'+k,z,1)
        print(next((s for s in a.splitlines()if s.startswith('Goal')),'excluded'),flush=True)
~~~~~~

<a id="src-verify-chicane-py"></a>
## verify_chicane.py

[回到本节](README.md)

~~~~~~python
"""Local, read-only by default. --arcs reviews all stage edges in one named panel."""
from chicane_bill import *
import argparse
pin_wafer='80635ce98c606903924273185b0c82d10b7d6ffda72c3a228f31eff85296e042'
def lineage6():
    f=waf8.WAF
    need(sh(f/'certificate.json')==pin_wafer,'wafer')
    v=cert('wafer8')
    for k,s in v['files'].items():need(sh(f/k)==s,'wafer source '+k)
    need(v['parents']==waf8.seal8() and v['geometry']==waf8.record8()and v['layers']==waf8.sets8(),'upstream')
    need(v['account']==json.loads(json.dumps(waf8.receipt8())),'port')
    parents={**v['parents'],'wafer8':pin_wafer}
    for k in ('arcade6','turn9','aqueduct','flume','tidelock','summit6b','shatter3b','spindle','escapement5','abutment'):
        parents[k]=sh(P/k/'certificate.json')
    source={k:sh(KB/(k+'.cs'))for k in ('Level','Player','Solid','Platform','DashBlock','Spring','Actor',
           'ZipMover','Spikes','FakeWall','JumpThru','MapData','Session')}
    seed=read(ROOT/'fork1/race_resume/result.json')
    need([seed[t]for t in ('map','side','slot','valid','completed','recorded_from_start','paid_game_ticks',
        'native_ticks_100ns','strict_target_met')]==['Celeste/1-ForsakenCity','A',14,True,True,True,2887,490790000,False],'upper')
    return parents,source
def evidence6():
    # Tables used to propose discharge weights. They are never exclusions by themselves.
    d=['dock45_67_1','dock56_67_2','thermal32_67_1_5000_235','thermal32_67_1_550_290_290_0_10']
    d+=['basin37_67_'+str(i)for i in range(1,5)]
    d+=['rope%d_67_%d'%q for q in [(32,6),(33,7),(32,8),(32,9),(30,10),(28,11)]]
    d+=[f'wallet{k}_67' for k in (2,4,5,8,9,10,11)]
    dx=[x+'.out' for x in d]+['gauge.json','run-prior.json','Chicane.lean','Plate.lean']
    dx+=sorted(z.name for z in CN6.glob('*.py'))
    return {k:sh(CN6/k)for k in dx}
def fail6():
    # These misses are not successful Celeste runs. They force additional offers.
    errs={'land2041_67':(1,25),'margin2045_67_650':(5,17),'margin2048_67_400':(8,17),'margin20411_67_400':(11,18)}
    out={}
    for name,(k,d)in errs.items():
        f,=berth.glob('fail-'+name+'-*.log')
        words=f.read_text(encoding='utf8').splitlines()[0].split()
        need(words[:3]==['positive','Goal',str(d)],name)
        xs,y,mode,ch,clk,r,l,u,dn,wr,wl=map(int,words[3:14])
        def admits(b):
            t,lo,h,x,v=b
            return t<=fees6[k]+d and lo<=1408-y<=h and max(12,xs-208)<=x and max(0,r,l,wr,wl)<=6*(v-1)
        old=grid6c('still') if k==1 else union6(k)
        new=union6(k) if k==1 else shrink(union6(k)+slack_sched('cap' if k==5 else'far'))
        chosen=next(q for q in new if admits(q))
        need(not any(map(admits,old))and admits(chosen),name)
        out[name]=[sh(f),xs,y,chosen]
    for x in ('out','gz','bin','checked.json'):
        need(sh(CN6/'proof-demo'/('pilot20.'+x))==sh(eaves6/('c20.'+x)),'stream alignment')
    return out
def verify6(write=False,films=False):
    f=CN6/'certificate.json'
    need(not(write and f.exists()),'sealed')
    up,source=lineage6()
    b=pass6();walls=box6();p=squish6();w=bill_gate6();h=powered6()
    tests=sample6.gauge6(films) if write or films else read(f)['controls']
    need(tests['sha256']==sh(CN6/'gauge.json'),'bench signature')
    for key,arr in [('6b',[0,42,8]),('6c',[0,8,49,14])]:
        need([o['count'][1]for o in tests['checks'][key].values()]==arr,'scope')
    samples=fail6();sig=check_bays();res=packages6()
    need(res['arcs']==8598516746 and sum(map(len,sig['slots'].values()))==279,'panels')
    ln=chan.panes.proofs(write,CN6,'Plate.lean','Chicane')
    v=dict(parents=up,cs=source,files=evidence6(),walls=walls,wiggle=p,heat=w,vertical=h,bench=samples,controls=tests,
         offers=sig,layers=res,logic=ln,gameAdvanced=False,**b)
    keep(f,json.loads(json.dumps(v)),write)
    print('Chicane',b['raw'],b['bill']['gap'],res['arcs'],len(ln),sh(f),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for t in ('write','films','sanitize'):p.add_argument('--'+t,action='store_true')
    p.add_argument('--arcs')
    t=p.parse_args()
    if t.arcs:
        need(not (t.write or t.films),'standalone')
        for name,dir,k,z,grid in tasks6():
            if name!=t.arcs:continue
            if name=='top':go(k,z,grid,None,dir,'read',t.sanitize,timeout=510)
            else:stream_cut(dir,k,z,grid,'read',t.sanitize)
            break
        else:raise KeyError(t.arcs)
    else:verify6(t.write,t.films)
~~~~~~

<a id="src-warm6-py"></a>
## warm6.py

[回到本节](README.md)

~~~~~~python
from marina import *
def springB(n,m=67,edge=2,peak=30000,rem=10,lease=130,wy=290,hA=1311,hB=1247):
    z=sills(n,m,edge,peak,wy,body=sillmass(edge,peak,wy,hA,hB))
    s=su.overlay(z.source,[('a.u<=14400&&a.d<=14400&&a.d>=-14400','a.u<=17400&&a.d<=14400&&a.d>=-17400'),
      ('constexpr int heat=0*YS;',f'constexpr int heat={lease}*YS;'),
      ('return day<=0?heat:0;',f'return day<={rem}?heat:0;'),
      ('return day<=0+extra?heat:0;',f'return day<={rem}+extra?heat:0;')])
    # No delayed directional loss on first four updates until the actual
    # stationary prefix is proved for each gate.
    return Scheme('warm6',n,m,port_body(Scheme('hot',n,m,s)))
if __name__=='__main__':
    for k in sys.argv[1:]:dock6(k,springB,'puff')
~~~~~~

<a id="src-warmbasin-py"></a>
## warmBasin.py

[回到本节](README.md)

~~~~~~python
"""Separate cold, mixed and inherited strong carriers. Positions are only proposed
inlets until the cut argument has been checked."""
from thermal import *
def bpanel(n=30,m=67,k=1):
    # B1,B3 unlimited X, old regular jump or spike cancellation.
    # B2,B4 speed from an earlier wallbounce, any remaining lease.
    if k==0:z=cover6(n,m,1,5000,235)
    if k==5:z=cover6(n,m,1,550,290,290,0,10)
    if k==1:z=cover6(n,m,2,5000,185,185,0,11)
    if k==2:z=cover6(n,m,2,350,240,240,0,14)
    if k==3:z=cover6(n,m,2,5000,235,235,4,11)
    if k==4:z=cover6(n,m,2,350,290,290,4,14)
    if k in (1,3):
        s=z.source.replace('a.high=14;', 'a.high=0;')
        # life replaces any heat at entry; 160-term only reappears
        # after an actual new pure vertical or attack launch.
        z=Scheme('sun',n,m,s)
    return z
def by4(n,m,k):
    return bpanel(n,m,k)
if __name__=='__main__':
    for k in sys.argv[1:]:dock6(k,by4,'basin')
~~~~~~
