# portico6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Portico.lean](Portico.lean)

- [port_arch.py](#src-port-arch-py)
- [port_bill.py](#src-port-bill-py)
- [port_bury.py](#src-port-bury-py)
- [port_clean.py](#src-port-clean-py)
- [port_clear.py](#src-port-clear-py)
- [port_curve.py](#src-port-curve-py)
- [port_east.py](#src-port-east-py)
- [port_epsilon.py](#src-port-epsilon-py)
- [port_field.py](#src-port-field-py)
- [port_final.py](#src-port-final-py)
- [port_finance.py](#src-port-finance-py)
- [port_grade.py](#src-port-grade-py)
- [port_hatch.py](#src-port-hatch-py)
- [port_memo.py](#src-port-memo-py)
- [port_mixed.py](#src-port-mixed-py)
- [port_nudge.py](#src-port-nudge-py)
- [port_offers.py](#src-port-offers-py)
- [port_oracle.py](#src-port-oracle-py)
- [port_pass.py](#src-port-pass-py)
- [port_play.py](#src-port-play-py)
- [port_profile.py](#src-port-profile-py)
- [port_propose.py](#src-port-propose-py)
- [port_run.py](#src-port-run-py)
- [port_scope.py](#src-port-scope-py)
- [port_slip.py](#src-port-slip-py)
- [port_threshold.py](#src-port-threshold-py)
- [port_total.py](#src-port-total-py)
- [port_wall.py](#src-port-wall-py)
- [port_west.py](#src-port-west-py)
- [port_wings.py](#src-port-wings-py)
- [portico.py](#src-portico-py)
- [Threshold.lean](#src-threshold-lean)
- [verify_portico.py](#src-verify-portico-py)

<a id="src-port-arch-py"></a>
## port_arch.py

[回到本节](README.md)

~~~~~~python
"""Last S (or final release), upwards. Prices here are suffixes only.
Before S all x, inventory, grace, q and old wall loans are deliberately wide.
Ages carry over. Do not apply to any route with a paid vertical action.
"""
from portico import *
def stoneP(_=None):return tile(1960,1360)
def upstairsP(s):
    s=between(s,'inline int boardAt','inline bool lip(',r'''inline int boardAt(int x,int y){
    if(x>=61&&x<=83)return 72;
    if(x>=189&&x<=211&&y>=58)return 72;
    if(x>=197&&x<=219)return 32;
    return 310;
}
''')
    # For the high western release and the head question all actual bodies
    # before the last step have g >= 1211. Omit the lower field.
    s=between(s,'    if(y>=240||x<20)return;','    Meta &m=at(x,y);',r'''    if(y>149||x<52)return;
    req(y>=6,"vertical margin");
''')
    s=su.overlay(s,[('m.poison||(x>=61&&x<=99&&y>=169&&y<=170)','m.poison'),
        ('if(x<14)return;','if(x<46)return;'),('if(b<12)continue;','if(b<46)continue;'),
        ('&&py!=168',''),
        ('        if(x>=61&&x<=99&&f>168&&f<=183)settleSnap(x,f,q,m);','')])
    return s
def headsP(kind='S',limit=5000):
    regions={'S':(52,364,1211,1215),'W':(52,57,1211,1258),
             'L':(52,148,1211,1215),'E':(149,364,1211,1215)}
    x0,x1,g0,g1=regions[kind]
    b=wafer.mass().replace('a.u=290*YS','a.u=170*YS')
    b=b.replace('HI',str(limit*6))
    return chan.inject(b,'for(int x=28;x<=68;x++)for(int y=30;y<=60;y++){',
        f'for(int x={x0};x<={x1};x++)for(int y={1360-g1};y<={1360-g0};y++){{')
def archP(goal='A',kind='S',n=32,limit=5000,m=64):
    t={'A':'y<=53','cA':'(x>=184&&y<=53)||y<=28','B':'(x>=252&&y<=117)||y<=53'}[goal]
    s=upstairsP(stream(n).source)
    s=chan.inject(s,'    if(false){',f'    if({t}){{')
    s=between(s,'    int n=stopAt-day;', '    trans[2]++;',r'''    const int g=1360-y;
    census(0,g-1200);census(1,x);
    if(x>=184)census(2,g-1200);
    if(x>=252)census(3,g-1200);
    if(a.charged)census(4,g-1200);
    if(y>LOWCUT+5*(stopAt-day))return;
'''.replace('LOWCUT','117'if goal=='B'else '77'))
    s=between(s,'constexpr char entryType=', '#ifndef PROFILE',headsP(kind,limit))
    return Scheme('uptown',n,m,s)
def spotP(name):
    q,k,n,v,m=name.split('.')
    z=archP(q,k,int(n),int(v),int(m))
    probe('arch.'+name,z,grid=stoneP,dest=UP,seconds=322,hist=True)
if __name__=='__main__':
    for y in sys.argv[1:]:spotP(y)
~~~~~~

<a id="src-port-bill-py"></a>
## port_bill.py

[回到本节](README.md)

~~~~~~python
"""Costed aperture questions. Monitor west burial separately. Without
clamping into rock the actual final wall check just zeros horizontal motion.
We allow additional clamps in the main question."""
from port_threshold import *
def primaryP(arm,n=0,m=64,monitor=0):
    rows=finalRows();first=min(t[0]for t in rows)
    n=n or {'A':144,'B':128}[arm]
    z=plateP(rows,arm,n,m,False)
    s=chan.inject(z.source,'    if(g>=1324||x>=365)return;', '''    if(g>=1324||x>=365)return;''')
    s=chan.inject(s,'            census(9,g-1000);',f'''            census(9,g-1000);
            if(day+{first}<121||g>1266||q==F||a.wr[0]>170*XS||a.r>0){{
                early(x,y,q,a);return;
            }}''')
    if monitor==1:
        s=chan.inject(s,'    if(ac){'if arm=='A'else'    if(bc){','    if(false){')
    if monitor==2:s=chan.inject(s,'||a.r>0','')
    if monitor==3:s=chan.inject(s,'||a.wr[0]>170*XS||a.r>0','')
    if monitor==4:s=chan.inject(s,'||q==F||a.wr[0]>170*XS||a.r>0','')
    return Scheme('main',z.ticks,z.mode,s)
def tasteP(arg):
    c,n,m,t=arg.split('.')
    s=primaryP(c,int(n),int(m),int(t))
    o=probe('main.'+arg,s,grid=corridorP,hist=True,dest=UP,seconds=473)
    reportF(o)
if __name__=='__main__':
    for a in sys.argv[1:]:tasteP(a)
~~~~~~

<a id="src-port-bury-py"></a>
## port_bury.py

[回到本节](README.md)

~~~~~~python
"""Two first/last clamp probes.  A late *last* clamp is independent of
speed. Earlier burial is tested by a release chart with recurrence."""
from port_pass import *
def birthP(s):
    # Include an already prepared person. The wrapper places this copy
    # at the input of the horizontal phase; it does not represent an update.
    s=chan.inject(s,'void bank(int x,int y,int q,Sky b){',r'''void bank(int x,int y,int q,Sky b){
    if(day==1){
        for(int on:{0,1}){
            Sky a=b;a.ground=on;firstTab.put(address(x,y,q,a,1),a,parent);
        }
    }''')
    return s
def guardP(arm,age,v=325,m=0,gate=129):
    body=arm[0];late=arm[1]=='L'
    s=freeP(archP('cA','W',age,v,m).source)
    # For late recovery select the LAST clamp, do not use its
    # possible continuation on the next encounter with x<52.
    if not late:
        s=su.overlay(s,[('    if(x<46)return;',r'''    req(x>=10,"west sweep");'''),('if(b<46)continue;','req(b>=10,"west crash");')])
        s=chan.inject(s,'    if(x+hi>=405','    req(x+lo>=9||p.edge[h0][0]>=9,"west body");\n    if(x+hi>=405')
        s=chan.inject(s,'    if(y>149||x<52)return;',f'''    if(y>149)return;
    if(x<52){{
        if(day+121>={gate})return;
        if((a.leg&&!at(x,y).in[1]&&at(52,y).in[1])||(a.i1&&!at(x,y).in[0]&&at(52,y).in[0])){{
            census(7,1360-y-1200);
            if(1360-y>1266||q==F||a.wr[0]>170*XS||a.wl[0]>170*XS){{
                early(x,y,q,a);return;
            }}
        }}
        if(at(x,y).in[1])a.leg=0;
        if(at(x,y).in[0])return;
        x=52;a.freeX();if(q!=F)a.vx(0);
    }}''')
    s=chan.inject(s,'    if((x>=184&&y<=53)||y<=28){', '''    if(y<16&&stopAt-day<6)return;
    if(y<16||'''+('(x>=204&&x<=212&&y>=49&&y<=53)'if body=='A'else'(x>=252&&y<=117)')+'){')
    s=chan.inject(s,'    if(y>77+5*(stopAt-day))return;',('    if(y>77+5*(stopAt-day))return;'if body=='A'else''))
    # Pure W (no vertical loans) after last S.
    return Scheme('handoff',age,m,birthP(s))
def bothP(arm,n=0,m=64):
    z=priceY(arm,n or (144 if arm=='A'else 128),m)
    return Scheme(z.tag,z.ticks,m,chan.inject(z.source,'||a.wr[0]>170*XS','||a.wr[0]>170*XS||(day+102<129&&a.wl[0]>170*XS)'))
def studyP(arg):
    k,n,v,m=arg.split('.')
    z=guardP(k,int(n),int(v),int(m))
    return probe('medical.'+arg,z,grid=stoneP,hist=True,dest=UP,seconds=359)
if __name__=='__main__':
    for q in sys.argv[1:]:studyP(q)
~~~~~~

<a id="src-port-clean-py"></a>
## port_clean.py

[回到本节](README.md)

~~~~~~python
"""Rollback temporal discounts on opposite-sign WSR in 6b.
A control supplied at absolute day 115 cannot age by 115-102
inside the waiting vertex. All left clamps count as potential zeroes."""
from port_bill import *
def freeP(s):
    need(s.count('day>4')==2,'two opposite discounts')
    return s.replace('day>4','day>500')
def priceY(arm,n,m,l=4):
    z=primaryP(arm,n,m,2)
    s=freeP(z.source)
    s=chan.inject(s,'g>=1324&&stopAt-day>=4','g>=1324&&stopAt-day>='+str(l))
    return Scheme(z.tag,z.ticks,z.mode,s)
def queryY(k):
    arm,n,m,l=k.split('.')
    z=priceY(arm,int(n),int(m),int(l))
    f=probe('clean.'+k,z,grid=corridorP,hist=True,dest=UP,seconds=319)
    reportF(f)
def signalY(k):
    idx,h,n,key,sty,k0=k.split('.')
    z=pairP(75,int(n),int(sty))
    s=chan.inject(freeP(z.source),'if(vx||(hx&&day<8)){','if(vx||(hx&&day<'+str(int(h)-102)+')){')
    s=chan.inject(s,'!reach(7-day,132)','!reach('+str(int(h)-103)+'-day,132)')
    p=UP/(k0+'.bin')if k0!='_'else None
    r=trialsH(idx,z.ticks,z.mode,s,lens=True,prior=p,folder=UP,footprint=corridorP())
    reportF(r)
if __name__=='__main__':
    for q in sys.argv[1:]:
        if q[0]in 'AB':queryY(q)
        else:signalY(q)
~~~~~~

<a id="src-port-clear-py"></a>
## port_clear.py

[回到本节](README.md)

~~~~~~python
"""Counterexample-guided pre-contact coverage for the western slab.
Clear it before referring to ANY dynamics inside a solid. Use no sign prior."""
from port_nudge import *
def splitP(s,k):
    if k==0:return s
    opts=[None,r'''    if(x<=101){
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(min(59,max(0,(int(a.l)+59)/60)))<<42;
        key|=K(a.l<0?2:a.r<0?1:0)<<31;
        key|=K(a.d>=0)<<59;
    }''',r'''    if(x<=130){
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(min(127,max(0,(int(a.l)+29)/30)))<<42;
        key|=K(a.l<0?2:a.r<0?1:0)<<31;
        key|=K(min(11,int(a.clk)))<<37;
        key|=K(bool(a.attack))<<59;
        key|=K(a.wl[0]>0)<<60;
        key|=K(a.d>=0)<<61;
        key|=K(a.bx/600)<<50;
    }''',r'''    if(x<=160){
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(min(255,max(0,(int(a.l)+11)/12)))<<42;
        key|=K(a.l<0?2:a.r<0?1:0)<<31;
        key|=K(min(11,int(a.clk)))<<37;
        key|=K(bool(a.attack))<<59;
        key|=K(a.wl[0]>0)<<60;
        key|=K(a.d>=0)<<61;
        key|=K(min(31,int(a.bx)/128))<<50;
        key|=K(bool(a.jump||a.half))<<58;
    }''']
    return chan.inject(s,'    if(day<=6)key|=',opts[k]+'\n    if(day<=6)key|=')
def squareP(n=128,sty=0):
    z=wallP('B',n,64,n+1,0,1)
    s=chan.inject(z.source,'    if(bc){','    if(false){')
    s=chan.inject(s,'    if(g>=1324||x>=365)return;',r'''    if(g>=1324){early(x,y,q,a);return;}
    if(x>=365)return;''')
    return Scheme('first',z.ticks,64,splitP(s,sty))
def cubeP(k):
    n,i=map(int,k.split('.'))
    z=squareP(n,i)
    p=UP/f'box{n}.{i-1}.bin'if i else None
    return trialsH('box'+k,z.ticks,z.mode,z.source,lens=True,prior=p,folder=UP,footprint=corridorP())
if __name__=='__main__':
    for k in sys.argv[1:]:cubeP(k)
~~~~~~

<a id="src-port-curve-py"></a>
## port_curve.py

[回到本节](README.md)

~~~~~~python
"""Spatial price profiles in the narrow side seam. The pilot uses daywise
classes only as hypotheses to be challenged by all 6a roots later."""
from port_field import *
def seedP(s,rows,day0):
    z=startP(2012,1128,1130,'all',5000)
    body=z[z.index('        Sky a{};'):].split('        }\n    }\n}\n}')[0]
    need(body.count('src->put(')==12,'fan')
    body=body.replace('a.charged=c;','a.charged=1;').replace('30000','(p[4]*XS)')
    body=re.sub(r'src->put\(address\(x,y,(\w),(\w),0\),\w,0\);',r'bank(x,y,\1,\2);',body)
    need('src->put'not in body and body.count('p[4]')==2,'power')
    table=',\n'.join('{%d,%d,%d,%d,%d}'%(t-day0+1,lo,hi,x-1960,v)for t,lo,hi,x,v in rows)
    launch='''constexpr char entryType='P';
void launch(){
    Sky u{};u.either();src->put(address(6,160,N,u,0),u,0);
}
void purchase(){
    constexpr int terms[][5]={
'''+table+'''};
    for(auto &p:terms)if(p[0]==day){
      for(int x=52;x<=p[3];x++)for(int y=1336-p[2];y<=1336-p[1];y++){
        blank=false;
        if(rock(x,y))continue;
'''+body+'''
        }
      }
    }
}
'''
    s=between(s,'constexpr char entryType=','#ifndef PROFILE',launch)
    return waitseed(s,max(t[0]for t in rows)-day0+1,'purchase')
def roughP(k):
    simple=[(101,1171,505),(102,1183,570),(103,1185,651),(104,1193,687),(105,1196,687),(106,1199,687),(107,1202,687),(108,1203,687),(109,1204,723)]
    if k=='p':
        r=[(t,1128,min(1210,h+5),2023,min(1124,int(v*1.202+1)))for t,h,v in simple]
        r+=[(110,1128,1210,2023,1124)]
    elif k=='q':
        r=[]
        for t,h,v in simple+[(110,1207,730),(111,1208,740),(112,1210,750),(113,1210,780),(114,1210,800)]:
            r.append((t,1128,1138,2012+max(2,int(v/60)-5),int(v*1.201+1)))
            r.append((t,1139,1178,2015,min(v,500)+1))
            if h+4>=1179:r.append((t,1179,min(1210,h+5),2013,min(v,396)+1))
        r.append((115,1128,1210,2023,1124))
    elif k=='r':
        r=[(103,1128,1140,2013,500),(106,1128,1140,2015,640),(109,1128,1140,2016,690),
           (103,1141,1166,2012,390),(104,1167,1178,2012,330),(106,1179,1194,2012,305),
           (108,1195,1204,2012,230),(111,1205,1210,2012,250),
           (114,1141,1210,2014,430),(118,1128,1210,2023,1124)]
    else:raise KeyError(k)
    return r
def connectP(rows,goal,end,m=64):
    day0=min(u[0]for u in rows)
    rows=[a for a in rows if a[0]<end]
    n=end-day0
    s=sectionP(moveP(stream(n).source),goal,dict(A=1284,B=1243).get(goal,0))
    s=chan.inject(s,'    bool hx=x>=132',f'    if(g>=1211 && {day0}+day<112)return;\n    bool hx=x>=132')
    s=seedP(s,rows,day0)
    return Scheme('pilot',n,m,s)
def billP(arg):
    k,g,n,m=arg.split('.')
    rows=roughP(k)
    z=connectP(rows,g,int(n),int(m))
    f=probe('curve.'+arg,z,grid=corridorP,hist=False,dest=UP,seconds=396)
    print('day0',min(t[0]for t in rows));reportF(f)
if __name__=='__main__':
    for v in sys.argv[1:]:billP(v)
~~~~~~

<a id="src-port-east-py"></a>
## port_east.py

[回到本节](README.md)

~~~~~~python
"""Expand a true seam instead of pricing a prior touch. Compare R(n,C):
minimum date by class of transfer, and q, mark, direction and credit.
Pilots here do not alone certify a lower bound."""
from port_memo import *
def dockP(s):
    s=su.overlay(s,[
        ('W=432','W=452'),
        ('if(x>=405){early(x,y,q,a);return;}\n    if(y>=240', '''if(x>=405){
        req(x<=435&&y>5,"endpoint");
        if(y>=38)early(x,y,q,a);
        if(y>=43)return;
        // EnforceBounds: possible over-height; cancel X (F0
        // retains beforeDashSpeed), zero X not implied for X credit.
        x=404;a.freeX();if(q!=F)a.vx(0);
    }
    if(y>=240'''),
        ('if(x>=405){early(x,y,q,a);return;}','req(x<431,"before vertical");'),
        ('if(x+hi>=405&&p.edge[h0][1]>=405)early(405,y,q,a);','req(x+hi<431||p.edge[h0][1]<431,"long transfer");'),
        ('min({404,x+hi,','min({430,x+hi,'),
        ('if(b>=405){early(405,y,q,a);continue;}','req(b<431,"approach hit");'),
        ('if(x>=405){early(x,f,q,a);return;}','req(x<405,"initial x");')])
    need('early(405' not in s and s.count('early(x,')==1,'seam')
    return s
def groupP(s):
    s=chan.inject(s,'void early(int x,int y,int q,Sky a){',r'''
struct G {
    int v=0,h=0,by=0,hm=0,hr=0,mm=0,hf=0,rr=0,xx=0,reach=0;
    long long n=0;
} book[201][9];
void early(int x,int y,int q,Sky a){
    req(1248-y>=1128,"low entrance");
    int h=1248-y;
    G&j=book[day][min(8,(h-1128)/10)];
    ++j.n;
    int v=max({0,int(a.r),int(a.wr[0])});
    j.v=max(j.v,v);j.h=max(j.h,h);j.by=max(j.by,int(a.u));
    j.xx=max(j.xx,max(412,x)-412);
    if(a.mark)j.hm=max(j.hm,v);
    if(a.clk>=10&&q<=C)j.hr=max(j.hr,v);
    if(a.mark&&a.clk>=10&&q<=C)j.mm=max(j.mm,v);
    if(a.u>=5100)j.hf=max(j.hf,v);
    if(q==F||q==S)j.rr=max(j.rr,v);
    j.reach=max(j.reach,day*0+(q==F||a.mark?12:10)*v+360*(max(x,412)-412));''')
    return chan.inject(s,'    cout<<"Cleared "',r'''    for(int i=0;i<=stopAt;i++)for(int t=0;t<=8;++t)if(book[i][t].n){
        G&j=book[i][t];cout<<"part "<<i<<' '<<t<<' '<<j.n<<" "<<j.v<<" "<<j.h<<" "<<j.by<<" "<<j.hm<<" "<<j.hr<<" "<<j.mm<<" "<<j.hf<<" "<<j.rr<<" "<<j.xx<<" "<<j.reach<<'\n';
    }
    cout<<"Cleared "''')
def depP(g):
    name,b,k,m,n=g.split('.');v=int(n)
    s=groupP(dockP(window6(stream(v,None if k=='_'else k).source)))
    if int(b):
        need(name=='_','date-dependent support without dominance')
        s=memo6(s,int(b))
    trial6(s,'east.'+g,v,int(m),green/(name+'.bin') if name!='_'else None)
def partsP(q):
    path=UP/(q+'.look')
    return [tuple(map(int,u.split()[1:]))for u in path.read_text().splitlines()if u.startswith('part ')]
if __name__=='__main__':
    for k in sys.argv[1:]:depP(k)
~~~~~~

<a id="src-port-epsilon-py"></a>
## port_epsilon.py

[回到本节](README.md)

~~~~~~python
"""What does the corridor allow you to carry? West clamps are a
question only after a rightward arrival. Stop on the very first embedding
even if the next query would have freed the body."""
from port_pass import *
def signP(s,w=0):
    s=chan.inject(s,'a.fresh((p[4]*XS));a.grace=0;','a.fresh((p[4]*XS));a.l=0;a.grace=0;')
    s=chan.inject(s,'for(int i=0;i<4;i++)a.wr[i]=a.wl[i]=(p[4]*XS);','a.zap();')
    if w:
        s=between(s,'            if(day+102<121','                early(x,y,q,a);return;',f'''            if(day+102<{w}){{
''')
    return s
def epsP(a,n,m,w=180):
    z=priceY(a,n,m,4 if n<=144 else 5)
    return Scheme('signed',z.ticks,z.mode,signP(z.source,w))
def tryE(arg):
    a,n,m,w=arg.split('.')
    z=epsP(a,int(n),int(m),int(w))
    k=probe('sign.'+arg,z,grid=corridorP,hist=True,dest=UP,seconds=347)
    reportF(k)
if __name__=='__main__':
    for q in sys.argv[1:]:tryE(q)
~~~~~~

<a id="src-port-field-py"></a>
## port_field.py

[回到本节](README.md)

~~~~~~python
"""Time-dependent static LOW corridor probe. Wall clamp with burial has
a visible flag instead of a fictitious death; distinct relaxed job required.
Positive g=-Y; x=X-1960, f=1336-g, origin at a multiple of eight.
The day index refers to body movements POST SEAM.
"""
from port_arch import *
def corridorP(_=None):
    rows=tile(1960,1336,[(152,141,8,3),(216,173,16,3)]).splitlines()
    for x,g,w in ((2096,1152,32),(2216,1160,40)):
        for u in range(3+(1336-g)//8,5+(1336-g)//8):
            j=3+(x-1960)//8+0
            k=3+u
            need(rows[k][j:j+w//8]=='0'*(w//8),'car')
            rows[k]=rows[k][:j]+'1'*(w//8)+rows[k][j+w//8:]
    return '\n'.join(rows)+'\n'
def moveP(s):
    s=between(s,'inline int boardAt','inline bool lip(',r'''inline int boardAt(int x,int y){
    if(x>=69&&x<=107&&y>=148)return 208;
    if(x>=61&&x<=83)return 48;
    if(x>=189&&x<=211&&y>=34)return 48;
    if(x>=197&&x<=219)return 8;
    return 310;
}
''')
    s=su.overlay(s,[('H=244','H=274'),('y<=239','y<=255'),('&&py!=168',''),
      ('        if(x>=61&&x<=99&&f>168&&f<=183)settleSnap(x,f,q,m);',''),
      ('m.poison||(x>=61&&x<=99&&y>=169&&y<=170)','m.poison'),
      ('if(x<14)return;','req(x>=10,"west sweep");'),('if(b<12)continue;','req(b>=10,"west collision");')])
    s=chan.inject(s,'    if(x+hi>=405','    req(x+lo>=9||p.edge[h0][0]>=9,"west frame");\n    if(x+hi>=405')
    s=between(s,'    if(y>=240||x<20)return;','    Meta &m=at(x,y);',r'''    if(y>255)return;
    req(y>=6,"vertical margin");
    int g=1336-y;
    if(x<52){
        census(8,g-1000);
        // through Transient: any west transit actually leading away is irrelevant here.
        if(g<=1210)return;
        if((a.leg&&at(52,y).in[1])||(a.i1&&at(52,y).in[0])){
            census(9,g-1000);
        }
        x=52;a.freeX();if(q!=F)a.vx(0);
    }
''')
    return s
def sectionP(s,goal='check',limit=0):
    goaltext={'check':'false','M':'vx','H':'hx','B':'bc','A':'ac','W':'false'}[goal]
    s=between(s,'    if(false){','    trans[2]++;',r'''    bool hx=x>=132&&x<=172&&g>=1126&&g<=1152;
    bool vx=x>=252&&x<=300&&g>=1134&&g<=1160;
    bool bc=x>=252&&g>=1243;
    bool ac=(x>=184&&g>=1307)||g>=1313;
    if(hx)census(0,x);
    if(vx)census(1,x);
    if(ac)census(2,g-1000);
    if(bc)census(3,g-1000);
    if(x>=149)census(4,g-1000);
    if(g>=1211)census(5,x);
    if(g>=1211)census(6,int(max(a.r,a.wr[0])));
    census(7,g-1000);
    if(Q_GOAL){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }
    if(!permitted(x,y,q,a))return;
    if(g>=1313||x>=365)return;
    if(Q_FLOOR>0&&max(g+1,1137)+5*(stopAt-day)<Q_FLOOR)return;
'''.replace('Q_GOAL',goaltext).replace('Q_FLOOR',str(limit)))
    return s
def startP(x1,g0,g1,p,limit=5000):
    s=headsP('S',limit)
    s=chan.inject(s,'for(int x=52;x<=364;x++)for(int y=145;y<=149;y++){',f'for(int x=52;x<={x1-1960};x++)for(int y={1336-g1};y<={1336-g0};y++){{')
    s=chan.inject(s,'for(int c:{0,1}){','for(int c:{1}){')
    s=s.replace('a.freeX();a.freeY();','a.zeroX();a.zeroY();').replace('a.grace=5;','a.grace=0;')
    if p=='fresh':s=chan.inject(s,'for(int age=1;age<=10;age++){','for(int age=1;age<=0;age++){')
    return s
def groupF(arg):
    k,n,m,x,g0,g1,v=arg.split('.')
    n,m,x,g0,g1,v=map(int,(n,m,x,g0,g1,v))
    s=sectionP(moveP(stream(n).source),k,dict(A=1284,B=1243).get(k,0))
    s=between(s,'constexpr char entryType=','#ifndef PROFILE',startP(x,g0,g1,'all',v))
    return Scheme('weir',n,m,s)
def reportF(raw):
    a=[list(map(int,x.split()))for x in raw.splitlines()if x[:1].isdigit()]
    print('first H/V/A/B, bill S', [next((r[0]for r in a if r[j]),0)for j in [5,6,7,8,10,13,14]],'Sx',[(r[0],r[10],r[11])for r in a if r[10]][:5])
def pilotF(arg):
    z=groupF(arg)
    r=probe('dry.'+arg,z,grid=corridorP,hist=False,dest=UP,seconds=403)
    reportF(r)
if __name__=='__main__':
    for a in sys.argv[1:]:pilotF(a)
~~~~~~

<a id="src-port-final-py"></a>
## port_final.py

[回到本节](README.md)

~~~~~~python
"""Closed seam bills and static subquestions."""
from port_run import *
def finalRows():
    return [a for a in trialR('v')if a[0]<=109]+[(106,1136,1141,2013,509),(106,1188,1195,2012,371)]+lateP()
def quoteP():
    cards=[t for t in finalRows()if t[0]<=109]
    return binderP(lienP(stream(109,'light6').source),cards)
def profileP(q):
    if q=='early5':return 109,64,quoteP(),tu.across(),None,'early4'
    return earlyP(q)
def inspectP(arg):
    fam,n,m,x=arg.split('.')
    n,m,x=map(int,(n,m,x));r=finalRows()
    z=pressZ(r,fam,n,m,x)if x>=0 else plateP(r,fam,n,m,x!=-1)
    k=probe('finish.'+arg,z,grid=corridorP,hist=True,dest=UP,seconds=391)
    print('base',min(u[0]for u in r));reportF(k)
if __name__=='__main__':
    if sys.argv[1]in ('mark','test','check'):launchP(sys.argv[1:],profileP)
    else:
        for p in sys.argv[1:]:inspectP(p)
~~~~~~

<a id="src-port-finance-py"></a>
## port_finance.py

[回到本节](README.md)

~~~~~~python
"""A date shift must pay every antecedent: movement time, charge class,
and the route word. Do not transfer it into a packet with new resources."""
from port_scope import *
def profileCreditP():
    # r=absolute last P prior to the observation slot S_r.
    observations=[110,120]
    h=cert('wash6b')['slope']['motion']['2']
    need(h[:2]==[203,4]and h[2][:3]==[8,18,29],'first samples')
    need((8+18)*16667<500000,'no integer pulse')
    xlimit=2134+6+5
    need(xlimit<2212 and 130+205<6*59.94,'short interaction')
    # If no effective vertical loan, reach 1211 for the last time.
    def onset(g):
        n=0
        while g<1211000:g+=4001;n+=1
        return n
    starts=[121+1,121+1,129,110+onset(1153000),110+7+onset(1158000),120+onset(1180000)]
    need(min(starts)==122 and min(starts)+23==145 and min(starts)+7==129,'high cut')
    need(age6()==cert('chicane6c')['heat']['cold'],'ordinary suffix')
    # Earliest last V contact, indexed by first rider. Early and hot arms
    # preserve exactly the old relative j windows. Never move j itself.
    rows=bill_gate6()['arms']
    issue=[]
    for d,t,g,b,a,e,p,cap in rows:
        u=observations[1]+d-1
        need(u-t==10 and u+a>=160 and u+b>=(146 if d<=18 else 150),'origin')
        issue.append([d,t,u,a,b])
    need([a[0]for a in issue]==list(range(9,30)),'phases')
    rates={key:[fee+10,v,d,first+10]for key,(fee,v,d,first,*extra)in cert('wash6b')['pressure']['rates'].items()}
    need(min(v[3]for v in rates.values())==163,'hot sale')
    # Truncated v and west use the older absolute -2, NOT the above improvement.
    p=cert('turn9')['price']['hot']
    need([(d,k)for d,k,*_ in p]==[(d,k)for d in range(1,30)for k in (0,1)],'turn age')
    west=min(min(v)for d,k,z,w,v in p if d>=9)+120-106
    r=cert('arcade6')['movement']['lift']
    reverse=min(y['min'] for j in r if j['day']>=9 for y in j['rows'])+120-93-40
    need((west,reverse)==(185,155),'legacy')
    # No effective V: both A and B are translated by +10, same rows.
    cold=all_bays()['pay']
    by=min(w[0]for w in cold)+10
    issued=[x for x in cold if x[0]+8<175]
    need(len(issued)>0 and min(z[0]for z in issued)==147 and by==157,'cold price')
    need(min(x[0]+8 for x in cold if x not in issued)>=175,'unexpanded')
    need(min(x[0]for x in all_bays()['still'])==158,'still')
    # hand0 (hot-A clearance with cold expiry, via still): d >= 168,
    # not needed for west; all V arms use the old Turn comparison there.
    return dict(riders=observations,firstH=h[2][:2],lastX=xlimit,restart=starts,
        phases=issue,hot=rates,thermal=[west,reverse],cold=[by,len(issued),len(cold)])
def firstPathsP():
    a,_=plan6()
    short=cert('arcade6')['walk']['other']['rows']
    queue=[('6b',())];seen=set();forms=[]
    for room,word in queue:
        if (room,word)in seen:continue
        seen.add((room,word))
        if room=='6c':forms.append(list(word));continue
        for to in set(a.TOPO[room])|{'1'}:
            if (room,to)in {('6b','7z'),('s0','7z'),('s0','6c')}:continue
            v=word if to=='1'else word+(to,)
            if len(v)<=5:queue.append((to,v))
    ordered=sorted(forms,key=lambda p:(len(p),p))
    need(len(ordered)==31 and ordered==[['6c']]+[j[0]for j in short],'all words')
    need(len(short)==30 and [(e[0],e[1])for e in short if len(e[0])<=3]==[
        (['6a','6b','6c'],'6a'),(['7zb','6b','6c'],'wall'),(['s0','6b','6c'],'s0')],'all short paths')
    need(a.price(('6b','6a'),[],{})[:2]==(40,1) and a.price(('6b','6c'),[],{})[:2]==(40,1),'charged cameras')
    top=[1211000]
    for i in range(13):
        top.append(plus(top[-1],[1288,1328])+5000)
    need(top[-1]<1291000 and 110+8>102+13,'no early s0')
    # 37 for the unknown departure. This is per occurrence, not
    # paid if a true fresh run starts instead of continuing the same attempt.
    paths=[]
    for path,label,_ in short:
        if len(path)>3 or label=='wall':continue
        t=102+40+40+37+40+14
        paths.append([path,t,t+21])
    need(len(paths)==2 and paths[0][1:]==[273,294],'detour')
    later=102+40+37*4
    return dict(words=paths,s0=top,longer=[later,later+15])
def dfaP(dues=(294,265,236)):
    need(dues==(294,265,236),'all three prices')
    b,a=plan6()
    pay=('upper','western','reverse')
    rule=dict(zip(pay,dues,strict=True))
    need(json.loads(json.dumps(b.duel(a)))==cert('chicane6c')['dfa'],'point of departure')
    base=b.build(a)
    r=b.bump(a,rule);g=b.build(r)
    w=b.duel(r)
    p=w['proof'];need(p['stats']==b.check_turn(p),'dual')
    need(p['result']==[664,664,664]and p['stats'][:2]==[66,330],'quote')
    old=(284,256,227)
    reset={}
    for k,v in zip(pay,old,strict=True):
        reset[k]=b.menu(b.build(r,changes={k:v}))[0][0]
    need(reset==dict(upper=654,western=655,reverse=657),'coupling')
    offer=[list(q)for q in bands6(*[v-u for v,u in zip(dues,old,strict=True)])]
    need([x[0] for x in offer]==[664,664,666,859]and b.menu(base)[0][0]==654,'paths')
    return dict(prices=rule,menu=offer,rollback=reset,dfa=w)
def totalsP():
    T=head6()
    pre=T['bill'];upper=pre['upper']
    need(T['arms']==accountT()['arms'] and pre==accountT()['bill'],'old proof')
    co=profileCreditP();words=firstPathsP()
    r=co['thermal'][1]
    # rows exclude two normal cameras. If the first 6c restarts
    # before the exit, use a new cold birth, not the old stock.
    assets={
      'cold':[214,185,157], 'hot':[214,co['thermal'][0],r],
      'resetInC':[r+26+34,r+26+8,r], 'lateT':[201+15,201,201],
      'long':[words['longer'][1]-80,words['longer'][0]-80,words['longer'][0]-80]}
    for f,fee,j in words['words']:assets['via '+f[0]]=[j-80,fee+8-80,fee-80]
    cost=[min(r[i]for r in assets.values())for i in range(3)]
    need(cost==[214,185,155],'three prices')
    rates=(cost[0]+80,cost[1]+80,cost[2]+81)
    graph=dfaP(rates)
    price=graph['dfa']['proof']['result'][0]
    after9=[min(x)for x in T['arms']]
    need(after9==pre['after9']==[849,931] and pre['first6']==738 and pre['toK']==157,'inheritance')
    e=pre['first6']+pre['toK']+price
    low,west=(e+i for i in after9)
    need([e,low,west]==[1559,2408,2490]and max(low,west)<=cert('flintlock')['goal'],'domain')
    table=[]
    for u,v,c,trad,_ in T['official']:
        c+=10*int((u,v)==('6','7'));table.append([u,v,c,trad,trad-c])
    need(sum(w[2]for w in table)==low and sum(w[-1]for w in table)==upper-low,'alignment')
    price=dict(pre,mid=e-pre['first6'],first9=e,fork=[e+i for i in pre['segment']],lower=low,west=west,
               ms=low*17,westMs=west*17,gap=upper-low)
    return dict(geometry=words,credit=co,join=assets,seal=cost,**graph,
                inherited=pre,official=table,arms=T['arms'],bill=price)
if __name__=='__main__':print(totalsP()['bill'])
~~~~~~

<a id="src-port-grade-py"></a>
## port_grade.py

[回到本节](README.md)

~~~~~~python
from port_propose import *
from functools import lru_cache
def branchP(sig,n=109):
    jobs={
        'sl1':('d.dirt.v.109.cut','vault'),
        'sl2':('sl1','midgate'),
        'sl3':('sl2','sky'),
        'sl4':('sl3','braid')}
    name,rule=jobs[sig]
    return n,rule,'v',UP/(name+'.bin')
def markP(tag,kind='cut',get=branchP,do=False):
    n,k,code,prev=get(tag)
    need(prev.is_file()and prev.stat().st_size>=4*n,'stamp')
    s=proposalP(n,k,code)
    p=UP/(tag+'.bin')
    if do:
        return redtrialH(s,tag,n,64,p if kind=='cut'else None,prev,scope=UP,seconds=511)
    need(not p.exists(),'new run')
    return trialsH(tag,n,64,s,lens=kind=='cut',prior=prev,hist=kind=='hist',
           timeout=510,folder=UP,footprint=tu.across())
if __name__=='__main__':
    for s in sys.argv[1:]:markP(s)
~~~~~~

<a id="src-port-hatch-py"></a>
## port_hatch.py

[回到本节](README.md)

~~~~~~python
"""Observation of a rider at an update boundary requires more than
intersection of a coarse rectangle.  Variant slide deliberately counts
all bodies starting near a wall, as well as Climb endings."""
from port_mixed import *
def capsP(s):
    s=chan.inject(s,'        if((a.leg&&at(52,y).in[1])||(a.i1&&at(52,y).in[0])){',r'''        if((a.leg&&!at(x,y).in[1]&&at(52,y).in[1])||(a.i1&&!at(x,y).in[0]&&at(52,y).in[0])){
            req(x<=44,"bypass");
            // keep visible as a separate initial cost.
''')
    s=chan.inject(s,'        x=52;a.freeX();if(q!=F)a.vx(0);', '''        if(at(x,y).in[1])a.leg=0;
        if(at(x,y).in[0])return;
        x=52;a.freeX();if(q!=F)a.vx(0);''')
    return s
def slideP(s):
    s=chan.inject(s,'    if(b.refund)b.reverse(130*XS);',r'''    b.kick&=127;
    if(t.can5[0]||t.can5[1]||q==C)b.kick|=128;
    if(b.refund)b.reverse(130*XS);''')
    return between(s,'    bool hx=x>=132','    bool bc=x>=252',r'''    bool test=q==C||(a.kick&128);
    bool hx=(x>132&&x<172&&g==1152)||(test&&(x==132||x==172)&&g>=1126&&g<=1152);
    bool vx=(x>252&&x<300&&g==1160)||(test&&(x==252||x==300)&&g>=1134&&g<=1160);
''')
def chillP(s):
    s=chan.inject(s,'bool ac=(x>=184&&g>=1307)||g>=1313;',r'''bool ac=(x>=204&&x<=212&&g>=1307&&g<=1311)||(g>=1324&&stopAt-day>=4);''')
    return chan.inject(s,'if(g>=1313||x>=365)return;','if(g>=1324||x>=365)return;')
def plateP(rows,g,n,m=64,side=True):
    z=wideP(rows,g,n,m)
    s=chillP(capsP(z.source))
    if side:s=slideP(s)
    return Scheme('strike',z.ticks,m,s)
def rideP(arg):
    k,g,n,m=arg.split('.')
    rows=termsP(k)
    z=plateP(rows,g,int(n),int(m))
    f=probe('ride.'+arg,z,grid=corridorP,hist=True,dest=UP,seconds=449)
    print(min(a[0]for a in rows));reportF(f)
if __name__=='__main__':
    for q in sys.argv[1:]:rideP(q)
~~~~~~

<a id="src-port-memo-py"></a>
## port_memo.py

[回到本节](README.md)

~~~~~~python
"""Time-shifting containment pilot in a static room: watch for full tag
match PLUS earlier box inclusion; never accumulate into a box claimed
to have been propagated. Cache eviction only loses skips."""
from port_profile import *
def memo6(s,bits=23):
    s=chan.inject(s,'void drive(){',r'''
struct alignas(64) Ticket { Sky a;K id;int date;};
static_assert(sizeof(Ticket)==64);
constexpr unsigned slots=1u<<N_MEM_BITS;
Ticket paid[slots]{};
long long skips=0,revisits=0,tried=0,same=0;
bool defer(K k,const Sky &v){
    auto &q=paid[Tank::mix(k)&(slots-1)];
    tried++;revisits+=q.date>0;
    if(q.date>0&&q.id==k){
        ++same;
        if(q.a.covers(v)){
            req(q.date<day&&q.a.mark==v.mark&&q.a.charged==v.charged&&(!dash(phase(k))||q.a.clk==v.clk),"bad dominance");
            skips++;return true;
        }
    }
    q={v,k,day};return false;
}
void drive(){'''.replace('N_MEM_BITS',str(bits)))
    s=chan.inject(s,'        parent=z.prev;\n        if(!support.empty()', '''        parent=z.prev;
        if(defer(k,z.a))continue;
        if(!support.empty()''')
    s=chan.inject(s,'    cout<<"Cleared "', '''    cout<<"reuse "<<tried<<" "<<revisits<<" "<<same<<" "<<skips<<endl;
    cout<<"Cleared "''')
    return s
def horizon6(n=129,k=None,bits=23,mode=64):
    label=f'cache{bits}_{k}_{mode}_{n}'
    s=memo6(window6(stream(n,k).source),bits)
    trial6(s,label,n,mode)
def call6(y):
    b,k,m,n=y.split('.')
    horizon6(int(n),None if k=='_'else k,int(b),int(m))
if __name__=='__main__':
    for y in sys.argv[1:]:call6(y)
~~~~~~

<a id="src-port-mixed-py"></a>
## port_mixed.py

[回到本节](README.md)

~~~~~~python
"""Trade table and endpoints at the static phase."""
from port_propose import *
def termsP(tag):
    a=trialR(tag)
    p=sorted(set(a))
    need(all(101<=d<=155 and 1128<=g<=h<=1210 and 2012<=x<=2023 and 1<=v<=1132 for d,g,h,x,v in p),'rates')
    return p
def wideP(rows,g,n,m):
    s=connectP(rows,g,n,m)
    c=between(s.source,'    if(g>=1211 && ','    bool hx=x>=','')
    return Scheme('mixed',s.ticks,m,c)
def exploreP(arg):
    k,g,n,m=arg.split('.')
    rows=termsP(k)
    z=wideP(rows,g,int(n),int(m))
    f=probe('mix.'+arg,z,grid=corridorP,hist=True,dest=UP,seconds=439)
    print(min(a[0]for a in rows));reportF(f)
if __name__=='__main__':
    for q in sys.argv[1:]:exploreP(q)
~~~~~~

<a id="src-port-nudge-py"></a>
## port_nudge.py

[回到本节](README.md)

~~~~~~python
"""Five-pixel correction and the horizontal move that brought the
actor to the corner are NOT independent. Player.OnCollideV requires
both DashAttacking AND abs(Speed.X)<0.01 to use the fifth column."""
from port_epsilon import *
def nudgeP(s,local=True):
    phrase='            if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;'
    return chan.inject(s,phrase,phrase+'\n            if(abs(d)==5&&(s.r<-1||s.l<-1))continue;')
def joltP(k,d,v,c,sgn=1):
    z=epsP(k,d,v,c)if sgn else primaryP(k,d,v,4)
    s=z.source
    if not sgn:
        s=freeP(s)
        s=chan.inject(s,'if(day+102<121||g>1266)',f'if(day+102<{c})')
    s=nudgeP(s)
    return Scheme('nudge',z.ticks,z.mode,s)
def seeP(arg):
    k,d,m,h,r=arg.split('.')
    z=joltP(k,int(d),int(m),int(h),int(r))
    q=probe('jolt.'+arg,z,grid=corridorP,hist=True,dest=UP,seconds=338)
    reportF(q)
if __name__=='__main__':
    for y in sys.argv[1:]:seeP(y)

def wallP(k,d,v,c,sgn=1,more=1):
    z=joltP(k,d,v,c,sgn)
    s=chan.inject(z.source,'            if(abs(d)==5&&(s.r<-1||s.l<-1))continue;',r'''            if(s.u<=0)continue;
            if(abs(d)==5&&(s.r<-1||s.l<-1))continue;''')
    if more>=2:
        # no free horizontal motion to the west of 2012 plus 5-column
        # correction when speed is essentially zero (local corridor)
        s=chan.inject(s,'            if(s.u<=0)continue;',r'''            if(s.u<=0)continue;
            if(f>=73&&f<=83&&x<52&&abs(d)==5)continue;''')
    return Scheme('onwall',d-102,v,s)
def wallsP(arg):
    k,d,m,t,r,c=arg.split('.')
    z=wallP(k,int(d),int(m),int(t),int(r),int(c))
    need(z.ticks==int(d)-102,'time')
    r=probe('corner.'+arg,z,grid=corridorP,hist=True,dest=UP,seconds=340)
    reportF(r)
~~~~~~

<a id="src-port-offers-py"></a>
## port_offers.py

[回到本节](README.md)

~~~~~~python
"""A cover row is (not-before date, gmin,gmax, Xmax,max of both
direction and wall credits). Main question: which rows can the receiving
room buy without accepting any of the four prohibited events?"""
from port_hatch import *
def lateP(t=119):
    slots=[]
    def row(d,rates):
        l=1128
        for h,v,x in rates:
            slots.append((d,l,h,2012+x,v));l=h+1
        need(l==1211,'height')
    row(110,[(1137,917,8),(1157,766,5),(1187,626,3),(1197,600,2),(1207,433,0),(1210,365,0)])
    row(111,[(1137,961,8),(1157,773,5),(1187,630,3),(1197,600,2),(1207,433,0),(1210,365,0)])
    row(113,[(1137,1046,10),(1157,822,6),(1187,634,3),(1197,600,2),(1207,433,0),(1210,365,0)])
    row(115,[(1137,1120,11),(1157,878,7),(1187,677,4),(1197,600,2),(1207,456,0),(1210,365,0)])
    return [z for z in slots if z[0]<t]+[(t,1128,1210,2023,1124)]
def simpleP():
    # Overpay until 109 in the K check by rejecting only unquoted late ones:
    return [(1,1128,1210,2023,1124)]+lateP()
def seatP(s,tag='b.carry118'):
    # proposals based on observed maxima of a wide, stamped table
    return chan.inject(binderP(lienP(s),lateP()),'    const int h=1248-y;',r'''    if(day<=109)return;
    const int h=1248-y;''')
def quickP(code):
    a=trialR('v')
    early=[u for u in a if u[0]<=109]
    if code=='v0':return early+lateP()
    if code=='v1':return early+[(101,1136,1169,2012,400),(103,1170,1178,2013,437),
        (106,1170,1185,2014,457),(107,1186,1197,2012,411),(109,1136,1169,2014,530)]+lateP()
    if code=='v2':return early+[(103,1170,1178,2013,437),(106,1170,1185,2014,457),(107,1186,1197,2012,411),(109,1136,1169,2014,530)]+lateP()
    if code=='late':return lateP()
    raise KeyError(code)
def doP(code,g,n,m=64,slide=1):
    rows=quickP(code)
    z=plateP(rows,g,n,m,slide>0)
    if slide==1:
        z=Scheme(z.tag,z.ticks,m,chan.inject(z.source,'if(t.can5[0]||t.can5[1]||q==C)b.kick','if(t.can1[0]||t.can1[1])b.kick'))
    return rows,z
def previewP(arg):
    code,g,n,m,slide=arg.split('.')
    rows,z=doP(code,g,int(n),int(m),int(slide))
    f=probe('x.'+arg,z,grid=corridorP,hist=True,dest=UP,seconds=458)
    print('day0',min(a[0]for a in rows));reportF(f)
if __name__=='__main__':
    for q in sys.argv[1:]:previewP(q)
~~~~~~

<a id="src-port-oracle-py"></a>
## port_oracle.py

[回到本节](README.md)

~~~~~~python
"""Reproducible falsification tests. The checker has to reject a
one-stamp cut defect. A second oracle is the C# implementation. Only
explicit user inputs from a real chapter start; no synthetic starts."""
from port_wall import *
from port_play import watchP,hitsP,step
import math,traceback
def holeP():
    def fault(exe,args):
        raw=args[4].read_bytes()
        rows=list(pagesH(raw));n,k,_=rows[-2]
        need(len(rows)==17 and n==12,'motor cut')
        tag=struct.unpack_from('<I',raw,k+4)[0]
        u=exe.parent/'broken.cut';u.write_bytes(raw[:k]+struct.pack('<I',n-1)+raw[k+8:])
        args[4]=u
        try:wsl(exe,*args,timeout=114)
        except subprocess.CalledProcessError as ex:
            need(ex.returncode==5 and ex.stderr.startswith('failed clearance 17 1 '),'unexpected rejection')
            return dict(day=16,remove=[tag&511,tag>>9&255,tag>>17],err=ex.stderr.strip(),status=ex.returncode)
        raise ValueError('invalid cut accepted')
    return cverify('motor0',validP,callback=fault)
def editsP():
    t=['4,R','8,R,X','20,R','46,G','11,R,J']
    return [t+['66,G'],t+['19,G','1','46,G'],t+['17,G','40,G,U'],t+['19,G','47'],['25,R,D,X','30,R']]
def anchorsP():
    words=editsP()
    first=g.join(g.ROW[:8],enter_after_last=True)
    p=len(g.sim.expand(first))
    tests=g.runs([dict(inputs=first+w,stop_on_room=False,time=True,track=['ZipMover'],player=True)for w in words])
    need(len(tests)==5 and p==1249,'room prefix')
    cases=[];a,b=cert('flume')['tower']['rails']['samples']
    for i,(f,r)in enumerate(zip(tests,watchP(words),strict=True)):
        need(f['frames'][p:]==r['frames']and f['times'][p-1]==1159*step and f['stop']==r['stop'],'same suffix')
        need(r['stop']==('done' if i<3 else 'death'),'interruption')
        need([z[2]for z in hitsP(r)]==[[54,116],[54,117],[54,116],[54],[]][i],'pulse index')
        recs=[]
        for id,origin,idx in [(2,2096,1),(10,-1160,2)]:
            name=f'Celeste.ZipMover@6b#{id}'
            data=r['tracked'][name]
            active=[u for u in hitsP(r)if u[0]==id]
            if not active:continue
            rt=(44 if id==2 else (107 if i==1 else 106))
            stop=next(j for j,c in enumerate(r['times'])if c==rt*step)
            unit=r['frames'][stop]
            if id==2:
                need(round(unit[2])==-1152 and 2092<round(unit[1])<2132 and r['frames'][stop-1][2]<-1152.5,'top detection')
                hi=lo=[round(64*(1-math.cos(j*math.pi/60)))for j in range(31)]
            else:
                need(round(unit[1])==2212 and unit[5]=='Climb' and r['frames'][stop-1][5]=='Normal','side detection')
                lo,hi=a,b
            right=min(rt+37,r['time']//step)
            vals=[]
            for j,t in enumerate(r['times']):
                date=t//step
                if not(rt<=date<=right):continue
                phase=max(0,date-rt-7)
                actual=abs(data[j][idx]-origin)
                need(lo[phase]<=actual<=hi[phase],('slot',i,date,phase,actual))
                vals.append(actual)
            # First two move slots do NOT have to change position.
            need(len(vals)>10 and vals[:10]==[0]*10 and vals[10]==1,'early contact')
            recs.append([id,rt,active[0][2],len(vals),vals[-1]])
        if i==2:need(r['player']['climbHopSolidPosition']==[2216,-1166],'follow')
        if i==4:need(len(r['times'])==47<55,'short film')
        cases.append([r['stop'],len(r['times']),recs,digestH(json.dumps(r['frames']).encode())])
    need(tests[0]['frames'][:p+108]==tests[1]['frames'][:p+108]and
          tests[0]['frames'][p+108]!=tests[1]['frames'][p+108],'one input released')
    need(sample6.check_anchor6()==[['6a',1045,164,146],['6b',1249,110,98],['6c',1399,110,101]],'chapter')
    return dict(words=words,probes=cases,roots={p.name:sh(p)for p in (g.START,g.MOVIE,g.EXE,m.game('6b'))})
def oracleP(write=False):
    t=dict(samples=anchorsP(),deletion=holeP())
    keep(PORT/'probes.json',t,write)
    print(t['deletion'],[a[:2]for a in t['samples']['probes']])
    return t
if __name__=='__main__':
    try:oracleP('--write'in sys.argv)
    except Exception:
        (UP/('oracle-'+str(time.time_ns())+'.log')).write_text(traceback.format_exc())
        raise
~~~~~~

<a id="src-port-pass-py"></a>
## port_pass.py

[回到本节](README.md)

~~~~~~python
"""Target: same credit on active V and both cold portals.
See COVER for the separate stuck and H-activation continuations."""
from port_clean import *
from port_west import westP
def coreP(k):
    if k=='motor0' or k=='motor1':
        first=k=='motor0'
        s=pairP(75,119,1 if first else 3)
        return s.ticks,s.mode,freeP(s.source),corridorP(),'t10a'if first else None,None if first else 'motor0'
    if k in ('A','B'):
        z=priceY(k,144 if k=='A'else 128,64,4)
        return z.ticks,z.mode,z.source,corridorP(),None,None
    if k=='west':
        z,h=westP(175)
        return z.ticks,z.mode,z.source,h(z.tag),None,None
    return profileP(k)
if __name__=='__main__':launchP(sys.argv[1:],coreP)
~~~~~~

<a id="src-port-play-py"></a>
## port_play.py

[回到本节](README.md)

~~~~~~python
"""Independent offline probes of the assumed slot chronology. Only original
room starts and button inputs. Positive examples cannot supply a universal bound."""
from port_scope import *
step=170000
ids=[2,10]
def watchP(words):
    jobs=[dict(inputs=w,time=True,player=True,track=['ZipMover'])for w in words]
    for w,r in zip(words,m.bat('6b',jobs),strict=True):
        n=len(g.sim.expand(w))
        need(r['stop']in ('death','room','done')and len(r['times'])==len(r['frames']) and
                 (len(r['times'])==n if r['stop']=='done'else 0<len(r['times'])<=n),'proper stop')
        yield r
def hitsP(r):
    a=[]
    for i in ids:
        f=r['tracked'][f'Celeste.ZipMover@6b#{i}']
        if len(f)>0:
            z=next((t for t,v in enumerate(f)if v[1:]!=f[0][1:]),None)
            if z is not None:a.append((i,z+1,r['times'][z]//step,f[z][1:]))
    return a
def preH():
    for i in range(4,24):
        for ab in ('R,X','R,D,X','R,Z'):
            for h in (19,24,28,34,43):
                yield [f'{i},R',f'8,{ab}',f'{h-i},R'if h>i else'2,R','28,G']
def peekP(w,r):
    print(w,r['stop'],hitsP(r))
    print([(j+1,r['times'][j]//step,*map(round,a[1:5]),a[5])for j,a in enumerate(r['frames'])if not j%6 and a[1]!=None])
def probeH():
    a=list(preH())
    n=0
    for w,r in zip(a,watchP(a),strict=True):
        if not hitsP(r):continue
        if n<2:peekP(w,r)
        n+=1
    print('test',len(a),n)
if __name__=='__main__':probeH()
~~~~~~

<a id="src-port-profile-py"></a>
## port_profile.py

[回到本节](README.md)

~~~~~~python
"""Measure the seam *before* deciding which inequalities are worth
certifying. Only an audit pass can authorize a profile."""
from portico import *
def window6(s):
    s=redH(s)
    s=between(s,'void terminal(){','void census(','''struct Stats{
   int y=0,peak=0,v=0,dir=0,mark=0,charge=0,polar[9]={};
   long long use=0;
} meter[200];
void terminal(){}
void early(int x,int y,int q,Sky a){
    (void)x;
    Stats &f=meter[day];
    f.use++;
    f.y=max(f.y,1248-y);
    f.peak=max(f.peak,int(max({a.l,a.r,a.wl[0],a.wr[0]})));
    f.v=max(f.v,int(max(a.r,a.wr[0])));
    f.dir|=1<<q;
    f.charge|=1<<a.charged;
    f.mark|=1<<a.mark;
    for(int j=0;j<9;++j)if(1248-y>=1128+10*j)f.polar[j]=max(f.polar[j],int(max(a.r,a.wr[0])));
}

''')
    s=chan.inject(s,'    cout<<"Cleared "', '''    for(int i=1;i<=stopAt;i++)if(meter[i].use){
        auto &j=meter[i];cout<<"trace "<<i<<' '<<j.y<<' '<<j.peak<<' '<<j.v<<" "<<j.dir<<" "<<j.charge<<" "<<j.mark<<" "<<j.use;
        for(auto h:j.polar)cout<<' '<<h;
        cout<<endl;
    }
    cout<<"Cleared "''')
    return s
def proposal6(n,m,k):
    z=stream(n,k)
    s=z.source
    return chan.inject(s,'mode=atoi(argv[3])','mode=atoi(argv[3])') if m else s
def trial6(code,label,n,m=64,prev=None,seconds=499):
    path=UP/(label+'.look')
    need(not path.exists(),'existing '+label)
    anchor=time.monotonic()
    with tempfile.TemporaryDirectory(dir=UP)as root:
        t=Path(root);p=t/'grid'
        p.write_bytes(tu.across().encode())
        try:
            a=chan.hall.compile(t,code)
            d=wsl(a,p,str(n),str(m),'0','-',prev or '-',timeout=seconds)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as e:
            f=UP/(label+'-'+str(time.time_ns())+'.log')
            f.write_text(str(e)+'\n'+str(e.stderr)+'\n'+str(e.stdout),encoding='utf8')
            print(f.name,str(e.stderr)[:311],str(e.stdout)[-131:]);raise
    path.write_bytes(d.encode())
    vals=[list(map(int,u.split()[1:]))for u in d.splitlines() if u.startswith('trace')]
    print(label,round(time.monotonic()-anchor,2),len(vals),vals[:1],vals[-1:],flush=True)
def sweep6(label):
    x,n,m,k=label.split('.');n=int(n);m=int(m);k=None if k=='_'else k
    prev=green/(x+'.bin')if x!='_'else None
    if prev:
        par=read(green/(x+'.entry.json'))
        need(sh(prev)==cert('ridge6c')['closure']['stamps'][prev.name]and int(par['scenario'][1])>=n,'cutoff')
    trial6(window6(proposal6(n,m,k)),label,n,m,prev)
if __name__=='__main__':
    for v in sys.argv[1:]:sweep6(v)
~~~~~~

<a id="src-port-propose-py"></a>
## port_propose.py

[回到本节](README.md)

~~~~~~python
"""Simultaneous sea-level and upper-belt offers.  Only d<=the unconditional
first-touch horizon of the predecessor uses an old mask.  A refused HIGH
touch *continues* on a separate parity which is never masked by a predecessor
that would have stopped at the first touch."""
from port_east import *
from port_curve import *
def trialR(k):
    if k in ('p','q','r'):return roughP(k)
    if k=='v':
        return [(102,1128,1135,2012,510),(103,1128,1135,2014,620),
          (106,1128,1135,2015,650),(109,1128,1135,2016,705),(111,1128,1135,2017,800),
          (103,1136,1169,2013,465),(107,1136,1169,2014,512),(111,1136,1169,2017,560),
          (104,1170,1189,2013,415),(107,1190,1199,2012,375),(109,1200,1210,2012,325),
          (109,1170,1199,2013,438),(112,1170,1210,2014,480),(115,1128,1210,2023,1124)]
    raise KeyError(k)
def lienP(s):
    s=dockP(s)
    s=chan.inject(s,'x=404;a.freeX();if(q!=F)a.vx(0);','a.kick|=128;x=404;a.freeX();if(q!=F)a.vx(0);')
    s=chan.inject(s,'key|=K(a.kick>=128)<<62;','key=(key&~(K(1)<<62))|(K(a.kick>=128)<<62);')
    return chan.inject(s,'    return liveMask.empty()||','    return (a.kick&128)||liveMask.empty()||')
def binderP(s,prices):
    vals=',\n'.join('{%d,%d,%d,%d,%d}'%tuple(t) for t in prices)
    return chan.inject(s,'void early(int x,int y,int q,Sky a){','''void early(int x,int y,int q,Sky a){
    constexpr int rate[][5]={
'''+vals+r'''};
    const int h=1248-y;
    const int p=max({0,int(a.r),int(a.l),int(a.wr[0]),int(a.wl[0])});
    for(auto &j:rate)if(day>=j[0]&&j[1]<=h&&h<=j[2]&&x+1600<=j[3]&&p<=6*(j[4]-1))return;''')
def proposalP(n,k,code):
    s=stream(n,k if k!='_'else None).source
    return binderP(lienP(s),trialR(code))
def witnessP(tag):
    old,k,code,n,lens=tag.split('.')
    n=int(n);s=proposalP(n,k,code)
    if old in ('b','c','d','e','f','g'):
        prev=green/(old+'.bin')
        head=read(green/(old+'.entry.json'))
        need(n<=head['scenario'][1]-(0 if old=='b' else 6),'horizon')
    elif old=='_':
        prev=None
    else: prev=UP/(old+'.bin')
    p=UP/(tag+'.bin')
    need(not p.exists(),'new run')
    return trialsH(tag,n,64,s,lens=lens=='cut',prior=prev,hist=lens=='hist',
                   timeout=503,folder=UP,footprint=tu.across())
if __name__=='__main__':
    for q in sys.argv[1:]:witnessP(q)
~~~~~~

<a id="src-port-run-py"></a>
## port_run.py

[回到本节](README.md)

~~~~~~python
"""Direct scalar forward verification of a prior offer or a negative answer.
The proposals and reverse traversals in tmp/ are NOT premises.
All checked layers use only the directly archived .gz and named predecessor.
"""
from port_grade import *
from port_slip import *
AUD=PORT/'audit'
EDGEA=('early0','early1','early2','early3','early4')
def earlyP(t):
    if t=='late':return 118,64,seatP(stream(118,'chamfer').source),tu.across(),None,'@b'
    if t in EDGEA:
        i=EDGEA.index(t);k=('dirt','vault','midgate','sky','braid')[i]
        tag='sl'+str(i)if i else 'd.dirt.v.109.cut'
        prev=EDGEA[i-1] if i else '@d'
        return 109,64,proposalP(109,k,'v'),tu.across(),tag,prev
    raise KeyError(t)
def decodeP(q,n,src,m,prev,masks,code,grid,out,terminal):
    nums=stripH(q,out)
    last=out.splitlines()[-1].split()
    need(len(nums)==n and len(last)==10 and last[::2]==['Cleared','red','tainted','support','terminal'],'finished '+q)
    d=dict(zip(last[::2],map(int,last[1::2]),strict=True))
    need(d['Cleared']>0 and d['terminal']>=0 and all(u>=0 for u in d.values()),'counts')
    need(d['support']==masks.get(q,[0])[-1],'proposal count')
    need(not d['terminal']or terminal,'counterexample '+q)
    return dict(q=q,n=n,m=m,src=digestH(src.encode()),code=digestH(code.encode()),world=digestH(grid.encode()),prior=prev,
        masks=masks,summary=d,report=digestH(out.encode()),peak=max(max(p[1:5])for p in nums))
def cverify(q,recipe=earlyP,write=False,compute=True,callback=None,seconds=524):
    anchor=time.monotonic()
    n,m,src,grid,tag,prev=recipe(q)
    AUD.mkdir(exist_ok=True);lock=AUD/(q+'.entry.json')
    need(not(write and lock.exists()),'sealed '+q)
    code=redH(src)
    depositH(AUD/(q+'.cpp'),code.encode(),write)
    masks={};dest=AUD/(q+'.out')
    with tempfile.TemporaryDirectory(dir=UP)as pt:
        d=Path(pt);g=d/'grid';g.write_bytes(grid.encode())
        def unpack(k):
            if not k:return '-'
            if k.startswith('@'):
                raw=green/(k[1:]+'.bin')
                need(sh(raw)==cert('ridge6c')['closure']['stamps'][raw.name],'antecedent '+k)
                masks[k]=[sh(raw),n]
                return raw
            f=AUD/(k+'.gz');tmp=d/(k+'.mask')
            if write and k==q and not f.exists():
                f.write_bytes(gzip.compress((UP/(tag+'.bin')).read_bytes(),compresslevel=4,mtime=0))
            b=gzip.decompress(f.read_bytes());tmp.write_bytes(b)
            masks[k]=[sh(f),sh(tmp),sum(t for t,_,_ in pagesH(b))]
            return tmp
        args=[g,str(n),str(m),'0',unpack(q if tag else None),unpack(prev)]
        try:
            if compute:
                a=chan.hall.compile(d,code)
                if callback:return callback(a,args)
                out=wsl(a,*args,timeout=seconds)
            else:out=dest.read_bytes().decode()
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
            f=UP/('miss-'+q+'-'+str(time.time_ns())+'.log')
            f.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(f.name,str(exc.stderr)[:315],str(exc.stdout)[-142:]);raise
    entry=decodeP(q,n,src,m,prev,masks,code,grid,out,bool(tag))
    if write and tag:
        stored=stripH(tag,(UP/(tag+'.out')).read_text())
        need(stored==stripH(q,out),'production and independent reverse visitation must agree '+q)
    depositH(dest,out.encode(),write);keep(lock,entry,write)
    if compute:print(q,round(time.monotonic()-anchor,2),entry['summary'],flush=True)
    return entry
def launchP(argv,p):
    mode,*tags=argv
    need(mode in ('test','mark','check')and tags,'options')
    for v in tags:cverify(v,p,mode=='mark',mode!='check')
if __name__=='__main__':launchP(sys.argv[1:],earlyP)
~~~~~~

<a id="src-port-scope-py"></a>
## port_scope.py

[回到本节](README.md)

~~~~~~python
"""Rebuild ingredient projections, geometry, and crossing appointments."""
from port_wings import *
import hashlib,inspect
NAMES_P=['late',*EDGEA,'early5','motor0','motor1','sealA','sealB','AL','west']
def sealedP():
    p={k:cverify(k,nestedP,compute=False)for k in NAMES_P}
    needed=['@b','@d',*EDGEA,None,'motor0']+[None]*4
    need([v['prior']for v in p.values()]==needed,'audit order')
    need([v['n']for v in p.values()]==[118]+[109]*6+[17]*2+[42,26,15,27],'timers')
    for k,row in p.items():
        live=k in EDGEA+('motor0',)
        r=row['summary']
        need(bool(r['terminal'])==live==bool(r['red'])==bool(r['support']),'terminal ownership '+k)
        init=43200 if k in ('AL',)else 18375 if k.startswith('early')or k=='late'else 1
        need(int((AUD/(k+'.out')).read_text().split()[1])==init,'root count '+k)
        if live:need(r['tainted']>0 and r['Cleared']>=r['red'],'probe')
        if row['prior']in p:
            v=row['prior'];need(row['masks'][v]==p[v]['masks'][v],'projection chain')
    # The earlier mask authorizes any first contact through 109 (115-6),
    # and b through 123, even when the proposed touch would not lead anywhere.
    ridge=cert('ridge6c')['closure'];reqs=[]
    for k,cond in [('late',0),('early0',6)]:
        a=p[k]['prior'][1:]
        t=ridge['tests'][a]['entry']
        need(t['projection']==sh(green/(a+'.bin'))and t['scenario'][1]-cond>=p[k]['n'],'antecedent')
        reqs.append([k,a,cond,t['scenario'][1]])
    return dict(rows=p,total={w:sum(r['summary'][w]for r in p.values())for w in p['late']['summary']},ridge=reqs)
def parentP():
    t=head6()
    for k,v in t['scripts'].items():need(sh(TER/k)==v,'parent '+k)
    # All old values here are data; no strengthening by trusting a new heuristic.
    x='flintlock ridge6c tunnel6a sluice6 turn9 arcade6 chicane6c wash6b anchor8 wafer8 tidelock channel6 terrace12'.split()
    stamps={k:sh(P/k/'certificate.json')for k in x}
    need(stamps['flintlock']=='170c3872399bf962db40c3d366d9ad517088171bafe07de6bf689edac5b80633'and
        cert('flintlock')['goal']==2886,'integer domain')
    need(stamps['wash6b']=='7a399379b51b229cb27f9af37181208871a4787d160e97bcc7e0c495e2063031'and
        cert('wash6b')['parent']['stamp']==stamps['chicane6c'],'heat')
    for k in ('ridge6c','arcade6','chicane6c','turn9'):
        for n,v in cert(k)['files'].items():
            if n.endswith('.py'):need(sh(P/k/n)==v,k+' code '+n)
    need('pressure'in cert('wash6b')and all_bays()['pay']==[tuple(h)for h in cert('chicane6c')['offers']['slots']['pay']],'pay')
    need(bill_gate6()['arms']==cert('chicane6c')['heat']['arms'],'rider phases')
    c=cert('wash6b')['pressure']
    need(len(c['rates'])==8 and min(t[3]for t in c['rates'].values())==153,'temperatures')
    return stamps
def marginsP():
    box=read(UP/'extended.json')
    prev=read(P/'tunnel6a'/'wide.json')
    need(box['head']==[200,20090,20090]and box['rows'][:136]==prev['rows'],'induction tape')
    y=box['rows']
    need([v[0]for v in y]==list(range(1,201)),'index')
    need(all(2012<=r[5]<=2023 and 1128<=r[6]<=1210 and r[7]==872 and r[8]<=1131 and
          (r[0]>136 or r[8]<=1123) for r in y[100:]),'coarse guard')
    allcards=finalRows()
    need(min(a[0]for a in allcards)==102 and all(102<=d<=119 and 1128<=i<=j<=1210 and
        2012<=x<=2023 and 1<=s<=1124 for d,i,j,x,s in allcards),'cards')
    # Audit precisely the two partitions, including endpoint 109. For
    # early0:4 the literal slow options cannot be billed by any t<=109.
    after=[(111,1128,1135,2017,800),(111,1136,1169,2017,560),
           (112,1170,1210,2014,480),(115,1128,1210,2023,1124)]
    need(sorted(t for t in trialR('v')if t not in allcards)==sorted(after)and
         all(t[0]>109 for t in after)and all(t in allcards for t in trialR('v')if t[0]<=109),'early partition')
    need(allcards==[t for t in trialR('v')if t[0]<=109]+[(106,1136,1141,2013,509),
         (106,1188,1195,2012,371)]+lateP()and min(t[0]for t in lateP())==110,'total offer identity')
    need(allcards[-1]==(119,1128,1210,2023,1124),'late start')
    # Pressure and sign must be simultaneous on one row.
    return dict(width=sh(UP/'extended.json'),kernel=box['src'],last=[y[t-1]for t in (119,136,147,200)],
        offers=[list(t)for t in allcards])
def geographyP():
    x=read(P/'terrace12'/'certificate.json')
    t=cert('arcade6')
    a=atlas()[3]
    need(t['geometry']['gapSq']>=3680,'low spawn')
    need(border('6a')==(1620,2004,1024,1216)and border('6b')==(2012,2324,1096,1384),'borders')
    nodes=city['6b']['entities']
    def loc(n):return [(v['x'],-v['y'],v['width'])for v in nodes if v['type']==n]
    cars=loc('zipMover')
    need(cars==[(2096,1152,32),(2216,1160,40)]and loc('jumpThru')==[(2032,1128,32),(2160,1328,16),(2152,1288,16),(2024,1288,16)],'bodies')
    orig=(P/'tidelock'/'stationary.txt').read_text().splitlines()[5:]
    here=corridorP().splitlines()
    need(len(orig)==52 and len(here)==42 and all(orig[i+11]==here[i+3][:56]for i in range(39)),'low corridor tiles')
    need(here[1:3]==['152 141 8 3','216 173 16 3'],'upward needles')
    cnt=[0,0,0,0]
    for h in (6,11):
        for g in range(1128,1235):
            for i in range(1980,2033):
                need(atW(i,g,h)and not atW(i,1127,h),'east shelf')
                cnt[0]+=1
        for g in range(1128,1313):
            for i in range(2005,2020):
                ok=atW(i,g,h)
                need(ok==(g+h<=1264 or g>=1312),'slab')
                cnt[1]+=1
        for g in range(1128,1211):
            for i in range(2005,2024):
                d0=(i-2016)**2+(g-1128)**2
                d1=min((i-2016)**2+(g-1312)**2,(i-2320)**2+(g-1304)**2)
                need(d1>=d0+3680 and atW(max(2012,i),g,h),'respawn')
                cnt[2]+=1
        for i in range(1965,2012):
            for g in range(1080,1211):
                need(1616<=i-8<2008 and 1024<g+h/2<=1216,'low side')
                cnt[3]+=1
    # There is no new solid carrier in the landing corridor at g >= 1211.
    stat=(P/'tidelock'/'stationary.txt')
    need(tu.across()==tile(1600,1248,[(64,165,32,3)]),'A tiles')
    return dict(foreground=len(a),poses=cnt,cars=[list(i)for i in cars],
                ref=sh(stat),grid=digestH(corridorP().encode()),keys=sorted(x['control']['pairs']['real']))
def physP():
    files='Player Actor Platform Solid JumpThru Level Session MapData ZipMover DashBlock Spikes Spring'.split()
    raw={k:sh(KB/(k+'.cs')) for k in files}
    watch=['wallSlideDir = 0;','ClimbTrigger(wallSlideDir);','wallSpeedRetentionTimer = 0.06f;',
        'wallSpeedRetained = Speed.X;', 'climbTriggerDir = 0;', 'climbHopSolidPosition = climbHopSolid.Position;',
        'Speed.Y *= 0.2f;','StateMachine.State == 1 || StateMachine.State == 6','wallSlideDir = (int)Facing;']
    p=(KB/'Player.cs').read_text(encoding='utf8')
    seen=[p.count(v)for v in watch]
    need(all(seen)and p.count('ClimbTrigger(')==6,'riding calls')
    lines=(KB/'ZipMover.cs').read_text(encoding='utf8')
    need('if (!HasPlayerRider())'in lines and 'yield return 0.1f;'in lines,'timer')
    return dict(engine=raw,watch=seen)
def scopeP():
    return dict(links=parentP(),map=geographyP(),files=physP(),over=marginsP(),audit=sealedP())
if __name__=='__main__':print(scopeP()['audit']['total'])
~~~~~~

<a id="src-port-slip-py"></a>
## port_slip.py

[回到本节](README.md)

~~~~~~python
"""Side trigger check. Only ordinary gravity may call ClimbTrigger
without changing state to Climb in this room (no assists, water, or booster).
Slide condition is *pre*-gravity, no down bound inferred from the later y.
"""
from port_offers import *
def slipZ(s,extra=0):
    s=chan.inject(s,'if(t.can1[0]||t.can1[1])b.kick','if(q==N&&b.d>=0&&(t.can1[0]||t.can1[1]))b.kick')
    s=chan.inject(s,'bool test=q==C||(a.kick&128);','bool test=q==C||(q==N&&(a.kick&128));')
    if extra:
        key=['','if(x>=117&&y>=155)key|=K(a.d>=0)<<42;','if(y>=155){key|=K(a.d>=0)<<42;key|=K(min(31,max(0,int(a.r)+299)/300))<<48;}','if(y>=155&&x>=60){key|=K(a.d>=0)<<42;key|=K(a.clk>=11)<<47;}'][extra]
        s=chan.inject(s,'    if(day<=6)key|=',f'    {key}\n    if(day<=6)key|=')
    return s
def pressZ(cards,g,j,m=64,x=0):
    z=plateP(cards,g,j,m,True)
    s=chan.inject(z.source,'if(t.can5[0]||t.can5[1]||q==C)b.kick','if(t.can1[0]||t.can1[1])b.kick')
    return Scheme(z.tag,z.ticks,z.mode,slipZ(s,x))
def tryZ(l):
    k,y,m,x=l.split('.')
    cards=quickP(k)
    z=pressZ(cards,'M',int(y),int(m),int(x))
    f=probe('lead.'+l,z,grid=corridorP,hist=True,dest=UP,seconds=413)
    reportF(f)
if __name__=='__main__':
    for a in sys.argv[1:]:tryZ(a)
~~~~~~

<a id="src-port-threshold-py"></a>
## port_threshold.py

[回到本节](README.md)

~~~~~~python
"""Fare discovery for the paired static rider tests."""
from port_final import *
def pairP(m,n,style=0,cut='H'):
    edge=110
    r=finalRows()
    base=min(a[0]for a in r)
    z=pressZ(r,'M',n,m,0)
    s=z.source
    s=chan.inject(s,'    if(vx){',f'    if(vx||(hx&&day<{edge-base})){{')
    # Exact X amount needed at either deadline. 1.201^3 < 1.79; chart <= 18.
    s=chan.inject(s,'    if(g>=1324||x>=365)return;',f'''    if(g>=1324||x>=365)return;
    auto reach=[&](int frames,int cx){{
        if(frames<1)return false;
        int u=max({{325*XS,int(a.r),int(a.wr[0])}});
        int k=frames<=12?148:179;
        return u>=HI||1LL*(cx-x-6*frames)*72000<=1LL*k*frames*(2*u+246*(frames+1));
    }};
    if(!reach(stopAt-day,252)&&!reach({edge-1-base}-day,132))return;''')
    if style:
        key={1:'if(x>=117&&y>=155)key|=K(a.d>=0)<<58;',
         2:'''if(y>=133){
           key|=K(a.d>=0)<<58;
           key|=K(min(31,max(0,int(a.r)+299)/300))<<48;
           key|=K(min(7,(int(a.clk)+1)/2))<<53;
           key|=K(bool(a.i1))<<59;
        }''',
         3:'''key|=K(a.d>=0)<<58;
        if(x>=63)key|=K(min(127,max(0,int(a.r)+99)/100))<<48;
        key|=K(min(12,int(a.clk)))<<38;
        key|=K(bool(a.i1))<<59;
        key|=K(min(3,(int(a.grace)+1)/2))<<60;''',
         4:'''key|=K(a.d>=0)<<58;
        key|=K(min(127,max(0,int(a.r)+69)/70))<<48;
        key|=K(min(12,int(a.clk)))<<38;
        key|=K(a.leg+2*a.i1)<<59;
        key|=K(a.d<=0?0:min(7,(a.d-1)/500+1))<<34;
        key|=K(max(0,int(a.ax)/700))<<43;
        key|=K(max(0,int(a.ay)/700))<<55;'''}[style]
        s=chan.inject(s,'    if(day<=6)key|=',f'    {key}\n    if(day<=6)key|=')
    return Scheme('twin',z.ticks,m,s)
def twinP(tag):
    m,n,sty,prev,act=tag.split('.')
    s=pairP(int(m),int(n),int(sty))
    r=trialsH('twin.'+tag,s.ticks,s.mode,s.source,hist=act=='hist',lens=act=='cut',
          prior=UP/(prev+'.bin') if prev!='_'else None,
          folder=UP,footprint=corridorP())
    reportF(r)
if __name__=='__main__':
    for z in sys.argv[1:]:twinP(z)
~~~~~~

<a id="src-port-total-py"></a>
## port_total.py

[回到本节](README.md)

~~~~~~python
"""Broad late cap audit. First exploratory try using tunnel6a.extra.verify(200)
stopped as expected at require(n<=140,"days") (phase exit 3). The driver
here extends just the scalar guard and compares its 136-row common prefix.
"""
import sys,time,json,tempfile
from pathlib import Path
PORT=Path(__file__).resolve().parent
sys.path.insert(0,str(PORT.parent/'arcade6'))
import bridge8 as b
def more(n=200):
    with tempfile.TemporaryDirectory(dir=PORT/'tmp')as d:
        t=Path(d)
        src=b.change(b.wrap(),'n<=140','n<=200')
        a,g,s=b.build(t,b.source(),b.landscape(),src)
        begin=time.monotonic()
        v=b.wsl(a,g,str(n),t/'unused',timeout=393)
        h,*rows=[list(map(int,z.split()))for z in v.splitlines()]
        print('late cap',h,rows[-1],round(time.monotonic()-begin),flush=True)
    x=b.read(PORT.parent/'tunnel6a'/'wide.json')
    b.need(x['rows']==rows[:136] and h==[n,20090,20090],'late common part')
    return dict(head=h,rows=rows,src=s)
if __name__=='__main__':
    p=PORT/'tmp'/'extended.json'
    save='--write'in sys.argv
    b.need(not(save and p.exists()),'unique')
    b.record(p,more(),save)
~~~~~~

<a id="src-port-wall-py"></a>
## port_wall.py

[回到本节](README.md)

~~~~~~python
"""Final authority: no early west burial.  Intermediate admission
questions cannot be interpreted as upper bounds on a playable trajectory."""
from port_clear import *
from port_finance import *
def validP(k):
    if k in ('slab0','slab1'):
        z=squareP(128,int(k[-1]))
        return (z.ticks,z.mode,z.source,corridorP(),'box128.0'if k=='slab0'else None,
                None if k=='slab0'else 'slab0')
    return nestedP(k)
def receiptP():
    x=sealedP()
    # Supersede the exploratory early-release path. The late cut remains.
    for k in ('slab0','slab1'):
        r=cverify(k,validP,compute=False)
        need(r['n']==26 and r['m']==64 and ('terminal'in r['summary'])and
             int((AUD/(k+'.out')).read_text().split()[1])==1,'slab audit')
        x['rows'][k]=r
        for i,v in r['summary'].items():x['total'][i]+=v
    a,b=[x['rows']['slab'+str(k)]for k in range(2)]
    need(a['summary']['terminal']>0 and a['summary']['tainted']>0 and b['summary']['terminal']==0
        and b['prior']=='slab0'and a['masks']==b['masks'],'slab difference')
    return x
if __name__=='__main__':launchP(sys.argv[1:],validP)
~~~~~~

<a id="src-port-west-py"></a>
## port_west.py

[回到本节](README.md)

~~~~~~python
"""Test the same P(d,g,X,v) with the west and upper query both fed by
the original *6b* coverage, not by each other."""
from portico import *
def westP(cut=175,hot=0,m=3):
    terms=all_bays()['pay']
    rows=[p for p in terms if p[0]+8<cut]
    d0=min(p[0]for p in rows)
    n=cut-d0-1
    s=text6c(port6a(n,555,1350,m,hot).source,rows,d0)
    s=between(s,'    if(x<12||y>211)return;\n    req(x<=324&&y>=12,"headroom");', '    census(0,x);census(1,g-1255);',r'''    req(y>=12,"headroom");
    int g=1472-y;
    if(g>=1416){
        early(x,y,q,a);return;
    }
    if(x<12||y>211)return;
    req(x<=324,"column");
    Meta &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    K key=address(x,y,q,a,0);
    if(!permitted(x,y,q,a))return;
    int left=stopAt-day;
    if(max(g+1,1337)+5*left<1416)return;
''')
    return Scheme('west',n,m,s),harbor_grid
def pilotP(c):
    a,h=westP(c)
    return probe('western'+str(c),a,grid=h,dest=UP,seconds=211)
if __name__=='__main__':
    for c in sys.argv[1:]:pilotP(int(c))
~~~~~~

<a id="src-port-wings-py"></a>
## port_wings.py

[回到本节](README.md)

~~~~~~python
"""Split early re-burial from late last release.  The additional launch
is not a chargeable primary step; it goes straight to the horizontal stage."""
from port_bury import *
def repeatP(arm,n,m=0):
    t=guardP(arm,n,5000 if arm=='AL'else 325,m)
    s=t.source
    if arm!='AL':
        s=chan.inject(s,'a.wr[0]>170*XS||a.wl[0]>170*XS','a.wr[0]>325*XS||a.wl[0]>325*XS')
    return Scheme(t.tag,n,m,s)
def nestedP(k):
    if k in ('AL','AE','BE'):
        v=repeatP(k,dict(AL=15,AE=23,BE=7)[k])
        return v.ticks,v.mode,v.source,stoneP(),None,None
    if k in ('sealA','sealB'):
        z=bothP(k[-1])
        return z.ticks,z.mode,z.source,corridorP(),None,None
    return coreP(k)
if __name__=='__main__':launchP(sys.argv[1:],nestedP)
~~~~~~

<a id="src-portico-py"></a>
## portico.py

[回到本节](README.md)

~~~~~~python
"""What can a real early transfer out of 6a possibly buy?
Rebuild from the K surface and the previously audited corridor."""
from pathlib import Path
import sys
PORT=Path(__file__).resolve().parent
sys.path.insert(0,str(PORT.parent/'terrace12'))
from verify_terrace import *
from collections import defaultdict as DD
UP=PORT/'tmp'
UP.mkdir(exist_ok=True)
def head6():
    need(sh(TER/'certificate.json')=='18af61c0eedb8b865943b927b032d76146a0f59810f3c3efdef12199067e82fb','Terrace')
    return cert('terrace12')
def plan6():
    b=anchor.before
    slots=b.bump(anchor.afloat(186)+waf8.tails8()+[(('@','6b','6c','7'),'cove',21)],dict(upper=284,reverseAgain=21))
    need([list(q)for q,_,_ in slots]==[q for q,k,c in cert('chicane6c')['dfa']['rules']],'word identity')
    return b,slots
def bands6(i=0,j=0,k=0):
    b,a=plan6()
    p=b.build(b.bump(a,dict(upper=284+i,western=256+j,reverse=227+k)))
    d=b.sweep(p)
    return sorted((d[v][0]+f+c,v[-1],c,' '.join(d[v][1]))for v,f,c,key in p[b.START])
def p6():
    r=read(P/'ridge6c'/'certificate.json')
    seq=stages186()
    need(list(r['closure']['tests'])==[q[0]for q in seq],'sequence')
    return dict((q[0],q[1:])for q in seq)
if __name__=='__main__':
    print(bands6());print(list(p6()))
~~~~~~

<a id="src-threshold-lean"></a>
## Threshold.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 1800000
namespace Portico

/- Certificate interface. A card can only justify the stated predicate and
   deadline, not an equality of optimum values for all its members. -/
structure Offer where
  date : Nat
  lo   : Nat
  hi   : Nat
  col  : Nat
  rate : Nat
def Offer.covers (p : Offer) (t g x v : Nat) : Prop :=
  p.date ≤ t ∧ p.lo ≤ g ∧ g ≤ p.hi ∧ x ≤ p.col ∧ v + 6 ≤ 6 * p.rate

theorem offerOrder (p : Offer) {d t g x v : Nat}
    (h : p.covers d g x v) (k : d ≤ t) : p.covers t g x v := by
  unfold Offer.covers at *
  exact ⟨Nat.le_trans h.1 k,h.2⟩

theorem atomic (C : Offer → Prop) (d g x v : Nat)
    (q : ∃ p, C p ∧ p.covers d g x v)
    (safe : ∀ p, C p → p.covers d g x v → 102 ≤ p.date)
    : 102 ≤ d := by
  obtain ⟨p,c,h⟩ := q
  exact Nat.le_trans (safe p c h) h.1

theorem future (C : Offer → Prop) (d g x v n T : Nat)
    (q : ∃ p, C p ∧ p.covers d g x v)
    (safe : ∀ p, C p → p.covers d g x v → T ≤ p.date + n)
    : T ≤ d+n := by
  obtain ⟨p,c,h⟩ := q
  have := safe p c h
  have := h.1
  omega

theorem positiveMask (P : Prop) (uncovered : ¬P → False) : P :=
  Classical.byContradiction uncovered

theorem filters (P B D E : Prop)
    (early : P → B ∨ D) (defer : P → D → B ∨ E) (last : P → E → B) :
    P → B := by
  intro x
  exact (early x).elim id (fun y => (defer x y).elim id (last x))

-- suffix shadow sufficient for a bad-budget proof; not a converse
def Shadows {X : Type} (F : X → Nat → Prop) (a b : X) (c d : Nat) : Prop :=
  ∀ n, F b n → ∃ m, F a m ∧ c + m ≤ d + n
theorem shadowBound {X : Type} (F : X → Nat → Prop) (a b : X) (c d T : Nat)
    (s : Shadows F a b c d) (lb : ∀ n, F a n → T ≤ c+n) :
    ∀ n, F b n → T ≤ d+n := by
  intro n f
  obtain ⟨m,t,k⟩ := s n f
  exact Nat.le_trans (lb m t) k
theorem sameEarlier {X : Type} (F : X → Nat → Prop) (a : X) {c d : Nat} (cheaper : c ≤ d) :
    Shadows F a a c d := fun n h => ⟨n,h,Nat.add_le_add_right cheaper n⟩
theorem stack {X : Type} {F : X → Nat → Prop} {a b e : X} {c d k : Nat}
    (s : Shadows F a b c d) (t : Shadows F b e d k) : Shadows F a e c k := by
  intro n h
  obtain ⟨j,f,u⟩ := t n h
  obtain ⟨i,g,v⟩ := s j f
  exact ⟨i,g,Nat.le_trans v u⟩

theorem firstSplit (d : Nat) : d ≤ 109 ∨ (110 ≤ d ∧ d ≤ 118) ∨ 119 ≤ d := by omega
theorem tagLimit (d : Nat) (h : d ≤ 109) : d < 115-5 := by omega
theorem longWidth (x : Nat) (h : x ≤ 2023) : x < 2092 ∧ x ≤ 2031 := by omega
theorem wholeFirst (t : Nat) (x : 102 ≤ t) : t + 17 ≥ 119 := by omega
theorem clipDay (d k : Nat) (a : 102 ≤ d) (b : d + k ≤ 119) : k ≤ 17 := by omega
theorem horizontal (t : Nat) (b : 110 ≤ t) : 118 ≤ t+8 ∧ 119 ≤ t+9 := by omega
theorem twoSlots : (8+18)*16667 < 500000 := by decide
theorem remote (x d n : Nat) (h : x ≤ 2134) (g : d ≤ 6) (f : n ≤ 5) :
    x+d+n < 2212 := by omega
theorem relativeV (r d : Nat) (a : 120 ≤ r) (c : 1 ≤ d) :
    109+d+10 ≤ r+d-1 ∧ 106+14 ≤ r := by omega
theorem lastContact (r d j t : Nat) (a : 120 ≤ r) (c : 1 ≤ d) (m : t ≤ 109+d+j) :
    t+10 ≤ r+d-1+j := by omega
theorem upCold (s : Nat)
    (arm : 121+1 ≤ s ∨ 129 ≤ s ∨ 110+16 ≤ s ∨ 110+7+15 ≤ s ∨ 120+7 ≤ s) :
    145 ≤ s+23 ∧ 129 ≤ s+7 := by omega
theorem firstSlab (d t : Nat) (a : 102 ≤ t) (i : 26 < d) :
    129 ≤ t+d := by omega
theorem release (d t : Nat) (c : 129 ≤ t) (i : 15 < d) : 145 ≤ t+d := by omega
theorem earlyDrop (h n : Nat) (b : 1324 ≤ h) (k : h ≤ 1306 + 8*n) : 4 ≤ n+1 := by omega
theorem lateDrop (h n : Nat) (b : 1345 ≤ h) (k : h ≤ 1306 + 8*n) : 6 ≤ n+1 := by omega
theorem fifth (v a b : Int) (x : -1 ≤ v) (y : v ≤ 1) (p : v ≤ a) (q : -v ≤ b) :
    -1 ≤ a ∧ -1 ≤ b := by omega
theorem collapse (x y z : Nat) (t : x+10 ≤ y) (v : 204 ≤ x+z) :
    214 ≤ y+z := by omega
theorem westCold (t w : Nat) (k : 8 ≤ w) (h : 167 ≤ t ∨ 175 ≤ t+w) :
    175 ≤ t+w := by omega
theorem westFlow (t w u : Nat) (a : t+10 ≤ u) (k : 175 ≤ t+w) :
    185 ≤ u+w := by omega
theorem oldThermal (r s : Nat) (h : 120 ≤ r) (u : 171 ≤ s) :
    185 ≤ s+(r-106) := by omega
theorem returnFee (r s : Nat) (h : 120 ≤ r) (u : 168 ≤ s+40) :
    155 ≤ s+(r-93) := by omega
theorem resetC (t : Nat) (k : 155 ≤ t) :
    214 ≤ t+26+34 ∧ 185 ≤ t+26+8 := by omega
theorem shortCycle (t : Nat) (k : 102 ≤ t) :
    294 ≤ t+40+40+37+40+14+21 := by omega
theorem longCycle (t n : Nat) (k : 102 ≤ t) (h : 4 ≤ n) :
    294 ≤ t+40+37*n+15 ∧ 265 ≤ t+40+37*n := by omega
theorem charges (t v w : Nat) (h : 214 ≤ t+v) (k : 185 ≤ t+w) (l : 155 ≤ t) :
    294 ≤ t+80+v ∧ 265 ≤ t+80+w ∧ 236 ≤ t+80+1 := by omega
theorem route (n : Nat) (r : 664 ≤ n ∨ 666 ≤ n ∨ 859 ≤ n) :
    1559 ≤ 738+157+n := by omega
theorem completeBound (a b : Nat) (h : 1559 ≤ a) (k : 849 ≤ b ∨ 931 ≤ b) :
    2408 ≤ a+b := by omega
theorem westBound (a b : Nat) (h : 1559 ≤ a) (k : 931 ≤ b) : 2490 ≤ a+b := by omega
theorem timeP : 2408*17=40936 ∧ 2490*17=42330 ∧ 2887-2408=479 := by decide
~~~~~~

<a id="src-verify-portico-py"></a>
## verify_portico.py

[回到本节](README.md)

~~~~~~python
"""Verify the graph, memberships, table lineage, and arithmetic.
By default use the SHA-bound verified sweeps. --job rebuilds one complete
numerical job (in a new temporary directory), --probe also runs C#.
These are conditions on the model, not a translation proof of Celeste."""
from port_oracle import *
jobsP=NAMES_P+['slab0','slab1']
def runP(name):
    need(name in jobsP,'unknown job')
    return cverify(name,validP)
def verifyP(write=False,probe=False):
    target=PORT/'certificate.json'
    need(not write or not target.exists(),'do not replace a sealed certificate')
    ev=receiptP()
    refs=parentP()
    geo=geographyP()
    oracle=read(PORT/'probes.json')
    need(sh(PORT/'probes.json')=='f9f223caa0be1fee8d1b6182a662936684b2489ae9ea9505719c45f86613f8d0','positive and negative controls')
    if probe:oracleP()
    lean=chan.panes.proofs(False,PORT,'Threshold.lean','Portico')
    need(len(lean)==37 and oracle['deletion']['status']==5 and len(jobsP)==15 and list(ev['rows'])==jobsP,'roster')
    checks=totalsP()
    need(checks['bill']['optimal']is False and checks['inherited']==head6()['bill'],'scope')
    total=ev['total']
    files={p.name:sh(p) for p in sorted(PORT.iterdir())if p.suffix in ('.lean','.py')or p.name=='probes.json'}
    report=dict(parent=refs,geometryP=geo,margins=marginsP(),physical=physP(),tests=oracle,logic=lean,
        scans=ev,files=files,**checks,gameAdvanced=False)
    keep(target,report,write)
    print(sh(target),len(jobsP),total,checks['bill']['lower'],checks['bill']['west'])
    return report
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--job',choices=jobsP)
    parser.add_argument('--probe',action='store_true')
    parser.add_argument('--write',action='store_true')
    t=parser.parse_args()
    if t.job:
        need(not t.write,'read-only');runP(t.job)
    else:verifyP(t.write,t.probe)
~~~~~~
