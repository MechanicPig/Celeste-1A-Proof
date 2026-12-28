# delta12 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Delta.lean](Delta.lean)

- [delta_bench.py](#src-delta-bench-py)
- [delta_bill.py](#src-delta-bill-py)
- [delta_clear.py](#src-delta-clear-py)
- [delta_exit.py](#src-delta-exit-py)
- [delta_flex.py](#src-delta-flex-py)
- [delta_floor.py](#src-delta-floor-py)
- [delta_fresh.py](#src-delta-fresh-py)
- [delta_gate.py](#src-delta-gate-py)
- [delta_geo.py](#src-delta-geo-py)
- [delta_keys.py](#src-delta-keys-py)
- [delta_lace.py](#src-delta-lace-py)
- [delta_layers.py](#src-delta-layers-py)
- [delta_long.py](#src-delta-long-py)
- [delta_patch.py](#src-delta-patch-py)
- [delta_receipt.py](#src-delta-receipt-py)
- [delta_scissor.py](#src-delta-scissor-py)
- [delta_seam.py](#src-delta-seam-py)
- [delta_shed.py](#src-delta-shed-py)
- [delta_stone.py](#src-delta-stone-py)
- [delta_sym.py](#src-delta-sym-py)
- [delta_trim.py](#src-delta-trim-py)
- [delta_watch.py](#src-delta-watch-py)
- [mosaic.py](#src-mosaic-py)
- [mosaic_demo.py](#src-mosaic-demo-py)
- [slides.inc](#src-slides-inc)
- [split_cover.py](#src-split-cover-py)
- [Theorem.lean](#src-theorem-lean)
- [verify_delta.py](#src-verify-delta-py)

<a id="src-delta-bench-py"></a>
## delta_bench.py

[回到本节](README.md)

~~~~~~python
"""Only consume legitimate full inputs. No synthetic emulator checkpoints."""
from delta_bill import *
from delta_clear import reset12
from weft10 import co
g=co.g;m=co.video
def base12():
    s=g.sim.expand(g.ROW[17]);w=g.sim.expand(g.join(g.ROW))
    i=read(m.game('12'))['frame']-read(g.START)['frame']
    need(w[i:i+len(s)]==s,'cut')
    full=g.runs([dict(inputs=g.sim.compress(w),time=True,stop_on_room=False)])[0]
    run=next(m.bat('12',[dict(inputs=g.ROW[17],time=True)]))
    need(full['time']==2887*170000 and run['time']==135*170000 and run['detail']=='12a'
         and full['frames'][i:i+len(s)]==run['frames'],'whole through 12')
    return s,run
def canonical(a):
    ret=m.S.real(a)
    if a['forceMoveXTimer']>0 and a['forceMoveX']==0 and a['climbHopSolidPosition'][0]==3496:
        ret[31]=m.S.clocks(a['forceMoveXTimer'])
    return ret
def pieces():
    s,r=base12()
    edits=['','R','L','R,K','R,G','L,G','R,U,Z','R,G,K','L,G,J','G,U','R,J','R,X','D','D,R','L,J',
       'L,Z','R,D,X','G,K','K','R,K,X','R,U,X','U,X','U,G,K','R,D,J','R,G,J','L,G,K','D,X']
    t=s.index('R,U,X')
    # Real moving top, direct rider; consecutive hops from under it.
    controls=[g.ROW[17]]+[g.sim.compress(s[:t])+['5,U,X',f'{hold},L,G','36,L,G,U']for hold in [45,50,58,66]]
    todo=[];tags=[];info=[]
    for case,out in enumerate(m.bat('12',[dict(inputs=x,time=True,track=['FallingBlock']) for x in controls])):
        tape=g.sim.expand(controls[case])
        f=out['frames'];dates=[-1]+[a//170000 for a in out['times']]
        stone=next(t for t in out['tracked'].values()if t[0][1]==3496)
        m1=next((i for i,a in enumerate(stone)if a[2]!=-2784),None)
        j=next((i for i,z in enumerate(f)if case and i>65 and z[4]<=-119.9),None)
        info.append([case,len(f),dates[-1],out['stop'],m1,j,stone[-1][2]])
        lo=m1-3 if case else 0
        for r in range(lo,len(f)):
            d=dates[r+1]
            if d==dates[r]:continue
            for i,u in enumerate(dict.fromkeys([tape[r]]+(edits if not case else []))):
                tags.append((case,d,i,r));todo.append(dict(inputs=g.sim.compress(tape[:r]+[u]),player=True,time=True,rows='last'))
    buf={};stats=Counter();items={};moves=[]
    for (case,d,i,r),v in zip(tags,m.bat('12',todo),strict=True):
        need(d*170000==v['time'],'price')
        if v['stop']!='done':
            stats[v['stop']]+=1;continue
        p=v['player'];b=canonical(p)
        if not i:buf[case,d]=b
        a=buf.get((case,d-1))
        if a is None:continue
        if a[31]:stats['pointer']+=1
        if case and a[2]==1:stats['holder']+=1
        if case and(a[31]or b[31]):moves.append([case,d,*b[:3],b[31]])
        stats['sample']+=1
        item=tuple([d,0,a[0]-3400,a[1]+2920]+a[2:]+[b[0]-3400,b[1]+2920]+b[2:])
        items.setdefault(item,[case,d,r,i])
    need(stats['holder'] and stats['pointer']and all(isinstance(v[5],int)for v in info[2:]),'ride')
    return dict(inputs=controls,edits=edits,summary=info,stats=dict(stats),examples=moves,
        state=[sh(k)for k in (g.EXE,g.START,g.MOVIE,m.game('12'))],samples=list(map(list,items)),which=list(items.values()))
def bench12(inputs,alter='none',verbose=False):
    # Transfer test. In particular, a movie does not have to meet the
    # deadlines or to still be in the accepted component after day 79.
    s=reset12(hills12(extra=None)).source
    s=chan.inject(s,'    if(day>=until&&((x<231)||(x<=268&&y<=160)))return;','')
    if alter=='endframe':
        pass # Must reject the old, wrongly timed end-of-frame test.
    elif alter=='zero':
        s=chan.inject(s,'    if(shift){','    if(false){')
    elif alter=='remote':s=chan.inject(s,'+(b.kick?roll:0)','')
    elif alter=='direct':s=chan.inject(s,'(slab?roll:0)','(slab?0:0)')
    elif alter=='freeze':s=chan.inject(s,'return debt[min(day,until)];','return 0;')
    else:need(alter=='none','choice')
    src=m.probe_code(s)
    src=chan.inject(src,'if(w.y<=EV){','if(w.x>=421){')
    with tempfile.TemporaryDirectory(dir=DE)as folder:
        b=Path(folder);p=b/'samples';tilefile=b/'map';tilefile.write_bytes(geom12().encode())
        p.write_bytes(''.join(' '.join(map(str,[i,*r]))+'\n'for i,r in enumerate(inputs)).encode())
        try:
            v=wsl(chan.hall.compile(b,src),tilefile,p,'64',*(['full']if verbose else[]))
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as err:
            file=DE/f'probe-error-{time.time_ns()}.log'
            file.write_text(str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print(file.name,str(err.stderr)[:270]);raise
    t=v.strip().splitlines()[-1].split()
    if not(t[0]=='tested'and int(t[1])==len(inputs) and (int(t[3])>0)==(alter!='none')):
        p=DE/f'probe-miss-{time.time_ns()}.log'
        p.write_text(v,encoding='utf8')
        print(p.name,v[:560]);raise ValueError(t)
    return dict(roll=list(map(int,t[1::2])),rejects=[int(f.split()[1])for f in v.splitlines()if f.startswith('miss ')])
if __name__=='__main__':
    path=DE/'oracle.json'
    if not path.exists():keep(path,pieces(),True)
    snaps=read(path)
    print(snaps['summary'],snaps['stats'],len(snaps['samples']),flush=True)
    for a in (sys.argv[1:]or ['none','direct','remote','freeze']):
        print(a,bench12(snaps['samples'],a,True)['roll'],flush=True)
~~~~~~

<a id="src-delta-bill-py"></a>
## delta_bill.py

[回到本节](README.md)

~~~~~~python
"""Milestones after 9. Price scripts separately from non-scripted movement."""
from delta_fresh import *
from fractions import Fraction as F
st_old='ff695717fecdf4232914d07a39dccb3963936e978c8a92ad08ffec20dbaa0523'
def parents12():
    c=cert('shuttle10')
    need(sh(SH/'certificate.json')==st_old,'parent id')
    need(c['bill']==bill10()['bill'],'parent arithmetic')
    for k,a in c['files'].items():need(a==sh(SH/k),'Shuttle source')
    for k,a in c['parents'].items():need(a==sh(P/k/'certificate.json'),'Shuttle upstream')
    return {**c['parents'],'shuttle10':st_old,**{k:sh(P/k/'certificate.json')
            for k in ('cleft11','fulcrum11','sluice12','sieve','keystone12','isthmus')}}
def checklines(file,*seq):
    p=KB/(file+'.cs');s=p.read_text(encoding='utf-8-sig');j=0;out=[]
    for t in seq:
        i=s.index(t,j);out.append(s.count('\n',0,i)+1);j=i+len(t)
    return file,sh(p),out
def tape_eligible():
    a=atlas()[1]['11z']
    c=[q for q in a['entities'] if q['type']=='cassette']
    need(a['spawns']==[[3344,-2480]]and len(c)==1 and [c[0][k]for k in ('x','y','nodes')]==
        [3264,-2608,[[3112,-2560],[3328,-2504]]],'cassette')
    script=[
      checklines('Cassette','IEnumerator EaseIn()','alpha += Engine.DeltaTime / 0.5f','yield return 1.5f;',
           'IEnumerator EaseOut()','alpha -= Engine.DeltaTime / 0.5f','private IEnumerator CollectRoutine',
           'level.PauseLock = true;', 'level.Frozen = true;', 'Tag = Tags.FrozenUpdate;',
           'p < 1.5f; p += Engine.DeltaTime','yield return null;', 'yield return 0.25f;',
           'float duration = 0.4f;','p < 1f; p += Engine.DeltaTime / duration', 'yield return null;',
           'yield return message.EaseIn();','yield return message.EaseOut();','duration = 0.25f;',
           'p < 1f; p += Engine.DeltaTime / duration','yield return null;',
           'player.StartCassetteFly','level.Frozen = false;'),
      checklines('Level','public void UpdateTime()','if (!Completed && TimerStarted)','Session.Time += ticks;',
           'wasPausedTimer += Engine.DeltaTime;','UpdateTime();','else if (FrozenOrPaused)',
           'foreach (Entity item in base[Tags.FrozenUpdate])','item.Update();'),
      checklines('CassetteBlock','private void ShiftSize(int amount)','MoveV(amount);','bool TryActorWiggleUp',
           'for (int i = 1; i <= 4; i++)','actor.Position -= Vector2.UnitY * i;')]
    # Omitting a yield per timed interval is deliberate. Give the two
    # boundary updates, and still ask for only 232 paid frames.
    dt=fp(4473933/268435456)
    def steps(duration,wait=0):
        n=0
        d=fp(duration);k=dt if wait else fp(dt/d);v=d if wait else 0
        while (v>0 if wait else v<1):
            v=fp(v-k if wait else v+k);n+=1
        return n
    counts=[steps(s,w)for s,w in [(1.5,1),(.25,1),(.4,0),(.5,0),(1.5,1),(.5,0),(.25,0)]]
    need(sum(counts)-2*len(counts)-2>=232 and counts[:3]==[90,15,24],'pre-launch toll')
    return dict(sources=script,waits=counts,charge=232)
def continuations():
    g=cert('bubblegate')['cut']['adj']
    need('12'in g['11:E']and'12'in g['12a'],'both directions')
    reach=[['12']];hits={};char={}
    for n in range(1,7):
        reach=[r+[u]for r in reach for u in g[r[-1]]if u not in ('1','11z')and r[-1]!='end']
        a=[p for p in reach if p[-1]=='end']
        if a:hits[str(n)]=a
    need(path0(g,'1','end')[0]>6,'restart')
    need(list(hits)==['2','4','5','6'] and [len(a)for a in hits.values()]==[1,3,2,12],'words')
    need(sorted(p[1]for p in hits['4'])==['11:E','12a','12z'],'four')
    need(all('12a'not in p[0:-2] for p in hits['5']),'five')
    for p in hits['6']:
        need(p[-2:] ==['12a','end'],'last')
        if p.count('12a')==1:char['cold']=char.get('cold',0)+1
        else:
            need(p[1] in ('11:E','12a','12z'),'older body')
            char[p[1]]=char.get(p[1],0)+1
    return hits,char
def main12(j=146):
    # With no terminal room prior to 12a, a first entrance from room 12
    # has no upward lift from 12. A reset never gets both stock and age.
    h,counts=continuations()
    kprice=cert('sluice12')['vertical']['price']
    need(kprice==51 and cert('arc12a')['cold']['minimum']==62,'vertical price')
    cut=79
    L=[cut+1,26+67];need(min(L)==80 and min(L)>54,'12')
    # Cold / hot prices must not be paired with the wrong event.
    # The tight receipt proves l+k>=94, but l+a>=95 for the car.
    early=[min(94,cut+1+15),min(95,cut+1+15)]
    after=[min(early[0]+62,early[1]+51)-kprice,26+min(67+2,54+15)]
    need(after==[95,95],'arrival')
    paths=[z+kprice for z in after]+[pay+26+15+kprice for pay in L]
    need(min(paths)==j and max(j-1-pay for pay in L)==65,'ordinary episode')
    # Choices as in Arc12a, but separate a repeated 12a.
    four11=160+3+11+53
    fourE=160+min(L)
    fourZ=160+26+53
    need(all(p[-4:]==['11:E','12','12a','end'] for p in h['5']),'re-enter 12')
    five=5*37+11+37
    six=6*37+min(37,26,3+11)
    lower=min(min(paths)+80,four11,fourE,fourZ,five,six)
    return dict(lines=h,types=counts,approach=L,ordinaryClocks=early,plus51=after,patterns=paths,
         broad=[four11,fourE,fourZ,five,six],common=lower)
def whole12(common,flight=232,base=None):
    d=cert('shuttle10')
    v=d['bill']
    if base is None:base=v['first9']
    z=postZ()
    g=cert('bubblegate')['cut']['adj']
    need(z['edges'][2][0]==path0(g,'11z','10a')[0]==3,'resume cost')
    need(path0(g,'11z','11:E')[0]==4 and z['edges'][3][0]==2,'upper loop')
    need(v['after9']==[776,791]and min(d['through11'])==376,'entry charge')
    # Rows are: ordinary eastern branch / ordinary western branch /
    # Z before first east chamber, no scripted flight / same, flight.
    east,west=v['segment'];Q=185
    first=[east+199,west+121+174]
    early=[east+Q,west+min(135,121+Q)]
    second=[t+111+102 for t in early]
    fly=[k+flight+225 for k in second]
    late0=111+111+102+225
    late1=142+74+111+102+225
    core=min(102+40,86+31+40)+common+47
    arms=[[a+core,a+late0,a+late1,b+core,b+37+111+102+225,b+late1,c]
          for a,b,c in zip(first,second,fly,strict=True)]
    gap=[min(x)for x in arms];cls=[base+x for x in gap]
    guard=cert('fuse')['guard'];lo=min(guard,*cls);w=min(guard,cls[1])
    return dict(core=core,upper_guard=guard,first=first,early=early,second=second,arms=arms,
           raw=cls,bill={**v,'after9':gap,'first9':base,'lower':lo,'west':w,'gap':v['upper']-lo,
                          'ms':17*lo,'westMs':17*w})
if __name__=='__main__':
    print(tape_eligible()['waits']);z=main12();print(z['broad']);print(whole12(z['common']))
~~~~~~

<a id="src-delta-clear-py"></a>
## delta_clear.py

[回到本节](README.md)

~~~~~~python
"""A deferred Y request can touch a floor on its very first attempted
pixel. Supply both the old credit and a zero remainder whenever such
a request is possible, not just when the final coordinate changes."""
from delta_fresh import *
locks=DE/'locks'
def reset12(z):
    s=chan.inject(z.source,'    if(b.kick)b.kick--;','''    if(b.kick)b.kick--;
    if(shift){
        b.ay=max<int>(b.ay,Q/2);b.by=max<int>(b.by,Q/2);
    }''')
    return Scheme(z.tag,z.ticks,z.mode,s)
def covered12(k):
    z,p=snap12(k)
    return reset12(z),p
def billrow12(k,fn=covered12,mode='both',san=False):
    z,p=fn(k)
    return go(k,z,geom12,p,locks,mode,san,timeout=550)
if __name__=='__main__':
    mode='both'
    for k in sys.argv[1:]:
        if k in ('make','check','read','both'):mode=k
        else:billrow12(k,mode=mode)
~~~~~~

<a id="src-delta-exit-py"></a>
## delta_exit.py

[回到本节](README.md)

~~~~~~python
"""Re-evaluate the open end of a covered prefix, keeping its earlier
charges and platform dates. Statistics are upper envelopes only."""
from split_cover import *
def delay(n):
    v=[-10**8]*11+[0];row=[0]
    for _ in range(n):
        v=daily(v);row.append(max(v))
    return row
def tally_joint(mark):
    rows=delay(16)
    return f'''    if(day>=80){{
        constexpr int rise[17]={cpp(rows)};
        int ordinary=1000*max(2744,2921-y)+4001+rise[94-day];
        int easy=1000*max(2744,2921-y)+(q==N||q==B?3000:4001)+rise[94-day];
        int hot=(q==N||q==B||q==F||q==U)?3000:4001;
        auto &r=result[day-76][q];
        r[0]++;r[1]=max(r[1],ordinary);r[2]=max(r[2],easy);
        r[3]=max(r[3],2920-y);r[4]=max(r[4],hot);r[5]=max(r[5],int(a.u)+20000);
        if({int(mark)}>0&&ordinary<2797000)return;
    }}'''
def count12(key='sap',step=4,mark=False):
    z,old,cuts=schedule(key)
    m=cache12/key
    keep(m/'program.json',meta(z,key,old,cuts,locks))
    f=m/f'feed{step-1}.sky'
    need(sh(f)==read(m/f'feed{step-1}.json')['sums'][f.name]and cuts[step]==76,'checkpoint')
    v=compiler(z)
    v=chan.inject(v,'void early(int x,int y,int q,Sky a){','''int result[17][10][6];
void early(int x,int y,int q,Sky a){'''+tally_joint(mark))
    v=chan.inject(v,'    if(high<stopAt)exportSky(argv[11]);','''    for(int d=1;d<=16;d++)for(int q=0;q<10;q++)if(result[d][q][0]){
        cout<<"edge "<<d+76<<" "<<q;for(int i:result[d][q])cout<<" "<<i;cout<<endl;
    }
    if(high<stopAt)exportSky(argv[11]);''')
    with tempfile.TemporaryDirectory(dir=m)as t:
        d=Path(t);c=d/'map';c.write_bytes(geom12().encode())
        args=[c,'92','64','0','-',locks/(old+'.bin'),d/'temp','76','92',f,'-','-','-']
        y=wsl(chan.hall.compile(d,v),*args,timeout=400)
        data=[list(map(int,a.split()[1:]))for a in y.splitlines()if a.startswith('edge ')]
        print('max',max(x[3]for x in data),max(x[4]for x in data),'events',sum(r[2]for r in data))
        print(*[x for x in data if x[3]>=2797000][:10])
        print([q[:54]for q in y.splitlines() if q.startswith('Goal')])
        return dict(table=data,closure=sh(f),count=sum(r[2]for r in data),src=hashlib.sha256(v.encode()).hexdigest())
if __name__=='__main__':
    k=sys.argv[1];f=DE/('edge-'+k+'.json');keep(f,count12(k),not f.exists())
~~~~~~

<a id="src-delta-flex-py"></a>
## delta_flex.py

[回到本节](README.md)

~~~~~~python
"""Use one consistent slice of a descending stone during each substep.
Between substeps choose the slice anew. This is a relaxation."""
from delta_stone import *
import struct
def fp(x):
    return struct.unpack('f',struct.pack('f',x))[0]
def shift_table(limit=67,t=23):
    v=res=total=0;dt=4473933/(1<<28)
    s=[0]*(t+13)
    while len(s)<=limit:
        v=min(160,fp(v+fp(500*dt)))
        res=fp(res+fp(v*dt));r=round(res)
        need(0<=r<=3,'linear brake')
        res=fp(res-r);total+=r
        s.append(total)
    return s[:limit+1]
def table12(limit=65,origin=23):
    d=shift_table(limit,origin)
    if limit>68:d=[min(72,x)for x in d]
    else:need(d[-1]<=61,'lower stone squeeze')
    return ('constexpr int until='+str(limit)+',debt[]={'+','.join(map(str,d))+'};\n'
          'inline int offset(){return debt[min(day,until)];}\n')
def build_table(s):
    s=s.replace('Meta rooms[2]','Meta rooms[64]')
    s=between(s,'bool blank;', 'bool solid[','''bool blank;
int chart;
inline void use(Sky){}
''')
    s=s.replace('return rooms[blank][y][x]','return rooms[chart][y][x]')
    s=s.replace('x>92&&x<116&&y>136&&y-h0<160','chart&&x>92&&x<116&&y>135+chart&&y-h0<159+chart')
    s=chan.inject(s, '    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){\n        blank=b;',
        '''    for(chart=0;chart<=1+debt[until];chart++)for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        if(chart && (x<82||x>126||y<120)){
            Meta &t=at(x,y);
            t=rooms[0][y][x];
            for(int h=0;h<2;h++){
                if(y<=135+chart||y-(h?11:6)>=159+chart)continue;
                if(x<82)t.edge[h][1]=min(t.edge[h][1],92);
                if(x>126)t.edge[h][0]=max(t.edge[h][0],116);
            }
            continue;
        }''')
    s=chan.inject(s,'void print(K id,Sky a){',r'''// If the occupied vertical interval differs only outside the
// queried band, the two environments have identical local replies.
struct Choices{int n;unsigned char code[48];};
Choices choose[3][62][251];
void precompute(){
    for(int ph=0;ph<=2;ph++)for(int c=0;c<=debt[until];c++)for(int y=0;y<=250;y++){
        auto &p=choose[ph][c][y];
        int a=y-((ph==0)?15:17),b=y+(ph==0?4:6);
        for(int t=0;t<=c;t++){
            int f=136+t;
            if(f>=b||f+24<=a){
                if(!p.n)p.code[p.n++]=0;
                continue;
            }
            if(t>0&&f<=a&&f+23>=b)continue;
            req(p.n<48,"number of slices");
            p.code[p.n++]=t+1;
        }
        // The no-stone version before the stone appears is sufficient;
        // after it passes the entire band, include it again if necessary.
        if(136+c>=b&&136+24>a&&p.code[0]!=0)p.code[p.n++]=0;
        req(p.n>0&&p.n<=48,"nonempty");
    }
    chart=1;
}
void print(K id,Sky a){''')
    s=s.replace('make_board(f);','make_board(f);precompute();')
    return s
def tag12(s):
    # kick is free because room 12 has no springs.
    s=between(s,'    if(bouncing(x,y)','    settle(x,y,q,a);\n}', '')
    s=su.overlay(s,[('jump=half=high=0;kick&=128;', 'jump=half=high=0;'),
       ('if(kick&127)kick--;',''),('p.jump||p.high||p.half||(p.kick&127)','p.jump||p.high||p.half'),
       ('105*YS,160*YS,3150,185*YS','105*YS,160*YS,3150'),
       ('n==3150?p.half:(p.kick&127)','p.half'),
       ('n==3150?c.half:c.kick','c.half'),('            c.kick|=p.kick&128;',''),
       ('    key|=K(a.kick>=128)<<62;','    key|=K(bool(a.kick))<<62;')])
    s=chan.inject(s,'    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;', '''    if((x==92||x==116)&&y>=136&&y<=146+offset())s.kick=13;
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;''')
    return s
def periods12(s):
    s=chan.inject(s,'void bank(int x,int y,int q,Sky b){','void paid(int x,int y,int q,Sky b,bool support,bool optional){')
    s=s.replace('if(!t.floor||a.d<0||t.poison)continue;', 'if((!t.floor&&!support)||a.d<0||(!optional&&t.poison))continue;')
    s=s.replace('if(!t.poison&&b.clk>=6)a.charged=1;', 'if((optional||!t.poison)&&b.clk>=6)a.charged=1;')
    s=s.replace('if(t.floor&&a.u<=0)continue;','if(!optional&&t.floor&&a.u<=0)continue;')
    s=chan.inject(s,'void drive(){',(DE/'slides.inc').read_text(encoding='utf8')+'\nvoid drive(){')
    s=s.replace('horizontal(X(k),Y(k),phase(k),z.a);','slideX(X(k),Y(k),phase(k),z.a);')
    s=s.replace('vertical(X(k),Y(k),phase(k),z.a);','slideY(X(k),Y(k),phase(k),z.a);')
    return s
def flex12(kind=3,limit=65,origin=23):
    s=fixed12(kind)
    s=chan.inject(s,'Meta rooms[2]',table12(limit,origin)+'Meta rooms[2]')
    s=tag12(build_table(s))
    s=periods12(s)
    s=s.replace('    if(y>240)return;', '''    if(y>240)return;
    if(day>=until&&((x<231)||(x<=268&&y<=160)))return;''')
    s=s.replace('if(x>=330)census(4,g-2679);','if(x>=116&&x<=148&&g>=2838)census(4,g-2679);')
    return s
def variants12(n,kind=3,mode=64,rule=None,limit=65,origin=23):
    s=flex12(kind,limit,origin)
    if rule:s=su.pcode(s,rule)
    return Scheme('flex12',n,mode,s)
if __name__=='__main__':
    peek12(sys.argv[1],variants12(*map(int,sys.argv[2:])))
~~~~~~

<a id="src-delta-floor-py"></a>
## delta_floor.py

[回到本节](README.md)

~~~~~~python
"""Unit regression for a blocked downward pixel. No emulator involved."""
from delta_scissor import *
def blocked():
    # A local transfer at X=3482, g=2712. Hypothetical old follow,
    # commanded down one pixel on a floor. Neutral jump in the same read.
    def pose(y,ay,by,u,c,j):
        v=[82,y,0,0,0,u,-u,1800,1800,ay,by]+[0]*8
        return v+[12,0,0,0,j,0,0,0,0,0,1,1,c,0,0,0]
    row=[52,0]+pose(208,36,3564,0,7,0)+pose(206,901,2700,6300,6,11)
    need(len(row)==72,'domain')
    return [bench12([row],case,True)['roll']for case in ['none','zero']]
if __name__=='__main__':
    print(blocked(),flush=True)
    src=read(DE/'oracle.json')
    print('old seam',bench12(src['samples'],'endframe')['rejects'][:12],flush=True)
    t=check_bench(True)
    print([a['roll']for a in t['tests'].values()])
~~~~~~

<a id="src-delta-fresh-py"></a>
## delta_fresh.py

[回到本节](README.md)

~~~~~~python
from delta_long import *
def snap12(k):
    if k=='watchR':
        s=watch12(38,4)
        return Scheme('watchR',s.ticks,64,chan.inject(s.source,'&&day<=23)','&&day<=22)')),None
    if k=='basin':return hills12(limit=53,n=66,k=4,orig=23),None
    if k=='ford':return hills12('roll12',53,66,4,orig=23),'basin'
    return case12(k)
if __name__=='__main__':
    for k in sys.argv[1:]:
        v=price12(k,snap12)
        if v['data']['first']==0 and k!='watchR':break
~~~~~~

<a id="src-delta-gate-py"></a>
## delta_gate.py

[回到本节](README.md)

~~~~~~python
"""A qualification is at the eastern seam of 12 and first high
point of 12a, not merely the existence of a horizontal sweep."""
from delta_patch import *
su.rules['sap12']=r'''
    if(day<=22)flags|=1+2;
    if(x>=122 && day<=42 && y>=138){
        flags|=2+1+8;
        if(channel>=1260)flags|=32;
    }
    if(x>=155&&x<=225&&y>=163){
        flags|=1+2+4;
        if(channel>=1100)flags|=32;
        if(channel>=1450)flags|=8+128;
    }
    if(x>=226&&y>=160){
        flags|=1+2+8;
        if(a.r>1200)flags|=32;
        if(channel>1500)flags|=128;
    }
'''
def couples(s,clock=94):
    # Height debt. The current sweep and each outstanding action get
    # the full 4.001, even the charge read.
    s=chan.inject(s,'    terminal();\n    if(victory<0)',f'''    if(max(2744,2921-y)*1000+4001*({clock}+1-day)<2797000)return;
    terminal();
    if(victory<0)''')
    return pressured(s,f'''    if(day>=until && max(2744,g+1)*1000+4001*({clock}-day)<2797000)return;''')
def pine12(rule='sap12',n=92):
    z=reset12(hills12(rule,n=n))
    return Scheme('qualified',n,64,couples(z.source))
def forest12(k):
    if k=='sap':return pine12(),'reed'
    if k=='fir':return pine12('sheetT'),'sap'
    if k=='nut':return pine12('fan12'),'fir'
    return press12(k)
if __name__=='__main__':
    for k in sys.argv[2:]:
        a=billrow12(k,forest12,sys.argv[1])
        if not a['data']['first']:break
~~~~~~

<a id="src-delta-geo-py"></a>
## delta_geo.py

[回到本节](README.md)

~~~~~~python
"""Necessary conditions for entering the low throat, within and after t=79."""
from delta_bill import *
from shuttle_inverse import slab
from collections import Counter
from functools import lru_cache
def physical12():
    _,r,v,V=atlas();b=r['12']
    @lru_cache(None)
    def ok(x,g,h=6):
        return all((i,j) not in V for i in range((x-4)//8,(x+3)//8+1)for j in range((-g-h)//8,(-g-1)//8+1))
    need([b[k]for k in ('x','y','width','height','spawns','triggers')]==[3408,-2912,416,232,
            [[3440,-2696],[3816,-2720],[3440,-2856]],[]] and not v['12']['disableDownTransition']
            and not v['12'].get('space')and v['12']['windPattern']=='None'and not v['12']['underwater'],'layout')
    need(Counter(t['type']for t in b['entities'])==Counter(spikesUp=13,jumpThru=3,
         spikesLeft=2,fallingBlock=3,fakeWall=1),'actors')
    parts=lambda ty:sorted([[p['x'],-p['y'],p['width'],p.get('height')]for p in b['entities']if p['type']==ty])
    need(parts('fallingBlock')==[[3496,2784,16,24],[3520,2888,24,40],[3592,2848,24,32]]and
         parts('jumpThru')==[[3432,2696,24,None],[3512,2808,8,None],[3728,2712,16,None]],'slices')
    for x,g,w,h in parts('spikesUp'):
        if g==2848:
            need(x==3592 and w==24,'rider');continue
        need(all((i//8,-g//8)in V and(i//8,(-g-1)//8)not in V for i in range(x,x+w)),'tooth')
    for g in range(2665,2681):
        for h in [6,11]:
            allowed=[x for x in range(3412,3821) if ok(x,g,h)]
            if g>=2667:
                need(allowed==list(range(3436,3453)),'retreat')
            else:
                need(all(3352<=x<3760 for x in allowed)and (h==11 or g+h<2676),'lower camera')
    need(r['11']['y']==-2680 and r['11']['x']<=3436 and
         r['11']['x']+r['11']['width']>3452,'transition')
    for h in (6,11):
        for g in range(2669,2696):
            need([x for x in range(3418,3480)if ok(x,g,h)]==list(range(3436,3453)),'well')
    # Static wall, ceiling, exit and pillar. Optional objects can only remove free points.
    west=lambda x,g:x<3631 or x<=3668 and g>=2760
    pts={(x,g) for x in range(3412,3822)for g in range(2667,2914)if ok(x,g)}
    need(max(g for x,g in pts)==2898,'ceiling')
    need(min(g for x,g in pts if 3565<=x<=3579)==2752,'spine')
    need(min(g for x,g in pts if x==3412)>=2856,'west')
    east={(x,g)for x,g in pts if not west(x,g)}
    need(all(not west(x,g)for x,g in pts if x==3821),'side exit')
    edges=[]
    for x,g in pts-east:
        if x<3626:continue
        for i in range(-5,6):
            for j in (-1,0,1):
                if (x+i,g+j)in east:
                    edges.append((x,g,i,j))
    need(edges and max(y+j for x,y,i,j in edges)==2730 and max(x+i for x,y,i,j in edges)<=3635,'gate')
    # At the far end all legal handoffs have a tight headroom band.
    for x in range(3813,3836):
        for h in [6,11]:
            need(all(ok(x,g,h)==(2720<=g<=2792-h) for g in range(2665,2903)),'side')
    for x in range(3493,3516):
        need(not ok(x,2687) and all(ok(x,g)for g in range(2688,2747)),'below stone')
    # Distinguish an actual new overlap from an already impossible position.
    # The carrier may not use a short-body squish to gain the western ridge.
    hits=[]
    for z in range(73):
        if z<72:need(all((i//8,(-2760+z)//8)not in V for i in range(3496,3512)),'fall space')
        else:need(all((i//8,(-2760+z)//8)in V for i in range(3496,3512)),'fixed stop')
        for h in (6,11):
            for x in range(3493,3516):
                for move in range(1,min(3,z)+1):
                    for f in range(2760-z+1-h,2760-z+move+1-h):
                        if not ok(x,f,h):continue
                        dest=2760-z-h
                        if not ok(x,dest,h):
                            need(z>61 and dest<2688,'squeeze')
                            hits.append((z,x,f,h,move))
                            continue
                        need(all(ok(x,v,h)for v in range(dest,f+1)),'push')
    need(hits and min(z for z,*_ in hits)==62,'first case')
    wh=[len(pts),len(east),len(edges),min(g+j for x,g,i,j in edges),max(g+j for x,g,i,j in edges)]
    return dict(walls=wh,teeth=parts('spikesUp'),squish=len(hits),top=parts('fallingBlock'))
def flows12():
    a=shift_table(79,24);b=shift_table(79,61)
    need(a[68]==61 and a[69]==64 and a[72]>=72 and b[75:]==[0,1,1,2,3],'epochs')
    need((2693+1)*1000+(79-69+1)*4001<2752000,'squeeze cannot climb')
    pressure=[]
    for i in range(76,80):
        g=2816-b[i]-10-6
        n=80-i
        c=n*8+2*3*(n+1)+2*b[-1]
        need(g-c>2730,'upper')
        pressure.append([i,g,c,g-c])
    need(a[54]>=0 and min(t for t,m in enumerate(shift_table(54,23)) if m)==38,'epoch 0')
    need(2731000+15*4001<2797000 and 2744000+52690<2797000 and
         2792000+4001<2797000,'buried price')
    # Audit the vertical award used before the upper-arm proof.
    h=[2806000]
    for i in range(60):
        b0=h[-1]-4001;q=slab(b0,2808)
        need(plus(q-1,[2808])<b0<=plus(q,[2808]),'step')
        h.append(q)
    return dict(drop=[min(72,i)for i in a],second=b,exits=pressure,arm=h)
if __name__=='__main__':print(physical12()['walls'],flows12()['exits'])
~~~~~~

<a id="src-delta-keys-py"></a>
## delta_keys.py

[回到本节](README.md)

~~~~~~python
from delta_watch import *
def firing(n=60,key='roll12'):
    m=longwatch(n,key)
    s=chan.inject(m.source,'if(((x==116||x==148)&&z>=2838)', 'if((!dash(q)&&(x==116||x==148)&&z>=2838)')
    s=chan.inject(s,'((x==188||x==220)&&z>=2806)', '(!dash(q)&&(x==188||x==220)&&z>=2806)')
    return Scheme('highWall12',n,64,s)
def mobile(k):
    if k=='Zhigh':return longwatch(),None
    if k=='Zwall':return firing(),'Zhigh'
    if k=='Zarch':return firing(key='fan12'),'Zwall'
    return lakes(k)
if __name__=='__main__':
    for k in sys.argv[1:]:
        price12(k,mobile)
        if not read(shelf12/(k+'.entry.json'))['data']['first']:break
~~~~~~

<a id="src-delta-lace-py"></a>
## delta_lace.py

[回到本节](README.md)

~~~~~~python
from delta_shed import *
su.rules['fan12']=r'''
    flags|=1+2+128;
    if(x>=138||day<=18)flags|=4+8;
    if(x>192||x<83)flags|=16+256;
    if(x<=68&&day<=12)flags|=4096;
    if(x>62&&channel>=980)key|=K(min(127,(max(0,int(a.r))+59)/60))<<49;
    if(a.wr[0]>0)key|=K(min(31,(a.wr[0]+149)/150))<<57;
    if(a.high)key|=K(min(15,int(a.high)))<<43;
'''
def lakes(k):
    if k=='fan':return order12(92,rule='fan12'),'roll'
    return shed(k)
if __name__=='__main__':price12(sys.argv[1],lakes,sys.argv[2]if len(sys.argv)>2 else 'both')
~~~~~~

<a id="src-delta-layers-py"></a>
## delta_layers.py

[回到本节](README.md)

~~~~~~python
from delta_sym import *
from delta_floor import *
from mosaic_demo import *
def mono12():
    return 'watchM Zhigh Zwall Zarch watchR basin mouth reed'.split()
def split12(tag):
    return tag not in mono12()
def chain12(leaf,fn=forest12):
    m=[]
    while leaf is not None:
        need(leaf not in m,'acyclic')
        m.append(leaf)
        leaf=fn(leaf)[1]
    q=m[::-1]
    need(q[:2]==['mouth','reed']and len(q)>=3,'entrance')
    return mono12()+q[2:]
def piece_check(k,z,p):
    row=chan.row(locks,k,z,locks/(p+'.bin')if p else None)
    if split12(k):
        a,b=schedule(k)[0:2]
        need(z==a and b==p,'left endpoint')
        cuts=schedule(k)[2]
        h=meta(z,k,p,cuts,locks)
        need(all(row['entry'].get(j)==v for j,v in h.items()),'segmented')
        need(len(row['entry']['fragments'])==len(row['checked']['fragments'])==len(cuts)-1,'parts')
        for i,(u,v)in enumerate(zip(row['entry']['fragments'],row['checked']['fragments'],strict=True)):
            need(u['exit']==v['exit']and u['step']==v['step']==i and
                 u['span']==v['span']==cuts[i:i+2] and v['prior']==sh(locks/(k+'.entry.json')),'hand-off')
            if i<len(cuts)-2:
                q=cache12/k/f'feed{i}.sky'
                need(u['exit']==sh(q),'layer')
            else:need(u['exit'] is None,'last')
    return row
def do_repeat(tag,start=0,end=None,sanitize=False):
    if not split12(tag):
        need(start==0 and end==None,'one sweep')
        billrow12(tag,forest12,mode='read',san=sanitize)
        return
    d=cache12/tag
    for i in range(start,len(schedule(tag)[2])-1 if end is None else end):
        v=launch_slice(locks,tag,i,'repeat',san=sanitize)
        old=read(locks/(tag+'.checked.json'))['fragments'][i]
        for name in ['bin','txt']:
            need(v['sums'][f'repeat{i}.'+name]==old['sums'][f'audit{i}.'+name],'same counters')
        need(v['exit']==old['exit'],'same endpoint')
def cold_table(leaf,fn=forest12,complete=True):
    cases=chain12(leaf,fn)
    stats={};rows=[];receipts={};arcs=[0]*3
    for k in cases:
        z,p=fn(k)
        v=piece_check(k,z,p)
        t=v['entry']['data']
        need(t['roots'][1]==(1 if k in ('watchR','basin')else 68),'entry classes')
        rows.append([k,z.ticks,t['first'],t['slots'],t['roots'][0],t['peak']])
        for ext in ['entry.json','checked.json','gz','bin','out']:
            file=k+'.'+ext;receipts[file]=sh(locks/file)
        stats[k]=v
        arcs=[n+u for n,u in zip(arcs,v['checked']['checks'],strict=True)]
    need([q[2]for q in rows[:8]]==[0,56,59,0,0,0,73,83]and
         [q[1]for q in rows[:8]]==[54,60,60,60,38,66,92,92],'fence')
    need(all(q[1]==92 for q in rows[8:]),'joint duration')
    if complete:
        need(rows[-1][2:5]==[0,0,0],'unresolved')
        need(all(rows[j][2:5]==[0,0,0]for j in [0,3,4,5]),'upper and reset cases')
    return dict(rows=rows,tests=stats,parts=receipts,checks=arcs,
                terrain=hashlib.sha256(geom12().encode()).hexdigest())
def benchproof(films):
    if films:keep(DE/'oracle.json',pieces())
    old=bench12(read(DE/'oracle.json')['samples'],'endframe')
    need(old['roll']==[646,1,0]and old['rejects']==[548],'wrong seam')
    a=blocked()
    need(a==[[1,0,0],[1,1,0]],'missed pixel')
    b=check_bench(films)
    need([q['roll']for q in b['tests'].values()]==[[685,0,0],[685,42,0],[685,33,0],[685,122,0]],'falsification')
    return dict(raw=old,unit=a,correct=b)
def accounting():
    n=tape_eligible()
    b=main12();acc=whole12(b['common'],n['charge'])
    need(b['common']==226 and acc['raw']==[2322,2404]and acc['bill']['gap']==565,'price')
    ordinary,late,early=cert('fuse')['accounts']
    need(ordinary[1][-1]==[7000,1501,0,222,20,'warm']and cert('fuse')['guard']==2502,'safety')
    # at least 9->9b->10a->11E->12->12a->end or more cameras.
    g=cert('bubblegate')['cut']['adj']
    need(path0(g,'9','end')[0]>=6 and 6*37>=222,'last budget')
    return dict(tape=n,payments=b,**acc)
if __name__=='__main__':
    print(accounting()['bill'])
    print([match_gold(t)['raw']['checks']for t in ['watchR','Zhigh']])
~~~~~~

<a id="src-delta-long-py"></a>
## delta_long.py

[回到本节](README.md)

~~~~~~python
from delta_keys import *
def accelerated(s):
    s=su.overlay(s,[
       ('Meta rooms[64]','Meta rooms[75]'),
       ('Choices choose[3][62]','Choices choose[5][73]'),
       ('for(int ph=0;ph<=2;ph++)for(int c=', 'for(int ph=0;ph<5;ph++)for(int c='),
       ('            for(int v:{6,11})for(int j=-6;j<=6;j++)','''            int lo[]={-3,-4,-5,0,-2};
            int hi[]={3,4,5,0,2};
            for(int v:{6,11})for(int j=lo[ph];j<=hi[ph];j++)'''),
       ('auto &p=choose[1][offset()][y];','auto &p=choose[dash(q)&&a.d>=0&&a.u>=0?1:3][offset()][y];'),
       ('auto &p=choose[2][offset()][y];','auto &p=choose[max(a.ay+a.u+1,a.by+a.d+1)<3*Q?4:2][offset()][y];')])
    return s
def hills12(rule=None,limit=79,n=92,k=3,extra=HURRY,orig=24):
    m=order12(n,k,rule,limit,orig,extra)
    return Scheme('throat12',n,64,accelerated(m.source))
def case12(k):
    if k=='mouth':return hills12(),None
    if k=='toll':return hills12('roll12'),'mouth'
    if k=='air':return hills12('fan12'),'toll'
    return mobile(k)
if __name__=='__main__':price12(sys.argv[1],case12,sys.argv[2]if len(sys.argv)>2 else 'both')
~~~~~~

<a id="src-delta-patch-py"></a>
## delta_patch.py

[回到本节](README.md)

~~~~~~python
from delta_clear import *
# Never infer a speed from a colour. Only metadata for deciding which
# source intervals to join before the next physical operation.
su.rules['sheetR']=r'''
    if(day<=22)flags|=1+2+256;
    if(x>=150&&x<=224&&y>=161){
        flags|=1+2;
        if(channel>=1625||x>=210)flags|=4;
        if(channel>=1582)key|=K(1+min(31,max(0,int(a.r)-1125)/180))<<43;
    }
    if(x>=225&&y>=161){
        flags|=1+2+8;
        if(a.r>1140)flags|=32;
        if(channel>1400)flags|=128;
    }
'''
su.rules['sheetT']=r'''
    if(day<=30)flags|=1+2+128+256;
    if(x>=110&&x<=165&&y>=144)flags|=2;
    if(x>=130&&y>=144){
        flags|=1+2+4;
        if(channel>=1000)flags|=8+32;
        if(x>=165)flags|=128;
    }
    if(x>=216)flags|=4+2+8+16;
'''
def press12(k):
    if k=='reed':return reset12(hills12('sheetR')),'mouth'
    if k=='host':return reset12(hills12('sheetT')),'reed'
    if k=='field':return reset12(hills12('fan12')),'host'
    return covered12(k)
def apress(k,mode='both',safe=False):return billrow12(k,press12,mode,safe)
if __name__=='__main__':
    mode='both'
    for key in sys.argv[1:]:
        if key in ('make','check','read','both'):mode=key;continue
        row=apress(key,mode)
        if not row['data']['first']:break
~~~~~~

<a id="src-delta-receipt-py"></a>
## delta_receipt.py

[回到本节](README.md)

~~~~~~python
"""A weak rejection opens only when its upper bound is high enough.
The real decision on these edges depends on the *integer* foot on entry."""
from delta_exit import *
def rear_day(n):
    # Retain all ways to request a fresh charge in <= 10 days.
    # There can be at most one. Directional progress of an old B has
    # already been included in the slow 3170 days.
    if n<=0:return 0
    return max([3170*n]+[3170*i+4001*(n-1-i)for i in range(n)])
def values12():
    g=read(DE/'edge-sap.json')
    rows=g['table']
    need([(r[0],r[1],r[2])for r in rows]==[(84,4,106),(85,0,174),(85,4,132),(86,0,178),(87,0,76)],'last classes')
    p=delay(10);need(p==list(map(rear_day,range(11))),'independent clock')
    upper=[]
    for t,q,n,z0,z1,h,cap,u in rows:
        need(t<=87 and t>=84 and q in (0,4)and n,'pose')
        # Every rising collision correction replaces a requested pixel.
        amount=4
        if q==0:
            amount=(3601+max(0,u-20000))//3600
            need(amount<=2,'ceiling progress')
        transfer=max(2744,h+amount)
        allowed=1000*transfer+p[94-t]
        before=1000*transfer+p[93-t]
        upper.append([t,q,h,amount,transfer,p[94-t],before,allowed])
    need(max(r[-1]for r in upper)==2797008 and max(r[-2]for r in upper)<2797000,'turn day')
    return dict(log=sh(DE/'edge-sap.json'),bounds=upper,calendar=p)
def independent_receipt(save=False):
    k='sap'
    m=cache12/k;f=locks/'sap.entry.json'
    a=read(f)
    z,p,cuts=schedule(k)
    need(a['data']['first']==84 and cuts[-2]==76,'exhaustive start')
    need(a['incoming']==sh(locks/(p+'.bin')),'supplier')
    head=m/'feed3.sky';need(sh(head)==a['fragments'][3]['exit'],'last boundary')
    # Re-run the scalar checker with a different witness test. Its
    # transfer classes and hash must still match the unaltered reviewer.
    s=judge(z)
    s=chan.inject(s,'void early(int x,int y,int q,Sky a){','''long long visits=0;
int height[17][10],products[17][10],before=0,bound=0;
void early(int x,int y,int q,Sky a){
    req(day>=84 && day<=87 && (q==N||q==B),"end type");
    visits++;
    int carry=q==B?4:max(0,(Q+1+a.u)/Q);
    if(q==N)req(carry<=2,"normal amplitude");
    int base=max(2744,2920-y+carry)*1000;
    for(int target:{93,94}){
        int n=target-day;
        int reserve=max(3170*n,(n-1)*4001);
        req(base+reserve<(target==93?2797000:2798000),"height");
        int &t=target==93?before:bound;t=max(t,base+reserve);
    }
    height[day-76][q]=max(height[day-76][q],2920-y);
    products[day-76][q]++;
''')
    s=chan.inject(s,'    cout<<"checked "', '''    cout<<"ceiling "<<visits<<" "<<before<<" "<<bound<<'\\n';
    for(int i=1;i<=16;i++)for(int q=0;q<10;q++)
        if(products[i][q])cout<<"item "<<76+i<<" "<<q<<" "<<products[i][q]<<" "<<height[i][q]<<'\\n';
    cout<<"checked "''')
    with tempfile.TemporaryDirectory(dir=DE)as t:
        d=Path(t);mp=d/'map';mp.write_bytes(geom12().encode())
        ink=d/'labels';ink.write_bytes(gzip.decompress((locks/(k+'.gz')).read_bytes()))
        need(sh(ink)==a['plain'],'votes')
        args=[mp,'92','64',d/'out',locks/(p+'.bin'),ink,'76','92',head,'-']
        try:y=wsl(chan.hall.compile(d,s),*args,timeout=255)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            fail=DE/f'edge-{time.time_ns()}.log'
            fail.write_text(str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print(fail.name,str(err.stderr)[:256]);raise
        lines=y.splitlines()
        brief=[v for v in lines if v.startswith(('ceiling ','item '))]
        record=[[int(a)for a in q.split()[1:]]for q in brief]
        data=read(DE/'edge-sap.json')
        need(record[0][0]==data['count']and record[1:]==[q[:3]+q[5:6]for q in data['table']],'occurrences')
        clean=''.join(v+'\n'for v in lines if v not in brief).encode()
        row=dict(inputs=sh(ink),stats=record,body=hashlib.sha256(s.encode()).hexdigest(),
                 result=hashlib.sha256(clean).hexdigest(),mask=sh(d/'out'))
        u=DE/'scalar-sap.json';keep(u,row,save and not u.exists())
        return row
def stathash12():
    val=read(DE/'scalar-sap.json');v=read(locks/'sap.checked.json')['fragments'][-1]['sums']
    need(val['result']==v['audit4.txt']and val['mask']==v['audit4.bin'],'same ordinary audit')
    return dict(clock=values12(),witness=val)
if __name__=='__main__':
    print(values12()['bounds'])
    if '--edges'in sys.argv:print(independent_receipt('--write'in sys.argv))
~~~~~~

<a id="src-delta-scissor-py"></a>
## delta_scissor.py

[回到本节](README.md)

~~~~~~python
"""A kick off the moving face leaves the follow pointer live.
Use the same player-section tests; the negative control must lose a remote step."""
from delta_seam import *
def extend(src):
    controls=src['inputs'].copy();obs=src['samples'].copy();tags=src['which'].copy()
    extra=src['summary'].copy();jobs=[];wanted=[]
    for c in [2,3,4]:
        j=src['summary'][c][5]
        w=g.sim.expand(src['inputs'][c])[:j+1]+['R,J']*13
        u=len(controls)
        controls.append(g.sim.compress(w))
        extra.append([u,len(w),len(w)-6,'done',src['summary'][c][4],j,None])
        for n in range(j,len(w)):
            jobs.append(dict(inputs=g.sim.compress(w[:n+1]),player=True,time=True))
            wanted.append((u,n,j))
    count=0
    for (u,n,j),r in zip(wanted,co.video.bat('12',jobs),strict=True):
        a=canonical(r['player']);d=r['time']//170000
        need(r['stop']=='done'and d==n+1-6,'no freeze')
        if n>j:
            count+=int(b[0]>3516 and b[31]>0)
            obs.append([d,0,b[0]-3400,b[1]+2920]+b[2:]+[a[0]-3400,a[1]+2920]+a[2:])
            tags.append([u,d,n,0])
        b=a
    need(count>=20,'leave the side')
    return dict(inputs=controls,summary=extra,samples=obs,which=tags,isolated=count)
def check_bench(films=False,write=False):
    v=read(DE/'oracle.json')
    if films:
        keep(DE/'oracle.json',pieces())
        keep(DE/'actor.json',paid_seam(v))
    q=extend(v);f=DE/'extended.json';w=DE/'corrected.json'
    keep(f,q,write and not f.exists())
    if films or write:keep(w,paid_seam(q),write and not w.exists())
    a=read(w)
    need(a['samples'][:len(v['samples'])]==read(DE/'actor.json')['samples'],'old cases')
    results={s:bench12(a['samples'],s,True)for s in ['none','direct','remote','freeze']}
    need(any(a['samples'][j][2]>116 for j in results['remote']['rejects']),'disjoint failure')
    return dict(events=a['events'],used=a['used'],films=q['isolated'],tests=results)
if __name__=='__main__':
    c=check_bench('--films'in sys.argv,'--write'in sys.argv)
    print(c['events'],c['used'],c['films'],[v['roll']for v in c['tests'].values()])
~~~~~~

<a id="src-delta-seam-py"></a>
## delta_seam.py

[回到本节](README.md)

~~~~~~python
"""Observable player sample boundary vs actor moment.
Do not change the original end-of-frame observations."""
from delta_bench import *
def paid_seam(src,trace=False):
    batches=[];keys=[]
    for i,c in enumerate(src['inputs'][1:],1):
        w=g.sim.expand(c)
        mover=src['summary'][i][4]
        for j in range(mover-4,len(w)):
            batches.append(dict(inputs=g.sim.compress(w[:j+1]),time=True,player=True,track=['FallingBlock']))
            keys.append((i,j))
    shifts=[];seams={};seen=Counter()
    for (i,r),row in zip(keys,m.bat('12',batches),strict=True):
        q=row['player'];b=canonical(q)
        a=next(v for v in row['tracked'].values()if v[0][1]==3496)
        need(row['stop']=='done'and row['times'][-1]!=row['times'][-2],'full update')
        need(all(t[-1][2]==t[0][2]for t in row['tracked'].values()if t[0][1]!=3496),'only low mover')
        x,y,t=b[:3];prev=a[-2][2];now=a[-1][2]
        delta=now-prev
        l=q['currentLiftSpeed']
        if b[31]:
            need(q['climbHopSolidPosition']==[3496,prev],('pointer',i,r,q['climbHopSolidPosition'],prev))
            seen['follow']+=1
        need(l[0]==0 and l[1]>=0 and 0<=delta<=3,'fall')
        # All direct moves in this particular control are riders. The
        # push-out case would need a body under the far end of the stone.
        post=delta if l[1]>0 else 0
        if post:
            y0=y-post
            if t==1:
                need(x==3516 and prev<y0<prev+24+11,('side',x,y0,t,prev,now))
                seen['grip']+=1
            else:
                need(3492<x<3516 and y0==prev,('top',i,r,x,y0,t,prev,now))
                seen['top']+=1
            need(y0+post==y and q['liftSpeedTimer']==0.16,'new sample')
            shifts.append([i,r,x,y0,prev,y,now,l[1]])
        if trace:print(i,r,b[:3],prev,now,post,l)
        seams[i,r]=b,post
    test=[];used=0
    for (i,d,r,c),sample in zip(src['which'],src['samples'],strict=True):
        w=sample.copy()
        if i:
            for j,u in [(r-1,2),(r,37)]:
                a,post=seams[i,j];p=[a[0]-3400,a[1]+2920]+a[2:]
                need(w[u:u+35]==p,('exact sample',i,r,j))
                w[u+1]-=post
                need(w[u+1]+post==sample[u+1],'undo')
                used+=post!=0
        test.append(w)
    return dict(shifts=shifts,events=dict(seen),used=used,samples=test)
if __name__=='__main__':
    src=read(DE/'oracle.json');f=DE/'actor.json'
    v=paid_seam(src,'show'in sys.argv);print(v['used'],v['events'],v['shifts'][:2],flush=True)
    keep(f,v,not f.exists())
    for k in ['none','direct','remote','freeze']:print(k,bench12(v['samples'],k,True)['roll'],flush=True)
~~~~~~

<a id="src-delta-shed-py"></a>
## delta_shed.py

[回到本节](README.md)

~~~~~~python
from delta_trim import *
su.rules['roll12']=r'''
    if(channel>=1250||x>=159)flags|=1+2;
    if(x>=148&&x<246)flags|=4;
    if(x>=125&&a.r>1250)flags|=32;
    if(day<=30)flags|=1+2+128+256;
    if(day<=23||x>=210)flags|=8;
    if(channel>=2250)flags|=4+8+128;
'''
def shed(key):
    if key=='watchM':return watch12(54),None
    if key=='moment':return order12(92),None
    if key=='roll':return order12(92,rule='roll12'),'moment'
    raise ValueError(key)
def price12(k,fn=shed,mode='both',san=False):
    z,p=fn(k)
    return pay12(k,z,p,mode,san)
if __name__=='__main__':price12(*sys.argv[1:2],mode=sys.argv[2]if len(sys.argv)>2 else 'both')
~~~~~~

<a id="src-delta-stone-py"></a>
## delta_stone.py

[回到本节](README.md)

~~~~~~python
"""12: a small turn and an eastern low tunnel. A stationary experiment
until control of moving edges is supplied by a separate certificate."""
from pathlib import Path
import sys
DE=Path(__file__).resolve().parent
sys.path.insert(0,str(DE.parent/'shuttle10'))
from verify_shuttle import *
shelf12=DE/'shelf'
def geom12(key=None):
    r=atlas()[1]['12']
    spikes=[(t['x']-3400,t['y']+2920-3,t['width'],3)for t in r['entities']if t['type']=='spikesUp'and t['y']!=-2848]
    return tile(3400,2920,spikes)
root12=r'''constexpr char entryType='M';
void launch(){
    blank=false;
    for(int i=0;i<3;i++)if(KINDS&(1<<i))for(int x=36;x<=52;x++){
        Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();
        if(i==2){
            if(x!=40)continue;
            a.clk=12;
            src->put(address(40,224,N,a,0),a,0);continue;
        }
        a.vx(0);a.vy(105*YS);a.jump=12;
        if(i==1)for(int j=0;j<4;j++){
            if(x>=49)a.wr[j]=HI;
            if(x<=39)a.wl[j]=HI;
        }
        a.attack=i==0?18:0;
        a.extra=a.i2=18;a.hop=1;a.refund=12;
        req(!rock(x,235),"aperture");
        inlet=i;
        for(int t:{0,1}){
            a.mark=t;src->put(address(x,235,N,a,0),a,0);
        }
    }
}
'''
def fixed12(kind=3):
    s=su.clip(su.contour()).replace('405','421').replace('404','421').replace('H=244','H=256')
    s=su.overlay(s,[('y<=239,"stamp fields"','y<=248,"stamp fields"'),
        ('for(int n:{105*YS,160*YS,3150,120*YS})','for(int n:{105*YS,160*YS,3150,185*YS})'),
        ('    if(x<14)return;','    if(x<10)return;'),('if(b<12)continue;','if(b<10)continue;')])
    s=between(s,'inline int boardAt(','inline bool lip(','''inline int boardAt(int x,int){
    if(x>=29&&x<=59)return 224;
    if(x>=109&&x<=123)return 112;
    if(x>=325&&x<=347)return 208;
    return 310;
}
''')
    s=chan.inject(s,'    for(int b=(y-h0+24)', '''    if((x>92&&x<116&&y>136&&y-h0<160)||
       (x>116&&x<148&&y>32&&y-h0<72)||
       (x>188&&x<220&&y>72&&y-h0<104))return true;
    for(int b=(y-h0+24)''')
    s=between(s,'    if(y>=240','    Meta &m=at(x,y);','''    if(y>240)return;
    req(x>=12&&x<=420&&y>=12,"body");
    if(day<=5&&inlet==1){
        if(x<36||x>52)return;
        a.r=cl(a.r,240*XS);a.l=cl(a.l,240*XS);
        if(a.r+a.l<0)return;
        if(day==5)for(int i=0;i<4;i++){
            a.wr[i]=cl(a.wr[i],280*XS);a.wl[i]=cl(a.wl[i],280*XS);
        }
    }
''')
    s=between(s,'    if(x>=99)census','    trans[2]++;','''    const int g=2920-y;
    census(0,x);
    if(x>=100)census(1,g-2679);
    if(x>=165)census(2,x);
    if(x>=221&&g<=2730)census(3,x);
    if(x>=330)census(4,g-2679);
    if(x>=221&&g<2747)census(5,max(int(a.r),int(a.wr[0])));
    if(x>=92&&x<=116&&g>=2750)census(6,g-2679);
    if(x>=188&&x<=220&&g>=2806)census(7,g-2679);
    if(x>=225&&g<=2746&&a.charged)census(8,x);
    if(x>=182&&x<=224)census(9,max(int(a.r),int(a.wr[0])));
''')
    s=between(s,'constexpr char entryType','#ifndef PROFILE',root12.replace('KINDS',str(kind)))
    return s
def stone12(n,kind=3,mode=64,rules=None):
    s=fixed12(kind)
    if rules:s=su.pcode(s,rules)
    return Scheme('stone12',n,mode,s)
def show12(t):
    g=[list(map(int,a.split())) for a in t.splitlines() if a and a[0].isdigit()]
    print('first-max',[(next((r[0]for r in g if r[5+i]>0),0),max(r[5+i] for r in g))for i in range(10)])
def peek12(tag,s,prev=None,h=False,seconds=420):
    t=probe(tag,s,geom12,prev,DE,h,seconds)
    show12(t)
if __name__=='__main__':
    peek12(sys.argv[1],stone12(*map(int,sys.argv[2:])),h=True)
~~~~~~

<a id="src-delta-sym-py"></a>
## delta_sym.py

[回到本节](README.md)

~~~~~~python
"""A vertical profile is a vector of answers, not a tile type.
Audit both the cuts and all one-off axis probes used in the generator."""
from delta_geo import *
from collections import Counter
def signatures():
    # If the only changed stone overlaps the player's probe horizontally,
    # this is the entire remaining question. Relative top z=stoneY-footY.
    zones=[(-3,3),(-4,4),(-5,5),(0,0),(-2,2)]
    def answer(z,d,t):return int(z<d and d-t<z+24)
    def cell(z,d,t):return not set(range(d-t,d)).isdisjoint(range(z,z+24))
    def sig(z,l,h):
        v=0
        for a in [6,11]:
            for b in range(l,h+1):
                need(answer(z,b,a)==cell(z,b,a),'every cell')
                v=2*v+answer(z,b,a)
        return v
    stats=[]
    for lo,hi in zones+[(-6,6)]:
        counts=Counter();all_rows=0
        # Equivalent translations may coalesce but not change any query.
        z={i:sig(i,lo,hi)for i in range(-114,209)}
        for y in range(251):
            last=None;n=0
            for u in range(73):
                a=z[136+u-y]
                if a!=last:n+=1
                last=a
                counts[n]+=1;all_rows+=n
                need(0<n<=48,'profile overflow')
        # Floor, shifted wall, side sweep edge, vertical clip and nudge.
        stats.append([lo,hi,len(z),len(set(z.values())),max(counts),all_rows])
    # If another obstacle is ignored by a busy gate's zero version, all
    # queries at the measured location must miss it. Include maximum fall.
    skip=0
    for i,(lo,hi)in enumerate(zones[:3]):
        for y in range(251):
            for h in range(73):
                if y>=[132,132,130][i] and y<=[176,176,178][i]+h:continue
                need(136>=y+hi or 136+h+24<=y+lo-11,'far y')
                skip+=1
    for t in [6,11]:
        for k in range(1,6):
            for y in range(-40,42):
                need(answer(y,k,t)==cell(y,k,t) and answer(y,-k,t)==cell(y,-k,t),'side profile')
    return dict(probes=stats,far=skip)
def credits():
    dt=F(4473933,268435456)
    need(F(1201,1000)**2*dt*60<F(148,100)and F(1201,1000)**3*dt*60<F(179,100),'growth')
    need(12*dt>F(2,10)and 11*dt<F(2,10),'charge')
    # Coarse mark amplitude and all integer additions fit the clearance
    # arithmetic. Infinity is exempt. 24 extra updates, even at the latter
    # limit, cannot go out of range in a live counterexample.
    need(179*24*(60000+246*25)<2**31-1,'width product')
    # Real sources from 11 start with 11 cooldown reads. Even seven new
    # orders and one old multiplier cannot overshoot the next room by t92.
    charges=1+len(range(13,93,12))
    over=(325+41*87)*F(1201,1000)**charges*dt+7
    need(charges==8 and over<290,'east overrun')
    r=atlas()[1]['12a']
    need([r[k]for k in ['x','y','width','height']]==[3824,-3024,320,344],'box')
    need(3820+290+8<4144 and 3821+8>=3824 and
         2720-8>2680 and 2786+5+11<2912,'target')
    return dict(maxRead=24,rate=str(dt),floorInterval=[36,3564,1800,3564],
            handoff=[charges,str(over)],
            lifted=[148,179],stamp=2**24)
def methods():
    pieces=[
      checklines('Actor','public override void Update()','LiftSpeed = Vector2.Zero;',
          'public bool MoveVExact(','while (moveV != 0)','movementCounter.Y = 0f;',
          'if (moveV > 0 && !IgnoreJumpThrus)','movementCounter.Y = 0f;'),
      checklines('Solid','public override void MoveVExact','GetRiders();','Y += move;',
          'entity.MoveVExact(moveV, entity.SquishCallback, this);','entity.LiftSpeed = LiftSpeed;',
          'riders.Contains(entity)','entity.MoveVExact(move);','entity.LiftSpeed = LiftSpeed;'),
      checklines('Player','climbTriggerDir = 0;', 'if (forceMoveXTimer > 0f)','forceMoveXTimer -= Engine.DeltaTime;',
          'moveX = forceMoveX;', 'climbHopSolid = null;', 'climbHopSolid.Position - climbHopSolidPosition',
          'MoveVExact((int)vector.Y);','if (wallSpeedRetentionTimer > 0f)','if (hopWaitX != 0)',
          'public override bool IsRiding(Solid solid)', 'if (climbTriggerDir != 0)',
          'protected override void OnSquish(', 'TrySquishWiggle(data, 3, 5)', 'private int NormalUpdate()',
          'return StartDash();','ClimbTrigger(wallSlideDir);','private void ClimbHop()',
          'climbHopSolid = CollideFirst<Solid>', 'forceMoveX = 0;', 'forceMoveXTimer = 0.2f;'),
      checklines('FallingBlock','PlayerFallCheck()','return HasPlayerRider();','IEnumerator Sequence()',
          'yield return 0.2f;', 'speed = Calc.Approach(speed, maxSpeed, 500f * Engine.DeltaTime);',
          'if (MoveVCollideSolids(')]
    q=(KB/'Spikes.cs').read_text('utf-8-sig')
    need('TriggerPlatform(' not in q and 'new StaticMover'in q,'spikes')
    pieces.append(('Spikes',sh(KB/'Spikes.cs'),[]))
    pieces.extend([
        checklines('Player','public void BeforeUpTransition()', 'dashCooldownTimer = 0.2f;',
                   'private void OnCollideH(', 'if (StateMachine.State == 2 || StateMachine.State == 5)',
                   'if (Speed.Y == 0f && Speed.X != 0f)','for (int i = 1; i <= 4; i++)'),
        checklines('Level','public void EnforceBounds(Player player)','else if (player.Right > (float)bounds.Right)',
                   'Session.MapData.CanTransitionTo(this, player.Center + Vector2.UnitX * 8f)',
                   'NextLevel(player.Center + Vector2.UnitX * 8f'),
        checklines('MapData','GetTransitionTarget(', 'return GetAt(position);','public bool CanTransitionTo(',
                   'return !transitionTarget.Dummy;')])
    return pieces
if __name__=='__main__':
    print(signatures());print(credits());print([v[2]for v in methods()])
~~~~~~

<a id="src-delta-trim-py"></a>
## delta_trim.py

[回到本节](README.md)

~~~~~~python
"""Project only histories that may pay at the low throat on time."""
from delta_flex import *
def comparable(s):
    # Keep only changes in the boolean rock queries for all nearby body heights.
    s=between(s,'        int a=y-((', '        req(p.n>0&&p.n<=48', '''        unsigned long long old=~0ULL;
        for(int t=0;t<=c;t++){
            int top=136+t;
            unsigned long long h=0;
            for(int v:{6,11})for(int j=-6;j<=6;j++)
                h=h*2+(y+j>top&&y+j-v<top+24);
            if(old==h)continue;
            p.code[p.n++]=t+1;old=h;
        }
''')
    s=chan.inject(s,'void make_board(ifstream &f){','void precompute();\nvoid make_board(ifstream &f){')
    s=chan.inject(s,'    }\n}\n// If the occupied vertical','    }\n    precompute();\n}\n// If the occupied vertical')
    s=s.replace('make_board(f);precompute();','make_board(f);')
    s=s.replace('horizontal(', 'physX(').replace('vertical(', 'physY(')
    return s.replace('slideX(', 'horizontal(').replace('slideY(', 'vertical(')
def compress_arcs(s):
    return su.overlay(s,[
      ('    Lists link;unsigned last=0;bool started=false;', '''    Lists link;unsigned last=0;bool started=false;
    vector<unsigned> stamps;bool done=false;
    void insert(unsigned to){
        if(to==~0u){if(!done)link.push_back(to);done=true;return;}
        if(to>=stamps.size())stamps.resize(to+1,0);
        if(stamps[to]==start.size()+1)return;
        stamps[to]=start.size()+1;link.push_back(to);
    }'''),
      ('        if(!started){started=true;return;}','        done=false;if(!started){started=true;return;}'),
      ('void seal(){start','void seal(){vector<unsigned>().swap(stamps);start'),
      ('here->edge[stage].link.push_back(to);','here->edge[stage].insert(to);')])
def shifts(s):
    return chan.inject(s,'    if((x==92||x==116)&&y>=136&&y<=146+offset())s.kick=13;', '''    if((x==92||x==116)&&y>=136&&y<=146+offset())s.kick=13;
    if((x==116||x==148||x==188||x==220)&&y<=110)s.kick=13;''')
def pressured(s,extra):
    return chan.inject(s,'    census(0,x);',extra+'\n    census(0,x);')
HURRY=r'''
    int V=max(int(a.r),1950);for(int j:a.wr)V=max(V,j);
    auto miss=[&](int goal,int n){
        if(x>=goal||n>24||V>=HI)return false;
        int c=(n<=12?148:179);
        return (goal-x-7*n)*72000LL>1LL*c*n*(2*V+246*(n+1));
    };
    if(day<until){
        int n=until-day;
        if(miss(231,n))return;
        if(x<165&&1000*(2752-max(g+1,2697))>4001*n)return;
    }
    if(miss(421,stopAt-day))return;'''
def watch12(n=54,k=3):
    s=compress_arcs(comparable(flex12(k,n+1,23)))
    s=chan.inject(s,'    if(false){', '''    const int z=2920-y;
    if((x>=92&&x<=116&&z>=2750&&day<=23)||
       (x>=116&&x<=148&&z>=2838)||(x>=188&&x<=220&&z>=2806)){''')
    return Scheme('watch12',n,64,s)
def order12(n=83,k=3,rule=None,limit=68,origin=24,extra=HURRY,mode=64):
    s=compress_arcs(comparable(shifts(flex12(k,limit,origin))))
    if extra:s=pressured(s,extra)
    if rule:s=su.pcode(s,rule)
    return Scheme('order12',n,mode,s)
def pay12(tag,s,prev=None,mode='both',san=False,timeout=555):
    return go(tag,s,geom12,prev,shelf12,mode,san,timeout=timeout)
if __name__=='__main__':
    tj=sys.argv[1];k=int(sys.argv[2]);n=int(sys.argv[3])
    s=watch12(n,k)if tj.startswith('watch')else order12(n,k)
    if len(sys.argv)>4:pay12(tj,s)
    else:peek12(tj,s)
~~~~~~

<a id="src-delta-watch-py"></a>
## delta_watch.py

[回到本节](README.md)

~~~~~~python
from delta_lace import *
from shuttle_inverse import slab
# A pre-activation history may not rely on the upper stone already moving.
def longwatch(n=60,key=None,k=3):
    v=compress_arcs(comparable(flex12(k,n+1,24)))
    v=chan.inject(v,'    if(false){', '''    const int z=2920-y;
    if(((x==116||x==148)&&z>=2838)||(x>116&&x<148&&z>=2888)||
       ((x==188||x==220)&&z>=2806)||(x>188&&x<220&&z>=2848)){''')
    cap=[2806000]
    for i in range(n):cap.append(min(cap[-1],slab(cap[-1]-4001,2808)))
    v=pressured(v,'''    constexpr int arm[]={'''+','.join(map(str,cap))+'''};
    if(1000*max(2697,g+1)<arm[stopAt-day])return;''')
    if key:v=su.pcode(v,key)
    return Scheme('preliminary',n,64,v)
if __name__=='__main__':
    tag,n=sys.argv[1],int(sys.argv[2])
    s=longwatch(n,*sys.argv[3:4])
    if tag[0]=='Z':pay12(tag,s)
    else:peek12(tag,s)
~~~~~~

<a id="src-mosaic-py"></a>
## mosaic.py

[回到本节](README.md)

~~~~~~python
"""Segmented coverage. This is not an emulator; the only serialized
states are the complete abstract layers. See split_cover.py."""
from delta_gate import *
from functools import lru_cache
import hashlib,shutil,gzip,struct
cache12=DE/'breaks'
MOM=r'''
void importSky(const string& f){
    ifstream in(f,ios::binary);
    uint64_t t;in.read((char*)&t,8);in.read((char*)trans,sizeof(trans));
    req(in.good()&&t<(1u<<24),"cut size");src->z.resize(t);
    in.read((char*)src->z.data(),t*sizeof(Spot));
    req(in.good()&&in.peek()==EOF,"cut input");
}
void exportSky(const string& f){
    ofstream out(f,ios::binary);
    for(auto &c:src->z)c.prev=c.score=0;
    uint64_t t=src->z.size();
    out.write((char*)&t,8);out.write((char*)trans,sizeof(trans));
    out.write((char*)src->z.data(),t*sizeof(Spot));out.flush();
    req(out.good(),"cut output");
}
'''
def compiler(z):
    s=chan.hall.old.original(z.source)
    s=chan.inject(s,'void finishArcs(size_t end){','''int low,high;
string east,west;
void finishArcs(size_t end){''')
    s=chan.inject(s,'    vector<char> yes(end);','''    vector<char> yes(end);
    if(high<stopAt){
        ifstream in(east,ios::binary);
        in.read(yes.data(),end);
        req(in.good()&&in.peek()==EOF,"east labels");
    }''')
    s=su.overlay(s,[('    for(int t=stopAt;t>0;t--){','    for(int t=high;t>low;t--){'),
      ('    req(!yes.empty(),"origin");','''    req(!yes.empty(),"origin");
    ofstream out(west,ios::binary);out.write(yes.data(),yes.size());out.flush();
    req(out.good(),"west labels");'''),
      ('    for(int t=1;t<=stopAt;t++){','    for(int t=max(1,low);t<high+int(high==stopAt);t++){'),
      ('req(argc==8,"arg");','req(argc==14,"slice");')])
    s=chan.inject(s,'int main(int argc,char **argv){',MOM+'int main(int argc,char **argv){')
    s=chan.inject(s,'src=&u;dst=&v;launch();','''src=&u;dst=&v;
    low=atoi(argv[8]);high=atoi(argv[9]);east=argv[12];west=argv[13];
    req(low>=0&&high>low&&high<=stopAt,"piece");
    if(!low)launch();else importSky(argv[10]);''')
    s=su.overlay(s,[
        ('    for(day=1;day<=stopAt;day++){','''    for(day=1;day<=low;day++)selectDay();
    for(;day<=high;day++){'''),
        ('if(!recordArcs)return 0;victory=-1;','victory=-1;'),
        ('        if(dst->z.empty()&&!recordArcs)break;',''),
        ('    if(recordArcs)finishArcs(src->z.size());','''    if(high<stopAt)exportSky(argv[11]);
    if(recordArcs)finishArcs(src->z.size());''')])
    return s
def judge(z):
    s=chan.hall.reviewer(z.source)
    s=chan.inject(s,'int main(int argc,char**argv){',MOM+'int main(int argc,char**argv){')
    return su.overlay(s,[('    req(argc==7,"args");','''    req(argc==11,"slice args");
    int low=atoi(argv[7]),high=atoi(argv[8]);'''),
        ('    Tank u,v;src=&u;dst=&v;launch();','''    Tank u,v;src=&u;dst=&v;
    req(low>=0&&high>low&&high<=stopAt,"read span");
    if(!low)launch();else importSky(argv[9]);'''),
        ('    for(day=1;day<=stopAt;day++){','''    for(day=1;day<=low;day++)selectDay();
    for(;day<=high;day++){'''),
        ('    uint32_t zero=0;storeLens.write((char*)&zero,4);storeLens.flush();','''    if(high==stopAt){uint32_t zero=0;storeLens.write((char*)&zero,4);}
    else exportSky(argv[10]);
    storeLens.flush();'''),
        ('liveMask.empty()||readLens.peek()==EOF','high<stopAt||liveMask.empty()||readLens.peek()==EOF')])
def schedule(key,D=DE):
    z,old=forest12(key)
    cuts=[0,2,4,z.ticks]if key=='watchR'else[0,54,64,70,76,z.ticks]
    if key=='Zhigh':cuts=[0,32,48,60]
    need(all(x<y for x,y in zip(cuts,cuts[1:]))and cuts[-1]==z.ticks,'cut order')
    return z,old,cuts
def meta(z,k,old,cuts,folder,terrain=geom12):
    body=lambda v:hashlib.sha256(v.encode()).hexdigest()
    return dict(**chan.header(z),incoming=sh(folder/(old+'.bin'))if old else None,
        pieces=cuts,compiled=body(compiler(z)),counter=body(judge(z)),world=body(terrain(z.tag)))
def launch_slice(folder,key,step,kind,source=schedule,terrain=geom12,scratch=cache12,timeout=540,san=False):
    z,old,cuts=source(key)
    n=len(cuts)-1
    need(kind in ('feed','mark','audit','repeat')and 0<=step<n,'task')
    check=kind in ('audit','repeat');feed=kind=='feed'
    context=meta(z,key,old,cuts,folder,terrain)
    main=lambda s:folder/(key+'.'+s)
    work=scratch/key;work.mkdir(exist_ok=True,parents=True)
    note=work/'program.json'
    keep(note,context,not note.exists())
    previous=sh(main('entry.json'))if check else None
    if check:
        val=read(main('entry.json'))
        need(all(val.get(k)==v for k,v in context.items())and val['bits']==sh(main('gz'))and
             val['producer']==sh(main('out'))and val['projection']==sh(main('bin')),'inputs')
    pref=work/f'{kind}{step}'
    suffix=lambda s:Path(str(pref)+'.'+s)
    stamp=suffix('json')
    if stamp.exists() and kind!='repeat':
        v=read(stamp)
        for a,x in v['sums'].items():need(sh(work/a)==x,'cached output')
        print(key,kind,step,'already checked',v['tail'],flush=True)
        return v
    before=work/f'feed{step-1}.sky'
    if step:
        iv=read(work/f'feed{step-1}.json')
        need(sh(before)==iv['sums'][before.name],'phase certificate')
    if not check and not feed and step+1<n:
        plus=work/f'mark{step+1}.label';seam=read(work/f'mark{step+1}.json')
        need(sh(plus)==seam['sums'][plus.name],'next')
    now=time.time()
    with tempfile.TemporaryDirectory(dir=work)as slot:
        d=Path(slot);m=d/'map';m.write_bytes(terrain(z.tag).encode())
        inp=[m,str(z.ticks),str(z.mode)]
        prior=folder/(old+'.bin')if old else '-'
        if check:
            p=d/'verify';p.write_bytes(gzip.decompress(main('gz').read_bytes()))
            need(sh(p)==val['plain'],'proof')
            cmd=inp+[d/'bin',prior,p]
            src=judge(z)
        else:
            cmd=inp+['0',('-'if feed else d/'bin'),prior,d/'bitmap']
            src=compiler(z)
        cmd+=[str(cuts[step]),str(cuts[step+1]),before if step else '-',d/'sky']
        if not check:cmd+=[work/f'mark{step+1}.label' if step+1<n and not feed else '-',d/'label']
        try:
            opts=('-O2','-fsanitize=undefined','-fno-sanitize-recover=all')if san else()
            x=wsl(chan.hall.compile(d,src,opts),*cmd,timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as ex:
            p=work/f'fail-{kind}-{step}-{time.time_ns()}.log'
            p.write_text(str(ex)+'\n'+str(ex.stdout)+'\n'+str(ex.stderr),encoding='utf8')
            print(p.name,str(ex.stderr)[:500],str(ex.stdout)[-200:],flush=True);raise
        lines=x.splitlines()
        times=[list(map(int,row.split()))for row in lines if row and row[0].isdigit()]
        need([v[0]for v in times]==list(range(cuts[step]+1,cuts[step+1]+1)),'span')
        sums={};exports=['txt']
        (d/'txt').write_bytes(x.encode())
        endpoint=None
        if step+1<n:
            endpoint=sh(d/'sky')
            if feed:exports.append('sky')
            else:
                need(endpoint==read(work/f'feed{step}.json')['sums'][f'feed{step}.sky'],'seam closure')
        if not feed:exports+=['bin']if check else['bin','bitmap','label']
        for name in exports:
            q=suffix(name);v=d/name;sums[q.name]=sh(v)
            if kind=='repeat'and name=='bin':
                a=read(main('checked.json'))['fragments'][step]
                need(a['sums'][f'audit{step}.bin']==sums[q.name],'reference')
            v.replace(q)
        if check:need(lines[-1].startswith('checked '),'proof status')
        if not feed and not check:need(lines[-1].startswith('root '),'root status')
        out=dict(step=step,stage=kind,span=cuts[step:step+2],tail=lines[-1],prior=previous,sums=sums,exit=endpoint)
        keep(stamp,out,True)
        print(key,kind,step,round(time.time()-now,1),out['tail'] if not feed else 'checkpoint',times[-1][:5],flush=True)
        return out
~~~~~~

<a id="src-mosaic-demo-py"></a>
## mosaic_demo.py

[回到本节](README.md)

~~~~~~python
from split_cover import *
box=DE/'comparison'
def match_gold(k='watchR',repeat=False):
    box.mkdir(exist_ok=True)
    join_segments(locks,k,'mark',gold=True)
    join_segments(box,k,'mark')
    if repeat:
        for i in range(len(schedule(k)[2])-1):launch_slice(box,k,i,'audit')
    join_segments(box,k,'audit')
    truth,copy=[read(p/(k+'.checked.json')) for p in [locks,box]]
    for key,v in truth.items():need(copy[key]==v,'uncut '+key)
    objects=[k+'.'+s for s in ['bin','gz','out']]
    for file in objects:need(sh(locks/file)==sh(box/file),'file '+file)
    return dict(raw=truth,bytes={name:sh(box/name)for name in objects},slices=sh(box/(k+'.entry.json')))
if __name__=='__main__':
    print(match_gold(repeat=True)['raw'])
~~~~~~

<a id="src-slides-inc"></a>
## slides.inc

[回到本节](README.md)

~~~~~~cpp
bool fit(int x,int y,Sky& a){
    const auto &p=at(x,y);
    if(p.in[0])return false;
    if(p.in[1])a.leg=0;
    return a.i1||a.leg;
}
void bank(int x,int y,int q,Sky b){
    if(!offset()){chart=1;paid(x,y,q,b,false,false);return;}
    const int roll=min(6,offset());
    const bool slab=x>=92&&x<=116&&y>=136&&y<=170+offset();
    const int shift=(slab?roll:0)+(b.kick?roll:0);
    bool floor=false;
    if(b.kick)b.kick--;
    for(int j=0;j<=shift;j++){
        int f=y+j;
        if(f>245)break;
        bool shadow=x>=93&&x<=115&&f>=136&&f<=136+offset();
        floor|=shadow||rooms[0][f][x].floor;
        if(rooms[0][f][x].in[0])break;
        if(j)b.freeY();
        if(x<87||x>121||f<132||f>176+offset()){
            chart=0;
            Sky a=b;
            if(fit(x,f,a))paid(x,f,q,a,j&&floor,j);
        }else{
            auto& p=choose[0][offset()][f];
            for(int i=0;i<p.n;i++){
                chart=p.code[i];Sky a=b;
                if(fit(x,f,a))paid(x,f,q,a,j&&floor,j);
            }
        }
    }
}
void slideX(int x,int y,int q,Sky a){
    if(!offset()){chart=1;horizontal(x,y,q,a);return;}
    if(y<=131||y>176+offset()||q==F||belted(q)||
       (x<=92&&x+down(a.ax+delta(a.r))<93)||(x>=116&&x-down(a.bx+delta(a.l))>115)){
        chart=0;horizontal(x,y,q,a);return;
    }
    auto &p=choose[1][offset()][y];
    for(int i=0;i<p.n;i++){
        chart=p.code[i]; Sky z=a;
        if(fit(x,y,z))horizontal(x,y,q,z);
    }
}
void slideY(int x,int y,int q,Sky a){
    if(!offset()){chart=1;vertical(x,y,q,a);return;}
    if(x<88||x>120||y<130||y>178+offset()){
        chart=0;vertical(x,y,q,a);return;
    }
    auto &p=choose[2][offset()][y];
    for(int i=0;i<p.n;i++){
        chart=p.code[i];Sky z=a;
        if(fit(x,y,z))vertical(x,y,q,z);
    }
}
~~~~~~

<a id="src-split-cover-py"></a>
## split_cover.py

[回到本节](README.md)

~~~~~~python
"""Two orders: producer operates backwards on disjoint ranges; reviewer
runs the tagged transitions forwards. Every split must match exactly."""
from mosaic import *
def join_segments(folder,key,kind,source=schedule,terrain=geom12,scratch=cache12,gold=False):
    z,old,cuts=source(key);n=len(cuts)-1
    check=kind=='audit'
    work=scratch/key
    base=meta(z,key,old,cuts,folder,terrain)
    keep(work/'program.json',base)
    main=lambda t:folder/(key+'.'+t)
    headers=[];bodies=[];labels=[];bits=[];sections=[];marker=[]
    prior=sh(main('entry.json'))if check else None
    for i in range(n):
        p=lambda t:work/f'{kind}{i}.{t}'
        h=read(p('json'))
        need(h['step']==i and h['stage']==kind and h['prior']==prior and h['span']==cuts[i:i+2],'identity')
        for k,a in h['sums'].items():need(sh(work/k)==a,'saved piece')
        lines=p('txt').read_text().splitlines()
        need(h['tail']==lines[-1],'finish')
        headers.append(h)
        marker.append(p('bin').read_bytes())
        bodies.append(lines)
        if not check:bits.append(p('bitmap').read_bytes())
        if i+1<n:
            a=read(work/f'feed{i}.json')
            need(h['exit']==a['sums'][f'feed{i}.sky'],'boundary')
            if check:need(h['exit']==read(main('entry.json'))['fragments'][i]['exit'],'same boundary')
            sections.append(h['exit'])
    joined=b''.join(marker)
    if check:
        raw=read(main('entry.json'));tot=[0]*3;rows=[]
        need(main('bin').read_bytes()==joined,'reversible projection')
        for items in bodies:
            for line in items[:-1]:
                q=list(map(int,line.split()))
                q[-3:]=[a+b for a,b in zip(q[-3:],tot,strict=True)]
                rows.append(' '.join(map(str,q)))
            f=items[-1].split()
            need(f[:3]==bodies[0][-1].split()[:3] and f[0]=='checked','bucket')
            tot=[a+int(b)for a,b in zip(tot,f[-3:],strict=True)]
        rows.append(' '.join(bodies[0][-1].split()[:3]+list(map(str,tot))))
        y='\n'.join(rows)+'\n'
        info,cost=chan.lens(y,z.ticks,True)
        need(info==raw['data']and tot==cost,'replica')
        v=dict(hash=chan.hall.old.bodyhash(y),checks=cost)
        if gold:keep(main('checked.json'),v)
        else:
            f=main('checked.json')
            keep(f,dict(**v,fragments=headers),not f.exists())
        print(key,'all scalar',tot)
        return
    flat=[row for b in bodies for row in b if row[0].isdigit()or row.startswith('Goal ')]
    flat+=[row for b in reversed(bodies)for row in b if row.startswith('V ')]
    flat.append(bodies[0][-1])
    y='\n'.join(flat)+'\n'
    data,_=chan.lens(y,z.ticks)
    payload=b''.join(bits[::-1])
    files={'out':y.encode(),'bin':joined,'gz':gzip.compress(payload,compresslevel=2,mtime=0)}
    digest=lambda b:hashlib.sha256(b).hexdigest()
    totals=dict(producer=digest(files['out']),bits=digest(files['gz']),plain=digest(payload),projection=digest(joined),data=data)
    entry=main('entry.json')
    if gold:
        for k,v in totals.items():need(v==read(entry)[k],('uncut',k))
        need(main('out').read_bytes()==files['out']and main('bin').read_bytes()==joined,'raw bytes')
    else:
        for k,v in files.items():
            if entry.exists():need(main(k).read_bytes()==v,'sealed phase')
            else:main(k).write_bytes(v)
        keep(entry,dict(**base,**totals,fragments=headers),not entry.exists())
    print(key,'all arcs',data['first'],data['slots'],data['peak'])
def grid(what,spec=schedule,start=launch_slice,folder=locks,world=geom12,temps=cache12):
    k,method,*rest=what
    n=len(spec(k)[2])-1
    if method.startswith('join'):
        mode='audit'if method.endswith('a')else'mark'
        return join_segments(folder,k,mode,spec,world,temps,'gold'in rest)
    lo,hi=(0,n-1 if method=='feed'else n)if not rest else map(int,rest[:2])
    steps=range(lo,hi)
    if method=='mark':steps=reversed(steps)
    for i in steps:start(folder,k,i,method,spec,world,temps,san='san'in rest)
if __name__=='__main__':grid(sys.argv[1:])
~~~~~~

<a id="src-theorem-lean"></a>
## Theorem.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Delta

def profile (z y h : Int) : Prop := z < y ∧ y-h < z+24

theorem strip (z y h : Int) (hh : h > 0) :
    profile z y h ↔ ∃ i, z ≤ i ∧ i < z+24 ∧ y-h ≤ i ∧ i < y := by
  unfold profile
  constructor
  · intro h1
    exact ⟨max z (y-h),by omega⟩
  · intro h1
    obtain ⟨i,h2⟩ := h1
    omega

theorem sameSlice {z z' l r : Int}
    (agree : ∀ y h : Int, l ≤ y → y ≤ r → h = 6 ∨ h = 11 →
      (profile z y h ↔ profile z' y h))
    (y h : Int) (a : y ≥ l) (b : y ≤ r) (c : h = 6 ∨ h = 11)
    (base : Prop) :
    (base ∨ profile z y h) ↔ (base ∨ profile z' y h) := by
  rw [agree y h a b c]

theorem shadow (lo hi : Int)
    (x : Int) (actual : lo ≤ x ∧ x ≤ hi ∨ x = 0) :
    min lo 0 ≤ x ∧ x ≤ max hi 0 := by omega

theorem lastPin (g day k : Int)
    (late : day ≥ 80) (start : g ≤ 2731000)
    (receive : 2797000 ≤ max (2744000+52690) (g+4001*(k-day+1))) : 95 ≤ k := by
  omega

theorem squeeze (d g u : Int) (day : d ≥ 69)
    (atFloor : g ≤ 2694000) (rise : u ≤ g+4001*(80-d)) :
    u < 2752000 := by omega

theorem tooHigh (d g n price : Int) (late : 76 ≤ d) (time : d ≤ 79)
    (start : (d ≤ 77 ∧ g ≥ 2799) ∨ (d = 78 ∧ g ≥ 2798) ∨ (d = 79 ∧ g ≥ 2797))
    (dur : n = 80-d) (fall : price ≤ 8*n+6*(n+1)+6) : 2730 < g-price := by omega

-- A suffix may change the state partition at every step.
theorem cover {X Y : Type} (step : X → X → Prop) (rel : X → Y → Prop)
    (openAt : Nat → Y → Prop)
    (safe : ∀ k a b z, step a b → rel a z → openAt k z →
            ∃ t, rel b t ∧ openAt (k+1) t)
    (s : Nat → X)
    (first : ∃ z, rel (s 0) z ∧ openAt 0 z)
    (n : Nat) (path : ∀ k, k < n → step (s k) (s (k+1))) :
    ∃ z, rel (s n) z ∧ openAt n z := by
  induction n with
  | zero => exact first
  | succ k ih =>
    obtain ⟨z,matchz,pathz⟩ := ih (fun i h => path i (by omega))
    exact safe k _ _ _ (path k (by omega)) matchz pathz

theorem residual (t k a : Int)
    (paid : t+k ≥ 94) (rise : t+a ≥ 95)
    (r : Int) (either : r-k ≥ 62 ∨ r-a ≥ 51) : t+r ≥ 146 := by omega

theorem boundary (h y : Int) (lift : y ≤ 2797008)
    (foot : h*1000 ≤ y) : h < 2798 := by omega

theorem alternatives (l r k tax : Int)
    (body : tax + l + k ≥ 95)
    (stance : r - k ≥ 51 ∨ r ≥ 66 ∧ tax + l ≥ 80) :
    tax+l+r+80 ≥ 226 := by omega

theorem route (b : Int)
    (paid : b ≥ 226 ∨ b ≥ 160+3+11+53 ∨ b ≥ 160+80 ∨
      b ≥ 160+26+53 ∨ b ≥ 5*37+11+37 ∨ b ≥ 6*37+14) :
    b ≥ 226 := by omega

theorem earlyWest (t : Int)
    (words : t ≥ 163+121+174+415 ∨ t ≥ 298+111+102+415 ∨
      t ≥ 298+232+111+102+225) : t ≥ 873 := by omega

theorem allWords (t f : Int)
    (trunk : 1531 ≤ f) (branches : t ≥ 376+415 ∨ t ≥ 873 ∨ t ≥ 376+549 ∨
     t ≥ 362+111+102+415 ∨ t ≥ 362+232+111+102+225) :
    f+t ≥ 2322 := by omega

theorem price : 2322*17=39474 ∧ 2404*17=40868 ∧ 2887-2322=565 ∧ 2404 < 2502 :=
  by decide
~~~~~~

<a id="src-verify-delta-py"></a>
## verify_delta.py

[回到本节](README.md)

~~~~~~python
"""Complete acceptance and separately invokable heavy subchecks for Delta."""
import argparse
from delta_layers import *
from delta_receipt import stathash12, independent_receipt, count12

def upper12():
    f=ROOT/'fork1/race_resume/result.json'
    q=read(f)
    need([q[k] for k in ('map','side','slot')]==['Celeste/1-ForsakenCity','A',14],'target')
    need(all(q[k] is True for k in ('completed','valid','recorded_from_start')),'formal')
    need(q['paid_game_ticks']==2887 and q['native_ticks_100ns']==2887*170000,'paid')
    return dict(native=sh(f),paid=q['paid_game_ticks'])

def paths12():
    join_segments(locks,'sap','mark')
    join_segments(locks,'sap','audit')
    q=cold_table('sap',complete=False)
    rows=q['rows']
    need(len(rows)==9 and all(rows[i][2:5]==[0,0,0]for i in (0,3,4,5)),'four refusals')
    need(rows[-1][2:5]==[84,3584558,68],'open boundary')
    n=read(DE/'edge-sap.json')
    entry=q['tests']['sap']['entry']
    need(n['closure']==entry['fragments'][3]['exit'] and n['count']==666,'same source')
    p=stathash12()
    need(p['witness']['inputs']==entry['plain'],'same closure')
    # The scalar pass never pairs the highest foot with the speed of a
    # different edge. These numbers can therefore be strictly smaller.
    caps=[max(r[j] for r in p['clock']['bounds'])for j in (-2,-1)]
    need(p['witness']['stats'][0]==[666,2792008,2796009] and caps==[2793007,2797008]
         and all(x<=y for x,y in zip(p['witness']['stats'][0][1:],caps,strict=True)),'independent boundary')
    return q,p

def verify12(write=False,films=False):
    f=DE/'certificate.json'
    need(not write or not f.exists(),'sealed')
    a=parents12()
    b=upper12()
    stone=physical12();clocks=flows12();resources=credits();geo=signatures()
    code=methods()
    logic=chan.panes.proofs(write,DE,'Theorem.lean','Delta')
    gold=[match_gold(t)for t in ['watchR','Zhigh']]
    q,p=paths12()
    v=accounting()
    need(v['bill']['upper']==b['paid']and v['bill']['ms']==39474 and v['bill']['westMs']==40868,'span')
    tests=benchproof(films)
    sources=sorted([x.name for x in DE.glob('*.py')]+['Theorem.lean','Delta.lean','slides.inc'])
    evidence='oracle actor extended corrected edge-sap scalar-sap'.split()
    record=dict(parents=a,files={n:sh(DE/n)for n in sources},upper=b,terrain=stone,
          stepping=clocks,resources=resources,sliceTags=geo,sourceLines=code,lean=logic,gold=gold,
          closure=q,payout=p,evidence={n:sh(DE/(n+'.json'))for n in evidence},
          controls=tests,**v,gameAdvanced=False)
    keep(f,record,write)
    print('Delta',v['bill']['lower'],v['bill']['west'],v['bill']['gap'],len(logic),q['checks'],sh(f))

if __name__=='__main__':
    t=argparse.ArgumentParser()
    for name in ['write','films','sanitize','edges']:t.add_argument('--'+name,action='store_true')
    t.add_argument('--arcs',choices=chain12('sap'))
    t.add_argument('--range',type=int,nargs=2)
    a=t.parse_args()
    need(not(a.edges and a.arcs or (a.edges or a.arcs)and(a.films or a.write)),'separate commands')
    need(not(a.range or a.sanitize) or a.arcs,'reviewer only')
    if a.edges:
        keep(DE/'edge-sap.json',count12('sap'))
        independent_receipt()
        print('Endpoints',stathash12()['witness']['stats'])
    elif a.arcs:
        lo,hi=a.range if a.range else (0,None)
        need(not a.range or split12(a.arcs) and 0<=lo<hi<len(schedule(a.arcs)[2]),'slice range')
        do_repeat(a.arcs,lo,hi,a.sanitize)
        z,p=forest12(a.arcs)
        print('Arc repeat',a.arcs,lo,hi,piece_check(a.arcs,z,p)['checked']['checks'])
    else:verify12(a.write,a.films)
~~~~~~
