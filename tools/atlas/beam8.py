"""Upper rooms 8 and 8b: two independent tests for the detection dates.

Proof constants here are hypotheses on the game, not claims about a
single speedrun. Shapes and trigger signs are explained in the workbook.
"""
import json
import math
import struct
from fractions import Fraction as Fr
from .crane7 import atW,solid
from .chain import doc,certificate as cert
from .receiver import DT,ease,f
from .stone12 import rampSL,rangesW as rg,shift_table
from .store import manifests,raw,sha,require as need


def border(room):
    x,y,w,h=doc("data/port-slices.json")["boxes"][room]
    return x+4,x+w-4,-y-h,-y


def series(k):
    task=manifests()["ramp8"]["tasks"][k]
    return raw(task["kernel"]).decode(),raw(task["ledger"]).decode()


def hz(x,g,h=6):return atW(x,g,h)


def bands(x,l,h):return rg([g for g in range(l,h+1)if hz(x,g)])


def dimsVT():
    zones={k:list(border(k))for k in ['7','7a','8','9z','8z','8zb','8b']}
    need(zones=={'7':[2540,2852,1456,1672],'7a':[2860,3220,1456,1672],
        '8':[2700,3012,1676,1856],'9z':[2700,3012,1856,2048],'8z':[2060,2372,1584,1888],
        '8zb':[2380,2692,1672,1888],'8b':[3020,3332,1724,1904]},'bounds')
    # 8zb eastern hole. Neither high nor low lip can be vaulted.
    need(all(bands(x,1648,1906)==[[1768,1786]]for x in range(2677,2697)),'east gap')
    need(all(not hz(x,g)for x in range(2525,2693)for g in range(1648,1672)),'low lip')
    need(all(not hz(x,g)for x in range(2380,2693)for g in range(1875,1907)),'ceiling')
    need(all(not hz(2717,g)for g in range(1768,1787)),'east end')
    need(all(not hz(x,g)for x in range(2852,2872)for g in range(1430,1680)),'7a west')
    need(all(not hz(x,g)for x in range(2693,2701)for g in range(1655,1871)if not 1768<=g<=1786),'opposite hole')
    gap=[[x,g,h] for h in (6,11)for g in range(1666,1676)for x in range(2700,3013)if hz(x,g,h)]
    for x,g,h in gap:
        need(hz(x,g-4,h),'no delayed cabinet')
        need(2716<=x<=2732 or x==2916 or 2956<=x<=2964,'isolated')
        need(1456<g+h/2-12<1672,'down probe')
    for x in range(2856,3016):
        for g in range(1667,1678):
            if not hz(x,g):continue
            need(x==2916 or 2956<=x<=2964,'up probe')
    sp=[[2720,-1704],[3008,-1808],[2960,-1680],[2908,-1792]]
    def closest(u,v):
        labels={};pad=1<<50
        for x in range(u[0],u[1]+1):
            for g in range(v[0],v[1]+1):
                d=sorted(((x-a)**2+(g+b)**2,a,-b)for a,b in sp)
                m,x0,g0=d[0];pad=min(pad,d[1][0]-m)
                labels[x0,g0]=True
        need(pad>0,'strict closest')
        return [list(map(list,sorted(labels))),pad]
    west=closest([2692,2722],[1755,1794])
    south=closest([2916,2964],[1667,1681])
    need(west[0]==[[2720,1704]]and south[0]==[[2960,1680]],'cold restarts')
    # A path must cross this interval before entering the *other*
    # chamber whose floor starts at height 1864. No assertion there.
    rows=[rg([x for x in range(2700,3013)if hz(x,g)])for g in range(1851,1868)]
    need(rows[:13]==[[[2908,2908]]]*13 and rows[13]==[[2788,2860],[2892,2908]],'roof of 8')
    east=rows
    return dict(rooms=zones,west=west,south=south,probes=len(gap),north=east)


def roofVT():
    data={}
    for k,c in [('A',0),('W',0),('N',26)]:
        key='stone'+k
        code,out=series(key)
        need('constexpr int westEnd='+str(61-c)+';'in code and 'if(day>='+str(56-c)+'){'in code,
             'first prefilter')
        need('if(x>=220)census(6,g);'in code and 'zone=0;'in code,'endpoint')
        r=[list(map(int,z.split())) for z in out.splitlines() if z[:1].isdigit()][:55-c]
        need(len(r)==55-c and max(x[5]for x in r)<1851,'old height')
        y=max(x[11]for x in r)
        need(y<=1814,'ascent')
        data[k]=[len(r),max(x[5]for x in r),y,r[-1][11]]
    # No new upward grant. A spring, a late crossing into the east or
    # the 1792 platform restarts BELOW the same 1815 bound.
    need(1815000+8*4001<1851000 and 55+8==63,'north alternatives')
    return data


def wheelsVT():
    from fractions import Fraction as F
    z=[[3032,1528,16,16,3032,-1600],[3088,1520,16,16,3088,-1592],
       [3144,1536,16,16,3144,-1608]]
    need(max(c[1] for c in z)==1536 and all(-c[5]-c[1]==72 for c in z),"three cars")
    # The exposure below assumes the original motion start and release.
    # Check binary32 counter durations for each duration in the argument.
    for ticks,val in zip((4,6,10,12,30),(.06,.1,.16,.2,.5)):
        age=f(val)
        for j in range(ticks):
            need(age>0,"short clock")
            age=f(age-DT)
        need(age<=0,"long clock")
    # The 16th forward value, using 16.01/30 and 22/7 above the true angle.
    x=F(1601,3000)*F(11,7)
    amp=72*(x*x/2-x**4/24+x**6/720)+F(1,1024)
    need(amp<F(51,2),'round up')
    need(1660-15*8>1536 and 36-16-7<=16,'motion only after alert')
    # After the last new supply, at most 10 more active updates; any
    # residual pointer may claim at most the entire early rise once.
    start=1536+25+9
    after=[start]
    for _ in range(10):
        h=after[-1]
        h=max(h,min(1594,h+7)if 1586<=h<=1594 else h,
                min(1594,h+1)if 1573<=h<=1594 else h)
        after.append(h+5)
    need(1536+25+9+10*6+7+25<1667,'no inherited grant')
    need(1+17+72>37+17+23==1+17+59,'amortized')
    return dict(cars=z,taylor=[amp.numerator,amp.denominator],last=after,
        upper=1536+25+9+10*6+7+25,reserve=59)


def stonesX():
    layout=cert("ramp8")["stone"]["solids"]
    parts=layout["cols"]
    need([2808,-1803,16,3]in parts['Spikes'] and parts['FallingBlock']==[[2808,-1800,16,56]],'collision')
    for t in ['CrumblePlatform','JumpthruPlatform']:
        for x,y,w,h in parts[t]:
            need(x>=2824 or x+w<=2808,'not a second owner')
    def fg(x,y):return solid(x//8,y//8)
    need(all(fg(x,-1680)and not any(fg(x,y)for y in range(-1818,-1680))for x in range(2808,2824)),'column')
    # No other solids/one-way supports in these two columns of feet.
    for t in ['CrumblePlatform','JumpthruPlatform']:
        for x,y,w,h in parts[t]:
            need(x>=2832 or x+w<=2800,'slip columns')
    poses=[]
    alt=[]
    for c in range(65):
        y=-1800+c
        side=[]
        for x,d in [(2804,1),(2828,-1)]:
            for h in [6,11]:
                v=clear=blocked=miss=0
                for f in range(y+1,y+56+h):
                    v+=1
                    # Test both samples, including Top + 2a, rather than
                    # assuming the high pixel by the current wall is clear.
                    def slip(a):
                        i=x+4 if d==1 else x-5
                        def empty(j):return not fg(i,j) and not (2808<=i<2824 and y<=j<y+56)
                        return empty(f-h+4+a) and empty(f-h+2*a)
                    if not slip(0):continue
                    clear+=1
                    cross=(x+d*8+4>2808 and x+d*8-4<2824 and f>y-3 and f-h<y)
                    if cross and slip(-1):blocked+=1
                    else:miss+=1
                    if c==0:alt.append([x,d,h,f])
                need(miss==0 and clear>0,'eligible pointer')
                side.append([x,h,v,clear,blocked])
        poses.append(side)
    # For each degree of freedom independently re-evaluate the sampled
    # cells as an open interval in vertical eye height.
    need(all(u[3]==u[1]-5 and u[2]==55+u[1]for v in poses for u in v),'analytic subset')
    return dict(placements=poses,solids=layout,poses=sum(a[2]for r in poses for a in r),
                clear=sum(a[3]for r in poses for a in r),ifSpikeRemoved=alt)


def reachX(d):
    # precompute with an independent upward margin
    k=max(0,d-43)
    return (k*(k+1)*695+5000)//10000


def spanProofVT():
    points=[]
    for r in [0,4,5,6,11,13]:
        t=0;ex=0;wide=0
        for y in range(6,234):
            last=None;seen=set()
            for z in range(65):
                signature=tuple((i,h)for i in range(y-r,y+r+1)for h in (6,11)if 88+z<i<144+z+h)
                change=not z or any(abs(y-z-i)<=r for i in [88,149,154])
                if change:last=signature;t+=1
                if r not in (0,11,13)and signature!=last:raise ValueError((y,z,r))
                need(last==signature,'representative')
                if not z or abs(y-z-88)<=r+1 or 150-r-1<=y-z<=155+r+1:seen.add(signature);wide+=1
                need(signature in seen,'old representative')
                ex+=1
        points.append([r,ex,wide,t])
    return points


def elbowsVT():
    marks=stonesX()
    need(json.loads(json.dumps(marks))==cert('ramp8')['stone'],'hop source')
    d=shift_table(80,0)
    edges=[0]*31+[min(64,z)for z in d]
    need(all(0<=edges[j]-edges[j-1]<=3 and edges[j]<=min(64,reachX(j))for j in range(1,len(edges))),'new clock cap')
    need(edges[45]==0 and edges[46]==1 and edges[61]==24 and edges[64]==32,'joint')
    def fit(x,y,h):return atW(x+2672,1888-y,h)
    feet=[]
    for x in range(133,156):
        q=184 if x<140 or x>148 else 208
        for h in (6,11):
            need(all(fit(x,y,h)for y in range(88,q+1))and not fit(x,q+1,h),'actual ledge')
        for k in ('CrumblePlatform','JumpthruPlatform'):
            for x1,_,w,_ in marks["solids"]["cols"][k]:
                need(x+2672+4<=x1 or x+2672-4>=x1+w,"not on another actor")
        feet.append([x,q])
    success=[];total=dead=0
    for x,Y in feet:
        for h in (6,11):
            for end in range(1,65):
                base=144+end
                target=base+h
                for move in (1,2,3):
                    if move>end:continue
                    for y in range(Y-2,Y+1):
                        if not target-move<=y<=Y<target:continue
                        for shrink in ([False,True]if h==11 else [False]):
                            total+=1
                            k=6 if shrink else h
                            def good(i,j):
                                return fit(i,j,k)and not(132<i<156 and end+88<j<target-h+k)
                            if shrink and good(x,Y):p=(x,Y)
                            elif shrink and good(x,target):p=(x,target)
                            else:
                                p=next(((x+i*a,z+j*b)for z in (Y,target)for i in range(4)
                                    for j in range(6)if i or j for a in (1,-1)for b in (1,-1)
                                    if good(x+i*a,z+j*b)),None)
                            if p is None:dead+=1;continue
                            need(y>=Y-2 and Y+1-144-h<=end<=y+3-144-h and end>=30,'dispatch')
                            u,v=p
                            need(p==(x,Y)or Y==184 and(
                                133<=x<=135 and p==(132,Y)or 153<=x<=155 and p==(156,Y)
                                or 185<=v<=187 and (137<=x<=139 and u==140 or 149<=x<=151 and u==148)),'branches')
                            success.append([x,h,end,move,y,int(shrink),u,v])
    moved=[v for v in success if v[0]!=v[-2]]
    need(dead>0 and moved and {v[-2]for v in moved}=={132,140,148,156},'nontrivial shift')
    return dict(sweep=edges[:81],feet=feet,cases=total,dead=dead,proxy=min(success),early=min(v[2]for v in success),
        shift=len(moved),example=moved[0],strip=sha(json.dumps(success).encode()))


def springboardVT():
    need(cert("ramp8")["stone"]["solids"]["cols"]["Spring"]==[[2936,-1686,16,6]],"site")
    g=[[x,y,h]for x in range(261,284)for y in range(205,219)for h in [6,11]
      if atW(2672+x,1888-y,h)]
    need(g and all(268<=x<=283 and 205<=y<=208 and all(atW(2672+x,1888-u,11)
        for u in range(201,y+1))for x,y,h in g),'up corridor')
    for k in ['bridgeW','bridgeA','stoneN']:
        code,out=series(k)
        n=30 if k=='stoneN'else 56
        need('x>=261&&x<=283&&h>=1670&&h<=1683' in code and f'(day<={n}&&target)'in code,
            'old observation')
        need(out.splitlines()[-1].endswith('terminal 0'),'old closed')
    # Full and shortened suffix use same first tag, with the broader
    # spring domain starting one day after the earlier test expired.
    return dict(corridor=len(g),days=[57,40,98],alive=rampSL(99)['refill'])


def checkImpactVT():
    return dict(squeeze=elbowsVT(),release=springboardVT(),caps=rampSL(99),windows=spanProofVT())


def tunnelGD():
    out=[]
    for h in [6,11]:
        for x in range(2997,3036):
            row=rg([g for g in range(1640,1890)if atW(x,g,h)])
            span=1808,1840-h
            # The original assertion improperly treated tiles below the
            # 8 -> 7a transition as part of the same corridor.
            lower=([[1640,1656-h]] if x<=3012 else [[1640,1642]] if h==6 and x<=3020 else [])
            need(row==lower+[list(span)] and all(b<1661 for a,b in lower),'inside the domain')
            out.append([h,x,*span,lower])
    # From the first step with x>=3013, the complete body is in the
    # aperture. A new vertical adjustment can't find a column with a
    # different roof or floor. Keep a surplus across each side.
    need(3013-5>=2997 and 3024+5<=3035,'separation')
    return dict(strip=out,actors=[])


def pointsGD():
    rays=[]
    for direction,x0,x1,g0,g1 in [('Right',264,267,1808,1864),('Left',293,296,1808,1856)]:
        hb=[]
        for x in range(240,326):
            for y in range(60,150):
                for h in (6,11):
                    g=1936-y
                    side=x-4<x1 and x+4>x0
                    low=x0-3;high=x1+3
                    weak=side and g+h>g0 and g+2<g1
                    probe=side and g+h>g0 and g<g1
                    need(weak==(low<=x<=high and 1939-g1<=y<=127+h),'injury')
                    need(probe==(low<=x<=high and 1937-g1<=y<=127+h),'range')
                    if weak:hb.append([x,y,h])
        need(len([v for v in hb if v[1]>=134])==50,'tall extension')
        rays.append([direction,len(hb),hb[0],hb[-1]])
    # Existing A and B sides; no permanent spike mover passes here.
    # Trigger reset decrements only in the positive branch, never refills in it.
    word=lambda y:struct.unpack("<I",struct.pack("<f",y))[0]
    start=f(.1)
    h=[]
    while start>0:
        h.append(word(start))
        start=f(start-DT)
    need(len(h)==6,"refill period")
    return dict(rays=rays,timer=h,terminal=word(start))


def motors():
    values=[]
    for x,h,d in ((152,1760,48),(240,1752,56)):
        time=previous=0.
        phases=[]
        for i in range(31):
            _,measured=ease(time)
            vt=min(130,math.ceil(60*d*(measured-previous)+.35)) if i else 0
            phases.append([x,1936-h-round(measured*d),0,vt])
            previous=measured
            time=min(1.,f(time+f(2*DT)))
        values.append(phases)
    need(values==cert("windlass8")["timing"]["tables"],"movement")
    return values


def calendarGD(n,primary):
    # Explicitly enumerate each physical secondary launch at relative offset
    # b (n+1 means none), every later contact, and each permissible pointer write.
    # Decode the result back by day, observed age, absence of a current pointer,
    # and physical motor sought. An over-grant before the write is harmless.
    m=motors()
    k1=1-primary
    use=[[[[0,0] for c in range(2)]for age in range(t+1)]for t in range(n+1)]
    for b in range(1,n+2):
        z=[0,0];z[k1]=b
        y=[[1936-v[min(30,max(0,j-8-s))][1] for j in range(n+1)]for v,s in zip(m,z)]
        for car in (0,1):
            for j in range(1,n+1):
                high=y[car][j]
                water=high+1+int(high>1797)*5+5*(n+1-j)
                last=n+7 if water>=1899 else -1
                if last<0:
                    for owner in (0,1):
                        for w in range(max(0,j-12),j+1):
                            if owner!=car and w+3>j:continue
                            credit=y[owner][min(w+12,n)]-y[owner][j-1]
                            if water+credit>=1899:last=max(last,w)
                if last<0:continue
                for t in range(j):
                    age=max(0,t-b+1)
                    for c in (0,1):
                        if c and t+7>last:continue
                        use[t][age][c][car]=max(use[t][age][c][car],j-t)
    return [z for a in use for d in a for pair in d for z in pair]


def clocks(jobs):
    """Cut the common gate implementation out of the signed programs."""
    d=cert("gondola8")
    by_name=d["layers"]["calendar"]["parts"]
    for k in (0,1):
        sample=d["cover"]["clocks"][k]
        plans=sorted((v["key"],j) for j,v in by_name.items() if v["key"].startswith(str(k)+"_"))
        terms=sorted(set(int(s.split("_")[1]) for s,_ in plans))
        need(terms==[r[1] for r in sample["table"]],"wrong clock set")
        code=[raw(jobs[j]["programs"]["source"]["kernel"]).decode() for _,j in plans]
        need(len({z[z.index("int gate["):z.index("inline bool buy")] for z in code})==1,
             "incompatible gates")
        source=code[0].split("int main(")[0]+"""int main(){
        for(int n:{DUE}){
            for(auto&r:gate)for(auto&f:r)for(auto&v:f)v[0]=v[1]=0;
            stopAt=n;allowance();
            for(int t=0;t<=n;t++)for(int a=0;a<=t;a++)
                for(int c=0;c<2;c++)for(int k=0;k<2;k++)cout<<gate[t][a][c][k]<<' ';
            cout<<endl;
        }
    }
""".replace("DUE",",".join(map(str,terms)))
        need(sha(source.encode())==sample["program"],"date-check kernel")
        tables=[]
        for tag,n,width,ones,digest in sample["table"]:
            actual=calendarGD(n,k)
            need(k==tag and len(actual)==width and sum(p!=0 for p in actual)==ones and
                 sha(struct.pack("<%di"%width,*actual))==digest,"date-check table")
            tables.append(actual)
        yield source,tables


def live():
    """Build only this independent subproblem, not the large 8b moves."""
    from pathlib import Path
    import subprocess
    import tempfile
    from .network import networks
    from .physical import process
    jobs=networks()["gondola8"]["jobs"]
    for k,(src,truth) in enumerate(clocks(jobs)):
        with tempfile.TemporaryDirectory(prefix="doors8-") as d:
            d=Path(d)
            file=d/"clock.cpp"
            file.write_bytes(src.encode("utf8"))
            exe=d/"compare"
            subprocess.run(["g++","-std=c++20","-O3","-msse4.1","-ffp-contract=off",
                            "-march=x86-64-v3","-fopenmp","-DLANES=3","-Wall","-Wextra","-Werror",
                            str(file),"-o",str(exe)],check=True,cwd=d,timeout=240)
            data=process(exe,d,[])
            measured=[list(map(int,z.split()))for z in data.splitlines()]
            need(measured==truth,"clock drift")
            print("Gate",k,len(truth),sum(map(len,truth)),"values")
    print("OK beam8 2")


if __name__=="__main__":
    live()
