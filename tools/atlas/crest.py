"""Last normal room. Compute its intake, rather than using old end times.

Only ordinary, pre-11z first entries are in scope. Recovery and detour
payments are not included in the four normal C++ runs.
"""
from fractions import Fraction as Q
from math import floor,ceil
import re

from .chain import certificate, doc
from .store import require as need, raw, sha
from .needle import atlas, atW
from .receiver import ease,f,DT,cycles
from .validate import end_case
from ..doors import graphs

STEP=Q(4473933,1<<28)
COLUMNS=[(3856,-8),(3888,0),(3912,90),(3960,0),(3968,-8),(3976,-16),
         (4024,-32),(4048,-24),(4064,-16)]


def columns(x):
    return next((value for edge,value in COLUMNS if x<edge),-8)


def geometry(data):
    rooms=doc("data/port-slices.json")["boxes"]
    need(rooms["end"]==[3840,-3208,320,180] and rooms["12a"]==[3824,-3024,320,344],
         "adjacent rooms")
    need(data["types"]==["bonfire","jumpThru","memorial","memorialTextController"] and
         data["spawn"]==[[3896,-3048]],"end inventory")
    event,berry,slat=data["goal"]
    need(event==["eventTrigger",4080,-3088,64,32,"end_city"] and
         berry[0]=="goldenBerryCollectTrigger" and slat==["jumpThru",3888,-3048,24,0,""],
         "not the city trigger")
    need(set(data["predecessors"])=={"11","12","12z","12a"} and
         all(not {"eventTrigger","cassette"}.intersection(c)
             for c in data["predecessors"].values()),"special positioning")
    # Integral positions; the triggering rectangle must overlap the
    # hurtbox or body strictly. Ignore the vertical restriction in pricing.
    goal=event[1]-4+1
    need(goal==4077 and event[1]+event[3]>goal and
         slat[1]+slat[3]==3912,"trigger x")
    mask=data["obstacles"]
    i0,j0=mask["start"]
    xs=mask["width"]
    bits=mask["rows"]
    need((i0,j0,xs,len(bits))==(476,-404,35,28) and
         all(0<=r<2**xs for r in bits),"end cuts")
    rock={(i+i0,j+j0):bool(b&(1<<i)) for j,b in enumerate(bits) for i in range(xs)}
    need(all(rock[i,j] for i in range(498,502) for j in range(-385,-377)),
         "high stone walls")
    for key,b in rock.items():
        if key in atlas():
            need(b==bool(atlas()[key]),"end/12a join")
    tube=[]
    count=0
    for x in range(3818,goal+1):
        top=min(columns(u) for u in range(x-4,x+4))
        rows={v:any(rock[i,(v-3048)//8] for i in range((x-4)//8,(x+3)//8+1))
              for v in range(-182,36)}
        for y in range(-170,36):
            for height in (6,11):
                need(any(rows[j] for j in range(y-height,y))==(y>top),"bad end column")
                count+=1
        if top==90:
            tube.append(x)
    need(tube==list(range(3892,3909)),"end slit")
    for y in range(3014,3027):
        for h in (6,11):
            need([x for x in range(3828,4141) if atW(x,y,h)]==tube,"12a shutter")
    receipt=dict(terrain=count,predecessorCases=13*2*313,tube=tube,ground=[min(tube),max(tube)],
                 trigger=goal,plate=slat[2])
    need(receipt==certificate("passage")["geometry"],"different aperture")
    return receipt

def stroke():
    # Between a grant and its final use a player clock can stop. The
    # price uses total positive vertical movement, not a peak speed
    # guessed independently of the car position on the last contact.
    frames=[]
    for rate,a,b,n in ((2.,-2840,-2904,31),(.5,-2904,-2840,121)):
        t=0.
        for i in range(n):
            need((t==1)==(i==n-1),"phase length")
            y=Q(a)+(b-a)*Q(ease(t)[1])
            frames.append(range(ceil(y-Q(33,64)),floor(y+Q(33,64))+1))
            t=min(1.,f(t+f(rate*DT)))
        frames.extend([frames[-1]]*28)
    excess=-999
    stale=up=0
    extra=frames+frames[:16]
    for i,row in enumerate(frames):
        for start in row:
            at={start:0}
            for j in range(15):
                for end,gain in at.items():
                    excess=max(excess,gain-(start+2904))
                    up=max(up,gain)
                    if j<=2:
                        stale=max(stale,abs(start-end))
                at={v:max(gain+max(end-v,0) for end,gain in at.items())
                    for v in extra[i+j+1]}
    need(excess<=0 and stale<=7 and up<=64,"car stroke")
    return len(frames),excess,stale,up


def lift(data):
    g=graphs()["projection"]
    need({u for u in g if "end" in g[u]}=={"12a"} and
         {u for u in g if "12a" in g[u]}=={"12","end"},"end bypass")
    need(not set(data["predecessors"]["12z"]).intersection(
            {"zipMover","spring","cassette","fallingBlock","cassetteBlock"}) and
         all(atlas()[477,j] for j in range(-3015//8,-2796//8+1)) and 3816-4<3816,
         "western side lookup")
    boxes=doc("data/port-slices.json")["boxes"]
    need(boxes["12z"]==[3088,-3008,320,200] and boxes["12"][1]>=-2912,"side height")
    pre=certificate("mull")["geometry"]["vertical"]
    boards=sorted({y for _,y,_ in data["boards"]})
    need(boards==[-2992,-2984,-2976,-2944,-2736] and pre["cars"]==
         [[3840,-2816,[[3896,-2816]]],[4104,-2840,[[4104,-2904]]]],"moving source")
    spans=[]
    for y in boards:
        start,end=y-1,y+6
        if spans and spans[-1][1]>=start:
            spans[-1][1]=max(end,spans[-1][1])
        else:
            spans.append([start,end])
    def potential(y):
        return y-sum(max(0,min(y,b)-a)for a,b in spans)
    curve=stroke()
    need(curve[0]==208 and cycles(.16)==10,"old lift lifetime")
    low=min(potential(y) for y in (-2912,-2816-12-64-7,-2736-64-12-64-7))
    joint=[potential(y-12)-(y+2904)-7 for y in range(-2904,-2839)]
    target=Q(-6037,2)
    gap=min(low,min(joint))-potential(target)
    need(gap>6*11 and (gap*2).denominator==1,"possibly live vertical grant")
    trace=[f(.16)]
    while trace[-1]>0:
        trace.append(f(trace[-1]-DT))
    pledge=certificate("landmarks")["terminalLease"]
    need(trace==pledge["nativeFloatCountdown"] and
         spans==pledge["freeSnapBands"] and min(low,min(joint))==pledge["afterReservingCarH"]
         and int(2*gap)==pledge["mandatoryHGainStrictlyGreaterTwice"] and
         [curve[1],curve[2],curve[3]]==[pledge["stroke"][k]for k in
             ("worstExcessBeyondRemainingStroke","staleReadMax","maxShortUpwardVariation")],
         "inherited lease")
    return [*curve, int(2*gap),cycles(.16)]

def passage():
    walls=atlas()
    def free(x,y,h):
        return not any(walls[i,j] for i in range((x-4)//8,(x+3)//8+1)
                       for j in range((y-h)//8,(y-1)//8+1))
    narrow=list(range(3892,3909))
    q=certificate("gateway")["socket"]
    need(not walls[476,-382] and walls[477,-382],"curtain outer edge")
    spans=[(-3056,-2992,3816,3840),(-3056,-2992,4128,4160),
           (-3052,-3015,3824,3856),(-3052,-3015,4144,4176)]
    pix=0
    for a,b,x,y in spans:
        need(all(walls[i//8,j//8] for i in range(x,y) for j in range(a,b)),
             "side curtain")
        pix+=(y-x)*(b-a)
    need(pix==q["checkedCurtainPixels"]==5952,"side count")
    for y in range(-3033,-3017):
        need([x for x in range(3824,4145) if free(x,y,1)]==narrow,"floor edge")
    down=0
    for y in range(-3027,-3015):
        need([x for x in range(3840,4161) if free(x,y,1)]==narrow,"lower opening")
        for h in (6,11):
            for x in narrow:
                need(free(x,y+4,h) and 3824<=x<4144 and
                     -3024<=Q(y+12)-Q(h,2)<-2680,"down exit")
                down+=1
    # Only use the obstruction between throat and goal, not its decorative top.
    need(5+4+3==12 and down==q["downProbeCases"]==408
         and narrow==q["physicalExitFloorXCells"] and q["hill"]==[3984,4016,-3080,-3016]
         and all(walls[i,j] for i in range(498,502)for j in range(-383,-377)),
         "upper obstruction")
    # Real center < -3024 is strict. If the previous center did not
    # switch rooms, F>=-3021 even crouched. The upper transition walks
    # upward until F<end.Bottom-4, not less than or equal.
    possible=[]
    for y in range(-3021-12,-3017):
        if all(Q(y)-Q(h,2)>=-3024 for h in (6,11)):
            continue
        while y>=-3208+180-4:
            y-=1
        possible.append(y)
    need(q["worstFootBeforeUP"]==-3021-12 and set(possible)=={-3033} and
         q["firstEndReadyFootLowerInclusive"]==-3033 and
         q["firstEndReadyFootUpperExclusive"]==-3032,"vertical pad")
    return pix,down

def shelf(data):
    """What can be above the last moving object? Recheck even the
    *separate* 29-read plank screen, without assuming it is mandatory."""
    bars=data["boards"]
    actors=certificate("oriel12")["pulse"]["geometry"]
    need([[x,x+w,-y] for x,y,w in bars]==actors["boards"] and
         bars[1:]==certificate("arch")["board"]["boards"],"board intersection")
    levels=sorted(set(-y for x,y,w in bars if y<=-2840))
    need(levels==[2944,2976,2984,2992],"upper ledges")
    ground=set()
    checked=0
    for h in (6,11):
        found=set()
        for g in range(2841,3015):
            for x in range(3844,4140):
                checked+=1
                if atW(x,g,h) and not atW(x,g-1,h):
                    found.add(-g)
        need(found=={-2992,-2984},"floor near exit")
        ground.update(found)
    ledges=ground|{-z for z in levels}
    need(all(atlas()[x//8,y//8] for y in range(-3025,-2881) for x in (3843,4137)),
         "height return via side")
    def up(a,speed):
        v=a+speed
        for k in levels:
            s=1000*k
            if a>=s-19000:
                v=max(v,min(a+1000,s+2000)+speed)
            if a>=s-7000:
                v=max(v,min(a+7000,s+2000)+min(speed,4001))
        return v

    down=[-2975000]
    for _ in range(40):
        a=down[-1]
        down.append(4001+max([a]+[min(a+3000,1000*(s+1)) for s in ledges if a>=1000*(s-3)]))
    fall=[next(i for i,y in enumerate(down) if y>=1000*v) for v in (-2886,-2841)]
    back=[2887000]
    for _ in range(40):
        back.append(up(back[-1],5000))
    refund=next(i for i,y in enumerate(back) if y>=3019000)
    need(fall==[22,33] and refund==23 and 2887+12*(29-fall[0])<3019,"lower excursion")
    envelope=[]
    upper=[1000*(2977-offset) for offset in range(-43,129)]
    for _ in range(32):
        eligible=[v>=3019000 for v in upper]
        need(eligible==sorted(eligible,reverse=True) and any(eligible),"nonmonotone")
        envelope.append(sum(eligible)-44)
        upper=[up(v,4001) for v in upper]
    both=[min(2976+down[t]//1000,envelope[29-t]) for t in range(30)]
    need(max(both)==50<90 and envelope[29]==98,"mixed clocks")
    proof=dict(checked=checked,freeWalls=8138,solid=sorted(ground),boards=bars[1:],
               cars=[[x,-y,path]for x,w,h,y,path in actors["moving"]],
               down=fall,back=refund,limits=envelope,intersection=both)
    need(proof==certificate("mull")["geometry"]["vertical"],"separate plank chart")
    return checked,max(both)


def precision():
    q=1<<22
    eps=Q(1,2**18)
    need(Q(DT)==STEP and 1500*STEP+Q(1,2)<26 and 240*STEP+Q(1,2)<5,
         "clock or residue width")
    need(q*Q(1,2**20)<=8 and q*Q(1,2**22)<=1 and
         (Q(8,q)+2*Q(1,2**20))/STEP+Q(1,2**14)<Q(1,1000),"inverse rounding")
    need(260*q<1<<31 and 223*q<1<<31 and 234*11*12*2*8*6*9<1<<25
         and 223*32<8192 and 1500<4*512,"key overflow")
    c=f(.65)
    for n in (400,1000):
        options=sorted(set([f(f(n*c)*DT),f(f(n*DT)*c),f(n*c*DT),f(n*f(c*DT))]))
        need(options==sorted(set([f(n*c*DT),f(f(n*c)*DT)])),"steering rounding")
    need(dict(Q=q,dt=DT,air=options)==certificate("passage")["numeric"] and len(options)==2,
         "missing rounding order")
    need(cycles(.2)==12 and cycles(.06)==4 and 5*2418+667+500<15000 and
         6*2418<15000 and 145*STEP+Q(2,2**20)<Q(2418,1000) and
         40*STEP+Q(2,2**20)<Q(667,1000),"pre-read drift")
    need(210*STEP-eps>Q(7,2) and 390*STEP-eps>Q(13,2) and
         (650-11-40)*STEP-eps>8,"first collision")
    need(130*STEP-eps>2 and 166*STEP-eps>Q(5,2) and 170*STEP+eps<3
         and 180*STEP-eps>3 and 240*STEP-eps>4 and 325*STEP+eps<6,"tube widths")
    drag=260*STEP-Q(1,1000)
    need(drag>4 and 130-drag+40<166 and 166-drag+40<202,"second sweep")
    need(6*145*STEP+12*eps<=Q(29,2)+Q(1,4096) and
         (5*145+40)*STEP+11*eps<Q(29,2) and
         15-(6*105-15*Q(15001,1000))*STEP+6*eps<9 and
         -105+5*Q(15001,1000)<-29,"sixth sweep")
    x=certificate("mull")["geometry"]["speed"]
    need(x["dt"]==str(STEP) and x["error"]==str(eps) and
         x["limits"]==[[210,166,202],[390,240,280]],"credit caps")
    return x["limits"]

def intake(rows,digits,expiry=4):
    # rows enumerate integer centers and two movement senses. Life=0
    # labels are not silently deleted in the middle of the tube.
    remaining={}
    for kind,source in digits.items():
        need(kind in ("pure15","pure23","gap6"),"bad family")
        for t,x,atk,bits,u,wsr,n,posture in source:
            need(t==atk==u==posture==0 and (abs(wsr)==650 if n else wsr==0),
                 "ready fields")
            key=(x,n if wsr>0 else -n,bits-10)
            need(key not in remaining,"duplicate old tag")
            remaining[key]=kind
    for x in rows:
        for life in range(-expiry,expiry+1):
            gap=x-3892 if life<0 else 3908-x if life>0 else 0
            if gap>6:
                continue
            for bits in ((15,23) if gap<=3 else (0,)):
                group="pure"+str(bits) if bits else "gap6"
                need(remaining.pop((x,life,bits),None)==group,"lost inlet")
    need(not remaining,"extra inlet")
    return {k:len(v) for k,v in digits.items()}


def body(source):
    # Check the literal ground profile used for each side probe in all
    # emitted controllers. The union of the two rooms is checked separately.
    code=b"".join(source.split())
    points=b"".join(f"x<{a}?{('DEEP' if b==90 else b)}:".encode() for a,b in COLUMNS)
    need(code.count(b"intcol(intx){return"+points+b"-8;}")==1 and
         b"R=Q/2,LO=3844,GO=4077,MAXT=65,DEEP=90;" in code and
         b"#ifndefOLD_STEER" in code and
         b"if(a.yy.l>21*Q)return;" in code,"end terrain law")
    return code


def closure(raw_bytes,deadline,maxlevel):
    block=[]
    for n,line in enumerate(raw_bytes.decode("ascii").splitlines(),1):
        line=("level "+line).split()
        need(line[::2]=="level first cells peak keep visits accepted digest traced".split()
             and len(line)==18 and n<maxlevel,"unknown pass")
        idx,first,cells,peak,keep,visits,merged,mark,traced=map(int,line[1::2])
        need(idx==n and 0<peak<=cells<=48000000 and peak<=6000000 and visits>0
             and merged>0 and not traced and 0<=keep<=cells and 0<=first<=deadline,
             "coverage profile")
        need(not block or block[-1][0]>0,"pass after clearance")
        need((first>0)==(keep>0) and (first>0 or mark==0),"inconsistent terminal")
        block.append((first,cells))
    need(block and not block[-1][0],"no zero layer")
    return block


def original(package):
    history=certificate("mull")
    z=history["profiles"]
    armed=doc("derivations/arch/terminal.json")["hot"]
    need(set(package)=={"hot","pure15","pure23","gap6","positive"},"end tasks")
    summary={}
    for k,p in package.items():
        end_case(k,p,history)
        code=body(raw(p["kernel"]))
        need(p["flags"]==["-ffp-contract=off","-march=x86-64-v3"],"terminal binary")
        if k=="positive":
            continue
        depth,levels,start,attack,view=map(int,p["args"])
        need(depth==46 and start==attack==0 and view==1,"end horizon")
        turns=closure(raw(p["ledger"]),depth,levels)
        if k=="hot":
            need(depth==armed["args"][0] and
                 b"a.wb=p.atk;" in code,"up-dash attack")
        else:
            far=k=="gap6"
            need((b"intcap=time==1?390:time==2?240:180;" if far else
                  b"intcap=time==1?210:166;") in code and
                 (b"a.save.clip(-280,280)" if far else b"a.save.clip(-202,202)") in code and
                 b"a.v.clip(-105,-29)" in code and b"a.yy.clip(R-1024,9*Q)" in code and
                 b"if(code&16)a.m=MARK;" in code and b"a.flat=(code&8)?18:0;" in code,
                 "incompatible cold law")
            need(len(turns)==len(z[k]["passes"]),"lost level")
        summary[k]=[t for t,_ in turns]
    return summary


def extras(passage_group,package):
    q=passage_group["jobs"]
    need(set(q)=={"spawn","extended"},"missing widened trial")
    controls=passage_group["logic"]
    alt=q["extended"]["programs"]["source"]
    init=q["spawn"]["programs"]["source"]
    hot=package["hot"]
    need(alt["kernel"]==hot["kernel"] and
         alt["flags"]==init["flags"]==hot["flags"] and
         alt["args"]==["46","8","-2","0","1"] and
         init["args"]==["30","5","-4","0","1"],"extended invocation")
    base=raw(hot["kernel"])
    plus=raw(init["kernel"])
    old=certificate("passage")
    need(sha(base)==controls["base"]==old["code"]["reach.cpp"] and
         sha(plus)==controls["reported"] and controls["archive"]==old["spawn"],
         "reload receipts")
    root=body(base)
    need(b"elseif(p.x==-2){assert(!time);for(intx=3892;x<=3908;x++){" in root
         and b"Statez=seed({x,18,0,0,0,0,0});z.be=z.bw=12;z.hop=3;store(z);" in root,
         "wide root")
    cancel=body(plus)
    begin=cancel.index(b"if(p.x==-4){")
    back=cancel.index(b"if(p.x==-1){",begin)
    need(cancel[begin:back]==b"if(p.x==-4){for(intg=0;g<=5;g++){Statea{};"
         b"a.center(3896);a.yy={0,0};a.m=NORM;a.q=1;a.gr=g;store(a);}}else" and
         cancel[:begin]+cancel[back:]==root,"changed motion on re-entry")
    extra=closure(raw(alt["ledger"]),46,8)
    reboot=closure(raw(init["ledger"]),30,5)
    need(extra[-1]==(0,944296) and reboot==[(0,3484186)],"widened receipts")
    return [t for t,_ in extra],int(init["args"][0])+1


def refunds(spawn):
    # Once the chapter clock has started the first paid departure
    # cannot recur for free just because the final re-entry starts cold.
    fade=cycles(.5)
    delay=cycles(.6)
    ordinary=cycles(.65)-2
    need(fade==30 and delay==36 and ordinary==37,"transition budget")
    costs=(fade+spawn-2,fade+delay-1,2*ordinary)
    need(costs==(59,65,74),"interruption guard")
    return costs


def check(ns,packages):
    data=doc("data/crest.json")
    room=geometry(data)
    count,maximum=shelf(data)
    curtain=passage()
    clock=lift(data)
    precision()
    pack=packages["mull"]["tasks"]
    dates=original(pack)
    orders=certificate("mull")["profiles"]
    labels=intake(room["tube"],{k:orders[k]["origins"] for k in ("pure15","pure23","gap6")})
    added,spawn=extras(ns["passage"],pack)
    excursions=refunds(spawn)
    amounts=[j["days"]+1 for k,j in pack.items() if k!="positive"]
    due=min(*amounts,*excursions)
    need(certificate("mull")["tube"]==
         dict(roots=labels,cold=min(amounts),hot=pack["hot"]["days"]+1,ordinary=due),
         "end accounting")
    return dict(terrain=room["terrain"],columnCount=len(room["tube"]),back=curtain,
                lease=clock,predecessor=[count,maximum],roles=labels,checks=dates,
                wider=added,recovery=excursions,due=due)
