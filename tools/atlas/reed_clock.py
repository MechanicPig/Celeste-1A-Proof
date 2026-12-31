"""The extended 12a time window and the crossings not paid by the large tables."""
from struct import Struct

from . import diadem_clock, needle, ogee, ogee_clock
from .store import require

F32 = Struct("<f")


def single(x):
    return F32.unpack(F32.pack(x))[0]


def motor():
    """Time is counted in P steps, not raw frames. S_i follows P_i."""
    v,first,*_ = diadem_clock.overlap()
    last = 112-21
    require(v==69 and 89-21<v and first==79 and first<=last, "Reed movers")
    t = 0
    for _ in range(last-v+1):
        t = single(t+single(float(needle.DT)/2))
    require(single(t*single(1.5707963267948966)) < .31 and
            28*.31**2+.01 < 3, "Reed westward displacement")
    # Zone of the push, including head, footing and side probe.
    cells = 0
    for x in range(3872,3931):
        for g in range(2770,2829):
            for h in (6,11):
                require(needle.atW(x,g,h), "Reed H push")
                cells += 1
    whole = last-first
    # With a positive V step in S_(alpha-1) actually lifting the player,
    # integer foot height would still be <= 2904 before P_alpha.
    require(2904+5<2911, "Reed last shove")
    slots = whole-2
    curve = needle.DX
    gained = max(curve[i]-curve[j] for i in range(len(curve))
                 for j in range(max(0,i-slots),i+1))
    cap = 2816+whole*5+gained
    require((last,whole,slots,gained,cap)==(91,12,10,32,2908) and cap<2911,
            "Reed late H")
    return cells,whole,slots,cap


def lease():
    def expires(value):
        value = single(value)
        for t in range(1,32):
            value = single(value-float(needle.DT))
            if value<=0:
                return t
        raise ValueError("Reed timer")
    direction,attack,jump = 10, expires(.3)-1, expires(.25)-1
    weight = single(float(needle.DT)*900)
    require(weight>14.75 and 178-4*14.75<120 and 160-3*14.75<120,
            "Reed cooldown")
    # Last old strong day after a fresh F0, and after a Q ten updates before b.
    after_request = attack+jump+4
    after_low = jump+3-10
    require((attack,jump,after_request,after_low)==(17,14,35,7),"Reed leases")
    require(240*needle.DT < 4.001 and needle.height(120)==2001 and
            170*needle.DT+.5<3.5 and needle.height(178)==3000, "Reed velocity caps")
    return direction,after_request,after_low


def lintel():
    """Before H has moved: above 2744 the passage has a continuous ceiling."""
    require(needle.DX[:3]==[0,0,0] and 13*4001<53000, "Reed early gap")
    cells = 0
    for x in range(3816,3860):
        for g in range(2745,2802):
            for h in (6,11):
                clear = needle.atW(x,g,h)
                inside = x+4>3840 and x-4<3856 and g+h>2792 and g<2816
                require((clear and not inside)==(g+h<=2792), "Reed side tunnel")
                cells += 1
    # A surviving old Q crosses by ordinary sweeps; no dash attack at
    # that point, hence 4, not 5, for a rightward corner correction.
    require(3820+3+4<=3828 and 3828+9*3+4<3860 and
            2786+3*3<2796 and 10-4<=6, "Reed old launch")
    return cells


def coast(t):
    return 3000*min(t,6)+2001*max(0,t-6)


def gamma():
    direction,_,cut = lease()
    require(cut==7 and direction==10 and lintel()==5016,"Reed b stock")
    dates = []
    for j in range(direction+1):
        p = next(i for i in range(36)
                 if 2800000+coast(i)+int(j>0)+4001*j>=2869000)
        dates.append(p+j+int(j>0))
    require(dates==[32,*range(32,22,-1)], "Reed pure cost")
    groups = []
    for label,j,old,_ in needle.coldClockN()["price"]:
        groups.append((label,dates[j] if j or label=="purse" else old))
    return groups


def high():
    """Bound every prefix up to the FIRST high visit after b."""
    direction,fade,_ = lease()
    ceilings = []
    for when in range(46):
        # 0: no request from b+1 to the high visit (one can have
        # started earlier). 45: conserved through all 44 actions.
        value = 2801001 if not when else 2800000
        for t in range(1,45):
            if t<when:
                phase = coast(t)-coast(t-1)
            elif t==when:
                phase = 1
            elif t<=when+direction:
                phase = 4001
            else:
                phase = 3000 if t<when+fade else 2001
            value = needle.bonus(value)+phase
            require(value<2944000,"Reed first high day")
        ceilings.append(value)
    require((ceilings[0],max(ceilings))==(2937021,2940014),"Reed early high")
    require(8*4001+1000<34000, "Reed descent")
    return ceilings[0],max(ceilings),45+9+1,45+9+1+1


def slab():
    count = 0
    for x in range(3851,4130):
        for h in (6,11):
            for g in range(2905,2918):
                require(needle.atW(x,g,h)==(3860<=x<=4124),"Reed alpha seam")
                count += 1
    require(185*needle.DT+.5<4.5 and 2910+4==3040-126, "Reed alpha height")
    return count


def recross():
    """Price low excursions using the SAME last moving phase at both ends."""
    bills = needle.lowClockN()["sales"]
    early,_ = ogee_clock.excursion()
    require(early==[50,46,46,50] and slab()==7254, "Reed old low days")
    hot, up, loop = [],[],[]
    for a,b in zip(needle.timingsO()["clock"],bills,strict=True):
        p,t,d,y,v,drop,*_ = a
        require([p,t,drop]==b[:3] and t==d+9,"Reed last phase")
        # First type: no H; use at most eight pixels for the first two
        # downward days in the critical three cases, as at Ogee.
        fall = drop+int(p in (5,11,12))
        if fall!=drop:
            require(drop<=2 and 8*drop<y-42-2791,"Reed fast fall")
        total = 0
        for i in range(fall+1,80):
            rate = max(185,105+v,160+v-14*max(0,i-24))
            total += max(needle.height(rate),4001 if i<=10 else 0)
            if total>=119000:
                break
        require(i>=26 and total>=119000, "Reed hot approach")
        first = min(t+i,b[8])
        require(first>=46 and first-t>=26, "Reed first high return")
        if first<48:
            hot.append((p,first,max(185,160+v-14*(first-t-24))))
        # If still in pure flight, the request is strictly after s.
        # No HOT wallbounce together with THIS new U. p=3 inherits
        # Diadem's sharper spent-spring estimate.
        rate = needle.height(max(178 if p==3 else 185,105+v))
        def length(gap):
            require(rate<=4001, "Reed pure interval")
            return next(j for j in range(64)
                        if min(10,j)*4001+max(0,j-10)*rate>=gap)
        require(16*5000<84000 and 120*needle.DT<2.001, "Reed fresh F0")
        up.append(t+1+min(drop+length(119000),12+length(84000)))
        # High before s. At least 9 down to <=2910, crossing update
        # ends no lower than 2906. From 2906 onward allow 10 per day.
        initial = (2911-y-1+4)//5
        require(initial>=1 and 2911-5==2906 and 2906-7*10>2826 and
                2906-11*10>2791, "Reed low after upper slat")
        high_day = t+initial+5
        require(high_day+9+8+17-t>=26, "Reed residual heat")
        loop.append((high_day+9+8+17,high_day+9+12+24))
    require(len(up)==27 and min(up)==48 and max(x[2] for x in hot)==220 and
            (12,47,220) in hot, "Reed retained heat")
    h1,h2 = map(min,zip(*loop,strict=True))
    h3 = min(early)+5+9+1
    require((h1,h2,h3)==(63,74,61),"Reed previous high shelf")
    return min(up),hot,[(h1,30),(h2,21),(h3,30)]


def components(cost,prior):
    require(set(cost)==needle.labels.keys()-ogee.VERTICAL,"Reed tariff domain")
    before = gamma()
    tail = [(dt,cost[k]) for k,dt in before]
    _,_,flat,flight = high()
    old = prior["ridgeEmpty"]
    require(old==prior["ridgeQ"]==89, "Reed legacy upper")
    turn = [(flat,cost["ridgeAge"]),(flat,cost["ridgeEmpty"]),(flight,old)]
    launches = [10+cost[k] for k in (*needle.hotN,"shadow") if k not in ogee.VERTICAL]
    fresh,_,loops = recross()
    warm = [
        (50,cost["ridgeFresh"]), # conserved
        (46,cost["ridgeEmpty"]), # spent, not pure, no residual speed >185
        (fresh,old),              # U/T, or a later hot arrival
        (46,cost["ridgeQ"]),      # early residual >185
        (50,min(cost["ridgeFresh"],old)),  # late low, split conserved/spent
    ]
    renewals = [a+b+47 for a,b in loops]
    cold = min(a+b for a,b in tail+turn)
    motor_fee = min(*launches,*renewals,*(a+b for a,b in warm))
    require((cold,motor_fee)==(145,137),"Reed joint price")
    return tail,turn,warm,(cold,motor_fee)


def aggregate(prefix,previous,cost,prior):
    require(previous["amount"]==358 and prefix["limits"]==[120,135,143] and
            prefix["prices"]==(305,331,337), "Reed predecessor")
    opening,hole,lift = prefix["limits"]
    cold,heated = components(cost,prior)[-1]
    window = min(opening+113+47,hole+cold,lift+heated)
    require(window==280 and window-1-47-opening==112 and
            window-1-47-hole==97 and window-1-47-lift==89,"Reed window")
    return min(window+80,*(v+47 for v in prefix["prices"][1:]))


def bill(prior,amount):
    require([prior[k] for k in ("first9","lastThree","lower","west","upper")]
            ==[1735,358,2698,2746,2887] and amount==360,"Reed ledger")
    east,west = diadem_clock.tails(amount)
    a,b = prior["first9"]+min(east), prior["first9"]+min(west)
    return dict(prior,lastThree=amount,lower=a,west=b,ms=17*a,westMs=17*b,
                gap=prior["upper"]-a)
