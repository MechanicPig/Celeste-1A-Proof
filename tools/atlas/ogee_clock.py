"""Small physical lemmas and min-plus accounting. See book/ogee.md."""
from struct import Struct

from . import diadem_clock, fret, needle
from .store import require


def last_jump():
    """A remote wall-bank would require a super at the instant of exit."""
    f = Struct("<f")
    def single(v):
        return f.unpack(f.pack(v))[0]
    life = single(0.1)
    n = 0
    while life > 0:
        life = single(life-float(needle.DT))
        n += 1
    require(n == 6 and (n-1)*needle.DT < single(.1), "Ogee grace clock")
    # Count from the HEAD of the last supported action. At most six
    # actions including the jump. If two or more, the penultimate one
    # is already F0, horizontal, or downward-to-flat. Allow four then.
    paid = [2992+5*max(0,i-2)+4*int(i>=2)+2 for i in range(1,n+1)]
    require(105*needle.DT < 2 and max(paid)==3018 and 3018<3019,
            "Ogee super at the rim")
    return n, max(paid)


def shaft():
    """The ascending V cannot re-catch an in-flight vertical dash."""
    h = needle.DX
    rises = [(2840+a,2840+b) for a,b in zip(h,h[1:]) if b>a]
    require(len(rises)==27 and all(1 <= b-a <= 4 for a,b in rises) and
            rises[0][0] == 2840 and rises[-1][1]==2904, "Ogee shaft schedule")
    require(4 <= 240*needle.DT < 5 and 2904 < 2917, "Ogee pure displacement")
    # All pre-steps that might end in a correction to x in 4101..4124.
    total = 0
    for x in range(4101-5,4124+5+1):
        for g in range(2840-6,2904+1):
            for height in (6,11):
                total += 1
                require(needle.atW(x,g,height) == (x<=4124), "Ogee pure strip")
    require(total==4828, "Ogee strip count")
    miss = min(a+4-b for a,b in rises)
    require(miss==0 and all(a+4 > b-1 for a,b in rises), "Ogee crossing")
    return len(rises), total, miss


def motor():
    first_v,first_h,*_ = diadem_clock.overlap()
    last = 110-21
    require((first_h,last)==(79,89) and 87-21 < first_v, "Ogee short clocks")
    # The first westward integer motion is *between* P79 and P80.
    players = last-first_h
    slots = players-1
    step = needle.DX
    best = max(step[i]-step[j] for i in range(len(step))
               for j in range(max(0,i-slots),i+1))
    high = 2826+1+players*5+best
    require((players,slots,best,high)==(10,9,29,2906) and high<2911, "Ogee return")
    return first_h,last,players,slots,high


def crossing():
    """Separate the charged origin from the spent one AT the 2797 step."""
    require(13*4001 < (2797-2744)*1000 and 160+18==178 and
            185-14 <= 178 and needle.height(178)==3000, "Ogee charged crossing")
    take = 2797000+needle.height(178)
    def reaches(p,j):
        credit = min(10,p)*3000+max(0,p-10)*2001
        return take+credit+int(j>0)+4001*j >= 2869000
    dates = []
    for j in range(11):
        p = next(i for i in range(42) if reaches(i,j))
        dates.append(p+j+int(j>0))
    require(dates == [30,30,29,28,27,26,25,24,23,22,21], "Ogee crossing prices")
    return dates


def fixed():
    charged = crossing()
    rows = []
    for k,j,old,_ in needle.coldClockN()["price"]:
        if k=="purse" or j:
            paid = charged[j]
            require(paid-old == int(j!=10), "Ogee early request")
        else:
            paid = old
        rows.append((k,paid))
    return rows

def excursion():
    """Improve the third and fifth/seventh renewals by different arguments."""
    prices = {k:fret.expense(k)+1 for k in needle.labels if k!="ridgeFresh"}
    old = diadem_clock.excursions(prices)
    require(old == [(50,36),(46,40),(45,41),(50,36),(57,30),(68,21),(57,30)],
            "Ogee return clocks")
    seq = [2916000]
    for _ in range(4):
        seq.append(needle.bonus(seq[-1])+5000)
    require(seq==[2916000,2921000,2926000,2932000,2938000] and
            seq[-1]<2944000, "Ogee four moves to upper slat")
    q = []
    changed = []
    for phase, receipt in zip(needle.timingsO()["clock"], needle.lowClockN()["sales"], strict=True):
        p,t,_,level,v,drop,*_ = phase
        require([p,t,drop]==receipt[:3] and receipt[8]>=46, "Ogee return phase")
        if receipt[6] > 45:
            q.append(receipt[6])
            continue
        gap = level-42-2791
        require(1<=drop<=2 and 8*drop<gap, "Ogee earliest drop")
        start = drop+1
        total = 0
        for i in range(start+1,85):
            rate = max(185,105+v,160+v-14*max(0,i-24))
            total += max(needle.height(rate), 4001 if i<=10 else 0)
            if total >= 119000:
                break
        require(i>=26 and total>=119000, "Ogee late crossing")
        q.append(t+i)
        changed.append((p,gap,start,t+i))
    require(changed==[(5,9,2,46),(11,17,3,46),(12,19,3,47)]
            and min(q)==46 and len(q)==27, "Ogee critical phases")
    return [old[0][0],old[1][0],46,old[3][0]], [(58,30),(68,21),(58,30)]


def components(cost):
    from .ogee import VERTICAL
    require(set(cost)==needle.labels.keys()-VERTICAL, "Ogee tariff domain")
    paid = [(a,cost[k]) for k,a in fixed()]
    upper = [(44+9+1,cost[k]) for k in ("ridgeAge","ridgeEmpty")]
    direct = [10+cost[k] for k in (*needle.hotN,"shadow") if k not in VERTICAL]
    early,loops = excursion()
    rates = ["ridgeFresh","ridgeEmpty","ridgeQ","ridgeFresh"]
    stairs = list(zip(early,[cost[k] for k in rates],strict=True))
    detours = [a+b+47 for a,b in loops]
    cold = min(a+b for a,b in paid+upper)
    car = min(*direct,*detours,*(a+b for a,b in stairs))
    require((cold,car)==(143,135), "Ogee two doors")
    return paid,upper,stairs,(cold,car)


def aggregate(prefix, old, cost):
    require(old["amount"]==357 and prefix["limits"]==[120,135,143] and
            prefix["prices"]==(305,331,337), "Ogee previous chambers")
    opening,hole,lift = prefix["limits"]
    frost,heated = components(cost)[-1]
    window = min(opening+111+47,hole+frost,lift+heated)
    require(window-1-47-opening<=110 and window-1-47-hole<=95 and window-1-47-lift<=87,
            "Ogee time window")
    return min(window+80, *(q+47 for q in prefix["prices"][1:]))


def bill(prior, amount):
    require([prior[k] for k in ("first9","lastThree","lower","west","upper")]
            ==[1735,357,2697,2745,2887], "Ogee ledger")
    east,west = diadem_clock.tails(amount)
    a,b = prior["first9"]+min(east), prior["first9"]+min(west)
    return dict(prior,lastThree=amount,lower=a,west=b,ms=17*a,westMs=17*b,gap=prior["upper"]-a)
