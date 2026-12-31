"""First ordinary up-transition from 12a. See book/lancet.md for the local lemmas."""
from . import diadem_clock as previous, fret, needle
from .store import require


def socket():
    # Last waiting-hop step, allowing one old movement nudge, three
    # columns of opposing motion, and five overhead corrections.
    require(previous.socket() == (2464,27) and 170*needle.DT < 3, "Lancet movement")
    visit = 0
    for g in range(2980-3,2992):
        for x in range(3892-5,3908+5+1):
            visit += 1
            require(not needle.atW(x,g,6), "Lancet low horizontal arrival")
    # A +1 board drift from g=2991 can only arise at the east board.
    require(not needle.atW(3944,2992,6) and 3944 < 4077 and 3913 < 3944,
            "Lancet high board")
    # No standing side contact at the upper floor can be freed by ducking.
    for x in range(3812,4150):
        for d in (-1,1):
            require(not needle.atW(x,2992,11) or needle.atW(x+d,2992,11) or
                    not needle.atW(x+d,2992,6), "Lancet ground duck")
    sides = {-1:0,1:0}
    tests = 0
    grid = needle.atlas()
    for x in range(3892-9,3908+9+1):
        for g in range(2992-12,3022):
            for h in (6,11):
                for d in (-1,1):
                    tests += 1
                    if not needle.atW(x,g,h) or needle.atW(x+d,g,h):
                        continue
                    require(x == (3892 if d<0 else 3908) and 2992 <= g and
                            grid[(x+4 if d>0 else x-5)//8,(-g-h)//8],
                            "Lancet open rim")
                    sides[d] += 1
    out = (visit, tests, sides[-1], sides[1])
    require(out == (405,5880,60,27), "Lancet upper contact count")
    return out


def motor():
    one,first,*_ = previous.overlap()
    last = 109-21
    require((first,last)==(79,88) and 86-21 < one, "Lancet motor dates")
    m = last-first
    path = needle.DX
    top = max(path[i]-path[j] for i in range(len(path)) for j in range(max(0,i-m),i+1))
    high = 2826+1+(m+1)*5+top
    require((top,high)==(29,2906) and high < 2911, "Lancet late interference")
    return first,last,top,high


def fees(calendar, e):
    """e==47 needs no affordable U at X<3897, e==48 uses X<3898 earlier."""
    require(e in (47,48) and calendar.keys() == needle.labels.keys(), "Lancet tariff")
    shift = 48-e
    # Effective price: rejected horizon + 1. The hot and general
    # ridge profiles extend by two from Fret; ridgeFresh by one.
    baseline = {k:fret.expense(k)+1 for k in calendar if k!="ridgeFresh"}
    cold, low, _ = previous.dates(baseline)
    late = {k:baseline[k]+1 for k in baseline}
    late["ridgeFresh"] = needle.labels["ridgeFresh"]["n"]+2
    require(all(calendar[k]+1 == late[k] for k in late), "Lancet common horizon")
    cold = [(a,b+shift) for a,b in cold]
    # Only the first four use a renewed ridge price; the other three
    # retain ALL old payments (>=87). No extra tick on a detour by fiat.
    low = [(a,b+(shift if i<4 else 0)) for i,(a,b) in enumerate(low)]
    high = [44+9+1+calendar[k]+shift for k in ("ridgeAge","ridgeEmpty")]
    motor_fee = min(10+calendar[k]+shift for k in (*needle.hotN,"shadow"))
    frost = min(*high,*(a+b for a,b in cold))
    heat = min(motor_fee,*(a+b for a,b in low))
    require((frost,heat)==(94+shift,86+shift), "Lancet mixed dates")
    return frost, heat


def aggregate(prefix, old, arrival, days):
    require(old["amount"] == 308 and arrival["amount"] == 356 and
            prefix["limits"] == [120,135,143] and prefix["prices"] == (305,331,337),
            "Lancet previous chambers")
    bounds = [old["amount"]+49]
    for e in (47,48):
        dry,hot = fees(days,e)
        opening,gate,car = prefix["limits"]
        narrow = min(opening+110,gate+dry,car+hot)
        require(narrow-1-opening <= 109 and narrow-1-gate <= 94 and narrow-1-car <= 86,
                "Lancet small window")
        bounds.append(min(narrow+80,*prefix["prices"][1:])+e)
    require(bounds == [357,357,357], "Lancet price alternatives")
    return min(bounds)


def bill(prior, amount):
    require([prior[k]for k in ("first9","lastThree","lower","west","upper")]
            == [1735,356,2696,2744,2887], "Lancet ledger")
    east,west = previous.tails(amount)
    a,b = prior["first9"]+min(east),prior["first9"]+min(west)
    return dict(prior,lastThree=amount,lower=a,west=b,ms=17*a,westMs=17*b,gap=prior["upper"]-a)
