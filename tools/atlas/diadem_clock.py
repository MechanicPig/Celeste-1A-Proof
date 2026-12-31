"""Same-history clocks for the 47-update end class; see book/diadem.md."""
from struct import Struct

from . import fret, needle, tide
from .store import require


def overlap():
    """Bound the *first integral* westward step and the rest of V's travel."""
    lease = needle.spansO()
    require(lease == [6, 10, 15, 30, 18, 4] and fret.interference()[:2] == (77, 86),
            "Diadem old motor order")
    fp = Struct("<f")
    def single(x):
        return fp.unpack(fp.pack(x))[0]
    inc = single(2*float(needle.DT))
    t = 0
    for _ in range(29):
        t = single(t+inc)
    require(t < 1 <= single(t+inc), "Diadem outward ramp")
    initial = lease[0]+2          # empty yield, then first MoveTo
    return_one = initial+29+lease[3]+2
    # Even S0 detection for the horizontal car. No westward integer
    # displacement through return phase 10 (Fret.interference).
    start = return_one+10
    end = 108-21
    require((initial, return_one, start, end) == (8,69,79,87)
            and 85-21 < return_one, "Diadem ramp calendar")
    moves = end-start
    path = needle.DX
    best = max(path[i]-path[j] for i in range(len(path))
               for j in range(max(0,i-moves),i+1))
    high = 2826+1+(moves+1)*5+best
    require(best <= 29 and high < 2911, "Diadem interfering step")
    return return_one, start, end, best, high


def excursions(prices):
    """All 27 possible final positive supplies, without mixing phases."""
    prior = needle.lowClockN()
    pairs = needle.timingsO()
    require(len(pairs["early"]) == 352 and prior["highReset"] == 9 and
            prior["late"] == 30, "Diadem two supplies")
    require(8*4001+1000 < 34000, "Diadem high return too early")
    fresh = needle.labels["ridgeFresh"]["n"]+1
    require(fresh == 36 and 13*4001 < (2798-2744)*1000 and
            185-14 <= 178 and 105+29 <= 178, "Diadem spent spring")
    values = []
    for (p,t,d,y,v,drop,l,east), old in zip(pairs["clock"], prior["sales"], strict=True):
        require((p,t,drop) == tuple(old[:3]) and t == d+9 and v == min(130,needle.VX[p]),
                "Diadem phase")
        if p == 3:
            require((t,y,v,needle.DX[:4]) == (10,2841,29,[0,0,0,1]), "Diadem first rise")
        power = max(178 if p==3 else 185, 105+v)
        rate = needle.height(power)
        flight = min(drop+(119000-1)//rate+1, 12+(84000-1)//rate+1)
        base = t+min(l+drop,12+east)
        initial = (2911-y-1+4)//5
        values.append([
            (t+flight, fresh),
            (min(old[4],old[8]), prices["ridgeEmpty"]),
            (min(old[6],old[8]), prices["ridgeQ"]),
            (t+old[9]+34, fresh),
            (t+initial+4+12+17, prior["late"]),
            (t+initial+4+16+24, 21),
            (base+4+prior["highReset"]+1, prior["late"]),
        ])
    result = []
    require(len(values) == 27, "Diadem moving dates")
    for col in zip(*values, strict=True):
        a,b = zip(*col, strict=True)
        require(len(set(b)) == 1, "Diadem mixed renewal")
        result.append((min(a), b[0]))
    require(result == [(50,36),(46,40),(45,41),(50,36),(57,30),(68,21),(57,30)],
            "Diadem excursion fees")
    return result


def dates(prices):
    require(prices.keys() == needle.labels.keys()-{"ridgeFresh"} and
            all(prices[k] == fret.expense(k)+1 for k in prices), "Diadem deadline profiles")
    cold = [(t, prices[k]) for k,_,t,_ in needle.coldClockN()["price"]]
    earlier = [(44+9+1,prices[k]) for k in ("ridgeEmpty","ridgeAge")]
    motor = [10+prices[k] for k in (*needle.hotN,"shadow")]
    low = excursions(prices)
    require(len(cold) == 14 and set(motor) == {86}, "Diadem coverage")
    frost = min(a+b for a,b in cold+earlier)
    hot = min(min(motor), min(a+b for a,b in low))
    require((frost,hot) == (94,86), "Diadem fees")
    return cold, low, (frost,hot)


def bound(prefix, high, summit, windows):
    require(prefix["limits"] == [120,135,143] and prefix["prices"] == (305,331,337) and
            high["amount"] == 308 and high["windows"] == (93,85) and
            summit["due"] == 47 and min(summit["recovery"]) > 47,
            "Diadem previous split")
    first, k, a = prefix["limits"]
    frost, hot = windows
    bodies = min(first+109, k+frost, a+hot)
    require(bodies-1-first <= 108 and bodies-1-k <= 93 and bodies-1-a <= 85,
            "Diadem body window")
    # If end costs 47 the new cut prices apply. For >=48 retain the old
    # unconditional pair. Do not silently credit 309 to the first two rooms.
    short_end = min(bodies+2*40, *prefix["prices"][1:])+47
    slow_end = high["amount"]+48
    require((short_end, slow_end) == (356,356), "Diadem joint price")
    return min(short_end, slow_end)


def tails(amount):
    require(355 <= amount <= 380, "Diadem tail scope")
    _, east, west = tide.branches(132)
    for row in (east, west):
        for i in (0,3):
            row[i] += amount-355
    return east, west


def bill(prior, amount):
    require([prior[k] for k in ("first9","gate9","gate10","room11","lower","west","upper")]
            == [1735,212,212,181,2695,2743,2887], "Diadem prior ledger")
    e, w = [prior["first9"]+min(row) for row in tails(amount)]
    return dict(prior, lastThree=amount, lower=e, west=w, ms=17*e, westMs=17*w,
                gap=prior["upper"]-e)

def socket():
    """Backward invariant for hopWaitX. There is no reset at this inlet."""
    # A live hop moving AGAINST its sign cannot carry a pre-existing
    # opposing main speed. Allow four whole pixels then five more for
    # a vertical correction. With the sign, the adjacent tile blocks.
    require(170*needle.DT+1 < 4 and 4+5 == 9, "Diadem reverse step")
    options = []
    checks = 0
    for x in range(3905-9,3908+9+1):
        for g in range(3006-12,3021+1):
            for height in (6,11):
                for side in (-1,1):
                    checks += 1
                    if not needle.atW(x,g,height) or needle.atW(x+side,g,height):
                        continue
                    require(x == 3908 and side == 1 and 3006 <= g <= 3021,
                            "Diadem spare side contact")
                    # The top probe (second point of SlipCheck(0)).
                    require(needle.atlas()[(x+4)//8,(-g-height)//8],
                            "Diadem possible climb-hop")
                    options.append((x,g,height,side))
    require(checks == 2464 and len(options) == 27, "Diadem hop coverage")
    return checks, len(options)
