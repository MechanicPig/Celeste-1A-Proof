"""Time-limited sign guard for primary Actor.MoveH only. See book/range.md."""
from collections import Counter
from fractions import Fraction as Q
from math import ceil

from . import horizon, requests
from .chain import certificate, doc
from .horizon import LIMIT
from .store import require
from .timebase import DT

THRESHOLD = 340000
LAST = (1 << 31)-1


def allowance(x, add):
    return x + (x+99999)//100000 + add


def pay(x):
    return (1201*x + 999)//1000


def room(x):
    return int(LAST-256-DT*x)


def prepaid(seed, extras):
    """Every prefix: cooldown lanes vs. conditioning on final request."""
    v = [seed]+[0]*11
    top = [seed]
    for day, additive in enumerate(extras,1):
        block = max(0, day-12)
        a = top[block]
        for delta in extras[block:day]:
            a = allowance(a,delta)
        top.append(max(pay(a),allowance(top[-1],additive)))
        nxt = [0]*12
        for c, x in enumerate(v):
            if x:
                slot = max(0,c-1)
                value = allowance(x,additive)
                nxt[slot] = max(nxt[slot],value)
                if c == 0:
                    nxt[11] = pay(value)
        require(max(nxt)==top[-1] > top[-2], "prepaid envelope")
        v = nxt
    return top


def worst(seed, n, cold=0, *, warm=360):
    require(n>=0 and cold>=0, "negative horizon")
    return prepaid(seed,[52]*min(n,cold)+[warm]*max(n-cold,0))[-1]


def crossing(seed, extras):
    v = prepaid(seed,extras)
    bound = next(i for i,p in enumerate(v) if p>THRESHOLD)
    return [bound-1, v[bound-1], v[bound]]


def final_bill(t, count):
    """Upper bound at the last request dates, and independent affine bound.

    d=P-1 and d=P can both occur on the final day. This is *not* a
    twelve-day separation assumption on landings. All arithmetic exact.
    """
    dates = [t-12*max(count-j-1,0) for j in range(1,count+1)]
    require(dates and dates[0]>0, "invalid bill")
    dues = Counter(dates)
    x = a = THRESHOLD
    den = 1
    for day in range(1,t+1):
        x = allowance(x,360)
        # <= 1.00001*x + 361, maintaining a/den without loss.
        a, den = a*100001 + den*36100000, den*100000
        for _ in range(dues[day]):
            x = pay(x)
            a, den = a*1201 + den*1000, den*1000
    y = (a+den-1)//den
    require(x<=y, "rational upper bound")
    return [t,count,dates[0],x,y,room(y)]


def shaft(steps, fresh, *, sealed=True):
    """U=old bank; H=new bank against a sealed wall; D=pending direction."""
    states = {"U4","D","X"}
    table = [sorted(states)]
    for _ in range(steps):
        z = set()
        for s in states:
            if s[0] in "UH" and s[1] != "1":
                z.add(s[0]+str(int(s[1])-1))
            if s[0]!="H" or not sealed:
                z.add("H4")
                if fresh and s!="D":
                    z.add("D")
        states = z
        table.append(sorted(z))
    return table


def reset_guards():
    saved = certificate("sieve")["depth"]
    for i, (width, d) in enumerate(((16,9),(24,8))):
        tab = shaft(d,i==0)
        seq = prepaid(2000,[400]*d)
        require(saved[i] == dict(depth=d,frontier=tab,fresh=seq) and seq[-1]<7000
                and 73*(width+1)<2000 and tab[d-1]==["H1"] and not tab[d]
                and shaft(d,i==0,sealed=False)[d], "origin not cleared")
    return saved[0]["frontier"]


def wick(cap):
    # Last run of E>THRESHOLD before first 5 (or up to five reads into it).
    first, small, large = crossing(900, [360]*200)
    require((first,small,large)==(170,335828,341469), "first warm hit")
    v = [THRESHOLD]
    for _ in range(cap-first):
        v.append(allowance(v[-1],360))
    rows = []
    for doors in range(cap//37+1):
        t = cap-first-doors*37
        if t<=0:
            break
        geo = 3+2+2*doors+1+doors//2
        cooling = 1+(t+11)//12
        p = min(geo,cooling)
        cost = v[t]
        for _ in range(p):
            cost = pay(cost)
        rows.append([doors,t,geo,cooling,p,v[t],cost,room(cost)])
    bound = max(rows,key=lambda r:r[6])
    require(min(r[-1] for r in rows)>0 and room(pay(bound[6])) < 0,"Wick edge")
    return dict(earliest=first+1,ledger=rows,max=bound)


def surge(cap, m):
    trace = {"Z":prepaid(1500,[52]*272), "H":prepaid(1500,[325]*42+[125]*154),
             "F":prepaid(1500,[360]*170)}
    data = certificate("surge")
    require(trace==data["clock"]
            and all(v[-2]<=THRESHOLD<v[-1] for v in trace.values()), "three early clocks")
    paid = [len(v)-2 for v in trace.values()]
    t = max(cap-paid[i]-i*40 for i in range(3))
    gold = max(cap+20-paid[0],cap+20-3*40-paid[2])
    price = requests.surge(m)
    require(t==1057 and gold<=t<price, "5 purchase limit")
    days = t-40
    amount = THRESHOLD+370*days
    require(allowance(amount,360)-amount<=370,"growth through short range")
    for _ in range(66):
        amount = pay(amount)
    require({"worst":amount,"spare":room(amount),"extra":pay(amount)}==data["guard"]["guard"]
            and room(amount)>0 > room(pay(amount)), "5 numeric guard")
    return price


def change_origin(six,k,hold,tail):
    cf = certificate("flintlock")
    after = LIMIT-six-tail-200+5
    a = 8  # looser integer bound on the drop per read, including snaps
    drop = ceil(Q(1119-1058,a))
    rise = ceil(Q(1091-1058,5))
    tab = reset_guards()
    floor = drop-1+rise+len(tab)-1
    cal = [1095]
    for _ in range(8):
        h = cal[-1]
        cal.append((max(h,1136) if h>=1130 else h)+5+(h>=1117))
    require((9000-52)*DT-2>128 and 170*DT<3 and 240*DT<Q(4001,1000)
            and 1095+4*3+11<=1120 and cal[-1]<1144, "narrowing")
    change = k+floor-2
    paid = certificate("tunnel6a")["cuts"]["arrival"]
    seed = prepaid(11000,[52]*9)
    require(pay(9000)<11000 and seed[-1]<14000 and worst(900,23,23)<9000,
            "cold restart")
    c = dict(hold=hold,left=LIMIT-six-tail-hold,preCold=7000,atK=k,atSixB=k+paid+40,
             post=after, calendar=cal, reads=[drop,rise], rawFloor=k+floor,
             floor=change, firstCold=k+paid-change, cap=after-change, inFund=pay(9000),
             shadow=seed, discharge=tab)
    require(c=={u:v for u,v in cf["start"].items() if u!="cells"}
            and (floor,c["firstCold"],c["cap"])==(23,80,1298)
            and room(worst(7000,c["atSixB"]+20))>0,"Z pivot")
    return c


def high_limits(c, seven):
    clock = []
    for tag,seed,cold in [("6",7000,300),("full",7000,0),("gold",900,300),
                          ("gold H",900,0),("funnel",14000,300),("east",14000,80)]:
        clock.append([tag, seed, cold, *crossing(seed, [52]*cold+[360]*(300-cold))])
    require([r[3] for r in clock] == [223,156,279,170,192,174], "crossing times")
    age = max(c["left"]-min(223,156+37),c["left"]+20-min(279,170+111))-40
    k = c["cap"]
    special = max(t for w,_,_,t in seven if {"s1","6zb"}.intersection(w.split()))
    rest = max(t for *_,t in seven)
    more = []
    for title,h,n,w in [("long",8,k-8*37,360),("gold",10,k+20-10*37,360),
                        ("Theo or Heart",7,special,360), ("other 7",7,rest,300)]:
        peak = worst(14000,n,c["firstCold"],warm=w)
        require(room(peak)>0, "long-word bound")
        more.append([title,h,n,w,peak,room(peak)])
    bills = [final_bill(1100,68),final_bill(925,69)]
    edge = final_bill(1100,69)
    ref = certificate("flintlock")["arithmetic"]
    require(age<=1100 and min(b[-1] for b in bills)>0 and room(edge[3])<0
            and dict(cross=clock,preLimit=age,extra=more,bands=bills,edge=edge)
            == {u:v for u,v in ref.items() if u!="thermal"}, "Flint allowances")
    return age


def late(cuts, fees):
    data = certificate("torch")["ledger"]["cuts"]
    all_rows = {}
    for tag,p,seed,cam,tail,extra,b in horizon.post_windows(cuts,fees):
        n = LIMIT-p-cam-tail+extra
        v = worst(seed,n,warm=b)
        require(room(v)>0, "late allowance "+tag)
        all_rows[tag] = [p,seed,cam,tail,extra,n,v,room(v)]
    tick = cuts["9"]-738+20+8
    require(all_rows==data["post"] and worst(7000,tick)==data["safePurchase"]
            and room(data["safePurchase"])>0, "no circular prefix price")
    return min(row[-1] for row in all_rows.values())


def purchases(west, selected, m):
    c = certificate("flintlock")
    a = requests.before(west,m)
    b = requests.beyond(selected,m)
    bill = c["capacity"]
    prices = [v for v,k in a["byVisits"]]
    require(a==bill["early"] and prices==bill["reference"]==c["pre"]
            and b==bill["late"] and bill["deadline"]==LIMIT, "request labels")
    interval = min(min(v)-d for w,_,_,d,v in b["rows"])
    require(all(d-174 <= (925 if need==69 else 1100)
                for _,_,need,d,_ in b["rows"]), "tail length")
    gaps = [min(min(prices),a["long"])-c["start"]["left"],interval]
    cash, loss = requests.ghost(west,m)
    require(gaps==c["clearance"]==[15,10] and loss==bill["controls"]["claimed"]==1311
            and cash==bill["controls"]["payments"], "counterfactual")
    return gaps


def archived(m):
    tail, six_nine, five_six, fork = horizon.reserve()
    five, six, k, cuts = horizon.prefix_prices()
    west, selected, seven, fees = horizon.itineraries()
    opening = wick(LIMIT+25-tail-six_nine-five_six)
    require(opening == certificate("wick")["bounds"]["begin"], "first five")
    price = surge(LIMIT-five-tail-six_nine,m)
    c = change_origin(six,k,fork,tail)
    age = high_limits(c,seven)
    gaps = purchases(west,selected,m)
    return dict(opening=len(opening["ledger"]), early=price, visits=len(selected), age=age,
                gaps=gaps, post=late(cuts,fees))


def check():
    from . import shadow
    return {"original":archived(requests.tables()), "shorter":shadow.check()}


if __name__ == "__main__":
    print(check())
