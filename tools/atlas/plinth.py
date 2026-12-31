"""Roll the invoice back to the last downward crossing itself."""
from __future__ import annotations

from . import weir
from .store import require, raw


def witness(y, by, speed):
    require(117<=y<=119 and 0<=by<=3600 and 10182<=speed<=10183, "Weir S domain")
    n = 3600*y + by + speed + 1
    require(n<3600*122, "Weir position")
    bound = n-3600*121
    return bound, bound<=2


def check():
    # A countermodel to a specific logical implication. No reachability claim.
    bad,ok = witness(119,568,10183)
    require(not ok and bad==3552 and 3600-bad==48, "Weir credit gap")
    from .network import networks
    jobs = networks()["strake6a"]["jobs"]
    limited = []
    for k in ("panel6b","bar","dive","north","k7","union90","year"):
        text = raw(jobs[k]["programs"]["source"]["kernel"]).decode("ascii")
        if "if(y==129)a.by=2;" in text:
            limited.append(k)
    require(limited==["dive","north","k7","union90"], "strake cut conditions")
    require(weir.DATES=={"A":122,"W":126}, "Casement deadlines")
    return bad,limited


def bill(starts, front, middle, after, upper):
    require(starts==(160,156) and front==638 and middle==777 and
            after==(965,1013) and upper==2887, "Plinth terms")
    a,w = starts
    prices = [a+122+40,w+126+40,min(starts)+170]
    require(prices==[322,322,326], "unshifted prices")
    k = front+min(prices)
    first9 = k+middle
    lower,west = [first9+m for m in after]
    return dict(first5=front,firstK=k,first9=first9,lower=lower,west=west,
                ms=lower*17,westMs=west*17,gap=upper-lower,upper=upper)
