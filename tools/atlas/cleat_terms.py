"""Universal geometric and timing separators for the Cleat join."""
from fractions import Fraction as F

from . import jib_terms
from .jib_terms import DT
from .store import require


def geometry(data):
    """Exhaust the bounding strips, not just labels chosen by the reverse pass."""
    words = iter(data.decode("ascii").split())
    visited = 0
    for _ in range(16):
        require(next(words) == "0", "unexpected spikes")
        lines = [next(words) for _ in range(33)]
        require(all(len(t) == 46 and set(t) <= {"0", "1"} for t in lines), "grid")
        # The player's box spans [x-4,x+4) * [f-h,f).
        def free(x, f, h):
            return all(lines[j][k] == "0" for j in range((f+24-h)//8, (f+23)//8+1)
                       for k in range((x+20)//8, (x+27)//8+1))
        for h in (6, 11):
            for f in range(49, 65):
                for x in range(125, 144):
                    require(free(x, f, h) == (x <= 140), "temporary wall")
                    visited += 1
            for f in range(28, 49):
                for x in range(125, 180):
                    require(free(x, f, h), "air above shelf")
                    visited += 1
            for x in range(141, 177):
                require(not free(x, 49, h), "missing floor")
                visited += 1
    require(next(words, None) is None, "trailing entries")
    return visited


def narrow(pages):
    """Only signatures that occur in every layer of every fast history matter."""
    units = 6
    count = 0
    for t in range(54, 79):
        require(pages[t], "empty slice")
        for a in pages[t]:
            count += 1
            x, f, q = a[:3]
            require(q == (0 if t <= 75 else t-74), "movement or multiplier")
            require(a[21] == a[24] == 0 and max(a[4:6]) <= 300*units, "unexpected lease")
            if t <= 64:
                require(a[15] == a[16] == a[22] == 0 and a[9] == 0,
                        "old coyote, attack, dash or west deposit")
            if t == 54:
                require(max(a[4], a[8]) <= 130*units, "initial claim too large")
            if t <= 61:
                require(131 <= x <= 140 and 49 <= f <= 63, "before clearance")
            if t == 62:
                require(139 <= x <= 140 and 48 <= f <= 49, "step edge")
            if t == 63:
                require(139 <= x <= 143 and 47 <= f <= 48, "over step")
            if t == 64:
                require(142 <= x <= 146 and 47 <= f <= 48 and a[6] < 31*60 and
                        a[17:20] == (0, 0, 0), "last support")
            if 65 <= t <= 75:
                require(144 <= x <= 176 and 28 <= f <= 48 and
                        a[16] == a[8] == a[9] == 0 and a[6] <= 6300, "runway")
            if t == 67:
                require(a[6:8] == (6300, -6300), "renewed jump")
            if t == 75:
                require(x >= 175, "shaft approach")
            if t == 76:
                require(175 <= x <= 176 and 28 <= f <= 30, "dash request")
            if t in (77, 78):
                require(a[6:8] == (14400, -14400), "vertical cast")
            if t == 78:
                require((x, f) == (180, 21), "second rise")
    return count


def times():
    """A final airborne grip may be held, but not both held and renewed on 64."""
    eps = F(1, 10000)
    # A jump later than 65 has at most ten ordinary upward steps, two
    # updash moves, and the two endpoint fractions. A collision can
    # replace only part of the requested movement, not lengthen it.
    climb = (10*105 + 2*240)*DT + 12*eps + 1
    require(climb < F(26502, 1000) < 27, "late takeoff")
    require(6*F(1500005, 100000) < 105, "late wall tap")
    require(4*(DT - eps) > F(6, 100) + eps, "fifth retention check")
    require(130*DT - eps > 2 and 137+3 <= 140, "paid wall grip")
    # East released speed <=130; allow one full jump (+41), drag at
    # least 4 beyond 90. Extra slack covers all f32 speed roundings.
    require(400*F(649, 1000)*DT-eps > 4 and 171-4*10 > 90, "drag margin")
    sums = 2*130 + sum(171-4*j for j in range(11))
    reach = sums*DT + 13*eps + 1
    require(reach < 34 < 175-140, "insufficient runway")
    return climb, reach


def shaft():
    jib_terms.shaft()
    # Prepay follow only once. A rise of seven integer rows cannot
    # come entirely from the player's own vertical displacement.
    require(max(512+1+8, 513+1+7) == 521, "height at entry")
    require(521000 + 8*3201 < 547000 and
            547000-4*4001-4*3201 > 482000+9*4001, "missing fifth step")
    # D at >342 needs four free predecessors at >301, forcing a fifth.
    require(342-41 == 301 and 301*DT - F(1, 10000) > 5, "east width")
    require(932-5+5 <= 932 and 932-2*5 < 932-6, "wall lookahead")
    require(5*(301*DT - F(1, 10000)) > 25, "fifth move")
    require(3*37+7+8-2 == 124 and 7*13 < 160-5, "revisit")
    require(123-40-26 == 57 and 57 < 68 and 83 < 16+68, "repeat visit")
