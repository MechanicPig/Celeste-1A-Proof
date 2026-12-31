"""Numerical separators on universal, post-audit observations in 3b.

All speeds here use pixels/s, except when explicitly reading one-sided
stage bounds (x6 horizontal, x60 vertical). Y is positive down.
"""
from fractions import Fraction as F
import struct

from .store import require, raw
from . import sill

DT = F(4473933, 1 << 28)


def rectangles(cells):
    """The core strips must work for every possible subset of crumble platforms."""
    words = iter(cells.decode("ascii").split())
    panels = []
    for _ in range(16):
        require(next(words) == "0", "unexpected spike")
        walls = [next(words) for _ in range(33)]
        require(all(len(l) == 46 and set(l) <= {"0", "1"} for l in walls), "Jib grid")
        panels.append(walls)
    require(next(words, None) is None, "trailing grid")
    # Only rows intersecting y=30..175, columns intersecting x=32..174.
    for walls in panels[1:]:
        require([l[7:25] for l in walls[6:25]] ==
                [l[7:25] for l in panels[0][6:25]], "non-static strip")

    def free(x, f, height):
        return all(panels[0][j][i] == "0"
                   for j in range((f-height+24)//8, (f+23)//8+1)
                   for i in range((x+20)//8, (x+27)//8+1))

    count = 0
    for h in (6, 11):
        for x0, x1, lo, hi in ((36, 60, 168, 175), (36, 108, 149, 168),
                               (104, 117, 149, 152), (118, 140, 48, 74),
                               (135, 170, 42, 48)):
            for x in range(x0, x1+1):
                for y in range(lo, hi+1):
                    require(free(x, y, h), "obstructed flight")
                    count += 1
        for x in range(109, 113):
            require(not free(x, 153, h), "missing intermediate step")
        require(free(106, 152, h) and not free(109, 153, h), "corner example")
    return count


def cm(rows):
    """The step at P14 is too low to jump from: in-game feet have cleared it."""
    down = [-6300, -5399] + [-6300]*7 + [-5399, -4498, -3597, -2696, -1795]
    # Columns: 0 x, 1 f, 2 mode/age, 3 auxiliary; 4..9 speeds;
    # 10..13 fractions; 14..25 cooldown, grace, attacks, holds, etc.
    for i, ceiling in enumerate(down, 1):
        require(rows[i], "no vertical evidence")
        for q in rows[i]:
            x, y, mode = q[:3]
            require(mode == 0 and 36 <= x <= (60 if i <= 3 else 106)
                    and q[7] <= ceiling and q[6] <= 6300 and
                    153 <= y <= 173, "wrong ascent profile")
            if i <= 3:
                require(y == [173, 170, 168][i-1], "plate overlap")
            if i == 2:
                require(q[6] <= 5401 and q[17] == q[18] == q[19] == 0, "old boost")
            if i == 14:
                require(y == 153, "foot required")
    # One product + one speed update. Both rounding errors are bounded
    # by half an ulp at magnitudes 16 and 128, respectively.
    slow = F(1500005, 100000)
    require(900*DT + F(1, 1<<20) + F(1, 1<<17) < slow, "gravity reserve")
    err = F(1, 1000000)
    require(3*F(1, 1<<22) < err, "move rounding")
    # At most one imperfect step at P2 and a five-step tail P10..14.
    norm = (14*105 + 3*40 - (1+sum(range(1, 6))) * slow)
    gain = norm*DT - 17*err
    require(gain > F(22500013, 1000000), "lost the strict half-pixel margin")
    return gain


def trajectory():
    """Illustration only. cm() uses a rational bound rather than this path."""
    def f(x):
        return struct.unpack("<f", struct.pack("<f", float(x)))[0]
    y, r, v = 175, 0., -105.
    def move(y, r, speed):
        value = f(r + f(speed*float(DT)))
        k = round(value)
        return y+k, f(value-k)
    for i in range(1, 15):
        if i <= 3:
            y, r = move(y, r, -40)
        v = -105. if i != 2 and i <= 9 else f(v + f(900*float(DT)))
        y, r = move(y, r, v)
    return y, r


def reserve(rows):
    """Test every label, including each variant of each cell. No sample is selected."""
    for i in range(17, 68):
        require(rows[i], "absent stamina evidence")
        for q in rows[i]:
            x, y, mode, _ = q[:4]
            if i == 17:
                require(109 <= x <= 112 and y == 152 and q[15] == 0 and
                        q[16:21] == (0, 0, 0, 0, 0) and q[24] == 0 and
                        (mode == 0 and q[6] <= 458 or mode == 27 and q[6] == 0),
                        "stamina at step")
            if i == 18:
                require(mode == 0 and q[6:8] == (6300, -6300), "missing takeoff")
            if 18 <= i <= 47:
                require(q[20] == 0 and (mode == 0 or 2 <= mode <= 12), "unexpected credit")
            if i == 36:
                require(3 <= mode <= 12, "missing updash")
            if i == 47:
                require(q[4] <= -624 and q[8:10] == (0, 0) and q[15] == q[21] == 0,
                        "starting momentum")
            if i >= 47:
                require(mode == 0 and q[21] == q[22] == q[24] == 0, "unexpected resource")
            if 47 <= i <= 61:
                require(123 <= x <= 140 and 48 <= y <= 73, "outside one-sided corridor")
            if i >= 59:
                require(q[6] < 6300, "another jump")
            if i == 61:
                require((x, y) == (140, 48), "last lip")
            if i >= 61:
                require(140 <= x <= 161 and 47 <= y <= 48 and q[5] <= 1200 and q[9] == 0,
                        "outside air gap")
            if i == 67:
                require(x >= 160, "short air gap")
    require(F(110) == 4*F(55, 2) and 650*DT + F(1, 1000) < 11, "stamina units")
    speed = -104 + 11*11 + 40*4
    require(speed == 177 and DT*speed + F(1, 10000) < 3, "distance per step")
    reach = 1+6*(speed*DT + F(1, 10000))
    require(reach < 19, "air gap")
    return reach


def shaft():
    """Thousandths for H, pixels/sec for speed."""
    sill.margins()
    # At P15: either a board was still accessible in the last four,
    # or only ordinary main rises remained.
    require(11*4+4*5 < 175-106 and 4*12 < 160-106 and 16+8+29+31 > 83,
            "possible return")
    require(56+1 < 68, "reconstruction")
    tail = 4*3201
    require(522000 + tail + 3*4001 < 547000, "four free moves")
    require(547000 - tail - 4*4001 > 482000 + 9*4001, "lift not excluded")
    require(547000 - tail - 4001 > 482000 + 12*4001, "old release")
    delta = F(1, 10000)
    steps = [int((440-i*41)*DT-delta) for i in range(1, 5)]
    require(steps == [6, 5, 5, 4], "occupied widths")
    require(932-steps[0] <= 926 and 926-steps[1] < 932-6 and
            908+steps[2]+steps[3] > 908+5, "impulse positions")
    distance = (3*399+358)*DT - 4*delta
    require(distance > 25, "insufficient width")
    return distance
