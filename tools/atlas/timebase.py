"""Exact dyadic reconstruction of the shared game/camera/cassette clocks.

The sequencing premises (which updates run) remain explicit in book/time.md.
Only normal values and zero are needed. No host libm or double division is
used for the single-precision arithmetic.
"""
from fractions import Fraction as Q

from .chain import certificate, doc
from .store import require


def binary32(t):
    """Nearest, ties to even, in the normal binary32 range of these clocks."""
    x = abs(Q(t))
    if not x:
        return Q(0)
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Q(2)**exponent:
        exponent -= 1
    require(-126 <= exponent < 127, "outside proved numeric range")
    unit = Q(2)**(exponent - 23)
    a, b = divmod(x, unit)
    if 2*b > unit or (2*b == unit and a % 2):
        a += 1
    return (-a if t < 0 else a)*unit


DT = binary32(Q(166667, 10000000))
HALF = Q(1, 2)
CAMERA = binary32(Q(65, 100))


def count(duration, *, down=False, divide=False, dt=DT):
    """Count updates through the first failed strict comparison."""
    d = binary32(duration)
    require(0 < dt <= 1 and d > 0, "nonpositive timer")
    step = binary32(dt/d) if divide else dt
    stop = Q(1) if divide else d
    x = stop if down else Q(0)
    out = [x]
    for _ in range(128):
        x = binary32(x - step if down else x + step)
        out.append(x)
        if (x <= 0 if down else x >= stop):
            return out
    raise ValueError("clock not in the proof window")


def camera(dt=DT):
    require(dt == Q(4473933, 1 << 28), "wrong runtime step")
    # Classic TimeSpan.FromSeconds rounds milliseconds, not frame counts.
    ms = (1000*dt + HALF) // 1
    ticks = ms*10000
    record = doc("data/native-summary.json")
    require(ms == 17 and record["native_ticks_100ns"] == ticks*record["paid_game_ticks"],
            "native tick conversion")
    path = count(CAMERA, divide=True, dt=dt)
    require(len(path) == 40 and path[-2] < 1 <= path[-1], "camera stop")
    # The actual Approach caps the last value at 1; there is also an
    # initial yield before the first addition. The trigger is not this yield.
    cap = certificate("isthmus")["clock"]
    long = len(path)
    require(cap["charges"] == cap["cameraIncrements"]+1 == long
            and Q(cap["penultimate"]) == path[-2], "camera history")
    short = certificate("returngate")["clock"]
    require(Q(short["dt"]) == dt and Q(short["after38"]) == path[-2]
            and short["cameraCalls"] == long, "independent camera table")
    waits = [len(count(d, down=True))-1 for d in (Q(1,10), Q(16,100), Q(1,5),
                                                HALF, Q(3,5))]
    require(waits == [6,10,12,30,36] and waits[:4] == certificate("ridge")["clock"]["waits"]
            and waits[::2][:2] == short["counts"], "waits")
    # For deliberately weakened edges do not charge entry/exit boundaries.
    weak = (long-1)-2
    # ScreenWipe uses increasing Percent; IntroRespawn's Tween uses
    # decreasing TimeLeft. Equal answers for .5 are not equal algorithms.
    wipe = len(count(HALF, divide=True, dt=dt))-1
    require(wipe == 30, "screen wipe")
    reload = wipe-2
    return dict(ticks=ticks, camera=long, broad=weak, mask=reload,
                rebuild=reload-2, retry=wipe+waits[-1]-1)


def cassette(dt=DT):
    # (threshold or duration, divide to normalize, decreasing, test after update)
    phases = [(Q(3,2), False,False,False), (Q(1,4), False,True,False),
              (Q(2,5), True,False,False), (HALF, True,False,True),
              (Q(3,2), False,True,False), (HALF, True,True,True),
              (Q(1,4), True,False,False)]
    # A separate coarser proof uses rational increments rounded outwards.
    bounds = [16668,16668,41668,33335,16668,33335,66668]
    trace, counts = [], []
    for (d, divided, down, pre), u in zip(phases, bounds, strict=True):
        path = count(d, down=down, divide=divided, dt=dt)
        n = len(path)-1
        trace.append([n-int(pre), [float(v).hex() for v in path[-2:]]])
        counts.append(n)
        increment = dt/binary32(d) if divided else dt
        end = 1 if divided else binary32(d)
        require(all(abs(x)<2 for x in path) and
                increment + Q(2, 1 << 24) < Q(u, 1000000), "clock rounding envelope")
        require((n-1)*u < end*1000000, "interval does not rule out an earlier threshold")
    old = certificate("knot9")["timing"]
    active = [row[0] for row in trace]
    require(trace == old["trace"] and counts == certificate("delta12")["tape"]["waits"]
            and bounds == old["intervals"] and active == old["updates"], "cassette loop endpoints")
    refund = 2*len(phases)
    floor = sum(active)-refund
    require(old["bill"] == floor == 278 and refund == old["discount"], "wait discount")
    return active, floor


def examples(c):
    # Controls on the published numerical splits, not raw replay certification.
    survey = certificate("isthmus")["films"]
    prices, n, late = [], 0, []
    for movie in survey["examples"]:
        clock = 0
        unpaid = 0
        for room, total, live, transit, balance in movie["doors"]:
            require(live <= total and live > 0 and not (total-live) % 3 and
                    transit == c["camera"] and clock+live+transit == balance, "sample split")
            clock = balance
            unpaid += total-live
            n += 1
        require(room == "end" and clock+movie["end"] == movie["bill"], "sample end")
        late.append(movie["unpaid"]-unpaid)
        prices.append(movie["bill"])
    require(n == survey["transfers"] == 59 and prices == [2887,2895,3278]
            and late == [9,9,9], "clock controls")
    return n


def check():
    c = camera()
    active, h = cassette()
    return dict(**c, flight=h, parts=active, sample=examples(c))


if __name__ == "__main__":
    print(check())
