"""Calendar refinement of the 265, 266 and 269 cases. See book/relay.md."""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from pathlib import Path
from struct import Struct
import tempfile

from . import arch, pier, skew, sill
from .network import load_frontier, networks, order, pathkey, run
from .store import ROOT, require, raw, sha
from .spool import LAYER, stream

WAVES = {
    "mark": arch.Wave("owed", 83, skew.EARLY, (1,)*4, (76, 79, 81, 84), (1, 1, 1, 0),
                      "846068646dd027303267eb3933e717aa8971b793e5f6970024581da2d239f2ed"),
    "last": arch.Wave("rightmost", 109, ("base",), (66,), (110,), (0,),
                      "2da99a3a03d916d15a11f5d922037c92876619f2cd761f7e7a398b4e1a8ae34f"),
    "width": arch.Wave("bay", 90, ("rich3b", "atop3b", "atrium3", "atrium3"), (75,)*4,
                       (87, 88, 90, 91), (75, 75, 54, 0),
                       "2595855993479a31e7bf3b8980001f4f5c010cf359346e59e7fb1daea84360d4"),
    "climb": arch.Wave("pilaster", 94, ("signed3",)*3, (50,)*3, (94, 94, 95), (18, 16, 0),
                       "a87c40d85d8d21761477e439613aec38bf261634b4df1528d4848baef5ba195b"),
    "date": arch.Wave("beam", 106, skew.BASE+("roof2", "roof2"), (99,)*3+(66,)*5,
                      (97,)*3+(104,)*5, (99,)*3+(66,)*5,
                      "561231aada042c92f10284ec26d3832762e5157c16c8e784621971d13bbe5006"),
}
SPLIT = ("v16:36 p38:53 x57:75", "x13:25 t27:34 x35:47 v48:61 p62:76")


def question(base, source):
    # Do not use the last free-step loan clip to constrain a transition.
    s = pier.replace(base, "for(int m=0;m<2;m++){", "for(int m=0;m<1;m++){")
    at = "}else if((mode&64)&&d&&day>4&&"
    s = pier.replace(s, at, at+"day!=109&&")
    at = "    if(y<=EV){"
    s = pier.replace(s, at, at+"\n        if(day!=109||a.wr[0]<=1440)return;")
    if not source:
        return s
    # This older variant has a vector of link IDs rather than a packed arc.
    layer = pier.replace(LAYER, "page(u.start,store);page(u.wide,store);page(u.link.v,store);",
                         "page(u.start,store);page(u.link,store);")
    at = "void finishArcs(size_t end){"
    s = pier.replace(s, at, layer+at)
    at = "        auto &z=dag[t];"
    s = pier.replace(s, at, at+"spool.pass(z,t,false);")
    s = pier.replace(s, "        drive();", "        drive();if(recordArcs)spool.pass(*here,day,true);")
    return "#include <fcntl.h>\n#include <cstdio>\n"+s


def cuts(s, mask):
    fields = []
    for v in mask.split():
        lo, hi = map(int, v[1:].split(":"))
        fields.append(pier.partition(lo, hi, skew.PARTS[v[0]]))
    return pier.replace(s, skew.BASEKEY, "".join(fields)+skew.BASEKEY)


def build(g, i, role, base):
    source = role == "source"
    if g == "mark":
        return base if source else pier.replace(base.decode(), "stopAt==82", "stopAt==83").encode()
    if g == "last":
        # Only padding on a blank line differs in the exported base source.
        base_text = "\n".join(x.rstrip(" ") for x in base.decode().split("\n"))
        return question(base_text, source).encode()
    if g == "climb":
        s = arch.build("edge", 0, role, base).decode()
        s = arch.grip(s)
        if i == 1:
            s = arch.split(arch.split(s, 42, 52), 56, 77)
        if i == 2:
            s = pier.replace(s, "if(x>=41)a.wr[i]=1212;", "if(x>=41)a.wr[i]=1110;")
            s = pier.replace(s, "a.r=cl(a.r,1428);", "a.r=cl(a.r,1326);")
            s = pier.replace(s, "a.wr[i]=cl(a.wr[i],1428);", "a.wr[i]=cl(a.wr[i],1326);")
        return s.encode()
    if g == "date":
        if i < 6:
            core = base if i < 3 else arch.build("pillar", i-3, role, base)
            return stream(core.decode()).encode() if source and i in (0, 1, 2, 4) else core
        s = skew.ray(skew.build("lineG", role, base).decode())
        if i == 7:
            s = cuts(s, "v41:62 p65:80 t88:104")
        return (stream(s) if source else s).encode()
    require(g == "width", "Relay wave")
    s = base.decode()
    if i >= 2:
        s = arch.build("width", 2, role, base).decode()
        at = "    int lo=-down(neg),hi=down(pos);"
        s = pier.replace(s, at, at+"\n    if(a.r<=0)hi=min(0,hi);\n    if(a.l<=0)lo=max(0,lo);")
        at = "    int lo=-down(dn),hi=down(up);"
        s = pier.replace(s, at, at+"\n    if(a.u<=0)hi=min(0,hi);\n    if(a.d<=0)lo=max(0,lo);")
        s = arch.grip(cuts(s, SPLIT[i-2]))
        s = pier.replace(s, "if(x>=41)a.wr[i]=280*XS+1;", "if(x>=41)a.wr[i]=1440;")
        at = "        int top=day==1?1261:(day==4?1896:1081);"
        s = pier.replace(s, at, at+"""
        if(day==4)a.r=cl(a.r,1656);
        for(int j=0;j<4;j++)a.wr[j]=cl(a.wr[j],1656);""")
    return (stream(s) if source else s).encode()


def assemble(g):
    parent = None
    if g == "mark":
        jobs = skew.assemble("early")
    elif g == "last":
        jobs = networks()["prism2"]["jobs"]
    elif g == "climb":
        jobs = arch.assemble("upper")
        parent = arch.WAVES["upper"].names[-1]
    else:
        jobs = networks()["lamina"]["jobs"]
        if g == "width":
            parent = "rim3b"
    wave = WAVES[g]
    data = (ROOT/f"cases/relay/{g}/index.json").read_bytes()
    require(sha(data) == wave.digest, "Relay manifest "+g)
    info = json.loads(data)
    require(tuple(info) == wave.names and not jobs.keys() & info.keys(), "Relay scope")
    older = g in ("mark", "last")
    area = "bits" if g == "mark" else "bank"
    colours = "colors" if g == "mark" else "dye"
    for i, (name, row) in enumerate(info.items()):
        base = jobs[wave.bases[i]]
        parents = {"guide": jobs[parent]["outputs"][area]} if parent else {}
        inputs = dict(base["inputs"])
        outputs = row["exports"]
        if older:
            outputs[area]["both"] = True
        progs = {}
        for role in ("source", "audit"):
            source = role == "source"
            args = ["cells", str(wave.days), ("67" if i == 1 else "64") if g == "mark" else "320"]
            if older:
                args += (["0"] if source else [])+[area, "guide" if parents else "-", colours]
            else:
                args += ["0", "bank", "cut" if "cut" in inputs else "-", "guide" if parents else "-"]
            parent_code = base["programs"][role]["kernel"]
            code = build(g, i, role, parent_code if g == "mark" else raw(parent_code))
            require(sha(code) == row[role]["kernel"], "Relay code "+name+"/"+role)
            if not older and not source:
                code = pier.instrument(code)
            progs[role] = dict(kernel=code, ledger=row[role]["ledger"], flags=pier.FLAGS, args=args)
        jobs[name] = dict(inputs=inputs, parents=parents, programs=progs, outputs=outputs)
        parent = name
    order(jobs, wave.names)
    return jobs


def inspect(wave, i, job):
    if wave.tag not in ("owed", "rightmost"):
        return arch.inspect(wave, i, job)
    p = job["programs"]
    roots, days, keep = wave.count[i], wave.days, wave.live[i]
    lead, a = pier.read_rows(p["source"], days, roots)
    audit, b = pier.read_rows(p["audit"], days, roots)
    require([r[:5] for r in a] == [r[:5] for r in b], "Relay stages")
    alarms = [int(l.split()[1]) for l in lead if l.startswith("Goal ")]
    require(alarms == list(range(wave.first[i], days+1)), "Relay alarm")
    mark = wave.tag == "owed"
    suffix = "" if mark else " "+str(roots)
    rows = [list(map(int, v.split()[1:])) for v in reversed(lead) if v.startswith("V ")]
    require(lead[-1] == f"root {keep}"+suffix and rows[0][3] == keep and
            [v[:2] for v in rows] == [[j, r[1]] for j, r in enumerate(a)], "Relay open")
    require([r[5] for r in b] == [v[2] for v in rows], "Relay dated delivery")
    area, colours = ("bits", "colors") if mark else ("bank", "dye")
    size = sum(4+(k+7)//8 for r in a for k in r[1:4])
    require(job["outputs"][area]["both"] and
            job["outputs"][area]["size"] == 4*(days+sum(v[2] for v in rows[1:])) and
            job["outputs"][colours]["size"] == size, "Relay projection sizes")
    visits, red, wins = b[-1][6:]
    require(audit[-1] == f"checked {keep}{suffix} {visits} {red} {wins}" and
            0 <= red <= visits and bool(keep) == bool(wins), "Relay accounting")
    if not keep:
        require(red == visits and not alarms and not sum(v[2] for v in rows), "Relay empty")
    return visits, wins


# Tail reports. No full pages or inferred entry states travel between the two clocks.
def observe(duration, t, block):
    """Extract simultaneous constraints from a whole page, independent of its producer."""
    require(duration in (105, 106) and 85 <= t < duration and
            len(block) and len(block) % arch.WIRE.size == 0, "Relay layout")
    out = {"t": t, "n": len(block)//arch.WIRE.size, "min_f": 99, "max_f": 0,
           "x_min": 400, "x_max": -1, "east": 0, "west": 0, "pre": 0,
           "fast": 0, "fast_f": 99, "release": 0, "origin": 0, "tail": 0, "lead": 0}
    for word, u, l, *rem in arch.WIRE.iter_unpack(block):
        x, f, q = word & 511, (word >> 9) & 255, (word >> 17) & 127
        grace, attack, hop, charged, kick = (rem[k+4] for k in (5, 6, 11, 12, 14))
        require(q == 0 or t < 93 and 3 <= q <= 12, "Relay shaft state")
        require(not (hop or charged or kick or grace or (t >= 93 and attack)), "Relay new lease")
        out["min_f"] = min(out["min_f"], f)
        out["max_f"] = max(out["max_f"], f)
        out["x_min"] = min(out["x_min"], x)
        out["x_max"] = max(out["x_max"], x)
        out["east"] = max(out["east"], u)
        out["west"] = max(out["west"], l)
        if x <= 298:
            out["pre"] = max(out["pre"], u)
            if u > 780:
                out["fast_f"] = min(out["fast_f"], f)
                out["fast"] += 1
        if duration != 105:
            continue
        if x <= 280 and t <= 103 and 1000*f <= 6000+(105-t)*1751:
            # rem[2] is the east deposit before the room changes.
            require(not (q or attack or rem[2]), "Relay west kick conditions")
            out["release"] += 1
            out["origin"] = max(out["origin"], u)
        if 96 <= t <= 99 and 282 <= x <= 294 and 1000*f <= 6000+(101-t)*1751+4*2670:
            out["tail"] += 1
            out["lead"] = max(out["lead"], u)
    return out


def first(h):
    require(h in (105, 106), "Relay scope")
    return 85 if h == 105 else 100


def extract(h, path):
    result = []
    with path.open("rb") as f:
        for t in range(1, h+1):
            n = f.read(4)
            require(len(n) == 4, "Relay short input")
            size = int.from_bytes(n, "little")*arch.WIRE.size
            if t < first(h):
                f.seek(size, 1)
            elif t == h:
                require(not size and not f.read(1), "Relay terminal read")
            else:
                require(0 < size <= 50000, "Relay tail size")
                block = f.read(size)
                require(len(block) == size, "Relay partial record")
                result.append(observe(h, t, block))
    return result


def certify(h, rows, log):
    pages = [list(map(int, z.split()[1:])) for z in reversed(log) if z.startswith("V ")]
    require([a["t"] for a in rows] == list(range(first(h), h)) and
            [a[0] for a in pages] == list(range(h)), "Relay date coverage")
    for r in rows:
        t = r["t"]
        require(r["n"] == pages[t][2] and r["n"] > 0, "Relay page size")
        require((r["x_min"], r["x_max"]) == (276, 300) and
                6 <= r["min_f"] <= r["max_f"] <= 70 and
                max(r["east"], r["west"]) <= 1080, "Relay price columns")
        if h == 105:
            require(r["origin"] <= 780 and (t >= 91 or not r["release"]), "Relay neutral origin")
            if 96 <= t <= 99:
                require(r["lead"] <= 754, "Relay approach speed")
        if h-5 <= t <= h-2:
            require(r["fast_f"] >= 218-2*t and 0 <= r["fast"] <= r["n"], "Relay height")
        if h == 106 and 101 <= t <= 104:
            require(r["pre"] <= 890, "Relay second corner")
        if h == 105 and t == 104:
            require(r["pre"] <= 780, "Relay extra read")
    return tuple(sum(v[k] for v in rows) for k in ("n", "release", "tail"))


WINDOWS = "16c664851c90c24bc2b3ad245437ced7bce011f6529459d9b7d9d6480992c509"


def prices():
    blob = (ROOT/"cases/relay/windows.json").read_bytes()
    require(sha(blob) == WINDOWS, "Relay window reports")
    return json.loads(blob)


def strip(h, table, key):
    p = table[key]
    ref = p["outputs"]["bank"]
    record = prices()[str(h)]
    require(record["bank"] == ref["id"], "Relay transfer provenance")
    log = raw(p["programs"]["source"]["ledger"]).decode().splitlines()
    return certify(h, record["pages"], log)


def replay(h, table, key, store):
    spec = table[key]["outputs"]["bank"]
    with tempfile.TemporaryDirectory(prefix="relay-") as out:
        p = Path(out)/"bank"
        load_frontier(store, spec, p)
        require(extract(h, p) == prices()[str(h)]["pages"], "Relay changed bounds")
        print("Recomputed all joint windows", h, strip(h, table, key), flush=True)


def lift(tiles, west, east, low, high):
    rows = tiles.decode().splitlines()
    wall = rows[int(rows[0])+1:]
    require(len(wall) == 33 and all(len(s) == 46 for s in wall), "Relay chart")
    count = 0
    for h in (6, 11):
        for f in range(low, high+1):
            for x in range(west-1, east+2):
                clear = all(wall[(j+24)//8][(i+24)//8] == "0"
                            for j in range(f-h, f) for i in range(x-4, x+4))
                require(clear == (west <= x <= east), "Relay shaft")
                count += 1
    return count


def headroom(tiles):
    """At the third extra decision allow *all* open poses, not just the narrow column."""
    require(skew.ceiling(tiles) == 726, "Relay previous roof")
    rows = tiles.decode().splitlines()
    wall = rows[int(rows[0])+1:]

    def open_at(x, f, h):
        return all(wall[(y+24)//8][(i+24)//8] == "0"
                   for i in range(x-4, x+4) for y in range(f-h, f))

    counts = []
    for h in (6, 11):
        n = 0
        for f in range(3, 16):
            for x in range(4, 317):
                free = open_at(x, f, h)
                if f <= 10:
                    require(free == (252 <= x <= 284), "Relay lower mouth")
                    if free:
                        require(all(open_at(x, f+i, h) for i in (1, 2, 3)), "Relay snap")
                if free:
                    require(open_at(x, f+1, h), "Relay possible recharge")
                    n += 1
        counts.append(n)
    return tuple(counts)


def revisit(tiles):
    # Lower entry of 2. At f>=161 the walls are still vertical. On the
    # old pure-up branch, the head also has room after moving right.
    wall = tiles.decode().splitlines()
    rows = wall[int(wall[0])+1:]
    def at(x, f, h):
        return all(rows[(y+24)//8][(i+24)//8] == "0"
                   for i in range(x-4, x+4) for y in range(f-h, f))
    n = 0
    for h in (6, 11):
        for f in range(150, 177):
            east = 44 if f >= 161 else 74
            require(not at(11, f, h), "Relay west rock")
            for x in range(12, east+1):
                require(at(x, f, h), "Relay head contact")
                n += 1
            if f >= 161:
                require(not at(45, f, h), "Relay east rock")
    dt = Fraction(4473933, 2**28)
    require(105 > 6*Fraction(15001, 1000) and
            (5*105+6*40)*dt + Fraction(51, 100) < 15 and
            (6*160+6*40)*dt + Fraction(51, 100) < 21 and
            175+3+5 < 184, "Relay short revisit")
    return n


def invoice(n, g):
    """Tenths of velocity. n non-right moves, then the single right input, then g more."""
    require(0 <= g <= 3 and 0 <= n <= 11-g, "Relay delayed release")
    unpaid = [max(0, 1300-108*i) for i in range(1, n+1)]
    return sum(unpaid)+max(900, 1300-108*n)+1300*g


def arithmetic():
    dt = Fraction(4473933, 2**28)
    err = Fraction(1, 10000)
    eps = Fraction(1, 1000)
    require(260*dt-eps > Fraction(43, 10) and 650*dt-eps > Fraction(108, 10), "braking")
    # This is timer arithmetic below 1/4, not the much larger position error.
    # Even allowing an entire ULP at 0.2 for every individual rounding suffices.
    tick_error = Fraction(1, 2**26)
    require(12*(dt-tick_error) > Fraction(1, 5)+tick_error, "refund age")
    f32 = Struct("<f")
    def rounded(x):
        return f32.unpack(f32.pack(x))[0]
    left = rounded(.2)
    burns = []
    for _ in range(12):
        burns.append(left)
        left = rounded(left-float(dt))
    require(min(burns) > 0 >= left, "binary countdown")
    require(113*dt-err > 1 and 149*dt-err > 2 and 180*dt+err < 4, "columns")
    # Move at most 12 times after the neutral jump through P_t.
    samples = [invoice(n, g) for g in range(4) for n in range(12-g)]
    require(max(samples) == 11312 and Fraction(max(samples), 10)*dt+12*err < 19,
            "west to east not covered")
    require(Fraction(754, 6)-4*Fraction(43, 10) < 113 and 130-4*Fraction(43, 10) < 113,
            "brake or earlier receipt")
    for h in (105, 106):
        for t in range(h-5, h-1):
            allowance = 6000+(h-t)*1751
            if h == 105:
                allowance += 2670-1751
            require(allowance < 1000*(218-2*t), "cannot reach with prior speed")
    return len(samples), max(samples)


def check():
    rates = {}
    strip105 = arch.assemble("pillar")
    for group, wave in WAVES.items():
        jobs = assemble(group)
        paid = [inspect(wave, i, jobs[k]) for i, k in enumerate(wave.names)]
        rates[group] = sum(v for v, _ in paid), paid[-1][1]
        if group == "mark":
            require(headroom(raw(jobs["owed0"]["inputs"]["cells"])) == (625, 429),
                    "R1 headroom")
        if group == "date":
            require(strip(106, jobs, "beam7") == (3870, 0, 0), "Relay second window")
            t = jobs["beam7"]["inputs"]["cells"]
            require(revisit(raw(t)) == 2442, "Relay lower shaft")
            require(t == strip105["deck2"]["inputs"]["cells"] and
                    lift(raw(t), 276, 300, -1, 71) == 3942, "R2 shaft range")
    require(strip(105, strip105, "deck2") == (15721, 702, 937), "Relay first window")
    require(arithmetic() == (42, 11312), "return alternatives")
    return rates


def schedule():
    # By the strengthened no-m cutoff: a>=124 costs at least 124+143.
    # With a<=123, b>=145 and the discounted clocks single out d<=105/106.
    early = WAVES["climb"].days+1+40
    near = arch.WAVES["edge"].days+1+40
    gate = WAVES["width"].days+1+40
    broad = arch.WAVES["width"].days+1+40
    return (265+early, 266+near, 267+133, 120+149+gate, 270+broad, 265+138, 265+148)


def bill(parent=None):
    z = arch.bill() if parent is None else parent
    require((z["first3"], z["first4"]) == (265, 399) and
            (z["first5"], z["lower"]) in ((634, 2678), (635, 2679)), "Relay parent")
    new = dict(z)
    gain = min(schedule())-z["first4"]
    for k in ("first4", "first5", "firstK", "first9", "lower", "west"):
        new[k] += gain
    new.update(ms=17*new["lower"], westMs=17*new["west"], gap=new["upper"]-new["lower"])
    return new


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--group", choices=("prior", *WAVES))
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    print("Relay checks and final alarms:", check(), flush=True)
    if args.export:
        args.export.mkdir()
    with tempfile.TemporaryDirectory(prefix="relay-") as tmp:
        store = args.cache or Path(tmp)
        for g in ([args.group] if args.group else ["prior", *WAVES]):
            if g == "prior":
                if args.run:
                    jobs = arch.assemble("pillar")
                    spec = jobs["deck2"]["outputs"]["bank"]
                    if not (store/pathkey(spec)).is_file():
                        run("lamina", jobs, ["deck2"], store)
                    replay(105, jobs, "deck2", store)
                continue
            jobs = assemble(g)
            wave = WAVES[g]
            if args.export:
                for key in wave.names:
                    for role, p in jobs[key]["programs"].items():
                        (args.export / (key+"-"+role+".cpp")).write_bytes(p["kernel"])
            if args.run:
                run("lamina", jobs, wave.names, store)
                if g == "date":
                    replay(106, jobs, "beam7", store)
    print("Necessary prices at 4:", schedule())
    print("Conditional on Relay and predecessor covers:", bill())


if __name__ == "__main__":
    main()
