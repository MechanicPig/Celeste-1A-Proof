"""Recompute the 3b filters with (or without) the bounded climb allowance."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import struct
import subprocess
import tempfile
from types import SimpleNamespace

from . import escrow, jib, pier, pocket, sill
from .jib import ROLES, LIMIT, FILES, FLAGS, RECORD, digest, describe, base
from .network import networks
from .store import ROOT, raw, require, sha

FOLDER = ROOT / "cases" / "cleat"
SEAL = "c958e0e4b120eadd572ae7138792f86da2a9e6157ac2d91d467a74baeef9610a"
PRIOR = {"r11", "a1", "v1"}
ENDS = {"gasA": (82, 1294, 50), "gasB2": (81, 1336, 50),
        "cabC2": (80, 1416, 50), "harp6": (76, 2052, 75)}
ARCHIVES = {"gasA"}


def ordered(info):
    old = jib.index()
    jib.ordered(old)
    require(not (info.keys() & old.keys()), "reused layer name")
    past = {k: describe(old[k]) for k in PRIOR}
    parents = set()
    for k, v in info.items():
        n, east, count = describe(v)
        p = v["parent"]
        require(v["model"] in ("plain", "escrow") and
                1 <= n <= 82 and 0 < east <= (2640 if count == 75 else 1430),
                "Cleat scope")
        if p is not None:
            require(p in past, "unknown predecessor")
            h, money, kind = past[p]
            require(h >= n and east <= money and count == kind, "invalid predecessor scope")
            parents.add(p)
        else:
            require(k == "rin0" and (n, east, count) == (76, 2640, 75), "unexpected inlet")
        past[k] = n, east, count
    require(past.keys() - parents == ENDS.keys() and
            all(past[k] == v for k, v in ENDS.items()), "unexpected final claim")
    return list(info)


def app(v, role):
    require(role in ROLES, "Cleat role")
    _, east, count = describe(v)
    code = raw(base()[0]["programs"][role]["kernel"])
    config = SimpleNamespace(general=count == 75, amount=east, steps=(v["parts"],))
    text = sill.build(config, 0, "common", code).decode("ascii")
    if v["model"] == "escrow":
        text = escrow.transform(text)
    code = pocket.transform(text, role, v["layout"]).encode("ascii")
    return pier.instrument(code) if role == "audit" else code


def description(k, v, role):
    args, libs = jib.command(v, role)
    path = FOLDER / f"{k}-{role}.out"
    return dict(code=sha(app(v, role)), args=args, compiler=FLAGS, link=libs,
                ledger=dict(file=path.relative_to(ROOT).as_posix(), id=digest(path)))


def index():
    data = (FOLDER / "index.json").read_bytes()
    require(sha(data) == SEAL, "Cleat index")
    d = json.loads(data)
    require(d["cells"] == base()[0]["inputs"]["cells"]["id"] and
            d["jib"] == jib.SEAL and d["bytes"] == [LIMIT, FILES], "Cleat inputs")
    return d["steps"]


def counts(k, v):
    for role in ROLES:
        require(v["programs"][role] == description(k, v, role), k + ": program or replay")
    spec = SimpleNamespace(general=v["roots"] == 75, first=(v["first"],),
                           horizon=lambda i: v["horizon"], live=(v["live"],),
                           steps=("",), control=v["live"] > 0)
    n = sill.inspect(spec, 0, v)
    log = raw(v["programs"]["audit"]["ledger"]).decode("ascii")
    wins = int(log.splitlines()[-1].split()[-1])
    if k in ENDS:
        require(wins == int(k in ARCHIVES) and v["first"] == v["horizon"] + int(wins == 0),
                "early or unexpected terminal")
    return n, wins


def pages(k, v):
    require(k in ARCHIVES, "not retained")
    b = (FOLDER / (k + ".bin")).read_bytes()
    require(v["outputs"]["bank"] == dict(size=len(b), id=sha(b)), "Cleat labels")
    log = raw(v["programs"]["source"]["ledger"]).decode("ascii")
    sizes = {int(l.split()[1]): int(l.split()[3]) for l in log.splitlines()
             if l.startswith("V ")}
    out = {}
    off = 0
    for i in range(1, v["horizon"]+1):
        n, = struct.unpack_from("<I", b, off)
        off += 4
        require(n == sizes.get(i, 0) and n <= 20000, "Cleat row count")
        out[i] = []
        for _ in range(n):
            w, *tail = RECORD.unpack_from(b, off)
            off += 32
            out[i].append((w & 511, (w >> 9) & 255, (w >> 17) & 127, w >> 24, *tail))
    require(off == len(b) and not out[v["horizon"]], "trailing observations")
    return out


def material(cache, k, v):
    if k in PRIOR:
        return jib.material(cache, k, v)
    blob = (cache / ("cleat-" + k + ".bank")).read_bytes()
    require(v["outputs"]["bank"] == dict(id=sha(blob), size=len(blob)),
            "wrong Cleat prerequisite: " + k)
    return blob


def run_one(k, role, info, cache):
    v = info[k]
    c = v["programs"][role]
    require(c == description(k, v, role), "Cleat executable")
    print("Starting", k, role, flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root/"cells").write_bytes(raw(base()[0]["inputs"]["cells"]))
        p = v["parent"]
        if p is not None:
            parent = (jib.index() if p in PRIOR else info)[p]
            (root/"guide").write_bytes(material(cache, p, parent))
        if role == "audit":
            (root/"bank").write_bytes(material(cache, k, v))
        exe = root/"walk"
        subprocess.run(["g++", *FLAGS, "-x", "c++", "-", *c["link"], "-o", exe],
                       cwd=root, input=app(v, role), check=True, timeout=180)
        output = subprocess.run(["prlimit", f"--as={LIMIT}", f"--fsize={FILES}", "--",
                                 exe, *c["args"]], cwd=root, check=True,
                                stdout=subprocess.PIPE, timeout=1200).stdout
        require(output == raw(c["ledger"]), "Cleat log disagreement: " + k)
        if role == "source":
            b = (root/"bank").read_bytes()
            require(v["outputs"]["bank"] == dict(id=sha(b), size=len(b)), "Cleat recomputation")
            if k in ARCHIVES:
                require((FOLDER / (k + ".bin")).read_bytes() == b, "Cleat final labels")
            file = cache / ("cleat-" + k + ".bank")
            if file.exists():
                require(file.read_bytes() == b, "Cleat cache mismatch")
            else:
                with file.open("xb") as f:
                    f.write(b)
    print("Verified", k, role, sha(output), flush=True)


def dependencies():
    """Exactly the ancestor closure. All begin at unconstrained Jib early roots."""
    old = jib.index()
    keep = set(PRIOR)
    for k in reversed(jib.ordered(old)):
        if k in keep and old[k]["parent"] is not None:
            keep.add(old[k]["parent"])
    jobs = [v for v in jib.choose([], old) if v[0] in keep]
    require(len(jobs) == len(keep)*2, "Cleat input closure")
    return jobs


def choose(names, info):
    all_jobs = {k + ":" + r: (k, r) for k in ordered(info) for r in ROLES}
    require(len(set(names)) == len(names) and set(names) <= set(all_jobs), "Cleat command")
    return [all_jobs[k] for k in names] if names else list(all_jobs.values())


def replay(cache, tasks, info, build_parents=False):
    cache.mkdir(parents=True, exist_ok=True)
    if build_parents:
        jib.replay(cache, dependencies(), jib.index())
    for k, role in tasks:
        run_one(k, role, info, cache)


def prices(info):
    from . import cleat_terms as proof, exchange
    from .chain import certificate
    nodes = networks()["gable4"]["jobs"]
    offers = exchange.feeds(nodes, certificate("vane3b"))
    sill.controls(offers)
    require(offers == [1294, 1336, 1416, 1429, 1429, 1429], "wrong dates")
    require(sill.roof(raw(nodes["trunk4b"]["inputs"]["cells"])) == 9150, "east geometry")
    require(proof.geometry(raw(base()[0]["inputs"]["cells"])) == 47840, "lip geometry")
    proof.shaft()
    proof.times()
    require(proof.narrow(pages("gasA", info["gasA"])) == 828, "observation set")
    leaves = ("gasA", "gasB2", "cabC2", "harp6")
    for k, cost in zip(leaves, offers[:3] + [342*6]):
        require(info[k]["east6"] >= cost, "uncovered wall speed")
    require(jib.ENDS["cv5"] == (79, 1430, 50) and max(offers[3:]) <= 1430, "old case")
    return tuple(info[k]["horizon"]+1 for k in leaves)


def fees(post):
    require(post == (83, 82, 81, 77), "Cleat prices")
    a, b, c, z = post
    free = sill.GROUPS["free"].days+1
    # 75, 76, 77, 78..80, 81..83, later, rebuild in 4, return, indirect 3b.
    return [75+80+a, 76+80+b, 77+80+c, 78+80+jib.ENDS["cv5"][0]+1,
            81+80+z, 84+80+free, 122+40+z, 124+40+free, 124+40+free, 115+128]


def check():
    info = index()
    jobs = ordered(info)
    edges = sum(counts(k, info[k])[0] for k in jobs)
    size = sum(v["outputs"]["bank"]["size"] for v in info.values())
    require((len(jobs), edges, size) == (16, 2625088455, 325518672), "inventory")
    price = prices(info)
    return len(jobs), edges, price, min(fees(price))


def bill(prior, handoff):
    require((prior["first4"], prior["first5"], prior["firstK"], prior["first9"],
             prior["lower"], prior["west"], prior["upper"]) ==
            (400, 637, 957, 1734, 2694, 2742, 2887) and handoff == 238, "Cleat predecessor")
    out = dict(prior)
    for k in ("first5", "firstK", "first9", "lower", "west"):
        out[k] += handoff-(prior["first5"]-prior["first4"])
    out.update(ms=out["lower"]*17, westMs=out["west"]*17, gap=out["upper"]-out["lower"])
    return out


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--run", action="store_true", help="run the two C++ programs per layer")
    cli.add_argument("--cache", type=Path, help="keep banks; supply existing Jib prerequisites")
    cli.add_argument("stages", nargs="*", help="e.g. rin0:source rin0:audit")
    flags = cli.parse_args()
    require(not (flags.stages or flags.cache) or flags.run and flags.cache is not None,
            "partial run requires --run and --cache")
    data = index()
    tasks = choose(flags.stages, data)
    print("Cleat:", check(), flush=True)
    if flags.run:
        if flags.cache is None:
            with tempfile.TemporaryDirectory() as scratch:
                replay(Path(scratch), tasks, data, True)
        else:
            replay(flags.cache, tasks, data)


if __name__ == "__main__":
    main()
