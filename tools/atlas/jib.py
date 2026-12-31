"""The 4/3b join: two empty terminal sets and two numerical separators."""
from __future__ import annotations

import argparse
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile
from types import SimpleNamespace

from . import pier, pocket, sill
from .network import networks
from .store import ROOT, raw, require, sha

FOLDER = ROOT / "cases" / "jib"
SEAL = "d934f4ccbe2435bc3d136908454d8a00f43ccd202b63a9d24199c48f169c6776"
ROLES = ("source", "audit")
FLAGS = "-std=c++20 -O3 -ffp-contract=off -march=x86-64-v3 -Wall -Wextra -Werror -fmax-errors=3".split()
LIMIT = 7_400_000_000
FILES = 550_000_000
RECORD = struct.Struct("<I6h16B")
ENDS = {"a3": (81, 1294, 50), "v2": (80, 1336, 50),
        "cv5": (79, 1430, 50), "z8": (75, 2640, 75)}
ARCHIVES = {"a3", "cv5"}


@lru_cache(maxsize=1)
def base():
    nodes = networks()["gable4"]["jobs"]
    return nodes["t80x"], nodes["t75x"]["inputs"]["cut"]


def describe(v):
    """The ordinary 50 roots never borrow from the marked 75-root search."""
    return v["horizon"], v["east6"], v["roots"]


def ordered(info):
    past = {}
    for k, v in info.items():
        n, east, count = describe(v)
        require(1 <= n <= 83 and (count == 50 and east <= 1430 or
                                  count == 75 and east <= 2640), "Jib scope")
        p = v["parent"]
        if p == "g75":
            require(n <= 75 and count == 75 and base()[1]["lens"] == 75, "g75 bound")
        elif p is not None:
            require(p in past, "unavailable Jib parent")
            h, limit, roots = past[p]
            require(count == roots and n <= h and east <= limit, "insufficient Jib parent")
        past[k] = n, east, count
    require({k for k in past if all(x["parent"] != k for x in info.values())} == set(ENDS),
            "unexpected Jib leaves")
    require(all(past[k] == u for k, u in ENDS.items()), "Jib aperture")
    return list(past)


def app(v, role):
    require(role in ROLES, "Jib role")
    _, east, count = describe(v)
    base_src = raw(base()[0]["programs"][role]["kernel"])
    config = SimpleNamespace(general=count == 75, amount=east, steps=(v["parts"],))
    # Request the common transformations without Sill's disk spool.
    source = sill.build(config, 0, "common", base_src).decode("ascii")
    code = pocket.transform(source, role, v["layout"]).encode("ascii")
    if role == "audit":
        code = pier.instrument(code)
    return code


def command(v, role):
    p = v["parent"]
    args = ["cells", str(v["horizon"]), "320", "0", "bank",
            "cut" if p == "g75" else "-", "guide" if p not in (None, "g75") else "-"]
    link = ["-l:libzstd.so.1"] if role == "source" and v["layout"] != "normal" else []
    return args, link


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def records(k, role):
    file = FOLDER / f"{k}-{role}.out"
    return {"file": file.relative_to(ROOT).as_posix(), "id": digest(file)}


def description(k, v, role):
    args, libs = command(v, role)
    return dict(code=sha(app(v, role)), args=args, compiler=FLAGS, link=libs,
                ledger=records(k, role))


def index():
    data = (FOLDER / "index.json").read_bytes()
    require(sha(data) == SEAL, "Jib index")
    d = json.loads(data)
    require(d["cells"] == base()[0]["inputs"]["cells"]["id"] and
            d["cut"] == base()[1]["id"] and d["bytes"] == [LIMIT, FILES], "Jib inputs")
    return d["steps"]


def counts(k, v):
    """Reuse Sill's checks: days, full old joins, root count, edge and row totals."""
    n = v["horizon"]
    p = v["programs"]
    for role in ROLES:
        require(p[role] == description(k, v, role), k + ": Jib program or trace")
    spec = SimpleNamespace(general=v["roots"] == 75, first=(v["first"],),
                           horizon=lambda i: n, live=(v["live"],),
                           steps=("",), control=v["live"] > 0)
    visits = sill.inspect(spec, 0, v)
    audit = raw(p["audit"]["ledger"]).decode("ascii").splitlines()[-1].split()
    terminal = int(audit[-1])
    if k in ENDS:
        require(terminal == int(k in ARCHIVES), "unexpected terminal multiplicity")
    return visits, terminal


def frontier(k, v):
    """All stamped alternatives, including high-byte variants, grouped by date."""
    require(k in ARCHIVES, "not a persistent frontier")
    def unpack(b, pos):
        word, *tail = RECORD.unpack_from(b, pos)
        return (word & 511, (word >> 9) & 255, (word >> 17) & 127,
                word >> 24, *tail)
    blob = (FOLDER / (k + ".bin")).read_bytes()
    file = v["outputs"]["bank"]
    require(file == dict(size=len(blob), id=sha(blob)), "Jib observations")
    log = raw(v["programs"]["source"]["ledger"]).decode("ascii")
    widths = {int(z.split()[1]): int(z.split()[3]) for z in log.splitlines()
              if z.startswith("V ")}
    pos = 0
    pages = {}
    for i in range(1, v["horizon"]+1):
        n, = struct.unpack_from("<I", blob, pos)
        pos += 4
        require(n == widths.get(i, 0) and n <= 100000, "Jib label count")
        pages[i] = tuple(unpack(blob, pos + j*32) for j in range(n))
        pos += n*32
    require(pos == len(blob) and pages[v["horizon"]] == (), "Jib file length")
    return pages

def material(cache, k, v):
    blob = (cache / ("jib-" + k + ".bank")).read_bytes()
    require(v["outputs"]["bank"] == dict(size=len(blob), id=sha(blob)),
            "Jib prerequisite: " + k)
    return blob


def run_one(k, role, info, cache):
    v = info[k]
    check = v["programs"][role]
    require(check == description(k, v, role), "wrong executable")
    print("Starting", k, role, flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root/"cells").write_bytes(raw(base()[0]["inputs"]["cells"]))
        ancestor = v["parent"]
        if ancestor == "g75":
            (root/"cut").write_bytes(raw(base()[1]))
        elif ancestor is not None:
            (root/"guide").write_bytes(material(cache, ancestor, info[ancestor]))
        if role == "audit":
            (root/"bank").write_bytes(material(cache, k, v))
        exe = root/"walk"
        subprocess.run(["g++", *FLAGS, "-x", "c++", "-", *check["link"], "-o", exe],
                       input=app(v, role), cwd=root, check=True, timeout=180)
        output = subprocess.run(
            ["prlimit", f"--as={LIMIT}", f"--fsize={FILES}", "--", exe, *check["args"]],
            cwd=root, check=True, timeout=1200, stdout=subprocess.PIPE).stdout
        require(output == raw(check["ledger"]), "Jib replay discrepancy " + k)
        if role == "source":
            bank = (root/"bank").read_bytes()
            require(dict(id=sha(bank), size=len(bank)) == v["outputs"]["bank"],
                    "wrong Jib proposal " + k)
            if k in ARCHIVES:
                require(bank == (FOLDER/(k+".bin")).read_bytes(), "Jib anchor drift")
            path = cache/("jib-" + k + ".bank")
            if path.exists():
                require(path.read_bytes() == bank, "Jib cache conflict")
            else:
                with path.open("xb") as f:
                    f.write(bank)
    print("Verified", k, role, sha(output), flush=True)


def choose(names, info):
    all_steps = {k + ":" + role: (k, role) for k in ordered(info) for role in ROLES}
    require(len(names) == len(set(names)) and set(names) <= set(all_steps), "Jib command")
    return [all_steps[name] for name in names] if names else list(all_steps.values())


def replay(cache, tasks, info):
    cache.mkdir(parents=True, exist_ok=True)
    for k, role in tasks:
        run_one(k, role, info, cache)

def prices(info):
    from . import exchange, jib_terms as proof
    from .chain import certificate
    nodes = networks()["gable4"]["jobs"]
    offers = exchange.feeds(nodes, certificate("vane3b"))
    sill.controls(offers)
    require(offers == [1294, 1336, 1416, 1429, 1429, 1429], "Jib east delivery")
    require(sill.roof(raw(nodes["trunk4b"]["inputs"]["cells"])) == 9150, "Jib shaft")
    require(proof.rectangles(raw(base()[0]["inputs"]["cells"])) == 5178,
            "Jib air corridors")
    proof.shaft()
    proof.cm(frontier("cv5", info["cv5"]))
    proof.reserve(frontier("a3", info["a3"]))
    # The fourth case uses the marked 75-root class (also for an early reset).
    for k, speed in zip(("a3", "v2", "cv5", "z8"),
                        (offers[0], offers[1], max(offers[2:]), 440*6)):
        require(info[k]["east6"] >= speed, "Jib speed unpriced")
    return tuple(info[k]["horizon"]+1 for k in ("a3", "v2", "cv5", "z8"))


def fees(post):
    a, b, c, z = post
    require(post == (82, 81, 80, 76), "Jib prices")
    free = sill.GROUPS["free"].days+1
    # 75, 76, 77, 78..80, 81..82, 83+, early/late reset, return, non-direct 3b.
    return [75+80+a, 76+80+b, 77+80+c, 78+80+sill.GROUPS["cap"].days+1,
            81+80+z, 83+80+free, 122+40+z, 123+40+free,
            123+40+free, 115+128]


def check():
    info = index()
    tasks = ordered(info)
    edges = sum(counts(k, info[k])[0] for k in tasks)
    size = sum(v["outputs"]["bank"]["size"] for v in info.values())
    require((len(tasks), edges, size) == (32, 2908902612, 525174704), "Jib inventory")
    price = prices(info)
    return len(tasks), edges, price, min(fees(price))


def bill(prior, handoff):
    require((prior["first4"], prior["first5"], prior["firstK"], prior["first9"],
             prior["lower"], prior["west"], prior["upper"]) ==
            (400, 636, 956, 1733, 2693, 2741, 2887) and handoff == 237,
            "Jib predecessor")
    new = dict(prior)
    for field in ("first5", "firstK", "first9", "lower", "west"):
        new[field] += handoff-(prior["first5"]-prior["first4"])
    new.update(ms=new["lower"]*17, westMs=new["west"]*17, gap=new["upper"]-new["lower"])
    return new


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--run", action="store_true", help="recompute both directions on Linux")
    cli.add_argument("--cache", type=Path, help="preserve intermediate banks here for partial runs")
    cli.add_argument("stages", nargs="*", help="e.g. roof:source roof:audit")
    flags = cli.parse_args()
    require(not (flags.stages or flags.cache) or flags.run and flags.cache is not None,
            "partial run requires --run and --cache")
    data = index()
    tasks = choose(flags.stages, data)
    print("Jib:", check(), flush=True)
    if flags.run:
        if flags.cache is None:
            with tempfile.TemporaryDirectory() as scratch:
                replay(Path(scratch), tasks, data)
        else:
            replay(flags.cache, tasks, data)


if __name__ == "__main__":
    main()
