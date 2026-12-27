#!/usr/bin/env python3
"""Compile and repeat selected sealed physical kernels on Linux x86-64.

Each task can be run in isolation. Inputs are reconstructed from the
authenticated shipments; re-run all tasks to also check the producers.
"""
import argparse
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import time

from tools.towpath import (docket, geometry, lens, names, opening, parse_layers,
                           program, received, require, sha, sorted_digest, trace)


def one(k, lanes):
    started = time.monotonic()
    r = docket(k)
    print(f"start {k}, {r['days']} layers, {lanes} workers", flush=True)
    with tempfile.TemporaryDirectory(prefix="towpath-") as tmp:
        root = Path(tmp)
        f = root / "source.cc"
        f.write_bytes(program(k))
        exe = root / "kernel"
        board = root / "city"
        board.write_bytes(geometry(k))
        (root / "city.arm").write_bytes(opening(k))
        args = []
        for label in ("proposed", "previous"):
            if r[label]:
                part = root / label
                part.write_bytes(lens(r[label][0]))
                args.append(part)
            else:
                args.append("-")
        subprocess.run(["g++", "-std=c++20", "-O3", "-msse4.1", "-Wall", "-Wextra",
                        "-Werror", "-fmax-errors=3", "-fopenmp", "-ffp-contract=off",
                        "-march=x86-64-v3", "-DLANES=" + str(lanes), f, "-o", exe],
                       check=True, timeout=120)
        command = ["prlimit", "--as=14800000000", "--", exe, board, str(r["days"]),
                   str(r["mode"]), "0", *args, root / "out"]
        run = subprocess.run(command, env={**os.environ, "MALLOC_ARENA_MAX":"6"},
                             stdout=subprocess.PIPE, timeout=483)
        require(not run.returncode, f"{k} process failed {run.returncode}")
        actual, expected = run.stdout, trace(k)
        if actual != expected:
            for i, (a, b) in enumerate(zip(actual.splitlines(), expected.splitlines()), 1):
                if a != b:
                    raise ValueError(f"{k} line {i}: {a!r} != {b!r}")
            raise ValueError(f"{k}: incomplete or differently encoded ledger")
        _, _, values = parse_layers(actual, r["days"])
        if "packets" in r:
            a = (root / "city.arm.out").read_bytes()
            b = received(k)
            require(len(a) == len(b) and sorted_digest(a) == sorted_digest(b),
                    k + " physical transfer mismatch")
        print("verified", k, sha(actual), values[0], values[-1],
              f"{time.monotonic()-started:.2f}s", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("names", nargs="*", help="one or more case names")
    p.add_argument("--list", action="store_true", help="available cases")
    p.add_argument("--all", action="store_true", help="verify all physical computations")
    p.add_argument("--lanes", type=int, default=9, help="OpenMP worker count")
    a = p.parse_args()
    if a.list:
        print(*names())
        return
    require(sys.platform == "linux" and platform.machine() == "x86_64", "Linux x86-64 required")
    require(1 <= a.lanes <= 16, "worker count")
    require(a.all != bool(a.names), "use --all or explicit names")
    todo = names() if a.all else a.names
    require(set(todo) <= set(names()) and len(todo) == len(set(todo)), "case selection")
    for k in todo:
        one(k, a.lanes)
    print(f"OK: {len(todo)} fixed computations. Not a gameplay result.")


if __name__ == "__main__":
    main()
