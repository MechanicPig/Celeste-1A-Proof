#!/usr/bin/env python3
"""Replay the larger multi-level controllers and verify every intermediate file."""
import argparse
import tempfile
from pathlib import Path
from tools.atlas.network import networks, run


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("group",nargs="?")
    ap.add_argument("names",nargs="*")
    ap.add_argument("--cache",type=Path,help="optional reusable cache directory")
    ap.add_argument("--all",action="store_true")
    args=ap.parse_args()
    data=networks()
    if not args.group:
        print(*data)
        return
    jobs=data[args.group]["jobs"]
    if not args.names and not args.all:
        print(*jobs)
        return
    names=list(jobs) if args.all else args.names
    if args.cache:
        run(args.group,jobs,names,args.cache)
    else:
        with tempfile.TemporaryDirectory(prefix="proof-layers-") as temp:
            run(args.group,jobs,names,Path(temp))


if __name__=="__main__":
    main()
