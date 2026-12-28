#!/usr/bin/env python3
"""Audit packaged lower-bound calculations, without access to an installed game."""
import argparse
from tools.atlas.store import manifests, require
from tools.atlas.physical import run


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("group", nargs="?")
    p.add_argument("names", nargs="*")
    p.add_argument("--all",action="store_true",help="evaluate all jobs in the named group")
    args=p.parse_args()
    groups=manifests()
    if not args.group:
        print(*groups)
        return
    group=args.group
    jobs=groups[group]["tasks"]
    if not args.names and not args.all:
        print(*jobs)
        return
    todo=list(jobs) if args.all else args.names
    require(len(set(todo))==len(todo) and set(todo)<=jobs.keys(),"case selection")
    for k in todo:
        run(group,k,jobs[k])
    print("OK",group,len(todo),flush=True)


if __name__=="__main__":
    main()
