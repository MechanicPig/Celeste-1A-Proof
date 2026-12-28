#!/usr/bin/env python3
"""Rebuild published calculations from this checkout; never runs the game.

Examples:
    python3 replicate.py --plan
    python3 replicate.py --smoke
    python3 replicate.py 209 47 --work /var/tmp/partial
    python3 replicate.py --all --work /var/tmp/whole
    python3 replicate.py --all --work /var/tmp/whole --resume
    python3 replicate.py --proofs --lean /path/to/lean
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from tools.replay_plan import PARTS, select, describe, KINDS
from tools.replay_log import (ROOT, as_bytes, close_book, contract, launch,
                              now, read, reconcile, require, restore, sha, sources, workspace)


def plan_text(jobs):
    plan = describe(jobs)
    print("fee   audit   flow   tow   more   guide")
    for k, row in plan["parts"].items():
        print(k.ljust(4), "".join(str(row[k]).rjust(6) for k in KINDS), " ", row["read"])
    print("sum ", "".join(str(plan["controllers"][k]).rjust(6) for k in KINDS))
    print(f'{len(jobs)} invocations; {plan["flow_programs"]} flow programs; '
          f'{plan["auxiliary_cases"]} cases within auxiliary commands.')
    print("No physical checks run. See book/replay.md for scope and requirements.")


def check_commands(lean, smoke):
    if not smoke:
        yield ("tests", ["-m", "unittest", "discover", "-s", "tests", "-v"], "OK")
    cmd = ["verify.py"]
    if not smoke:
        cmd.append("--tables")
    if lean:
        cmd += ["--lean", lean]
    yield ("ledger", cmd, "Optimality OPEN.")
    if lean:
        yield ("archive", ["-m", "tools.atlas.proofs", "--lean", lean],
               "Checked (files, dependency reports): (135, 3708)")


def preflight(lean, smoke, folder=None):
    result = {}
    for label, args, marker in check_commands(lean, smoke):
        cmd = [sys.executable, "-B", "-u", *args]
        print(now(), "Checking", *args, flush=True)
        if folder is None:
            r = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            sys.stdout.buffer.write(r.stdout)
            sys.stdout.flush()
            output = r.stdout
            log = None
        else:
            with tempfile.NamedTemporaryFile(dir=folder, prefix=label+".", suffix=".log",
                                             delete=False) as out:
                log = Path(out.name)
                r = subprocess.run(cmd, cwd=ROOT, stdout=out, stderr=subprocess.STDOUT)
            output = log.read_bytes()
        where = str(log or label)
        require(not r.returncode and marker.encode() in output, "preflight failed: " + where)
        if label == "tests":
            require(output.rstrip().endswith(b"\nOK"), "test failure: " + where)
        if label == "ledger" and lean:
            require(b"kernel checked" in output, "missing kernel: " + where)
        result[label] = {"log": log.name if log else None, "digest": sha(output)}
        print(now(), label, "OK", where, flush=True)
    return result


def candidate(pending, done, running, workers):
    if len(running) >= workers:
        return None
    free = 28 - sum(j.slots for j in running)
    busy = {(j.kind, j.group) for j in running}
    ready = [j for j in pending if j.slots <= free and (j.kind, j.group) not in busy
             and set(j.needs) <= done]
    # No concurrent writers to a Flow cache. Weights are for hardware only.
    return max(ready, key=lambda j: j.slots, default=None) if workers > 1 else next(iter(ready), None)


def schedule(jobs, run, key, previous, workers):
    done = set(previous)
    pending = [j for j in jobs if j.name not in done]
    running = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while pending or running:
            while (j := candidate(pending, done, running.values(), workers)) is not None:
                pending.remove(j)
                print(now(), f"[{len(done)}/{len(jobs)}]", "Start", j.fee, j.name, flush=True)
                running[pool.submit(launch, j, run, key)] = j
            require(running, "no ready job")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for item in finished:
                j = running.pop(item)
                stamp = item.result()   # propagate failures, no retries
                done.add(j.name)
                print(now(), f"[{len(done)}/{len(jobs)}]", "Checked", j.name, stamp["elapsed"],
                      flush=True)
    require(len(done) == len(jobs), "missing jobs")


def progress(run):
    """Read a running calculation. This is NOT final cache validation."""
    metadata = read(run/"plan.json")
    jobs = select(() if metadata["smoke"] else tuple(metadata["plan"]["parts"]),
                  metadata["smoke"])
    require(sources() == metadata["input"] and
            as_bytes(describe(jobs)) == as_bytes(metadata["plan"]), "different checkout or plan")
    key = sha(as_bytes(metadata))
    names = restore(run, key, jobs)
    for k in PARTS:
        group = {j.name for j in jobs if j.fee == k}
        if group:
            print(k, str(len(names & group)) + "/" + str(len(group)))
    failures = sorted(p.name for p in (run/"logs").glob("*.failed.json"))
    if failures:
        print("Failed attempts (not necessarily current):", *failures)
    print(f"Tickets {len(names)}/{len(jobs)}. No cache or preflight validation in --status.")


def physical(args, jobs):
    keydata = contract(jobs, args.lean, args.smoke)
    key = sha(as_bytes(keydata))
    destination = args.work or ROOT/"build"/("run-" + str(time.time_ns()))
    with workspace(destination, keydata, args.resume) as run:
        print("Run:", run, "Plan:", key, flush=True)
        print("Temporary files:", tempfile.gettempdir(),
              "Workers:", args.jobs, "Input:", keydata["input"], flush=True)
        previous = reconcile(run, key, jobs) if args.resume else set()
        pre = preflight(args.lean, args.smoke, run)
        schedule(jobs, run, key, previous, args.jobs)
        report = close_book(run, keydata, jobs, previous, pre)
        scope = "smoke" if args.smoke else ",".join(keydata["plan"]["parts"])
        print("Report:", report)
        print(f"OK {scope}: {len(jobs) - len(previous)} fresh, {len(previous)} resumed. "
              "Conditional calculations only. Optimality OPEN.", flush=True)


def arguments(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("fees", nargs="*", help="only these columns: " + " ".join(PARTS))
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--all", action="store_true", help="all nine, including controls and table checks")
    mode.add_argument("--smoke", action="store_true", help="three root jobs and light checks (not evidence for a fee)")
    mode.add_argument("--plan", action="store_true", help="preview inventory without running physical jobs")
    mode.add_argument("--proofs", action="store_true", help="only tests, ledger, tables and optionally Lean")
    mode.add_argument("--status", type=Path, metavar="DIR", help="read the progress of a local run")
    p.add_argument("--json", action="store_true", help="print plan JSON instead of a summary; never run")
    p.add_argument("--lean", metavar="EXE", help="also compile Lean chapter and historical obligations")
    p.add_argument("--work", type=Path, help="new nonexisting directory (default build/run-ID)")
    p.add_argument("--resume", action="store_true", help="resume your own identical run under --work")
    p.add_argument("--jobs", type=int, choices=range(1, 5), default=1,
                   help="max concurrent calculations, default 1 (see resource notes)")
    a = p.parse_args(argv)
    if a.fees and (a.all or a.smoke or a.proofs or a.status):
        p.error("use either fees or a mode")
    if len(set(a.fees)) != len(a.fees) or not set(a.fees) <= PARTS.keys():
        p.error("unknown or repeated fee")
    if a.json and (a.all or a.smoke or a.proofs or a.status):
        p.error("--json is for plans")
    if a.lean and (a.smoke or a.status or a.plan or a.json):
        p.error("--lean needs --proofs, --all or fees")
    if a.resume and not a.work:
        p.error("--resume needs the original --work DIR")
    if a.plan or a.json or not (a.all or a.smoke or a.fees):
        if a.work or a.jobs != 1 or (a.lean and not a.proofs):
            p.error("select a calculation before setting run options")
    return a


def main(argv=None):
    args = arguments(argv)
    if args.status:
        progress(args.status)
    elif args.proofs:
        preflight(args.lean, False)
    else:
        jobs = select(args.fees, args.smoke)
        if args.json:
            print(json.dumps(describe(jobs), indent=2))
        elif args.plan or not (args.all or args.smoke or args.fees):
            plan_text(jobs)
        else:
            physical(args, jobs)


if __name__ == "__main__":
    main()
