"""Local replay records. A cached calculation is not a fresh calculation.

A report lists commands, markers and log hashes, never a fabricated proof.
Use an empty directory to reproduce somebody else's run. Resume is for
one's OWN interrupted computation and requires the exact same input tree.
"""
from contextlib import contextmanager
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time

from .atlas.network import networks, pathkey, transfer
from .replay_plan import describe
from .towpath import ROOT, require, sha


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def as_bytes(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode("utf8")


def read(f):
    require(not f.is_symlink() and f.is_file(), "missing local record: " + f.name)
    return json.loads(f.read_bytes())


def record(f, data):
    """Publish once, only when complete. No overwrites on interruption."""
    with tempfile.TemporaryDirectory(dir=f.parent) as d:
        temp = Path(d)/"pending"
        temp.write_bytes(as_bytes(data) + b"\n")
        os.link(temp, f)


def file_hash(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def sources(root=ROOT):
    """Binary contents, including all intermediate contracts and generator sources."""
    files = list(root.glob("*.py"))
    for d in ("data", "derivations", "lean", "networks", "packages", "tables",
              "cases", "tools", "tests"):
        require((root/d).is_dir() and not (root/d).is_symlink(), "code/input root: " + d)
        for f in (root/d).rglob("*"):
            if "__pycache__" in f.parts or f.suffix in (".pyc", ".pyo"):
                continue
            require(not f.is_symlink(), "symlink in evidence")
            if f.is_file():
                files.append(f)
    require(all(not f.is_symlink() for f in files), "symlink in code")
    return sha(as_bytes({f.relative_to(root).as_posix(): file_hash(f) for f in files}))


def tool(name, *args):
    path = shutil.which(name)
    require(path is not None, "not found: " + name)
    out = subprocess.check_output([path, *args], stderr=subprocess.STDOUT, timeout=60)
    return [file_hash(Path(path)), out.decode("utf8").strip().splitlines()[0]]


def environment():
    require(platform.system() == "Linux" and platform.machine() == "x86_64",
            "C++ reproduction requires Linux x86-64")
    return {"machine": platform.machine(), "libc": list(platform.libc_ver()),
            "python": [sys.version, file_hash(Path(sys.executable))],
            "compiler": tool("g++", "-dumpfullversion"), "prlimit": tool("prlimit", "--version"),
            "cxx_environment": {k: os.environ[k] for k in sorted(os.environ)
                                if k.startswith(("OMP_", "GOMP_")) and k in (
                                    "OMP_THREAD_LIMIT", "OMP_NUM_THREADS", "OMP_DYNAMIC",
                                    "OMP_STACKSIZE", "GOMP_STACKSIZE")}}


def contract(jobs, lean, smoke):
    return {"schema": 1, "input": sources(), "plan": describe(jobs), "smoke": smoke,
            "lean": tool(lean, "--version") if lean else None, "tools": environment()}


@contextmanager
def workspace(directory, seal, resume):
    """Work directory and compressed producers are private to this invocation."""
    import fcntl
    d = directory.resolve()
    require(not directory.is_symlink() and
            (ROOT not in d.parents or (ROOT/"build") in d.parents),
            "place work outside the checkout or in build/RUN")
    target = d/"plan.json"
    if not resume:
        d.mkdir(parents=True, exist_ok=False)
    require(d.is_dir() and not (d/"owner").is_symlink(), "not a workspace")
    with (d/"owner").open("a+b") as owner:
        fcntl.flock(owner, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if resume:
            require(as_bytes(read(target)) == as_bytes(seal),
                    "plan, environment or sources changed; use a new directory")
        else:
            record(target, seal)
        for folder in ("logs", "done", "cache"):
            p = d/folder
            p.mkdir(exist_ok=True)
            require(p.is_dir() and not p.is_symlink(), "work directory")
        yield d


def inspected(log, job):
    require(log.is_file() and not log.is_symlink(), "missing output log: " + job.name)
    rows = log.read_bytes().decode("utf8").splitlines()
    require(rows and rows[-1] == job.last and rows.count(job.last) == 1,
            "missing or duplicate final marker: " + job.name)
    if job.kind == "more":
        found = [s for row in rows for s in job.stamps if row.startswith(s + " ")]
        require(tuple(found) == job.stamps, "auxiliary sequence: " + job.name)
    else:
        markers = [s for s in rows if s.startswith(("Rebuilt ", "Compared ",
                                                    "Verified ", "verified "))]
        require(len(markers) == len(job.stamps) and
                all(s.startswith(match + " ") for s, match in zip(markers, job.stamps)),
                "incorrect result markers: " + job.name)
        supplied = [s for s in rows if s.startswith("Supplied ")]
        require(supplied == ["Supplied " + job.group + " " + k for k in job.supplied],
                "incorrect ancestor list: " + job.name)
    return file_hash(log)


def check_cached(run, jobs):
    """On resume read every previously accepted producer, not just the filename."""
    sources_by_group = networks()
    seen = set()
    size = 0
    for j in jobs:
        if j.kind != "flow":
            continue
        for spec in sources_by_group[j.group]["jobs"][j.key]["outputs"].values():
            f = run/"cache"/j.group/pathkey(spec)
            if (f, spec["size"]) in seen:
                continue
            require(f.is_file() and not f.is_symlink() and not f.parent.is_symlink(),
                    "missing or linked cache: " + j.name)
            with gzip.open(f, "rb") as src:
                transfer(src, None, spec)
            size += spec["size"]
            seen.add((f, spec["size"]))
    return len(seen), size


def ticket_name(run, job):
    return run/"done"/(job.name + ".json")


def restore(run, key, jobs):
    """No partial log or data file can turn an unfinished run into a success."""
    known = set()
    completed = {f.name for f in (run/"done").iterdir() if not f.is_dir()}
    for j in jobs:
        f = ticket_name(run, j)
        require(not f.is_symlink(), "linked record")
        if f.name not in completed:
            continue
        data = read(f)
        require(data["job"] == j.name and data["key"] == key and data["returncode"] == 0,
                "foreign or failed result: " + j.name)
        require(set(j.needs) <= known, "missing prerequisite: " + j.name)
        name = data["log"]
        require(re.fullmatch(re.escape(j.name) + r"\.[A-Za-z0-9_-]+\.log", name),
                "unrecognised log")
        require(data["digest"] == inspected(run/"logs"/name, j), "altered log: " + j.name)
        known.add(j.name)
    require(completed ==
            {k + ".json" for k in known}, "unexpected tickets")
    return known


def launch(job, run, key):
    cmd = list(job.command)
    if job.kind == "flow":
        p = run/"cache"/job.group
        require(not p.is_symlink(), "linked cache")
        cmd[-1] = str(p)
    with tempfile.NamedTemporaryFile(dir=run/"logs", prefix=job.name+".", suffix=".log",
                                     delete=False) as out:
        log = Path(out.name)
        stamp = {"key": key, "job": job.name, "log": log.name, "started": now()}
        started = time.monotonic()
        rc = subprocess.call([sys.executable, "-B", "-u", *cmd], cwd=ROOT,
                             stdout=out, stderr=subprocess.STDOUT)
    stamp.update(returncode=rc, finished=now(), elapsed=round(time.monotonic()-started, 2))
    try:
        require(rc == 0, f"exit {rc} in {job.name}")
        stamp["digest"] = inspected(log, job)
    except Exception as exc:
        record(log.with_suffix(".failed.json"), stamp)
        raise RuntimeError(f"see {log}: {exc}") from exc
    record(ticket_name(run, job), stamp)
    return stamp


def reconcile(run, key, jobs):
    finished = restore(run, key, jobs)
    n, size = check_cached(run, [j for j in jobs if j.name in finished])
    print(f"Validated {len(finished)} tickets and {n} distinct cache files "
          f"({size} bytes before compression).", flush=True)
    return finished


def close_book(run, contract_data, jobs, previous, preflight):
    require(sources() == contract_data["input"], "tree changed during run")
    require(as_bytes(read(run/"plan.json")) == as_bytes(contract_data), "plan changed")
    key = sha(as_bytes(contract_data))
    complete = reconcile(run, key, jobs)
    require(complete == {j.name for j in jobs}, "incomplete run")
    saved = [read(ticket_name(run, j)) for j in jobs]
    leftovers = sorted({f.name for f in (run/"logs").glob("*.log")} -
                       {doc["log"] for doc in saved})
    report = {"plan": key, "input": contract_data["input"], "finished": now(),
              "receipts": saved, "other_attempts": leftovers, "preflight": preflight,
              "reused": sorted(previous), "fresh": sorted(complete - previous),
              "scope": {k: v for k, v in contract_data["plan"].items() if k != "jobs"}}
    # Keep earlier reports intact even for a later successful resume.
    serial = time.time_ns()
    f = run/f"report-{serial}.json"
    record(f, report)
    if leftovers:
        print(f"ATTENTION: {len(leftovers)} other attempts kept in logs; review before citing.")
    return f
