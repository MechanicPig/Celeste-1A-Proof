"""Run the archived Lean statements in isolation, not the host harnesses."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from .store import ROOT, require, sha

BASE = "end52/End52.lean"


def library():
    return json.loads((ROOT/"data/kernels.json").read_bytes())


def inspect_source(k, record):
    f = ROOT/"derivations"/k
    raw = f.read_bytes()
    require(sha(raw)==record["source"], "proof changed: "+k)
    text = raw.decode("utf-8")
    require(text.count("#print axioms")==record["count"], "unexpected report "+k)
    require(not re.search(r"(?m)^\s*axiom\s|\b(sorry|admit|native_decide)\b",text), "escapes: "+k)
    return f


def kernel(k, record, lean, tmp):
    file = inspect_source(k, record)
    flags = ["-o",str(tmp/"End52.olean")] if k==BASE else []
    answer = subprocess.run([lean,"-j3","-DwarningAsError=true",*flags,str(file)],
                            cwd=ROOT,env={**os.environ,"LEAN_PATH":str(tmp)},
                            text=True, capture_output=True,encoding="utf-8")
    require(not answer.returncode and not answer.stderr, k+"\n"+answer.stdout+answer.stderr)
    report = answer.stdout.strip()+"\n"
    lines = report.splitlines()
    require(len(lines)==record["count"] and sha(report.encode())==record["report"],
            "kernel response changed "+k+"\n"+report[:400])
    for line in lines:
        require(re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: "
                             r"\[(?:(?:propext|Classical\.choice|Quot\.sound)(?:, )?)+\])",line),
                "unexpected dependency "+line)
    return len(lines)


def check(lean, part="", workers=2):
    all_files=library()
    chosen = {k for k in all_files if not part or k.split("/")[0] in part.split(",")}
    require(chosen and 1<=workers<=8,"empty or too many workers")
    if not lean:
        for k in chosen:
            inspect_source(k,all_files[k])
        return len(chosen),sum(all_files[k]["count"] for k in chosen)
    with tempfile.TemporaryDirectory(prefix="1a-lean-") as work:
        tmp = Path(work)
        base_count = kernel(BASE,all_files[BASE],lean,tmp)
        total = base_count if BASE in chosen else 0
        with ThreadPoolExecutor(max_workers=workers) as pool:
            tasks = {pool.submit(kernel,k,all_files[k],lean,tmp):k for k in sorted(chosen-{BASE})}
            for future in as_completed(tasks):
                n=future.result()
                total+=n
                print("Lean",tasks[future],n,flush=True)
    return len(chosen),total


if __name__ == "__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--lean",default="lean")
    a.add_argument("--only",default="",help="comma separated study IDs")
    a.add_argument("--workers",type=int,default=2)
    p=a.parse_args()
    print("Checked (files, dependency reports):",check(p.lean,p.only,p.workers))
