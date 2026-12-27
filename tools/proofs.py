"""Deterministically emit then type-check the finite price argument."""
import re
import subprocess

from .prices import read_ledger
from .towpath import ROOT, certificate, require, sha


def chapter():
    graph = read_ledger()["monitor"]["proof"]
    s = (ROOT / "lean/Template.txt").read_bytes().decode()
    s = s.replace("%%PAY%%", str(graph["pay"]))
    s = s.replace("%%EDGES%%", ",\n  ".join(str(tuple(x)) for x in graph["edges"]))
    prints = ["#print axioms " + a for a in re.findall(r"^theorem (\w+)", s, re.M)]
    return s.replace("%%PRINT%%", "\n".join(prints)).encode()


def check_files(lean=None):
    result = {}
    folder = ROOT / "lean"
    require(chapter() == (folder / "Chapter.lean").read_bytes(), "Lean ledger drift")
    require(sha((folder / "Towpath.lean").read_bytes()) == certificate()["files"]["Towpath.lean"],
            "Lean case drift")
    for name in ("Towpath", "Chapter"):
        f = folder / (name + ".lean")
        s = f.read_text(encoding="utf-8")
        names = re.findall(r"^theorem (\w+)", s, re.M)
        require(names and re.findall(r"^#print axioms (\w+)", s, re.M) == names,
                "all theorem dependencies")
        require(not re.search(r"\b(axiom|sorry|admit|native_decide|unsafe)\b",s), "proof escapes")
        result[name] = names
        if not lean:
            continue
        proc = subprocess.run([lean, "-j3", "-DwarningAsError=true", f],
                              capture_output=True, timeout=180, text=True, encoding="utf8")
        require(not proc.returncode and not proc.stderr, proc.stderr + proc.stdout)
        lines = proc.stdout.splitlines()
        require(len(names) == len(lines), "declaration count")
        for label, audit in zip(names,lines):
            key = f"'{name}.{label}' "
            require(audit.startswith(key), "unexpected declaration " + audit)
            proof = audit[len(key):]
            if proof == "does not depend on any axioms":
                continue
            m = re.fullmatch(r"depends on axioms: \[(.*)\]",proof)
            require(m and set(m[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"},
                    "unexpected dependency " + audit)
    return result
