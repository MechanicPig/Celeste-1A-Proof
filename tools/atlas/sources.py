"""Bind local source references without distributing the game or its patches.

No network access. This checks identity, NOT the interpretation of C#.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import re

from .chain import certificate, doc
from .store import location, require, sha

IDENTITY = "62655866e576f82f19cea07a5529a4aba99c268e0b2b0fe794a51765c8eeae53"
TWEEN = "dd8bf317a19e397f8cbd0b2a87265b761497662d23880ecac3d59c90e19905eb"
LINK = re.compile(rb"(?<![0-9a-f])[0-9a-f]{64}(?![0-9a-f])")


def index():
    name = "data/source-index.json"
    require(sha(location(name).read_bytes()) == IDENTITY, "source index changed")
    table = doc(name)
    require(all(re.fullmatch(r"(Celeste|Monocle|Patches)/\w+\.cs", k) for k in table),
            "source basename")
    require(len({h for h, _ in table.values()}) == len(table), "duplicate source")
    return table


def references(table):
    cited = defaultdict(set)
    for k in doc("data/studies.json"):
        for f in location("derivations/" + k + "/README.md").parent.glob("*.json"):
            for digest in set(LINK.findall(f.read_bytes())):
                cited[digest.decode()].add(k)
    for name, (h, studies) in table.items():
        require(studies and sorted(cited[h]) == studies, "reference mismatch: " + name)
    return len({k for _, studies in table.values() for k in studies}), sum(
        len(names) for _, names in table.values())


def check():
    table = index()
    require(Counter(s.split("/")[0] for s in table) ==
            {"Celeste": 53, "Monocle": 14, "Patches": 12}, "version population")
    studies, links = references(table)
    require((studies, links) == (90, 808), "reference census")
    for k, h in certificate("isthmus")["clock"]["hashes"].items():
        require(table[k][0] == h, "camera source")
    for name, h, tags in certificate("knot9")["timing"]["source"]:
        path = ("Monocle" if name == "Coroutine.cs" else "Celeste") + "/" + name
        require(table[path][0] == h and tags == sorted(set(tags)), "flight source")
    return len(table), studies, links


def local(table, game=None, patches=None):
    """Only read the supplied source roots, never infer an install directory."""
    checked = {}
    errors = []
    for name, (digest, _) in table.items():
        parent, leaf = name.split("/")
        root = patches if parent == "Patches" else game
        if root is None:
            continue
        f = (root if parent == "Patches" else root/parent)/leaf
        if f.is_symlink() or not f.is_file():
            errors.append("not a regular file: " + name)
        elif sha(f.read_bytes()) != digest:
            errors.append("different bytes: " + name)
        else:
            checked[name] = f
    require(not errors, "source comparison:\n" + "\n".join(errors))
    return checked


def stoppers(game):
    """One additional negative-source scan in this specific reference build."""
    folder = game/"Celeste"
    files = list(folder.glob("*.cs"))
    require(len(files) == 595 and all(f.is_file() and not f.is_symlink() for f in files),
            "reference scan requires the full 595-file Celeste source directory")
    writes = sorted(f.stem for f in files if ".TimerStopped = true;" in
                    f.read_text(encoding="utf-8-sig"))
    require(writes == certificate("isthmus")["clock"]["stoppers"], "timer stop survey")
    return writes


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--game", type=Path, help="source root containing Celeste and Monocle")
    p.add_argument("--patches", type=Path, help="Everest Patches directory")
    p.add_argument("--scan", action="store_true", help="repeat version-specific timer scan")
    args = p.parse_args()
    if args.scan and not args.game:
        p.error("--scan needs --game")
    n, studies, links = check()
    print("Index:", n, "source files,", studies, "studies,", links, "digest references")
    if not (args.game or args.patches):
        print("Index only. No local source files compared.")
        return
    # Tween is a new check for the respawn timer, not one of the historical references.
    checked = local({**index(), "Monocle/Tween.cs": [TWEEN, []]}, args.game, args.patches)
    if args.scan:
        print("TimerStopped:", *stoppers(args.game))
    print("Compared bytes:", len(checked), "of", n+1,
          "(including Tween if --game; not a proof of semantics)")


if __name__ == "__main__":
    main()
