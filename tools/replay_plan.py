"""One inventory for the nine *conditional* charges.

A row owns a replay obligation, not a term to add to the lower bound.
Compiled jobs, optional checks and human obligations are deliberately separate.
"""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
import re

from . import towpath as tow
from .atlas.network import networks, order
from .atlas.store import manifests, raw, require


@dataclass(frozen=True)
class Part:
    guide: str
    audit: str = ""
    flow: str = ""
    more: str = ""
    towpath: bool = False


PARTS = {
    "627": Part("opening", "iris1", "prism2 helix3 lamina skylift4 shatter3b gable4"),
    "319": Part("socket", "linchpin6 casement6", "escapement5 dovetail5 casement6"),
    "396": Part("locks", "", "ridge6c portico6 vault6 quarry6 chicane6c foundry6 "
                "strake6a arbor6 watershed6"),
    "379": Part("viaduct", "derrick7 ramp8", "viaduct8 gondola8 wafer8",
                "perturb7 beam8 crossing8"),
    "209": Part("shaft", "balcony9 cam9 harbor9", towpath=True),
    "210": Part("crystal", "archway10", more="spool10"),
    "179": Part("tower", "harp11 vernier11", more="frozen11"),
    "305": Part("chamber", "oriel12 needle12a", "cleft12 slalom12 gantry12a", "perturb12"),
    "47": Part("crest", "mull", "passage"),
}
# Label at the final line of each executable, number of subsidiary cases.
MORE = {
    "perturb7": ("perturb7", 3), "beam8": ("beam8", 2), "crossing8": ("aqueduct", 6),
    "spool10": ("hem", 3), "frozen11": ("frozen11", 2), "perturb12": ("perturb12", 13),
}
SMOKE = ("audit.archway10.low", "flow.chicane6c.top", "tow.reservelow")
FULL = {"audit": 310, "flow": 387, "tow": 71, "more": 6}
KINDS = tuple(FULL)
COUNTS = dict(zip(PARTS, (102, 37, 184, 73, 179, 13, 37, 142, 7), strict=True))


@dataclass(frozen=True)
class Job:
    fee: str
    kind: str
    group: str
    key: str
    command: tuple
    last: str
    stamps: tuple = ()
    needs: tuple = ()           # executable order / producers, not a proof of sufficiency
    supplied: tuple = ()        # only Flow: already rebuilt ancestors expected in stdout
    slots: int = 28

    @property
    def name(self):
        return ".".join(t for t in (self.kind, self.group, self.key) if t)

    def describe(self):
        return {"id": self.name, "fee": self.fee, "command": list(self.command),
                "after": list(self.needs), "slots": self.slots, "markers": list(self.stamps),
                "last": self.last, "supplies": list(self.supplied)}


def peak(log):
    """Scheduling hint only. Never used to accept, reject or omit a state."""
    words = (line.split() for line in log.splitlines() if line[:1].isdigit())
    return max((max(map(int, a[1:5])) for a in words
                if len(a) >= 5 and all(x.isdigit() for x in a[1:5])), default=0)


def space(group, key, log, flow=False):
    # Approximate relative weights for a 28-part bin, NOT RSS upper bounds.
    # Finer reverse passes, multiresolution ledgers and dense equal-cost ties
    # often have much larger working sets than suggested by a single row.
    if group == "archway10" and key.endswith("b"):
        return 28
    if group == "passage":
        return 12 if key == "extended" else 5
    if group == "mull":
        return 16
    if group in ("prism2", "lamina", "helix3"):
        return 28 if key in ("s0", "tilt3b", "x2", "b89", "c89") else 21
    if group == "gable4":
        return 24 if key.startswith("north") or key.endswith("4b") else 12
    if group == "ridge6c":
        return 17
    n = peak(log)
    if not n:
        return 28
    base = 6 if flow else 5
    return min(28, base + n // (535000 if flow else 590000))


def executable_groups(parts, field, expected):
    groups = [k for p in parts.values() for k in getattr(p, field).split()]
    require(len(groups) == len(set(groups)) and set(groups) == set(expected),
            "unassigned or duplicate group: " + field)


def plan_order(jobs):
    """Stable topological sort; catch missing/duplicate producers and cycles."""
    by_id = {j.name: j for j in jobs}
    require(len(by_id) == len(jobs), "duplicate replay")
    done, active = {}, set()

    def visit(k):
        if k in done:
            return
        require(k in by_id and k not in active, "missing or cyclic dependency: " + k)
        active.add(k)
        j = by_id[k]
        for parent in j.needs:
            visit(parent)
        done[k] = j
        active.remove(k)

    for name in by_id:
        visit(name)
    return tuple(done.values())


def audit_job(fee, g, k, item):
    needs = []
    for name in item.get("requires", []):
        ref = name if "/" in name else g + "/" + name
        needs.append("audit." + ref.replace("/", "."))
    stamp = f"Verified {g} {k} {item['ledger']['id']}"
    return Job(fee, "audit", g, k, ("audit.py", g, k), f"OK {g} 1", (stamp,),
               tuple(needs), slots=space(g, k, raw(item["ledger"])))


def flow_job(fee, g, k, jobs):
    item = jobs[k]
    stamps = [f"Compared {g} {k} {side} {p['ledger']['id']}"
              for side, p in item["programs"].items()]
    stamps.append(f"Rebuilt {g} {k}")
    earlier = tuple(order(jobs, [k])[:-1])
    require(all(jobs[p]["outputs"] for p in earlier), "flow parent without output")
    needs = tuple("flow." + g + "." + p for p in earlier)
    return Job(fee, "flow", g, k, ("flow.py", g, k, "--cache", "cache/" + g),
               f"OK {g} 1", tuple(stamps), needs, earlier,
               space(g, k, raw(item["programs"]["source"]["ledger"]), True))


def tow_job(fee, k, issuers):
    c = tow.certificate()["coverage"]
    task = tow.docket(k)
    group = tow.group_for(k)
    from_jobs = []
    if group:
        from_jobs.extend(c["buyers"][group][0].split("@")[0].split("+"))
        if not k.startswith("post"):
            from_jobs.append("post" + group)
    elif k in tow.GATES or k in c["issuer"]:
        from_jobs.extend(("dockA", "pulseI", "pulseR"))
    elif k == "ride1":
        from_jobs.extend("post" + g for g in c["buyers"])
    elif k == "reservewide":
        from_jobs.append("canalC")
    if task["previous"]:
        from_jobs.append(issuers[task["previous"][0]])
    needs = tuple("tow." + p for p in dict.fromkeys(from_jobs))
    stamp = f"verified {k} {task['ledger']}"
    return Job(fee, "tow", "", k, ("reproduce.py", k),
               "OK: 1 fixed computations. Not a gameplay result.", (stamp,), needs,
               slots=space("tow", k, tow.trace(k)))


def extra_job(fee, k):
    tag, n = MORE[k]
    cmd = ("-m", "tools.atlas." + k)
    if k == "perturb12":
        cmd += ("--all",)
    if k == "perturb12":
        from .atlas.perturb12 import plans
        stamps = tuple("Counterfactual " + test[0] for test in plans())
    elif k == "perturb7":
        stamps = tuple(name + " 5" for name in ("chip", "attack", "westLoan"))
    elif k == "beam8":
        stamps = ("Gate 0", "Gate 1")
    else:
        lanes = {"crossing8": "east noClock all main retained reset",
                 "frozen11": "wide respawn", "spool10": "A W I"}
        stamps = tuple("Verified " + name for name in lanes[k].split())
    require(n == len(stamps), "incomplete auxiliary entry")
    return Job(fee, "more", "", k, cmd, f"OK {tag} {n}", stamps)


@lru_cache(maxsize=1)
def inventory():
    audits, flows = manifests(), networks()
    executable_groups(PARTS, "audit", audits)
    executable_groups(PARTS, "flow", flows)
    executable_groups(PARTS, "more", MORE)
    require(len(tow.names()) == len(set(tow.names())) == 71, "Towpath population")
    issuers = {}
    for k in tow.names():
        proposed = tow.docket(k)["proposed"]
        if proposed:
            require(proposed[0] not in issuers, "duplicate proposal")
            issuers[proposed[0]] = k
    jobs = []
    for fee, part in PARTS.items():
        for g in part.audit.split():
            jobs.extend(audit_job(fee, g, k, j) for k, j in audits[g]["tasks"].items())
        for g in part.flow.split():
            net = flows[g]["jobs"]
            jobs.extend(flow_job(fee, g, k, net) for k in order(net, list(net)))
        if part.towpath:
            jobs.extend(tow_job(fee, k, issuers) for k in tow.names())
        jobs.extend(extra_job(fee, k) for k in part.more.split())
    require(Counter(j.kind for j in jobs) == FULL, "controller census")
    require(Counter(j.fee for j in jobs) == COUNTS, "per-price census")
    require(sum(len(j.stamps)-1 for j in jobs if j.kind == "flow") == 533,
            "flow source/audit census")
    for j in jobs:
        require(1 <= j.slots <= 28 and re.fullmatch(r"[-a-zA-Z0-9_.]+", j.name)
                and ".." not in j.name, "job identity")
    return plan_order(jobs)


def select(fees=(), smoke=False):
    require(len(set(fees)) == len(fees) and set(fees) <= PARTS.keys(), "bad fee selection")
    require(not (smoke and fees), "smoke or prices")
    if smoke:
        by_id = {j.name: j for j in inventory()}
        return plan_order([by_id[k] for k in SMOKE])
    return plan_order([j for j in inventory() if not fees or j.fee in fees])


def counts(jobs):
    stats = Counter(j.kind for j in jobs)
    return {k: stats[k] for k in KINDS}


def describe(jobs):
    return {"parts": {fee: {"read": "book/" + p.guide + ".md", **counts(group)}
                      for fee, p in PARTS.items() if (group := [j for j in jobs if j.fee == fee])},
            "controllers": counts(jobs), "runs": len(jobs),
            "flow_programs": sum(len(j.stamps)-1 for j in jobs if j.kind == "flow"),
            "auxiliary_cases": sum(MORE[j.key][1] for j in jobs if j.kind == "more"),
            "jobs": [j.describe() for j in jobs]}
