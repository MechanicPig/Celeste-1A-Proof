"""Scalar report format and the reversible per-process counter offset."""
from __future__ import annotations

from .store import require, sha

COLUMNS = ["Cleared","red","tainted","support","terminal"]


def summary(text):
    words = text.split()
    require(words[::2] == COLUMNS and len(words) == 10, "summary shape")
    out = dict(zip(COLUMNS,map(int,words[1::2]),strict=True))
    require(min(out.values()) >= 0, "negative count")
    return out


def parse(raw, horizon, first=1, deliveries=None, sensors=None):
    lines=raw.decode("ascii").splitlines()
    require(lines and lines[-1].startswith("Cleared "), "trailing receipt")
    rows=[]
    for i,line in enumerate(lines[:-1],first):
        z=[int(v) for v in line.split()]
        require(len(z)==20 and z[0]==i, "bad daily record")
        if deliveries is None:
            require(not rows or rows[-1][4]==z[1], "state count mismatch")
        else:
            prev=rows[-1][4] if rows else 0
            require(prev<=z[1]<=prev+deliveries.get(i,0), "unfunded daily arrival")
        if sensors is not None:
            require(z[18]==sensors.get(i,0),"unfunded sensor day")
        counters=(15,16,17,19) if sensors is not None else range(15,20)
        require(not rows or all(rows[-1][k]<=z[k] for k in counters), "reversed counters")
        rows.append(z)
    require(rows and len(rows)==horizon, "wrong interval length")
    return rows,summary(lines[-1])


def render(rows,t):
    data="".join(" ".join(map(str,row))+" \n" for row in rows)
    return (data+" ".join(k+" "+str(t[k]) for k in COLUMNS)+"\n").encode("ascii")


def intervals(spec, receipt):
    """Recover the original stdout and verify its digest at each restart.

    Only columns 15..19 count cumulatively across the job. An internal cut
    serializes exactly one frontier; day d+1 reads the file made on day d.
    """
    steps=spec["split"]
    rows, t = parse(receipt,spec["days"])
    n=0
    link=None
    totals=dict.fromkeys(COLUMNS,0)
    chunks=[]
    for leg in steps:
        lo,hi = leg["lo"],leg["hi"]
        require(lo==n+1 and n<hi<=len(rows) and leg["source"]==link and
                bool(leg["to"])==(hi<len(rows)), "bad restart chain")
        require(leg["first"]==rows[n][1] and leg["last"]==rows[hi-1][4], "cut size")
        offset=rows[n-1][15:] if n else [0]*5
        batch=[row[:15]+[x-y for x,y in zip(row[15:],offset,strict=True)]
               for row in rows[n:hi]]
        require(set(leg["counts"])==set(COLUMNS) and min(leg["counts"].values())>=0,
                "restart counters")
        for k in COLUMNS:
            totals[k]+=leg["counts"][k]
        data=render(batch,leg["counts"])
        require(sha(data)==leg["receipt"], "restart receipt")
        chunks.append((leg,data))
        n,link=hi,leg["to"]
    require(n==len(rows) and t==totals and render(rows,t)==receipt,"combined receipt")
    return chunks
