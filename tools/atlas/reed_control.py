"""Negative control: remove exactly one observation on bit 63 of a MIDDLE pass."""
from __future__ import annotations

from itertools import accumulate
from pathlib import Path
import platform
from struct import pack, unpack_from
import subprocess
import tempfile

from . import diadem, reed, reed_channel
from .store import require

ROOT = "n10"
KEY = "n10Gate1"


def last():
    prior = reed_channel.read(reed.appendix(ROOT,0),64)
    b = reed_channel.read(reed.appendix(ROOT,1),64)
    code,g,args = reed.prepare(KEY)
    require(g.endswith(prior+b) and args==["g","79","67","0","-","-"],
            "Reed control pass")
    n, = unpack_from("<I",b)
    require(n==10, "Reed last-day set")
    slots = list(accumulate(unpack_from("<10I",b,4)))
    fields = [(3800+i%512,3040-(i>>9)%256,i>>17) for i in slots]
    require(fields==[(x,h,tag) for tag in (5,6) for h in range(3010+tag,3013,-1)
                     for x in (3895,3896)],"Reed last slots")
    # Delete the last delta from the t=78 row. Neither the preceding
    # screen nor any row read on steps 1..78 changes.
    shorter = pack("<I",n-1)+b[4:4*n]+b[4*n+4:]
    require(reed_channel.shape(shorter,64)+1==reed_channel.shape(b,64),
            "Reed deletion")
    return code,g[:-len(b)]+shorter,args,fields


def challenge(report):
    require(platform.system()=="Linux" and platform.machine()=="x86_64",
            "Reed requires Linux x86-64")
    code,grid,args,fields = last()
    with tempfile.TemporaryDirectory(prefix="reed-control-") as temp:
        p = Path(temp).resolve()
        exe = str(p/"check")
        (p/"g").write_bytes(grid)
        subprocess.run(["g++",*diadem.FLAGS,"-x","c++","-","-o",exe],input=code,
                       cwd=p,timeout=240,check=True)
        result = subprocess.run(["prlimit","--as=5500000000","--fsize=20000000",
                                 "--",exe,*args],cwd=p,capture_output=True,timeout=1200)
        require(result.returncode==4 and result.stderr==b"Reed missing parent\n"
                and not (p/"fin").exists() and
                result.stdout==b"".join(report.splitlines(keepends=True)[:78]),
                "Reed damaged set not detected")
    print("Rejected",KEY,"on update 79 after deleting",fields[-1],"on update 78")


if __name__=="__main__":
    challenge(reed.read(KEY,reed.index()[KEY])[0])
