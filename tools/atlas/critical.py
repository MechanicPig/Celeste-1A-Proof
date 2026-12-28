"""Controls on the lower shaft, the height labels, and the stationary shadow."""
import os
import struct
import subprocess

from .chain import certificate
from .shaft_entry import receipts, auditS
from .store import require, sha, raw


def adverse():
    return certificate("gable4")["tests"][1]


def omission():
    layers=list(receipts(24))
    narrow=[v for v in layers[-1] if not (v[0]==22 and v[3]>0)]
    require(len(narrow)<len(layers[-1]),"empty defect")
    try:
        auditS(layers[-2],narrow,24,6)
    except ValueError as e:
        message=list(e.args[0])
        require(message==adverse()["shortened"] and message[:3]==["shaft omission",6,22],
                "wrong shaft counterexample")
        return message
    require(False,"undetected admission loss")


def changed(source):
    old=b'if(!a.ext[0]){unchangedHits++;return;}'
    new=b'if(!a.ext[0]){cerr<<"stationary "<<day<<"\\n";exit(6);}'
    require(source.count(old)==1,"lost stationary guard")
    probe=source.replace(old,new)
    require(sha(probe)==adverse()["paired"][0],"wrong stationary mutation")
    return probe


def damage(fees,whole=True):
    # Original 4-D assignment z[1] modifies the entire t=1 slice.
    # Never mutate a word on t=0 (already at the terminal height).
    size=31*13*144
    page=4*size
    require(len(fees)==49*page and struct.unpack_from("<i",fees,page)[0]==542999 and
            fees[:page]==struct.pack("<i",547000)*size, "original table required")
    amount=size if whole else 1
    return fees[:page]+struct.pack("<i",547000)*amount+fees[page+4*amount:]


def negative(key,exe,work,program):
    args=program["args"]
    field=raw(program["kernel"])
    if key=="chart":
        target=adverse()["fee"]
        require(sha(field)==target[0] and args==["links","chart","1"],"height checker")
        fees=(work/"chart").read_bytes()
        require(sha(fees)==certificate("gable4")["height"]["table"],"table identity")
        for name,whole in (("shift",True),("one",False)):
            with (work/name).open("xb") as dest:
                dest.write(damage(fees,whole))
        queries=[["links",name,"1"] for name in ("shift","one")]
    else:
        require(key=="five" and args==["cells","chart","ports","51","62","74","0","0","1"]
                and not program.get("flags"),"wrong slice")
        target=adverse()["paired"]
        src=work/"probe.cc"
        exe=work/"probe"
        src.write_bytes(changed(field))
        subprocess.run(["g++","-std=c++20","-O3","-msse4.1","-Wall","-Wextra","-Werror",
                        str(src),"-o",str(exe)],check=True,cwd=work,timeout=240)
        queries=[args]
    expected=[9,"debt 1 0 0"] if key=="chart" else [6,"stationary 74"]
    for query in queries:
        q=subprocess.run(["prlimit","--as=14800000000","--",str(exe),*query],input=b"",cwd=work,
                         capture_output=True,env={**os.environ,"MALLOC_ARENA_MAX":"6"},timeout=2400)
        require([q.returncode,q.stderr.decode().strip()]==target[1:]==expected,
                "control did not find "+expected[1])
        print("Rejected control",key,query[1],*expected,flush=True)
