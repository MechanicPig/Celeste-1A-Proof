"""Check that the critical 7 inlet and one-cell damage are detectable.

Invoke with "python -m tools.atlas.perturb7". Failure is evidence here only
if the exact violation, date and multiplicity of the alarm all match.
"""
from pathlib import Path
import os
import platform
import struct
import subprocess
import tempfile

from .chain import certificate
from .store import require,manifests,raw,sha
from .perturb12 import edit


def erase(data,expected):
    k=0
    slots=[]
    while k<len(data):
        n=struct.unpack_from("<I",data,k)[0]
        slots.append((n,k))
        k+=4*(n+1)
    require(k==len(data) and len(slots)==89 and slots[0]==(68,0) and
            slots[-2][0]==51 and not slots[-1][0],"wrong payment window")
    n,addr=slots[-2]
    lost=struct.unpack_from("<I",data,addr+4)[0]
    updated=data[:addr]+struct.pack("<I",n-1)+data[addr+8:]
    require([sha(data),sha(updated),lost]==expected,"changed wrong allowance")
    return updated


def controls():
    neg=certificate("derrick7")["negative"]
    tasks=manifests()["derrick7"]["tasks"]
    for k,tick,bit,count in (("chip",89,1,842),("attack",89,0,1),("westLoan",88,0,1)):
        test=neg[k]
        job=tasks[test["owner"]]
        tables={t:raw(ref) for t,ref in job["inputs"].items()}
        code=raw(job["kernel"]).decode()
        if k=="chip":
            tables["test"]=erase(tables["test"],test["mutation"])
        elif k=="attack":
            code=edit(edit(code,"for(int t:{0}){","for(int t:{0,1}){"),
                      "a.attack=17;","a.attack=a.extra=a.i2=18;a.hop=1;a.refund=12;")
        else:
            code=edit(code,"a.wr[i]=(inlet&&x>=90)?HI:0;","a.wr[i]=inlet?HI:0;")
            require(code.encode()==raw(tasks["pivotW"]["kernel"]),"predecessor drift")
        target=f"failed clearance {tick} {bit} {count}"
        require([sha(z) for z in (code.encode(),tables["g"],tables["keep"])]==
                [test["code"],test["grid"],test["seed"]] and
                job["args"]==["g","89","67","0","test" if bit else "-","keep"] and
                test["outcome"]==[5,target],"wrong experiment "+k)
        yield k,code,tables,job["args"],target


def run():
    require(platform.system()=="Linux" and platform.machine()=="x86_64","Linux x86-64")
    for k,source,tables,args,expected in controls():
        with tempfile.TemporaryDirectory(prefix="calibration-") as tmp:
            path=Path(tmp)
            for label,data in tables.items():
                require(label in {"g","keep","test"},"unexpected input")
                (path/label).write_bytes(data)
            file=path/"adverse.cc"
            exe=path/"statement"
            file.write_bytes(source.encode())
            subprocess.run(["g++","-std=c++20","-O3","-msse4.1","-Wall","-Wextra","-Werror",
                            str(file),"-o",str(exe)],cwd=tmp,check=True,timeout=240)
            result=subprocess.run(["prlimit","--as=14800000000","--",str(exe),*args],cwd=tmp,
                                  env={**os.environ,"MALLOC_ARENA_MAX":"6"},timeout=2400,
                                  input=b"",capture_output=True)
            require(result.returncode==5 and result.stderr.decode().strip()==expected,
                    "did not report "+expected)
            print(k,result.returncode,expected,flush=True)
    print("OK perturb7 3")


if __name__=="__main__":
    run()
