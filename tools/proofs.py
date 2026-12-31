"""Deterministically emit then type-check the finite price argument."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from .atlas.proofs import inspect_source, library
from .atlas import shadow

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
    with tempfile.TemporaryDirectory(prefix='1a-conditional-') as directory:
        return compile_all(lean, Path(directory))


def compile_all(lean, tmp):
    result = {}
    folder = ROOT / "lean"
    require(chapter() == (folder / "Chapter.lean").read_bytes(), "Lean ledger drift")
    require(sha((folder / "Towpath.lean").read_bytes()) == certificate()["files"]["Towpath.lean"],
            "Lean case drift")
    require(sha((folder/'West.lean').read_bytes()) ==
            '1c9d63a49afd68d29a01d9c21d4c20e0970d25f67f2fb1f0104e9582197203ca',
            'changed west corollary')
    require(shadow.source() == (folder/'Shadow.lean').read_bytes(), "Lean phase drift")
    require(sha((folder/'Pier.lean').read_bytes()) ==
            '6b7a57eb4947a2c43d435da05f21b856a1f759421633f80e7adfd55c9b17d24c',
            'changed Pier corollary')
    require(sha((folder/'Rise.lean').read_bytes()) ==
            '7426a930e075f90b7d88b88dfe451864a4029113ee92878f017c8fdbc15ddc68',
            'changed Rise corollary')
    require(sha((folder/'Skew.lean').read_bytes()) ==
            '90d4b7e6accc3500bae293eceefe863030c9550cfe1646877d54d77440b3f799',
            'changed Skew corollary')
    require(sha((folder/'Sill.lean').read_bytes()) ==
            '84d1e8f0f69662b792dd74e7f55673c44fa8c0501598a873f01d410e57ffd994',
            'changed Sill corollary')
    require(sha((folder/'Arch.lean').read_bytes()) ==
            '15fcfdf53ac1b3e26d879dcc6ab15c8fd16953542df70567022c61aa9cf1f6d7',
            'changed Arch corollary')
    require(sha((folder/'Relay.lean').read_bytes()) ==
            'aafc7fc5972583963e1a8a762b3c0f36bb66d058023961474fa338b7f22663c1',
            'changed Relay corollary')
    require(sha((folder/'Fret.lean').read_bytes()) ==
            '9baa76bf7ffeafa5327affe08518310c044a25e6d57e1705630f3710fcb87f3a',
            'changed Fret corollary')
    require(sha((folder/'Weir.lean').read_bytes()) ==
            '2e0d86aa383d09c423c4e7f33d1f6a5d54b995465961bdfdd722a785cd29a8dc',
            'changed Weir corollary')
    require(sha((folder/'Plumb.lean').read_bytes()) ==
            '2f74ce833953594ef2174b448798f50d61147397479f7bc78c4fbf1ef79ba01c',
            'changed Plumb corollary')
    require(sha((folder/'Span.lean').read_bytes()) ==
            '69d38a22ac2d809aaf50645342bd13bd849befd4730a8f0e847e1d603b739e08',
            'changed Span corollary')
    require(sha((folder/'Ford.lean').read_bytes()) ==
            '378e93d78f7381e43e2ff1c028c7af402e68f754ae6bea645245fbd1f89fd4a1',
            'changed Ford corollary')
    require(sha((folder/'Vault.lean').read_bytes()) ==
            'bd4a5609f25135562208e8cc7e4e3ad7c501e1e7533ae5914c59b26b46f8ac7e',
            'changed Vault corollary')
    require(sha((folder/'Chime.lean').read_bytes()) ==
            '73ee3775697cf685b8e7151dd05f0665e8fdb9db5478be9eaa08d90af187444c',
            'changed Chime corollary')
    require(sha((folder/'Shoal.lean').read_bytes()) ==
            'b36d2a7edfb9d8a4d3366f3eff35ce9457915d7c923f8f269271471c84a937c8',
            'changed Shoal corollary')
    require(sha((folder/'Dory.lean').read_bytes()) ==
            '3e346e3f64fcadea869723ef1bfc4272f101c6eb253929821807b4362c91df59',
            'changed Dory corollary')
    require(sha((folder/'Keel.lean').read_bytes()) ==
            '6d7cfbb772b5ae38d3a5be41c7ee50bdbae9b69e4936c232900ed70e568335cf',
            'changed Keel corollary')
    require(sha((folder/'Jib.lean').read_bytes()) ==
            '2797484b1d0364cfcf15285c58631ae3dbefbf4aca7b7f78a9310fac71ca3d5e',
            'changed Jib corollary')
    require(sha((folder/'Cleat.lean').read_bytes()) ==
            'f830c306475b2cf16de79ffb1b6ccef9b27c8002cbb8220904d5483a51c22211',
            'changed Cleat corollary')
    require(sha((folder/'Diadem.lean').read_bytes()) ==
            '5b6373fd848b45b019560b745316972bf8ba559f1280fc4683bb4ecb75df59e9',
            'changed Diadem corollary')
    require(sha((folder/'Lancet.lean').read_bytes()) ==
            '0922a918c299bfc26608237072407af38136813c8a4a6eb89a180b58cd72e355',
            'changed Lancet corollary')
    require(sha((folder/'Ogee.lean').read_bytes()) ==
            '42caa868e392973c19c5ee7c4608990a4cbcb593d0722c5990972b587379299e',
            'changed Ogee corollary')
    require(sha((folder/'Reed.lean').read_bytes()) ==
            '08f5f56fbe91d6b99a8bf4db522fe69c4d4ce67d2b159be6e50d3f922f8e3e15',
            'changed Reed corollary')
    require(sha((folder/'Cantor.lean').read_bytes()) ==
            '85d3890418954ebeb187e91701935a80c02ea9a5ecd5227370e95b9eddb545d3',
            'changed Cantor corollary')
    require(sha((folder/'Plinth.lean').read_bytes()) ==
            '5b3dd4dd43fce6c6ecb603035488056e7ceb66df4f4f1cab28c6175c712479ca',
            'changed Plinth corollary')
    require(sha((folder/'Crossbar.lean').read_bytes()) ==
            '4cfa499375e09a3a0d7ae45a3adfc4e5df522c3f58c935fff652a255d4ee67c5',
            'changed Crossbar corollary')
    require(sha((folder/'Sundial.lean').read_bytes()) ==
            '84657194e224554c925154fc9d23780604dc05106386afe2f529add276a8d637',
            'changed Sundial corollary')
    key = 'gantry/Gantry.lean'
    info = library()[key]
    gantry = inspect_source(key, info)
    # Import only newly compiled oleans from a private temporary directory.
    env = {**os.environ, 'LEAN_PATH': str(tmp)}
    if lean:
        base = subprocess.run([lean, '-j3', '-DwarningAsError=true', '--root='+str(gantry.parent),
                               '-o', str(tmp/'Gantry.olean'), gantry], env=env,
                              capture_output=True, timeout=300, text=True, encoding='utf8')
        require(not base.returncode and not base.stderr, base.stderr+base.stdout)
        require(sha((base.stdout.strip()+'\n').encode()) == info['report'], 'Gantry kernel')
    for name in ("Towpath", "Chapter", "West", "Shadow", "Pier", "Rise", "Skew", "Sill", "Arch", "Relay", "Fret", "Weir", "Plumb", "Span", "Ford", "Vault", "Chime", "Shoal", "Dory", "Keel", "Jib", "Cleat", "Diadem", "Lancet", "Ogee", "Reed", "Cantor", "Plinth", "Crossbar", "Sundial"):
        f = folder / (name + ".lean")
        s = f.read_text(encoding="utf-8")
        names = re.findall(r"^theorem (\w+)", s, re.M)
        require(names and re.findall(r"^#print axioms (\w+)", s, re.M) == names,
                "all theorem dependencies")
        require(not re.search(r"\b(axiom|sorry|admit|native_decide|unsafe)\b",s), "proof escapes")
        result[name] = names
        if not lean:
            continue
        flags = ["-o", str(tmp/(name+".olean"))] if name in ("Chapter", "West", "Pier", "Rise", "Skew", "Sill", "Arch", "Relay", "Fret", "Weir", "Plumb", "Span", "Ford", "Vault", "Chime", "Shoal", "Dory", "Keel", "Jib", "Cleat", "Diadem", "Lancet", "Ogee", "Reed", "Cantor", "Plinth", "Crossbar") else []
        proc = subprocess.run([lean, "-j3", "-DwarningAsError=true", "--root="+str(folder),
                               *flags, f], env=env,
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
