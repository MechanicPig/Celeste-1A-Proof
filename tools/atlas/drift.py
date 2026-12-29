"""Sanity check the west-shaft coupon and the signed velocity argument."""
from __future__ import annotations

import json
import struct

from .store import ROOT, require, sha, raw
from . import plumb

COUPON = ROOT/"cases"/"span"/"window.json"
DIGEST = "be216091d7617b972d02d75970423c7543d0c9f415e3216e31be2f9b487c5992"


def project(data):
    """All stamps below the deadline in each of the named pages, not one path."""
    z = memoryview(data).cast("I")
    pages = {}
    for i in range(1,179):
        size = z[0]
        t,z = z[1:1+size],z[size+1:]
        require(len(t)==size,"Span slice size")
        if 119<=i<=140:
            pages[str(i)] = [[a&511,a>>9&255,a>>17&127] for a in t if a>>24<=171]
    require(not z,"Span trailing cells")
    return {"file":sha(data),"pages":pages}


def window():
    data = COUPON.read_bytes()
    require(sha(data)==DIGEST,"Span corridor hash")
    return json.loads(data)


def trace(pages):
    require(set(pages)=={str(i) for i in range(119,141)},"Span days")
    require(pages["119"]==[[68,162,0]],"Span before dash")
    for i in range(120,131):
        # request 2; age a of the upward ray is represented by 2+a
        require(pages[str(i)]==[[68,162-4*(i-120),2+i-120]],"Span U")
    require(pages["131"]==[[66,119,0]] and pages["132"]==[[63,117,0],[64,117,0]],
            "Span leave")
    for i in range(133,140):
        a = pages[str(i)]
        require(a and all(53<=x<=68 and 105<=y<=117 and k==0 for x,y,k in a),
                "Span air gap")
    b = pages["140"]
    require(b and all(58<=x<=68 and y==104 and k in (0,1) for x,y,k in b),"Span catch")
    return [len(pages[str(i)]) for i in range(131,141)]


def free(cases):
    # One-way supports are not side walls. Only the one at y=104 is near.
    data = raw(cases["dew"]["inputs"]["g"]).decode("ascii").splitlines()
    t = data[1+int(data[0]):]
    require(len(t)==39 and all(len(row)==62 for row in t),"Span grid")
    probes = [(a,b) for b in range(104-11,163) for a in range(40,72)]
    require(all(t[(b+24)//8][(a+24)//8]=="0" for a,b in probes),"Span wall")
    for obj in data[1:1+int(data[0])]:
        x,y,w,h = map(int,obj.split())
        require(x>=72 or x+w<=40 or y>=163 or y+h<=93,"Span obstacle")
    k = plumb.kernel(cases,"irisbb")
    require("if(x>=53&&x<=75)return 104;" in k,"Span jump-through")
    return len(probes)


def braking():
    def f(x):
        return struct.unpack("<f",struct.pack("<f",x))[0]
    step = f(.0166667)
    amount = f(f(f(1000)*f(.65))*step)
    require(10<amount<10.9 and step>=1/60,"Span acceleration")
    # Even treating every air update as a change by +11, and allowing
    # a climb jump on the first one, displacement has the wrong sign.
    v = -170+11+40
    faster = [v+11*i for i in range(1,9)]
    require(v==-119 and faster[-1]==-31 and sum(faster)==-556,"Span sum")
    # Give up to a whole unit per second to cover all movement rounding.
    require(60*64+30+sum(faster)+8<60*58-30,"Span coast")
    return [v,faster[-1],sum(faster)]


def check(cases,ref):
    coupon = window()
    require(coupon["file"]==ref["proof"]["irisbb"]["mask"],"Span coupon source")
    return dict(count=trace(coupon["pages"]),cells=free(cases),speed=braking())
