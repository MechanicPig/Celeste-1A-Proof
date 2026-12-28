"""Check the actual spring-return witnesses; an envelope alone is not a seed."""
from collections import defaultdict
from struct import Struct

from .chain import certificate
from .store import require, sha
from .leases import atW


def check(data):
    z=certificate("watershed6")
    base=z["physics"]["sources"]["echoA"]
    require(len(data)==64*base["items"] and sha(data)==base["stock"],"return packet")
    by_date=defaultdict(list)
    poses=set()
    span=base["T"]
    require(span==136,"spring origin")
    for t,x,g in Struct("<iii52x").iter_unpack(data):
        require(141<=t<=154 and 12<=x<=92,"echo coordinates")
        poses.add((x,g))
        by_date[t-span].append(g)
    require(sorted(by_date)==list(range(5,19)) and
            all(atW(x+2320,g,6) for x,g in poses),"spring clearance")
    bill=[]
    # Only t<=14 can contest the return price. No implicit endpoint
    # extrapolation: read every later day but give it no early-date role.
    for t in range(5,15):
        heights=by_date[t]
        y=max(heights)
        left=14-t
        upper=max(1000*(y+1)+4001*left,1337000+max(3170*left,4001*(left-1)))
        require(upper<1371000,"premature upper outlet")
        bill.append([t,len(heights),y,upper])
    cap=z["returns"]["echo"]
    require(bill==cap["response"] and cap["positions"]==len(poses) and
            cap["spring"]==[[1912,1304]],"early response")
    return len(poses),sum(v[1] for v in bill),max(v[-1] for v in bill)
