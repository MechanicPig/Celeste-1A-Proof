"""Positive contributions of a vertical moving block. See Winch and Baton."""
import math
from functools import lru_cache
from .chain import certificate

cache=lru_cache(None)
lo,hi=certificate("baton")["rails"]["phases"]["80"]
speed=[r[4] for r in certificate("winch")["clocks"]["samples"]]


def slope(v):
    # H increment in thousandths per vertical move
    if v<=0:return 0
    n=v//60
    return n*1000+min(1000,math.ceil(100*(v-n*60)/3)+1)


@cache
def bonus(i,u):
    # A hot read has more than 240 of vertical speed. Give the u
    # earliest (strongest) excesses when only a count is known.
    return sum(max(0,slope(160+speed[i]-max(0,r-24)*14)-4001)for r in range(1,u+1))


@cache
def credit(j,i,p,r):
    if p==13:return 0
    t=min(30,i+r,max(0,j+min(r-1,12-p)-20))
    return max(hi[min(t,s+min(13,14-p))]-lo[s]for s in range(max(0,i-(2 if p else 0)),i+1))


def base(i):return (761+hi[i]+(5 if hi[i]>=35 else 0))*1000
