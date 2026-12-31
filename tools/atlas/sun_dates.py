"""A calendar attached to each stamp rather than one list per date.

Order is significant in the byte comparison: this format is only used for
sorted sets, NOT for full state packets, origin IDs or priced multigraphs.
"""
from array import array
from itertools import accumulate
import lzma
import struct
import sys

from .store import require,sha

N = 133
U = struct.Struct("<I")


def reconstruct(data):
    require(sys.byteorder=="little" and array("I").itemsize==4, "needs LE32")
    require(len(data)>=4,"missing count")
    n,=U.unpack_from(data)
    require(0<n<1<<24 and len(data)==4+n*21,"bad dates size")
    start = 4+n*4
    view = memoryview(data)[4:start].cast("I")
    require(all(view) and sum(view)<1<<24,"invalid deltas")
    ids = array("I",accumulate(view))
    masks = [array("I") for _ in range(N)]
    # Consecutive identical calendars are common. Expand each run in its
    # stamp order to obtain exactly the producer's lists, including holes.
    last = 0
    while last<n:
        j = start+17*last
        cur = data[j:j+17]
        bits = int.from_bytes(cur,"little")
        require(0<bits<1<<N,"day outside work set")
        j+=17
        end = last+1
        while end<n and cur==data[j:j+17]:
            end+=1
            j+=17
        keys = ids[last:end]
        while bits:
            low = bits&-bits
            masks[low.bit_length()-1].extend(keys)
            bits^=low
        last=end
    require(not masks[-1],"terminal page must be empty")
    for p in masks:
        yield U.pack(len(p))
        yield p


def unpack(data,digest):
    b = b"".join(reconstruct(lzma.decompress(data)))
    require(sha(b)==digest,"different ordered stream")
    return b
