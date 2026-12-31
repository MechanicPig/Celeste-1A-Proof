"""Successive necessary sets for Reed. The compressor is not a proof premise.

Each file expands to a stream of little-endian uint32's. For times n-1,
n-2, ..., n-depth: count followed by positive first differences (from 0)
of sorted observation IDs. No table of parents, traces, hulls or digests
of private state is needed to propose, check or apply an observation.
"""
from __future__ import annotations

import lzma
import struct

from .ogee_screen import FINE
from .pier import replace
from .store import require


def shape(blob, depth):
    """Refuse partial, reordered or overlong sets also before compilation."""
    require(1 <= depth <= 64 and len(blob) % 4 == 0 and len(blob) <= 8_000_000,
            "Reed channel format")
    n, total = 0, 0
    for _ in range(depth):
        require(n+4 <= len(blob), "Reed missing observation row")
        size, = struct.unpack_from("<I",blob,n)
        n += 4
        require(n + 4*size <= len(blob), "Reed missing ID")
        key = 0
        for (delta,) in struct.iter_unpack("<I",memoryview(blob)[n:n+4*size]):
            key += delta
            require(delta and key < (75 << 17) and 4 <= key%512 <= 421 and
                    6 <= (key>>9)%256 <= 248, "Reed observation")
        n += size*4
        total += size
    require(n==len(blob), "Reed trailing observation")
    return total


def read(path,depth):
    reader = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=32_000_000)
    b = reader.decompress(path.read_bytes(),max_length=8_000_001)
    require(reader.eof and not reader.unused_data, "Reed single stream")
    shape(b,depth)
    return b


# An empty vector means NO constraint at that stage. An empty row means
# no physical continuation through that date; allow the injection sentinel.
LOADER = r'''
struct Screen {
    vector<uint64_t> days;
    int first;
    void load(ifstream& f,int depth){
        if(!depth)return;
        req(depth>0&&depth<stopAt&&depth<=64,"Reed depth");
        first=stopAt-depth;
        days.resize(floorSize);
        for(int t=stopAt-1;t>=first;--t){
            uint32_t n=0;
            f.read((char*)&n,4);req(f.good()&&n<floorSize,"Reed size");
            unsigned k=0;
            for(uint32_t j=0;j<n;++j){
                uint32_t delta=0;
                f.read((char*)&delta,4);
                req(f.good()&&delta>0&&delta<floorSize-k,"Reed order");
                k+=delta;
                days[k]|=1ULL<<(t-first);
            }
        }
    }
    bool pass(int t,int x,int y,int q,Sky a)const{
        if(days.empty()||t<first||t>=stopAt||x==10)return true;
        return (days[stamp(x,y,q,a)]&(1ULL<<(t-first)))!=0;
    }
};
Screen prior,candidate;
void screenInput(const char* path){
    ifstream f(path,ios::binary);
    f.seekg(OFFSET);req(f.good(),"Reed appendix");
    prior.load(f,BEFORE);
    candidate.load(f,AFTER);
    req(f.peek()==EOF,"Reed tail");
}
'''
# Exit records are observed BEFORE testing 'prior'. Thus neither a new
# observation nor an accepted one can filter the last paid movement.
RISK = r'''   int price=h?(x>=104?51:x>=98?49:((x==95||x==96)?47:48)):51;
   if(day+price<stopAt+48)req(!parent,"Reed missing parent");
'''
FINE_ROOM = "l/150 r/150 d/900 high attack jump grace refund>0"


def separate(s, onset, fields):
    """Change only the partition, not the stored data or any movement."""
    if "K mix=0;" in s:
        at = s.rindex("    if(y<=",0,s.index("K mix=0;"))
        s = s[:at]+s[at:].replace("    if(y<=",f"    if(day<{onset}&&y<=",1)
    mix = "".join("f(a."+v+");" for v in fields.split())
    pt = "    return key;\n}\nint X"
    return replace(s,pt,"""    if(day>=%d){
        K group=0;auto f=[&](int k){group=group*137+K(k);};
        %s
        key|=(group&16383)<<34;
        key|=((group>>14)&31)<<49;
    }
""" % (onset,mix)+pt)


def screen(s,n,offset,before,after,policy):
    """A middle pass must both use the previous set and test the next."""
    require(0 <= before < n and 0 <= after < n and max(before,after)<=64,
            "Reed interval")
    require(bool(policy)==bool(before), "Reed initial partition")
    if before:
        key,start = policy
        require(key in ("room","core") and 1 <= start <= before,
                "Reed refinement")
        s = separate(s,n-before+start,FINE_ROOM if key=="room" else FINE)
    if not (before or after):
        return s
    term = "   front[day][x-92][h]++;"
    pt = "bool permitted(int x,int y,int q,Sky a){"
    header = LOADER.replace("OFFSET",str(offset)).replace(
        "BEFORE",str(before)).replace("AFTER",str(after))
    s = replace(s,pt,header+pt)
    s = replace(s,";launch();",";launch();screenInput(argv[1]);")
    if before:
        s = replace(s,"if(!permitted(x,y,q,a))return;",
                    "if(!permitted(x,y,q,a)||!prior.pass(day,x,y,q,a))return;")
    if after:
        s = replace(s,"infected+=parent;",
                    "if(!candidate.pass(day-1,X(k),Y(k),phase(k),z.a))parent=1;\n"
                    "        infected+=parent;")
        s = replace(s,term,RISK+term)
    require(s.index(term)<s.index("if(!permitted(x,y,q,a)") and
            s.count("parent=z.prev;")==3 and
            s.count("b.prev|=prev;b.a.join(a);tally(prev);return;")==1 and
            "support.empty()" in s and "liveMask.empty()" in s,
            "Reed parent discipline")
    return s
