"""Read actual Gable / Vane handoffs, without a platform-specific array package."""
from collections import Counter
from struct import Struct

from .chain import certificate
from .store import require

# Grain: day, pixel x/y, ... wr, ... wl, ... mark, attack, ..., charge, ..., band.
GRAIN = Struct("<iii20xh6xh8xBB6xBxB3x")
# CutV: day and packed state, 16 int16 bounds, 19 flag bytes, 13 zero bytes.
CUT = Struct("<QQ44xB2xB3x13s")


def unpack(fp, desc):
    while b:=fp.read(desc.size*16384):
        require(len(b)%desc.size==0,"partial packet")
        yield from desc.iter_unpack(b)


def grain(fp, trunk):
    last=0
    hits=Counter()
    supply=Counter()
    pending=loaded=0
    terminal={}
    for day,x,y,wr,wl,tag,attack,dash,bits in unpack(fp,GRAIN):
        require(last<=day,"unordered input")
        last=day
        if y>5:
            require((bits&7)==6,"motor delay")
            if trunk:
                require(y>=55,"interior gap")
            supply[day]+=1
            pending+=int(bool(bits&16))
            loaded+=int(dash>0)
        else:
            hits[day]+=1
            if trunk:
                require(not tag and 172<=x<=196 and (wr<=0 or x>=193),"unsupported exit")
                if day not in terminal:
                    terminal[day]=[0,x,x,wr,wl,attack,dash]
                n,lo,hi,r,l,a,p=terminal[day]
                terminal[day]=[n+1,min(x,lo),max(x,hi),max(r,wr),max(l,wl),
                               max(a,attack),max(p,dash)]
    return dict(records=hits.total()+supply.total(),
                hits={str(k):v for k,v in hits.items()},
                supplied={str(k):v for k,v in supply.items()},
                pending=pending,loaded=loaded),{str(k):v for k,v in terminal.items()}


def slabs(fp):
    last=0
    count=Counter()
    for day,word,band,heat,pad in unpack(fp,CUT):
        x,y,phase=word&511,word>>9&255,word>>29&31
        require(last<=day and 61<=day<=71 and not any(pad),"order or padding")
        require(172<=x<=220 and 39<=y<=45 and band%16<=12 and heat<=11 and phase<=30,
                "invalid cut cell")
        last=day
        count[day]+=1
    n=0
    pages=[]
    for day,k in count.items():
        n+=k
        pages.append([day,k,n])
    return n,pages


def inspect(key,label,path):
    if (key,label) in (("outtrunk4b","ports"),("outrise4b","ports")):
        trunk=key=="outtrunk4b"
        with path.open("rb") as f:
            sizes,terminal=grain(f,trunk)
        if trunk:
            src=certificate("vane3b")["source"]
            require(terminal==src["terminal"] and sizes==src["stream"],"trunk packets")
        else:
            require(sizes==certificate("gable4")["feed"]["report"],"rise packets")
    if key.startswith("north") and label=="cut":
        z=certificate("vane3b")["early"][key[-1]]
        with path.open("rb") as f:
            require(slabs(f)==(z["size"],z["pages"]),"cut packets")
