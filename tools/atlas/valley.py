"""Track outbound bodies, including duplicates and clocks, after K6.

The submitted row order is useful for comparison, not a reachability
assumption. A permutation names destinations in the newly produced
multiset and can neither add records nor drop them.
"""
from struct import Struct
from collections import Counter
import sys

from .store import sha,raw,require
from .network import records
from .chain import certificate
from .layers import summary

ITEM=Struct("<4i16h16B")
DAY=Struct("<i")


def packets(blob):
    require(len(blob)%64==0,"incomplete record")
    return (blob[i:i+64] for i in range(0,len(blob),64))


def ordered(buf,ranks):
    n=len(ranks)//4
    require(sys.byteorder=="little" and len(ranks)==4*n and len(buf)==64*n,"rank length")
    result=bytearray(n*64)
    used=bytearray(n)
    for j,packet in zip(memoryview(ranks).cast("I"),sorted(packets(buf)),strict=True):
        require(j<n and not used[j],"rank bijection")
        result[j*64:j*64+64]=packet
        used[j]=1
    return result


def emit(work,label):
    f=work/"city.arm"
    v=ordered(f.read_bytes(),(work/"ranks").read_bytes())
    current=certificate("watershed6")["physics"]["sources"][label]
    first,latest,mx,big=10**7,-1,-10**7,-10**7
    for day,x,h,q,r,*_ in ITEM.iter_unpack(v):
        require(day>=latest,"reversed delivery")
        latest=day
        first=min(first,day)
        mx=max(x,mx)
        big=max(big,r)
    require([first,latest,mx,big]==[current[k] for k in ("first","last","qmax","rmax")],
            "shipment range")
    f.write_bytes(v)


def standing():
    # Restart in 6c. The release allows both signs of a full 240.
    return ITEM.pack(140,16,1304,0,1440,1440,0,0,*([3600]*4),*([0]*8),
                     12,5,0,0,0,0,0,0,0,0,1,1,0,0,1,0)


def inject(name,order,read):
    if name=="station":
        require(not order,"unfunded restart")
        return standing()
    if name=="east":
        require(not order,"unfunded east")
        return read("homeB")
    rows=[]
    for a,b,i,j,n in order:
        if type(b) is int:
            require(name=="M" and a in ("coolL","coolH","mistX") and b==0 and i+j==180,
                    "clock advance")
            selection=[]
            for x in packets(read(a)):
                day,=DAY.unpack_from(x)
                require(0<day<=i,"advance outside schedule")
                selection.append((day+j,DAY.pack(day+j)+x[4:]))
        else:
            selection=[]
            for x in packets(read(b)):
                day,=DAY.unpack_from(x)
                if i<=day<=j:
                    selection.append((day,x))
        require(len(selection)==n,"misallocated packet")
        # These two clocks intentionally overlap. The wider, later
        # proof did not pay the two-day service charge.
        if name=="M" and type(b) is str:
            selection=[z for z in selection if z[0]>178]
        rows.extend(selection)
    rows.sort(key=lambda item:item[0])  # stable within each day
    return b"".join(packet for _,packet in rows)


def intake(work,tag):
    z=certificate("watershed6")["physics"]["doors"][tag]
    data=inject(tag,z["plan"],lambda k:(work/k).read_bytes())
    require(len(data)==z["items"]*64 and sha(data)==z["source"],"unmatched traffic")
    (work/"city.arm").write_bytes(data)


def arbor_buy(work,tag):
    z=certificate("arbor6")["runs"]["cases"][tag]["extra"]
    order=[]
    cold=z["last"]
    for name,taken,base in z["sold"]:
        cargo=(work/name).read_bytes()
        require(sha(cargo)==base,"arbor seller")
        acquired=[]
        for packet in packets(cargo):
            d,=DAY.unpack_from(packet)
            if d<=cold:
                acquired.append((d,packet))
        require(len(acquired)==taken,"arbor quantity")
        order.extend(acquired)
    order.sort(key=lambda t:t[0])
    blob=b"".join(v for _,v in order)
    require(len(order)==z["units"] and order[0][0]==z["first"] and sha(blob)==z["tape"],
            "arbor handoff")
    (work/"city.arm").write_bytes(blob)


def ages(blob,limits):
    keep={"t":0,"x":1,"g":2,"r":4,"l":5,"u":6,"d":7,"ra":12,"la":16,"high":26}
    bounds={x:[999999,-999999]for x in keep}
    counts=Counter()
    last=0
    for a in ITEM.iter_unpack(blob):
        stamp,x,h,q=a[:4]
        require(last<=stamp and 12<=x<=121 and 1296<=h<=1378
                and q in (0,2,3,4,5,6,7,8,9),"window")
        require(a[8:12]==(1800,)*4 and a[21]==a[29]==a[32]==0 and
                a[28]==a[30]==a[31]==a[34]==1,"reset")
        counts[str(q)]+=1
        last=stamp
        for attr,slot in keep.items():
            b=bounds[attr]
            b[0]=min(b[0],a[slot])
            b[1]=max(b[1],a[slot])
    require({**bounds,"q":dict(counts)}==limits,"arbor coverage")


def verify_output(work,k):
    a=certificate("arbor6")["runs"]
    data=a["expanded"] if k=="wiP" else a["cases"][k]
    ages((work/"city.arm").read_bytes(),data["extra"]["limits"])


def paired(folder,group,key):
    from .network import networks
    data=networks()[group]["logic"]["paired"]
    for label,(newer,through,old_digest) in data.items():
        if key!=(label if group=="arbor6" else newer):
            continue
        box=(folder/"city.arm").read_bytes()
        share=sorted(p for p in packets(box) if DAY.unpack_from(p)[0]<=through)
        require(len(share)>0 and sha(b"".join(share))==old_digest,"different historical prefix")
