"""Review the west entrance to 8zb and the shortened 46-step refusal.

Here the consumer wants the entire day-46 page in the map from a longer
run. Replacing it with an empty page would be a different proposition.
"""
from functools import cache
import re

from .chain import doc,certificate
from .network import records
from .store import require as need, raw, sha
from .pigment import accounts


def entrance(jobs):
    src=jobs["steam"]["inputs"]["cells"]
    data=raw(src)
    info=certificate("wafer8")["geometry"]
    hazards=info["hazards"]
    rows=data.decode().splitlines()
    need(len(hazards)==8 and int(rows[0])==7 and len(rows)==47,"western ceiling")
    needed=[[x-2352,y+1904-3,w,3]for kind,x,y,w in hazards if kind=="spikesUp"]
    need([list(map(int,l.split()))for l in rows[1:8]]==needed,"toothed strip")
    rock=rows[8:]
    need(all(len(row)==62 and set(row)<={"0","1"} for row in rock),"static extent")
    @cache
    def free(x,g,h=6):
        i=(x-4)//8-291
        j=(-g-h)//8+241
        a=(x+3)//8-291
        b=(-g-1)//8+241
        need(0<=i<=a<62 and 0<=j<=b<39,"unknown tile")
        return all("1" not in rock[t][i:a+1]for t in range(j,b+1))
    def band(x):
        return [g for g in range(1657,1907) if free(x,g)]
    rooms=doc("data/port-slices.json")["boxes"]
    need([rooms[r]for r in ("8z","8zb","8","9z","7")]==[[2056,-1888,320,304],
         [2376,-1888,320,216],[2696,-1856,320,180],[2696,-2048,320,192],
         [2536,-1672,320,216]],"adjacent chambers")
    need(all(band(x)==list(range(1856,1867))for x in range(2368,2388)),"high lip")
    need(all(max(band(x))==1850 for x in range(2421,2444)),"next throat")
    need(all(max(band(x))<=1874 for x in range(2380,2693)),"roof")
    need(all(band(x)==list(range(1768,1787))for x in range(2677,2697)),"east hole")
    need(all(not free(x,g) for x in range(2372,2701) for g in range(1875,1907)) and
         all(not free(x,g) for x in range(2525,2693) for g in range(1648,1672)),"outer gap")
    need(all(x>=2525 or x+w<=2380 or y>=-1636 or y+h<=-1672
             for x,y,w,h in rooms.values()),"hidden exit")
    f=min((x-2688)**2+(g-1768)**2-(x-2384)**2-(g-1856)**2
          for x in range(2360,2433) for g in range(1835,1886))
    need(f>0,"reset ambiguity")
    need(all(x+w<=2489 or x>=2527 or -y<1825 or -y>1870 for _,x,y,w in hazards),
         "board blockers")
    crystals=0
    for x in range(200,261):
        for y in range(75,157):
            if x-4<240 and x+4>224 and y>104 and y-11<120:
                need(215<=x<=249 and 89<=y<=139,"lost crystal")
                crystals+=1
    floors={g for x in range(2380,2693) for g in range(1780,1864)
            if free(x,g) and not free(x,g-1)}
    width=[sum(free(x,g,h) for x in range(2380,2421)for g in range(1844,1875))
           for h in (6,11)]
    motor=[[item["x"],item["y"],item["nodes"]]
           for item in certificate("derrick7")["physics"]["walls"]["west"]["8z"]
           if item["type"]=="zipMover"]
    need(motor==[[2216,-1768,[[2216,-1832]]]] and width==[559,354] and
         info==dict(portal=[2368,2387,1856,1866],roof=[2421,2443,1850],
                    last=[2677,2696,1768,1786],active=width,hazards=hazards,rider=motor,
                    spawn=f,crystals=crystals,floors=sorted(floors),tiles=sha(data)),
         "west entrance ledger")
    return width[0]


def check(jobs):
    q=certificate("wafer8")["layers"]
    n=entrance(jobs)
    need(list(jobs)==list(q["rows"])==["steam","dish","firm","thin46"],"panels")
    charges=[0]*3
    first=[]
    final=None
    for key,old in q["rows"].items():
        j=jobs[key]
        owner=old["entry"]
        day=46 if key=="thin46" else 48
        path="keep" if final else "-"
        need((j["parents"]=={"keep":final} if final else not j["parents"]) and
             owner["incoming"]==(final["id"] if final else None),"guide transfer")
        p=j["programs"]
        body=raw(p["source"]["kernel"]).decode()
        r=body.split("void launch(){")[1].split("#ifndef PROFILE")[0]
        need("for(int x=28;x<=68;x++)for(int y=30;y<=60;y++)" in r and
             "if(rock(x,y))continue;" in r and "for(int c:{0,1})" in r and
             "for(int age=1;age<=10;age++)" in r and
             re.findall(r"src->put\(address\(x,y,([A-Z]),",r)==list("NNCCFRLBSDUT") and
             j["inputs"]==jobs["steam"]["inputs"],"seed classes")
        start=n*2*(5+7*10)
        marks=j["outputs"]
        need([day,64]==owner["scenario"][1:] and
             [p[m]["kernel"]["id"] for m in ("source","audit")]==
                [owner["production"],owner["review"]] and
             [p[m]["ledger"]["id"] for m in ("source","audit")]==
                [owner["producer"],old["checked"]["hash"]] and
             marks["bank"]["id"]==owner["projection"] and
             marks["dye"]["id"]==owner["plain"],"law or projection")
        args=["cells",str(day),"64"]
        for m in ("source","audit"):
            need(p[m]["args"]==args+(["0"] if m=="source" else [])+
                 ["bank",path,"dye"],"wrong window")
        standard={k:v for k,v in marks.items() if k!="selected"}
        data,stats=accounts({**j,"outputs":standard},day,start)
        need(data==owner["data"] and stats==old["checked"]["checks"],"replay")
        charges=[x+y for x,y in zip(charges,stats,strict=True)]
        first.append(data["first"])
        final=marks.get("selected",marks["bank"])
        if key=="firm":
            # A mask day i represents openings held after the i-th read.
            # Use all 46 actual pages, not the short verifier's exit list.
            _,audit=records(j,"audit")
            total=4*(46+sum(row[5]for row in audit[1:47]))
            need(final["copy"]==46 and final["size"]==total and
                 [total,marks["bank"]["size"],final["id"]]==q["prefix"] and
                 audit[46][5]>0,"prefix truncation")
    need(first==[39,41,47,0] and charges==q["checks"] and
         data["roots"]==[0,83850,0] and not data["slots"] and
         marks["bank"]["size"]==46*4 and stats==[863056962,863056962,0],"open prefix")
    return day+1,charges
