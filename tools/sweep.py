"""Independently test the front-of-car push cover on the two reduced grids."""
from .towpath import geometry, certificate, require


def sweep(grid, offsets, *, upper):
    tokens = grid.decode("ascii").split()
    solids = tokens[1 + 4*int(tokens[0]):]
    require(len(solids) == 39 and all(len(line) == 62 and set(line) <= {"0","1"}
                                     for line in solids), "terrain dimensions")

    def blocked(x, foot, h, chip):
        if chip and 68 < x < 84 and 88 < foot < 96 + h:
            return True
        return any(solids[row][column] == "1"
                   for row in range((foot-h+24)//8, (foot+23)//8+1)
                   for column in range((x+20)//8, (x+27)//8+1))

    start, top, bottom = (48,104,136) if upper else (88,72,112)
    trials, obstacles = 0, []
    for age, (u,v) in enumerate(zip(offsets,offsets[1:]),1):
        old, new = start+28+u, start+28+v
        for chip in ((True,False) if upper else (False,)):
            for x in range(old,new):
                for h in (6,11):
                    for y in range(top,bottom+h):
                        for foot in range(y,y+3):
                            if blocked(x,foot,h,chip):
                                break
                            if not top < foot < bottom+h:
                                continue
                            for j in range(x+1,new+1):
                                trials += 1
                                if blocked(j,foot,h,chip):
                                    obstacles.append((age,x,y,h,foot,j,chip,new))
                                    break
    return trials, obstacles


def check_sweeps():
    cases = certificate()["geometry"]
    require([x["room"] for x in cases] == ["9","9b"], "missing front")
    total = 0
    for row in cases:
        upper = row["room"] == "9b"
        n, bad = sweep(geometry("ride1" if upper else "focusC"), row["schedule"], upper=upper)
        total += n
        sites = sorted({(d,h,f,j,last) for d,x,y,h,f,j,chip,last in bad})
        require(n == row["tested"] and [list(v) for v in sites] == row["sites"]
                and len(bad) == row["overlap"], "front collision rows")
        if upper:
            require(len(bad)==5 and all(not v[6] and v[0]==11 for v in bad),
                    "early chip incorrectly absent")
        else:
            require(len(bad)==40 and all(d in (25,34) and h==11 and 72<=y<=f<=74
                    for d,x,y,h,f,j,chip,last in bad), "uncovered squish")
    return total
