# Exact copies of our antecedent transitions; checked by rails.product()
M=10**8
D=[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 7, 7, 8, 8]
def lift(h,e):
    _,dz,pmax,lag,cond,cap,h0,v,ceiling=e
    g=max(h,min(h+dz,pmax))
    if g<cond:return 0
    u=min(g,cap)+lag
    if u<h0:return 0
    return min(u+v,ceiling)
def arcs5(k,maxi,mode=0):
    i,w,a,b,c=k
    weak=a==23
    if weak:a=11
    fixed=a>12
    if fixed:a-=12
    for j in range(i,min(i+2,maxi)+1):
        delta=1000*(D[j]-D[i])
        push=474000+D[j]*1000
        lag=delta if w else 0
        r=max(0,w-1)
        power=(2368 if j else 2001)if weak else(3201 if j else 3000)
        speed=4001 if a!=10 and a!=11 else power
        n=1 if a==12 else (a+13 if fixed and a<10 else min(11,a+1))
        if weak:n=23
        options=[(b,0,M)]
        if not b and 5<=a<=11 and (c==2 or mode&1):
            options.extend([(1,0,409000),(1,472000,473000+1000*D[j]),(1,480000,481000)])
        for tank,cond,cap in options:
            def send(q,h,s,d):return (q,delta,push,lag,cond,cap,h,s,d)
            if a==11 and tank:
                # If this very read reloads on high support there is no
                # drift on F0. No west movement to a higher plate at F4.
                u=(j,r,12 if cond and not (mode&2) else 0,0,2)
                yield send(u,0,0,M)
                if u[2]!=12:yield send(u,465000,1000,481000)
            dst=(j,r,n,tank,0)
            warm=(j,r,n,tank,1)
            hot=(j,r,n,tank,2)
            fast=a!=11 and not (fixed and a==10)
            if fast:
                yield send(hot,0,speed,M)
                yield send(hot,465000,speed+1000,481000+speed)
                if not fixed and (a!=12 or mode&2):yield send(hot,474000,speed+6000,481000+speed)
            else:
                yield send(dst,0,speed,M)
                yield send(dst,465000,speed+1000,481000+speed)
                # Non-rising after a normal read. Permit the free climb
                # alignment only from a nonnegative source. A rising
                # actor in Climb does not enter Climb a second time.
                yield send(warm,0,1000,M)
                yield send(warm,465000,2000,482000)
                if c:
                    u=2001 if c==2 else 0
                    yield send(hot,0,u,M)
                    yield send(hot,465000,1000,481000)
                # Bonk: low ceilings paid in full up to g=460; all
                # higher static undersides at -488 or higher (g>=477).
                yield send(hot,0,speed,460000)
                for need0,top in [(477000,477000),(482000,M)]:
                    yield send(hot,need0-speed,speed,top)
                    yield send(hot,max(465000,need0-speed-1000),speed+1000,min(top,481000+speed))
            yield send((j,12,n,tank,0),0,2001,473000+1000*D[j]+2001)
def threshold(e,y):
    _,delta,push,lag,cond,cap,level,add,end=e
    b=max(level,y-add)-lag
    if end<y or b>cap:return None
    needed=max(b,cond)
    return max(1,needed-delta if needed<=push else needed)


def position(i,w,a,b,c):
    return (((i*13+w)*24+a)*2+b)*3+c


def chart_input(movement):
    """Generate all arcs independently of the packed transfer table."""
    import itertools
    import sys
    from array import array
    from .store import require
    require(sys.byteorder=="little" and array("i").itemsize==4, "chart ABI")
    require([80-y for _,y,*_ in movement]==D,"vertical motion")
    data=array("i")
    count=nodes=0
    for x in itertools.product(range(31),range(13),range(24),range(2),range(3)):
        require(position(*x)==nodes,"chart numbering")
        nodes+=1
        for goal,*transform in arcs5(x,min(x[0]+2,30)):
            require(len(transform)==8 and x[0]<=goal[0]<=min(30,x[0]+2)
                    and 0<=position(*goal)<31*13*144,"bad edge")
            data.append(position(*goal))
            data.extend(transform)
            count+=1
        data.extend([-1,0,0,0,0,0,0,0,0])
    return nodes,count,data.tobytes()
