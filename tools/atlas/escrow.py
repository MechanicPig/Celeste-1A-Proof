"""Track a one-sided stamina budget in the entry classes of 3b.

The public observation is unchanged. The new cap and refund direction are
local to a single run and never restricted by a parent table.
"""
from .pier import replace
from .store import require


def transform(s):
    """3b alone: no spring. Reuse kick as 2*cap + may_refund_east."""
    require("levelId=33" in s and "return levelId==2&&" in s, "escrow map")
    for a, b in (
        # No spring lease available here; don't decrement or clear the new field.
        ("if(kick)kick--;", ""),
        ("jump=half=high=kick=0;", "jump=half=high=0;"),
        ("p.jump||p.high||p.half||p.kick", "p.jump||p.high||p.half"),
        ("{105*YS,160*YS,3150,185*YS}", "{105*YS,160*YS,3150}"),
        ("n==3150?p.half:p.kick", "p.half"),
        ("n==3150?c.half:c.kick", "c.half"),

        # Observe neither the allowance nor the direction. Covers always
        # accepts these, and a meet uses the neutral byte 255, not zero.
        ("a.i1),a.kick,w};", "a.i1),0,w};"),
        ("a.kick<16", "a.kick<=11"),
        ("||a.kick>kick||", "||"),
        ("b.kick=kick;", "b.kick=255;"),

        # On arrival the bonus may still exist. Never initialize to only four.
        ("a.refund=12;a.hop=2;a.i2=192;", "a.refund=12;a.hop=2;a.i2=192;a.kick=11;"),
        ("c.refund=12;c.hop=2;", "c.refund=12;c.hop=2;c.kick=11;"),
        ("a.ground=1;a.grace=5;", "a.ground=1;a.grace=5;a.kick=10+(a.kick&1);"),
        ("if(fromGrip&&!p.hop)p.hop=1;p.nojump();",
         "if(fromGrip&&!p.hop)p.hop=1;p.nojump();"
         "p.kick=(p.kick&14)+fromGrip;if(p.ground&&!fromGrip)p.kick=8;"),

        # West was already possible via hop. An east release requires that
        # its sign was open. It pays from escrow, with no increase to cap.
        ("        b.r=max<int>(b.r,130*XS);",
         "        b.r=max<int>(b.r,(b.kick&1)?130*XS:-130*XS);"),
        ("    b.refund=dec(b.refund);", "    b.refund=dec(b.refund);if(!b.refund)b.kick&=14;"),

        # Never combine a high cap facing west with a low cap facing east.
        ("    if(day<=8)key|=K(inlet)<<63;",
         "    key=(key&~(K(15)<<53))|(K(a.kick)<<53);\n    if(day<=8)key|=K(inlet)<<63;"),
    ):
        s = replace(s, a, b)
    # Both wall branches have already admitted the ordinary walljump.
    # k=0 denotes a wall on the left. Do not charge an extra unit for
    # the moveX=0 variant: that creates a possible refund, not free +40.
    for name in ("b", "active"):
        ready = f"z={name};z.i1=shortWall;"
        hold = (ready + "z.refund=12;z.hop=max<int>(z.hop,k);"
                "z.grace=z.attack=z.extra=z.i2=0;z.nojump();")
        s = replace(s, hold, f"if({name}.kick<2)continue;\n        " +
                    hold + f"z.kick=({name}.kick&14)+!k;")
        s = replace(s, ready + "\n", ready + "if(!z.ground)z.kick-=2;\n")
    return s
