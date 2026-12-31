#!/usr/bin/env python3
"""Check the integer argument, Towpath receipt graph and theorem sources."""
import argparse
from tools.doors import check as check_doors
from tools.prices import read_ledger, recorded_summary, summarize
from tools.proofs import check_files
from tools.validation import validate
from tools.sweep import check_sweeps
from tools.atlas.chain import check as studies
from tools.atlas.ports import check as ports
from tools.atlas.proofs import check as archive
from tools.atlas.validate import check as portfolios
from tools.atlas.circuit import check as circuits
from tools.atlas.sources import check as sources
from tools.atlas.timebase import check as timebase
from tools.atlas.west9 import check as first_west
from tools.atlas.detours import check as detours
from tools.atlas.mapcheck import inventory as boards
from tools.atlas.pressure import check as pressure
from tools.atlas import cantor, cantor_word, plinth, crossbar, sundial
from tools.atlas import diadem, diadem_clock, lancet, lancet_clock, ogee, ogee_clock, reed, reed_clock
from tools.atlas import cleat, dory, jib, keel, pier, rise, skew, sill, arch, relay, fret, weir, plumb, span, ford, vault, chime, shoal, tide


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", nargs="?", const="lean", metavar="EXECUTABLE",
                        help="type-check the price and branch proofs using Lean 4.24.0")
    parser.add_argument("--tables", action="store_true",
                        help="also decode and compare all upstream grids and lens prefixes")
    args = parser.parse_args()
    recorded_summary()
    print('Source index (not local source comparison):', sources(), flush=True)
    print('Board index (no map loaded):', boards()[2], flush=True)
    print('Clock reconstruction:', timebase(), flush=True)
    print("Door cover:", check_doors(), "reconstructed:", ports(), flush=True)
    print("Horizontal domain through 2886 (NOT elapsed cost):", pressure(), flush=True)
    z = summarize(read_ledger())
    print("Study chain:", studies(), flush=True)
    print("Study theorems (source check):", archive(None), flush=True)
    print("Physics receipts:", portfolios(args.tables), flush=True)
    joined = circuits(args.tables)
    print("Transfers:", joined, flush=True)
    print("Ford (K6 to 9, main and all alternatives):", ford.check(joined), flush=True)
    laws = check_files(args.lean)
    print("Lean:", {k:len(v) for k,v in laws.items()},
          "kernel checked" if args.lean else "source check only", flush=True)
    print("Towpath:", validate(), "front checks:", check_sweeps(), flush=True)
    west = first_west()
    print("First-west certificate:", west)
    print("Cassette/revisit terms:", detours(), flush=True)
    print("Pier receipts:", pier.check(), flush=True)
    previous = pier.bill(z, west)
    print("Rise receipts:", rise.check(), flush=True)
    r3 = rise.bill(previous)
    print("Skew receipts:", skew.check(), flush=True)
    start = skew.bill(r3)
    print("Sill receipts:", sill.check(), flush=True)
    ledge = sill.bill(start)
    print("Arch receipts:", arch.check(), flush=True)
    corner = arch.bill(ledge)
    print("Relay receipts:", relay.check(), flush=True)
    opening = relay.bill(corner)
    high = fret.check(joined["12-end"])
    print("Fret receipts:", high, flush=True)
    previous_fret = fret.bill(opening, high["amount"])
    gap6 = weir.check()
    print("Weir receipts:", gap6, flush=True)
    partial = weir.bill(fret.bill(relay.bill(arch.bill(sill.bill(start, use_east=False))),
                                  high["amount"]), gap6["seams"])
    current = weir.bill(previous_fret, gap6["seams"])
    isolated = plumb.check()
    print("Plumb (shaft and reentry, not a chapter increment):", isolated, flush=True)
    print(f"Frozen base lower price: {z['firstK']} + {z['K9']} + {z['after9'][0]}"
          f" = {z['lower']} ({z['ms']/1000:.3f} s); frozen west-first >= {z['west']}.")
    print(f"With the 9b west gate cover: west-first >= {west['west']} "
          f"({west['west_ms']/1000:.3f} s), before Pier.")
    print(f"With Pier alone: {previous['lower']} ({previous['ms']/1000:.3f} s).")
    print(f"With Rise: {r3['lower']} ({r3['ms']/1000:.3f} s).")
    print(f"With Skew: {start['lower']} ({start['ms']/1000:.3f} s).")
    print(f"With Sill: {ledge['lower']} ({ledge['ms']/1000:.3f} s).")
    print(f"With Arch: {corner['lower']} ({corner['ms']/1000:.3f} s).")
    print(f"With Relay: {opening['lower']} ({opening['ms']/1000:.3f} s).")
    print(f"With Fret: {previous_fret['lower']} ({previous_fret['ms']/1000:.3f} s).")
    bound = span.check(isolated)
    print("Span receipts:", bound, flush=True)
    lower = span.bill(current, bound["amount"])
    other = span.bill(partial, bound["amount"])
    roof = vault.check()
    print("Vault receipts:", roof, flush=True)
    side = vault.settlement(other, roof["body"])
    steps = chime.check()
    print("Chime receipts:", steps, flush=True)
    reserve = chime.settlement(side, steps["middle"])
    print(f"Without the extra R4 condition on day 81: {reserve['lower']}.")
    print(f"With Weir: {current['firstK']} + {z['K9']} + {min(fret.tail(high['amount'])[0])}"
          f" = {current['lower']} ({current['ms']/1000:.3f} s); west-first >= {current['west']}.")
    print(f"With Span: {lower['firstK']} + {z['K9']} + {min(bound['tails'][0])}"
          f" = {lower['lower']} ({lower['ms']/1000:.3f} s); west-first >= {lower['west']}.")
    last = vault.settlement(lower, roof["body"])
    print(f"With Vault: {last['firstK']} + {z['K9']} + {min(roof['tails'][0])}"
          f" = {last['lower']} ({last['ms']/1000:.3f} s); west-first >= {last['west']}.")
    paid = chime.settlement(last, steps["middle"])
    print(f"With Chime: {paid['firstK']} + {paid['K9']} + {min(roof['tails'][0])}"
          f" = {paid['lower']} ({paid['ms']/1000:.3f} s); west-first >= {paid['west']}.")
    print("Shoal receipts:", shoal.check(), flush=True)
    deposits = tide.check()
    print("Tide receipts:", deposits, flush=True)
    shadow = tide.settlement(reserve, deposits[-1])
    print(f"Shoal without the extra R4 condition: {shadow['lower']}.")
    current = tide.settlement(paid, deposits[-1])
    print(f"With Shoal: {current['first9']} + {current['lower']-current['first9']}"
          f" = {current['lower']} ({current['ms']/1000:.3f} s); west-first >= {current['west']}.")
    print("Dory receipts:", dory.check(), flush=True)
    direct = dory.bill(paid)
    print(f"Dory without the extra R4 condition: {dory.bill(reserve)['lower']}.")
    print(f"With Dory: {direct['first9']} + {direct['lower']-direct['first9']}"
          f" = {direct['lower']} ({direct['ms']/1000:.3f} s); west-first >= {direct['west']}.")
    entries = keel.check()
    print("Keel receipts:", entries, flush=True)
    joined9 = tide.settlement(paid, entries[-1])
    print(f"Keel without the extra R4 condition: {tide.settlement(reserve, entries[-1])['lower']}.")
    print(f"With Keel: {joined9['first9']} + {joined9['lower']-joined9['first9']}"
          f" = {joined9['lower']} ({joined9['ms']/1000:.3f} s); west-first >= {joined9['west']}.")
    apertures = jib.check()
    print("Jib receipts:", apertures, flush=True)
    joint = jib.bill(joined9, apertures[-1])
    print(f"With Jib: {joint['first9']} + {joint['lower']-joint['first9']}"
          f" = {joint['lower']} ({joint['ms']/1000:.3f} s); west-first >= {joint['west']}.")
    deposit = cleat.check()
    print("Cleat receipts:", deposit, flush=True)
    tighter = cleat.bill(joint, deposit[-1])
    print(f"With Cleat: {tighter['first9']} + {tighter['lower']-tighter['first9']}"
          f" = {tighter['lower']} ({tighter['ms']/1000:.3f} s); west-first >= {tighter['west']}.")
    finish = diadem.check(joined["12-end"], high, joined["end"])
    print("Diadem receipts:", finish, flush=True)
    result = diadem_clock.bill(tighter, finish["amount"])
    print(f"With Diadem: {result['first9']} + {result['lower']-result['first9']}"
          f" = {result['lower']} ({result['ms']/1000:.3f} s); west-first >= {result['west']}.")
    signature = lancet.check(joined["12-end"], high, finish)
    print("Lancet receipts:", signature, flush=True)
    narrow = lancet_clock.bill(result, signature["amount"])
    print(f"With Lancet: {narrow['first9']} + {narrow['lower']-narrow['first9']}"
          f" = {narrow['lower']} ({narrow['ms']/1000:.3f} s); west-first >= {narrow['west']}.")
    sieve = ogee.check(joined["12-end"], signature)
    print("Ogee receipts:", sieve, flush=True)
    screen = ogee_clock.bill(narrow, sieve["amount"])
    print(f"With Ogee: {screen['first9']} + {screen['lower']-screen['first9']}"
          f" = {screen['lower']} ({screen['ms']/1000:.3f} s); west-first >= {screen['west']}.")
    channels = reed.check(joined["12-end"], sieve)
    print("Reed receipts:", channels, flush=True)
    gate = reed_clock.bill(screen, channels["amount"])
    print(f"With Reed: {gate['first9']} + {gate['lower']-gate['first9']}"
          f" = {gate['lower']} ({gate['ms']/1000:.3f} s); west-first >= {gate['west']}.")
    transit = cantor.check(joined["5-K6"])
    print("Cantor receipts:", transit, flush=True)
    lip = cantor_word.bill(gate,transit["amount"])
    print(f"Historical Cantor with disputed Weir handoff: {lip['first9']} + {lip['lower']-lip['first9']}"
          f" = {lip['lower']} ({lip['ms']/1000:.3f} s); west-first >= {lip['west']}.")
    print("Plinth: Weir remainder not implied; affected root checks:", plinth.check())
    plain = plinth.bill(transit["starts"],lip["first5"],lip["first9"]-lip["firstK"],
                        (lip["lower"]-lip["first9"],lip["west"]-lip["first9"]),z["upper"])
    print(f"Without the disputed step: {plain['first9']} + {plain['lower']-plain['first9']}"
          f" = {plain['lower']} ({plain['ms']/1000:.3f} s); west-first >= {plain['west']}.")
    result = crossbar.check(args.tables)
    print("Crossbar dated handoffs:", result)
    bridge = crossbar.bill(result,transit["starts"],plain["first5"],plain["first9"]-plain["firstK"],
                           (plain["lower"]-plain["first9"],plain["west"]-plain["first9"]),plain["upper"])
    print(f"Crossbar conditional bound: {bridge['first9']} + {bridge['lower']-bridge['first9']}"
          f" = {bridge['lower']} ({bridge['ms']/1000:.3f} s); west-first >= {bridge['west']}.")
    sundata = sundial.check(args.tables)
    print("Sundial transfer and residuals:", sundata)
    sun = sundial.bill(sundata,transit["starts"],plain["first5"],plain["first9"]-plain["firstK"],
                       (bridge["lower"]-bridge["first9"],bridge["west"]-bridge["first9"]),z["upper"])
    print(f"Sundial conditional bound: {sun['first9']} + {sun['lower']-sun['first9']}"
          f" = {sun['lower']} ({sun['ms']/1000:.3f} s); west-first >= {sun['west']}.")
    print(f"Recorded upper bound: {z['upper']} (49.079 s). Gap {sun['gap']}. Optimality OPEN.")
    print("This command checks the evidence, not a full C++ rerun. See book/replay.md for the base, Pier, Rise, Skew, Sill, Arch, Relay, Fret, Weir, Plumb, Span, Vault, Chime, Shoal, Tide, Dory, Keel, Jib, Cleat, Diadem, Lancet, Ogee, Reed, Cantor, Crossbar and Sundial.")


if __name__ == "__main__":
    main()
