import Init
/-
  Arithmetic and projection layer only. The source-to-projection obligations
  and static/adversarial checks are in README.md and check.py.
-/
namespace ReturnGate

def westRise : Nat → Int
  | 0 => -2421
  | t+1 =>
    let y := westRise t
    min y (max (-2433) (y - if t < 11 then 1 else 6)) -
      (if t < 11 then 3 else 5)

def low : Nat → Int
  | 0 => -2351000
  | t+1 =>
    let y := low t
    let u := if y ≥ -2235000 then max y (-2231000) else y
    (if y ≥ -2219000 then max u (-2215000) else u) + 4001

def late : Nat → Int
  | 0 => -3033000
  | t+1 =>
    let y := late t
    (if t < 11 then min y (max (-3049200) (y-667)) else min y (-3049200))
      - (if t < 11 then 2001 else if t == 11 then 2668 else 4001)

def walk (j : Nat) : Nat → Nat
  | 0 => if j ≤ 7 then 3908 else 3972
  | n+1 =>
    let x := walk j n
    let v := 170 + 40*(n+1-j)
    let u := if n ≥ 12 then (max (325+40*(n-12)) v * 1201 + 999)/1000 else v
    if n+1 < j || n+1 ≤ (if j ≤ 7 then 5 else 7)
    then x else x + u * 1667 / 100000 + 1 + (if n ≥ 12 then 5 else 0)

set_option maxRecDepth 4000
set_option maxHeartbeats 8000000
theorem ranks :
    (List.range 14).all (fun v => decide (westRise v > -2470)) = true ∧
    (List.range 16).all (fun v => decide (westRise v > -2480)) = true ∧
    (List.range 33).all (fun v => decide (low v < -2216000)) = true ∧
    (List.range 17).all (fun v => decide (late v - 500 > -3080000)) = true ∧
    (List.range 11).all (fun v => decide (walk (v+1) 17 < 4076)) = true := by
  decide +kernel

theorem tapeFall (t k : Int) (a : 1 ≤ k) (b : k ≤ t) (c : t ≤ 27) :
    -2464 + 8 + 4*k + 20 + 12*(t-k+1) + 12 < -2088 ∧
    -2456 + 8*t + 12 < -2192 := by omega

theorem tube (cost n active : Nat) (few : 3 ≤ n)
    (internal : n*37 ≤ cost)
    (tight : n = 3 → cost < 148 → 3*40 + active ≤ cost ∧ 27 < active) :
    148 ≤ cost := by
  by_cases small : cost < 148
  · have hh := tight (by omega) small
    omega
  · omega

def Rest (b : Nat) : Prop := 102 + min 57 74 + min (47+57) 111 + 18 ≤ b

theorem westWitness (head mid rem : Nat)
    (before : 2400 ≤ head)
    (route :
      (min (21+40) (2*37) + 148 ≤ mid) ∨
      (16+9-1 + 5*37 ≤ mid) ∨
      (16+9-1 + 3*40 + (10+12+33) + (8+5) ≤ mid))
    (tail : Rest rem) : 2890 ≤ head + mid + rem := by
  unfold Rest at tail
  rcases route with a|a|a <;> omega

theorem allWays (start first turn rest : Nat)
    (front : 454 ≤ start)
    (fork : (537 ≤ first ∧ min 139 (74+102) ≤ turn) ∨
            (539 ≤ first ∧ 74+102 ≤ turn))
    (suffix : min 57 74 + min (47+57) 111 + 18 ≤ rest) :
    1309 ≤ start+first+turn+rest := by
  rcases fork with a|a <;> omega

theorem price : 1309*17=22253 ∧ 2890*17=49130 ∧
    2458+148+102+57+104+18=2887 ∧ 2577+148+102+57+104+18=3006 := by decide
end ReturnGate
#print axioms ReturnGate.ranks
#print axioms ReturnGate.tapeFall
#print axioms ReturnGate.tube
#print axioms ReturnGate.westWitness
#print axioms ReturnGate.allWays
