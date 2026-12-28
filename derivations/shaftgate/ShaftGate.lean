import Init
set_option maxHeartbeats 10000000
set_option maxRecDepth 250000
namespace ShaftGate
def unit : Nat := 60000
def mov (v : Nat) := v*1000+1
def corner (z c : Nat) := if c*unit+30000 ≤ z then max z ((c+1)*unit) else z
def delays (z c b : Nat) (outside : Bool) : Nat :=
  (List.range b).foldl (fun v i =>
    let w := v+mov (if i==0 then 120 else 105)
    if i>0 || outside then corner w c else w) z
def wb (n : Nat) := (min n 15)*mov 160 +
    (min (n-15) 1)*mov 145 + (min (n-16) 1)*mov 130 +
    (min (n-17) 1)*mov 115 + (n-18)*mov 105
def offer (a b c : Nat) (outside : Bool) :=
  let rem := 20-a-b
  let h := if a==1 && outside then min (14940+a*mov 105) 30000 else 14940+a*mov 105
  let f := mov 240
  let edge := c*unit+30000
  let z := h+10*f
  let free := if outside then min z edge else z
  let slow := delays free c b outside
  -- First possible contact in a monotone ten-update pure-up stroke.
  let j := max 1 ((edge-h+f-1)/f)
  let alt := if outside && j≤10 then delays ((c+1)*unit+(10-j)*f) c b false else 0
  -- At max(slow,alt) >= 37 pixels already; even the smallest *first*
  -- WB impulse dominates a possible 38-pixel correction result.
  if rem==0 then true else (max slow alt + mov 160 ≥ 38*unit &&
                             max slow alt + wb rem < 5430000)
def row (a : Nat) := (List.range 8).all (fun b =>
    offer a b 37 false && offer a b 37 true && offer a b 42 false && offer a b 42 true)
theorem row0 : row 0 = true := by decide
theorem row1 : row 1 = true := by decide
theorem row2 : row 2 = true := by decide
theorem row3 : row 3 = true := by decide
theorem row4 : row 4 = true := by decide
theorem row5 : row 5 = true := by decide
theorem row6 : row 6 = true := by decide
theorem row7 : row 7 = true := by decide
theorem row8 : row 8 = true := by decide
theorem row9 : row 9 = true := by decide
theorem row10 : row 10 = true := by decide
theorem row11 : row 11 = true := by decide
theorem row12 : row 12 = true := by decide
theorem row13 : row 13 = true := by decide
theorem row14 : row 14 = true := by decide
theorem row15 : row 15 = true := by decide
theorem row16 : row 16 = true := by decide
theorem row17 : row 17 = true := by decide
theorem row18 : row 18 = true := by decide
theorem row19 : row 19 = true := by decide
theorem row20 : row 20 = true := by decide

theorem shortWindow :
  90000 + 10*mov 240 + 15*mov 160 + mov 145 + mov 130 + 2*mov 120 < 5430000 ∧
  90000 + 9*mov 240 + 15*mov 160 + mov 145 + mov 130 + 4*mov 120 < 5430000 ∧
  90000 + 10*mov 240 + 18*mov 160 + 1 < 5430000 := by decide
theorem construction :
  5414968+15060>5430000 ∧ 5514968-30000>5430000 := by decide
theorem chapter (a f t e r g : Nat) (ha : 213≤a) (hf : 502≤f)
 (ht : 136≤t ∨ 74+99≤t) (he : 54≤e)
 (hr : 98≤r ∨ 111≤r) (hg : 13≤g) :
 1016≤a+f+t+e+r+g := by omega
theorem tape (g r : Nat) (h : 2512≤g) (k : 375≤r) :
 2887≤g+r := by omega
#print axioms row3
#print axioms shortWindow
#print axioms construction
#print axioms chapter
#print axioms tape
end ShaftGate
