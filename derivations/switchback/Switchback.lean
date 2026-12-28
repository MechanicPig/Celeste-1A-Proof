import Init
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
namespace Switchback
-- Coordinates translated by 120 pixels. 60000 units in a pixel.
def u : Nat := 60000
def corner (z i : Nat) : Nat :=
  if i*u+30000 ≤ z then max z ((i+1)*u) else z
def rise (h v : Nat) : Nat :=
  let a := if 103*u ≤ h then max h (min (h+40001) (120*u+30000)) else h
  let b := if 113*u+30000 ≤ h then max a (120*u+30000) else a
  let z := b+1000*v+1
  corner (corner (corner (corner z 61) 66) 157) 162
def speed (date j : Nat) :=
  if j = date then 0 else
  if 0 < date ∧ date < j ∧ j ≤ date+10 then 240 else
  if (date = 0 ∨ j < date) ∧ j ≤ 10 then 170 else 160
def high (date n : Nat) :=
  (List.range n).foldl (fun z i => rise z (speed date (i+1))) (71*u+30000)
def brake (h : Nat) := rise (rise (rise (rise h 48) 32) 16) 0
def ok (date : Nat) :=
  decide (high date 44 < 210*u+30000 ∧ brake (high date 10) < 119*u+30000)
-- 0 denotes no new activation. Compute the remaining tail after
-- a real floor recharge separately, not as a free reset in this list.
theorem frontier : (List.range 45).all ok = true := by decide
theorem trim : 90000+10*240001+18*160001+1 < 90*u+30000 := by decide

theorem twoHalves (t k : Nat) (time : t ≤ k)
    (a : 70 ≤ t) (b : (45 ≤ k-t) ∨ (∃ j, 15 ≤ j ∧ j+30 ≤ k-t)) :
    115 ≤ k := by omega
theorem room (d q : Nat) (a : 70 ≤ d) (b : 44 ≤ q) :
    155 ≤ min (d+45+40) (min (28+q+45-2+40) (74+102)) := by omega
theorem age (before : Nat) (body : 8 ≤ before) :
    10 ≤ before-2+4 ∧ 10 ≤ before-2+5 := by omega
theorem expire (birth t : Nat) (active : t ≤ birth+4) (tall : 10 < t) :
    5 < birth := by omega
theorem charge (c : Nat) (has : 155 ≤ c) :
    435 ≤ min (c+233+47) (min 435 484) := by omega
theorem bill (e w : Nat) (east : 435 ≤ e) (west : min (121+e) 567 ≤ w) :
    1690 ≤ min (1255+e) (1259+w) ∧ 1815 ≤ 1259+w := by omega
theorem rangeCut (t : Nat) (cost : t+755 < 1690 ∨ t+835 < 1815) : t+20 ≤ 999 := by omega
theorem clamp (trips fee : Nat) (a : 14 ≤ trips)
    (short : trips = 14 → 557 ≤ fee) (long : 37*trips ≤ fee) :
    555 ≤ fee := by omega
-- A stage may retain the entire lower ideal of its componentwise maximum.
theorem merge (a b c d : Nat) (ha : a ≤ c) (hb : b ≤ d) :
    max a b ≤ max c d := by omega
theorem prefixCost (t u v : Nat) (s : 121 ≤ u) (e : 435 ≤ v)
    (passed : 2331 ≤ t) : 2887 ≤ t+u+v := by omega
#print axioms frontier
#print axioms trim
#print axioms twoHalves
#print axioms room
#print axioms age
#print axioms expire
#print axioms charge
#print axioms bill
#print axioms rangeCut
#print axioms clamp
#print axioms merge
#print axioms prefixCost
end Switchback
