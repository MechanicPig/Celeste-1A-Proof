import Init
namespace Crossing
set_option maxHeartbeats 18000000
-- Every prefix transfers just one remaining budget. One may maximize
-- launch height for that budget, not for all the neighbouring budgets.
def beforeU : List Nat := [72330006,72330006,72330006,72330006,72330006,72330006,72330006,72330006,72330006,72330006,72330006,72330006,72330006,72330006,72327504,72317502,72300012,72282510,72257508,72245010,72235008]
def ups : List Nat := [240000,240000,240000,240000,240000,240000,240000,240000,240000,240000,120000,105000,90000,75000,60000,45000,30000,22500,15000,7500]
def lim (i : Nat) := beforeU.getD i 0 + (ups.take i).sum + 2*i
theorem calendarCheck : (List.range 21).all (fun i => lim i < 75210000) = true := by decide
theorem cross {k p u : Nat} (hk : k < 21) (hp : p ≤ beforeU.getD k 0)
    (hu : u ≤ (ups.take k).sum + 2*k) : p + u < 75210000 := by
  have v := List.all_eq_true.mp calendarCheck k (List.mem_range.mpr hk)
  have hv : lim k < 75210000 := of_decide_eq_true v
  unfold lim at hv
  omega
theorem noLateBoostCheck :
    1160500+23*4001 < 1253500 ∧
    1192500+4001+19*2835+500 < 1253500 ∧
    1192500+4001+17*2835 < 1245500 ∧
    1192500+10*4001+6*2001 < 1245500 ∧
    1192500+9*4001+8*2001 < 1245500 ∧
    1192500+10*4001+7*2001+500+2*2667 < 1253500 ∧
    1192500+10*4001+8*2001+500+4001 < 1253500 ∧
    1192500+10*4001+9*2001+500 < 1253500 := by decide
-- Exact free-air steering in units of one acceleration. There is no
-- coast input away from zero. Reverse: minimal accumulated displacement
-- to end on or to the right of velocity zero.
def steer (v : Int) : Nat → Int
  | 0 => if v < 0 then 1000 else 0
  | n+1 =>
      let l := (v-1)+steer (v-1) n
      let r := (v+1)+steer (v+1) n
      if v == 0 then min (steer 0 n) (min l r) else min l r
theorem steeringCheck : steer 0 7 = -9 ∧ steer 0 8 = -16 := by decide
theorem noCorrectionCheck :
    121284249 > 2019*60000 + 30000 + 9*10834 + 60 ∧
    121486000 > 2019*60000 + 30000 + 16*10834 + 60 ∧
    121520000 > 2019*60000 + 30000 + 9*10834 + 60 := by decide
-- Characterization of a suffix alert. cap is the post-dispatch
-- ceiling; ending on a cellular boundary does not cost a second sweep.
theorem inverse (x delta cap due tail : Nat) :
    (due ≤ min cap (x+delta) + tail) ↔
    due ≤ cap + tail ∧ due ≤ x + delta + tail := by omega
theorem dominance (x u y v : Nat) (hx : x ≤ y) (hv : u ≤ v) :
    x + u + 50 ≤ y + v + 50 ∧ u+49 ≤ v+49 ∧
    (1201*u + 999)/1000 ≤ (1201*v + 999)/1000 := by omega
theorem horizon (entrance deadline slope : Nat) (h : entrance ≤ deadline)
    (next : slope ≤ deadline - entrance) :
    entrance + slope ≤ deadline := by omega
theorem fork {z x : Nat} (east : x < 10290) (up : z < 75210000)
    (hit : x ≥ 10290 ∨ z ≥ 75210000) : False := by omega
theorem exact (n a : Nat) (low : ¬a ≤ n) (witness : a ≤ n+1) : a = n+1 := by omega
-- Before the first possible downward grab, positive velocity gains
-- are bounded forward from zero and back from a nonpositive endpoint.
def brake (n : Nat) := ((List.range n).map fun t => min (t+1) (n-(t+1))).sum
theorem gripCheck :
    brake 12 = 36 ∧ brake 11 = 30 ∧
    2012500 + 181*36 + 1 < 2019500 ∧
    2013735 + 181*30 + 1 < 2019500 ∧
    75119605 + 120000 + 60 < 1254*60000 ∧
    75162544 + 60000 + 60 < 1254*60000 := by decide
theorem firstFit (z : Nat) (lo : 1252500 < z) (hi : z < 1253500)
    (a : Nat) (test : a = 1 ∨ (z ≤ 1252500 ∧ a = 2)) :
    z + 1000*a < 1254500 ∧ a = 1 := by omega
#print axioms calendarCheck
#print axioms cross
#print axioms noLateBoostCheck
#print axioms steeringCheck
#print axioms noCorrectionCheck
#print axioms inverse
#print axioms dominance
#print axioms horizon
#print axioms fork
#print axioms exact
#print axioms gripCheck
#print axioms firstFit
end Crossing
