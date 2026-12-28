import Init
set_option maxHeartbeats 6000000
namespace Escapement
theorem remote (x y b : Int) (hit : -3 ≤ x-b ∧ x-b ≤ 3)
    (steps : -33 ≤ y-x ∧ y-x ≤ 33)
    (separate : y-b< -36 ∨ 36<y-b) : False := by omega
-- motion scaled by 100000; away is negative
theorem round (r move cols : Int) (pos : r ≥ 0)
    (away : move ≥ -216668) (nearest : 100000*cols+50000 ≥ r+move) :
    -2 ≤ cols := by omega
theorem hold (r next dx : Int) (h : r ≥ 0) (d : dx ≥ 0)
    (wall : next=0 ∨ next=r+dx) : next ≥ 0 := by omega
theorem interior (x dir : Int) (reach : x = 68+dir) (lo : -2 ≤ dir) : 66 ≤ x := by omega
theorem small (old : Nat) (small : old ≤ 170) : old ≤ 180 := by omega
theorem collision (x f : Int) (origin : x≥66) (fast : f-x ≥ 3) (edge : f≤68) : False := by omega
theorem main_cap (x y : Nat) (same : y≤x+40) (no : x≤180) : y ≤ 220 := by omega
theorem coarse_cap (x y : Nat) (same : y≤x+40) (no : x≤210) : y ≤ 250 := by omega
theorem expiry (d : Nat) (s : d+4>5) : 2 ≤ d := by omega
theorem risk : ¬(2+4 ≤ (5:Nat)) := by omega
theorem prior (u k : Nat) (x : 17 ≤ u) (y : k ≥ u+7+1) : k ≥ 25 := by omega
theorem branch (d k : Nat) (p : d≥92) (t : d+40 ≤ k) : k ≥ 132 := by omega

#print axioms remote
#print axioms round
#print axioms hold
#print axioms interior
#print axioms small
#print axioms collision
#print axioms main_cap
#print axioms coarse_cap
#print axioms expiry
#print axioms risk
#print axioms prior
#print axioms branch
end Escapement
