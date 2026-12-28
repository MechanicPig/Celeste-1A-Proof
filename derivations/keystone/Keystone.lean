import Init
namespace Keystone

-- A mover reached via a normal side sweep cannot have been touched
-- while the entire body was still short of the separating strip.
theorem shutter (i y : Nat) (fast : y ≤ (i-1)*4 + 1)
    (cross : 19 ≤ y) : 6 ≤ i := by omega

theorem returnLate (ride hit finish d : Nat) (first : 6 ≤ ride)
    (waited : ride+8 ≤ hit) (again : hit ≤ finish)
    (last : d ≤ 8*(finish-hit+1)) (gate : 25 ≤ d) : 17 ≤ finish := by omega

theorem two (a b t : Nat) (fee : a+40+b+40 ≤ t)
    (ten : 15 ≤ a) (old : 14+11 ≤ b+1)
    (cold : a ≤ 16 → 14+13 ≤ b+1) : 121 ≤ t := by
  by_cases h : a ≤ 16
  · have := cold h
    omega
  · omega

theorem other (t : Nat) (price : 7+40+2*37 ≤ t ∨ 4*37 ≤ t) : 121 ≤ t := by omega

-- Simulation only in the cheaper direction; no need to know either
-- value function, and no conclusion about unmatched late states.
theorem dominate {a b w z : Nat} {fast slow : Nat → Prop}
    (late : w + 121 ≤ b) (eligible : a < w + 121)
    (replace : ∀ y, slow y → ∃ x, fast x ∧ x ≤ y) (suffix : slow z) :
    ∃ x, fast x ∧ a + x < b + z := by
  obtain ⟨x,h,l⟩ := replace z suffix
  exact ⟨x,h,by omega⟩

theorem price (a w : Nat) (row : a ≤ 2099) (stamp : w ≥ 1979) :
    a < w+121 := by omega
theorem thresholds : 1978+121=2099 ∧ 1979+121=2100 ∧ 121+412=533 ∧
    533<567 ∧ 2354+533=2887 ∧ 1252+533=1785 ∧ 1252+412=1664 := by decide
end Keystone
#print axioms Keystone.shutter
#print axioms Keystone.returnLate
#print axioms Keystone.two
#print axioms Keystone.other
#print axioms Keystone.dominate
#print axioms Keystone.price
#print axioms Keystone.thresholds
