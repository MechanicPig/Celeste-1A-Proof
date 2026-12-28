import Init
set_option maxHeartbeats 11000000
namespace Parapet

-- Permissions, not representative histories. pos is a possible delayed
-- impulse, west a possible westward refund if still funded.
structure Latent where
  pos : Nat
  west : Nat
def source (u : Nat) (x : Latent) := x.pos ≤ u ∧ x.west ≤ 1
def target (v : Nat) (x : Latent) :=
  (x.pos = 1 → v = 2) ∧ (x.west = 1 → v ≥ 1)
def convert (u : Nat) := if u = 0 then 1 else 2

theorem liftSound (u : Nat) (x : Latent)
    (h : source u x) : target (convert u) x := by
  unfold source at h
  unfold target convert
  split <;> constructor <;> intro <;> omega
theorem noCopyZero : source 0 ⟨0,1⟩ ∧ ¬target 0 ⟨0,1⟩ := by
  simp [source, target]
theorem noCopyOne : source 1 ⟨1,0⟩ ∧ ¬target 1 ⟨1,0⟩ := by
  simp [source, target]
theorem noNeedMore (u : Nat) (hu : u ≤ 1) (v : Nat)
    (hv : ∀ x, source u x → target v x) : convert u ≤ v := by
  have hw := hv ⟨u,1⟩ (by simp [source])
  simp [target] at hw
  unfold convert
  split <;> omega
theorem staleWidth : (-719 : Int) < 0 ∧ (-719 : Int) < 780 := by decide
theorem propagation (red : Nat → Prop) (n : Nat)
    (s : ∀ j, j < n → red j → red (j+1)) (z : ¬ red n) :
    ∀ j, j ≤ n → ¬red j := by
  induction n with
  | zero =>
    intro j h
    have e : j = 0 := by omega
    rw [e]
    exact z
  | succ n ih =>
    intro j h
    by_cases e : j=n+1
    · rw [e]; exact z
    · exact ih (by intro i hi; exact s i (by omega)) (fun a => z (s n (by omega) a)) j (by omega)
theorem notLate (p d t n : Nat) (e : p ≤ d) (a : d ≤ t) (q : t ≤ n) : p ≤ n := by omega
theorem cutDay (t : Nat) (ht : 105 ≤ t) (u : t ≤ 114) : 66 < t ∧ t ≤ 116 := by omega
theorem firstPrice (h : Nat) (p : h ≤ 112) (x : Nat) (z : x ≤ h) : x ≤ 114 := by omega
theorem secondPrice (h : Nat) (p : h ≤ 114) (x : Nat) (z : x ≤ h) : x ≤ 114 := by omega
theorem afterFailure (t : Nat)
    (h : 117 ≤ t → False) (v : 115 ≤ t → t ≤ 116 → False) :
    t ≤ 114 := by
  by_cases he : 117 ≤ t
  · exact (h he).elim
  by_cases hs : 115 ≤ t
  · exact (v hs (by omega)).elim
  · omega
theorem notTwice (a b : Nat) (h : a ≤ b) (u : b ≤ 114) : b - a < 150 := by omega
theorem lastStatic (t : Nat) (a : 105 ≤ t) (b : t ≤ 114) :
    t ≤ 109 ∨ (110 ≤ t ∧ t ≤ 116) := by omega
theorem newOffer (t a b : Nat) (h : a ≤ t ∧ t ≤ b) : min t b = t := by omega
theorem allH (h : Nat) (k : 120 < h ∨ (h=117 ∨ h=118 ∨ h=119 ∨ h=120)) :
    117 ≤ h := by omega
theorem controls : 78+1893+7479+15889 = 25339 := by decide
theorem clipH (h v : Nat) (a : 117 ≤ h) (e : v ≤ 132) (b : h ≤ v) :
    (h=117 ∧ v-h ≤ 15) ∨ (h=118 ∧ v-h ≤ 14) ∨
    (h=119 ∧ v-h ≤ 13) ∨ (h=120 ∧ v-h ≤ 12) ∨
    (h=121 ∧ v-h ≤ 11) ∨ (122 ≤ h ∧ v-h ≤ 10) := by omega
theorem exclusive (h v : Nat) (a : 117 ≤ h)
    (still : v ≤ h → 133 ≤ v) (p : h < v → h ≤ 120 → 133 ≤ v)
    (q : h < v → h = 121 → 133 ≤ v) (r : h < v → h ≥ 122 → 133 ≤ v) :
    133 ≤ v := by omega
theorem finalSpatial : 2134 + 3 + 5 + 62 + 7 < 2212 := by decide
theorem earlierExit (p q r : Nat) (a : 627 ≤ p) (b : 319 ≤ q)
    (c : 743 ≤ r) : 1689 ≤ p+q+r := by omega
theorem twoArms (p q : Nat) (h : p ≥ 1689) (a : 936 ≤ q ∨ 968 ≤ q) : 2625 ≤ p+q := by omega
theorem westArm (p q : Nat) (h : p ≥ 1689) (a : 968 ≤ q) : 2657 ≤ p+q := by omega
theorem unproven : 2625 < 2887 ∧ 2625*17=44625 ∧ 2887*17=49079 := by decide

#print axioms liftSound
#print axioms noCopyZero
#print axioms noCopyOne
#print axioms noNeedMore
#print axioms staleWidth
#print axioms propagation
#print axioms notLate
#print axioms cutDay
#print axioms firstPrice
#print axioms secondPrice
#print axioms afterFailure
#print axioms notTwice
#print axioms lastStatic
#print axioms newOffer
#print axioms allH
#print axioms controls
#print axioms clipH
#print axioms exclusive
#print axioms finalSpatial
#print axioms earlierExit
#print axioms twoArms
#print axioms westArm
#print axioms unproven
end Parapet
