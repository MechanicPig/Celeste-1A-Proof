import Init

namespace Underpass

-- Accounting uses *paid* advances. One simulation direction suffices;
-- there is no premise relating the two unknown optimal cost functions.
def Covers (A B : Nat → Prop) : Prop :=
  ∀ t, B t → ∃ u, A u ∧ u ≤ t

theorem chain {A B C : Nat → Prop}
    (ab : Covers A B) (bc : Covers B C) : Covers A C := by
  intro t ct
  obtain ⟨v,bv,vt⟩ := bc _ ct
  obtain ⟨u,au,uv⟩ := ab _ bv
  exact ⟨u,au,Nat.le_trans uv vt⟩

theorem prune {A B : Nat → Prop} {a b t : Nat}
    (sim : Covers A B) (cost : a < b) (tail : B t) :
    ∃ u, A u ∧ a+u < b+t := by
  obtain ⟨u,v,h⟩ := sim _ tail
  exact ⟨u,v,by omega⟩

-- Adjacent witness at t=18-k has the same answer for any earlier
-- countdown and for any later one, respectively.
theorem monotoneTest {a k b : Nat} (ha : a < k) (hb : k ≤ b)
    (hk : k ≤ 17) : 0 < 18-k ∧ a + (18-k) < 18 ∧ 18 ≤ b + (18-k) := by omega

-- A distinguishing matched-input experiment is not a proof of different
-- minimum future costs; it only refutes stepwise observational identity.
theorem test {S W O : Type} (run : S → W → O) {a b : S} {w : W}
    (different : run a w ≠ run b w) : ¬(∀ u, run a u = run b u) :=
  fun all => different (all w)

def slat (h s : Nat) :=
  max (if s ≤ h + 19000 then min (h+1000) (s+2000) + 5000 else 0)
      (if s ≤ h + 7000 then min (h+7000) (s+2000) + 4001 else 0)
def rise (h : Nat) := max (h+5000) (max (slat h 2128000) (slat h 2160000))
theorem orderS {x y : Nat} (le : x ≤ y) (s : Nat) : slat x s ≤ slat y s := by
  unfold slat
  split <;> split <;> split <;> split <;> omega

theorem order {x y : Nat} (le : x ≤ y) : rise x ≤ rise y := by
  have h := orderS le 2128000
  have j := orderS le 2160000
  unfold rise
  omega

def ceiling : Nat → Nat
  | 0 => 2126000
  | n+1 => rise (ceiling n)
theorem ten : ceiling 10 = 2186001 := by decide

theorem high (z : Nat → Nat) (h : z 0 ≤ 2126000)
    {n : Nat} (rules : ∀ i, i < n → z (i+1) ≤ rise (z i)) :
    z n ≤ ceiling n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact Nat.le_trans (rules n (by omega)) (order (ih (fun i l => rules i (by omega))))

theorem extra (n m : Nat) (le : n ≤ m) : ceiling n ≤ ceiling m := by
  induction m with
  | zero => simp [show n = 0 by omega]
  | succ m ih =>
    by_cases sm : n ≤ m
    · have v := ih sm
      rw [ceiling]
      unfold rise
      omega
    · simp [show n = m+1 by omega]

theorem shaft (z : Nat → Nat) (h : z 0 ≤ 2126000) {n : Nat}
    (rules : ∀ i, i < n → z (i+1) ≤ rise (z i)) (go : 2187000 ≤ z n) :
    11 ≤ n := by
  by_cases hn : n ≤ 10
  · have up := Nat.le_trans (high z h rules) (extra n 10 hn)
    rw [ten] at up
    omega
  · omega

-- Lower and upper shaft: directed downward displacements in 10^(-6) px.
theorem fall (n : Nat) (first : n ≤ 14 →
    (6000000 ≤ 5253179+500000 ∨ 17000000 ≤ 15002534+1000000)) :
    15 ≤ n := by omega

theorem returnPrice {n k r : Nat}
    (low10 : 15 ≤ n) (low9b : 14+11 ≤ k+1)
    (path : n + k + 76 ≤ r ∨ 5+38+2*37 ≤ r ∨ 4*37 ≤ r) :
    115 ≤ r := by omega

theorem gate {a w e : Nat} (cross : w+115 ≤ e) (paid : a ≤ 2099)
    (start : 1985 ≤ w ∨ a+1 ≤ w+115) : a < e := by omega

theorem cuts {w : Nat}
    (paid : (∃ i, i+59 ≤ w ∧ i ≥ 1926) ∨ (∃ i, i+135 ≤ w ∧ i ≥ 1850)) :
    1985 ≤ w := by
  rcases paid with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega

theorem budget {w r : Nat}
    (transfer : 115+409 ≤ r ∨ 567 ≤ r) :
    524 ≤ r ∧ (1172 ≤ w → 1696 ≤ w+r) ∧ (2363 ≤ w → 2887 ≤ w+r) := by omega

theorem ledger :
    17*2*2*18=1224 ∧ 1224-200=1024 ∧ 1024+2*2*3=1036 ∧
    956+200=17*2*2*17 ∧ 2463 + 409 < 2887 ∧ 2489 > 2477 ∧
    2080+383=2463 ∧ 2080+815=2895 ∧ 2463+815=3278 ∧
    1172+min 409 524=1581 := by decide

end Underpass
#print axioms Underpass.chain
#print axioms Underpass.prune
#print axioms Underpass.monotoneTest
#print axioms Underpass.test
#print axioms Underpass.order
#print axioms Underpass.high
#print axioms Underpass.shaft
#print axioms Underpass.fall
#print axioms Underpass.returnPrice
#print axioms Underpass.gate
#print axioms Underpass.cuts
#print axioms Underpass.budget
#print axioms Underpass.ledger
