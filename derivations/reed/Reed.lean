import Init

namespace Reed
-- Inputs are arbitrary. A cell need not have a realizing input.
theorem covered {S : Type} (step : S → S → Prop) (covers : Nat → S → Prop)
    (path : Nat → S) (start : covers 0 (path 0))
    (edges : ∀ i, step (path i) (path (i+1)))
    (keep : ∀ i s v, covers i s → step s v → covers (i+1) v) :
    ∀ n, covers n (path n) := by
  intro n
  induction n with
  | zero => exact start
  | succ k ih => exact keep k _ _ ih (edges k)

theorem reject {S : Type} (G : S → Prop) (cover : Nat → S → Prop)
    (cost boundary : Nat) (s : S) (inside : cover cost s)
    (empty : ∀ n, n < boundary → ∀ z, cover n z → ¬ G z)
    (atGate : G s) : boundary ≤ cost := by
  exact Nat.le_of_not_lt (fun p => empty cost p s inside atGate)

-- A seven-step density argument is not needed: six before the final four suffice.
theorem shaft (steps idle : Nat) (n : steps+idle = 6)
    (f0 : idle ≤ 1) (width : steps*6 ≤ 24) : False := by omega
theorem high (v : Nat) (h : v ≤ 385) :
    (v+40)*1201 + 1 ≤ 512000 := by omega
theorem renew (k i : Nat) (a : k ≤ 12) (r : i ≤ 4)
    (left : 16 < k+i) : False := by omega
theorem turn (cost refund retained : Int) (h : cost*retained < 0)
    (w : refund = cost ∨ refund*retained < 0) : refund*retained < 0 := by
  cases w with
  | inl e => rw [e]; exact h
  | inr c => exact c

-- Motion and timer inequalities in units of .001.
theorem tier (k : Nat) (h : k ≤ 7) : 15001*k*166667 + 40000 ≤
    (250*k+1)*10000000 := by omega
theorem early (t left : Nat) (a : t ≥ 13) (v : left + t ≤ 18) :
    left ≤ 6 := by omega
theorem credit (c u n z : Nat) (b : c ≤ 1000) (a : u ≤ 2830)
    (r : 1000*n+z ≤ c+u) : n ≤ 3 := by omega
theorem clock (a b : Nat) (one : b-a ≤ 5)
    (no : b-a ≥ 12) : False := by omega

-- Prices are for intervals bounded by first arrivals, not the
-- sum of a fastest subpath and an unverified transfer cost.
theorem exits (e f : Nat) (a : 65 ≤ e ∨ 67 ≤ e) (b : 62 ≤ f ∨ 59 ≤ f) :
    65 ≤ e ∧ 59 ≤ f := by omega
theorem detour (e f : Nat)
    (a : 65+40 ≤ e ∨ 112 ≤ e ∨ 111 ≤ e)
    (b : 59+40 ≤ f ∨ 111 ≤ f) : 204 ≤ e+f := by omega
theorem firstSix (e f : Nat) (a : 204 ≤ e+f) :
    604 ≤ 95+104+e+89+f+112 := by omega
theorem fallback (e f : Nat) (a : 63+40 ≤ e) (b : 59+40 ≤ f) :
    602 ≤ 95+104+e+89+f+112 := by omega
theorem narrow (d : Nat) (w : d ≤ 24) (b : 3*650*100 ≤ 6000*(d+1)+60) :
    False := by omega
theorem chamber (d : Nat) (w : d ≤ 51) (b : 5*650*100 ≤ 6000*(d+1)+60) :
    False := by omega
theorem expire (before used : Nat) (x : before ≤ 509)
    (i : used ≤ 3) : before + used*1751 < 6000 := by omega
theorem cap (v : Nat) (a : v ≤ 650) : v*1201+1 ≤ 800000 := by omega
theorem needOld (a b : Nat) (a0 : 65 ≤ a) (b0 : 62 ≤ b)
    (pay : a+b ≤ 127) : a < 67 ∧ b < 63 := by omega
theorem forks (e g west : Nat) (a : 604 ≤ e) (b : 603 ≤ g)
    (w : e+g+146+568 ≤ west) :
    1796 ≤ e+g+142+447 ∧ 1921 ≤ west := by omega
theorem price (x : Nat)
    (b : x < 1796 → (1796 ≤ x ∨ 1921 ≤ x)) : 1796 ≤ x := by omega
theorem joined (a b : Nat)
    (r : 65+40 ≤ a ∨ 112 ≤ a ∨ 111 ≤ a) (s : 62+40 ≤ b ∨ 111 ≤ b) :
    607 ≤ 95+104+a+89+b+112 := by omega
theorem routes (p m : Nat) (x : 607 ≤ p) (y : 603 ≤ m) :
    1799 ≤ p+m+142+447 ∧ 1924 ≤ p+m+146+568 := by omega
theorem report (c : Nat) (a : 1796 ≤ c) (b : c ≤ 2887) :
    30532 ≤ 17*c ∧ 17*c ≤ 49079 ∧ 2887-c ≤ 1091 := by omega
theorem globalPrice (x : Nat) (b : x < 1799 → (1799 ≤ x ∨ 1924 ≤ x)) (ub : x ≤ 2887) :
    30583 ≤ 17*x ∧ 17*x ≤ 49079 ∧ 2887-x ≤ 1088 := by omega

#print axioms covered
#print axioms reject
#print axioms shaft
#print axioms high
#print axioms renew
#print axioms turn
#print axioms tier
#print axioms early
#print axioms credit
#print axioms clock
#print axioms exits
#print axioms detour
#print axioms firstSix
#print axioms fallback
#print axioms forks
#print axioms price
#print axioms report
#print axioms narrow
#print axioms chamber
#print axioms expire
#print axioms cap
#print axioms needOld
#print axioms joined
#print axioms routes
#print axioms globalPrice
end Reed
