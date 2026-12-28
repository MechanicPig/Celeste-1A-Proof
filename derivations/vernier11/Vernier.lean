import Init
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000
namespace Vernier

-- i indexes the physical trajectory. j is a paid position in the verifier.
-- The covering representative may be older, not necessarily its true parent.
theorem earliest (P : Nat → Prop) {j : Nat} (h : P j) :
    ∃ t, t ≤ j ∧ P t ∧ (∀ u, u < t → ¬P u) := by
  induction j using Nat.strongRecOn with
  | ind n ih =>
    by_cases ex : ∃ k, k < n ∧ P k
    · obtain ⟨k, l, p⟩ := ex
      obtain ⟨t, d, q, z⟩ := ih k l p
      exact ⟨t, by omega,q,z⟩
    · exact ⟨n, Nat.le_refl _, h, fun u l q => ex ⟨u,l,q⟩⟩

-- Simulation condition local to one putative successful history.
-- Coverage is a statement about a superset, not a parent edge in the game.
theorem awake (R spent : Nat → Nat → Prop) (n : Nat) (root : R 0 0)
    (discount : ∀ i j, i ≤ n → R i j → spent i j → ∃ k, k < j ∧ R i k)
    (process : ∀ i j, i < n → j ≤ i → R i j → ¬ spent i j → R (i+1) (j+1)) :
    ∃ t, t ≤ n ∧ R n t ∧ ¬ spent n t := by
  have lift : ∀ i, i ≤ n → ∃ j, j ≤ i ∧ R i j ∧ ¬ spent i j := by
    intro i
    induction i with
    | zero =>
      intro q
      refine ⟨0, by omega, root, ?_⟩
      intro f
      obtain ⟨t, l, _⟩ := discount 0 0 q root f
      omega
    | succ i ih =>
      intro q
      obtain ⟨j,h,r,m⟩ := ih (by omega)
      obtain ⟨t,d,p,z⟩ := earliest (R (i+1)) (process i j (by omega) h r m)
      refine ⟨t,by omega,p,?_⟩
      intro f
      obtain ⟨k,l,b⟩ := discount _ _ q p f
      exact z k l b
  exact lift n (Nat.le_refl _)

-- One-direction witness inclusion suffices. The reverse inequality is not assumed.
theorem earlierMask {k j t d : Nat} (a : k ≤ j) (b : j ≤ t) (c : t ≤ d) :
    k ≤ t ∧ j ≤ d := by omega
theorem oneWay {a b j k : Nat} (price : a ≤ b)
    (simulates : a+k ≤ b+j) (fits : b+j ≤ 2886) :
    a ≤ b ∧ a+k ≤ 2886 := by omega

-- The opening is tested by the centre strictly outside the top.
theorem centre {g h : Nat} (size : h ≤ 11) (test : 5360 < 2*g+h) :
    2675 ≤ g := by omega
theorem trigger {g h : Nat} (size : h ≤ 11) (touch : 2528 < g+h) :
    2518 ≤ g := by omega
theorem plateau {d z : Nat} (a : 39 ≤ d) (b : z ≤ 67) (e : d ≤ z) :
    30 ≤ d-8 ∧ 30 ≤ z-8 ∧ 70 ≤ d+53 := by omega
theorem closing {i t n : Nat} (a : 67 ≤ i) (b : n ≤ 87) (c : t+i ≤ n) :
    t ≤ 20 := by omega

theorem plateRead {t a b : Nat} (s : 50 ≤ b) (p : a+12 ≤ t) :
    60 ≤ b+(t-a-1) := by omega
theorem plateSide {t a b : Nat} (s : 3 ≤ b) (p : a+60 ≤ t) :
    60 ≤ b+(t-a-1) := by omega
theorem noSecond {i t : Nat} (s : 70 ≤ i) (p : i+120 ≤ t) : 138 < t := by omega
theorem graceEnd {a t : Nat} (press : a ≤ 38) (actual : t ≤ a+10) : t ≤ 48 := by omega
theorem slowEnd {a t : Nat} (last : a ≤ 48) (held : t ≤ a+14) : t ≤ 62 := by omega

-- Numeric thresholds for every possible length remaining after the first
-- date where the car can return. 6 velocity units per horizontal px/s.
abbrev Item := Nat × Nat × Nat
def horizontal (r : Item) : Bool :=
  let n := r.1
  let d := r.2.1
  let m := r.2.2
  decide (68 ≤ n ∧ n ≤ 87 ∧ d=n-77 ∧ m ≥ 1950 ∧
         (d > 0 → 148*d*(2*m+246*(d+1)) < (302-44-8*d)*72000))
def terms : List Item := [(68, 0, 29999),
(69, 0, 29999),
(70, 0, 29999),
(71, 0, 29999),
(72, 0, 29999),
(73, 0, 29999),
(74, 0, 29999),
(75, 0, 29999),
(76, 0, 29999),
(77, 0, 29999),
(78, 1, 29999),
(79, 2, 29063),
(80, 3, 18480),
(81, 4, 13128),
(82, 5, 9867),
(83, 6, 7652),
(84, 7, 6035),
(85, 8, 4791),
(86, 9, 3797),
(87, 10, 2976)]
theorem tariff : terms.all horizontal = true := by decide +kernel
theorem under {n t u : Nat} (k : (n,t,u) ∈ terms) (pos : 0 < t) :
    148*t*(2*u+246*(t+1)) < (302-44-8*t)*72000 := by
  have p := List.all_eq_true.mp tariff _ k
  simp only [horizontal, decide_eq_true_eq] at p
  exact p.2.2.2.2 pos

theorem bounce {a b : Int} (x : a ≤ 3600) (j : b+3600 ≤ a+2) :
    b ≤ 2 := by omega
theorem debit {s k : Int} (up : s ≤ 275*k) (enough : 0 < s) :
    1 ≤ k ∧ s-275 ≤ 275*(k-1) := by omega
theorem refund {s k : Int} (up : s ≤ 275*k) :
    s+275 ≤ 275*(k+1) := by omega
theorem reloadTail {r w : Nat} (k : 84 ≤ r) (e : 30 ≤ w) :
    139 ≤ 26+r+w := by omega
theorem lateTail {r w : Nat} (k : 110 ≤ r) (e : 30 ≤ w) :
    139 ≤ r+w := by omega
theorem paidMotion {r w : Nat} (k : 53 ≤ r)
    (a : r ≤ 57 → 86 ≤ w)
    (b : 58 ≤ r → r ≤ 60 → 81 ≤ w)
    (c : 61 ≤ r → r ≤ 67 → 78 ≤ w)
    (d : 68 ≤ r → r ≤ 109 → 71 ≤ w)
    (e : 110 ≤ r → 30 ≤ w) :
    139 ≤ r+w := by omega
theorem reset {r w : Nat} (k : 53 ≤ r)
    (a : r < 84 → 60 ≤ w)
    (b : 84 ≤ r → 30 ≤ w) :
    139 ≤ 26+r+w := by omega
theorem retreat {a b : Nat} (c : 31 ≤ b) (d : a < 28 → 86 ≤ b) :
    139 ≤ a+80+b := by omega
theorem detours : 139 ≤ 111+31 ∧ 139 ≤ 26+113 ∧
    139+40=179 := by decide
def arm0 : List Nat := [936, 939, 1044, 1098, 1050, 1229, 1032]
def arm1 : List Nat := [981, 1007, 1112, 1034, 986, 1165, 968]
theorem everyEast : arm0.all (fun a => decide (936 ≤ a)) = true := by decide +kernel
theorem everyWest : arm1.all (fun a => decide (968 ≤ a)) = true := by decide +kernel
theorem price {i j a : Nat} (first : 1679 ≤ i)
    (ticket : a ∈ arm0 ∨ a ∈ arm1) (covers : a ≤ j) : 2615 ≤ i+j := by
  rcases ticket with h|h
  · have h1 : 936 ≤ a := of_decide_eq_true (List.all_eq_true.mp everyEast a h)
    omega
  · have h1 : 968 ≤ a := of_decide_eq_true (List.all_eq_true.mp everyWest a h)
    omega
theorem side {i j a : Nat} (first : 1679 ≤ i)
    (ticket : a ∈ arm1) (covers : a ≤ j) : 2647 ≤ i+j := by
  have h1 : 968 ≤ a := of_decide_eq_true (List.all_eq_true.mp everyWest a ticket)
  omega
theorem units : 413+179+297+47=936 ∧ 2887-2615=272 ∧
    17*2615=44455 ∧ 17*2647=44999 := by decide +kernel

#print axioms earliest
#print axioms awake
#print axioms earlierMask
#print axioms oneWay
#print axioms centre
#print axioms trigger
#print axioms plateau
#print axioms closing
#print axioms plateRead
#print axioms plateSide
#print axioms noSecond
#print axioms graceEnd
#print axioms slowEnd
#print axioms tariff
#print axioms under
#print axioms bounce
#print axioms debit
#print axioms refund
#print axioms reloadTail
#print axioms lateTail
#print axioms paidMotion
#print axioms reset
#print axioms retreat
#print axioms detours
#print axioms everyEast
#print axioms everyWest
#print axioms price
#print axioms side
#print axioms units
end Vernier
