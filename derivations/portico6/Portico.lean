import Init
set_option maxHeartbeats 1800000
namespace Portico

/- Certificate interface. A card can only justify the stated predicate and
   deadline, not an equality of optimum values for all its members. -/
structure Offer where
  date : Nat
  lo   : Nat
  hi   : Nat
  col  : Nat
  rate : Nat
def Offer.covers (p : Offer) (t g x v : Nat) : Prop :=
  p.date ≤ t ∧ p.lo ≤ g ∧ g ≤ p.hi ∧ x ≤ p.col ∧ v + 6 ≤ 6 * p.rate

theorem offerOrder (p : Offer) {d t g x v : Nat}
    (h : p.covers d g x v) (k : d ≤ t) : p.covers t g x v := by
  unfold Offer.covers at *
  exact ⟨Nat.le_trans h.1 k,h.2⟩

theorem atomic (C : Offer → Prop) (d g x v : Nat)
    (q : ∃ p, C p ∧ p.covers d g x v)
    (safe : ∀ p, C p → p.covers d g x v → 102 ≤ p.date)
    : 102 ≤ d := by
  obtain ⟨p,c,h⟩ := q
  exact Nat.le_trans (safe p c h) h.1

theorem future (C : Offer → Prop) (d g x v n T : Nat)
    (q : ∃ p, C p ∧ p.covers d g x v)
    (safe : ∀ p, C p → p.covers d g x v → T ≤ p.date + n)
    : T ≤ d+n := by
  obtain ⟨p,c,h⟩ := q
  have := safe p c h
  have := h.1
  omega

theorem positiveMask (P : Prop) (uncovered : ¬P → False) : P :=
  Classical.byContradiction uncovered

theorem filters (P B D E : Prop)
    (early : P → B ∨ D) (defer : P → D → B ∨ E) (last : P → E → B) :
    P → B := by
  intro x
  exact (early x).elim id (fun y => (defer x y).elim id (last x))

-- suffix shadow sufficient for a bad-budget proof; not a converse
def Shadows {X : Type} (F : X → Nat → Prop) (a b : X) (c d : Nat) : Prop :=
  ∀ n, F b n → ∃ m, F a m ∧ c + m ≤ d + n
theorem shadowBound {X : Type} (F : X → Nat → Prop) (a b : X) (c d T : Nat)
    (s : Shadows F a b c d) (lb : ∀ n, F a n → T ≤ c+n) :
    ∀ n, F b n → T ≤ d+n := by
  intro n f
  obtain ⟨m,t,k⟩ := s n f
  exact Nat.le_trans (lb m t) k
theorem sameEarlier {X : Type} (F : X → Nat → Prop) (a : X) {c d : Nat} (cheaper : c ≤ d) :
    Shadows F a a c d := fun n h => ⟨n,h,Nat.add_le_add_right cheaper n⟩
theorem stack {X : Type} {F : X → Nat → Prop} {a b e : X} {c d k : Nat}
    (s : Shadows F a b c d) (t : Shadows F b e d k) : Shadows F a e c k := by
  intro n h
  obtain ⟨j,f,u⟩ := t n h
  obtain ⟨i,g,v⟩ := s j f
  exact ⟨i,g,Nat.le_trans v u⟩

theorem firstSplit (d : Nat) : d ≤ 109 ∨ (110 ≤ d ∧ d ≤ 118) ∨ 119 ≤ d := by omega
theorem tagLimit (d : Nat) (h : d ≤ 109) : d < 115-5 := by omega
theorem longWidth (x : Nat) (h : x ≤ 2023) : x < 2092 ∧ x ≤ 2031 := by omega
theorem wholeFirst (t : Nat) (x : 102 ≤ t) : t + 17 ≥ 119 := by omega
theorem clipDay (d k : Nat) (a : 102 ≤ d) (b : d + k ≤ 119) : k ≤ 17 := by omega
theorem horizontal (t : Nat) (b : 110 ≤ t) : 118 ≤ t+8 ∧ 119 ≤ t+9 := by omega
theorem twoSlots : (8+18)*16667 < 500000 := by decide
theorem remote (x d n : Nat) (h : x ≤ 2134) (g : d ≤ 6) (f : n ≤ 5) :
    x+d+n < 2212 := by omega
theorem relativeV (r d : Nat) (a : 120 ≤ r) (c : 1 ≤ d) :
    109+d+10 ≤ r+d-1 ∧ 106+14 ≤ r := by omega
theorem lastContact (r d j t : Nat) (a : 120 ≤ r) (c : 1 ≤ d) (m : t ≤ 109+d+j) :
    t+10 ≤ r+d-1+j := by omega
theorem upCold (s : Nat)
    (arm : 121+1 ≤ s ∨ 129 ≤ s ∨ 110+16 ≤ s ∨ 110+7+15 ≤ s ∨ 120+7 ≤ s) :
    145 ≤ s+23 ∧ 129 ≤ s+7 := by omega
theorem firstSlab (d t : Nat) (a : 102 ≤ t) (i : 26 < d) :
    129 ≤ t+d := by omega
theorem release (d t : Nat) (c : 129 ≤ t) (i : 15 < d) : 145 ≤ t+d := by omega
theorem earlyDrop (h n : Nat) (b : 1324 ≤ h) (k : h ≤ 1306 + 8*n) : 4 ≤ n+1 := by omega
theorem lateDrop (h n : Nat) (b : 1345 ≤ h) (k : h ≤ 1306 + 8*n) : 6 ≤ n+1 := by omega
theorem fifth (v a b : Int) (x : -1 ≤ v) (y : v ≤ 1) (p : v ≤ a) (q : -v ≤ b) :
    -1 ≤ a ∧ -1 ≤ b := by omega
theorem collapse (x y z : Nat) (t : x+10 ≤ y) (v : 204 ≤ x+z) :
    214 ≤ y+z := by omega
theorem westCold (t w : Nat) (k : 8 ≤ w) (h : 167 ≤ t ∨ 175 ≤ t+w) :
    175 ≤ t+w := by omega
theorem westFlow (t w u : Nat) (a : t+10 ≤ u) (k : 175 ≤ t+w) :
    185 ≤ u+w := by omega
theorem oldThermal (r s : Nat) (h : 120 ≤ r) (u : 171 ≤ s) :
    185 ≤ s+(r-106) := by omega
theorem returnFee (r s : Nat) (h : 120 ≤ r) (u : 168 ≤ s+40) :
    155 ≤ s+(r-93) := by omega
theorem resetC (t : Nat) (k : 155 ≤ t) :
    214 ≤ t+26+34 ∧ 185 ≤ t+26+8 := by omega
theorem shortCycle (t : Nat) (k : 102 ≤ t) :
    294 ≤ t+40+40+37+40+14+21 := by omega
theorem longCycle (t n : Nat) (k : 102 ≤ t) (h : 4 ≤ n) :
    294 ≤ t+40+37*n+15 ∧ 265 ≤ t+40+37*n := by omega
theorem charges (t v w : Nat) (h : 214 ≤ t+v) (k : 185 ≤ t+w) (l : 155 ≤ t) :
    294 ≤ t+80+v ∧ 265 ≤ t+80+w ∧ 236 ≤ t+80+1 := by omega
theorem route (n : Nat) (r : 664 ≤ n ∨ 666 ≤ n ∨ 859 ≤ n) :
    1559 ≤ 738+157+n := by omega
theorem completeBound (a b : Nat) (h : 1559 ≤ a) (k : 849 ≤ b ∨ 931 ≤ b) :
    2408 ≤ a+b := by omega
theorem westBound (a b : Nat) (h : 1559 ≤ a) (k : 931 ≤ b) : 2490 ≤ a+b := by omega
theorem timeP : 2408*17=40936 ∧ 2490*17=42330 ∧ 2887-2408=479 := by decide

#print axioms offerOrder
#print axioms atomic
#print axioms future
#print axioms positiveMask
#print axioms filters
#print axioms shadowBound
#print axioms sameEarlier
#print axioms stack
#print axioms firstSplit
#print axioms tagLimit
#print axioms longWidth
#print axioms wholeFirst
#print axioms clipDay
#print axioms horizontal
#print axioms twoSlots
#print axioms remote
#print axioms relativeV
#print axioms lastContact
#print axioms upCold
#print axioms firstSlab
#print axioms release
#print axioms earlyDrop
#print axioms lateDrop
#print axioms fifth
#print axioms collapse
#print axioms westCold
#print axioms westFlow
#print axioms oldThermal
#print axioms returnFee
#print axioms resetC
#print axioms shortCycle
#print axioms longCycle
#print axioms charges
#print axioms route
#print axioms completeBound
#print axioms westBound
#print axioms timeP
end Portico
