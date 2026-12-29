import Rise

namespace Skew

/- Splitting one interval does not assume lattice-valued game speed.
   Scale the actual real number by any common integral denominator.
   For binary32, 2^149 suffices. The endpoint 30000 is a sentinel. -/
def upper (cap lo : Nat) := if 3000 ≤ lo then cap else min cap (lo+54)
def Below (unit value cap : Nat) : Prop := cap = 30000 ∨ value ≤ cap*unit

inductive Issued (cap : Nat) : Nat → Nat → Nat → Prop
  | first {lo} : Issued cap lo lo (upper cap lo)
  | later {lo a b} (another : upper cap lo < cap)
      (tail : Issued cap (upper cap lo) a b) : Issued cap lo a b

theorem advances {lo cap : Nat} (less : upper cap lo < cap) :
    lo < upper cap lo := by
  by_cases sat : 3000 ≤ lo
  · simp [upper, sat] at less
  simp only [upper, if_neg sat] at less ⊢
  omega

theorem spread (unit value cap lo : Nat) (bounds : lo ≤ cap)
    (lower : lo*unit ≤ value) (high : Below unit value cap) :
    ∃ a b, Issued cap lo a b ∧ a ≤ b ∧ a*unit ≤ value ∧ Below unit value b := by
  by_cases h : Below unit value (upper cap lo)
  · have nonempty : lo ≤ upper cap lo := by
      unfold upper
      split
      · exact bounds
      · omega
    exact ⟨lo,upper cap lo,.first,nonempty,lower,h⟩
  have lt : upper cap lo < cap := by
    have no : upper cap lo ≠ cap := by intro e; rw [e] at h; exact h high
    have weak : upper cap lo ≤ cap := by
      unfold upper
      split
      · exact Nat.le_refl _
      · exact Nat.min_le_left _ _
    omega
  have above : upper cap lo * unit ≤ value := by
    unfold Below at h
    omega
  obtain ⟨a,b,emit,valid,l,r⟩ := spread unit value cap (upper cap lo) (Nat.le_of_lt lt) above high
  exact ⟨a,b,.later lt emit,valid,l,r⟩
termination_by cap-lo
decreasing_by
  have := advances lt
  omega

theorem tailBand {cap lo : Nat} (p : 3000 ≤ lo) :
    upper cap lo = cap := by simp [upper,p]

-- An intermediate passage of f<=5 does not imply an actual transition.
-- Assume an inventory-empty first line, no queued direction and no
-- unused multiplier. The physical shaft argument allows no new issue in
-- at most two more updates. It is not necessary to assume e=d.
structure Start (a : Nat) (m : Bool) : Prop where
  covered : ∃ e d : Nat, 80 ≤ e ∧ e ≤ d ∧ d+40 ≤ a ∧ (e ≤ 82 → d-e ≤ 2 → m = false)

theorem start {a : Nat} {m : Bool} (x : Start a m) :
    120 ≤ a ∧ (a ≤ 122 → m = false) := by
  obtain ⟨e,d,lo,within,price,cover⟩ := x.covered
  constructor
  · omega
  · intro t
    exact cover (by omega) (by omega)

inductive Second (mark : Bool) : Nat → Prop where
  | direct {e d b : Nat} (lip : 102 < e) (ray : mark = false → 104 < e)
      (elapsed : e ≤ d) (paid : d + 40 ≤ b) : Second mark b
  | reset {b : Nat} (paid : 28-2+84+40 ≤ b) : Second mark b
  | revisit {b : Nat} (paid : 3*37+7+33-2 ≤ b) : Second mark b

theorem first3 {m : Bool} {a b : Nat} (x : Start a m) (y : Second m b) :
    265 ≤ a+b := by
  obtain ⟨h,c⟩ := start x
  cases y with
  | direct lip ray elapsed paid =>
    by_cases small : a ≤ 122
    · have := ray (c small)
      omega
    omega
  | reset paid => omega
  | revisit paid => omega

inductive Third (b : Nat) : Nat → Prop where
  | direct {d c : Nat} (wide : 88 < d) (narrow : b ≤ 148 → 92 < d)
      (paid : d+40 ≤ c) : Third b c
  | reset {c : Nat} (paid : 28-2+72+40 ≤ c) : Third b c
  | revisit {c : Nat} (paid : 3*37+39-2 ≤ c) : Third b c

theorem first4 {m : Bool} {a b c : Nat} (x : Start a m) (y : Second m b)
    (z : Third b c) : 398 ≤ a+b+c := by
  have one := (start x).1
  have two := first3 x y
  cases z with
  | direct wide narrow paid =>
    by_cases limit : b ≤ 148
    · have := narrow limit
      omega
    omega
  | reset paid => omega
  | revisit paid => omega

def Prefix (p : Nat) : Prop :=
  ∃ (a b c e f g : Nat) (m : Bool), Start a m ∧ Second m b ∧ Third b c ∧
    233 ≤ e ∧ (f,g) ∈ Chapter.bought ∧ a+b+c+e+f+g ≤ p

theorem firstK {p : Nat} (h : Prefix p) : 950 ≤ p := by
  obtain ⟨a,b,c,e,f,g,m,x,y,z,edge,pair,spent⟩ := h
  have four := first4 x y z
  have prices := Chapter.early (p:=627+f+g) ⟨f,g,pair,Nat.le_refl _⟩
  omega

def Bill (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m v b, Prefix p ∧ Chapter.Journey v m ∧ (v=56 ∨ v=86) ∧ Pier.Suffix f b ∧ p+m+b ≤ t

theorem charge {f : Chapter.First} {t : Nat} (h : Bill f t) : 1725 + Pier.rate f ≤ t := by
  obtain ⟨p,m,v,b,start0,journey,finish,tail,spent⟩ := h
  have x := firstK start0
  have y := Chapter.through journey finish
  have z := Pier.tail tail
  omega

theorem viaWest {t : Nat} (h : Bill .west t) : 2730 ≤ t := charge h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill f t)
    {t : Nat} (w : feasible t) : 2675 ≤ t := by
  by_cases short : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w short
    have q := charge h
    cases f <;> simp [Pier.rate] at q <;> omega
  omega

theorem clock : 2675*17=45475 ∧ 2730*17=46410 ∧ 2887-2675=212 := by decide

#print axioms advances
#print axioms spread
#print axioms tailBand
#print axioms start
#print axioms first3
#print axioms first4
#print axioms firstK
#print axioms charge
#print axioms viaWest
#print axioms chapter
#print axioms clock
end Skew
