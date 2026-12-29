import Pier

namespace Rise

-- Record the two new finite implications separately. Mapping the actual
-- floating point engine to these premises requires the arguments in Rise.
-- A displacement moves by an integer n after rounding remainder + step.
-- Assume the scaled summed float has the stated implications.
-- At either half-integer bounding the zero cell, ties select zero.
def Rounded (half r step n : Int) : Prop :=
  -half ≤ r ∧ r ≤ half ∧
  (0 < n → half < r + step) ∧ (n < 0 → r + step < -half)

theorem direction {half r step n : Int} (h : Rounded half r step n) :
    (step ≤ 0 → n ≤ 0) ∧ (0 ≤ step → 0 ≤ n) := by
  obtain ⟨a,b,c,d⟩ := h
  constructor
  · intro s
    apply Classical.byContradiction
    intro t
    have := c (by omega)
    omega
  · intro s
    apply Classical.byContradiction
    intro t
    have := d (by omega)
    omega

-- Times measured in units of 10^-6 seconds, with upward rounding of
-- each decrement. 100000 is rounded down from the initial binary32 0.1.
theorem lock {entry read : Nat} (fresh : 38 ≤ entry)
    (later : entry < read) (last : read ≤ 41) :
    (read-entry)*16667 < 100000 := by omega

inductive Third (b : Nat) : Nat → Prop where
  | direct {d c : Nat} (wide : 87 < d) (guarded : b ≤ 148 → 92 < d)
      (spend : d+40 ≤ c) : Third b c
  | reset {c : Nat} (spend : 28-2+72+40 ≤ c) : Third b c
  | visits {c : Nat} (spend : 3*37+39-2 ≤ c) : Third b c

theorem first4 {m : Bool} {a b c : Nat} (x : Pier.Start a m)
    (y : Pier.Second m b) (z : Third b c) : 397 ≤ a+b+c := by
  have lo := Pier.first3 x y
  have start := (Pier.sameDay x).1
  cases z with
  | direct wide special paid =>
    by_cases short : b ≤ 148
    · have := special short
      omega
    omega
  | reset paid => omega
  | visits paid => omega

def Prefix (p : Nat) : Prop :=
  ∃ (a b c e f g : Nat) (m : Bool), Pier.Start a m ∧ Pier.Second m b ∧ Third b c ∧
    233 ≤ e ∧ (f,g) ∈ Chapter.bought ∧ a+b+c+e+f+g ≤ p

theorem firstK {p : Nat} (h : Prefix p) : 949 ≤ p := by
  obtain ⟨a,b,c,e,f,g,m,x,y,z,edge,pair,spent⟩ := h
  have four := first4 x y z
  have prices := Chapter.early (p:=627+f+g) ⟨f,g,pair,Nat.le_refl _⟩
  omega

def Bill (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m v b, Prefix p ∧ Chapter.Journey v m ∧ (v=56 ∨ v=86) ∧ Pier.Suffix f b ∧ p+m+b ≤ t

theorem charge {f : Chapter.First} {t : Nat} (h : Bill f t) : 1724 + Pier.rate f ≤ t := by
  obtain ⟨p,m,v,b,start,leg,finish,pay,total⟩ := h
  have x := firstK start
  have y := Chapter.through leg finish
  have z := Pier.tail pay
  omega

theorem viaWest {t : Nat} (h : Bill .west t) : 2729 ≤ t := charge h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill f t)
    {t : Nat} (w : feasible t) : 2674 ≤ t := by
  by_cases short : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w short
    have q := charge h
    cases f <;> simp [Pier.rate] at q <;> omega
  omega

theorem clock : 2674*17=45458 ∧ 2729*17=46393 ∧ 2887-2674=213 := by decide

#print axioms direction
#print axioms lock
#print axioms first4
#print axioms firstK
#print axioms charge
#print axioms viaWest
#print axioms chapter
#print axioms clock
end Rise
