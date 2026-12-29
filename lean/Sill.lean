import Skew

namespace Sill

-- Thousandths. H already includes any still usable upward movement
-- of the old carrier. New dash requests add no height to the envelope.
theorem reach {n : Nat} (last : 547000 ≤ 514000 + 8000 + n*4001) :
    7 ≤ n := by omega

theorem clock {t : Nat} (cover : 175 ≤ 106 + 11*4 + (t-11)*12) :
    81 < t+8+29+31 := by omega

theorem cutoff {k h : Nat} (remaining : k ≤ 7) (due : 547000 ≤ h+k*4001) :
    482000+9*4001 < h ∧ (k ≤ 4 → 482000+12*4001 < h) := by omega

-- x and y are integer centres. p, q are horizontal remainders
-- floored in thousandths. u = min(600000, ceil(1000 * speed)).
-- Each disjunction involving a wall check is a physical hypothesis.
def Free (x y p q u : Int) : Prop :=
  426000 < u → u-100 ≤ 60 * (1000 * (y-x) + q-p)

def Impulse (x before after : Int) : Prop :=
  468000 < after → x ≤ 924 →
    after ≤ before+41000 ∧ (915 ≤ x → after ≤ before)

structure Last (v : Int) where
  a : Int
  b : Int
  c : Int
  d : Int
  p : Int
  q : Int
  r : Int
  s : Int
  u : Int
  w : Int
  z : Int
  west : 908 ≤ a
  east : d ≤ 932
  pa : -500 ≤ p ∧ p ≤ 500
  pb : -500 ≤ q ∧ q ≤ 500
  pc : -500 ≤ r ∧ r ≤ 500
  pd : -500 ≤ s ∧ s ≤ 500
  ab : Free a b p q u
  bc : Free b c q r w
  cd : Free c d r s z
  intoB : Impulse b u w
  intoC : Impulse c w z
  write : 550000 < v → v ≤ z+41000

theorem limit {v : Int} (t : Last v) : v ≤ 550000 := by
  apply Classical.byContradiction
  intro high
  have a := t.west
  have d := t.east
  have p := t.pa
  have q := t.pb
  have r := t.pc
  have s := t.pd
  have paid := t.write (by omega)
  have z := t.cd (by omega)
  have wc := t.intoC (by omega) (by omega)
  have w := t.bc (by omega)
  have ub := t.intoB (by omega) (by omega)
  have u := t.ab (by omega)
  have noB := ub.2 (by omega)
  have noC := wc.2 (by omega)
  omega

-- The last useful east-chain observation is only needed for day 81.
-- The weaker price below does not depend on its existence.
inductive Passage : Nat → Prop where
  | plain {i j : Nat} (pre : 75 ≤ i)
      (apex : i = 75 → 81 ≤ j) (brim : i = 76 → 80 ≤ j)
      (cap : 77 ≤ i → i ≤ 80 → 79 ≤ j)
      (east : i = 81 → ∃ v : Int, Nonempty (Last v) ∧ (v ≤ 550000 → 75 ≤ j))
      (wide : 74 ≤ j) : Passage (i + j + 80)
  | resetB {i j : Nat} (pre : 122 ≤ i) (post : 114 ≤ j) : Passage (i+j)
  | returnB {i j : Nat} (pre : 123 ≤ i) (post : 114 ≤ j) : Passage (i+j)
  | elsewhere {i j : Nat} (pre : 115 ≤ i) (post : 128 ≤ j) : Passage (i+j)

theorem lesser {i j : Nat} (pre : 75 ≤ i)
    (apex : i = 75 → 81 ≤ j) (brim : i = 76 → 80 ≤ j)
    (cap : 77 ≤ i → i ≤ 80 → 79 ≤ j) (wide : 74 ≤ j) :
    235 ≤ i+j+80 := by omega

theorem handoff {n : Nat} (h : Passage n) : 236 ≤ n := by
  cases h with
  | @plain i j pre apex brim cap east wide =>
    have full : i = 81 → 75 ≤ j := by
      intro k
      obtain ⟨_, ⟨t⟩, price⟩ := east k
      exact price (limit t)
    clear east
    omega
  | resetB pre post | returnB pre post | elsewhere pre post => omega

def Prefix (room : Nat → Prop) (p : Nat) : Prop :=
  ∃ (a b c e f g : Nat) (m : Bool), Skew.Start a m ∧ Skew.Second m b ∧ Skew.Third b c ∧
    room e ∧ (f,g) ∈ Chapter.bought ∧ a+b+c+e+f+g ≤ p

theorem through5 {a b c e : Nat} {m : Bool}
    (x : Skew.Start a m) (y : Skew.Second m b) (z : Skew.Third b c) (n : Passage e) :
    634 ≤ a+b+c+e := by
  have cost := Skew.first4 x y z
  have later := handoff n
  omega

theorem firstK {room : Nat → Prop} {price p : Nat}
    (floor : ∀ {e}, room e → price ≤ e) (h : Prefix room p) : 717 + price ≤ p := by
  obtain ⟨a,b,c,e,f,g,m,x,y,z,edge,pair,spent⟩ := h
  have four := Skew.first4 x y z
  have bound := floor edge
  have rates := Chapter.early (p:=627+f+g) ⟨f,g,pair,Nat.le_refl _⟩
  omega

def Bill (room : Nat → Prop) (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m v b, Prefix room p ∧ Chapter.Journey v m ∧ (v=56 ∨ v=86) ∧ Pier.Suffix f b ∧ p+m+b ≤ t

theorem total {f : Chapter.First} {room : Nat → Prop} {price t : Nat}
    (floor : ∀ {e}, room e → price ≤ e) (h : Bill room f t) :
    1492 + price + Pier.rate f ≤ t := by
  obtain ⟨p,m,v,b,start0,journey,finish,tail,spent⟩ := h
  have x := firstK floor start0
  have y := Chapter.through journey finish
  have z := Pier.tail tail
  omega

theorem secondary {f : Chapter.First} {t : Nat} (h : Bill (fun e => 235 ≤ e) f t) :
    2677 ≤ t := by
  have r := total (price:=235) (fun x => x) h
  cases f <;> simp [Pier.rate] at * <;> omega

theorem viaWest {t : Nat} (h : Bill Passage .west t) : 2733 ≤ t := total handoff h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Passage f t)
    {t : Nat} (w : feasible t) : 2678 ≤ t := by
  by_cases short : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w short
    have q := total handoff h
    cases f <;> simp [Pier.rate] at q <;> omega
  omega

theorem times : 2678*17=45526 ∧ 2733*17=46461 ∧ 2887-2678=209 := by decide

#print axioms reach
#print axioms clock
#print axioms cutoff
#print axioms limit
#print axioms lesser
#print axioms handoff
#print axioms through5
#print axioms firstK
#print axioms total
#print axioms secondary
#print axioms viaWest
#print axioms chapter
#print axioms times
end Sill
