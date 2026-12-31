import Keel

namespace Jib

-- Physical hypotheses, not observations from the recorded route.
-- T is the first sensing time. In the last four reads a visit to the
-- low board and an ascent entirely above it have different ceilings.
theorem clock {t : Nat}
    (hit : t ≤ 15 → 160 ≤ 106 + 4*12 ∨ 175 ≤ 106 + 11*4 + 4*5) :
    83 < t + 8 + 29 + 31 := by omega

-- D plus the following reads use at most four non-vertical rises.
-- Bounds include the future upward offset already paid to a follower.
theorem reach {n : Nat} (h : 547000 ≤ 522000 + n*4001 + 4*3201) :
    4 ≤ n := by omega

theorem high {h j : Nat} (a : j ≤ 4)
    (b : 547000 ≤ h + 4*3201 + j*4001) :
    482000+9*4001 < h ∧ (j ≤ 1 → 482000+12*4001 < h) := by omega

-- East motion, speeds and remainders in thousandths. Speeds are rounded
-- up and saturated at 600000. x is an integer column.
def Free (x y p q speed : Int) : Prop :=
  275000 < speed → speed - 100 ≤ 60 * ((y-x)*1000 + q-p)

def Chain (x before after lastX : Int) : Prop :=
  316000 < after → x ≤ lastX →
    after ≤ before+41000 ∧ (914 ≤ x → after ≤ before)

structure Last (v : Int) where
  w : Int
  a : Int
  b : Int
  c : Int
  d : Int
  p : Int
  q : Int
  r : Int
  s : Int
  t : Int
  j : Int
  k : Int
  m : Int
  n : Int
  west : 908 ≤ w
  east : d ≤ 932
  residual : (-500 ≤ p ∧ p ≤ 500) ∧ (-500 ≤ q ∧ q ≤ 500) ∧
    (-500 ≤ r ∧ r ≤ 500) ∧ (-500 ≤ s ∧ s ≤ 500) ∧ (-500 ≤ t ∧ t ≤ 500)
  wa : Free w a p q j
  ab : Free a b q r k
  bc : Free b c r s m
  cd : Free c d s t n
  intoA : Chain a j k 925
  intoB : Chain b k m 925
  intoC : Chain c m n 926
  intoD : 440000 < v → v ≤ n+41000

theorem limit {v : Int} (p : Last v) : v ≤ 440000 := by
  apply Classical.byContradiction
  intro highV
  have west := p.west
  have east := p.east
  have residues := p.residual
  have n := p.intoD (by omega)
  have cd := p.cd (by omega)
  have mc := p.intoC (by omega) (by omega)
  have bc := p.bc (by omega)
  have kb := p.intoB (by omega) (by omega)
  have ab := p.ab (by omega)
  have ja := p.intoA (by omega) (by omega)
  have wa := p.wa (by omega)
  have noC := mc.2 (by omega)
  have noB := kb.2 (by omega)
  omega

-- At the first 3b step the downward acceleration contributes at most
-- 16 times 15.00005 to the sum of speeds. Height uses millionths
-- of a pixel (1/1000000); total speed uses units of 1/100000.
structure Rise where
  foot : Int
  total : Int
  corner : 153 ≤ foot
  gravity : 159000000 ≤ total + 16*1500005
  sweep : total * 4473933 * 10 ≤ ((175-foot)*1000000 + 500000 + 17) * 268435456

theorem credit (p : Rise) : False := by
  have := p.corner
  have := p.gravity
  have := p.sweep
  omega

-- Effective stamina is measured in quarters of the full bar. A neutral
-- grip can escrow one quarter, never spending it twice. m = upper speed
-- of a pending east release, or the unused sentinel -130000.
inductive Air : Nat → Nat → Int → Int → Prop where
  | start {v : Int} (left : v ≤ -104000) : Air 0 4 v (-130000)
  | step {i s s' d : Nat} {v m v' m' : Int}
      (prev : Air i s v m) (charge : s'+d ≤ s)
      (move : v' ≤ max (max v m) (-130000) + 11000 + 40000 * (d:Int))
      (retained : m' ≤ max m v') : Air (i+1) s' v' m'

theorem potential {i s : Nat} {v m : Int} (h : Air i s v m) :
    s ≤ 4 ∧ max v m + 40000 * (s:Int) ≤ 56000 + 11000 * (i:Int) := by
  induction h with
  | start left => omega
  | step prev charge move retained ih => omega

theorem cap {s : Nat} {v m : Int} (h : Air 11 s v m) :
    max v m ≤ 177000 := by
  have := potential h
  omega

structure Deck where
  s : Nat
  v : Int
  m : Int
  x : Int
  y : Int
  path : Air 11 s v m
  departure : x ≤ 140
  must : 160 ≤ y
  gap : max v m ≤ 177000 → (y-x)*1000 ≤ 18701

theorem stamina (p : Deck) : False := by
  have := p.gap (cap p.path)
  have := p.departure
  have := p.must
  omega

def Aperture (j : Nat) : Prop := ∃ v : Int, Nonempty (Last v) ∧ (v ≤ 440000 → 76 ≤ j)

theorem late {j} (p : Aperture j) : 76 ≤ j := by
  obtain ⟨_,⟨h⟩,e⟩ := p
  exact e (limit h)

inductive Passage : Nat → Prop where
  | plain {i j : Nat} (pre : 75 ≤ i)
      (apex : i = 75 → j ≤ 81 → Nonempty Deck)
      (brim : i = 76 → 81 ≤ j)
      (mid : i = 77 → j ≤ 79 → Nonempty Rise)
      (old : 78 ≤ i → i ≤ 80 → 79 ≤ j)
      (east : 81 ≤ i → i ≤ 82 → Aperture j)
      (free : 74 ≤ j) : Passage (i+j+80)
  | resetB {i j : Nat} (pre : 122 ≤ i) (wide : 74 ≤ j)
      (early : i = 122 → Aperture j) : Passage (i+j+40)
  | returnB {i j : Nat} (pre : 123 ≤ i) (post : 114 ≤ j) : Passage (i+j)
  | elsewhere {i j : Nat} (pre : 115 ≤ i) (post : 128 ≤ j) : Passage (i+j)

theorem joint {n} (h : Passage n) : 237 ≤ n := by
  cases h with
  | @plain i j pre apex brim mid old east free =>
    have a : i = 75 → 82 ≤ j := by
      intro x
      apply Classical.byContradiction
      intro bad
      exact (apex x (by omega)).elim stamina
    have b : i = 77 → 80 ≤ j := by
      intro x
      apply Classical.byContradiction
      intro bad
      exact (mid x (by omega)).elim credit
    have e : 81 ≤ i → i ≤ 82 → 76 ≤ j := fun x y => late (east x y)
    clear apex mid east
    omega
  | @resetB i j pre wide early =>
    have q : i = 122 → 76 ≤ j := fun x => late (early x)
    clear early
    omega
  | returnB pre post | elsewhere pre post => omega

theorem viaWest {t : Nat} (h : Shoal.Bill Passage 3 .west t) : 2742 ≤ t :=
  Shoal.total (by decide) joint h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Shoal.Bill Passage 3 f t)
    {t : Nat} (w : feasible t) : 2694 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := Shoal.total (by decide) joint h
    cases f <;> simp [Shoal.rate] at q <;> omega
  omega

theorem times : 2694*17=45798 ∧ 2887-2694=193 ∧ 193*17=3281 := by decide

#print axioms clock
#print axioms reach
#print axioms high
#print axioms limit
#print axioms credit
#print axioms potential
#print axioms cap
#print axioms stamina
#print axioms late
#print axioms joint
#print axioms viaWest
#print axioms chapter
#print axioms times
end Jib
