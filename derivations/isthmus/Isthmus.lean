import Init
namespace Isthmus

-- A stop set may contain more than one gate.  No length bound, no
-- assumed number or order of intermediate visits.
inductive Walk (edge : Nat → Nat → Prop) (o : Nat) : Nat → Prop where
 | root : Walk edge o o
 | extend {x y} : Walk edge o x → edge x y → Walk edge o y

theorem shore {edge : Nat → Nat → Prop} {o g : Nat} (S : Nat → Prop)
    (hin : S o) (hout : ¬ S g) (closed : ∀ x y, S x → edge x y → S y) :
    ¬ Walk edge o g := by
  have go : ∀ t, Walk edge o t → S t := by
    intro t w
    induction w with
    | root => exact hin
    | extend _ e ih => exact closed _ _ ih e
  exact fun w => hout (go _ w)

-- A horizontal nudge at most 5 cannot skip a 5-column witness band.
theorem stripe (l x y : Int) (west : x < l) (east : l ≤ y) (dx : y ≤ x + 5) :
    l ≤ y ∧ y ≤ l+4 := by omega

-- Vertical envelope, in thousandths.  The upper and lower monotone
-- maps do NOT make any claim that two real poses are interchangeable.
def plate (z s u : Nat) :=
  max (if s ≤ z + 19000 then min (z+1000) (s+2000) + u else 0)
      (if s ≤ z + 7000 then min (z+7000) (s+2000) + min 4001 u else 0)
def drop (z s : Int) := if s ≤ z+3000 then min (z+3000) (s+1000) else z
theorem monoP (s u x y : Nat) (le : x ≤ y) : plate x s u ≤ plate y s u := by
  unfold plate
  split <;> split <;> split <;> split <;> omega
theorem monoD (s x y : Int) (le : x ≤ y) : drop x s ≤ drop y s := by
  unfold drop
  split <;> split <;> omega

-- The proof also allows a one-off moving source to be used at any t.
-- The porting obligation is to prove that its grant never overtakes
-- the computed recurrence at t. Multiple contacts use the last one.
theorem cover (step : Nat → Nat) (mono : ∀ a b, a ≤ b → step a ≤ step b)
    (z cap : Nat → Nat) (n : Nat) (start : z 0 ≤ cap 0)
    (more : ∀ t, t < n → step (cap t) ≤ cap (t+1))
    (move : ∀ t, t < n → z (t+1) ≤ step (z t) ∨ z (t+1) ≤ cap (t+1)) :
    z n ≤ cap n := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have last := ih (fun t h => more t (by omega)) (fun t h => move t (by omega))
    rcases move n (by omega) with q|q
    · exact Nat.le_trans q (Nat.le_trans (mono _ _ last) (more _ (by omega)))
    · exact q

theorem lease (r h : Nat) (prev : h ≤ 1166 + 16 + 3*(r+2)+6)
    : h ≤ 1199+5*r := by omega

-- Prepay positive mover offsets without losing a possible plate
-- bonus. 1128 is too low even with debt; 1288 and 1328 cannot
-- saturate while any debt could remain. d need not be integral pixels.
def lift (h : Nat) := max (h+5000) (max (plate h 1128000 5000)
  (max (plate h 1288000 5000) (plate h 1328000 5000)))
theorem addDebt (h d b : Nat) (pay : h+d ≤ b)
    (limit : d ≤ 55000) (low : 1199000 ≤ b) (high : b ≤ 1283000) :
    lift h + d ≤ lift b := by
  have upper (s : Nat) (enough : 1288000 ≤ s) :
      plate h s 5000 + d ≤ max (b+5000) (plate b s 5000) := by
    unfold plate
    split <;> split <;> split <;> split <;> omega
  have lower : plate h 1128000 5000 + d ≤ b+5000 := by
    unfold plate
    split <;> split <;> omega
  have one := upper 1288000 (by decide)
  have two := upper 1328000 (by decide)
  unfold lift
  omega

-- The calendar is a disjoint partition of future Level.Update calls.
-- A paused frame may be paid and be in neither subset.
theorem meter (live camera paid other : Nat)
    (partition : live + camera + other ≤ paid) (required : 40 ≤ camera) :
    live + 40 ≤ paid := by omega

-- At most one shared simulation read per cut in the same room.
theorem joint {a b c k n : Nat}
    (cut : a+b ≤ n+1) (within : a ≤ n) (one : c ≤ a) (two : k ≤ b) :
    c + (k-1) ≤ n := by omega

theorem middle (p q gate : Nat)
    (enter : 95 ≤ p) (exit : 67 ≤ q)
    (path : p+120+q+231 ≤ gate ∨
      p+40+19+3*37+259 ≤ gate) :
    513 ≤ gate := by omega

theorem tally {opening from6 at9 after : Nat}
    (s : 557 ≤ opening) (v : 513 ≤ from6) (n : 139 ≤ at9)
    (e : 412 ≤ after ∨ 531 ≤ after) :
    1621 ≤ opening+from6+at9+after := by omega

theorem lastEast {b w a : Nat} (earlier : a ≤ 2099)
    (first : 1981 ≤ w) (elapsed : w+119 ≤ b) : a < b := by omega
theorem arithmetic :
    1150082 < 1152000 ∧ 95+104+98+75+94+91 = 557 ∧
    40+95+68+68=271 ∧ 7*40+23≥302 ∧ 6*40+20+21+23≥302 ∧
    7*37+61≥302 ∧ 4*40+12+36+28+23=259 ∧
    59+2*40=139 ∧ 139+85+148+40=412 ∧
    15+40+24+40=119 ∧ 5+40+2*37=119 ∧
    119+412=531 ∧ 1209+531=1740 ∧ 1621*17=27557 ∧
    2356+531=2887 ∧ 2475+412=2887 := by decide
end Isthmus
#print axioms Isthmus.shore
#print axioms Isthmus.stripe
#print axioms Isthmus.monoP
#print axioms Isthmus.monoD
#print axioms Isthmus.cover
#print axioms Isthmus.lease
#print axioms Isthmus.addDebt
#print axioms Isthmus.meter
#print axioms Isthmus.joint
#print axioms Isthmus.middle
#print axioms Isthmus.tally
#print axioms Isthmus.lastEast
#print axioms Isthmus.arithmetic
