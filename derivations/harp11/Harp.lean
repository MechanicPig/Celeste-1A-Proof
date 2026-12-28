import Init
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
namespace Harp

-- The inspection direction is forwards. A juncture is an abstract
-- stage vertex, including the day. These lemmas do not assume that the
-- boxes at two vertices have identical completions.
inductive Trace {V : Type} (step : V → V → Prop) : V → V → Prop where
| one (x : V) : Trace step x x
| cons {x y z : V} : step x y → Trace step y z → Trace step x z

theorem follows {V : Type} {step : V → V → Prop} {x z : V}
    {red : V → Prop} (p : Trace step x z)
    (keep : ∀ ⦃a b⦄, step a b → red a → red b) :
    red x → red z := by
  induction p with
  | one => exact id
  | cons h _ ih => exact fun a => ih (keep h a)

theorem necessary {V T : Type} {step : V → V → Prop} {x z : V}
    {red finish checkpoint : V → Prop} {ok : T → Prop} {token : V → T}
    (dye : ∀ a, checkpoint a → ¬ ok (token a) → red a)
    (carry : ∀ ⦃a b⦄, step a b → red a → red b)
    (law : ∀ a, finish a → ¬ red a) (p : Trace step x z)
    (cut : checkpoint x) (exit : finish z) : ok (token x) := by
  apply Classical.byContradiction
  intro h
  exact law z exit (follows p carry (dye x cut h))

theorem intersection {T V : Type} {q : T} {ok : T → Prop}
    {step : V → V → Prop} {red finish checkpoint : V → Prop} {token : V → T}
    (dye : ∀ a, checkpoint a → ¬ ok (token a) → red a)
    (carry : ∀ ⦃a b⦄, step a b → red a → red b)
    (law : ∀ a, finish a → ¬ red a)
    (lift : ∃ x z, token x = q ∧ Trace step x z ∧ checkpoint x ∧ finish z) :
    ok q := by
  obtain ⟨x,z,e,h,c,g⟩ := lift
  rw [← e]
  exact necessary dye carry law h c g

-- A raw state need not have a unique representative.
theorem simulate {V S : Type} {arc : V → V → Prop} {next : S → S → Prop}
    {covered : S → V → Prop}
    (motion : ∀ ⦃a b v⦄, next a b → covered a v → ∃ w, arc v w ∧ covered b w)
    {x z : S} (p : Trace next x z) :
    ∀ v, covered x v → ∃ w, Trace arc v w ∧ covered z w := by
  induction p with
  | one => exact fun v hv => ⟨v,.one v,hv⟩
  | cons h _ ih =>
    intro v hv
    obtain ⟨j,d,r⟩ := motion h hv
    obtain ⟨w,t,e⟩ := ih j r
    exact ⟨w,.cons d t,e⟩

theorem atMostMin {a b x : Nat} (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ min a b := by omega

-- Sensor time is an index between player updates. Detection is a call,
-- not the first decrement.
def phase (d : Nat) := min 30 (d-8)
theorem schedule (r d : Nat) : min 30 (r+d-(r+1+6+1)) = phase d := by
  unfold phase; omega
theorem later (d : Nat) : phase d ≤ phase (d+1) ∧ phase (d+1) ≤ phase d + 1 := by
  unfold phase; omega
theorem first (d : Nat) (h : d ≤ 8) : phase d = 0 := by unfold phase; omega
theorem noReturnThreat (j t d : Nat) (r : t ≤ j+77)
    (back : 68 ≤ d) : t - (j+d-1) < 11 := by omega

-- The last westbound slit is below g=2619, before the eligible motion;
-- the lower shaft is crossed elsewhere. Distinguish the two speed caps.
theorem finalCold (n : Nat) (h : 2674000 ≤ 2619000 + 4001*n) : 14 ≤ n := by omega
theorem finalWarm (n : Nat) (h : 2674 ≤ 2618+5*n) : 12 ≤ n := by omega
theorem finalWarmLoose (n : Nat) (h : 2674 ≤ 2619+5*n) : 11 ≤ n := by omega
theorem coldRidge (i j n : Nat) (ridge : i ≤ j) (order : j ≤ n)
    (h : 2674000 ≤ 2619000+4001*(n-j+1)) : i+13 ≤ n := by omega
theorem warmRidge (i j n : Nat) (ridge : i ≤ j) (order : j ≤ n)
    (h : 2674 ≤ 2619+5*(n-j+1)) : i+10 ≤ n := by omega
theorem afterSensor (i j n : Nat) (ridge : i ≤ j) (order : j ≤ n)
    (before : i ≤ 8 → 2616 ≤ 2561+6*i)
    (h : 2674 ≤ 2619+5*(n-j+1)) : 19 ≤ n := by
  have q := warmRidge i j n ridge order h
  omega
theorem armCeiling (r n T : Nat) (cost : 19 ≤ n) (limit : r+n ≤ T) :
    r ≤ T-19 := by omega
theorem horizon (n g goal : Nat) (days : n ≤ 200)
    (reach : goal*1000 ≤ g*1000+1000+n*4001) :
    goal ≤ g+3+n*4 := by omega

def steps (u : Nat) : Nat → Nat
| 0 => 0
| n+1 => steps u n + (2*u+492*(n+1))
theorem line (n u : Nat) : steps u n = n*(2*u+246*(n+1)) := by
  induction n with
  | zero => simp [steps]
  | succ n ih =>
    rw [steps, ih, Nat.succ_mul]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul,
               Nat.mul_left_comm, Nat.mul_comm]
    omega
theorem span (D n k u : Nat)
    (m : D*72000 ≤ (8*n)*72000 + k*steps u n) :
    (D-8*n)*72000 ≤ k*n*(2*u+246*(n+1)) := by
  rw [line, ← Nat.mul_assoc] at m
  rw [Nat.sub_mul]
  omega

-- The four terminal sinks and the clock interval covers are the finite
-- computational obligations. None of them uses an attained upper speed.
theorem activationA (d : Nat) (cap : d ≤ 128)
    (trip : ∃ r, 51 ≤ r ∧ r+19 ≤ d ∧
      (r ≤ 56 → 78 ≤ d-r) ∧ (57 ≤ r ∧ r ≤ 62 → 72 ≤ d-r) ∧
      (63 ≤ r ∧ r ≤ 109 → 66 ≤ d-r)) : False := by
  obtain ⟨r,a,b,c,f,g⟩ := trip
  omega
theorem activationB (d : Nat) (cap : d ≤ 102)
    (trip : ∃ r, 53 ≤ r ∧ r+19 ≤ d ∧ (r ≤ 83 → 50 ≤ d-r)) : False := by
  obtain ⟨r,a,b,c⟩ := trip
  omega
theorem zones {r s lo hi : Nat} (a : lo ≤ r) (b : r ≤ hi)
    (off : 70 ≤ r+s) : 70 ≤ hi+s ∧ lo+s ≤ r+s := by omega
theorem priceA (n : Nat) (unmoved : 129 ≤ n ∨
    (∃ r, 51 ≤ r ∧ r+19 ≤ n ∧
      (r ≤ 56 → 78 ≤ n-r) ∧ (57 ≤ r ∧ r ≤ 62 → 72 ≤ n-r) ∧
      (63 ≤ r ∧ r ≤ 109 → 66 ≤ n-r))) : 129 ≤ n := by
  rcases unmoved with x|h
  · exact x
  · by_cases u : n ≤ 128
    · exact False.elim (activationA n u h)
    · omega
theorem priceB (n fee : Nat) (charge : 26 ≤ fee)
    (unmoved : 103 ≤ n ∨ (∃ r, 53 ≤ r ∧ r+19 ≤ n ∧ (r ≤ 83 → 50 ≤ n-r))) :
    129 ≤ n + fee := by
  rcases unmoved with x|h
  · omega
  · by_cases u : n ≤ 102
    · exact False.elim (activationB n u h)
    · omega

theorem twoEdges (a b : Nat) (wide : 31 ≤ b) (fresh : a < 18 → 86 ≤ b) :
    129 ≤ a+80+b := by omega
theorem manyEdges (edges b : Nat) (h : 3 ≤ edges) (wide : 31 ≤ b) :
    142 ≤ edges*37+b := by omega
theorem core (j k m : Nat) (a : 129 ≤ j) (b : 237 ≤ k) (c : 47 ≤ m) :
    453 ≤ j+40+k+m := by omega
theorem aggregate (p t : Nat) (a : 1549 ≤ p) (b : 829 ≤ t) : 2378 ≤ p+t := by omega
theorem west (p t : Nat) (a : 1549 ≤ p) (b : 911 ≤ t) : 2460 ≤ p+t := by omega

def prices (one two script amount : Nat) : List Nat :=
  [one + amount,one + 549,one + 654,two + amount,two + 475,two + 654,script]
def eastList := prices 376 575 1032 453
def westList := prices 458 511 968 453
theorem eastCheck : (eastList.all fun t => decide (829 ≤ t)) = true := by decide
theorem westCheck : (westList.all fun t => decide (911 ≤ t)) = true := by decide
theorem clockCheck : 2378*17 = 40426 ∧ 2460*17 = 41820 ∧ 2887-2378 = 509 := by decide

#print axioms follows
#print axioms necessary
#print axioms intersection
#print axioms simulate
#print axioms atMostMin
#print axioms schedule
#print axioms later
#print axioms first
#print axioms noReturnThreat
#print axioms finalCold
#print axioms finalWarm
#print axioms finalWarmLoose
#print axioms coldRidge
#print axioms warmRidge
#print axioms afterSensor
#print axioms armCeiling
#print axioms horizon
#print axioms line
#print axioms span
#print axioms activationA
#print axioms activationB
#print axioms zones
#print axioms priceA
#print axioms priceB
#print axioms twoEdges
#print axioms manyEdges
#print axioms core
#print axioms aggregate
#print axioms west
#print axioms eastCheck
#print axioms westCheck
#print axioms clockCheck
end Harp
