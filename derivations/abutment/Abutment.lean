import Init
namespace Abutment

-- Last contact in 5. Each ordinate comes from the external binary32
-- phase audit. Only phase 27 has a two-integer enclosure.
def low (i : Nat) := [0,0,0,1,2,3,4,5,7,9,11,13,15,18,21,23,
  26,30,33,36,40,44,47,51,55,59,63,67,72,76,80].getD (min i 30) 80
def high (i : Nat) := if i = 27 then 68 else low i
def grant (i s lag : Nat) := 766 + high i + high (min (s+13) (i+12+lag)) - low s
def early (i s : Nat) := 766 + high i + high (min (i+7) (s+13)) - low s
def valid (i s lag : Nat) : Bool :=
  decide (grant i s lag ≤ 855 ∧ grant i s lag ≤ 780+4*(i+lag) ∧ grant i s lag ≤ 779+5*(i+lag) ∧
    (early i s + 35 < 886 ∨ 23 ≤ i))
-- Check the finite envelopes, not a list of successful movies.
theorem curve : ((List.range 30).all (fun n => (List.range 3).all
    (fun d => valid (n+1) (n+1-d) 0 && valid (n+1) (n+1-d) 1))) = true := by decide
theorem rest : ((List.range 60).all (fun n =>
    decide (766 + high (min 13 (n+4)) ≤ 720 + 4*(n+12)))) = true := by decide

theorem prices (B i j lag : Nat) (arm : 20+i+lag ≤ j) (x : B ≤ 780 + 4*(i+lag))
    (y : B ≤ 779+5*(i+lag)) : B ≤ 700+4*j ∧ B ≤ 679+5*j := by omega

-- All periods below include the last-contact read itself.
theorem dry (B j t hot : Nat) (cut : B ≤ 700+4*j)
    (paid : t+j ≤ 72) (short : hot ≤ min t 30) :
    B*1000 + 5000*hot + 4001*(t-hot) < 1019000 := by omega
theorem dryCold (B j t : Nat) (cut : B ≤ 720+4*j) (paid : t+j ≤ 72) :
    B*1000 + 4001*t < 1019000 := by omega
theorem preSpring (B j r : Nat) (cut : B ≤ 679+5*j)
    (contact : 886 ≤ B+5*r) : 41 ≤ j+r := by omega
theorem preSpringCold (B j r : Nat) (cut : B ≤ 720+4*j)
    (contact : 886000 ≤ 1000*B+4001*r) : 41 ≤ j+r := by omega
theorem firstSeven (i j t B : Nat) (phase : 23 ≤ i)
    (start : i+20 ≤ j) (paid : j+t ≤ 72) (cap : B ≤ 855) :
    B+5*t+17 < 1019 := by omega
theorem noHotWB (r : Nat) (last : 8 ≤ r) : 10 < r+3 := by omega
theorem earlySpring (B j r t : Nat) (cap : B ≤ 700+4*j)
    (paid : j+r+t ≤ 72) (w : r ≤ 12) :
    B*1000 + 5000*r + 17000 + 4001*t < 1019000 := by omega
theorem launch (u m s : Nat) (turns : u+m+s ≤ 31) (pulse : m ≤ 10*u) :
    4001*m+3170*s ≤ 112028 := by
  by_cases h : u ≤ 2 <;> omega
theorem last (j r t : Nat) (cap : j+r+t ≤ 72) (first : 41 ≤ j+r) :
    t ≤ 31 ∧ 903000 + 112028 < 1019000 := by omega
theorem never (u m s : Nat) (turns : u+m+s ≤ 28) (pulse : m ≤ 10*u) :
    778000 + 4001*m+3170*s < 886000 ∧ 778000+60*4001 < 1019000 := by
  by_cases h : u ≤ 2 <;> omega

-- Separable interval credit after the front, then a single construction
-- per (time, phase, debt, cast age) in room 4.
def bonus (h t v : Nat) := if h ≥ t then min (h+v) 481000 else 0
theorem bonusLe (h k t v : Nat) (x : h ≤ k) : bonus h t v ≤ bonus k t v := by
  unfold bonus
  split <;> split <;> omega
def slide (h : Nat) (onPulse : Bool) : Nat :=
  max h (max (bonus h 461000 1000) (if onPulse then bonus h 474000 6000 else 0))
def lift (h d top add : Nat) := max h (min (h+d) (top+2000)) + add
theorem preserves (h k d top add : Nat) (same : h ≤ k) (pulse : Bool) :
    slide (lift h d top add) pulse ≤ slide (lift k d top add) pulse := by
  have l : lift h d top add ≤ lift k d top add := by unfold lift; omega
  have e := bonusLe _ _ 461000 1000 l
  have f := bonusLe _ _ 474000 6000 l
  unfold slide
  split <;> omega

theorem joins {α : Type} (T : Nat → α → Nat)
    (a : Nat → α) (v : Nat → Nat) (k : Nat)
    (base : v 0 ≤ T 0 (a 0))
    (edge : ∀ t, t < k → v t ≤ T t (a t) → v (t+1) ≤ T (t+1) (a (t+1))) :
    v k ≤ T k (a k) := by
  induction k with
  | zero => exact base
  | succ n prev =>
    exact edge n (by omega) (prev (fun i h => edge i (by omega)))

theorem entry (d e : Nat) (f : 49 ≤ d) (g : 72 ≤ e) :
    592 ≤ 95+104+98 + min (d+40) (min 91 111) + 94 + min (e+40) (min 117 120) := by omega
theorem finish (a : Nat) (p : 592 ≤ a) :
    1737 ≤ min (a+556+142+447) (a+556+146+568) ∧
    1862 ≤ a+556+146+568 := by omega
#print axioms curve
#print axioms rest
#print axioms prices
#print axioms dry
#print axioms dryCold
#print axioms preSpring
#print axioms preSpringCold
#print axioms firstSeven
#print axioms noHotWB
#print axioms earlySpring
#print axioms launch
#print axioms last
#print axioms never
#print axioms bonusLe
#print axioms preserves
#print axioms joins
#print axioms entry
#print axioms finish
end Abutment
