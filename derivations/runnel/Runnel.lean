import Init
namespace Runnel

-- Only a forward simulation is needed; no assertion that all histories
-- reaching a cell have the same optimal suffix.
theorem forward {S : Type} (step : S → S → Prop) (atDay : Nat → S → Prop)
    (cut : S → Prop) (v : Nat → S) (n : Nat)
    (start : atDay 0 (v 0))
    (keep : ∀ t s u, atDay t s → step s u → cut u ∨ atDay (t+1) u)
    (moves : ∀ t, step (v t) (v (t+1))) :
    (∃ i, i ≤ n ∧ cut (v i)) ∨ atDay n (v n) := by
  induction n with
  | zero => exact .inr start
  | succ n ih =>
    rcases ih with ⟨i,hi,c⟩|a
    · exact .inl ⟨i,by omega,c⟩
    · rcases keep _ _ _ a (moves n) with c|h
      · exact .inl ⟨n+1,by omega,c⟩
      · exact .inr h

-- Inverting a capped benefit. The one chosen branch need not be optimal.
theorem backward (x d target cap : Int) (ok : target ≤ cap) :
    target ≤ max x (min (x+d) cap) ↔ target ≤ x ∨ target-d ≤ x := by omega
theorem overflowCap (x d target cap : Int) (lt : cap < target) :
    target ≤ max x (min (x+d) cap) ↔ target ≤ x := by omega
theorem inverseStep (h low take cap target : Int) (fit : target ≤ cap) :
    (low ≤ h ∧ target ≤ min cap (h+take)) ↔ max low (target-take) ≤ h := by omega
theorem arm (h : Nat) (b : h ≤ 440000) : h+4001 < 445000 := by omega
theorem slat (f : Int) (h : f-11 < -475) : f ≤ -465 := by omega
theorem vacancy (x : Int) (a : 820 ≤ x) (b : x ≤ 835) :
    816 < x+4 ∧ x-4 < 832 := by omega
theorem reload4 (d : Nat) (h : 547000 ≤ 394000+16000+21000+d*4001) :
    26 ≤ d ∧ 92 ≤ 28-2+d+40 := by omega
theorem cannotAdd (i j : Nat) (left : i ≥ 105) (right : j ≥ 91)
    (noOld : i = 105 → j ≥ 92) : 197 ≤ i+j := by omega
theorem before6 (i j : Nat) (h : 197 ≤ i+j) :
    610 ≤ 95+104+i+j+102+112 := by omega
theorem lip (f : Int) (p : f ≥ -2514) : f-2-11 > -2528 := by omega
theorem thermal (h : Nat) (a : h ≤ 2549000) :
    h+4001 < 2554994 := by omega
theorem lastDecline (a b c : Nat) (entrance : 39 ≤ a)
    (upper : 14 ≤ b) (shaft : 11 ≤ c) :
    63 ≤ a+b+c-1 := by omega
theorem power (a b : Nat) (l : 63 ≤ a ∨ 86 ≤ a) (coat : 168 ≤ b) :
    271 ≤ a+40+b := by omega
theorem earlyRock (n trigger : Nat) (old : 23 ≤ trigger)
    (early : n < 35) : n < trigger+12 := by omega
theorem sidePair (t k u : Nat) (start : t ≥ 35)
    (tied : 16 ≤ u+k) : 88 ≤ t-1+k+u+38 := by omega
theorem away (x : Nat) (z : 4*40+26 ≤ x ∨ 5*37 ≤ x) : 168 ≤ x := by omega
theorem alternative (a b : Nat) (before : 2*40 ≤ a ∨ 3*37 ≤ a)
    (l : 56+80 ≤ b) : 273 ≤ a+57+b := by omega
theorem normal (x : Nat) (d : 271 ≤ x ∨ 273 ≤ x) : 473 ≤ 155+x+47 := by omega
theorem cassette (a b : Nat)
    (path : (37 ≤ a ∧ 5*37+104 ≤ b) ∨ (2*37 ≤ a ∧ 7*37 ≤ b)) :
    481 ≤ 155+a+b := by omega
theorem stillLow (n : Nat) (d : n ≤ 20) : 2216+16+9+9+n*6+21 < 2411 := by omega
theorem westFees (a : Nat) (mask : 21+80 ≤ a ∨ 28+80 ≤ a ∨ 3*37 ≤ a) :
    594 ≤ a+148+345 := by omega
theorem converge (e w : Nat)
    (eRoute : e ≥ 473 ∨ e ≥ 481 ∨ e ≥ 484)
    (wRoute : w ≥ 121+e ∨ w ≥ 594) : e ≥ 473 ∧ w ≥ 594 := by omega
theorem charge (a b c d : Nat) (head : 610 ≤ a) (middle : 603 ≤ b)
    (east : 473 ≤ c) (west : 594 ≤ d) :
    1828 ≤ a+b+142+c ∧ 1953 ≤ a+b+146+d := by omega
theorem within (m : Nat) (cost : m ≤ 1952) :
    m-26*37-30+20 ≤ 980 := by omega
theorem reject (x : Nat) (lower : x < 1828 → 1828 ≤ x ∨ 1953 ≤ x) (upper : x ≤ 2887) :
    31076 ≤ 17*x ∧ 17*x ≤ 49079 ∧ 2887-x ≤ 1059 := by omega
theorem compare (x tail : Nat) (a : 2414 ≤ x)
    (t : 473 ≤ tail) : 2887 ≤ x + tail := by omega
theorem westDate (x tail : Nat) (a : 2293 ≤ x)
    (t : 594 ≤ tail) : 2887 ≤ x+tail := by omega

#print axioms forward
#print axioms backward
#print axioms overflowCap
#print axioms inverseStep
#print axioms arm
#print axioms slat
#print axioms vacancy
#print axioms reload4
#print axioms cannotAdd
#print axioms before6
#print axioms lip
#print axioms thermal
#print axioms lastDecline
#print axioms power
#print axioms earlyRock
#print axioms sidePair
#print axioms away
#print axioms alternative
#print axioms normal
#print axioms cassette
#print axioms stillLow
#print axioms westFees
#print axioms converge
#print axioms charge
#print axioms within
#print axioms reject
#print axioms compare
#print axioms westDate
end Runnel
