import Init
set_option maxHeartbeats 12000000
namespace Strake

-- All arguments are conditional. This is not a formal interpreter of the game.
-- Charging a duration, not necessarily a fresh date, at a stationary leaf.
theorem booking (realDay offered offset due last : Nat)
    (start : offered ≤ realDay)
    (promise : due ≤ offered + offset)
    (fail : realDay + offset ≤ last) :
    due ≤ last ∧ realDay + due ≤ last + offered := by omega

theorem intersection (a b c : Nat) (p : a ≤ c) (q : b ≤ c) : max a b ≤ c := by omega
theorem jointRate (q : Nat → Nat) (n : Nat)
    (step : ∀ i, i < n → q i ≤ q (i+1)) : q 0 ≤ q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.le_trans (ih (by intro i hi; exact step i (by omega))) (step n (by omega))

theorem successRibbon (tainted : Nat → Prop) (m n : Nat)
    (order : m ≤ n) (c : ¬ tainted n)
    (prop : ∀ i, m ≤ i → i < n → tainted i → tainted (i+1)) :
    ¬ tainted m := by
  induction n with
  | zero =>
    have z : m = 0 := by omega
    exact z.symm ▸ c
  | succ n ih =>
    by_cases last : m=n+1
    · exact last.symm ▸ c
    · exact ih (by omega) (fun t => c (prop n (by omega) (by omega) t))
        (fun i a b => prop i a (by omega))

-- The crop is defined on the physical delivery day, not a virtual boarding date.
theorem window (t : Nat) (lo : 105 ≤ t) :
    (105 ≤ t ∧ t ≤ 110) ∨ (111 ≤ t ∧ t ≤ 114) ∨ (115 ≤ t ∧ t ≤ 120) ∨ 121 ≤ t := by omega
theorem noSecondUse (a b : Nat) (h : a ≤ b) (k : b ≤ 120) : b-a < 150 := by omega
theorem oldLimit (hit : Nat) (h : 116 < hit) : ¬ (hit ≤ 116) := by omega
theorem cleanCut (t : Nat) (h : t ≤ 90) :
    144 - t ≥ 54 ∧ 121+3*8+5*(144-t)>240 ∧ t < 105 := by omega

-- Shift the entire stationary history, never the number of active mover slots.
theorem rebase (h r lo hi : Nat) (pay : lo ≤ h) (range : h ≤ hi)
    (limit : r ≤ 137) (first : h ≤ r) : r-h ≤ 137-lo ∧ lo ≤ hi := by omega
theorem lastDeck (h r : Nat) (rOk : h ≤ r) (late : 128 ≤ h) (early : r ≤ 137) :
    r-h ≤ 9 := by omega
theorem lateDist : 2134 + 3 + 5 < 2212 := by decide
theorem activation (h r : Nat) (clock : 121 ≤ h)
    (static : r < h → 138 ≤ r)
    (a : h = 121 → h ≤ r → r-h ≤ 16 → False)
    (b : h = 122 → h ≤ r → r-h ≤ 15 → False)
    (c : 123 ≤ h → h ≤ 124 → h ≤ r → r-h ≤ 14 → False)
    (d : 125 ≤ h → h ≤ 127 → h ≤ r → r-h ≤ 12 → False)
    (e : 128 ≤ h → h ≤ r → r-h ≤ 9 → False) : 138 ≤ r := by
  by_cases z : 138 ≤ r
  · exact z
  have le : h ≤ r := by
    by_cases x : r < h
    · exact (z (static x)).elim
    · omega
  by_cases x : h = 121
  · exact (a x le (by omega)).elim
  by_cases y : h = 122
  · exact (b y le (by omega)).elim
  by_cases w : h ≤ 124
  · exact (c (by omega) w le (by omega)).elim
  by_cases u : h ≤ 127
  · exact (d (by omega) u le (by omega)).elim
  · exact (e (by omega) le (by omega)).elim

-- A remote hop on S(h+6) attaches only below the deck. Next action is
-- not a directional dash frame. Universal height launch may start one later.
theorem earlyHeight (g v : Nat) (side : g ≤ 1151) (step : v ≤ 3170) :
    (g+1)*1000+2001+v < 1158000 := by omega
theorem cold (h : Nat) (a : 121 ≤ h) :
    167 ≤ h+7+39 ∧ 151 ≤ h+7+23 ∧ 151 ≤ h+7+27 ∧ 151 ≤ h+7+34 := by omega
theorem unclip (p : Nat) (hp : p ≥ 151) : p+16 ≥ 167 := by omega
theorem warm (r d : Nat) (a : 138 ≤ r) (p : d ≥ 9) :
    r+d-1 ≥ 109+d+28 := by omega
theorem noWest (h r : Nat) (a : 121 ≤ h) (b : 138 ≤ r) :
    h+8+29+30 > 187 ∧ r+8+29+30 > 187 := by omega
theorem noShiftExpiry (p expiry extra : Nat) (h : expiry ≤ p) :
    expiry+extra ≤ p+extra := by omega
theorem income (p f k : Nat) (ar : p ≥ f+k)
    (d : f ≥ 148) (x : k ≥ 32) : p ≥ 180 := by omega
theorem tops : 232+32 ≥ 264 ∧ 233+31 ≥ 264 ∧ 235+29 ≥ 264 ∧
    236+28 ≥ 264 ∧ 223+(188-147) ≥ 264 := by decide
theorem reverseDay (t w : Nat) (far : t ≥ 180)
    (early : t+w ≤ 188) : 175 ≤ t-5 ∧ t-5+w ≤ 183 ∧ w ≤ 8 := by omega
theorem reverseSum (p z : Nat) (i : p + z ≥ 189) :
    80+p+z+21 ≥ 261+1+28 := by omega

-- Counterfactual removal of weak obligations is NOT an estimate of the
-- real shortest crossing via any given room.
theorem rebuild : 260+26+29+29 ≥ 344 ∧ 260+26+18 ≥ 304 ∧ 225+80+22+21 ≥ 344 := by decide
theorem lowerTurn : 219-135 ≥ 80 ∧ 220-119 ≥ 80 ∧ 223-147+8 ≥ 80 ∧ 223-150+8 ≥ 80 ∧
    197-150 ≥ 40 ∧ 191-135 ≥ 40 ∧ 26+33+21 ≥ 80 ∧ 26+22+8 ≥ 40 := by decide
theorem payLow : 26+22+29<80 ∧ 26+25+29=80 ∧ 1180000+24*4001+1000=1277024 ∧
   1277024<1304000 ∧ 2016+6*(7+15)<2212 ∧ (325+6*41)*148<15*5900 := by decide
theorem lowerLoop (p q e v w : Nat) (a : p ≥ 106) (b : q ≥ 1)
    (vertical : e+v ≥ 80) (western : e+w ≥ 40) :
    p+q+157+e+v ≥ 344 ∧ p+q+157+e+w ≥ 304 := by omega
theorem highLoop : 127+157+26+5+29 ≥ 344 ∧ 127+157+26+8 ≥ 304 ∧
    146+157+1+40 ≥ 344 ∧ 146+157+1+6+8 ≥ 304 := by decide
theorem detours : 165+157+1+21 ≥ 344 ∧ 151+157+15+21 ≥ 344 ∧
    151+157+7+29 ≥ 344 ∧ 151+40+4*37+15 ≥ 344 ∧
    105+40+5*37+15 ≥ 344 := by decide
theorem chapter (toK bridge after upper : Nat)
    (a : 946 ≤ toK) (b : 748 ≤ bridge) (c : 936 ≤ after)
    (u : upper = 2887) : 2630 ≤ toK+bridge+after ∧ upper-2630=257 := by omega
theorem splitWest (s : Nat) (h : 968 ≤ s) : 946+748+s ≥ 2662 := by omega
theorem notDone : 2630*17=44710 ∧ 2887*17=49079 ∧ 2630 < 2886 := by decide

#print axioms booking
#print axioms intersection
#print axioms jointRate
#print axioms successRibbon
#print axioms window
#print axioms noSecondUse
#print axioms oldLimit
#print axioms cleanCut
#print axioms rebase
#print axioms lastDeck
#print axioms lateDist
#print axioms activation
#print axioms earlyHeight
#print axioms cold
#print axioms unclip
#print axioms warm
#print axioms noWest
#print axioms noShiftExpiry
#print axioms income
#print axioms tops
#print axioms reverseDay
#print axioms reverseSum
#print axioms rebuild
#print axioms lowerTurn
#print axioms payLow
#print axioms lowerLoop
#print axioms highLoop
#print axioms detours
#print axioms chapter
#print axioms splitWest
#print axioms notDone
end Strake
