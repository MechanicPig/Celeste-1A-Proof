import Init
namespace Portico

-- Saturation when a high plate is confined to the other side.
def cap (right : Bool) (h : Nat) := if right then min h 2126000 else h

theorem cross (h u v cost : Nat) (approach : u ≤ 2123000)
    (before : u ≤ h) (finish : v ≤ u + cost) :
    cap false v ≤ cap true h + cost := by
  simp [cap]; omega

theorem east (h z : Nat) (right : Bool) (dom : cap right h ≤ z) :
    cap true h ≤ z := by
  cases right <;> simp [cap] at * <;> omega

theorem pre (h z : Nat) (right : Bool)
    (dom : cap right h ≤ z) (low : h ≤ 2126000) : h ≤ z := by
  cases right <;> simp [cap] at * <;> omega

-- A cart which has moved must have a prior contact. Pending height
-- credit may be retained by the relaxation even if the actor falls.
theorem trigger (q : Nat → Nat) (mono : ∀ i, q i ≤ q (i+1))
    (t n : Nat) (old : 2088000 ≤ q t) (time : t ≤ n) : 2088000 ≤ q n := by
  induction n with
  | zero => have := Nat.eq_zero_of_le_zero time; subst t; exact old
  | succ n ih =>
    by_cases h : t ≤ n
    · exact Nat.le_trans (ih h) (mono _)
    · have : t = n+1 := by omega
      subst t; exact old

-- Inverting a saturated height grant on the integer lattice.
def grant (h b c : Nat) := if b ≤ h then max c h else h
def inv (y b c : Nat) := if y ≤ c then min y b else y
theorem inversion (h b c y : Nat) :
    y ≤ grant h b c ↔ inv y b c ≤ h := by
  unfold grant inv
  split <;> split <;> omega

-- At an actual side transfer the SAME age must index both invoices.
theorem notJoined {Age : Type} (offer demand : Nat → Age → Nat)
    (T t h : Nat) (a : Age)
    (grid : ∀ r j, 35 ≤ r → r ≤ T → offer r j < demand (T-r) j)
    (past : 35 ≤ t) (origin : h ≤ offer t a)
    (next : t ≤ T → demand (T-t) a ≤ h) : T < t := by
  by_cases z : t ≤ T
  · have := grid t a past z; have := next z; omega
  · omega

theorem price (body : Nat) (known : 27 ≤ body)
    (interval : body ≤ 31) :
    min (body+40) (min (28+5-2+40) (2*37)) = body+40 := by omega

theorem dominance (a b r u g p : Nat) (earlier : a ≤ 2099)
    (canReplay : r ≤ u) (date : 1979 ≤ g + p)
    (loopFee : g+p+121 ≤ b) : a+r < b+u := by omega

theorem oneSlot (a b r u : Nat) (earlier : a ≤ 2099)
    (canReplay : r ≤ u) (loopFee : 1968+31+40+121 ≤ b) :
    a+r+61 ≤ b+u := by omega

theorem bill (d w rest west : Nat)
    (a : min (62+80) (min (4*37) (min 152 (35+28+5-2+80))) ≤ d)
    (b : min (66+80) (min (4*37) (min 152 (35+28+5-2+80))) ≤ w)
    (c : 419 ≤ rest) (e : 540 ≤ west) :
    1674 ≤ 1113+d+rest ∧ 1799 ≤ 1113+w+west := by omega

theorem crossover (t : Nat) (early : t+19*37 ≤ 1673 ∨ t+822 ≤ 1798) :
    t+20 ≤ 996 := by omega

#print axioms cross
#print axioms east
#print axioms pre
#print axioms trigger
#print axioms inversion
#print axioms notJoined
#print axioms price
#print axioms dominance
#print axioms oneSlot
#print axioms bill
#print axioms crossover
end Portico
