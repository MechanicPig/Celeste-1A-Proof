import Init
namespace Frontier
/- General finite-threshold argument. "seen t p" is the cost to the
   checkpoint, not any assertion that a game's suffix is viable. -/
theorem delay (a b p q : Int) : q - p ≤ b - a ↔ a - p ≤ b - q := by
  omega

theorem pinned (a b p q u : Int) (x : p ≤ a) (y : q ≤ b)
    (control : a + b = u) (goal : p + q ≥ u) : p = a ∧ q = b := by
  omega

theorem localPrice (p q t spent future : Int) :
    (t - p ≤ spent ∧ q - t ≤ future) ↔
    (q - future ≤ t ∧ t ≤ p + spent) := by
  omega

-- Any subset of tests firing by at least one deadline per history,
-- never before the left date, exists iff *all* tests safe on the left
-- together fire by the right deadlines. No convexity assumption.
theorem firstOf {I K : Type} (seen : I → K → Int)
    (lo hi : I → Int) :
    (∃ pick : K → Prop,
      (∀ i k, pick k → lo i ≤ seen i k) ∧
      (∀ i, ∃ k, pick k ∧ seen i k ≤ hi i)) ↔
    (∀ i, ∃ k, (∀ j, lo j ≤ seen j k) ∧ seen i k ≤ hi i) := by
  constructor
  · intro h i
    obtain ⟨_, lower, someHit⟩ := h
    obtain ⟨k, accepted, before⟩ := someHit i
    exact ⟨k, fun j => lower j k accepted, before⟩
  · intro h
    exact ⟨fun k => ∀ j, lo j ≤ seen j k, fun i _ ok => ok i, h⟩

-- No decomposition into smaller adjacent links can skip a gap in
-- the permissible cost coordinates. Long lists and equalities allowed.
-- 'Edges' contains no game-specific premise.
inductive Edges (ok : Nat → Prop) (width : Nat) : Nat → Nat → Prop where
  | stop {a} : Edges ok width a a
  | hop {a b c} : b ≤ a + width → ok b → Edges ok width b c → Edges ok width a c

theorem necessary {ok : Nat → Prop} {w L R a z : Nat}
    (route : Edges ok w a z) (gap : ∀ i, ok i → i ≤ L ∨ R ≤ i)
    (s : a ≤ L) (t : R ≤ z) : R ≤ L + w := by
  induction route with
  | stop => omega
  | hop step admissible _ ih =>
    rcases gap _ admissible with low | high
    · exact ih low t
    · omega

theorem scalarCheck : 1398 - 9 * 40 - (1007 - 7 * 40) = 311 := by decide
theorem orCheck : 1398 - 9 * 40 - (1183 - 8 * 40) = 175 := by decide
theorem bitCheck : 1177 - 8 * 40 - (1007 - 7 * 40) = 130 := by decide
theorem totalCheck : 34+170+120+141=465 ∧ 34+170+116+145=465 := by decide
theorem noOneFee (v : Int) (early : v ≤ 1295) (late : 1297 ≤ v) : False := by
  omega
theorem raiseCut (u : Int) (x : u ≤ 325) (k : Int) (l : 326 ≤ k) : u < k := by
  omega
theorem lowerCut (u : Int) (x : 390 ≤ u) (k : Int) (h : k ≤ 390) : k ≤ u := by
  omega
#print axioms delay
#print axioms pinned
#print axioms localPrice
#print axioms firstOf
#print axioms necessary
#print axioms scalarCheck
#print axioms orCheck
#print axioms bitCheck
#print axioms totalCheck
#print axioms noOneFee
#print axioms raiseCut
#print axioms lowerCut
end Frontier
