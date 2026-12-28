import Init
namespace Arch.Final

-- In the six-read slot, three consecutive displacements of three
-- columns in the same direction cannot fit in an initial gap of six.
theorem three (g x y z : Nat) (near : g ≤ 6)
    (one : x ≥ 3) (two : y ≥ 3) (three : z ≥ 3) : g < x+y+z := by omega
theorem blocked (g dx : Nat) (near : g ≤ 2) (fast : dx ≥ 3) :
    g < dx := by omega

-- The first release can be delayed, but a surviving gap after
-- one blocked check is at most three.
theorem delay (g x y : Nat) (near : g ≤ 3)
    (one : x ≥ 3) (two : y ≥ 3) : g < x+y := by omega

-- A suffix subset inherits a universal price; no claim about
-- realisability of a box maximum or equality of continuation values.
theorem inheritPrice (A B : Nat → Prop) (g k : Nat)
    (incl : ∀ n, B n → A n) (paid : ∀ n, A n → 2887 ≤ g+n)
    (old : g ≤ k) : ∀ n, B n → 2887 ≤ k+n := by
  intro n a
  have := paid n (incl n a)
  omega

theorem joined (t v : Nat) (core : 40 ≤ v)
    (fast : t ≤ 18 → 70 ≤ t+v)
    (strict : 2777+t+40+v ≤ 2886) :
    19 ≤ t ∧ t ≤ 29 ∧ 2876 ≤ 2777+t+40+v := by
  by_cases h : t ≤ 18
  · have := fast h; omega
  · omega

theorem chapter (g e w : Nat) (intro : 1172 ≤ g)
    (east : min (139+232+(40-2)) (min 435 484) ≤ e)
    (west : min (111+e) 567 ≤ w) :
    1581 ≤ g+min e w ∧ 1692 ≤ g+w ∧
    (2367 ≤ g → 2887 ≤ g+w) ∧ (2478 ≤ g → 2887 ≤ g+e) := by omega

#print axioms three
#print axioms blocked
#print axioms delay
#print axioms inheritPrice
#print axioms joined
#print axioms chapter
end Arch.Final
