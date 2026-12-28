/- First-reset coupling for the ordinary pure-up end entry. The sign test
   differs only after the first nine actor updates. If no resetting action
   has occurred, the body is then too high to use any touched side.
   Units: millipixels, relative to starting sole at -3033. -/
import End52
namespace EntryBand
def upper : Nat → Int
  | 0 => 2
  | n+1 => upper n - 1749 + 251*((n+1-11 : Nat):Int)
theorem stillRisingWhenNeeded : ∀ n : Fin 18, n.val < 17 →
    (-105000:Int) + 15001*((n.val-11 : Nat):Int) < 0 := by decide
theorem noSide : ∀ i : Fin 10,
    let q := i.val + 9 -- immediately before updates ten to nineteen
    upper q < -14500 ∧ 3908+2*(q:Int)+9 < 3960 ∧
      (3856 < 3892-2*(q:Int)-9 ∨ upper q < -22500) := by decide
theorem activeOnEarlyUpdates : ∀ age : Fin 19, age.val ≤ 8 →
    ∀ q : Fin 10, 0 < End52.iterate End52.dec (End52.lit 3 10) (age.val+q.val) := by decide
-- Horizontal relaxation: potential maxima are combined ONLY at the same
-- discrete cell. A fictitious faster path is allowed here; it is not a
-- witness. The successor displacement intervals are monotone in this cap.
def px (b : Nat) := 1+(16667*b)/1000000
def receipt (b : Nat) := (1201*b+999)/1000
theorem incl (a b : Nat) (h : a ≤ b) : px a ≤ px b ∧ receipt a ≤ receipt b := by
  unfold px receipt
  omega
-- Scalar shortest-path pruning is NOT bisimulation. A true complete
-- upper bound at A and a lower bound on the total via B suffice.
theorem noEqualValuesNeeded {ga gb ua lb va vb : Nat} (a : va ≤ ua) (b : lb ≤ vb)
    (dominates : ga+ua ≤ gb+lb) : min (ga+va) (gb+vb) = ga+va := by omega
end EntryBand
#print axioms EntryBand.noSide
#print axioms EntryBand.activeOnEarlyUpdates
#print axioms EntryBand.incl
#print axioms EntryBand.noEqualValuesNeeded
