import Init
namespace Piston
set_option maxHeartbeats 3000000

-- Grids contain maxima. The abstract representatives need not have an
-- executable continuation equal to that of any particular runner.
theorem frontier {S K : Type}
    (run : Nat → S) (layer : Nat → K → Prop) (covers : S → K → Prop)
    (init : ∃ k, layer 0 k ∧ covers (run 0) k)
    (step : ∀ t k, layer t k → covers (run t) k →
                ∃ j, layer (t+1) j ∧ covers (run (t+1)) j)
    (n : Nat) : ∃ k, layer n k ∧ covers (run n) k := by
  induction n with
  | zero => exact init
  | succ t ih =>
    obtain ⟨k,h,r⟩ := ih
    exact step t k h r

theorem reject {S K : Type} {s : S} {n first : Nat}
    (layer : Nat → K → Prop) (covers : S → K → Prop) (goal : S → Prop)
    (pass : Nat → Prop) (present : ∃ k, layer n k ∧ covers s k)
    (link : ∀ k, layer n k → covers s k → goal s → pass n)
    (clear : ∀ i, i < first → ¬pass i) (yes : goal s) : first ≤ n := by
  obtain ⟨k,h,r⟩ := present
  exact Nat.le_of_not_lt (fun lt => clear n lt (link k h r yes))

def slot (q : Nat) := if q < 2 then q else if q < 25 then q-21 else q-31
def ctrl (j : Nat) :=
  if j < 79 then j else
  let k := (j-79)%22
  if k < 2 then k else if k < 4 then k+21 else k+31
def idx (q z : Nat) := if z=0 then q else 79+22*(z-1)+slot q

theorem address {q z : Nat} (normal : q < 2 ∨ (23 ≤ q ∧ q ≤ 24) ∨ (35 ≤ q ∧ q ≤ 52))
    (lim : z ≤ 3) : idx q z < 145 ∧ ctrl (idx q z) = q ∧
      (z = 0 ∨ (idx q z - 79)/22 + 1 = z) := by
  simp only [ctrl, idx, slot]
  repeat' first | omega | split

theorem merge {a b c : Nat} (h : a ≤ b ∨ a ≤ c) : a ≤ max b c := by omega

-- Same dash: a live retained record starts with horizontal speed zero.
-- If it remains blocked it still forbids horizontal correction. If
-- released it is gone. The write on a regular collision is after the
-- early return for correction, not before it.
theorem blocked {old live release horizontal corrected fresh : Prop}
    (kept : live → old ∧ ¬release)
    (zero : old → ¬release → ¬horizontal)
    (motion : corrected → horizontal)
    (write : corrected → ¬fresh)
    (h : corrected) : ¬live ∧ ¬fresh := by
  refine ⟨?_, write h⟩
  intro a
  exact zero (kept a).1 (kept a).2 (motion h)

theorem sign {v w before : Int} (stored : 0 < w)
    (neg : v < 0) (refund : before = v ∨ before < 0) :
    before < 0 ∧ 0 < w := by omega

theorem reserve {i d : Int} (clip : i < 344 ∨ 376 < i)
    (last : -5 ≤ d ∧ d ≤ 5) : i+d < 349 ∨ 371 < i+d := by omega

theorem pre {jp grab rise response : Nat} (a : jp ≤ 7) (b : grab ≤ 2)
    (c : rise ≤ 5) (d : response ≤ 7) (exclusive : jp=0 ∨ response=0) :
    jp+grab+rise+response ≤ 15 := by omega
theorem reenter {f n : Nat} (a : f≤24) (b : 179 ≤ f+15*n) : 11 ≤ n := by omega

-- If the first player update is completely free and every subsequent
-- update paid, the first possible passage still pays this much.
theorem start {n paid : Nat} (h : 65 ≤ n) (ticks : n+40 ≤ paid+1) :
    104 ≤ paid := by omega

theorem next {a w r n paid : Nat} (a0 : 79 ≤ a) (w0 : 79 ≤ w)
    (r0 : 78 ≤ r) (move : 11 ≤ n)
    (branch : a+40 ≤ paid ∨ w+40 ≤ paid ∨ 28+r+40 ≤ paid+2 ∨
               3*37+n ≤ paid+2) : 119 ≤ paid := by omega

theorem six {u v x y z : Nat} (a : 104 ≤ u) (b : 119 ≤ v) (c : 197 ≤ x)
    (d : 102 ≤ y) (e : 118 ≤ z) : 640 ≤ u+v+x+y+z := by omega
theorem composition {head mid fork tail : Nat} (early : 640 ≤ head) (middle : 628 ≤ mid)
    (either : 157 ≤ fork ∧ 506 ≤ tail ∨ 159 ≤ fork ∧ 627 ≤ tail) :
    1931 ≤ head+mid+fork+tail := by omega
theorem west {head mid fork tail : Nat} (early : 640 ≤ head) (middle : 628 ≤ mid)
    (a : 159 ≤ fork) (b : 627 ≤ tail) : 2054 ≤ head+mid+fork+tail := by omega
theorem times : 17*1931=32827 ∧ 17*2054=34918 ∧ 2887-1931=956 := by decide

#print axioms frontier
#print axioms reject
#print axioms address
#print axioms merge
#print axioms blocked
#print axioms sign
#print axioms reserve
#print axioms pre
#print axioms reenter
#print axioms start
#print axioms next
#print axioms six
#print axioms composition
#print axioms west
#print axioms times
end Piston
