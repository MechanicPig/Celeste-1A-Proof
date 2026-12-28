import Init
set_option maxHeartbeats 8000000
set_option maxRecDepth 2048
namespace Aqueduct
-- H, in millipixels. Gift maxima are not all paid together.
def bump (x s : Nat) :=
  if s ≤ x+6000 then min (s+1000) (x+7000)
  else if s ≤ x+19000 then min (s+1000) (x+1000)
  else 0
def grant (x : Nat) : List Nat → Nat
  | [] => x
  | s :: u => max (bump x s) (grant x u)
def step (x : Nat) := grant x [1680000,1704000,1720000,1792000] + 4001
def top (h : Nat) : Nat → Nat
  | 0 => h
  | i+1 => step (top h i)
theorem rise {x y : Nat} (h : x ≤ y) (s : Nat) : bump x s ≤ bump y s := by
  unfold bump; repeat' first | split | omega
theorem join {a b c d : Nat} (l : a ≤ b) (r : c ≤ d) : max a c ≤ max b d := by omega
theorem gifts {x y : Nat} (h : x ≤ y) (a : List Nat) : grant x a ≤ grant y a := by
  induction a with
  | nil => exact h
  | cons s a ih => exact join (rise h s) ih
theorem mono {x y : Nat} (h : x ≤ y) : step x ≤ step y := Nat.add_le_add_right (gifts h _) _
theorem leSelf (x : Nat) (a : List Nat) : x ≤ grant x a := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons s a ih =>
    rw [grant]; omega
inductive Trace (bound : Nat) : Nat → Nat → Prop where
  | init {x} : x ≤ bound → Trace bound 0 x
  | push {t x y} : Trace bound t x → y ≤ step x → Trace bound (t+1) y
theorem upper {b x n : Nat} (p : Trace b n x) : x ≤ top b n := by
  induction p with
  | init h => exact h
  | push _ g ih => exact Nat.le_trans g (mono ih)
theorem byDate {b x n m : Nat} (p : Trace b n x) (d : n ≤ m) : x ≤ top b m := by
  induction d with
  | refl => exact upper p
  | @step j _ ih =>
    have h := leSelf (top b j) [1680000,1704000,1720000,1792000]
    rw [top]; unfold step; omega
theorem afterBounce : top 1688000 23 = 1805003 := by decide
theorem afterSlit : top 1759000 10 = 1805003 := by decide
theorem spring {x n t : Nat} (a : 33 ≤ t) (p : Trace 1688000 n x) (b : 1808000 ≤ x) :
    58 ≤ t+n+1 := by
  by_cases u : n ≤ 23
  · have z := byDate p u
    rw [afterBounce] at z; omega
  · omega
theorem attached {x n t c : Nat} (a : 37 ≤ t) (d : 45 ≤ c*6) (p : Trace 1759000 n x)
    (b : 1808000 ≤ x) : 56 ≤ t+c+n := by
  by_cases u : n ≤ 10
  · have z := byDate p u
    rw [afterSlit] at z; omega
  · omega
theorem loose {trigger before after : Nat} (a : 21 ≤ trigger) (b : trigger+15 ≤ before+1)
    (c : 21 ≤ after) : 56 ≤ before+after := by omega
theorem cold {t n : Nat} (a : 14 ≤ t) (p : 34 ≤ n ∨ 28+1+1 ≤ n ∨ t+15+1 ≤ n) :
    56 ≤ 26+n := by omega
theorem triple (a b c : Nat) (x : 69 ≤ a) (y : 56 ≤ b) (z : 35 ≤ c) :
    280 ≤ 120+a+b+c := by omega
theorem fork (t u v n : Nat) (h : 124 ≤ t+u+min v 40)
    (p : 40+v+280 ≤ n ∨ 360 ≤ n) : 628 ≤ 64+40+t+u+80+n := by omega
theorem globalBill (head mid east west : Nat) (a : 616 ≤ head) (b : 628 ≤ mid)
    (e : head+mid+157+487 ≤ east) (w : head+mid+159+608 ≤ west) :
    1888 ≤ min east west ∧ 2011 ≤ west ∧ 32096 ≤ 17*min east west ∧ 34187 ≤ 17*west ∧
    2887-1888=999 := by omega

#print axioms rise
#print axioms gifts
#print axioms mono
#print axioms upper
#print axioms byDate
#print axioms afterBounce
#print axioms afterSlit
#print axioms spring
#print axioms attached
#print axioms loose
#print axioms cold
#print axioms triple
#print axioms fork
#print axioms globalBill
end Aqueduct
