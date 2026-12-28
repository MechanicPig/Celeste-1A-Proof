import Init
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
namespace Flint

def f (x : Nat) : Nat := (100001*x+99999)/100000 + 360
def m (x : Nat) : Nat := (1201*x+999)/1000

theorem forder {x y : Nat} (h : x ≤ y) : f x ≤ f y := by unfold f; omega
theorem morder {x y : Nat} (h : x ≤ y) : m x ≤ m y := by unfold m; omega
theorem paidLiesLater (x : Nat) : f (m x) ≤ m (f x) := by
  unfold f m
  omega

def progress : Nat → Nat → Nat
  | 0, v => v
  | d+1, v => f (progress d v)

theorem stepMono (d : Nat) {x y : Nat} (h : x ≤ y) :
    progress d x ≤ progress d y := by
  induction d with
  | zero => exact h
  | succ d ih => exact forder ih

theorem concatenate (s t v : Nat) :
    progress s (progress t v) = progress (t+s) v := by
  induction s with
  | zero => rfl
  | succ s ih => exact congrArg f ih

theorem shift (n v : Nat) : progress n (m v) ≤ m (progress n v) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (forder ih) (paidLiesLater _)

-- j is the number of receipts already accumulated, including padding.
def lastDay (T P j : Nat) := if j = 0 then 0 else T-12*(P-j-1)
def bill (T P : Nat) : Nat → Nat
  | 0 => 340000
  | j+1 => m (progress (lastDay T P (j+1) - lastDay T P j) (bill T P j))

-- If the first transaction predates the burst, the first NEW request
-- only needs to occur after that old transaction. Every two new requests
-- consume 12 activities and the final one must precede the final credit.
theorem receiptDate (T P j t r : Nat) (paid : 1 ≤ j) (left : P ≤ j+r)
    (last : t ≤ T) (ok : 1 ≤ r → t+12*(r-1)+1 ≤ T) :
    t ≤ lastDay T P j := by
  unfold lastDay
  split <;> omega

theorem freshDate (T P j t r a : Nat) (paid : 1 ≤ j)
    (left : P ≤ j+r) (last : t ≤ T) (credit : t ≤ a+10)
    (ok : 1 ≤ r → a+12*r+1 ≤ T) :
    t ≤ lastDay T P j := by
  unfold lastDay
  split <;> omega

theorem markOrder (T P j : Nat) : lastDay T P j ≤ lastDay T P (j+1) := by
  unfold lastDay
  split <;> split <;> omega

-- A trace of actual credit events, not F0 events; insert extra identity
-- marks at day 0 when fewer than P actual credits have been obtained.
inductive Trace (T P : Nat) : Nat → Nat → Nat → Prop where
  | start (x : Nat) (small : x ≤ 340000) : Trace T P 0 0 x
  | pay {k s t x y : Nat} (h : Trace T P k s x) (le : s ≤ t)
      (time : t ≤ lastDay T P (k+1))
      (rate : y ≤ m (progress (t-s) x)) : Trace T P (k+1) t y

theorem dominance {T P k d v : Nat} (tr : Trace T P k d v) :
    d ≤ lastDay T P k ∧ progress (lastDay T P k-d) v ≤ bill T P k := by
  induction tr with
  | start x h => exact ⟨Nat.le_refl _, h⟩
  | @pay k s t x y _ le time rate ih =>
    have z := markOrder T P k
    have days : (t-s)+(lastDay T P (k+1)-t) =
        (lastDay T P k-s)+(lastDay T P (k+1)-lastDay T P k) := by omega
    refine ⟨time, ?_⟩
    apply Nat.le_trans (stepMono _ rate)
    apply Nat.le_trans (shift _ _)
    rw [concatenate, days, ← concatenate]
    exact morder (stepMono _ ih.2)

theorem closing {T P d v x : Nat} (h : 1 ≤ P) (tr : Trace T P P d v)
    (last : x ≤ progress (T-d) v) : x ≤ bill T P P := by
  have e : lastDay T P P = T := by unfold lastDay; split <;> omega
  have b := (dominance tr).2
  rw [e] at b
  exact Nat.le_trans last b

theorem big : bill 1100 68 68 = 122439801194 := by decide +kernel
theorem short : bill 925 69 69 = 125893618441 := by decide +kernel

theorem criterion (v : Nat) (h : v ≤ 127541354303) :
    4473933*v + 256*268435456 < 2147483647*268435456 := by omega
theorem guards (n d v x : Nat) (tr : Trace 1100 68 68 d v)
    (h : x ≤ progress (1100-d) v) (k : n ≤ x) :
    4473933*n + 256*268435456 < 2147483647*268435456 := by
  have v1 := closing (by decide) tr h
  rw [big] at v1
  exact criterion n (by omega)
theorem guardedPair (n d v x : Nat) (tr : Trace 925 69 69 d v)
    (h : x ≤ progress (925-d) v) (k : n ≤ x) :
    4473933*n + 256*268435456 < 2147483647*268435456 := by
  have v1 := closing (by decide) tr h
  rw [short] at v1
  exact criterion n (by omega)

-- Cuts. The physical pinning of the shutter/plate is outside these lemmas.
theorem sixIntoB (x h : Nat) (x0 : x ≤ 1698)
    (v : h = 1128) : x + x < 1624 + 2000 ∧ h = 1128 := by omega
theorem dryHandoff (a b z f : Nat) (price : 157 ≤ z)
    (down : 1119 ≤ 1058+8*a) (up : 1091 ≤ 1058+5*b)
    (days : z+a+b+9 ≤ f+1) : 178 ≤ f := by omega
theorem buyB (k d q e : Nat) (k0 : k ≥ 157) (d0 : d ≥ 101) (q0 : q ≥ 40)
    (e0 : k+d+q ≤ e) : 298 ≤ e := by omega
theorem firstEast (n k : Nat) (due : n+738+k+477 ≤ 2886)
    (tail : 359 ≤ k) : n ≤ 1312 := by omega
theorem shortHand (a : Nat) (due : 738+178+a+477+200 ≤ 2886+5) :
    a ≤ 1298 := by omega
theorem warmAge (q i n t : Nat) (b : n+40+37*q ≤ 1312)
    (d : t+i ≤ n) (hot : 156 ≤ i) (cold : q=0 → 223 ≤ i) : t ≤ 1079 := by omega
theorem goldenAge (q i n t : Nat) (b : n+40+37*q ≤ 1312+20)
    (d : t+i ≤ n) (hot : 170 ≤ i) (cold : q<3 → 279 ≤ i) : t ≤ 1079 := by omega
theorem chamber (c n s j t : Nat) (old : c≤t) (sep : t+12*j≤n+s) :
    c+12*j≤n+s := by omega
theorem emptyVisit (c n s : Nat) (carry : c≤n+s) : c-s ≤ n := by omega
theorem closeTail (n x s : Nat) (last : x+12 ≤ n+s) (early : n ≤ x+16) :
    n ≤ x+16 ∧ x+12-s ≤ n ∧ 12 ≤ 16+s := by omega
theorem countLate (m t n s : Nat) (first : n ≤ t+16)
    (last : t+12*m ≤ n+s) (phase : s≤11) : m≤(16+s)/12 ∧ m≤2 := by omega
theorem displaced (g n u j s : Nat) (bound : g ≤ u)
    (late : u+12*(j+1) ≤ n+s) : g+12*(j+1)-s ≤ n := by omega
theorem creditPrefix (pre spent post bound cell : Nat)
    (base : bound ≤ pre) (sub : cell ≤ spent)
    (price : 1312 < bound+cell+post) : 1312 < pre+spent+post := by omega
theorem transition (left current right next toll remainder : Nat)
    (old : left ≤ current) (pay : right ≤ next)
    (new : remainder ≤ left+toll+right) :
    remainder ≤ current+toll+next := by omega
theorem jointDeadline (p h n t : Nat) (due : n+p+h≤1498)
    (rate : p+h≥487) (enter : 174+t ≤ n) : n ≤ 1011 ∧ t ≤ 837 := by omega
theorem coldPair (n t : Nat) (due : n+200+223 ≤ 1498)
    (spent : 174+t ≤ n) : t ≤ 925 := by omega
theorem many (v t x : Nat) (extra : 11 ≤ v)
    (elapsed : 67*12+1 ≤ t) (buy : 37*(v-1)+40+t+193 ≤ x) :
    1312 < x := by omega
theorem lateMin (n h : Nat) (q : h≥8) (due : n + h*37 ≤ 1298) :
    n ≤ 1002 := by omega
theorem kCharge (x a b c : Nat) (start : x≤1095) (y : a ≤ x+4*3)
    (z : b≤a+3) (w : c≤b+3*3) : a+11 ≤ 1120 ∧ c ≤ 1119 := by omega

#print axioms forder
#print axioms morder
#print axioms paidLiesLater
#print axioms stepMono
#print axioms concatenate
#print axioms shift
#print axioms receiptDate
#print axioms freshDate
#print axioms markOrder
#print axioms dominance
#print axioms closing
#print axioms big
#print axioms short
#print axioms criterion
#print axioms guards
#print axioms guardedPair
#print axioms sixIntoB
#print axioms dryHandoff
#print axioms buyB
#print axioms firstEast
#print axioms shortHand
#print axioms warmAge
#print axioms goldenAge
#print axioms chamber
#print axioms emptyVisit
#print axioms closeTail
#print axioms countLate
#print axioms displaced
#print axioms creditPrefix
#print axioms transition
#print axioms jointDeadline
#print axioms coldPair
#print axioms many
#print axioms lateMin
#print axioms kCharge
end Flint
