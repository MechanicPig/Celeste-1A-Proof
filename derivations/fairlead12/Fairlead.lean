import Init
set_option maxHeartbeats 1200000
namespace Fairlead
-- Vertical displacement is in thousandths of a pixel, positive upwards.
def stair (c : Nat → Int) : Prop :=
    c 0 = 0 ∧
    (∀ j, j < 7 → c j ≤ 10500 → c (j+1) ≥ c j +
        (1749 - 250*(j:Int)) + (if j=0 then 0 else 666))
theorem first (u : Nat → Int) (h : stair u) : u 1 > 1500 := by
  have a:=h.2 0 (by decide) (by rw [h.1]; decide)
  have b:=h.1
  simp at a
  omega
theorem capture (u : Nat → Int) (h : stair u) : ∃ j, j ≤ 7 ∧ u j >10500 := by
  by_cases r : ∃ j, j ≤ 7 ∧ u j >10500
  · exact r
  exfalso
  have n : ∀ j, j ≤ 7 → u j ≤ 10500 := by
    intro j a
    by_cases k : u j > 10500
    · exact False.elim (r ⟨j,a,k⟩)
    · omega
  have r0:=h.1
  have r1:=h.2 0 (by decide) (n 0 (by decide))
  have r2:=h.2 1 (by decide) (n 1 (by decide))
  have r3:=h.2 2 (by decide) (n 2 (by decide))
  have r4:=h.2 3 (by decide) (n 3 (by decide))
  have r5:=h.2 4 (by decide) (n 4 (by decide))
  have r6:=h.2 5 (by decide) (n 5 (by decide))
  have r7:=h.2 6 (by decide) (n 6 (by decide))
  have t:=n 7 (by decide)
  simp at r1 r2 r3 r4 r5 r6 r7
  omega

theorem crossed (g v : Int) (h : v >10500) (debt : v ≤ (g-2685)*1000+500) :
    2696 ≤ g := by omega
theorem staysOut (possible : Nat → Prop) (start : ¬possible 0)
    (rule : ∀ k, possible (k+1) → possible k) : ∀ k, ¬possible k := by
  intro k
  induction k with
  | zero => exact start
  | succ i ih => exact fun a => ih (rule _ a)
theorem oneStep : 1749+1499+1249+999+749+499+249+6*666=10989 ∧
    10989-666<10500 := by decide

-- After B the only nonfree transient rooms are B, C, Z.
inductive Place where | b | c | z | d deriving DecidableEq
open Place
inductive Word : Place → Nat → Prop where
  | done : Word d 0
  | viaC {k : Nat} : Word c k → Word b (k+1)
  | viaZ {k : Nat} : Word z k → Word b (k+1)
  | zBack {k : Nat} : Word b k → Word z (k+1)
  | cBack {k : Nat} : Word b k → Word c (k+1)
  | pay {k : Nat} : Word d k → Word c (k+1)

theorem even {p : Place} {n : Nat} (w : Word p n) :
    (p=b → n≥2 ∧ n%2=0) ∧
    ((p=z ∨ p=c) → n≥1 ∧ n%2=1) ∧ (p=d → n=0) := by
  induction w <;> simp_all <;> omega

theorem short (n : Nat) (w : Word b n) :
    n=2 ∨ n=4 ∨ n=6 ∨ n≥8 := by
  have v := (even w).1 rfl
  omega
theorem guarded : 1694 + 413 + 179 + 19*37 > 2886 := by decide
theorem gap : 15+8+32+12<128 ∧ 2864-16-10*8>2747 ∧ 2720-16>2696 := by decide
theorem more {n : Nat} (p : n≥8) : 37*n+82+26≥337 := by omega
theorem prices : 240+82+26 ≥ 337 ∧ 160+82+11+84=337 ∧
    160+135+42=337 ∧ 160+112+23+42=337 ∧
    160+112+1+64=337 ∧ 160+112+26+42≥337 := by decide
theorem timing : 2744000+13*4001<2797000 ∧ 2720000+14*4001<2797000 ∧
    2744000+22*4001<2840000 ∧ 4089687<4095000 := by decide
theorem spawn (r k a : Nat) (q : k≥15) (motor : a≥23)
    (prior : r≥105 ∨ r≥k+90 ∨ r≥a+82) : 105≤r := by omega
theorem grant (l r : Nat) (p : l≥112) (q : r≥105) :
    80+l+26+r≥323 := by omega
theorem carry (x y : Nat) :
    min (min (297+x) (323+y)) 337 = 297+min (min x (26+y)) 40 := by omega
theorem obstacle (n : Nat) (earlier : n≥297 ∨ n≥323 ∨ n≥337) :
    1694+413+179+n+47≥2630 := by omega

#print axioms first
#print axioms capture
#print axioms crossed
#print axioms staysOut
#print axioms oneStep
#print axioms even
#print axioms short
#print axioms guarded
#print axioms gap
#print axioms more
#print axioms prices
#print axioms timing
#print axioms spawn
#print axioms grant
#print axioms carry
#print axioms obstacle
end Fairlead
