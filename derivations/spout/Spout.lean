import Init
set_option maxHeartbeats 5000000
namespace Spout
-- Inputs: upper envelope on displacement of a fresh vertical mover,
-- and cold / hot main motion. Nothing here assumes the block is used.
def lift : Nat → Nat
  | 0 | 1 | 2 => 0
  | 3 | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 4
  | 8 => 6
  | 9 => 7
  | 10 => 9
  | 11 => 10
  | _ => 12
def top (j : Nat) : Nat := 1000*(2560+lift j+(if j=1 then 1 else 5))
def inc (j : Nat) : Nat := if j≤6 then 4001 else 5000
def envelope : Nat → Nat
  | 0 => 0
  | i+1 => max (top (i+1)) (envelope i) + inc (i+1)
inductive Influence : Nat → Nat → Prop where
  | surface {i h : Nat} : h ≤ top (i+1) + inc (i+1) → Influence (i+1) h
  | step {i h v : Nat} : Influence i h → v ≤ h + inc (i+1) → Influence (i+1) v

theorem cover {t h} (a : Influence t h) : h ≤ envelope t := by
  induction a with
  | surface h => rw [envelope]; omega
  | step _ h ih => rw [envelope]; omega
theorem grows {i j : Nat} (h : i ≤ j) : envelope i ≤ envelope j := by
  induction h with
  | refl => omega
  | @step k _ ih =>
    show envelope i ≤ max (top (k+1)) (envelope k) + inc (k+1)
    omega
theorem last : envelope 12 = 2615006 := by decide
theorem reject {t h} (m : Influence t h) (h1 : 2616000 ≤ h) : 13 ≤ t := by
  by_cases l : t ≤ 12
  · have u := Nat.le_trans (cover m) (grows l)
    rw [last] at u
    omega
  · omega

def westAt (t : Nat) : Nat := 11 * min t 12 + (if 13 ≤ t then 13 else 0) +
  (if 14 ≤ t then 14 else 0)
theorem short {t x y : Nat} (a : t ≤ 14) (b : 3732 ≤ x)
    (u : x ≤ y + westAt t) : 3571 < y := by
  unfold westAt at u
  split at u <;> split at u <;> omega
theorem passage {a t : Nat}
    (h : a+20 ≤ t ∨
      (∃ i y, t=a+7+i ∧ Influence i y ∧ 2616000 ≤ y) ∨
      (∃ p k x y : Nat, t=p+k ∧ p≥a+5 ∧ 3732≤x ∧ y≤3571 ∧ (k≤14 → x≤y+westAt k))) :
    a+20 ≤ t := by
  rcases h with h|⟨i,y,d,u,b⟩|⟨p,k,x,y,d,r,s,z,hk⟩
  · exact h
  · have := reject u b; omega
  · by_cases f : k ≤ 14
    · have := short f s (hk f); omega
    · omega
theorem eastExit {p t body : Nat} (a : 39 ≤ p) (b : p+20 ≤ t)
    (c : t+11 ≤ body+1) : 109 ≤ body + 40 := by omega
theorem twoDoors {p r j : Nat} (a : 2470 ≤ 2434+6*p) (b : j ≤ r-(p+7))
    (c : 5 ≤ j) : 18 ≤ r := by omega
theorem via11 {leg suffix : Nat} (a : 109 ≤ leg)
    (c : leg+170 ≤ suffix ∨ 6+80+57+136 ≤ suffix) : 279 ≤ suffix := by omega
theorem ordinary {n s : Nat} (k : 279 ≤ s)
    (a : 167+s+47 ≤ n ∨ 167+326 ≤ n ∨ 521 ≤ n) : 493 ≤ n := by omega
theorem alternative {n e : Nat} (k : 493 ≤ e)
    (a : 121+e ≤ n ∨ 23+18+80+148+345 ≤ n ∨ 148+148+345 ≤ n) :
    614 ≤ n := by omega
theorem total {h e w : Nat} (a : 1244 ≤ h) (b : h+157+493 ≤ e)
    (c : h+159+614 ≤ w) :
    1894 ≤ min e w ∧ 2017 ≤ w ∧ 32198 ≤ 17*min e w ∧ 34289 ≤ 17*w ∧ 2887-1894=993 := by omega

#print axioms cover
#print axioms grows
#print axioms last
#print axioms reject
#print axioms short
#print axioms passage
#print axioms eastExit
#print axioms twoDoors
#print axioms via11
#print axioms ordinary
#print axioms alternative
#print axioms total
end Spout
