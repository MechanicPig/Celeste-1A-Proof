import Weir

namespace Plumb

-- Each call that contributes to a label passes its old obligation forward.
-- Another contribution may have set a still higher obligation on that label.
inductive Printed (t : Nat) : Nat → List Nat → Prop
  | final {m} (ok : m ≤ t) : Printed t m []
  | emit {m x y xs} (all : max m x ≤ y)
      (next : Printed t y xs) : Printed t m (x::xs)

theorem paid {t m xs} (s : Printed t m xs) : m ≤ t ∧ ∀ x ∈ xs, x ≤ t := by
  induction s with
  | final ok => exact ⟨ok, by simp⟩
  | @emit m x y xs all next ih =>
    have small := Nat.le_trans all ih.1
    constructor
    · exact Nat.le_trans (Nat.le_max_left m x) small
    intro j h
    rcases List.mem_cons.mp h with eq | rest
    · exact eq.symm ▸ Nat.le_trans (Nat.le_max_right m x) small
    · exact ih.2 j rest

theorem shorten {t n m xs} (s : Printed t m xs) (cap : t ≤ n) :
    ∀ x ∈ xs, x ≤ n := fun x h => Nat.le_trans ((paid s).2 x h) cap

-- A deliberately optimistic bound for an earlier purchase at the crystal
-- or a new purchase in the first three updates of a wall jump.
inductive Fresh (x y : Nat) : Prop
  | side {a b : Nat} (old : a ≤ 18) (recent : b ≤ 3) (east : 253 ≤ x+7*a+15*b)
  | above {b : Nat} (recent : b ≤ 3) (high : y ≤ 128+8*b)
  | below {b : Nat} (recent : b ≤ 3) (low : 184 ≤ y+8*b)

theorem noFresh {x y : Nat} (side : x ≤ 68) (low : 155 ≤ y) (high : y ≤ 157) :
    ¬ Fresh x y := by
  intro h
  cases h <;> omega

theorem head {a b : Nat} (pose : a=6 ∨ a=11) : (8*b+a)%8 ≠ 0 := by omega

theorem remaining {age keep : Nat}
    (clock : age+keep ≤ 14) (old : 3 ≤ age) : keep ≤ 11 := by omega

inductive AtCut (x y : Nat) : Prop
  | pulse (pos : 44 ≤ x ∧ x ≤ 68) (ray : 153 ≤ y ∧ y ≤ 157)
  | ordinary (pos : 44 ≤ x ∧ x ≤ 68) (ceiling : y ≤ 157)
      (step : 158 ≤ y+3) (dash strong : Bool) (cost : dash → strong → Fresh x y)

theorem cover {x y} (c : AtCut x y) :
    44 ≤ x ∧ x ≤ 68 ∧ 153 ≤ y ∧ y ≤ 157 := by
  cases c with
  | pulse pos ray => exact ⟨pos.1,pos.2,ray⟩
  | ordinary pos ceiling step _ _ _ => omega

theorem joint {x y : Nat} (pos : x ≤ 68) (ceiling : y ≤ 157)
    (step : 158 ≤ y+3) {dash strong : Bool} (cost : dash → strong → Fresh x y)
    (d : dash) : strong=false := by
  have out := noFresh pos (by omega) ceiling
  cases strong
  · rfl
  · exact False.elim (out (cost d rfl))

def Height (a : Nat) : Prop :=
  ∃ (x y m : Nat) (xs : List Nat), AtCut x y ∧ Printed a m xs ∧
    ((∀ n ∈ xs, n ≤ 48) → a ≤ 48 → False)

theorem steeple {a} (s : Height a) : 49 ≤ a := by
  obtain ⟨_,_,_,_,_,bill,stop⟩ := s
  by_cases early : a ≤ 48
  · exact False.elim (stop (shorten bill early) early)
  omega

theorem lastCrystal {a n k : Nat} (s : Height a)
    (after : k+1+a ≤ n) (cut : n ≤ 178) : k ≤ 128 ∧ k < 150 := by
  have west := steeple s
  omega

theorem debt {a elapsed up down total : Nat} (s : Height a)
    (drop : 16 ≤ down) (route : up+down+a ≤ total+2)
    (used : elapsed ≤ up) : elapsed+63 ≤ total := by
  have west := steeple s
  omega

theorem third {x probe : Nat} (origin : 3812 ≤ x ∧ x ≤ 3828)
    (offset : probe ≤ x+8 ∧ x ≤ probe+8) : 3672 ≤ probe ∧ probe < 3880 := by omega

inductive Visit (direct t : Nat) : Prop
  | plain (payment : direct+40 ≤ t)
  | reset {body : Nat} (fresh : 152 < body) (paid : 26+body+40 ≤ t)
  | two (paid : 2*40+178 ≤ t)
  | three {entry : Nat} (delay : 6 ≤ entry) (paid : 3*37+entry+102 ≤ t)
  | long {doors : Nat} (count : 4 ≤ doors) (paid : 37*doors+102 ≤ t)

theorem visit {direct t : Nat} (s : Visit direct t) : min (direct+40) 219 ≤ t := by
  cases s <;> omega

theorem old {t : Nat} (s : Visit 170 t) : 210 ≤ t := visit s

theorem size : 25*5*75 = 9375 ∧ 25*(3*8+5*20) = 3100 := by decide

#print axioms paid
#print axioms shorten
#print axioms noFresh
#print axioms head
#print axioms remaining
#print axioms cover
#print axioms joint
#print axioms steeple
#print axioms lastCrystal
#print axioms debt
#print axioms third
#print axioms visit
#print axioms old
#print axioms size
end Plumb
