import Ford
import Vault

namespace Chime

-- The permitted word has all twelve letters. Early termination cannot
-- sidestep its last letter by using an ascent (the offered rate is 5).
theorem letters {t : Nat} (window : t ≤ 12 → 227 ≤ 21+5*t) : 12 < t := by
  by_cases ht : t ≤ 12
  · have := window ht
    omega
  omega

theorem falling {r t : Nat} (quiet : 52 < r) (wait : r+15 ≤ t) :
    68 ≤ t := by omega

-- Horizontal values are in thousandths of a pixel per second; only
-- their positive part is needed. The impulse comes AFTER friction.
def Step (before stored impulse after : Nat) : Prop :=
  after ≤ max 130000 (max before stored - 4332) + impulse

def Drift (u v w x e : Nat) : Prop :=
  13500*1000000000 ≤ e*1000000000 + (u+v+w+x)*16666702 + 4*4000000

theorem deposit {p h : Nat} (leg : p*16666698 ≤ 3000000000000+4000000)
    (hit : Step p 130000 40000 h) : h ≤ 215669 := by
  unfold Step at hit
  omega

theorem rebate {p u : Nat} (slow : p ≤ 60001)
    (ordinary : u ≤ p+10834+40000)
    (depart : 2000000000000 ≤ u*16666702+4000000) : False := by
  omega

theorem residue :
    3*10833*16666698-2*4000000 > 500*1000000000 ∧
    10834*16666702+2*4000000 < 181*1000000000 := by decide

theorem drift {u v w x p e : Nat}
    (old : p ≤ 165668) (r : e ≤ 500)
    (one : Step p 130000 40000 u) (two : Step u 165668 0 v)
    (three : Step v 165668 0 w) (four : Step w 165668 0 x)
    (hit : Drift u v w x e) : False := by
  unfold Step at one two three four
  unfold Drift at hit
  have : u ≤ 201336 := by omega
  have : v ≤ 197004 := by omega
  have : w ≤ 192672 := by omega
  have : x ≤ 188340 := by omega
  omega

theorem delayed {u v w x p e h : Nat}
    (old : p ≤ 60001) (r : e ≤ 181) (b : h ≤ 215669)
    (one : Step p 130000 40000 u) (two : Step u h 0 v)
    (three : Step v 165668 0 w) (four : Step w 165668 0 x)
    (hit : Drift u v w x e) : False := by
  unfold Step at one two three four
  unfold Drift at hit
  have : u ≤ 165668 := by omega
  have : v ≤ 211337 := by omega
  have : w ≤ 207005 := by omega
  have : x ≤ 202673 := by omega
  omega

-- Three cases: no exceptional t6 return, or it was saved through t9
-- with, or without, the one available positive rebate on t9.
inductive West : Prop where
  | usual {u v w x p e} (early : p ≤ 165668) (r : e ≤ 500)
      (one : Step p 130000 40000 u) (two : Step u 165668 0 v)
      (three : Step v 165668 0 w) (four : Step w 165668 0 x)
      (hit : Drift u v w x e)
  | spent {p u} (slow : p ≤ 60001)
      (no : u ≤ p+10834+40000) (move : 2000000000000 ≤ u*16666702+4000000)
  | paid {u v w x p e h s} (old : p ≤ 60001) (r : e ≤ 181)
      (leg : s*16666698 ≤ 3000000000000+4000000) (store : Step s 130000 40000 h)
      (one : Step p 130000 40000 u) (two : Step u h 0 v)
      (three : Step v 165668 0 w) (four : Step w 165668 0 x)
      (hit : Drift u v w x e)

theorem out : ¬West := by
  intro h
  cases h with
  | usual p r a b c d e => exact drift p r a b c d e
  | spent p n m => exact rebate p n m
  | paid p r l s a b c d e => exact delayed p r (deposit l s) a b c d e

-- A cover for an actual A history. No implication is needed for
-- requests at a date or configuration not used by the history.
structure Trace where
  covers : Nat → Prop
  first : covers 0
  step : ∀ i, i < 12 → covers i → covers (i+1)
  empty : ¬covers 12

theorem inductionA (r : Trace) {n : Nat} (h : n ≤ 12) : r.covers n := by
  induction n with
  | zero => exact r.first
  | succ n ih => exact r.step n h (ih (by omega))

theorem attack (r : Trace) : False :=
  r.empty (inductionA r (n:=12) (by decide))

-- The attack/nonattack distinction is local to the original entry.
inductive Passage (s : Nat) : Prop where
  | continuous {xs} (price : Span.Pages s 91 xs)
      (early : s ≤ 12 → 227 ≤ 21+5*s)
      (actual : 12 < s → s ≤ 91 → Span.Seen 91 xs → West ∨ Nonempty Trace)
  | reset {t} (cover : Span.NoAlarm 66 t) (same : 26+t ≤ s)

theorem room {s : Nat} (h : Passage s) : 92 ≤ s := by
  cases h with
  | reset endAt add => have := Span.direct endAt; omega
  | @continuous xs r e a =>
    by_cases q : s ≤ 91
    · have f := Span.valid r q
      rcases a (letters e) q (fun v m => Nat.le_trans (f v m) q) with w|rest
      · exact False.elim (out w)
      · exact rest.elim (fun z => False.elim (attack z))
    omega

-- Cost through first 9. The joint price of rooms 8 and 8b need not
-- be split. The three cameras are those AFTER rooms 7, 8 and 8b.
def Main (route : Nat → Prop) (m : Nat) :=
  ∃ g s pair : Nat, 396 ≤ g ∧ route s ∧ 169 ≤ pair ∧ g+s+pair+3*40 ≤ m

theorem word {route : Nat → Prop} {d m : Nat} (fare : ∀ {s}, route s → d ≤ s)
    (h : Main route m) : 685+d ≤ m := by
  obtain ⟨g,s,p,u,v,a,b⟩ := h
  have := fare v
  omega

theorem middle {m : Nat} (h : Ford.Bill (Main Passage) m) : 777 ≤ m :=
  Ford.restore (word room) h

def Bill (start : Nat → Prop) (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m b, Weir.Prefix start p ∧ Ford.Bill (Main Passage) m ∧
    Vault.Tail 2 f b ∧ p+m+b ≤ t

theorem total {f : Chapter.First} {start : Nat → Prop} {d t : Nat}
    (floor : ∀ {e}, start e → d ≤ e) (h : Bill start f t) :
    1497+d+Vault.rate 2 f ≤ t := by
  obtain ⟨p,m,b,r,z,q,h⟩ := h
  have a := Weir.firstK floor r
  have c := middle z
  have e := Vault.price (by decide) q
  omega

theorem secondary {t : Nat} {f : Chapter.First}
    (h : Bill (fun e => 235 ≤ e) f t) : 2689 ≤ t := by
  have r := total (d:=235) (fun x => x) h
  cases f <;> simp [Vault.rate] at r <;> omega

theorem viaWest {t : Nat} (h : Bill Sill.Passage .west t) : 2741 ≤ t :=
  total Sill.handoff h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Sill.Passage f t)
    {t : Nat} (w : feasible t) : 2690 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total Sill.handoff h
    cases f <;> simp [Vault.rate] at q <;> omega
  omega

theorem times : 2690*17=45730 ∧ 2741*17=46597 ∧ 2887-2690=197 ∧
    197*17=3349 := by decide

#print axioms letters
#print axioms falling
#print axioms deposit
#print axioms rebate
#print axioms residue
#print axioms drift
#print axioms delayed
#print axioms out
#print axioms inductionA
#print axioms attack
#print axioms room
#print axioms word
#print axioms middle
#print axioms total
#print axioms secondary
#print axioms viaWest
#print axioms chapter
#print axioms times
end Chime
