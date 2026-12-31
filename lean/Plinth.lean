import Cantor

namespace Plinth

-- These are abstract upper limits. Satisfying them is not a playthrough.
theorem missing_link :
    3600*119 + 568 + 10183 + 1 = 3600*121 + 3552 ∧
    3600*121 + 3552 < 3600*122 ∧ ¬3552 ≤ 2 := by decide

-- Define the unshifted partition at the original last downward crossing.
-- A stronger partition would need a new dated handoff, not just an
-- existential witness that integer y belongs to the same strip.
inductive Arrival (t : Nat) : Prop where
  | upper {j d} (s : 122 ≤ j) (h : Cantor.Gate true d) (paid : d+40+j ≤ t)
  | other {j d} (s : 126 ≤ j) (h : Cantor.Gate false d) (paid : d+40+j ≤ t)
  | broad {a d} (h : Cantor.Gate a d) (paid : d+170 ≤ t)

theorem socket {t : Nat} (h : Arrival t) : 322 ≤ t := by
  cases h with
  | upper s u paid | other s u paid =>
    have v := Cantor.enter u
    simp [Cantor.goal] at v
    omega
  | @broad a d u paid =>
    have v := Cantor.enter u
    cases a <;> simp [Cantor.goal] at v <;> omega

def Bill (f : Chapter.First) (t : Nat) : Prop :=
  ∃ (a b c d e h j m l : Nat) (s : Bool), Relay.Start a s ∧ Relay.Second s e d b ∧
    Relay.Third s e d b c ∧ Cleat.Passage h ∧ Arrival j ∧
    Ford.Bill (Chime.Main Chime.Passage) m ∧ Lancet.Tail Reed.Triple f l ∧
    a+b+c+h+j+m+l ≤ t

theorem total {f t} (h : Bill f t) : 1737 + Lancet.before f + 360 ≤ t := by
  obtain ⟨a,b,c,d,e,k,j,m,l,s,x,y,z,edge,pair,mid,last,spent⟩ := h
  have u := Relay.first4 x y z
  have v := Cleat.price edge
  have w := socket pair
  have q := Chime.middle mid
  have r := Lancet.suffix (cost:=360) (by decide) Reed.price last
  omega

theorem viaWest {t} (h : Bill .west t) : 2750 ≤ t := total h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill f t)
    {t : Nat} (w : feasible t) : 2702 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total h
    cases f <;> simp [Lancet.before] at q <;> omega
  omega

theorem times : 2702*17=45934 ∧ 2750*17=46750 ∧ 2887-2702=185 ∧
    185*17=3145 := by decide

#print axioms missing_link
#print axioms socket
#print axioms total
#print axioms viaWest
#print axioms chapter
#print axioms times
end Plinth
