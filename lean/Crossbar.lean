import Cantor

namespace Crossbar

-- Fix ONE complete history. A license means the old query can answer for
-- this history from that date on (vacuous if the query is not needed).
-- Index 5 is virtual date zero. Until a catch the live witness is passed on.
def Transfer (before after_ : Nat → Prop) : Prop :=
  ∀ i, before i → ∃ (n : Nat) (live : Nat → Prop),
    i ≤ n ∧ live i ∧
    (∀ d, i ≤ d → d < n → live d → ¬after_ d → live (d+1)) ∧
    (live n → after_ n)

theorem catchBy {p q : Nat → Prop} (h : Transfer p q) {i} (u : p i) :
    ∃ j, i ≤ j ∧ q j := by
  obtain ⟨n,v,e,b,s,c⟩ := h i u
  by_cases w : ∃ j, i ≤ j ∧ q j
  · exact w
  have step : ∀ d : Nat, i ≤ d → d ≤ n → v d := by
    intro d
    induction d with
    | zero =>
      intro le _
      have eq : i = 0 := by omega
      exact eq ▸ b
    | succ d ih =>
      intro le z
      by_cases eq : i = d+1
      · exact eq ▸ b
      have l : i ≤ d := by omega
      exact s d l (by omega) (ih l (by omega)) (fun h' => w ⟨d,l,h'⟩)
  exact ⟨n,e,c (step n e (by omega))⟩

-- 0 = incoming; 1..6 = b..g; 7..12 = rise0..5; 13..18 = early0..5;
-- 19 = late; 20..26 = year, union90, panel6b, bar, dive, north, k7.
def parent (k : Nat) : Nat :=
  if k=1 ∨ k=20 ∨ k=21 ∨ k=22 then 0 else
  if k=13 then 3 else if k=19 then 1 else k-1

theorem strict {k : Nat} (p : 0 < k) : parent k < k := by
  unfold parent
  split
  · omega
  split
  · omega
  split <;> omega

def Paths (R : Nat → Nat → Prop) : Prop :=
  (∃ d, d < 5 ∧ R 0 d) ∧
    ∀ k, 0 < k → k ≤ 26 → Transfer (R (parent k)) (R k)

theorem closure {R} (h : Paths R) : ∀ k, k ≤ 26 → ∃ d, R k d := by
  have step : ∀ n : Nat, n ≤ 26 → ∀ k, k ≤ n → ∃ d, R k d := by
    intro n
    induction n with
    | zero =>
      intro _ k le
      have z : k = 0 := by omega
      subst k
      obtain ⟨d,_,hd⟩ := h.1
      exact ⟨d,hd⟩
    | succ n ih =>
      intro bound k le
      by_cases small : k ≤ n
      · exact ih (by omega) k small
      have pos : 0 < k := by omega
      have dec := strict pos
      obtain ⟨i,pk⟩ := ih (by omega) (parent k) (by omega)
      obtain ⟨j,_,q⟩ := catchBy (h.2 k pos (by omega)) pk
      exact ⟨j,q⟩
  exact step 26 (by omega)

abbrev Middle := Ford.Bill (Chime.Main Chime.Passage)

-- The implication is the clock/door interface, not an existence
-- assertion for a state in the game or a common catch date.
def Shifted (m : Nat) : Prop :=
  ∃ R, Paths R ∧ ((∀ k, k ≤ 26 → ∃ d, R k d) → Middle m)

def stamp (a : Bool) := if a then 126 else 130

-- j is the actual body date of the last K, m its actual suffix.
-- In the early case the suffix is charged at a *shortened* calendar.
def Trade (a : Bool) (j m : Nat) : Prop :=
  (stamp a ≤ j ∧ Middle m) ∨
  (j < stamp a ∧ stamp a ≤ j+5 ∧ stamp a ≤ j+m ∧ Shifted (j+m-stamp a))

theorem trade {a j m} (h : Trade a j m) : stamp a + 777 ≤ j+m := by
  rcases h with ⟨l,q⟩|⟨_,_,d,R,p,s⟩
  · have := Chime.middle q
    omega
  · have := Chime.middle (s (closure p))
    omega

theorem late {t j h : Nat} (lo : j ≤ h) (hi : h ≤ j+5) :
    t ≤ t+h-j ∧ t+h-j ≤ t+5 ∧
    (t ≤ 136 → t+h-j ≤ 141) ∧ (t ≤ 224 → t+h-j ≤ 229) := by omega

inductive Interval (t : Nat) : Prop where
  | regular {a j d m} (g : Cantor.Gate a d) (q : Trade a j m)
      (paid : d+40+j+m ≤ t)
  | broad {a d m} (g : Cantor.Gate a d) (q : Middle m) (paid : d+170+m ≤ t)

theorem span {t} (h : Interval t) : 1103 ≤ t := by
  cases h with
  | @regular a j d m g q paid =>
    have u := Cantor.enter g
    have v := trade q
    cases a <;> simp [Cantor.goal,stamp] at u v <;> omega
  | @broad a d m g q paid =>
    have u := Cantor.enter g
    have v := Chime.middle q
    cases a <;> simp [Cantor.goal] at u <;> omega

def Bill (f : Chapter.First) (t : Nat) : Prop :=
  ∃ (a b c d e h j l : Nat) (s : Bool), Relay.Start a s ∧ Relay.Second s e d b ∧
    Relay.Third s e d b c ∧ Cleat.Passage h ∧ Interval j ∧
    Lancet.Tail Reed.Triple f l ∧ a+b+c+h+j+l ≤ t

theorem total {f t} (h : Bill f t) : 1741 + Lancet.before f + 360 ≤ t := by
  obtain ⟨a,b,c,d,e,k,j,l,s,x,y,z,edge,pair,last,spent⟩ := h
  have u := Relay.first4 x y z
  have v := Cleat.price edge
  have w := span pair
  have r := Lancet.suffix (cost:=360) (by decide) Reed.price last
  omega

theorem viaWest {t} (h : Bill .west t) : 2754 ≤ t := total h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill f t)
    {t : Nat} (w : feasible t) : 2706 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total h
    cases f <;> simp [Lancet.before] at q <;> omega
  omega

theorem times : 2706*17=46002 ∧ 2754*17=46818 ∧ 2887-2706=181 ∧
    181*17=3077 := by decide

#print axioms catchBy
#print axioms strict
#print axioms closure
#print axioms trade
#print axioms late
#print axioms span
#print axioms total
#print axioms viaWest
#print axioms chapter
#print axioms times
end Crossbar
