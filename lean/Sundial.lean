import Crossbar

namespace Sundial

-- One fixed terminal trajectory.  The red marker refers to an omission
-- *strictly before* its alarm, not to the final empty continuation page.
theorem needed {n : Nat} {ok red : Nat → Prop}
    (miss : ∀ i, i < n → ¬ok i → red (i+1))
    (propagate : ∀ i, i < n → red i → red (i+1))
    (clean : ¬red n) : ∀ i, i < n → ok i := by
  intro i lt
  apply Classical.byContradiction
  intro bad
  have h : ∀ j : Nat, i < j → j ≤ n → red j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro l r
      by_cases q : j=i
      · rw [q]; exact miss i lt bad
      exact propagate j (by omega) (ih (by omega) (by omega))
  exact clean (h n lt (by omega))

-- A would-be early exit from a still uncovered packet. ok i refers
-- to the state after read i, not the successor's read. At unused dates
-- it holds trivially. live n includes a possible transfer at n.
def Remainder : Prop :=
  ∃ (n : Nat) (ok red live : Nat → Prop), 53 < n ∧ n ≤ 110 ∧
    (∀ i, i < n → ¬ok i → red (i+1)) ∧
    (∀ i, i < n → red i → red (i+1)) ∧
    ¬red n ∧ live 53 ∧
    (∀ i, 53 ≤ i → i < n → live i → ok i → live (i+1)) ∧ ¬live n

theorem excluded (h : Remainder) : False := by
  obtain ⟨n,o,r,b,gt,_,miss,carry,clean,start,step,stop⟩ := h
  have guard := needed miss carry clean
  have reach : ∀ i : Nat, 53 ≤ i → i ≤ n → b i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro l u
      by_cases finish : i+1=53
      · rw [finish]; exact start
      exact step i (by omega) (by omega) (ih (by omega) (by omega))
        (guard i (by omega))
  exact stop (reach n (by omega) (by omega))

-- v is the local width of the early clock. Each first K has its own
-- nonnegative index i, and different catch days are allowed downstream.
def Cover (v : Nat) (R : Nat → Nat → Prop) : Prop :=
  (∃ i, i < v ∧ R 0 i) ∧
  ∀ k, 0 < k → k ≤ 26 → Crossbar.Transfer (R (Crossbar.parent k))
    (fun i => R k i ∨ ((k=25 ∨ k=26) ∧ i=v+53 ∧ Remainder))

theorem chain {v R} (p : Cover v R) : ∀ k, k ≤ 26 → ∃ d, R k d := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro small
    by_cases h : 0 < k
    · obtain ⟨i,a⟩ := ih (Crossbar.parent k) (Crossbar.strict h)
        (Nat.le_trans (Nat.le_of_lt (Crossbar.strict h)) small)
      obtain ⟨j,_,b⟩ := Crossbar.catchBy (p.2 k h small) a
      rcases b with done | ⟨_,_,bad⟩
      · exact ⟨j,done⟩
      · exact False.elim (excluded bad)
    · have e : k=0 := by omega
      subst k
      obtain ⟨i,_,a⟩ := p.1
      exact ⟨i,a⟩

-- Same concrete actor on both sides of the necessary numeric restriction.
theorem restrictTo {S : Type} {x : S} {box : S → Prop}
    {guide : Nat → S → Prop} (p : box x) (q : ∃ i, guide i x) :
    ∃ i, box x ∧ guide i x := by
  obtain ⟨i,h⟩ := q
  exact ⟨i,p,h⟩

def Forward (m : Nat) : Prop :=
  ∃ R, Cover 8 R ∧ ((∀ k, k ≤ 26 → ∃ d, R k d) → Crossbar.Middle m)

def stamp (a : Bool) : Nat := if a then 129 else 133

-- j = actual date of last K, u = actual date of first K. The narrower
-- prefix at u is an alternative source, not a stronger assertion at j.
def Exchange (a : Bool) (j m : Nat) : Prop :=
  (stamp a ≤ j ∧ Crossbar.Middle m) ∨
  (∃ u : Nat, stamp a ≤ u+8 ∧ u ≤ j ∧ j < stamp a ∧ stamp a ≤ j+m ∧
    Forward (j+m-stamp a))

theorem settled {a j m} (p : Exchange a j m) : stamp a + 777 ≤ j+m := by
  rcases p with ⟨_,b⟩ | ⟨_,_,_,_,_,R,q,s⟩
  · have := Chime.middle b
    omega
  · have := Chime.middle (s (chain q))
    omega

theorem late {u j h t : Nat} (w : h ≤ u+8) (first : u ≤ j) (early : j ≤ h) :
    t ≤ t+h-j ∧ t+h-j ≤ t+8 ∧
    (t ≤ 136 → t+h-j ≤ 144) ∧ (t ≤ 224 → t+h-j ≤ 232) := by omega

-- Upper estimate on a return from 6z, expressed in 12000ths of a column.
def far (n : Nat) : Prop :=
  1644*12000 ≤ (1292+16+7*n)*12000+179*(2*327*n+41*n*(n+1))

theorem afterWest {n : Nat} (h : n ≤ 12 → far n) : 13 ≤ n := by
  by_cases g : n ≤ 12
  · have a := Nat.mul_le_mul g (show n+1 ≤ 13 by omega)
    have b : 41*n*(n+1) ≤ 41*(12*13) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ a
    have f := h g
    unfold far at f
    omega
  omega

def high (h : Nat) : Prop := 28 ≤ h ∨ 26+2 ≤ h

-- W only. Prices end at the real last K. No shift on a return/rebuild.
inductive Detour (s : Nat) : Prop where
  | low (paid : 26+107+40 ≤ s)
  | raised {h} (tag : high h) (paid : h+26+79+40 ≤ s)
  | second (paid : 104+40+26+4 ≤ s)
  | back (paid : 118+min 74 104 ≤ s)
  | west {n} (width : n ≤ 12 → far n) (paid : 118+42+n ≤ s)
  | reset (paid : 109+26+40 ≤ s ∨ 118+42+26 ≤ s)
  | westHigh {h} (tag : high h) (paid : 118+h+26+1 ≤ s)
  | skip (paid : 109+64 ≤ s)
  | skipHigh {h n} (tag : high h) (travel : n ≤ 9 → (1304-976)*60000 ≤
      (8+7*n)*60000+1031*1001*n) (paid : 109+h+26+n ≤ s)
  | more (paid : 146+38 ≤ s ∨ 5*37-2 ≤ s)

theorem rest {s} (h : Detour s) : 173 ≤ s := by
  cases h with
  | west width _ => have := afterWest width; omega
  | raised tag _ | westHigh tag _ => unfold high at tag; omega
  | @skipHigh h n tag travel _ =>
    unfold high at tag
    by_cases t : n ≤ 9
    · have := travel t
      omega
    omega
  | _ => omega

def Broad (a : Bool) (s : Nat) : Prop := if a then 170 ≤ s else Detour s

theorem grouped {a d s} (g : Cantor.Gate a d) (q : Broad a s) : 329 ≤ d+s := by
  have u := Cantor.enter g
  cases a <;> simp [Cantor.goal,Broad] at u q
  · have := rest q
    omega
  omega

inductive Interval (t : Nat) : Prop where
  | direct {a j d m} (g : Cantor.Gate a d) (q : Exchange a j m)
      (paid : d+40+j+m ≤ t)
  | other {a d s m} (g : Cantor.Gate a d) (h : Broad a s)
      (q : Crossbar.Middle m) (paid : d+s+m ≤ t)

theorem span {t} (h : Interval t) : 1106 ≤ t := by
  cases h with
  | @direct a j d m g q paid =>
    have u := Cantor.enter g
    have v := settled q
    cases a <;> simp [Cantor.goal,stamp] at u v <;> omega
  | other g h q _ =>
    have u := grouped g h
    have v := Chime.middle q
    omega

def Bill (f : Chapter.First) (t : Nat) : Prop :=
  ∃ (a b c d e h j l : Nat) (s : Bool), Relay.Start a s ∧ Relay.Second s e d b ∧
    Relay.Third s e d b c ∧ Cleat.Passage h ∧ Interval j ∧
    Lancet.Tail Reed.Triple f l ∧ a+b+c+h+j+l ≤ t

theorem total {f t} (h : Bill f t) : 1744 + Lancet.before f + 360 ≤ t := by
  obtain ⟨a,b,c,d,e,k,j,l,s,x,y,z,edge,pair,last,spent⟩ := h
  have u := Relay.first4 x y z
  have v := Cleat.price edge
  have w := span pair
  have r := Lancet.suffix (cost:=360) (by decide) Reed.price last
  omega

theorem viaWest {t} (h : Bill .west t) : 2757 ≤ t := total h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill f t)
    {t : Nat} (w : feasible t) : 2709 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total h
    cases f <;> simp [Lancet.before] at q <;> omega
  omega

theorem times : 2709*17=46053 ∧ 2757*17=46869 ∧ 2887-2709=178 ∧
    178*17=3026 := by decide

#print axioms needed
#print axioms excluded
#print axioms chain
#print axioms restrictTo
#print axioms settled
#print axioms late
#print axioms afterWest
#print axioms rest
#print axioms grouped
#print axioms span
#print axioms total
#print axioms viaWest
#print axioms chapter
#print axioms times
end Sundial
