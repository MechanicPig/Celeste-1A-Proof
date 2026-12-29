import Span

namespace Vault

-- One quote per day; paying the first six updates requires no
-- assumption on the length of an arbitrary later residence.
theorem shaft {t y : Nat} (p : t ≤ 5)
    (h : y ≤ 275 ∨ ∃ n, n ≤ t ∧ 275 ≤ 264+5*n ∧ y+6*n ≤ 264+6*t) :
    y < 280 := by
  rcases h with h|⟨n,u,v,w⟩ <;> omega

-- d=73 is the last date before one allows the first whole-pixel return.
-- The terminal displacement screens use positive absolute speed in sixths.
def Enough (t cap : Nat) : Prop :=
  ∀ k : Nat, 1 ≤ k → k + 73 + 10 ≤ t →
    148*k*(2*cap+246*(k+1)) < (302-44-8*k)*72000

theorem timing {t c : Nat} (h : Enough t c) {u : Nat} (le : u ≤ t) :
    Enough u c := by
  exact fun k step cost => h k step (Nat.le_trans cost le)

theorem early : Enough 91 4791 := by
  intro k lo hi
  have : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases this with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem middle : Enough 86 18480 := by
  intro k lo hi
  have : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases this with (rfl|rfl|rfl) <;> decide

theorem late : Enough 83 29999 := by
  intro k lo hi
  omega

-- r is a local activation date, u the number of later actions.
-- In the unrestricted tail, the two entries pay 110 and 26+84 alike.
inductive Hot (j b : Nat) : Prop where
  | poor {r u} (window : 53 ≤ r ∧ r ≤ 57)
      (top : Span.NoAlarm 91 u) (paid : r+u ≤ b)
  | first {r u} (window : 58 ≤ r ∧ r ≤ 60)
      (top : Span.NoAlarm (80+j) u) (paid : r+u ≤ b)
  | second {r u} (window : 61 ≤ r ∧ r ≤ 67)
      (top : Span.NoAlarm (77+j) u) (paid : r+u ≤ b)
  | third {r u} (window : 68 ≤ r ∧ r ≤ 73)
      (top : Span.NoAlarm 76 u) (paid : r+u ≤ b)
  | old {r u} (window : 74 ≤ r ∧ r ≤ 109)
      (top : 71 ≤ u) (paid : r+u ≤ b)
  | rebuild {r u} (window : 53 ≤ r ∧ r ≤ 83)
      (top : Span.NoAlarm 65 u) (paid : 26+r+u ≤ b)
  | last {r u} (window : 110 ≤ r)
      (top : Span.NoAlarm 35 u) (paid : r+u ≤ b)

theorem ranges {r : Nat} (h : 53 ≤ r) :
    (53 ≤ r ∧ r ≤ 57 ∨ 58 ≤ r ∧ r ≤ 60 ∨ 61 ≤ r ∧ r ≤ 67 ∨
      68 ≤ r ∧ r ≤ 73 ∨ 74 ≤ r ∧ r ≤ 109 ∨ 110 ≤ r) ∧
    (r ≤ 83 ∨ 110 ≤ 26+r) := by omega

theorem car {j b : Nat} (cap : j ≤ 6) (h : Hot j b) : 139+j ≤ b := by
  cases h with
  | old window top paid => omega
  | poor window top paid | first window top paid | second window top paid
  | third window top paid | rebuild window top paid | last window top paid =>
    have := Span.direct top
    omega

-- A free jump to 1 could occur without any paid step here. It does
-- not occur in either of the two- and three-transition returns.
inductive ReturnPath (b : Nat) : Prop where
  | paid {u r} (first : 34 ≤ u) (last : 31 ≤ r) (bill : u+80+r ≤ b)
  | short {u r} (first : 6 ≤ u ∧ u < 34)
      (dry : u < 41 → 59 ≤ r) (bill : u+80+r ≤ b)
  | third {u r} (first : 6 ≤ u) (last : 31 ≤ r) (bill : u+3*37+r ≤ b)
  | long (bill : 4*37 ≤ b)

theorem revisit {b} (h : ReturnPath b) : 145 ≤ b := by
  cases h with
  | short first dry bill =>
    have := dry (by omega)
    omega
  | paid first last bill | third first last bill | long bill => omega

inductive Body (j b : Nat) : Prop where
  | cold (stay : Span.NoAlarm (138+j) b)
  | reset {u} (stay : Span.NoAlarm 118 u) (bill : 26+u ≤ b)
  | hot (heat : Hot j b)
  | visit (paid : ReturnPath b)

theorem body {j b} (cap : j ≤ 6) (h : Body j b) : 139+j ≤ b := by
  cases h with
  | cold stay => have := Span.direct stay; omega
  | reset stay bill => have := Span.direct stay; omega
  | hot heat => exact car cap heat
  | visit paid => have := revisit paid; omega

-- Upgrade only the first of the seven east-first histories: no Z,
-- a genuine ordinary A -> B entry, and an admissible paired B -> D bill.
inductive Tail (j : Nat) : Chapter.First → Nat → Prop where
  | direct {a n g b} (toA : Span.East 172 ≤ g)
      (atA : Body j a) (pair : Fret.Pair n)
      (pay : g+a+40+n+47 ≤ b) : Tail j .east b
  | viaZ {n b} (pair : Fret.Pair n)
      (pay : Chapter.priorZ .east+179+n+47 ≤ b) : Tail j .east b
  | other {v b} (kind : v ∈ Fret.others (Span.East 172) (Chapter.priorZ .east))
      (pay : v ≤ b) : Tail j .east b
  | oldWest {b} (w : Fret.Tail .west b) : Tail j .west b

def bills (j : Nat) :=
  [955+j,1133,1079,1135,1239,1259,1122]

def rate (j : Nat) : Chapter.First → Nat
  | .east => 955+j
  | .west => 1008

theorem receipt {j b} (cap : j ≤ 6) (h : Tail j .east b) :
    ∃ r ∈ bills j, r ≤ b := by
  cases h with
  | direct ag atA pair pay =>
    have := body cap atA
    have _hn := Fret.chamber pair
    change 421 ≤ _ at ag
    exact ⟨955+j, List.mem_cons_self, by omega⟩
  | viaZ pair pay =>
    have := Fret.chamber pair
    have p : Chapter.priorZ .east = 601 := by rfl
    rw [p] at pay
    exact ⟨1135, by simp [bills], by omega⟩
  | @other v b kind pay =>
    change v ∈ [1133,1079,1239,1259,1122] at kind
    refine ⟨v,?_,pay⟩
    simp only [bills,List.mem_cons,List.not_mem_nil,or_false] at kind ⊢
    omega

theorem price {j f b} (cap : j ≤ 6) (h : Tail j f b) : rate j f ≤ b := by
  cases f with
  | east =>
    obtain ⟨r,m,p⟩ := receipt cap h
    simp only [bills,List.mem_cons,List.not_mem_nil,or_false] at m
    simp only [rate]
    omega
  | west =>
    cases h with
    | oldWest w => exact Fret.suffix w

def Bill (room : Nat → Prop) (j : Nat) (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m v b, Weir.Prefix room p ∧ Chapter.Journey v m ∧ (v=56 ∨ v=86) ∧
    Tail j f b ∧ p+m+b ≤ t

theorem total {f : Chapter.First} {room : Nat → Prop} {fee j t : Nat}
    (floor : ∀ {e}, room e → fee ≤ e) (cap : j ≤ 6) (h : Bill room j f t) :
    1495+fee+rate j f ≤ t := by
  obtain ⟨p,m,v,b,start,journey,finish,tail,spent⟩ := h
  have x := Weir.firstK floor start
  have y := Chapter.through journey finish
  have z := price cap tail
  omega

theorem secondary {f : Chapter.First} {t j : Nat} (cap : j ≤ 6)
    (h : Bill (fun e => 235 ≤ e) j f t) : 2685+j ≤ t := by
  have r := total (fee:=235) (fun x => x) cap h
  cases f <;> simp only [rate] at r <;> omega

theorem viaWest {t j : Nat} (cap : j ≤ 6) (h : Bill Sill.Passage j .west t) :
    2739 ≤ t := total Sill.handoff cap h

theorem chapter (feasible : Nat → Prop) {j : Nat} (cap : j ≤ 6)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Sill.Passage j f t)
    {t : Nat} (w : feasible t) : 2686+j ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total Sill.handoff cap h
    cases f <;> simp only [rate] at q <;> omega
  omega

theorem current (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Sill.Passage 2 f t)
    {t : Nat} (w : feasible t) : 2688 ≤ t :=
  chapter feasible (j:=2) (by decide) covers w

theorem times : 2688*17=45696 ∧ 2739*17=46563 ∧ 2887-2688=199 ∧
    199*17=3383 := by decide

#print axioms shaft
#print axioms timing
#print axioms early
#print axioms middle
#print axioms late
#print axioms ranges
#print axioms car
#print axioms revisit
#print axioms body
#print axioms receipt
#print axioms price
#print axioms total
#print axioms secondary
#print axioms viaWest
#print axioms chapter
#print axioms current
#print axioms times
end Vault
