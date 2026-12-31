import Diadem

namespace Lancet

-- The induction now works over the low part of the tube as well.
def Full (touch lip : Nat → Nat → Prop) : Prop :=
  ∀ x g, 3883 ≤ x → x ≤ 3917 → 2980 ≤ g → g ≤ 3021 →
    touch x g → (x = 3892 ∨ x = 3908) ∧ 2992 ≤ g ∧ ¬ lip x g

theorem noHop {touch lip x g} (cut : Full touch lip)
    (h : Diadem.Trace touch lip x g) : 3892 ≤ x → x ≤ 3908 → 2992 ≤ g → False := by
  induction h with
  | @create p q x g wall birth east west rise openTop =>
    intro lo hi height
    exact (cut p q (by omega) (by omega) (by omega) openTop wall).2.2 birth
  | @keep p q x g wall _ east west rise openTop ih =>
    intro lo hi height
    obtain ⟨eq,b,_⟩ := cut p q (by omega) (by omega) (by omega) openTop wall
    exact ih (by omega) (by omega) b

open Diadem (Ticket Location)

-- These implications, not an equality of hidden timers, are the interface.
structure EndCover (t : Ticket) (e : Nat) : Prop where
  base : 47 ≤ e
  loc : Location t
  origin : t.hop = true → ∃ touch lip g,
    Full touch lip ∧ 3019 ≤ g ∧ Diadem.Trace touch lip t.x g
  cold : t.wb = 0 → t.hop = false → 49 ≤ e
  east : 0 < t.wb → 3898 ≤ t.x → 49 ≤ e
  west : 0 < t.wb → t.x ≤ 3894 → 48 ≤ e
  edge : 0 < t.wb → t.x = 3897 → 48 ≤ e

theorem fast {t e} (p : EndCover t e) (short : e ≤ 48) :
    0 < t.wb ∧ 3892 ≤ t.x ∧ t.x ≤ 3897 := by
  obtain ⟨a,b,_⟩ := p.loc
  have none : t.hop = false := by
    cases eq : t.hop with
    | false => rfl
    | true =>
      obtain ⟨_,_,_,cut,high,path⟩ := p.origin eq
      exact (noHop cut path a b (by omega)).elim
  have charged : 0 < t.wb := by
    apply Classical.byContradiction
    intro z
    have := p.cold (by omega) none
    omega
  have := p.east charged
  omega

theorem fastest {t e} (p : EndCover t e) (small : e ≤ 47) :
    0 < t.wb ∧ (t.x = 3895 ∨ t.x = 3896) := by
  obtain ⟨a,b,c⟩ := fast p (by omega)
  have w := p.west a
  have d := p.edge a
  omega

-- Earlier rows and the deadline have different right-hand sides.
-- The deadline can be reached by a cheap prefix; its continuation
-- then needs the extra update.
def Receipt (t : Ticket) (limit r : Nat) : Prop :=
  (r < limit → t.wb = 0 ∨ 3898 ≤ t.x) ∧
  (r = limit → t.wb = 0 ∨ 3897 ≤ t.x)

theorem add {t e n r} (p : EndCover t e) (short : e ≤ 48)
    (h : Receipt t n r) : n + 48 ≤ r+e := by
  obtain ⟨a,b,c⟩ := fast p short
  have base := p.base
  by_cases y : r < n
  · have := h.1 y
    omega
  by_cases w : e ≤ 47
  · have f := fastest p w
    by_cases z : r = n
    · have := h.2 z
      omega
    omega
  omega

theorem lastH {s a h : Nat} (start : 79 ≤ s) (limit : a ≤ 88) (order : s ≤ a)
    (rise : h ≤ 2826+1+(a-s+1)*5+29) : h < 2911 := by omega

def cold : List (Nat × Nat) :=
  [(29,66),(20,75),(21,74),(24,71),
   (29,67),(28,67),(27,69),(26,69),(25,70),(24,71),(23,72),(22,73),(21,75),(21,75)]

def low : List (Nat × Nat) :=
  [(50,37),(46,41),(45,42),(50,37)]

theorem direct {x y} (h : (x,y) ∈ cold) : 95 ≤ x+y := by
  have all : (cold.all fun p => decide (95 ≤ p.1+p.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all _ h)

theorem returnCost {x y} (h : (x,y) ∈ low) : 87 ≤ x+y := by
  have all : (low.all fun p => decide (87 ≤ p.1+p.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all _ h)

inductive Branch (z : Fret.Visit) (t : Ticket) : Prop where
  | fixed {x y b g : Nat} (clock : z.k ≤ b) (record : (x,y) ∈ cold)
      (gate : b+x ≤ g) (hit : Receipt t (g+y-1) z.r)
  | high {h j n u : Nat} (apex : z.k+44 ≤ h)
      (fall : 34000 ≤ 1000+n*4001) (lowPoint : h+n ≤ j)
      (last : j < u) (hit : Receipt t (u+40) z.r)
  | motor (supply : z.rider=true) (hit : Receipt t (z.a+10+76) z.r)
  | excursion {x y u : Nat} (supply : z.rider=true) (record : (x,y) ∈ low)
      (gate : z.a+x ≤ u) (hit : Receipt t (u+y-1) z.r)
  | loop {x y} (supply : z.rider=true)
      (order : (x,y) ∈ [(57,30),(68,21),(57,30)]) (pay : z.a+x+y ≤ z.r)

theorem partition {z : Fret.Visit} {t e} (p : EndCover t e) (cheap : e ≤ 48)
    (h : Branch z t) : z.k+142 ≤ z.r+e ∨ (z.rider=true ∧ z.a+134 ≤ z.r+e) := by
  cases h with
  | fixed clock record gate hit =>
    have := direct record
    have q := add p cheap hit
    omega
  | high apex fall lowPoint last hit =>
    have := Fret.descent fall
    have q := add p cheap hit
    omega
  | motor supply hit =>
    have q := add p cheap hit
    exact Or.inr ⟨supply,by omega⟩
  | excursion supply record gate hit =>
    have := returnCost record
    have q := add p cheap hit
    exact Or.inr ⟨supply,by omega⟩
  | loop supply order pay =>
    have := p.base
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at order
    exact Or.inr ⟨supply,by omega⟩

def Short (z : Fret.Visit) (t : Ticket) : Prop :=
  z.r ≤ 109 → z.r ≤ z.k+94 → (z.rider=true → z.r ≤ z.a+86) → Branch z t

theorem joint {z : Fret.Visit} {t e} (p : EndCover t e) (h : Short z t) :
    357 ≤ z.l+z.r+80+e := by
  have pair := Fret.joint z
  have base := p.base
  have door := z.door
  have throat := z.throat
  by_cases tiny : z.l+z.r+80+e < 357
  · have a : z.rider=true → z.r ≤ z.a+86 := by
      intro w
      have := z.motor w
      omega
    rcases partition p (by omega) (h (by omega) (by omega) a) with q | ⟨w,q⟩
    · omega
    · have := z.motor w
      omega
  omega

inductive Triple (b : Nat) : Prop where
  | main {z : Fret.Visit} {t e} (ends : EndCover t e)
      (trace : Short z t) (paid : z.l+z.r+80+e ≤ b)
  | reset (paid : 120+26+105+80+47 ≤ b)
  | longer (paid : 337+47 ≤ b)

theorem price {b} (h : Triple b) : 357 ≤ b := by
  cases h with
  | main ends trace paid => exact Nat.le_trans (joint ends trace) paid
  | reset paid | longer paid => omega
-- Exchangeable suffix boundary. Other words keep their old expenses.
inductive WestBill (room : Nat → Prop) (b : Nat) : Prop where
  | actual {p n : Nat} (prior : p=121+174 ∨ p=Diadem.westZ) (delivery : room n)
      (paid : p+179+n ≤ b)
  | other {v} (kind : v ∈ Fret.others (121+174) Diadem.westZ) (paid : v ≤ b)

theorem west {room : Nat → Prop} {f n} (cap : f ≤ 395)
    (charge : ∀ {i}, room i → f ≤ i) (h : WestBill room n) : 474+f ≤ n := by
  cases h with
  | actual prior delivery paid =>
    have m := charge delivery
    have v : Diadem.westZ = 348 := by decide
    omega
  | @other v kind paid =>
    have all : ((Fret.others (121+174) Diadem.westZ).all
      fun q => decide (869 ≤ q)) = true := by decide
    have := of_decide_eq_true (List.all_eq_true.mp all _ kind)
    omega

inductive Tail (room : Nat → Prop) : Chapter.First → Nat → Prop where
  | direct {a n g b} (toA : Shoal.East 3 ≤ g) (atA : Vault.Body 2 a)
      (delivery : room n) (paid : g+a+40+n ≤ b) : Tail room .east b
  | viaZ {n b} (delivery : room n)
      (paid : Chapter.priorZ .east+179+n ≤ b) : Tail room .east b
  | other {v b} (kind : v ∈ Fret.others (Shoal.East 3) (Chapter.priorZ .east))
      (paid : v ≤ b) : Tail room .east b
  | viaWest {b g r : Nat} (entry : West.Gate g) (supply : WestBill room r)
      (paid : g+r ≤ b) : Tail room .west b

def before : Chapter.First → Nat
  | .east => 605
  | .west => 653

theorem suffix {room : Nat → Prop} {cost b f} (cap : cost ≤ 395)
    (charge : ∀ {i}, room i → cost ≤ i) (h : Tail room f b) :
    before f + cost ≤ b := by
  cases h with
  | direct toA atA delivery paid =>
    have a := Vault.body (by decide) atA
    have m := charge delivery
    have j : Shoal.East 3 = 424 := by decide
    change 605 + _ ≤ _
    omega
  | viaZ delivery paid =>
    have m := charge delivery
    have j : Chapter.priorZ .east = 601 := by decide
    change 605 + _ ≤ _
    omega
  | other kind paid =>
    have all : ((Fret.others (Shoal.East 3) (Chapter.priorZ .east)).all
      fun q => decide (1082 ≤ q)) = true := by decide
    have := of_decide_eq_true (List.all_eq_true.mp all _ kind)
    change 605 + _ ≤ _
    omega
  | viaWest entry supply paid =>
    have a := West.first entry
    have m := west cap charge supply
    change 653 + _ ≤ _
    omega

def Bill (start room : Nat → Prop) (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m b, Weir.Prefix start p ∧ Ford.Bill (Chime.Main Chime.Passage) m ∧
    Tail room f b ∧ p+m+b ≤ t

theorem total {f : Chapter.First} {start room : Nat → Prop} {d u t : Nat} (cap : u ≤ 395)
    (floor : ∀ {e}, start e → d ≤ e) (charge : ∀ {i}, room i → u ≤ i)
    (h : Bill start room f t) : 1497+d+before f+u ≤ t := by
  obtain ⟨p,m,b,r,z,q,h⟩ := h
  have a := Weir.firstK floor r
  have c := Chime.middle z
  have x := suffix cap charge q
  omega

theorem viaWest {t : Nat} (h : Bill Cleat.Passage Triple .west t) : 2745 ≤ t :=
  total (u:=357) (by decide) Cleat.price price h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Cleat.Passage Triple f t)
    {t : Nat} (w : feasible t) : 2697 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total (u:=357) (by decide) Cleat.price price h
    cases f <;> simp [before] at q <;> omega
  omega

theorem times : 2697*17=45849 ∧ 2745*17=46665 ∧ 2887-2697=190 ∧
    190*17=3230 := by decide

#print axioms noHop
#print axioms fast
#print axioms fastest
#print axioms add
#print axioms lastH
#print axioms direct
#print axioms returnCost
#print axioms partition
#print axioms joint
#print axioms price
#print axioms west
#print axioms suffix
#print axioms total
#print axioms viaWest
#print axioms chapter
#print axioms times
end Lancet
