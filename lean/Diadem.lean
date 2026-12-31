import Cleat

namespace Diadem

-- The static coverage and forward enclosures are separate obligations.
-- The last receipt is for the SAME handoff that occurs on the billed path.
theorem westStep {s a h : Nat} (start : 79 ≤ s) (limit : a ≤ 87) (order : s ≤ a)
    (rise : h ≤ 2826+1+(a-s+1)*5+26) : h < 2911 := by omega

theorem firstRise {d v : Nat} (paid : (119000 ≤ 3000*v ∧ 1+v ≤ d) ∨
    (84000 ≤ 3000*v ∧ 12+v ≤ d)) : 50 ≤ 10+d := by omega

-- A waiting hop must be issued at a lip or persist across the test
-- for a wall on the same side. The previous centre has not exited.
inductive Trace (touch lip : Nat → Nat → Prop) : Nat → Nat → Prop where
  | create {p q x g} (wall : touch p q) (birth : lip p q)
      (east : x ≤ p+9) (west : p ≤ x+9) (rise : g ≤ q+12)
      (openTop : q ≤ 3021) : Trace touch lip x g
  | keep {p q x g} (wall : touch p q) (prev : Trace touch lip p q)
      (east : x ≤ p+9) (west : p ≤ x+9) (rise : g ≤ q+12)
      (openTop : q ≤ 3021) : Trace touch lip x g

def Geometry (touch lip : Nat → Nat → Prop) : Prop :=
  ∀ x g, 3896 ≤ x → x ≤ 3917 → 2994 ≤ g → g ≤ 3021 →
    touch x g → x = 3908 ∧ 3006 ≤ g ∧ ¬ lip x g

theorem noHop {touch lip x g} (cut : Geometry touch lip)
    (h : Trace touch lip x g) : 3905 ≤ x → x ≤ 3908 → 3006 ≤ g → False := by
  induction h with
  | @create p q x g wall birth east west rise openTop =>
    intro lo hi height
    exact (cut p q (by omega) (by omega) (by omega) openTop wall).2.2 birth
  | @keep p q x g wall _ east west rise openTop ih =>
    intro lo hi height
    obtain ⟨eq,b,_⟩ := cut p q (by omega) (by omega) (by omega) openTop wall
    exact ih (by omega) (by omega) b

-- Forget even the projected wall bank. Both ages and speeds reopen
-- according to the independent Crest interface.
structure Ticket where
  x : Nat
  wb : Nat
  hop : Bool

def Location (t : Ticket) : Prop := 3892 ≤ t.x ∧ t.x ≤ 3908 ∧ t.wb ≤ 18
def Sold (t : Ticket) : Prop := Location t ∧ (t.wb = 0 ∨ 3900 ≤ t.x)

structure EndCover (t : Ticket) (e : Nat) : Prop where
  base : 47 ≤ e
  origin : t.hop = true → ∃ touch lip g,
    Geometry touch lip ∧ 3019 ≤ g ∧ Trace touch lip t.x g
  plain : Location t → t.wb = 0 → t.x < 3905 → 48 ≤ e
  right : Location t → t.wb = 0 → 3905 ≤ t.x → t.hop = false → 48 ≤ e
  climb : Location t → 0 < t.wb → 3900 ≤ t.x → 48 ≤ e

theorem invoice {t e} (h : EndCover t e) (s : Sold t) : 48 ≤ e := by
  obtain ⟨loc,cond⟩ := s
  by_cases empty : t.wb = 0
  · by_cases x : t.x < 3905
    · exact h.plain loc empty x
    refine h.right loc empty (by omega) ?_
    cases eq : t.hop with
    | false => rfl
    | true =>
      obtain ⟨_,_,_,cut,high,path⟩ := h.origin eq
      exact (noHop cut path (by omega) loc.2.1 (by omega)).elim
  exact h.climb loc (by omega) (by omega)

theorem fastColumn {t e} (h : EndCover t e) (loc : Location t)
    (fast : e ≤ 47) : 3892 ≤ t.x ∧ t.x ≤ 3899 ∧ 0 < t.wb := by
  have n : ¬ (t.wb = 0 ∨ 3900 ≤ t.x) :=
    fun cond => (by have := invoice h ⟨loc,cond⟩; omega)
  exact ⟨loc.1,by omega⟩

-- If the 12a controller reaches its deadline, an earlier exit was
-- excluded; every receipt of this very last layer must pass Sold.
def Seal (t : Ticket) (limit r : Nat) : Prop :=
  limit < r ∨ (r = limit ∧ Sold t)

theorem extendsPrice {t e n r} (g : EndCover t e) (fast : e = 47)
    (s : Seal t n r) : n+1 ≤ r := by
  rcases s with x | ⟨_,x⟩
  · exact x
  · have := invoice g x
    omega

def cold : List (Nat × Nat) :=
  [(29,65),(20,74),(21,73),(24,70),
   (29,66),(28,66),(27,68),(26,68),(25,69),(24,70),(23,71),(22,72),(21,74),(21,74)]

def low : List (Nat × Nat) :=
  [(50,36),(46,40),(45,41),(50,36),
   (24+4+12+17,30),(24+4+16+24,21),(43+4+9+1,30)]

theorem fixed {x y : Nat} (h : (x,y) ∈ cold) : 94 ≤ x+y := by
  have all : (cold.all fun p => decide (94 ≤ p.1+p.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all (x,y) h)

theorem returnCost {x y : Nat} (h : (x,y) ∈ low) : 86 ≤ x+y := by
  have all : (low.all fun p => decide (86 ≤ p.1+p.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all (x,y) h)

inductive Crossing (z : Fret.Visit) (t : Ticket) : Prop where
  | old {x y b g : Nat} (clock : z.k ≤ b) (record : (x,y) ∈ cold)
      (gate : b+x ≤ g) (hit : Seal t (g+y-1) z.r)
  | high {h j n u : Nat} (apex : z.k+44 ≤ h)
      (fall : 34000 ≤ 1000+n*4001) (lowPoint : h+n ≤ j)
      (last : j < u) (hit : Seal t (u+39) z.r)
  | motor (supply : z.rider=true) (hit : Seal t (z.a+10+75) z.r)
  | excursion {x y u : Nat} (supply : z.rider=true) (record : (x,y) ∈ low)
      (gate : z.a+x ≤ u) (hit : Seal t (u+y-1) z.r)

theorem window {z : Fret.Visit} {t e} (p : EndCover t e) (f : e = 47)
    (c : Crossing z t) (one : z.r ≤ z.k+93)
    (two : z.rider=true → z.r ≤ z.a+85) : False := by
  cases c with
  | old clock record gate hit =>
    have := fixed record
    have q := extendsPrice p f hit
    omega
  | high apex fall lowPoint last hit =>
    have := Fret.descent fall
    have q := extendsPrice p f hit
    omega
  | motor supply hit =>
    have := two supply
    have q := extendsPrice p f hit
    omega
  | excursion supply record gate hit =>
    have := two supply
    have h := returnCost record
    have q := extendsPrice p f hit
    omega

def Short (z : Fret.Visit) (t : Ticket) : Prop :=
  z.r ≤ 108 → z.r ≤ z.k+93 → (z.rider=true → z.r ≤ z.a+85) → Crossing z t

theorem joint {z : Fret.Visit} {t e} (p : EndCover t e) (h : Short z t) :
    356 ≤ z.l+z.r+80+e := by
  have := Fret.joint z
  have base := p.base
  have door := z.door
  have throat := z.throat
  by_cases tiny : z.l+z.r+80+e < 356
  · have r : z.r ≤ z.k+93 := by omega
    have a : z.rider=true → z.r ≤ z.a+85 := by
      intro w
      have := z.motor w
      omega
    exact (window p (by omega) (h (by omega) r a) r a).elim
  omega

inductive Triple (b : Nat) : Prop where
  | direct {z : Fret.Visit} {t e} (ends : EndCover t e)
      (trace : Short z t) (paid : z.l+z.r+80+e ≤ b)
  | reset (paid : 120+26+105+80+47 ≤ b)
  | longer (paid : 337+47 ≤ b)

theorem price {b} (h : Triple b) : 356 ≤ b := by
  cases h with
  | direct ends trace paid => exact Nat.le_trans (joint ends trace) paid
  | reset paid | longer paid => omega

def westZ := min 135 (121+185) + Chapter.afterZ

inductive Western (b : Nat) : Prop where
  | actual {p n : Nat} (prior : p=121+174 ∨ p=westZ) (delivery : Triple n)
      (paid : p+179+n ≤ b)
  | other {v} (kind : v ∈ Fret.others (121+174) westZ) (paid : v ≤ b)

theorem detours : Fret.others (Shoal.East 3) (Chapter.priorZ .east)
      = [1136,1082,1239,1259,1122] ∧
    (Fret.others (121+174) westZ).map (fun w => 179+w)
      = [1186,1132,1165,1185,1048] := by decide

theorem late {n} (s : Western n) : 830 ≤ n := by
  cases s with
  | actual prior delivery paid =>
    have h := price delivery
    have j : westZ = 348 := by decide
    omega
  | @other v kind paid =>
    have all : ((Fret.others (121+174) westZ).all fun q => decide (830 ≤ q)) = true := by decide
    exact Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp all _ kind)) paid

inductive Tail : Chapter.First → Nat → Prop where
  | direct {a n g b} (toA : Shoal.East 3 ≤ g) (atA : Vault.Body 2 a)
      (delivery : Triple n) (paid : g+a+40+n ≤ b) : Tail .east b
  | viaZ {n b} (delivery : Triple n)
      (paid : Chapter.priorZ .east+179+n ≤ b) : Tail .east b
  | other {v b} (kind : v ∈ Fret.others (Shoal.East 3) (Chapter.priorZ .east))
      (paid : v ≤ b) : Tail .east b
  | viaWest {b g r : Nat} (entry : West.Gate g) (supply : Western r)
      (paid : g+r ≤ b) : Tail .west b

def rate : Chapter.First → Nat
  | .east => 961
  | .west => 1009

theorem suffix {f b} (h : Tail f b) : rate f ≤ b := by
  cases h with
  | direct toA atA delivery paid =>
    have a := Vault.body (by decide) atA
    have m := price delivery
    have j : Shoal.East 3 = 424 := by decide
    change 961 ≤ _
    omega
  | viaZ delivery paid =>
    have m := price delivery
    have j : Chapter.priorZ .east = 601 := by decide
    change 961 ≤ _
    omega
  | other kind paid =>
    have all : ((Fret.others (Shoal.East 3) (Chapter.priorZ .east)).all
      fun q => decide (961 ≤ q)) = true := by decide
    exact Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp all _ kind)) paid
  | viaWest entry supply paid =>
    have a := West.first entry
    have m := late supply
    change 1009 ≤ _
    omega

def Bill (start : Nat → Prop) (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m b, Weir.Prefix start p ∧ Ford.Bill (Chime.Main Chime.Passage) m ∧
    Tail f b ∧ p+m+b ≤ t

theorem total {f : Chapter.First} {start : Nat → Prop} {d t : Nat}
    (floor : ∀ {e}, start e → d ≤ e) (h : Bill start f t) : 1497+d+rate f ≤ t := by
  obtain ⟨p,m,b,r,z,q,h⟩ := h
  have a := Weir.firstK floor r
  have c := Chime.middle z
  have x := suffix q
  omega

theorem viaWest {t : Nat} (h : Bill Cleat.Passage .west t) : 2744 ≤ t :=
  total Cleat.price h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Cleat.Passage f t)
    {t : Nat} (w : feasible t) : 2696 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total Cleat.price h
    cases f <;> simp [rate] at q <;> omega
  omega

theorem times : 2696*17=45832 ∧ 2744*17=46648 ∧ 2887-2696=191 ∧
    191*17=3247 := by decide

#print axioms westStep
#print axioms firstRise
#print axioms noHop
#print axioms invoice
#print axioms fastColumn
#print axioms extendsPrice
#print axioms fixed
#print axioms returnCost
#print axioms window
#print axioms joint
#print axioms price
#print axioms detours
#print axioms late
#print axioms suffix
#print axioms total
#print axioms viaWest
#print axioms chapter
#print axioms times
end Diadem
