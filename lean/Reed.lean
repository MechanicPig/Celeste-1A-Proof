import Ogee

namespace Reed

open Diadem (Ticket)

-- Only for heights BEFORE first touching 2944. No other board is in reach.
def board (h : Nat) : Nat :=
  if 2938000 ≤ h then max h 2945000
  else if 2925000 ≤ h then h + 1000
  else h

theorem boardMonotone {h k : Nat} (le : h ≤ k) : board h ≤ board k := by
  unfold board
  split <;> split <;> (try split) <;> (try split) <;> omega

-- a=0 is the old (possibly spent) group, a=45 postpones the request.
def rate (a i : Nat) : Nat :=
  if i < a then (if i ≤ 6 then 3000 else 2001)
  else if i = a then 1
  else if i ≤ a+10 then 4001
  else if i < a+35 then 3000 else 2001

def envelope (a : Nat) : Nat → Nat
  | 0 => if a=0 then 2801001 else 2800000
  | i+1 => board (envelope a i) + rate a (i+1)

theorem later (a i : Nat) : envelope a i ≤ envelope a (i+1) := by
  simp only [envelope]
  unfold board
  split <;> (try split) <;> omega

theorem forward {a i j : Nat} (step : i ≤ j) : envelope a i ≤ envelope a j := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    simp [e]
  | succ j ih =>
    by_cases u : i ≤ j
    · exact Nat.le_trans (ih u) (later a j)
    have e : i=j+1 := by omega
    simp [e]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem noHigh {a : Nat} (h : a ≤ 45) : envelope a 44 < 2944000 := by
  have bound : ((List.range 46).all fun n => decide (envelope n 44 ≤ 2940014)) = true := by
    decide +kernel
  have e := of_decide_eq_true (List.all_eq_true.mp bound a (List.mem_range.mpr (by omega)))
  omega

structure Climb (a n : Nat) (x : Nat → Nat) : Prop where
  delay : a ≤ 45
  head : x 0 ≤ envelope a 0
  next : ∀ i, i < n → x (i+1) ≤ board (x i) + rate a (i+1)
  goal : 2944000 ≤ x n

theorem lift {a n x} (h : Climb a n x) {i} (small : i ≤ n) :
    x i ≤ envelope a i := by
  induction i with
  | zero => exact h.head
  | succ i ih =>
    simp only [envelope]
    have u := h.next i small
    exact Nat.le_trans u (Nat.add_le_add_right (boardMonotone (ih (by omega))) _)

theorem high {a n x} (h : Climb a n x) : 45 ≤ n := by
  by_cases small : n ≤ 44
  · have := Nat.le_trans h.goal (Nat.le_trans (lift h (Nat.le_refl n)) (forward small))
    have := noHigh h.delay
    omega
  omega

theorem revDoor {s u g : Nat} (start : 79 ≤ s) (last : u ≤ 91) (order : s < u)
    (motion : g ≤ 2816 + (u-s)*5 + 32) : g < 2911 := by omega

theorem throughSide {x i : Nat} (age : i ≤ 9) (travel : x ≤ 3828+3*i+4) :
    x < 3860 := by omega

def quote (x : Nat) (may : Bool) : Nat :=
  if may=false ∨ 3904 ≤ x then 51 else Ogee.quote x may

structure Cover (t : Ticket) (e : Nat) : Prop where
  old : Ogee.Cover t e
  edge : 0 < t.wb → 3904 ≤ t.x → 51 ≤ e
  cold : t.wb=0 → 51 ≤ e

theorem tariff {t e may} (h : Cover t e) (p : 0 < t.wb → may=true) :
    quote t.x may ≤ e := by
  have := Ogee.tariff h.old p
  unfold quote
  split
  · have b := h.cold
    have a := h.edge
    cases may <;> simp at * <;> omega
  assumption

-- A pass either pays the requested bill, OR makes another set necessary.
-- There is no need for its new boxes to refine old boxes by inclusion.
def Paid (t : Ticket) (n r : Nat) : Prop :=
  ∃ may : Bool, (0 < t.wb → may=true) ∧ n+48 ≤ r+quote t.x may

inductive Cascade (t : Ticket) (n r : Nat) : Prop → Prop where
  | final {old : Prop} (ok : old → r ≤ n → Paid t n r) : Cascade t n r old
  | check {old : Prop} {gate flag : Nat → Prop}
      (mark : old → r ≤ n → Ogee.Screen gate flag r)
      (safe : old → r ≤ n → flag r → Paid t n r)
      (next : Cascade t n r (∀ i, i < r → gate i)) : Cascade t n r old

theorem transfer {t n r cond} (h : Cascade t n r cond) (lock : cond)
    (onTime : r ≤ n) : Paid t n r := by
  induction h with
  | final ok => exact ok lock onTime
  | @check old gate flag mark safe next ih =>
    by_cases found : flag r
    · exact safe lock onTime found
    exact ih (fun _ prior => Ogee.through (mark lock onTime) found prior)

def Receipt (t : Ticket) (n r : Nat) := Cascade t n r True

theorem join {t e n r} (h : Cover t e) (invoice : Receipt t n r) : n+48 ≤ r+e := by
  by_cases d : r ≤ n
  · obtain ⟨_,p,v⟩ := transfer invoice True.intro d
    have := tariff h p
    omega
  have := h.old.old.base
  omega

def direct : List (Nat × Nat) :=
  [(32,113),(20,125),(21,124),(24,121),
   (32,114),(31,114),(30,116),(29,116),(28,117),(27,118),(26,119),(25,120),(24,122),(23,122)]

def low : List (Nat × Nat) :=
  [(50,87),(46,91),(48,89),(46,92),(50,87)]

theorem fixed {x v} (h : (x,v) ∈ direct) : 145 ≤ x+v ∧ 48 ≤ v := by
  have all : (direct.all fun p => decide (145 ≤ p.1+p.2 ∧ 48 ≤ p.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all _ h)

theorem detour {x v} (h : (x,v) ∈ low) : 137 ≤ x+v ∧ 48 ≤ v := by
  have all : (low.all fun p => decide (137 ≤ p.1+p.2 ∧ 48 ≤ p.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all _ h)

inductive Branch (z : Fret.Visit) (t : Ticket) : Prop where
  | dry {x v b g : Nat} (clock : z.k ≤ b) (table : (x,v) ∈ direct)
      (gate : b+x ≤ g) (bill : Receipt t (g+v-48) z.r)
  | slat {a n d j u v : Nat} {x : Nat → Nat} (apex : Climb a n x)
      (fall : 34000 ≤ 1000+d*4001) (point : z.k+n+d ≤ j)
      (again : (j+1 ≤ u ∧ v=91) ∨ (j+2 ≤ u ∧ v=89))
      (bill : Receipt t (u+v-48) z.r)
  | motor (supply : z.rider=true) (bill : Receipt t (z.a+10+79) z.r)
  | excursion {x v u : Nat} (supply : z.rider=true) (table : (x,v) ∈ low)
      (gate : z.a+x ≤ u) (bill : Receipt t (u+v-48) z.r)
  | loop {x y} (supply : z.rider=true)
      (order : (x,y) ∈ [(63,30),(74,21),(61,30)]) (pay : z.a+x+y ≤ z.r)

theorem partition {z : Fret.Visit} {t e} (p : Cover t e)
    (h : Branch z t) : z.k+145 ≤ z.r+e ∨ (z.rider=true ∧ z.a+137 ≤ z.r+e) := by
  cases h with
  | dry clock table gate bill =>
    have := fixed table
    have q := join p bill
    omega
  | slat apex fall point again bill =>
    have step := high apex
    have := Fret.descent fall
    have q := join p bill
    omega
  | motor supply bill =>
    have q := join p bill
    exact Or.inr ⟨supply,by omega⟩
  | excursion supply table gate bill =>
    have := detour table
    have q := join p bill
    exact Or.inr ⟨supply,by omega⟩
  | loop supply order pay =>
    have := p.old.old.base
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at order
    exact Or.inr ⟨supply,by omega⟩

def Short (z : Fret.Visit) (t : Ticket) : Prop :=
  z.r ≤ 112 → z.r ≤ z.k+97 → (z.rider=true → z.r ≤ z.a+89) → Branch z t

theorem joint {z : Fret.Visit} {t e} (p : Cover t e) (h : Short z t) :
    360 ≤ z.l+z.r+80+e := by
  have base := p.old.old.base
  have door := z.door
  have throat := z.throat
  by_cases tiny : z.l+z.r+80+e < 360
  · have a : z.rider=true → z.r ≤ z.a+89 := by
      intro w
      have := z.motor w
      omega
    rcases partition p (h (by omega) (by omega) a) with q | ⟨w,q⟩
    · omega
    · have := z.motor w
      omega
  omega

inductive Triple (b : Nat) : Prop where
  | main {z : Fret.Visit} {t e} (ends : Cover t e)
      (trace : Short z t) (paid : z.l+z.r+80+e ≤ b)
  | reset (paid : 120+26+105+80+47 ≤ b)
  | longer (paid : 337+47 ≤ b)

theorem price {b} (h : Triple b) : 360 ≤ b := by
  cases h with
  | main ends trace paid => exact Nat.le_trans (joint ends trace) paid
  | reset paid | longer paid => omega

theorem viaWest {t : Nat} (h : Lancet.Bill Cleat.Passage Triple .west t) : 2748 ≤ t :=
  Lancet.total (u:=360) (by decide) Cleat.price price h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Lancet.Bill Cleat.Passage Triple f t)
    {t : Nat} (w : feasible t) : 2700 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := Lancet.total (u:=360) (by decide) Cleat.price price h
    cases f <;> simp [Lancet.before] at q <;> omega
  omega

theorem times : 2700*17=45900 ∧ 2748*17=46716 ∧ 2887-2700=187 ∧
    187*17=3179 := by decide

#print axioms boardMonotone
#print axioms later
#print axioms forward
#print axioms noHigh
#print axioms lift
#print axioms high
#print axioms revDoor
#print axioms throughSide
#print axioms tariff
#print axioms transfer
#print axioms join
#print axioms fixed
#print axioms detour
#print axioms partition
#print axioms joint
#print axioms price
#print axioms viaWest
#print axioms chapter
#print axioms times
end Reed
