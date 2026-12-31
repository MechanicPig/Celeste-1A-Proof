import Lancet

namespace Ogee

open Diadem (Ticket)

-- Day of the last support is INCLUDED. No current launch can leave
-- both the penultimate and the final movement at five.
theorem noRemote {g i : Nat} (fast : i ≤ 5)
    (motion : g ≤ 2992 + 5*(i-1) + (if i=0 then 0 else 4) + 2)
    (door : 3019 ≤ g) : False := by
  split at motion <;> omega

theorem upMiss {g a b : Nat} (ride : b ≤ a+4) (clear : a ≤ g)
    (caught : g+4 < b) : False := by omega

theorem chargedStep {a b : Nat} (before : a < 2797000)
    (rise : b ≤ a+3000) : b ≤ 2800000 := by omega

theorem horizontal {s a h : Nat} (start : 79 ≤ s) (limit : a ≤ 89) (order : s < a)
    (rise : h ≤ 2826+1+(a-s)*5+29) : h < 2911 := by omega

def quote (x : Nat) (possible : Bool) : Nat :=
  if possible = false ∨ 3904 ≤ x then 50
  else if 3898 ≤ x then 49
  else if x=3895 ∨ x=3896 then 47 else 48

structure Cover (t : Ticket) (e : Nat) : Prop where
  old : Lancet.EndCover t e
  edge : 0 < t.wb → 3904 ≤ t.x → 50 ≤ e
  outside : t.wb = 0 → t.hop = false → e < 50 →
    ∃ i g : Nat, i ≤ 5 ∧ g ≤ 2992 + 5*(i-1) + (if i=0 then 0 else 4) + 2 ∧ 3019 ≤ g

theorem cold {t e} (g : Cover t e) (h : t.wb=0) : 50 ≤ e := by
  obtain ⟨a,b,_⟩ := g.old.loc
  have none : t.hop = false := by
    cases eq : t.hop with
    | false => rfl
    | true =>
      obtain ⟨_,_,_,cut,high,path⟩ := g.old.origin eq
      exact (Lancet.noHop cut path a b (by omega)).elim
  by_cases z : e < 50
  · obtain ⟨i,w,p,m,d⟩ := g.outside h none z
    exact (noRemote p m d).elim
  omega

theorem tariff {t e possible} (g : Cover t e)
    (may : 0 < t.wb → possible = true) : quote t.x possible ≤ e := by
  have base := g.old.base
  have low := cold g
  have top := g.edge
  have east := g.old.east
  have first := Lancet.fastest g.old
  unfold quote
  split
  · cases possible <;> simp at * <;> omega
  split
  · omega
  split <;> omega

def Receipt (t : Ticket) (n r : Nat) : Prop :=
  r ≤ n → ∃ possible : Bool, (0 < t.wb → possible=true) ∧ n+48 ≤ r+quote t.x possible

theorem join {t n r e} (pay : Cover t e) (invoice : Receipt t n r) : n+48 ≤ r+e := by
  have := pay.old.base
  by_cases w : r ≤ n
  · obtain ⟨_,may,f⟩ := invoice w
    have m := tariff pay may
    omega
  omega

-- Alarm is an upper bound on having EVER left the proposed slice.
-- False alarms are OK. At a join every predecessor can raise alarm.
structure Screen (inside alarm : Nat → Prop) (d : Nat) : Prop where
  seed : ∀ i, i < d → ¬inside i → alarm (i+1)
  carry : ∀ i, i < d → alarm i → alarm (i+1)

theorem propagate {n inside alarm} (s : Screen inside alarm n) {i j : Nat}
    (a : alarm i) (early : i ≤ j) (stop : j ≤ n) : alarm j := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    exact e ▸ a
  | succ j ih =>
    by_cases b : i ≤ j
    · exact s.carry j (by omega) (ih b (by omega))
    have e : i = j+1 := by omega
    exact e ▸ a

theorem through {n inside alarm} (s : Screen inside alarm n)
    (clean : ¬alarm n) {i : Nat} (old : i < n) : inside i := by
  apply Classical.byContradiction
  intro out
  exact clean (propagate s (s.seed i old out) old (by omega))

theorem throat {inside alarm} (s : Screen inside alarm 77)
    (clean : ¬alarm 77) {x g : Nat}
    (box : inside 63 → x=3940 ∧ 2984 ≤ g ∧ g ≤ 2987) :
    x=3940 ∧ 2984 ≤ g ∧ g ≤ 2987 :=
  box (through s clean (by decide))

-- Inner pass can fail even to supply update 65.
theorem cut {inside alarm} (s : Screen inside alarm 77)
    (outside : ¬alarm 77) (narrow : (∀ i, i ≤ 64 → inside i) → False) : False :=
  narrow (fun _ le => through s outside (by omega))

-- The second column is a continuation value including end.
def direct : List (Nat × Nat) :=
  [(30,113),(20,123),(21,122),(24,119),
   (30,114),(29,114),(28,116),(27,116),(26,117),(25,118),(24,119),(23,120),(22,122),(21,122)]

def low : List (Nat × Nat) :=
  [(50,85),(46,89),(46,89),(50,85)]

theorem fixed {x v} (h : (x,v) ∈ direct) : 143 ≤ x+v ∧ 48 ≤ v := by
  have all : (direct.all fun p => decide (143 ≤ p.1+p.2 ∧ 48 ≤ p.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all _ h)

theorem detour {x v} (h : (x,v) ∈ low) : 135 ≤ x+v ∧ 48 ≤ v := by
  have all : (low.all fun p => decide (135 ≤ p.1+p.2 ∧ 48 ≤ p.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all _ h)

inductive Branch (z : Fret.Visit) (t : Ticket) : Prop where
  | dry {x v b g : Nat} (clock : z.k ≤ b) (table : (x,v) ∈ direct)
      (gate : b+x ≤ g) (bill : Receipt t (g+v-48) z.r)
  | high {h j n u : Nat} (apex : z.k+44 ≤ h)
      (fall : 34000 ≤ 1000+n*4001) (lowPoint : h+n ≤ j)
      (last : j < u) (bill : Receipt t (u+41) z.r)
  | motor (supply : z.rider=true) (bill : Receipt t (z.a+10+77) z.r)
  | excursion {x v u : Nat} (supply : z.rider=true) (table : (x,v) ∈ low)
      (gate : z.a+x ≤ u) (bill : Receipt t (u+v-48) z.r)
  | loop {x y} (supply : z.rider=true)
      (order : (x,y) ∈ [(58,30),(68,21),(58,30)]) (pay : z.a+x+y ≤ z.r)

theorem partition {z : Fret.Visit} {t e} (p : Cover t e)
    (h : Branch z t) : z.k+143 ≤ z.r+e ∨ (z.rider=true ∧ z.a+135 ≤ z.r+e) := by
  cases h with
  | dry clock table gate bill =>
    have := fixed table
    have q := join p bill
    omega
  | high apex fall lowPoint last bill =>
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
    have := p.old.base
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at order
    exact Or.inr ⟨supply,by omega⟩

def Short (z : Fret.Visit) (t : Ticket) : Prop :=
  z.r ≤ 110 → z.r ≤ z.k+95 → (z.rider=true → z.r ≤ z.a+87) → Branch z t

theorem joint {z : Fret.Visit} {t e} (p : Cover t e) (h : Short z t) :
    358 ≤ z.l+z.r+80+e := by
  have base := p.old.base
  have door := z.door
  have throat := z.throat
  by_cases tiny : z.l+z.r+80+e < 358
  · have a : z.rider=true → z.r ≤ z.a+87 := by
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

theorem price {b} (h : Triple b) : 358 ≤ b := by
  cases h with
  | main ends trace paid => exact Nat.le_trans (joint ends trace) paid
  | reset paid | longer paid => omega

theorem viaWest {t : Nat} (h : Lancet.Bill Cleat.Passage Triple .west t) : 2746 ≤ t :=
  Lancet.total (u:=358) (by decide) Cleat.price price h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Lancet.Bill Cleat.Passage Triple f t)
    {t : Nat} (w : feasible t) : 2698 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := Lancet.total (u:=358) (by decide) Cleat.price price h
    cases f <;> simp [Lancet.before] at q <;> omega
  omega

theorem times : 2698*17=45866 ∧ 2746*17=46682 ∧ 2887-2698=189 ∧
    189*17=3213 := by decide

#print axioms noRemote
#print axioms upMiss
#print axioms chargedStep
#print axioms horizontal
#print axioms cold
#print axioms tariff
#print axioms join
#print axioms propagate
#print axioms through
#print axioms throat
#print axioms cut
#print axioms fixed
#print axioms detour
#print axioms partition
#print axioms joint
#print axioms price
#print axioms viaWest
#print axioms chapter
#print axioms times
end Ogee
