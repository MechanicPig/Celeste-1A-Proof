import Relay

namespace Fret

-- Prices below are necessary, not realizable totals. Geometry and phase
-- covers have to be discharged on a common history (see book/fret.md).
theorem lastH {s a u : Nat} (late : 77 ≤ s) (deadline : a ≤ 86) (order : s ≤ a)
    (rise : u ≤ 2826+1+(a-s+1)*5+29) : u < 2911 := by omega

theorem descent {n : Nat} (drop : 34000 ≤ 1000+n*4001) : 9 ≤ n := by omega

-- A retained strong jump cannot still be claimable after the crossing
-- down if another dash (f) intervened before the last recharge (h).
theorem previous {s h f j : Nat} (renew : f+6 ≤ h) (launched : j < f)
    (drop : 9 ≤ s+1-h) : j+15 ≤ s := by omega

theorem noDive {n : Nat} (held : n ≤ 15) (motion : 34000 ≤ 1000+n*1334) :
    False := by omega

-- Entry clock from k to gamma, then the fare from that same gamma.
def cold : List (Nat × Nat) :=
  [(29,64),(20,73),(21,72),(24,69),
   (29,65),(28,65),(27,67),(26,67),(25,68),(24,69),(23,70),(22,71),(21,73),(21,73)]

theorem columns {x y : Nat} (h : (x,y) ∈ cold) : 93 ≤ x+y := by
  have all : (cold.all fun p => decide (93 ≤ p.1+p.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all (x,y) h)

-- Last low before the upper section, or a prior high excursion. Weaken
-- each summand, not the number of required payments.
def lower : List (Nat × Nat) :=
  [(49,36),(46,39),(45,40),(50,36),
   (24+4+12+17,30),(24+4+16+24,21),(43+4+7+1,30)]

theorem returns {x y : Nat} (h : (x,y) ∈ lower) : 85 ≤ x+y := by
  have all : (lower.all fun p => decide (85 ≤ p.1+p.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all (x,y) h)

inductive Refute (r k a : Nat) (rider : Bool) : Prop where
  | fixed {x y b g : Nat} (clock : k ≤ b) (record : (x,y) ∈ cold)
      (gate : b+x ≤ g) (bill : g+y ≤ r)
  | previousHigh {h j z n : Nat} (apex : k+44 ≤ h)
      (fall : 34000 ≤ 1000+n*4001) (low : h+n ≤ j)
      (last : j < z) (bill : z+39 ≤ r)
  | motor (supply : rider=true) (fee : a+10+75 ≤ r)
  | excursion {x y z : Nat} (supply : rider=true) (receipt : (x,y) ∈ lower)
      (gate : a+x ≤ z) (bill : z+y ≤ r)

theorem window {r k a : Nat} {rider : Bool} (c : Refute r k a rider)
    (one : r ≤ k+92) (two : rider=true → r ≤ a+84) : False := by
  cases c with
  | fixed clock record gate bill =>
    have := columns record
    omega
  | previousHigh apex fall low last bill =>
    have := descent fall
    omega
  | motor supply fee =>
    have := two supply
    omega
  | excursion supply receipt gate bill =>
    have := two supply
    have := returns receipt
    omega

structure Visit where
  l : Nat
  r : Nat
  k : Nat
  a : Nat
  rider : Bool
  door : 120 ≤ l
  throat : 135 ≤ l+k
  motor : rider=true → 143 ≤ l+a
  -- No claim about the suffix from outside this joint window.
  cover : r ≤ 107 → r ≤ k+92 → (rider=true → r ≤ a+84) → Refute r k a rider

theorem joint (z : Visit) : 228 ≤ z.l+z.r := by
  have := z.door
  have := z.throat
  have pulse := z.motor
  by_cases small : z.l+z.r ≤ 227
  · have a : z.r ≤ z.k+92 := by omega
    have b : z.rider=true → z.r ≤ z.a+84 := by
      intro p
      have := pulse p
      omega
    exact (window (z.cover (by omega) a b) a b).elim
  omega

inductive Pair (b : Nat) : Prop where
  | direct (z : Visit) (paid : z.l+z.r+2*40 ≤ b)
  | reset (paid : 120+26+105+80 ≤ b)
  | longer (paid : 337 ≤ b)

theorem chamber {b : Nat} (h : Pair b) : 308 ≤ b := by
  cases h with
  | direct z paid =>
    have := joint z
    omega
  | reset paid | longer paid => omega

-- Keep all seven histories, in the same order as the frozen price graph.
-- The Z-before-B and later-Z terms do not all pay the new amount.
def split (o z : Nat) : List Nat :=
  let after := 308+47
  let reroute := min (Chapter.waitCost+3*37) (min (37+2*37+7*37+18) (37+after))
  let late := 179+2*37+min (Chapter.waitCost+7*37) (Chapter.afterZ+71+2*37+47)
  [o+179+after, o+3*37+Chapter.afterZ+reroute, o+late,
   z+179+after, z+37+Chapter.afterZ+reroute, z+late,
   z+Chapter.waitCost+225+18]

def east := split Chapter.eastPrice (Chapter.priorZ .east)
def west := split (121+174) (min 135 (121+185) + Chapter.afterZ)
theorem receipts : east = [953,1131,1077,1135,1239,1259,1122] ∧
    west.map (fun w => 179+w) = [1008,1186,1132,1061,1165,1185,1048] := by decide

-- Only the two arms without a later Z visit invoke the paired history.
-- The other five can use the original detour floor 388.
def others (o z : Nat) : List Nat :=
  let late := 179+2*37+min (Chapter.waitCost+7*37) (Chapter.afterZ+71+2*37+47)
  [o+3*37+Chapter.afterZ+388, o+late, z+37+Chapter.afterZ+388, z+late,
   z+Chapter.waitCost+225+18]

inductive Delivery (o z b : Nat) : Prop where
  | actual {p n} (prior : p=o ∨ p=z) (pair : Pair n)
      (paid : p+179+n+47 ≤ b)
  | other {v} (path : v ∈ others o z) (paid : v ≤ b)

theorem invoice {o z b} (h : Delivery o z b) : ∃ x ∈ split o z, x ≤ b := by
  cases h with
  | @actual p n prior pair paid =>
    have q := chamber pair
    refine ⟨p+179+(308+47), ?_, by omega⟩
    rcases prior with rfl | rfl <;> simp [split]
  | @other v path paid =>
    refine ⟨v, ?_, paid⟩
    have cost : min (Chapter.waitCost+3*37) (min (37+2*37+7*37+18) (37+(308+47))) = 388 := by decide
    simp only [others, List.mem_cons, List.not_mem_nil, or_false] at path
    simp only [split, cost, List.mem_cons, List.not_mem_nil, or_false]
    omega

inductive Tail : Chapter.First → Nat → Prop where
  | ordinary {b : Nat} (supply : Delivery Chapter.eastPrice (Chapter.priorZ .east) b) : Tail .east b
  | viaWest {b g r : Nat} (entry : West.Gate g)
      (supply : Delivery (121+174) (min 135 (121+185) + Chapter.afterZ) r)
      (paid : g+r ≤ b) : Tail .west b

def rate : Chapter.First → Nat
  | .east => 953
  | .west => 1008

theorem suffix {f b} (s : Tail f b) : rate f ≤ b := by
  cases s with
  | ordinary supply =>
    obtain ⟨x,hx,le⟩ := invoice supply
    have all : (east.all fun v => decide (rate .east ≤ v)) = true := by decide
    exact Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp all _ hx)) le
  | viaWest entry supply paid =>
    have a := West.first entry
    obtain ⟨x,hx,le⟩ := invoice supply
    have all : (west.all fun v => decide (829 ≤ v)) = true := by decide
    have r := of_decide_eq_true (List.all_eq_true.mp all _ hx)
    change 1008 ≤ _
    omega

def Bill (room : Nat → Prop) (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m v b, Relay.Prefix room p ∧ Chapter.Journey v m ∧ (v=56 ∨ v=86) ∧ Tail f b ∧ p+m+b ≤ t

theorem total {f : Chapter.First} {room : Nat → Prop} {price t : Nat}
    (floor : ∀ {e}, room e → price ≤ e) (h : Bill room f t) :
    1494 + price + rate f ≤ t := by
  obtain ⟨p,m,v,b,start,journey,finish,tail,spent⟩ := h
  have x := Relay.firstK floor start
  have y := Chapter.through journey finish
  have z := suffix tail
  omega

theorem secondary {f : Chapter.First} {t : Nat} (h : Bill (fun e => 235 ≤ e) f t) :
    2682 ≤ t := by
  have r := total (price:=235) (fun x => x) h
  cases f <;> simp [rate] at * <;> omega

theorem viaWest {t : Nat} (h : Bill Sill.Passage .west t) : 2738 ≤ t := total Sill.handoff h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Sill.Passage f t)
    {t : Nat} (w : feasible t) : 2683 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total Sill.handoff h
    cases f <;> simp [rate] at q <;> omega
  omega

theorem times : 2683*17=45611 ∧ 2738*17=46546 ∧ 2887-2683=204 := by decide

#print axioms lastH
#print axioms descent
#print axioms previous
#print axioms noDive
#print axioms columns
#print axioms returns
#print axioms window
#print axioms joint
#print axioms chamber
#print axioms receipts
#print axioms invoice
#print axioms suffix
#print axioms total
#print axioms secondary
#print axioms viaWest
#print axioms chapter
#print axioms times
end Fret
