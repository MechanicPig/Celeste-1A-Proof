import Arch

namespace Relay

-- Speed in tenths for the delayed east refund; the payroll covers a larger
-- choice of non-right durations than the game requires.
def unclaimed : Nat → Nat
  | 0 => 0
  | n+1 => unclaimed n + (1300-108*(n+1))

def invoice (n g : Nat) : Nat :=
  unclaimed n + max 900 (1300-108*n) + 1300*g

theorem refunds : ∀ n : Fin 12, ∀ g : Fin 4,
    n.val+g.val ≤ 11 → invoice n.val g.val ≤ 11312 := by decide +kernel

structure Refund where
  n : Nat
  g : Nat
  x : Nat
  y : Nat
  origin : x ≤ 278
  destination : 298 ≤ y
  remaining : g ≤ 3
  clock : n+g ≤ 11
  -- Free displacement, allowing one pixel for residues and 2/600 error.
  movement : 600*y ≤ 600*x + 602 + invoice n g

theorem noRefund (z : Refund) : False := by
  have n := z.clock
  have g := z.remaining
  have bound : invoice z.n z.g ≤ 11312 :=
    refunds ⟨z.n, by omega⟩ ⟨z.g, by omega⟩ n
  have a := z.origin
  have b := z.destination
  have c := z.movement
  omega

-- Positive speed in thousandths. The first of four free moves may still
-- get a refund before its friction. Later refunds are a separate case.
def Coast (u : Nat) : Prop :=
  ∃ p q r s : Nat, p ≤ 126000 ∧ q+4300 ≤ max p 130000 ∧
    r+4300 ≤ q ∧ s+4300 ≤ r ∧ u+4300 ≤ s

theorem coast {u} (h : Coast u) : u ≤ 112800 := by
  obtain ⟨p,q,r,s,a,b,c,d,e⟩ := h
  omega

inductive Origin (v mid : Nat) : Prop where
  | paid (z : Refund)
  | plain (b : mid ≤ max 90000 v+36000) (c : 113000 < v → Coast v)

-- In addition to the broad derivation from Arch, reaching x=298 fast
-- enough requires a legal history at the western wall or a four-step run.
structure Fast (w : Nat) extends Arch.High w where
  boost : max 130000 before < mid →
     298 ≤ x ∧ 1000*f ≤ 6000+(105-t)*1751 ∧ Origin before mid

theorem narrow {w} (z : Fast w) : w ≤ 185000 := by
  apply Classical.byContradiction
  intro h
  have hit := z.hit
  have free := z.fits
  have time := z.dates
  have height := z.shaft
  have row := z.band
  have low : z.x ≤ 298 := by omega
  have speed : z.before ≤ 130000 := by
    by_cases over : 130000 < z.before
    · have debt := row low over
      omega
    omega
  obtain ⟨_,_,price⟩ := z.boost (by omega)
  cases price with
  | paid r => exact noRefund r
  | plain b c =>
    have slow := coast (c (by omega))
    omega

-- A second late movement at d=106. It may follow an earlier admission
-- at e=105. Either set of witnesses has the common affine bound.
structure Next (w : Nat) where
  t : Nat
  x : Nat
  f : Nat
  before : Nat
  mid : Nat
  dates : 101 ≤ t ∧ t ≤ 104
  hit : w ≤ max 130000 mid + 36000
  step : mid ≤ max 130000 before + 36000
  fits : mid + 60000*x ≤ 60000*301 + 100
  speed : x ≤ 298 → before ≤ 149000
  band : x ≤ 298 → 130000 < before → 218 ≤ 2*t+f
  two : 166000 < mid → before ≤ 149000 → 1000*f ≤ 6000+(106-t)*1751

theorem second {w} (z : Next w) : w ≤ 202000 := by
  apply Classical.byContradiction
  intro h
  have hit := z.hit
  have free := z.fits
  have time := z.dates
  have step := z.step
  have low : z.x ≤ 298 := by omega
  have speed := z.speed low
  have row := z.band low (by omega)
  have rise := z.two (by omega) speed
  omega

theorem landing {w s} (price : w ≤ 185000) (z : Arch.Landing w s) : s ≤ 221000 := by
  have a := z.u1free
  have b := z.u2free
  have c := z.u3free
  have d := z.accounts
  unfold Arch.add at d
  omega

inductive Short (d : Nat) : Prop where
  | up (checked : 94 < d)
  | east {w s} (write : 185000 < w → Nonempty (Fast w))
      (entry : Arch.Landing w s) (checked : w ≤ 185000 → s ≤ 221000 → 94 < d)

theorem short {d} (z : Short d) : 94 < d := by
  cases z with
  | up a => exact a
  | @east w s write entry checked =>
    have h : w ≤ 185000 := by
      by_cases p : 185000 < w
      · obtain ⟨i⟩ := write p
        exact narrow i
      omega
    exact checked h (landing h entry)

inductive Later (d : Nat) : Prop where
  | up (checked : 93 < d)
  | east {w s} (write : 202000 < w → Nonempty (Next w))
      (entry : Arch.Landing w s) (checked : w ≤ 202000 → s ≤ 238000 → 93 < d)

theorem later {d} (z : Later d) : 93 < d := by
  cases z with
  | up a => exact a
  | @east w s write entry checked =>
    have h : w ≤ 202000 := by
      by_cases p : 202000 < w
      · obtain ⟨i⟩ := write p
        exact second i
      omega
    exact checked h (Arch.inlet h entry)

-- The branch at cost 149 has no reset and no return. A first admission
-- on 109 and an earlier one must be priced separately.
structure Long (e d c : Nat) where
  w : Nat
  base : e ≤ 108 → d ≤ 109 → w ≤ 215834
  final : e=109 → d=109 → w ≤ 240000
  check : w ≤ 240000 → 90 < c

theorem long {e d c : Nat} (a : e ≤ d) (b : d ≤ 109) (h : Long e d c) : 90 < c := by
  apply h.check
  by_cases p : e ≤ 108
  · have := h.base p b
    omega
  exact h.final (by omega) (by omega)

structure Start (a : Nat) (m : Bool) : Prop where
  earlier : Skew.Start a m
  full : a ≤ 123 → m=false

inductive Second (m : Bool) : Nat → Nat → Nat → Prop where
  | direct {e d b} (lip : 102 < e) (noMark : m=false → 104 < e)
      (order : e ≤ d) (paid : d+40 ≤ b) : Second m e d b
  | reset {b} (paid : 28-2+84+40 ≤ b) : Second m 0 0 b
  | revisit {b} (paid : 3*37+8+33-2 ≤ b) : Second m 0 0 b

inductive Third (m : Bool) (e d b : Nat) : Nat → Prop where
  | direct {n c} (broad : 89 < n) (usual : b ≤ 148 → 92 < n)
      (first : m=false → e=105 → d=105 → Short n)
      (next : m=false → 105 ≤ e → e ≤ 106 → d=106 → Later n)
      (last : m=false → 105 ≤ e → d ≤ 109 → Nonempty (Long e d n))
      (paid : n+40 ≤ c) : Third m e d b c
  | reset {c} (paid : 28-2+72+40 ≤ c) : Third m e d b c
  | revisit {c} (paid : 3*37+39-2 ≤ c) : Third m e d b c

theorem prefix3 {m e d a b} (x : Start a m) (y : Second m e d b) : 265 ≤ a+b := by
  have base := (Skew.start x.earlier).1
  cases y with
  | direct lip noMark order paid =>
    by_cases small : a ≤ 123
    · have := noMark (x.full small)
      omega
    omega
  | reset paid | revisit paid => omega

theorem first4 {m e d a b c} (x : Start a m) (y : Second m e d b)
    (z : Third m e d b c) : 400 ≤ a+b+c := by
  have start := (Skew.start x.earlier).1
  have ab := prefix3 x y
  cases z with
  | direct broad usual first next last paid =>
    cases y with
    | direct lip noMark order fee =>
      by_cases light : a+b ≤ 266
      · have clear := x.full (by omega)
        have clock := noMark clear
        by_cases cheap : d=105
        · have h := short (first clear (by omega) cheap)
          omega
        have h := later (next clear clock (by omega) (by omega))
        omega
      by_cases under : b ≤ 148
      · have h := usual under
        omega
      by_cases endCase : a+b ≤ 269
      · have clear := x.full (by omega)
        have clock := noMark clear
        obtain ⟨p⟩ := last clear clock (by omega)
        have h := long order (by omega) p
        omega
      omega
    | reset fee | revisit fee => omega
  | reset paid | revisit paid => omega

def Prefix (room : Nat → Prop) (p : Nat) : Prop :=
  ∃ (a b c d e h i j : Nat) (m : Bool), Start a m ∧ Second m e d b ∧ Third m e d b c ∧
    room h ∧ (i,j) ∈ Chapter.bought ∧ a+b+c+h+i+j ≤ p

theorem firstK {room : Nat → Prop} {price p : Nat}
    (floor : ∀ {e}, room e → price ≤ e) (h : Prefix room p) : 719 + price ≤ p := by
  obtain ⟨a,b,c,d,e,h,i,j,m,x,y,z,edge,pair,spent⟩ := h
  have four := first4 x y z
  have bound := floor edge
  have rates := Chapter.early (p:=627+i+j) ⟨i,j,pair,Nat.le_refl _⟩
  omega

def Bill (room : Nat → Prop) (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m v b, Prefix room p ∧ Chapter.Journey v m ∧ (v=56 ∨ v=86) ∧ Pier.Suffix f b ∧ p+m+b ≤ t

theorem total {f : Chapter.First} {room : Nat → Prop} {price t : Nat}
    (floor : ∀ {e}, room e → price ≤ e) (h : Bill room f t) :
    1494 + price + Pier.rate f ≤ t := by
  obtain ⟨p,m,v,b,start0,journey,finish,tail,spent⟩ := h
  have x := firstK floor start0
  have y := Chapter.through journey finish
  have z := Pier.tail tail
  omega

theorem secondary {f : Chapter.First} {t : Nat} (h : Bill (fun e => 235 ≤ e) f t) :
    2679 ≤ t := by
  have r := total (price:=235) (fun x => x) h
  cases f <;> simp [Pier.rate] at * <;> omega

theorem viaWest {t : Nat} (h : Bill Sill.Passage .west t) : 2735 ≤ t := total Sill.handoff h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Sill.Passage f t)
    {t : Nat} (w : feasible t) : 2680 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total Sill.handoff h
    cases f <;> simp [Pier.rate] at q <;> omega
  omega

theorem times : 2680*17=45560 ∧ 2735*17=46495 ∧ 2887-2680=207 := by decide

#print axioms refunds
#print axioms noRefund
#print axioms coast
#print axioms narrow
#print axioms second
#print axioms landing
#print axioms short
#print axioms later
#print axioms long
#print axioms prefix3
#print axioms first4
#print axioms firstK
#print axioms total
#print axioms secondary
#print axioms viaWest
#print axioms chapter
#print axioms times
end Relay
