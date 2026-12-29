import Sill

namespace Arch

-- Positive parts of velocities, rounded up in thousandths.
-- If the last surviving rightward deposit is too big, take
-- P_t immediately before the two moves ending at its write.
structure High (w : Nat) where
  t : Nat
  x : Nat
  f : Nat
  before : Nat
  mid : Nat
  dates : 100 ≤ t ∧ t ≤ 103
  -- Consecutive free move and new write; prior neutral resets pay at most 130.
  hit : w ≤ max 130000 mid + 36000
  step : mid ≤ max 130000 before + 36000
  -- A complete large free move from x ending no farther than 300.
  fits : mid + 60000*x ≤ 60000*301 + 100
  -- Projection checked on ALL permitted sources, not a fastest representative.
  band : x ≤ 298 → 130000 < before → 218 ≤ 2*t+f
  -- Any existing high lease can pay the first of these moves.
  -- The impulse on the second replaces that lease.
  shaft : 1000*f ≤ 6000+2670+(104-t)*1751

theorem limit {w : Nat} (trace : 202000 < w → Nonempty (High w)) : w ≤ 202000 := by
  by_cases pay : 202000 < w
  · obtain ⟨z⟩ := trace pay
    have time := z.dates
    have one := z.hit
    have two := z.step
    have fits := z.fits
    have low := z.band (by omega) (by omega)
    have high := z.shaft
    omega
  omega

-- Each newly created amount is either small or receives one bounded boost.
-- A larger live old amount cannot both be restored and gain the boost.
def add (speed : Nat) := max speed 130000 + 36000

structure Landing (w endRate : Nat) where
  u1 : Nat
  u2 : Nat
  u3 : Nat
  u1free : u1 ≤ max 180167 w
  u2free : u2 ≤ 180167
  u3free : u3 ≤ 180167
  -- Maximum of the current positive velocity and all unspent positive amounts
  -- on the fourth read. The negative side is not priced here.
  accounts : endRate ≤ max (max (add w) (add u1)) (max (add u2) (add u3))

theorem inlet {w v : Nat} (cap : w ≤ 202000) (z : Landing w v) : v ≤ 238000 := by
  have x := z.u1free
  have y := z.u2free
  have t := z.u3free
  have z1 := z.accounts
  unfold add at z1
  omega

-- Alternative transfer on the upper-attack branch. No cap there.
inductive Cheap (d : Nat) : Prop where
  | up (proofA : 93 < d)
  | other {w v} (write : 202000 < w → Nonempty (High w))
      (entry : Landing w v) (proofW : w ≤ 202000 → v ≤ 238000 → 93 < d)

theorem receipt {d} (row : Cheap d) : 93 < d := by
  cases row with
  | up price => exact price
  | other write entry rule =>
    have w := limit write
    exact rule w (inlet w entry)

theorem only {a b : Nat} {m : Bool} (one : Skew.Start a m) (two : Skew.Second m b)
    (cheap : a+b=265) : a=120 ∧ b=145 ∧ m=false := by
  obtain ⟨base,mark⟩ := Skew.start one
  cases two with
  | @direct e d _ lip ray elapsed paid =>
    have clear := mark (by omega)
    have edge := ray clear
    exact ⟨by omega,by omega,clear⟩
  | reset paid | revisit paid => omega

theorem actual {e d : Nat} (ray : 104 < e) (elapsed : e ≤ d)
    (paid : d+40 ≤ 145) : e=105 ∧ d=105 := by omega

inductive Third (a b : Nat) (m : Bool) : Nat → Prop where
  | direct {d c : Nat} (wide : 89 < d) (narrow : b ≤ 148 → 92 < d)
      (earliest : a=120 → b=145 → m=false → Cheap d)
      (paid : d+40 ≤ c) : Third a b m c
  | reset {c : Nat} (paid : 28-2+72+40 ≤ c) : Third a b m c
  | revisit {c : Nat} (paid : 3*37+39-2 ≤ c) : Third a b m c

theorem first4 {a b c : Nat} {m : Bool} (one : Skew.Start a m) (two : Skew.Second m b)
    (three : Third a b m c) : 399 ≤ a+b+c := by
  have left := (Skew.start one).1
  have ab := Skew.first3 one two
  cases three with
  | direct wide narrow earliest paid =>
    by_cases small : a+b=265
    · obtain ⟨x,y,z⟩ := only one two small
      have edge := receipt (earliest x y z)
      omega
    by_cases pass : b ≤ 148
    · have late := narrow pass
      omega
    omega
  | reset paid | revisit paid => omega

def Prefix (room : Nat → Prop) (p : Nat) : Prop :=
  ∃ (a b c e f g : Nat) (m : Bool), Skew.Start a m ∧ Skew.Second m b ∧ Third a b m c ∧
    room e ∧ (f,g) ∈ Chapter.bought ∧ a+b+c+e+f+g ≤ p

theorem through5 {a b c e : Nat} {m : Bool}
    (x : Skew.Start a m) (y : Skew.Second m b) (z : Third a b m c) (n : Sill.Passage e) :
    635 ≤ a+b+c+e := by
  have cost := first4 x y z
  have later := Sill.handoff n
  omega

theorem firstK {room : Nat → Prop} {price p : Nat}
    (floor : ∀ {e}, room e → price ≤ e) (h : Prefix room p) : 718 + price ≤ p := by
  obtain ⟨a,b,c,e,f,g,m,x,y,z,edge,pair,spent⟩ := h
  have four := first4 x y z
  have bound := floor edge
  have rates := Chapter.early (p:=627+f+g) ⟨f,g,pair,Nat.le_refl _⟩
  omega

def Bill (room : Nat → Prop) (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m v b, Prefix room p ∧ Chapter.Journey v m ∧ (v=56 ∨ v=86) ∧ Pier.Suffix f b ∧ p+m+b ≤ t

theorem total {f : Chapter.First} {room : Nat → Prop} {price t : Nat}
    (floor : ∀ {e}, room e → price ≤ e) (h : Bill room f t) :
    1493 + price + Pier.rate f ≤ t := by
  obtain ⟨p,m,v,b,start0,journey,finish,tail,spent⟩ := h
  have x := firstK floor start0
  have y := Chapter.through journey finish
  have z := Pier.tail tail
  omega

theorem secondary {f : Chapter.First} {t : Nat} (h : Bill (fun e => 235 ≤ e) f t) :
    2678 ≤ t := by
  have r := total (price:=235) (fun x => x) h
  cases f <;> simp [Pier.rate] at * <;> omega

theorem viaWest {t : Nat} (h : Bill Sill.Passage .west t) : 2734 ≤ t := total Sill.handoff h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Sill.Passage f t)
    {t : Nat} (w : feasible t) : 2679 ≤ t := by
  by_cases short : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w short
    have q := total Sill.handoff h
    cases f <;> simp [Pier.rate] at q <;> omega
  omega

theorem times : 2679*17=45543 ∧ 2734*17=46478 ∧ 2887-2679=208 := by decide

#print axioms limit
#print axioms inlet
#print axioms receipt
#print axioms only
#print axioms actual
#print axioms first4
#print axioms through5
#print axioms firstK
#print axioms total
#print axioms secondary
#print axioms viaWest
#print axioms chapter
#print axioms times
end Arch
