import Chime

namespace Shoal

-- The suffix is read on a clock that is earlier by t-τ. An invoice
-- inside the accepted pass (including its very first observation) is
-- a necessary condition for this same route.
theorem invoice {q h τ t n : Nat} {xs : List Nat}
    (pages : Span.Pages (τ+n-71) h xs)
    (due : τ+n-71 ≤ h) (first : 71 ≤ τ) (pre : τ ≤ t) (item : q ∈ xs) :
    71+q+(t-τ) ≤ t+n := by
  have := Span.valid pages due q item
  omega

theorem exactDate {d b r q bound t n : Nat} (calendar : b+d ≤ t)
    (clock : t = r+d) (same : 71+q+(t-(b+d)) ≤ t+n)
    (limit : t+n ≤ bound) (last : bound ≤ 71+q) :
    r = b ∧ t+n = bound := by omega

-- The lifetime is renewed after decrement. Use only ten coast reads;
-- even at the following refund check the clock is still positive.
-- Unit: 10^-9 s. A decrement including error is at most 16666800.
theorem lease {i : Nat} (active : i ≤ 10) :
    16000000 < 199999990 - i*16666800 ∧
    (i+1)*16666800 < 199999990 := by omega

-- Bit 20 denotes a compulsory payment at the *following* bank, not a
-- substitution for the current H displacement.
inductive Hold where
  | off
  | due
  | coast (k : Nat)
deriving DecidableEq

def retained : Hold → Nat
  | .off => 0
  | .due => 20
  | .coast k => k+1

theorem separate {a b : Hold}
    (x : ∀ k, a = .coast k → k < 10)
    (y : ∀ k, b = .coast k → k < 10)
    (meet : retained a = retained b) : a = b := by
  cases a <;> cases b <;> simp [retained] at * <;> omega

-- All ranges in this file are inclusive.
def zones : List (Nat × Nat × Nat × Nat) :=
  [(25,39,66,5979),(40,47,51,5804),(48,50,43,5804),
   (51,56,40,5761),(57,81,34,4750)]

theorem calendar {r t : Nat} (day : 25 ≤ r) (close : r ≤ 81) (due : t ≤ 91) :
    ∃ a b d v, (a,b,d,v) ∈ zones ∧ a ≤ r ∧ r ≤ b ∧ t-r ≤ d := by
  by_cases y : r ≤ 39
  · exact ⟨25,39,66,5979,by simp [zones],by omega⟩
  by_cases e : r ≤ 47
  · exact ⟨40,47,51,5804,by simp [zones],by omega⟩
  by_cases z : r ≤ 50
  · exact ⟨48,50,43,5804,by simp [zones],by omega⟩
  by_cases g : r ≤ 56
  · exact ⟨51,56,40,5761,by simp [zones],by omega⟩
  exact ⟨57,81,34,4750,by simp [zones],by omega⟩

theorem lateSeat {r t : Nat} (after : 81 < r) (due : t ≤ 91) :
    t < r+10 := by omega

theorem rounding {a b d z v m : Nat}
    (sale : (a,b,d,z) ∈ zones ∨ z ≤ 5075)
    (upper : v ≤ z) (cut : m ≤ v+3) : m ≤ 6000 := by
  rcases sale with h|h
  · simp [zones] at h
    omega
  omega

-- First physical influence. The controller associated with a larger
-- remaining budget is allowed to keep earlier, slower passengers.
inductive Water (u : Nat) : Prop where
  | late (below : u < 23)
  | short (atMost : u ≤ 35) (check : Span.NoAlarm 35 u)
  | full (atMost : u ≤ 36) (check : Span.NoAlarm 36 u)

theorem dry {u : Nat} (r : Water u) : u ≤ 22 := by
  cases r with
  | late _ => omega
  | short _ q => have := Span.direct q; omega
  | full _ q => have := Span.direct q; omega

theorem finalMotion {u n : Nat} (r : Water u) (wait : n+11 ≤ u) :
    n ≤ 11 := by have := dry r; omega

-- As a result of the extended horizon we need the relative (not
-- absolute) time to the earliest possible newly removed platform.
theorem chip {first touch wait cut : Nat} (firstMove : 11 ≤ first)
    (changed : first ≤ touch) (delay : 11 ≤ wait)
    (second : touch+wait ≤ cut) : 22 ≤ cut ∧ first < cut := by omega

-- Cover of an early handoff, with a price for its delivery and a
-- (possibly different) charge for each later observation.
def Posted (t n : Nat) : Prop :=
  ∃ τ q xs, 71 ≤ τ ∧ τ ≤ t ∧ Span.Pages (τ+n-71) 60 xs ∧ q ∈ xs ∧
      (q ≤ 58 → τ+n-71 ≤ 58 → Span.Seen 58 xs → False)

theorem notice {t n : Nat} (h : Posted t n) : 130 ≤ t+n := by
  obtain ⟨τ,q,xs,w,e,p,r,f⟩ := h
  by_cases small : t+n ≤ 129
  · have d : τ+n-71 ≤ 58 := by omega
    have a := invoice p (by omega) w e r
    have seen := Span.valid p (by omega)
    exact False.elim (f (by omega) d (fun v mem => Nat.le_trans (seen v mem) d))
  omega

theorem late {t k n : Nat} (left : 87 ≤ t) (hi : t ≤ 91)
    (first : 43 ≤ k) (low : k+12 ≤ t)
    (cold : 12 ≤ t-k → t-k ≤ 48 → n ≤ 46 → False) :
    134 ≤ t+n := by
  by_cases h : n ≤ 46
  · exact False.elim (cold (by omega) (by omega) h)
  omega

inductive Plain (t n : Nat) : Prop where
  | older (proof : Posted t n)
  | band {k} (left : 87 ≤ t) (hi : t ≤ 91) (first : 43 ≤ k) (low : k+12 ≤ t)
      (cold : 12 ≤ t-k → t-k ≤ 48 → n ≤ 46 → False)
  | wide (left : 92 ≤ t) (last : 42 ≤ n)
  | free (left : 100 ≤ t) (last : 36 ≤ n)

theorem plain {t n : Nat} (h : Plain t n) : 130 ≤ t+n := by
  cases h with
  | older p => exact notice p
  | band a b c d e => exact Nat.le_trans (by decide) (late a b c d e)
  | wide _ _ => omega
  | free _ _ => omega

def detours := [4*37+(12-2)+(20+12-2)+26,232,228,255,232]
def resets := [69+26+40,69+14+26+25,92+26+25,100+26+8]

theorem side {fee : Nat} (other : fee ∈ detours ∨ ∃ v ∈ resets, fee = 80+v) :
    214 ≤ fee := by
  rcases other with h | ⟨v,h,rfl⟩
  · change fee ∈ ([214,232,228,255,232] : List Nat) at h
    simp at h
    omega
  change v ∈ ([135,134,143,134] : List Nat) at h
  simp at h
  omega

inductive Gate (g : Nat) : Prop where
  | main {t n} (h : Plain t n) (spent : t+n+80 ≤ g)
  | other {fee} (h : fee ∈ detours ∨ ∃ v ∈ resets, fee = 80+v) (spent : fee ≤ g)

theorem gate {g : Nat} (h : Gate g) : 210 ≤ g := by
  cases h with
  | main hit _ => have := plain hit; omega
  | other hit _ => have := side hit; omega

-- Isolate the changed early-east gate. The western crossing, the
-- route to Z, and the old joint payment at 12/12a remain separate.
def East (j : Nat) := 209+j+min (172+40) 219

theorem simple {g z : Nat} (a : Gate g) (b : Span.Crossing 172 z) :
    East 1 ≤ g+z := by
  have := gate a
  have := Span.cross b
  unfold East
  omega

inductive Tail (j : Nat) : Chapter.First → Nat → Prop where
  | direct {a n g b} (toA : East j ≤ g)
      (atA : Vault.Body 2 a) (pair : Fret.Pair n)
      (pay : g+a+40+n+47 ≤ b) : Tail j .east b
  | viaZ {n b} (pair : Fret.Pair n)
      (pay : Chapter.priorZ .east+179+n+47 ≤ b) : Tail j .east b
  | other {v b} (kind : v ∈ Fret.others (East j) (Chapter.priorZ .east))
      (pay : v ≤ b) : Tail j .east b
  | oldWest {b} (w : Fret.Tail .west b) : Tail j .west b

def rate (j : Nat) : Chapter.First → Nat
  | .east => 957+j
  | .west => 1008

def bills (j : Nat) := [957+j,1133+j,1079+j,1135,1239,1259,1122]

theorem receipt {j b} (h : Tail j .east b) : ∃ r ∈ bills j, r ≤ b := by
  cases h with
  | direct ag atA pair pay =>
    have := Vault.body (by decide) atA
    have _hn := Fret.chamber pair
    unfold East at ag
    exact ⟨957+j,List.mem_cons_self,by omega⟩
  | viaZ pair pay =>
    have := Fret.chamber pair
    have p : Chapter.priorZ .east = 601 := by rfl
    rw [p] at pay
    exact ⟨1135, by simp [bills], by omega⟩
  | @other v b kind pay =>
    have eq : Fret.others (East j) (Chapter.priorZ .east) =
        [1133+j,1079+j,1239,1259,1122] := by
      simp only [Fret.others, East, Chapter.priorZ, Chapter.afterZ, Chapter.waitCost,
                 List.cons.injEq, and_true]
      omega
    rw [eq] at kind
    refine ⟨v,?_,pay⟩
    simp only [bills,List.mem_cons,List.not_mem_nil,or_false] at kind ⊢
    omega

theorem price {j f b} (cap : j ≤ 5) (h : Tail j f b) : rate j f ≤ b := by
  cases f with
  | east =>
    obtain ⟨r,m,p⟩ := receipt h
    simp only [bills,List.mem_cons,List.not_mem_nil,or_false] at m
    simp only [rate]
    omega
  | west =>
    cases h with
    | oldWest w => exact Fret.suffix w

def Bill (start : Nat → Prop) (j : Nat) (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m b, Weir.Prefix start p ∧ Ford.Bill (Chime.Main Chime.Passage) m ∧
    Tail j f b ∧ p+m+b ≤ t

theorem total {f : Chapter.First} {start : Nat → Prop} {d j t : Nat} (cap : j ≤ 5)
    (floor : ∀ {e}, start e → d ≤ e) (h : Bill start j f t) :
    1497+d+rate j f ≤ t := by
  obtain ⟨p,m,b,r,z,q,h⟩ := h
  have a := Weir.firstK floor r
  have c := Chime.middle z
  have e := price cap q
  omega

theorem secondary {t : Nat} {f : Chapter.First}
    (h : Bill (fun e => 235 ≤ e) 1 f t) : 2690 ≤ t := by
  have r := total (d:=235) (by decide) (fun x => x) h
  cases f <;> simp [rate] at r <;> omega

theorem viaWest {t : Nat} (h : Bill Sill.Passage 1 .west t) : 2741 ≤ t :=
  total (by decide) Sill.handoff h

theorem chapter (feasible : Nat → Prop) {j : Nat} (cap : j ≤ 5)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Sill.Passage j f t)
    {t : Nat} (w : feasible t) : 2690+j ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total cap Sill.handoff h
    cases f <;> simp [rate] at q <;> omega
  omega

theorem current (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Sill.Passage 1 f t)
    {t : Nat} (w : feasible t) : 2691 ≤ t :=
  chapter feasible (by decide) covers w

theorem times : 2691*17=45747 ∧ 2741*17=46597 ∧ 2887-2691=196 ∧
    196*17=3332 := by decide

#print axioms invoice
#print axioms exactDate
#print axioms lease
#print axioms separate
#print axioms calendar
#print axioms lateSeat
#print axioms rounding
#print axioms dry
#print axioms finalMotion
#print axioms chip
#print axioms notice
#print axioms late
#print axioms plain
#print axioms side
#print axioms gate
#print axioms simple
#print axioms receipt
#print axioms price
#print axioms total
#print axioms secondary
#print axioms viaWest
#print axioms chapter
#print axioms current
#print axioms times
end Shoal
