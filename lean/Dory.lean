import Shoal

namespace Dory

-- code = 0 for normal, 4 for an upward diagonal. f is the foot
-- measured downwards from the top of room 9; x' is AFTER the camera.
structure Window where
  code : Nat
  speed : Nat
  left : Nat
  right : Nat
  top : Nat
  base : Nat
  young : Nat
  old : Nat
deriving DecidableEq

def mark (x : Nat) := max 36 (x-304)
def preL (x' : Nat) := if x' = 36 then 333 else x'+304
def preR (x' : Nat) := x'+304

theorem preimage {x x' : Nat} (door : 333 ≤ x) (camera : x' = mark x) :
    preL x' ≤ x ∧ x ≤ preR x' := by
  unfold mark at camera
  unfold preL preR
  split <;> omega

-- A row quotes a negative upper bound on the west velocity. v is
-- floor(6 * east velocity) before rounding. The abstract value in the
-- independent supplier is a ceiling, not an attained speed.
theorem opposites {need measured : Nat} {v : Int}
    (sell : (need : Int) ≤ v+3) (buy : v ≤ (measured : Int)) :
    need-3 ≤ measured := by omega

structure Item where
  x' : Nat
  f : Nat
  code : Nat
  age : Nat
  need : Nat

def Covered (i : Item) (w : Window) :=
  w.code=i.code ∧ w.speed ≤ i.need-3 ∧
  w.left ≤ preL i.x' ∧ preR i.x' ≤ w.right ∧
  w.top ≤ i.f ∧ i.f ≤ w.base ∧
  (i.code = 4 → w.young ≤ i.age ∧ i.age ≤ w.old)

def Hits (w : Window) (x f q age speed : Nat) :=
  q=w.code ∧ speed ≥ w.speed ∧ w.left ≤ x ∧ x ≤ w.right ∧
  w.top ≤ f ∧ f ≤ w.base ∧
  (q = 4 → w.young ≤ age ∧ age ≤ w.old)

-- The contact is existential on both sides. The shared observations
-- come from the same physical history, not from an equality of boxes.
structure Contact where
  x : Nat
  speed : Nat
  age : Nat
  v : Int
def TrueContact (i : Item) (c : Contact) : Prop :=
  333 ≤ c.x ∧ i.x' = mark c.x ∧ (i.need : Int) ≤ c.v+3 ∧
  c.v ≤ (c.speed : Int) ∧ (i.code = 4 → c.age=i.age)

theorem matchWindow {i w c} (h : Covered i w) (obs : TrueContact i c) :
    Hits w c.x i.f i.code c.age c.speed := by
  obtain ⟨a,b,d,e,f,g,j⟩ := h
  obtain ⟨lo,seen,fee,valid,active⟩ := obs
  obtain ⟨l,r⟩ := preimage lo seen
  have z := opposites fee valid
  refine ⟨a.symm, Nat.le_trans b z, Nat.le_trans d l, Nat.le_trans r e, f, g, ?_⟩
  intro q
  rw [active q]
  exact j q

-- Every (earliest activation, relative day) used by the reduced ledger.
def phases : List (Nat × Nat) :=
  [(25,53),(28,43),(28,44),(28,50),(31,40),(31,41),(31,42),(31,44),
   (31,46),(31,47),(33,43),(33,44),(35,38),(35,43)]

def length (r : Nat) : Nat :=
  match r with
  | 25 => 53
  | 28 => 50
  | 31 => 47
  | 33 => 44
  | 35 => 43
  | _ => 0

theorem budget {r d : Nat} (line : (r,d) ∈ phases) :
    d ≤ length r ∧ r < 24+17 ∧ 71 ≤ r+d := by
  simp [phases] at line
  rcases line with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

-- A useful form also for less tight prices. F=59 permits the next
-- activation only at target 131, not at target 130.
theorem slack {r b d F B : Nat} (early : b ≤ r)
    (w : 71+F+((r+d)-(b+d)) ≤ B) : b ≤ r ∧ r ≤ b+(B-(71+F)) := by omega

structure Query (b d : Nat) where
  i : Item
  w : Window
  purchase : Contact
  witnessed : TrueContact i purchase
  covered : Covered i w
  phase : (b,d) ∈ phases

def Clearance {b d} (z : Query b d) (r : Nat) :=
  r=b → d ≤ length b → b < 24+17 →
  Hits z.w z.purchase.x z.i.f z.i.code z.purchase.age z.purchase.speed → False

-- For an unmasked buyer entering on the first day, the root price
-- is still included in xs. Only the last filtered pass is needed here.
def Promised (t n : Nat) :=
  ∃ τ F xs, 71 ≤ τ ∧ τ ≤ t ∧ Span.Pages (τ+n-71) 59 xs ∧ F ∈ xs ∧
    (F ≤ 59 → 59 = F ∧ ∃ b d r, τ=b+d ∧ t=r+d ∧ ∃ z : Query b d, Clearance z r)

theorem paid {t n : Nat} (h : Promised t n) : 131 ≤ t+n := by
  obtain ⟨τ,F,xs,w,e,p,m,f⟩ := h
  by_cases miss : t+n ≤ 130
  · have a := Shoal.invoice p (by omega) w e m
    obtain ⟨cost,b,d,r,old,clock,z,good⟩ := f (by omega)
    obtain ⟨same,_⟩ := Shoal.exactDate (b:=b) (q:=F) (d:=d) (t:=t) (n:=n) (by omega) clock
      (by omega) miss (by omega)
    obtain ⟨period,first,_⟩ := budget z.phase
    exact False.elim (good same period first (matchWindow z.covered z.witnessed))
  omega

inductive Gate (g : Nat) : Prop where
  | early {t n} (p : Promised t n) (charge : 80+t+n ≤ g)
  | later {t k n} (left : 87 ≤ t) (hi : t ≤ 91) (first : 43 ≤ k)
      (low : k+12 ≤ t) (cold : 12 ≤ t-k → t-k ≤ 48 → n ≤ 46 → False)
      (charge : 80+t+n ≤ g)
  | wide {t n} (entry : (92 ≤ t ∧ 42 ≤ n) ∨ (100 ≤ t ∧ 36 ≤ n))
      (charge : 80+t+n ≤ g)
  | other {fee} (h : fee ∈ Shoal.detours ∨ ∃ v ∈ Shoal.resets, fee = 80+v)
      (charge : fee ≤ g)

theorem gate {g : Nat} (h : Gate g) : 211 ≤ g := by
  cases h with
  | early a _ => have := paid a; omega
  | later a b c d f _ => have := Shoal.late a b c d f; omega
  | wide e _ => omega
  | other path _ => have := Shoal.side path; omega

theorem ordinary {g z : Nat} (a : Gate g) (b : Span.Crossing 172 z) :
    Shoal.East 2 ≤ g+z := by
  have := gate a
  have := Span.cross b
  unfold Shoal.East
  omega

theorem secondary {t : Nat} {f : Chapter.First}
    (h : Shoal.Bill (fun e => 235 ≤ e) 2 f t) : 2691 ≤ t := by
  have r := Shoal.total (d:=235) (by decide) (fun x => x) h
  cases f <;> simp [Shoal.rate] at r <;> omega

theorem viaWest {t : Nat} (h : Shoal.Bill Sill.Passage 2 .west t) : 2741 ≤ t :=
  Shoal.total (by decide) Sill.handoff h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Shoal.Bill Sill.Passage 2 f t)
    {t : Nat} (w : feasible t) : 2692 ≤ t :=
  Shoal.chapter feasible (by decide) covers w

theorem times : 2692*17=45764 ∧ 2887-2692=195 ∧ 195*17=3315 := by decide

#print axioms preimage
#print axioms opposites
#print axioms matchWindow
#print axioms budget
#print axioms slack
#print axioms paid
#print axioms gate
#print axioms ordinary
#print axioms secondary
#print axioms viaWest
#print axioms chapter
#print axioms times
end Dory
