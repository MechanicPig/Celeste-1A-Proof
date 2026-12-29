import West

/- The controller takes an earlier acceptance line than the game. In
   particular "no mark on that line" is not assumed to hold at a later
   real transition. Only the case of equal dates inherits the mark test. -/
namespace Pier

-- r measures six times a speed. Only redeemable amounts must be covered.
-- The four cases are the hand proof's post-motion possibilities: unchanged
-- westward velocity, a negative refund, no match after a neutral CJ, and
-- a possible positive refund when the opposite hop was still available.
inductive Refund where | stay | west | neutral | hop
def next (v : Int) : Refund → Int
  | .stay | .neutral => v
  | .west => -130
  | .hop => 130
def live (r : Nat) (v : Int) := if v < 0 then 0 else r

theorem clip {r limit : Nat} {v : Int} {k : Refund} (cover : r ≤ limit)
    (west : v < 0) (opposite : k = .hop → r ≤ 170*6) :
    live r (next v k) ≤ min limit (170*6) := by
  cases k <;> simp [live, next, west] at * <;> omega

theorem raw {r limit : Nat} (cover : r ≤ limit) (prior : limit ≤ 1295) : r ≤ 1295 :=
  Nat.le_trans cover prior

structure Start (a : Nat) (mark : Bool) : Prop where
  line : ∃ e d : Nat, 80 ≤ e ∧ e ≤ d ∧ d+40 ≤ a ∧ (e = d → e ≤ 80 → mark = false)

theorem sameDay {a : Nat} {m : Bool} (x : Start a m) :
    120 ≤ a ∧ (a ≤ 120 → m = false) := by
  obtain ⟨e,d,lo,b,a',ink⟩ := x.line
  constructor
  · omega
  · intro t
    exact ink (by omega) (by omega)

inductive Second (mark : Bool) : Nat → Prop where
  | through {e d b : Nat} (lip : 102 < e) (turn : mark = false → 103 < e)
      (elapsed : e ≤ d) (paid : d + 40 ≤ b) : Second mark b
  | reset {b : Nat} (paid : 28-2+84+40 ≤ b) : Second mark b
  | visits {b : Nat} (paid : 3*37+7+33-2 ≤ b) : Second mark b

theorem split {m : Bool} {b : Nat} (y : Second m b) :
    143 ≤ b ∧ (m = false → 144 ≤ b) := by
  cases y <;> constructor
  all_goals first | omega | (intro t; have := ‹_ → 103 < _› t; omega)

theorem first3 {m : Bool} {a b : Nat} (x : Start a m) (y : Second m b) :
    264 ≤ a+b := by
  obtain ⟨p,q⟩ := sameDay x
  obtain ⟨u,v⟩ := split y
  by_cases t : a ≤ 120
  · have := v (q t)
    omega
  omega

inductive Third (b : Nat) : Nat → Prop where
  | through {d c : Nat} (wide : 87 < d) (bounded : b ≤ 148 → 91 < d)
      (paid : d+40 ≤ c) : Third b c
  | reset {c : Nat} (paid : 28-2+72+40 ≤ c) : Third b c
  | visits {c : Nat} (paid : 3*37+39-2 ≤ c) : Third b c

theorem first4 {m : Bool} {a b c : Nat} (x : Start a m) (y : Second m b)
    (z : Third b c) : 396 ≤ a+b+c := by
  have lo := first3 x y
  have start := (sameDay x).1
  cases z with
  | through wide special paid =>
    by_cases quick : b ≤ 148
    · have := special quick
      omega
    omega
  | reset paid => omega
  | visits paid => omega

def Prefix (p : Nat) : Prop :=
  ∃ (a b c e f g : Nat) (m : Bool), Start a m ∧ Second m b ∧ Third b c ∧ 233 ≤ e ∧
    (f,g) ∈ Chapter.bought ∧ a+b+c+e+f+g ≤ p

theorem firstK {p : Nat} (h : Prefix p) : 948 ≤ p := by
  obtain ⟨a,b,c,e,f,g,m,x,y,z,edge,pair,spent⟩ := h
  have four := first4 x y z
  have h' : Chapter.Prefix (627+f+g) := ⟨f,g,pair,Nat.le_refl _⟩
  have prices := Chapter.early h'
  omega

inductive Suffix : Chapter.First → Nat → Prop where
  | east {b : Nat} (paid : b ∈ Chapter.fees .east) : Suffix .east b
  | west {b g r : Nat} (walk : West.Gate g) (cost : r ∈ West.rests)
      (paid : g+r ≤ b) : Suffix .west b

def rate : Chapter.First → Nat
  | .east => 950
  | .west => 1005

theorem tail {b : Nat} {f : Chapter.First} (s : Suffix f b) : rate f ≤ b := by
  cases s with
  | east paid => exact Chapter.always paid
  | west walk rest paid =>
    have h := West.first walk
    have k := West.remaining rest
    change 1005 ≤ _
    omega

def Bill (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m v b, Prefix p ∧ Chapter.Journey v m ∧ (v=56 ∨ v=86) ∧ Suffix f b ∧ p+m+b ≤ t

theorem charge {f : Chapter.First} {t : Nat} (h : Bill f t) : 1723 + rate f ≤ t := by
  obtain ⟨p,m,v,b,start,leg,finish,pay,total⟩ := h
  have x := firstK start
  have y := Chapter.through leg finish
  have z := tail pay
  omega

theorem viaWest {t : Nat} (h : Bill .west t) : 2728 ≤ t := charge h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill f t)
    {t : Nat} (w : feasible t) : 2673 ≤ t := by
  by_cases short : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w short
    have q := charge h
    cases f <;> simp [rate] at q <;> omega
  omega

theorem unresolved (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill f t) :
    (∃ t, feasible t ∧ t < 2887) ↔ (∃ t, feasible t ∧ 2673 ≤ t ∧ t ≤ 2886) := by
  constructor
  · rintro ⟨t,w,h⟩
    exact ⟨t,w,chapter _ covers w,by omega⟩
  · rintro ⟨t,w,_,h⟩
    exact ⟨t,w,by omega⟩

theorem clock : 2673*17 = 45441 ∧ 2728*17 = 46376 ∧ 2887-2673 = 214 := by decide

#print axioms clip
#print axioms raw
#print axioms sameDay
#print axioms split
#print axioms first3
#print axioms first4
#print axioms firstK
#print axioms tail
#print axioms charge
#print axioms viaWest
#print axioms chapter
#print axioms unresolved
#print axioms clock
end Pier
