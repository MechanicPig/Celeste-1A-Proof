import Reed

namespace Cantor

-- OR at every deposit. A true prefix carries its own miss along any
-- sequence of containers realising that history.
theorem remains {m : Nat → Prop}
    (step : ∀ i, m i → m (i+1)) {u v} (uv : u ≤ v) (dirty : m u) : m v := by
  induction v with
  | zero =>
      have : u=0 := by omega
      exact this ▸ dirty
  | succ v ih =>
      by_cases eq : u=v+1
      · exact eq ▸ dirty
      exact step v (ih (by omega))

theorem necessary {m keep : Nat → Prop} {n : Nat}
    (step : ∀ i, m i → m (i+1)) (test : ∀ i, i<n → ¬keep i → m (i+1))
    (clean : ¬m n) {j} (h : j<n) : keep j := by
  by_cases p : keep j
  · exact p
  exact False.elim (clean (remains step h (test j h p)))

-- Two independently replayed subcases. Combining their observations is
-- legitimate only on the intersection of the two necessary events.
theorem cross {q : Prop} {x y a b : Nat} (sx : q → x ≤ a → False)
    (sy : q → y ≤ b → False) (h : q) : a<x ∧ b<y := by
  exact ⟨Nat.lt_of_not_ge (sx h),Nat.lt_of_not_ge (sy h)⟩

-- Bound reversed motion by rounding at the old wall. Units 10^-7 px.
theorem rim {d : Nat} (gap : 10000000*d ≤ 130*166667+5000000) :
    d≤2 := by omega

theorem anchor {x b : Nat} (recent : x=68) (endpt : b+2≥x) (free : b≤65) :
    False := by omega

-- On the single last word d=33 is a mandatory super/hyper. At d=34
-- either the subpixel remainder is nonnegative or no large loan will pay.
-- Real speeds are rounded UP to 1/1000; the 2^-28 movement inequality
-- uses the real strictly-above-450 case, not the round-up.
structure Lip where
  actualX : Nat
  remX : Int
  vx : Nat
  next : Nat
  due : Nat
  stamp : actualX = 155
  paid : 450000 < vx → 0 ≤ remX
  sweep : 450000 < vx → 0 ≤ remX →
          450*4473933 ≤ (actualX-148)*268435456 + 134217728 + 512
  coast : next ≤ 170000 ∨ next+4333 ≤ vx
  clear : due = 0

theorem seven (p : Lip) : p.vx ≤ 450000 := by
  by_cases small : p.vx ≤ 450000
  · exact small
  have large : 450000 < p.vx := by omega
  have charge := p.sweep large (p.paid large)
  rw [p.stamp] at charge
  omega

theorem leaves (p : Lip) : max p.next p.due ≤ 448000 := by
  have u := seven p
  have f := p.coast
  have s := p.clear
  omega

-- Changes of scale at the inequality tests are exact:
-- sixths of a pixel/second at 35 and 41, 3600ths at the foot,
-- thousandths for the final 36 test.
structure BillOfMotion (q : Prop) where
  at41 : Nat
  at35 : Nat
  y : Nat
  at36 : Nat
  step41 : q → at41 ≤ 2580 → False
  step35 : q → 2580 < at41 → at35 ≤ 2370 → False
  low : q → 2580 < at41 → 2370 < at35 → y ≤ 2960 → False
  slow : q → 2580 < at41 → 2370 < at35 → at36 ≤ 448000 → False
  receipt : q → 2580 < at41 → 2370 < at35 → 2960 < y →
            448000 < at36 → ∃ p : Lip, at36 = max p.next p.due

theorem impossible {q : Prop} (b : BillOfMotion q) : ¬q := by
  intro h
  have a := Nat.lt_of_not_ge (b.step41 h)
  have c := Nat.lt_of_not_ge (b.step35 h a)
  obtain ⟨y,f⟩ := cross (fun u => b.low u a c) (fun u => b.slow u a c) h
  obtain ⟨p,z⟩ := b.receipt h a c y f
  have u := leaves p
  omega

def goal (attack : Bool) : Nat := if attack then 120 else 116
def cap (attack : Bool) : Nat := if attack then 100 else 95

inductive History (a : Bool) (r : Nat) : Prop where
  | main {t d : Nat} (start : 20 ≤ t) (time : t+d ≤ r)
      (law : BillOfMotion (d ≤ cap a))
  | late {t d : Nat} (start : 26 ≤ t) (time : t+d ≤ r)
      (law : (if a then 94 else 90) < d)
  | cold {c : Nat} (entry : 82 ≤ c) (leave : c+(if a then 39 else 35) ≤ r)
  | stair (cost : (if a then 121 else 117) ≤ r)
  | reset {d : Nat} (body : (if a then 95 else 91) ≤ d) (cost : 26+d ≤ r)

theorem body {a r} (h : History a r) : goal a ≤ r := by
  cases h with
  | main start time law =>
    have := impossible law
    cases a <;> simp [cap,goal] at * <;> omega
  | late start time law => cases a <;> simp [goal] at * <;> omega
  | cold entry leave | reset entry leave =>
    cases a <;> simp [goal] at * <;> omega
  | stair cost => cases a <;> simp [goal] at * <;> omega

def Other (t : Nat) : Prop :=
  118+4+39 ≤ t ∨ 118+19+24 ≤ t ∨ 118+28+14 ≤ t ∨ 146+14 ≤ t ∨ 5*37-2 ≤ t

def Gate (a : Bool) (t : Nat) : Prop :=
  Other t ∨ ∃ r, History a r ∧ r+40 ≤ t

theorem enter {a t} (h : Gate a t) : goal a+40 ≤ t := by
  rcases h with h|⟨r,w,u⟩
  · unfold Other at h
    cases a <;> simp [goal] <;> omega
  have := body w
  omega

inductive Visit (t : Nat) : Prop where
  | upper {j d} (s : Weir.Sale 122 j) (h : Gate true d) (paid : d+40+j ≤ t)
  | other {j d} (s : Weir.Sale 126 j) (h : Gate false d) (paid : d+40+j ≤ t)
  | broad {a d} (h : Gate a d) (paid : d+170 ≤ t)

theorem socket {t} (h : Visit t) : 323 ≤ t := by
  cases h with
  | upper s u paid | other s u paid =>
    have a := Weir.delayed s
    have v := enter u
    simp [goal] at v
    omega
  | @broad a d u paid =>
    have v := enter u
    cases a <;> simp [goal] at v <;> omega

def Prefix (p : Nat) : Prop :=
  ∃ (a b c d e h j : Nat) (m : Bool), Relay.Start a m ∧ Relay.Second m e d b ∧
    Relay.Third m e d b c ∧ Cleat.Passage h ∧ Visit j ∧ a+b+c+h+j ≤ p

theorem firstK {p} (h : Prefix p) : 961 ≤ p := by
  obtain ⟨a,b,c,d,e,h,j,m,x,y,z,edge,pair,spent⟩ := h
  have four := Relay.first4 x y z
  have bound := Cleat.price edge
  have bought := socket pair
  omega

def Bill (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m b, Prefix p ∧ Ford.Bill (Chime.Main Chime.Passage) m ∧
    Lancet.Tail Reed.Triple f b ∧ p+m+b ≤ t

theorem total {t f} (h : Bill f t) : 1738+Lancet.before f+360 ≤ t := by
  obtain ⟨p,m,b,r,z,q,h⟩ := h
  have a := firstK r
  have c := Chime.middle z
  have v := Lancet.suffix (cost:=360) (by decide) Reed.price q
  omega

theorem viaWest {t} (h : Bill .west t) : 2751 ≤ t := total h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill f t)
    {t : Nat} (w : feasible t) : 2703 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total h
    cases f <;> simp [Lancet.before] at q <;> omega
  omega

theorem times : 2703*17=45951 ∧ 2751*17=46767 ∧ 2887-2703=184 ∧
    184*17=3128 := by decide

#print axioms remains
#print axioms necessary
#print axioms cross
#print axioms rim
#print axioms anchor
#print axioms seven
#print axioms leaves
#print axioms impossible
#print axioms body
#print axioms enter
#print axioms socket
#print axioms firstK
#print axioms total
#print axioms viaWest
#print axioms chapter
#print axioms times
end Cantor
