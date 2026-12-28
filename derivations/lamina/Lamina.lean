import Init
set_option maxHeartbeats 8000000
namespace Lamina

/- One inspection per abstract motion (including internal joins). -/
inductive Trail {B : Type} (step : B → B → Prop) (tip : B → Prop) : B → Prop where
  | last {z : B} : tip z → Trail step tip z
  | prior {z w : B} : step z w → Trail step tip w → Trail step tip z

theorem taint {B : Type} {step : B → B → Prop} {tip red : B → Prop}
    (propagate : ∀ x y, step x y → red x → red y)
    (fin : ∀ x, tip x → ¬red x) {x : B} (ok : Trail step tip x) : ¬red x := by
  induction ok with
  | last h => exact fin _ h
  | prior p _ ih => exact fun h => ih (propagate _ _ p h)

theorem warrant {B A : Type} {step : B → B → Prop}
    {tip red : B → Prop} {inside : B → A → Prop} {offer : A → Prop}
    (propagate : ∀ x y, step x y → red x → red y)
    (fin : ∀ x, tip x → ¬red x)
    {b : B} (checked : ¬red b → ∀ a, inside b a → offer a)
    {a : A} (within : inside b a) (run : Trail step tip b) : offer a :=
  checked (taint propagate fin run) a within

theorem survives {A B : Type} {real : A → Prop} {box : B → A → Prop}
    {covered : B → Prop}
    (sufficient : ∀ a, real a → ∃ b, box b a ∧ covered b)
    {newP oldP : A → Prop}
    (hold : ∀ b a, covered b → box b a → oldP a → newP a)
    {a : A} (r : real a) (q : oldP a) : newP a := by
  obtain ⟨b,h,c⟩ := sufficient a r
  exact hold b a c h q

theorem mergeTag {p q : Prop} (u : p ∨ q → False) : ¬p ∧ ¬q :=
  ⟨fun hp => u (Or.inl hp),fun hq => u (Or.inr hq)⟩

theorem preserveExact (a u : Nat) (one : a ≤ u) : min a u = a := by omega
theorem exactAfter (a b c : Nat) (w : a ≤ b) :
    max (min a b) (min a c) = a := by omega
theorem meetSeparation (a b u v d : Int) (p : d ≤ a) (q : d ≤ b)
    (m : -d ≤ u) (n : -d ≤ v) : 0 ≤ min a b + min u v := by omega
theorem residualSeparation (a b u v d : Nat) (p : d ≤ a) (q : d ≤ b)
    (m : 3600 ≤ d+u) (n : 3600 ≤ d+v) : 3600 ≤ min a b + min u v := by omega
theorem residualOutward (d : Nat) (h : d ≤ 3600) :
    d ≤ 15 * ((d+14)/15) ∧ (d+14)/15 ≤ 240 := by omega
theorem bandUnion (a b c : Int) (h : a≤b ∨ a≤c) : a≤max b c := by omega
theorem classSupport (p q k : Nat) (h : k ≤ p) : min k (max p q) = k := by omega

/- Signed speed upper bound from an existing credit: the other side
   of the old half interval and the last rounding tolerance matter. -/
theorem xcost (v a e dx : Int) (lo : 1800-a ≤ e)
   (rounding : e + 10*v ≤ 3600*dx+1800+5) : 10*v ≤ 3600*dx+a+5 := by omega
theorem ycost (v a e dy : Int) (lo : 1800-a ≤ e)
   (rounding : e + v ≤ 3600*dy+1800+1) : v ≤ 3600*dy+a+1 := by omega
theorem straight (x u : Int) (h : 180 < u → 3 ≤ x) (wall : x≤2) : u≤180 := by omega
theorem lastFromWall (x p m : Int) (touch : x=p) (span : -3≤m ∧ m≤3) :
    p-3 ≤ x+m ∧ x+m≤p+3 := by omega
theorem edgeAfter (x d : Int) (origin : 537 ≤ x) (p : 3 ≤ d) (q : x+d ≤ 540) :
    x=537 ∧ d=3 ∧ x+d=540 := by omega
theorem edgeBefore (x d : Int) (origin : x ≤ 519) (p : 3 ≤ d) (q : 516 ≤ x-d) :
    x=519 ∧ d=3 ∧ x-d=516 := by omega
theorem stepThree (g : Int) (h : 3600*g ≤ 5*6300+6*2400+1810) : g≤13 := by omega
theorem sixth (g : Int) (h : 3600*g ≤ 6*8700+1802) : g≤15 := by omega
theorem noDouble (g : Int) (h : 3600*g ≤ 6*8700+1802-898) : g≤14 := by omega
theorem tenMore (e d y : Nat) (h : 98 ≤ e) (r : d ≤ 108) (f : e≤d)
    (p : y≤5+8*(d-e)) : d-e≤10 ∧ y≤85 := by omega
theorem fourth (a b c r : Int) (small : a≤1081) (one : b≤1295) (old : c≤1510)
    (movement : r≤a+215 ∨ r≤b+215 ∨ r≤c) : r≤1510 := by omega
theorem east (r l : Int) :
    780 ≤ max r 780 ∧ -780 ≤ max l (-780) ∧ l ≤ max l (-780) := by omega
theorem opposite (r l : Int) : -780 ≤ max r 780 ∧ 780 ≤ max l 780 := by omega
theorem outwardOnly (side : Int) (p : side = -1) : 0 - side = 1 := by omega
theorem notNow (m n : Int) (paid : m = n) (quiet : m=0) (dir : n=1 ∨ n=-1) :
    False := by omega
theorem dateSwitch (n k : Nat) (t : n + 40 < 149)
    (h : k≤n) : k≤108 := by omega

theorem two (n : Nat) (direct : 102+40≤n ∨ 150≤n ∨ 149≤n) : 142≤n := by omega
theorem fare (a b : Nat)
    (left : 142 ≤ a) (price : a ≤ 148 → 92+40≤b ∨ 138≤b ∨ 148≤b)
    (fallback : 88+40≤b ∨ 138≤b ∨ 148≤b) : 274 ≤ a + b := by
  by_cases q : a ≤ 148
  · have x := price q; omega
  · omega
theorem eastInvoice (a b c d e f r : Nat)
    (x : 120 ≤ a) (h : 274 ≤ b) (l : 105 ≤ c) (m : 113 ≤ d)
    (k : 134 ≤ e) (n : 157 + 697 ≤ f) (w : 882≤r) :
    2482 ≤ a+b+c+d+e+f+r := by omega
theorem westInvoice (p s : Nat) (h : 1600 ≤ p) (q : 950 ≤ s) :
    2550 ≤ p+s := by omega
theorem cutoff (n : Nat) (ok : n ≤ 2886 → 2482≤n) : 2482 ≤ n := by omega
theorem gap : 2887-2482=405 ∧ 2482*17=42194 ∧ 2550*17=43350 ∧
    2887*17=49079 := by decide

#print axioms taint
#print axioms warrant
#print axioms survives
#print axioms mergeTag
#print axioms preserveExact
#print axioms exactAfter
#print axioms meetSeparation
#print axioms residualSeparation
#print axioms residualOutward
#print axioms bandUnion
#print axioms classSupport
#print axioms xcost
#print axioms ycost
#print axioms straight
#print axioms lastFromWall
#print axioms edgeAfter
#print axioms edgeBefore
#print axioms stepThree
#print axioms sixth
#print axioms noDouble
#print axioms tenMore
#print axioms fourth
#print axioms east
#print axioms opposite
#print axioms outwardOnly
#print axioms notNow
#print axioms dateSwitch
#print axioms two
#print axioms fare
#print axioms eastInvoice
#print axioms westInvoice
#print axioms cutoff
#print axioms gap
end Lamina
