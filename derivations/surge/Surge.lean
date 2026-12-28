import Init
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
namespace Surge

def f (x : Nat) := (100001*x+99999)/100000 + 360
def m (x : Nat) := (1201*x+999)/1000

def scales (x : Nat) : Nat → Nat
 | 0 => x
 | i+1 => m (scales x i)

theorem grow {x y : Nat} (h : x ≤ y) : f x ≤ f y ∧ m x ≤ m y := by unfold f m; omega
theorem swap (x : Nat) : f (m x) ≤ m (f x) := by unfold f m; omega
theorem free (x : Nat) : x ≤ m x := by unfold m; omega
theorem through (x i : Nat) : f (scales x i) ≤ scales (f x) i := by
  induction i with
  | zero => exact Nat.le_refl (f x)
  | succ i ih =>
    rw [scales, scales]
    exact Nat.le_trans (swap _) (grow ih).2
theorem both {x y i j : Nat} (h : x ≤ y) (s : i ≤ j) :
    scales x i ≤ scales y j := by
  induction j generalizing i with
  | zero =>
    have z : i = 0 := by omega
    rw [z]; exact h
  | succ j ih =>
    rw [scales]
    cases i with
    | zero => exact Nat.le_trans (ih (i:=0) (by omega)) (free _)
    | succ i => rw [scales]; exact (grow (ih (by omega))).2

inductive Trace (seed : Nat) : Nat → Nat → Nat → Prop where
 | begin {x} : x ≤ seed → Trace seed 0 0 x
 | plain {i p x y} : Trace seed i p x → y ≤ f x → Trace seed (i+1) p y
 | take {i p x y} : Trace seed i p x → y ≤ m (f x) → Trace seed (i+1) (p+1) y

theorem shift {i p x : Nat} (h : i + 1 ≤ 1685)
    (r : x ≤ scales (340000+370*i) p) :
    f x ≤ scales (340000+370*(i+1)) p := by
  apply Nat.le_trans (grow r).1
  apply Nat.le_trans (through _ _)
  exact both (by unfold f; omega) (Nat.le_refl _)

theorem pay {i p x : Nat} (s : Trace 340000 i p x) (h : i ≤ 1685) :
    x ≤ scales (340000+370*i) p := by
  induction s with
  | begin a => exact a
  | plain _ z ih => exact Nat.le_trans z (shift h (ih (by omega)))
  | take _ z ih =>
    rw [scales]
    exact Nat.le_trans z (grow (shift h (ih (by omega)))).2

def ok (x : Nat) : Prop := 4473933*x+256*268435456 < 2147483647*268435456

def grant (c z : Nat) := (100001*z+99999)/100000+c

theorem front (x : Nat) :
    grant 325 (grant 125 x) ≤ grant 125 (grant 325 x) := by unfold grant;omega
theorem pair (x : Nat) :
    grant 325 (m (grant 125 x)) ≤ grant 125 (m (grant 325 x)) := by unfold grant m;omega
theorem premove (c z : Nat) (c0 : 52 ≤ c) :
    grant c (m z) ≤ m (grant c z) := by unfold grant m;omega

theorem cut (n i t q h : Nat) (time : n+40*q+604+990 ≤ 2886)
    (used : i+t ≤ n+1) (admitBound : h ≤ q)
    (startA : h=q → i≥272) (startB : h+1=q → i≥196) (startC : i≥170) :
    t+40*h ≤ 1057 := by omega

theorem range (d want m : Int) (near : d - m ≤ 5) (active : m - want ≤ 10)
    (bef : want ≤ d) : d - 15 ≤ want ∧ want ≤ d := by omega

theorem idle (x y r : Int) (b : x ≤ 180) (a : 0 ≤ y) (full : 219 ≤ r) :
    x+12 ≤ r+y := by omega
theorem shortWait (x y : Nat) (early : x < 18) (openDoor : y ≥ 30) :
    x+12 ≤ y := by omega
theorem earliest (j p prev : Nat) (truth : prev+12 ≤ p)
    (launch : ∀ x, prev+12 ≤ x → x < j → x ≠ p) : j ≤ p := by
  by_cases a : p < j
  · exact False.elim ((launch p truth a) rfl)
  · omega
theorem atMostTwo (x y z n : Int) (endBefore : z < n)
    (x1 : x+12 ≤ y) (x2 : y+12 ≤ z) : x < n-16 := by omega
theorem atMostOne (x y n s : Int) (endBefore : y+12 ≤ n+s) (early : s<8)
    (prior : x+12 ≤ y) : x<n-16 := by omega
theorem costTail (base j c : Int) (lead : base ≤ j)
    (n s : Int) (pay : j+12*c+12 ≤ n+s) :
    base+12*(c+1) ≤ n+s := by omega
theorem compose (a b k v n w : Nat)
    (left : a ≤ k) (right : b ≤ v)
    (acc : n ≤ a + b) (span : k+v ≤ w) : n ≤ w := by omega

def needed (h : Nat) : Nat :=
  if h=1 then 1047 else if h=2 then 1023 else if h=3 then 943 else
  if h=4 then 919 else if h=5 then 869 else if h=6 then 819 else 781
theorem tour (h : Nat) (stay : 0<h) : 1059 ≤ needed h + 40*h := by
  unfold needed
  repeat' first | omega | split
theorem cash (p t h : Nat) (stay : 0<h)
    (fee : t+40*h ≤ 1057) (visit : 67 ≤ p → needed h ≤ t) :
    p ≤ 66 ∧ t ≤ 1017 := by
  have z := tour h stay
  omega
theorem many : scales (340000+370*1017) 66 = 127329522937 := by decide +kernel
theorem safe {x p t h : Nat} (tr : Trace 340000 t p x) (stay : 0<h)
    (fee : t+40*h ≤ 1057) (visit : 67 ≤ p → needed h ≤ t) : ok x := by
  have z := cash p t h stay fee visit
  have a := pay tr (by omega)
  have b := Nat.le_trans a (both (show 340000+370*t ≤ 340000+370*1017 by omega) z.1)
  rw [many] at b
  unfold ok
  omega

#print axioms grow
#print axioms swap
#print axioms free
#print axioms through
#print axioms both
#print axioms shift
#print axioms pay
#print axioms front
#print axioms pair
#print axioms premove
#print axioms cut
#print axioms range
#print axioms idle
#print axioms shortWait
#print axioms earliest
#print axioms atMostTwo
#print axioms atMostOne
#print axioms costTail
#print axioms compose
#print axioms tour
#print axioms cash
#print axioms many
#print axioms safe
end Surge
