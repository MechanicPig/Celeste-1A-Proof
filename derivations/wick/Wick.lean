import Init
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
namespace Wick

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
theorem lowMany : scales (340000+370*1685) 59 = 47519049370 := by decide +kernel
theorem many : scales (340000+370*871) 66 = 117726776375 := by decide +kernel
theorem meter (p t q : Nat) (paid : t+37*q ≤ 1685)
    (gates : p ≤ 6+2*q+(q+1)/2)
    (space : p ≤ 1+(t+11)/12) :
    (t ≤ 1685 ∧ p ≤ 59) ∨ (t ≤ 871 ∧ p ≤ 66) := by omega

theorem signed {p t q x : Nat} (s : Trace 340000 t p x)
    (paid : t + 37*q ≤ 1685)
    (gates : p ≤ 6+2*q+(q+1)/2) (space : p ≤ 1+(t+11)/12) : ok x := by
  have h := pay s (by omega)
  unfold ok
  rcases meter p t q paid gates space with ⟨a,b⟩|⟨a,b⟩
  · have z := Nat.le_trans h (both (show 340000+370*t ≤ 340000+370*1685 by omega) b)
    rw [lowMany] at z
    omega
  · have z := Nat.le_trans h (both (show 340000+370*t ≤ 340000+370*871 by omega) b)
    rw [many] at z
    omega

theorem toll (q visits : Nat) (a : 2*visits ≤ q+2) :
    3+2+2*q+visits ≤ 6+2*q+(q+1)/2 := by omega
theorem close (a b c d : Int) (a1 : d-15 ≤ a) (a2 : a+12 ≤ b) (a3 : b+12 ≤ c)
    (a4 : c ≤ d) : False := by omega
theorem history (i q n : Nat) (early : 171 ≤ i)
    (prior : i ≤ n) (total : n+37*q+1056 ≤ 2886+25) :
    (n+1-i) + 37*q ≤ 1685 := by omega
theorem stroke (x dx : Int) (left : x ≤ 820) (slip : dx ≤ 1+11+5) :
    x+dx < 844 := by omega
theorem cave (p j : Int) (d : j ≤ 3) (moves : 1000*p ≤ 1000+2217*j) :
    p ≤ 7 := by omega

-- Actual use day, not request date. Unique affected request.
theorem window (m d a : Int) (before : m ≤ d) (hit : d ≤ m+5)
    (pending : a+1 ≤ m) (early : m ≤ a+10) : d-15 ≤ a ∧ a < d := by omega
theorem head (a b c d : Int) (lo : d ≤ a) (h1 : a+12 ≤ b)
    (h2 : b+12 ≤ c) (hi : c ≤ d+17) : False := by omega
theorem tail (a b d : Int) (lo : d ≤ a)
    (h1 : a+12 ≤ b) (hi : b ≤ d+9) : False := by omega
theorem entrance (first last n : Nat) (spec : first+12*last+1 ≤ n) :
    last+1 ≤ (n+11)/12 := by omega

#print axioms grow
#print axioms swap
#print axioms free
#print axioms through
#print axioms both
#print axioms shift
#print axioms pay
#print axioms lowMany
#print axioms many
#print axioms meter
#print axioms signed
#print axioms toll
#print axioms close
#print axioms history
#print axioms stroke
#print axioms cave
#print axioms window
#print axioms head
#print axioms tail
#print axioms entrance
end Wick
