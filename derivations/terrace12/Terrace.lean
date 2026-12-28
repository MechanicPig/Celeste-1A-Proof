import Init
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Terrace

/- Semantic interface of an untrusted liveness proposal. No equivalence
   between two concrete timer histories is required. -/
inductive R {V : Type} (E : V → V → Prop) : V → V → Prop
| here (x : V) : R E x x
| next {x y z : V} : E x y → R E y z → R E x z

theorem flow {V : Type} {E : V → V → Prop} {red : V → Prop}
    (forward : ∀ ⦃x y⦄, E x y → red x → red y) {x y : V}
    (p : R E x y) : red x → red y := by
  induction p with
  | here => exact id
  | next h _ ih => exact fun a => ih (forward h a)
theorem prune {V : Type} {E : V → V → Prop} {red live : V → Prop}
    {x y : V} (p : R E x y)
    (forward : ∀ ⦃i j⦄, E i j → red i → red j)
    (absent : ¬live x → red x) (pass : ¬red y) : live x := by
  exact Classical.byContradiction (fun bad => pass (flow forward p (absent bad)))

-- A concrete history may have several images. One simulation suffices.
theorem representative {V W : Type} {E : V → V → Prop} {F : W → W → Prop}
    {C : V → W → Prop} {a b : V} {x : W}
    (step : ∀ {i j u}, E i j → C i u → ∃ v, F u v ∧ C j v)
    (p : R E a b) (q : C a x) : ∃ y, R F x y ∧ C b y := by
  induction p generalizing x with
  | here => exact ⟨x, .here _, q⟩
  | next h _ ih =>
    obtain ⟨y,f,c⟩ := step h q
    obtain ⟨z,d,e⟩ := ih c
    exact ⟨z,.next f d,e⟩
theorem inherit {V : Type} {E : V → V → Prop} {P : V → Prop}
    {x y : V} (h : R E x y) (hp : P x)
    (keep : ∀ {i j}, P i → E i j → P j) : P y :=
  flow (E:=E) (red:=P) (fun {_ _} he hi => keep hi he) h hp

-- Repeated waits are simulated explicitly at a fixed clock layer.
inductive Holds {V : Type} (E : V → V → Prop) : Nat → V → V → Prop
| stop (x) : Holds E 0 x x
| push {n x y z} : Holds E n x y → E y z → Holds E (n+1) x z
theorem waitClosure {V : Type} {E : V → V → Prop}
    {n : Nat} {x y : V} {S : Nat → V → Prop} {union : V → Prop}
    (start : S 0 x) (wait : Holds E n x y)
    (step : ∀ {i a b}, S i a → E a b → S (i+1) b)
    (close : ∀ {j z}, j ≤ 24 → S j z → union z)
    (len : n ≤ 24) : union y := by
  apply close len
  clear close len
  induction wait with
  | stop => exact start
  | push _ h ih => exact step (ih start) h

def folded (t w : Nat) := t - min (t-12) w
theorem noLoss (t w : Nat) : folded t w ≤ t ∧ t ≤ folded t w + w := by
  unfold folded; omega
theorem pre (t w : Nat) (h : t ≤ 12) : folded t w = t := by
  unfold folded; omega
theorem wait (t w : Nat) (h : 12 ≤ t) (g : t ≤ 12+w) :
    folded t w = 12 := by unfold folded; omega
theorem rolling (t w : Nat) (h : t ≥ 13+w) :
    folded t w = t-w ∧ folded (t-1) w + 1 = folded t w := by
  unfold folded; omega
theorem clock (t w p : Nat) (b : 12+w ≤ t) (a : p ≤ t-w) :
    max 13 (p+1) ≤ t-w+1 := by omega
theorem earlyPairs (p d f : Nat) (e : 28 ≤ p) (z : p+d ≤ f) :
    (p ≤ 29 ∧ d+28 ≤ f) ∨ (30 ≤ p ∧ p ≤ 32 ∧ d+30 ≤ f) ∨
    (33 ≤ p ∧ d+33 ≤ f) := by omega
theorem schedule (t n i : Nat) (early : i ≤ t)
    (rem : t+n ≤ 112) : i+n ≤ 112 := by omega

-- d : last low crossing of 12. l includes the charged rebuilding fee.
def threat (l k : Nat) : Prop := l ≤ 99 ∨ l + k ≤ 114
theorem dRequired {d l k : Nat} (h : d ≤ l) (after : d+15 ≤ l+k)
    (p : threat l k) : d ≤ 99 := by unfold threat at p; omega
theorem stepRequired {l k : Nat} (k2 : 2 ≤ k) (p : threat l k) : l ≤ 112 :=
  by unfold threat at p; omega
theorem crossedEarly (l k a j : Nat) (t : threat l k) (clock : a+j ≤ l)
    (late : 99 < a+j) : a+j+k ≤ 114 := by unfold threat at t; omega
theorem activationHigh (x w p t : Nat) (whereAt : x=148 ∨ x=220)
    (date : (26 ≤ w ∧ 41 ≤ p) ∨
         (64 ≤ p ∧ (x=220 → 67 ≤ p))) (clock : w+p ≤ t) :
    (x=148 ∧ 64 ≤ t) ∨ 67 ≤ t := by omega
theorem pressureLow (r t : Nat) (a : 28 ≤ r) (b : r+45 < t) :
    73 ≤ t := by omega
theorem board (r t z : Nat) (e : 61 ≤ r) (d : r+33+1 ≤ t) (a : 2800 ≤ z)
    (e2 : t ≤ 99) : 2730 + 8*(100-t)+3*(100-t)+3*(99-t) < z := by omega
theorem heightD (m h : Nat) (a : m ≤ 15) (b : h ≤ 2731000+4001*m) :
    h < 2797000 := by omega
theorem lowDoor : 2744000+52690 < 2797000 ∧ 2792000+4001 < 2797000 := by decide
theorem cannotClamp (x m : Nat) (a : x ≥ 3412) (b : m ≤ 314) : 3088 ≤ x-m-8 := by omega
theorem shortRoof (x j : Nat) (a : x ≤ 3820+2) (b : j ≤ 16) :
    x+j+5 ≤ 3843 := by omega
theorem lateRoof (l k h : Nat) (a : l+k ≤ 114) (b : 111 ≤ l) (c : h ≤ 2786) :
    h*1000+3170*k < 2797000 := by omega

def cold (k : Nat) : Nat :=
  max (3170*k) (1 + 4001*min 10 (k-1) + 3170*(k-1-min 10 (k-1)))
theorem onePulse (k m : Nat) (u : m ≤ 10) (request : m+1 ≤ k) :
    1 + 4001*m + 3170*(k-1-m) ≤ cold k := by unfold cold; omega
theorem oldPulse (k : Nat) : 3170*k ≤ cold k := by unfold cold; omega
theorem twoPulse (k m : Nat) (u : k ≤ 14) (request : m+2 ≤ k) :
    2 + 4001*m + 3170*(k-2-m) ≤ cold k := by unfold cold; omega
theorem coldCeiling (k : Nat) (a : k ≤ 14) : cold k ≤ 52690 := by unfold cold; omega
theorem costAtHandoff (l k r : Nat) (rejected : ¬threat l k)
    (climb : r ≤ 76 → k+62 ≤ r) : 177 ≤ l+r := by unfold threat at rejected; omega
theorem restartLast (l r : Nat) (left : 100 ≤ l) (last : 64 ≤ r) :
    177 ≤ l + 26 + r := by omega
theorem standard (l k r : Nat) (h : ¬threat l k)
    (g : r ≤ 76 → k+62 ≤ r) : 257 ≤ l+r+80 := by
  have t := costAtHandoff l k r h g; omega
theorem renewal (l r : Nat) (x : 40 ≤ l) (y : 64 ≤ r) :
    264 ≤ 160+l+r := by omega
theorem otherFour (x y : Nat) (alt : 100 ≤ x ∨ (82 ≤ x ∧ 37 ≤ y)) :
    260 ≤ 160+x+y := by omega
theorem more (n : Nat) (h : 6 ≤ n) :
    259 ≤ 37*n+37 := by omega

def tails (n m script : Nat) : List Nat :=
  [n+473,n+549,n+654,m+473,m+475,m+654,script]
theorem upperEast : ((tails 376 575 1032).all fun n => decide (849 ≤ n)) = true := by decide
theorem upperWest : ((tails 458 511 968).all fun n => decide (931 ≤ n)) = true := by decide
theorem sum (a b c : Nat) (p : a ≥ 169) (q : b ≥ 257) (r : c ≥ 47) :
    473 ≤ a+b+c := by omega
theorem first (x y : Nat) (h : x ≥ 1549) (i : y ≥ 849) : 2398 ≤ x+y := by omega
theorem west (x y : Nat) (h : x ≥ 1549) (i : y ≥ 931) : 2480 ≤ x+y := by omega
theorem clocks : 2398*17 = 40766 ∧ 2480*17 = 42160 ∧ 2887-2398 = 489 := by decide

-- The clearance of 68 for the right block need not rule out
-- *prospective* N observations at 68 itself.
theorem matureNorth (r : Nat)
    (on : 68 < r ∨ ∃ i, i+1 = r ∧ 68 ≤ i) : 69 ≤ r := by
  rcases on with h|⟨i,h,k⟩ <;> omega
theorem twoClocks (r w : Nat) (route : w=0 ∨ 26 ≤ w)
    (anchor : w=0 → 69 ≤ r) (refresh : 26 ≤ w → 44 ≤ r) :
    69 ≤ w+r := by omega
theorem highWindows (s t x y : Nat) (limit : t+s ≤ 112) (other : y+x ≤ 112)
    (side : 64 ≤ t) (right : 69 ≤ y) : s ≤ 48 ∧ x ≤ 43 := by omega
theorem roofK (k h : Nat) (y : h ≤ 2786) (n : k ≤ 3) :
    1000*h + cold k < 2797000 := by unfold cold; omega
theorem boundDirect (c k l : Nat) (x : c ≤ l) (y : 100 ≤ c) (j : 114 < c+k) :
    ¬threat l k := by unfold threat; omega
theorem altPaid (t n : Nat)
    (h : (n = 4 ∧ (160+100 ≤ t ∨ 160+82+37 ≤ t ∨ 160+40+64 ≤ t)) ∨
         (n = 5 ∧ 200+82 ≤ t) ∨ (n = 6 ∧ 240+37 ≤ t) ∨
         (7 ≤ n ∧ 37*n+37 ≤ t) ∨ (9 ≤ n ∧ 37*n ≤ t)) :
    260 ≤ t := by omega
theorem laterMultiply (v inc : Nat) :
    1201 * v + 1000 * inc ≤ 1201 * (v + inc) := by omega
theorem precedingRelease (p q n j : Nat) (gap : p ≤ q)
    (calendar : q + 12*j ≤ n) : p ≤ n - 12*j := by omega
theorem windowEast (x b : Nat) (a : x ≤ 3820) (c : b ≤ 285) :
    x+b+8 < 4144 := by omega
theorem priorHead : 2837007 < 2838000 ∧ 3614 < 3620 := by decide

#print axioms flow
#print axioms prune
#print axioms representative
#print axioms inherit
#print axioms waitClosure
#print axioms noLoss
#print axioms pre
#print axioms wait
#print axioms rolling
#print axioms clock
#print axioms earlyPairs
#print axioms schedule
#print axioms dRequired
#print axioms stepRequired
#print axioms crossedEarly
#print axioms activationHigh
#print axioms pressureLow
#print axioms board
#print axioms heightD
#print axioms lowDoor
#print axioms cannotClamp
#print axioms shortRoof
#print axioms lateRoof
#print axioms onePulse
#print axioms oldPulse
#print axioms twoPulse
#print axioms coldCeiling
#print axioms costAtHandoff
#print axioms restartLast
#print axioms standard
#print axioms renewal
#print axioms otherFour
#print axioms more
#print axioms upperEast
#print axioms upperWest
#print axioms sum
#print axioms first
#print axioms west
#print axioms clocks
#print axioms matureNorth
#print axioms twoClocks
#print axioms highWindows
#print axioms roofK
#print axioms boundDirect
#print axioms altPaid
#print axioms laterMultiply
#print axioms precedingRelease
#print axioms windowEast
#print axioms priorHead
end Terrace
