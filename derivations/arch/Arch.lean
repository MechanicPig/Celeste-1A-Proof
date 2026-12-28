import Init
namespace Arch

-- Units are milli-pixels of upward potential.  The argument is
-- order-preserving across both a floor and the saturation of a slat.
def slat (z s v : Nat) :=
  max (if s ≤ z+19000 then min (z+1000) (s+2000)+v else 0)
      (if s ≤ z+7000 then min (z+7000) (s+2000)+4001 else 0)

theorem slatMono {a b : Nat} (s v : Nat) (h : a ≤ b) :
    slat a s v ≤ slat b s v := by
  unfold slat
  split <;> split <;> split <;> split <;> omega

def mainRise (z v : Nat) :=
  max (z+v) (max (max (slat z 2944000 v) (slat z 2976000 v))
                 (max (slat z 2984000 v) (slat z 2992000 v)))

def carry (x d top r : Nat) :=
   max x (min (x+d) top) + (if r = 0 then 0 else d)

def next (x d top r v : Nat) (newHook : Bool) :=
  let z := carry x d top r
  if newHook then min z top + 2001 else mainRise z v

theorem mono {x y : Nat} (h : x ≤ y) (d top r v : Nat) (hook : Bool) :
   next x d top r v hook ≤ next y d top r v hook := by
  have h' : carry x d top r ≤ carry y d top r := by unfold carry; omega
  have a := slatMono 2944000 v h'
  have b := slatMono 2976000 v h'
  have c := slatMono 2984000 v h'
  have e := slatMono 2992000 v h'
  cases hook <;> simp [next, mainRise] <;> omega

def phase (n : Nat) := min 30 (n-3)
def speed (i : Nat) := if i=0 then 4001 else 5000
def debt (r : Nat) (newHook : Bool) := if newHook then 12 else r-1
def move (D : Nat → Nat) (j i : Nat) := 1000*(D i-D j)
def lip (D : Nat → Nat) (i : Nat) := 2842000+1000*D i
inductive Flight (D : Nat → Nat) : Nat → Nat → Nat → Nat → Prop
| launch (x) (h : x ≤ 2801001) : Flight D 0 0 0 x
| fly {t j r x} (p : Flight D t j r x) (i y : Nat) (a : Bool)
      (inc : j ≤ i) (step : i ≤ j+2) (bound : i ≤ phase (t+1))
      (rise : y ≤ next x (move D j i) (lip D i) r (speed i) a) :
      Flight D (t+1) i (debt r a) y

-- The finite recurrence and all transition inequalities are checked by
-- rail.py.  The induction also covers trajectories below their stored box.
theorem enclose {D : Nat → Nat} (U : Nat → Nat → Nat → Nat)
   (beginning : 2801001 ≤ U 0 0 0)
   (edges : ∀ t j r i a, t < 35 → j ≤ i → i ≤ j+2 → i ≤ phase (t+1) →
       0 < U t j r →
       next (U t j r) (move D j i) (lip D i) r (speed i) a ≤ U (t+1) i (debt r a))
   {n i r x : Nat} (path : Flight D n i r x) (h : n ≤ 35) :
   x ≤ U n i r ∧ 0 < U n i r := by
  induction path with
  | launch x p => omega
  | @fly t j r x _ i y a inc step bound rise ih =>
    have old := ih (by omega)
    have v := mono old.1 (move D j i) (lip D i) r (speed i) a
    have e := edges t j r i a (by omega) inc step bound old.2
    have pos : 0 < next (U t j r) (move D j i) (lip D i) r (speed i) a := by
       cases a <;> simp [next,mainRise,speed] <;> split <;> omega
    omega

theorem shared (f k l r q : Nat)
    (low : 22 ≤ l) (leg : 21+q ≤ l) (back : f*1000 ≤ 2731000+4001*q)
    (sensor : 2797000 ≤ 1000*(max 2744 (f+1)) + 4001*k)
    (lift : 36+k ≤ r) : 72 ≤ l+r := by omega

theorem socket (t x v : Nat) (cut :
     (t=17 ∧ 3896 ≤ x ∧ x ≤ 3901 ∧ 53 ≤ v) ∨
     (t=18 ∧ 3894 ≤ x ∧ x ≤ 3902 ∧ 52 ≤ v) ∨
     (20 ≤ t ∧ 3898 ≤ x ∧ 50 ≤ v) ∨
     (22 ≤ t ∧ x=3897 ∧ 48 ≤ v) ∨
     (23 ≤ t ∧ 47 ≤ v)) :
     2887 ≤ 2777+t+40+v := by omega

theorem chapter (g e w : Nat) (intro : 1172 ≤ g)
   (east : min (139+232+36) (min 435 484) ≤ e)
   (west : min (111+e) 567 ≤ w) :
   1579 ≤ g+min e w ∧ 1690 ≤ g+w := by omega

#print axioms slatMono
#print axioms mono
#print axioms enclose
#print axioms shared
#print axioms socket
#print axioms chapter
end Arch
