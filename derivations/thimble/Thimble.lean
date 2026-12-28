import Init
namespace Thimble

-- Layer induction under two different events: reaching a goal and
-- reaching a proven exclusion. No value-equivalence between cells.
theorem byLayer {S : Type} (step : S → S → Prop) (layer : Nat → S → Prop)
    (win : S → Prop) (excluded : Nat → S → Prop) (path : Nat → S) (n : Nat)
    (root : layer 0 (path 0))
    (extend : ∀ t s u, layer t s → step s u → win u ∨ excluded (t+1) u ∨ layer (t+1) u)
    (steps : ∀ t, step (path t) (path (t+1)))
    (ok : ∀ t, t ≤ n → ¬ excluded t (path t)) :
    (∃ i, i ≤ n ∧ win (path i)) ∨ layer n (path n) := by
  induction n with
  | zero => exact Or.inr root
  | succ n ih =>
    rcases ih (fun i h => ok i (by omega)) with ⟨i,hi,h⟩|h
    · exact Or.inl ⟨i,by omega,h⟩
    · rcases extend _ _ _ h (steps n) with k|k|k
      · exact Or.inl ⟨n+1,by omega,k⟩
      · exact False.elim (ok _ (by omega) k)
      · exact Or.inr k

theorem credit (u v w x : Int) (a : u ≤ v) (b : w ≤ x) :
    min 1000 (u+w) ≤ min 1000 (v+x) := by omega
theorem remaining (t last n budget : Nat) (a : t < last)
    (b : last+45 ≤ n) (c : n ≤ budget) : t+46 ≤ budget := by omega
theorem carry (x age : Nat) (a : age ≤ 11) (b : x = age+1) :
    x ≤ 12 ∧ x+16 > x ∧ x+16 ≤ 28 := by omega
theorem water (x y : Int) (left : 3920 < x+4) (right : x-4 < 3936)
    (under : -2328 < y) (above : y-11 < -2312) :
    3917 ≤ x ∧ x ≤ 3939 ∧ -2327 ≤ y ∧ y ≤ -2302 := by omega
theorem reset (t : Nat) (h : 76 ≤ t) : 127 ≤ 28-2+t+45 := by omega
theorem ten (n : Nat) (a : n ≥ 127+40 ∨ n ≥ 28-2+76+45+40 ∨ n ≥ 74+102) :
    167 ≤ n := by omega
theorem cold (n : Nat) (a : n ≥ 130+40 ∨ n ≥ 28-2+76+45+40 ∨ n ≥ 74+102) :
    170 ≤ n := by omega
theorem localCold (r t : Nat) (a : 170+273+47 ≤ r ∨ 170+8*37+30 ≤ r ∨ 8*37+225 ≤ r)
    (b : t ≥ 2397) : r ≥ 490 ∧ t+r ≥ 2887 := by omega
theorem rock (contact : Nat) (t : 23 ≤ contact) : 36 ≤ contact+13 := by omega
theorem nonpure (q : Nat) (short : q ≤ 16) : 2734+3*q < 2794 := by omega

-- q is inclusive of the last passage; k is the 12a sensor date.
theorem seam (q k l f : Nat) (time : l ≥ 34+q) (arch : l ≥ 37)
    (fall : q ≥ 17 ∨ f ≤ 2734+3*q ∨ 1000*f+4001 ≤ 2731000+4001*q)
    (kpos : k ≥ 1)
    (sensor : k ≥ 15 ∨
     (k ≤ 10 ∧ 2797000 ≤ 1000*max 2744 (f+1)+4001*k) ∨
     (10 < k ∧ k ≤ 14 ∧ 2797000 ≤ 1000*max 2744 (f+1)+40010+3170*(k-10))) :
    90 ≤ l+k+38 := by omega
theorem sideReset (a b : Nat) (h : (a ≥ 37 ∧ b ≥ 54) ∨ (a ≥ 55 ∧ b ≥ 39)) :
    90 ≤ a+b := by omega
theorem upper (t : Nat)
    (a : t ≥ 103+90+80 ∨ t ≥ 103+185 ∨ t ≥ 80+57+56+80) :
    273 ≤ t := by omega
theorem westMotion (t : Nat) (h : t ≤ 22) :
    2216+16+2*12+6*t+21 < 2411 := by omega
theorem westSensor (t : Nat) (h : 2470 ≤ 2434+6*t) : 6 ≤ t := by omega
theorem westDoor (n : Nat) (b : n ≤ 11) : 2434+6*n < 2511 := by omega
theorem westTape (n : Nat) (h : n ≥ 4*37 ∨ n ≥ 23+12+80) : 115 ≤ n := by omega
theorem east (r : Nat)
    (h : 167+273+47 ≤ r ∨ 167+8*37+30 ≤ r ∨ 8*37+225 ≤ r) :
    487 ≤ r := by omega
theorem west (r : Nat) (h : r ≥ 121+487 ∨ r ≥ 115+148+345) : r ≥ 608 := by omega
theorem aggregate (n : Nat) (h : n ≥ 1355+487 ∨ n ≥ 1359+608) : 1842 ≤ n := by omega
theorem reject (n : Nat) (h : n ≥ 1842) (u : n ≤ 2887) :
    31314 ≤ 17*n ∧ 17*n ≤ 49079 ∧ 2887-1842 = 1045 := by omega
theorem deadline (n t : Nat)
    (h : t ≥ 2400 ∧ n ≥ t+487 ∨ t ≥ 2279 ∧ n ≥ t+608) : 2887 ≤ n := by omega

#print axioms byLayer
#print axioms credit
#print axioms remaining
#print axioms carry
#print axioms water
#print axioms reset
#print axioms ten
#print axioms cold
#print axioms localCold
#print axioms rock
#print axioms nonpure
#print axioms seam
#print axioms sideReset
#print axioms upper
#print axioms westMotion
#print axioms westSensor
#print axioms westDoor
#print axioms westTape
#print axioms east
#print axioms west
#print axioms aggregate
#print axioms reject
#print axioms deadline
end Thimble
