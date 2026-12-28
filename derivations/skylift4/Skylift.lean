
import Init
set_option maxHeartbeats 8000000
namespace Skylift
-- Right retention is first checked in 4 after the camera zeroes X.
theorem inlet (x t : Int) (p : x+3 ≥ 292) (z : t=x-240) : t ≥ 49 := by omega
theorem stay1 (x y z : Int) (a : x ≥ 49) (b : y ≥ x+3) (c : z ≥ y+3)
    (f : z ≤ 52) : False := by omega
theorem narrow (i j v : Nat) (age : 6+j+1 ≤ i+4) (cap : 3 ≤ i → v ≤ 220*6+1) :
    v ≤ 1321 := by omega
theorem noReturn (a b t : Nat) (h : a ≥ 12) (lag : b ≥ a+6) (window : t ≤ 72) :
    t < b+30+30 := by omega
theorem early (n : Nat) (travel : 69*10000 ≤ 10000 + n*50001) :
   12 ≤ n := by omega
theorem reserve (f b : Int) (occ : f ≤ 63) (span : b ≤ f+8) : b < 72 := by omega
theorem first (f b : Int) (occ : f ≤ 71) (span : b ≤ f+8) : b < 80 := by omega
theorem lateral (x p : Int) (stop : x ≤ 97) (move : p ≤ x+4+5+1) : p+4 < 112 := by omega
theorem swing (n : Nat) (v : 868500 ≤ 3600*n) : 242 ≤ n := by omega
theorem impact (f : Int) (lo : 89 ≤ f) (hi : f ≤ 106) :
    (80 ≤ f-7 ∧ f-7 < 96) ∨ (80 ≤ f-11 ∧ f-11 < 96) := by omega
-- Correct directional implication for an inverse charge. A successful
-- continuation of remaining length r can never be below the threshold.
theorem receipt {H B d : Nat}
   (blocks : H < B → ¬(d ≤ 27))
   (q : d ≤ 27) : B ≤ H := by omega
theorem simulate {t h c p n : Nat} (early : t ≤ h)
    (e : c ≤ p) (g : h+p ≤ n) : t+c ≤ n := by omega
theorem debounce {s t r : Nat} (a : 6 ≤ s) (j : s+r ≤ t) :
    6+r ≤ t := by omega
theorem amount {d k : Nat}
    (b : 65 ≤ d ∧ d+40 ≤ k ∨ 55 < d ∧ d+28+40 ≤ k+2 ∨ 37*3 ≤ k) :
    105 ≤ k := by omega
theorem joint {g r h e l : Nat} (a : 386 ≤ g) (b : 105 ≤ r)
    (c : 113 ≤ h) (d : 128 ≤ e) (x : 708 ≤ l) : 1440 ≤ g+r+h+e+l := by omega
theorem all {p n : Nat} (h : 1440 ≤ p) (b : p+755 ≤ n ∨ p+791 ≤ n) : 2195 ≤ n := by omega

#print axioms inlet
#print axioms stay1
#print axioms narrow
#print axioms noReturn
#print axioms early
#print axioms reserve
#print axioms first
#print axioms lateral
#print axioms swing
#print axioms impact
#print axioms receipt
#print axioms simulate
#print axioms debounce
#print axioms amount
#print axioms joint
#print axioms all
end Skylift
