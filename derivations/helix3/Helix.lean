
import Init
set_option maxHeartbeats 8000000
namespace Helix
-- A run of large horizontal free displacements in a 24-column uniform
-- throat. Harmless preparatory pauses can be discounted explicitly.
theorem packed (s f n : Nat) (len : n = s+f) (short : f ≤ 1)
    (width : 4*s ≤ 24) : n ≤ 7 := by omega
theorem packedFast (s : Nat) (width : 3*s ≤ 24) : s ≤ 8 := by omega
theorem gap240 (x z : Int) (inside : z ≤ 300)
    (probe : x + 3 > 300) (motion : z ≥ x+4) : False := by omega
theorem gap180 (x z : Int) (inside : z ≤ 300)
    (probe : x + 3 > 300) (motion : z ≥ x+3) : False := by omega
theorem cash (n t : Nat) (h : n ≥ 28) (j : n ≤ t + 3) : 25 ≤ t := by omega
theorem fromCash (t a b : Nat) (h : 25 ≤ t) (old : t = b+1)
    (supply : b ≤ 9+a) (steps : a ≤ 7) : False := by omega
theorem rapidCash (d t : Nat) (earliest : d ≥ 98) (j : d ≤ t + 3) :
    95 ≤ t := by omega
theorem rapidFree (t a : Nat) (h : 95 ≤ t) (supply : t ≤ 83+a)
    (steps : a ≤ 8) : False := by omega
theorem cursor (d e : Nat) (gate : 98 ≤ e)
    (cost : d ≤ 99) : d ≤ e+1 ∧ e-1 ≥ 97 := by omega
theorem arrives (t p : Nat) (tall : 154*10000 ≤ 10000+t*40001)
    (across : 3*37+t ≤ p+2) : 148 ≤ p := by omega
theorem reset (a : Nat) (closed : 71 < a) :
    138 ≤ 28+a+40-2 := by omega
theorem second (d p : Nat)
    (exp : 100 ≤ d) (third : 86+40 ≤ p) :
    266 ≤ d+40+p := by omega
theorem receipt (a b : Nat) (e : (138 ≤ a ∧ 128 ≤ b) ∨ (140 ≤ a ∧ 126 ≤ b)) :
    266 ≤ a+b := by omega
theorem novelty (b : Nat) (v : 138 ≤ b ∨ 148 ≤ b) : 128 ≤ b := by omega
theorem passage {s t u v w r p : Nat}
    (e : 120 ≤ s) (k : 266 ≤ t+u) (d : 95 ≤ v) (a : 105 ≤ w)
    (c : 128 ≤ r) (g : 708 ≤ p) : 1422 ≤ s+t+u+v+w+r+p := by omega
theorem heads {n a : Nat} (e : 1422 ≤ n)
    (b : n+755 ≤ a ∨ n+791 ≤ a) : 2177 ≤ a := by omega

#print axioms packed
#print axioms packedFast
#print axioms gap240
#print axioms gap180
#print axioms cash
#print axioms fromCash
#print axioms rapidCash
#print axioms rapidFree
#print axioms cursor
#print axioms arrives
#print axioms reset
#print axioms second
#print axioms receipt
#print axioms novelty
#print axioms passage
#print axioms heads
end Helix
