
import Init
set_option maxHeartbeats 8000000
namespace Shatter
-- H free travel below the per-board threshold; four-column body + side check.
theorem localH (x q p : Int) (d : x-11 ≤ q ∧ q ≤ x+11)
    (body : q-5 ≤ p ∧ p ≤ q+5) : x-16 ≤ p ∧ p ≤ x+16 := by omega
-- All preparations and vertical moves fit even if a collision performs
-- its additional built-in positional correction in this stage.
theorem localV (f c z : Int) (probe : f-10 ≤ c ∧ c ≤ f+9)
    (body : c-11 ≤ z ∧ z ≤ c+1) : f-22 ≤ z ∧ z ≤ f+10 := by omega
theorem discharge (A W d t : Nat) (e : min A W ≤ d) (hr : d ≤ t) :
    min A W ≤ t := by omega
theorem onsets :
    [min (min (29+12) (29+59)) (min (21+12) (20+59)),
     min (min (34+12) (33+59)) (min (26+12) (23+59)),
     min (min (41+12) (35+59)) (min (32+12) (26+59)),
     min (min (54+12) (46+59)) (min (46+12) (38+59))] = [33,38,44,58] := by decide
theorem right (x : Int) (close : x+6 ≥ 196) : x-136 ≥ 54 := by omega
theorem left (x : Int) (close : x-6 ≤ 172) : x-136 ≤ 42 := by omega
theorem late (n : Nat) (d : 57000 ≤ 4001*n) : 15 ≤ n := by omega
theorem leave (n : Nat) (p : 154*10000 ≤ 10000+40001*n) : 39 ≤ n := by omega
theorem different {d t p : Nat} (e : d ≤ 88)
  (route : (d ≤ t ∧ t+40 ≤ p) ∨ (61 < t ∧ 28+t+40 ≤ p+2) ∨
           (39 ≤ t ∧ 3*37+t ≤ p+2)) :
   d+40 ≤ p := by omega
theorem whole {d x y z a b : Nat}
    (opening : 386 ≤ x) (ride : 95 ≤ y) (drop : d+40 ≤ z)
    (rest : 128 ≤ a) (middle : 708 ≤ b) :
    1357+d ≤ x+y+z+a+b := by omega
theorem finalE {d g t : Nat} (h : 1357+d ≤ g) (e : g+755 ≤ t) :
    2112+d ≤ t := by omega
theorem finalW {d g t : Nat} (h : 1357+d ≤ g) (e : g+791 ≤ t) :
    2148+d ≤ t := by omega

#print axioms localH
#print axioms localV
#print axioms discharge
#print axioms onsets
#print axioms right
#print axioms left
#print axioms late
#print axioms leave
#print axioms different
#print axioms whole
#print axioms finalE
#print axioms finalW
end Shatter
