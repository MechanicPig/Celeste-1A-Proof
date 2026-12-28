import Init
set_option maxHeartbeats 8000000
namespace Prism
-- Positive direction; the left statement follows under x ↦ 56-x.
-- Free here means no horizontal collision. A regular CJ needs a 3-pixel
-- probe; a free step above 180 necessarily moves at least three pixels.
theorem rejectTap (x z : Int) (near : x + 3 > 44)
    (move : z ≥ x+3) (wall : z ≤ 44) : False := by omega
theorem second (x0 x1 x2 : Int) (reach : x2 ≤ 44)
    (progress : x2 ≥ x1+3)
    (origin : (38 ≤ x0 ∧ x0+3 ≤ x1) ∨ x1 ≥ 41) : x2 = 44 := by omega
theorem noTwo (x0 x1 x2 : Int) (reach : x2 ≤ 44)
    (progress : x2 ≥ x1+4)
    (origin : (38 ≤ x0 ∧ x0+4 ≤ x1) ∨ x1 ≥ 41) : False := by omega
-- After the second update a new >180 free speed would require either a
-- free predecessor heading the same way or a fresh close-wall jump.
theorem noThree (x z : Int) (reach : z ≤ 44) (progress : z ≥ x+3)
    (source : x = 44 ∨ x + 3 > 44) : False := by omega

-- Six checks have happened. The horizon j=0 is next, j=1 the one after.
theorem fourth (paid j : Nat) (live : 6+j+1 ≤ paid+4) : 3+j ≤ paid := by omega
theorem value (paid j u : Nat) (live : 6+j+1 ≤ paid+4)
    (price : paid = 3 → u ≤ 280*6+1)
    (low : 4 ≤ paid → u ≤ 220*6+1) :
    u ≤ if j = 0 then 280*6+1 else 220*6+1 := by
  split <;> omega

-- No transfer of a common equation to a presumed actual state.
theorem lastTube (n h : Nat) (limit : n ≤ 27) (extra : h ≤ n) (fast : h ≤ 11)
  (tower : 97*10000 ≤ 10000 + 40001*h + 31670*(n-h)) : False := by omega
theorem returns (n : Nat) (v : 131*10000 ≤ 10000+40001*n) : 33 ≤ n := by omega
theorem coat {t : Nat} (e : t ≤ 6)
  (old : 105*1000 ≤ 15001*t) : False := by omega
theorem retariff {c a b n : Nat} (d : 3*37 ≤ c) (rise : 33 ≤ n)
   (branch : 7 ≤ a ∨ 28 ≤ b) :
   149 ≤ c+a+b+n-2 := by omega
theorem restart {n : Nat} (h : n > 83) : 150 ≤ n+28-2+40 := by omega

-- In terms of the first nonexcluded call D for the direct entrance.
def direct (D : Nat) := D+40
theorem invoice {D p : Nat} (early : D ≤ 109)
    (q : direct D ≤ p ∨ 150 ≤ p ∨ 149 ≤ p) : direct D ≤ p := by
  unfold direct at *
  omega
theorem total {D p x y z w k : Nat}
    (e : 120 ≤ p) (f : direct D ≤ x) (g : 207 ≤ y)
    (h : 105 ≤ z) (i : 128 ≤ w) (j : 708 ≤ k) :
    600+D+708 ≤ p+x+y+z+w+k := by
  unfold direct at f
  omega

#print axioms rejectTap
#print axioms second
#print axioms noTwo
#print axioms noThree
#print axioms fourth
#print axioms value
#print axioms lastTube
#print axioms returns
#print axioms coat
#print axioms retariff
#print axioms restart
#print axioms invoice
#print axioms total
end Prism
