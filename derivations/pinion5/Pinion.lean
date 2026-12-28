import Init
set_option maxHeartbeats 9000000
namespace Pinion
-- A nonzero motor phase cannot be used before the eighth pass.
theorem launch (a t i : Nat) (hit : 19 ≤ a) (pos : 0 < i)
    (paid : a + 7 + i ≤ t) : 21 ≤ t - 6 ∧ i + 20 ≤ t - 6 := by omega
theorem rebuild (a t i : Nat) (hit : 15 ≤ a) (pos : 0 < i)
    (paid : a + 7 + i ≤ t) : 14 ≤ t - 9 ∧ i + 13 ≤ t - 9 := by omega
theorem sameDay (j n x : Nat) (base : 27 ≤ j) (atMost : j ≤ n) (cost : x ≤ j) :
    (n-j=n-6-(j-6)) ∧ ((j-x)+x=j) ∧ (n-6-(j-6)+(j-6)=n-6) := by omega
theorem slid (u t : Nat) (a : 27 ≤ u) (b : u ≤ t) (c : t ≤ 93) :
    21 ≤ u-6 ∧ u-6 ≤ t-6 ∧ t-6 ≤ 87 := by omega
theorem lag (u t : Nat) (a : 23 ≤ u) (b : u ≤ t) (c : t ≤ 70) :
    14 ≤ u-9 ∧ u-9 ≤ t-9 ∧ t-9 ≤ 61 := by omega
theorem fast (n u m : Nat) (capacity : m ≤ 10*(u+1)) (place : m+u ≤ n) :
    4001*m + 3000*(n-u-m) ≤ 3000*(n-u)+1001*min (n-u) (10*u+10) := by omega
theorem reaches (target current cash : Nat) (must : target ≤ current+cash) :
    target-cash ≤ current := by omega
theorem collision (g c h a : Nat) (press : c*1000+9940 ≤ a)
    (lower : a ≤ h) (upper : h ≤ g*1000+1000) : c+8 < g := by omega
theorem gate (x t : Nat) (cost : 36+x ≤ t+1) (budget : t≤94) :
    x ≤ 59 := by omega
theorem box (r t : Nat) (a : 15 ≤ r) (b : r ≤ t)
    (later : t ≤ 70) : t-r ≤ 55 := by omega
theorem direct (d k : Nat) (cost : 87 < d-6 ∨ 94 < d) (fee : d+40 ≤ k) :
    134 ≤ k := by omega
theorem respawn (d k : Nat) (cost : 61 < d-9) (fee : d+40+28 ≤ k+2) :
    137 ≤ k := by omega
theorem detour (k d : Nat) (z : 17 < d)
   (u : d+120 ≤ k+2 ∨ 4*37 ≤ k) : 136 ≤ k := by omega
theorem room (d : Nat) (v : 134 ≤ d ∨ 137 ≤ d ∨ 136 ≤ d) : 134 ≤ d := by omega
theorem bill (p y m k : Nat) (a : 604 ≤ p) (b : 134 ≤ y) (c : 708 ≤ m)
    (d : p+y+m+755 ≤ k ∨ p+y+m+791 ≤ k) : 2201 ≤ k := by omega

#print axioms launch
#print axioms rebuild
#print axioms sameDay
#print axioms slid
#print axioms lag
#print axioms fast
#print axioms reaches
#print axioms collision
#print axioms gate
#print axioms box
#print axioms direct
#print axioms respawn
#print axioms detour
#print axioms room
#print axioms bill
end Pinion
