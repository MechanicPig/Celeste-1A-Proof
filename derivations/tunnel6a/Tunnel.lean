import Init
namespace Tunnel

theorem lip (h : Int) (a : h = 6 ∨ h = 11) : -2 > (-3 : Int) ∧ -h < 0 := by omega

theorem downward (h p after : Int) (above : h ≥ 1124)
    (gate : p ≥ h ∨ p ≥ 1128) (exit : after ≤ 1123) : after < p := by omega

theorem roof (h : Int) (base : h ≤ 1216+24-6) (motion : Int) (rate : motion ≤ 5) :
    h+motion < 1240 := by omega

theorem earlyD (n g : Int) (h : n ≤ 14) (motion : g ≤ (1058+5+1)*1000+4001*n) :
    g < 1121000 := by omega

theorem costD (n gap : Int) (need : gap > 121+3*8+5*n) : 1248-gap+5*n+16 < 1121 := by omega

theorem terminal (day y : Int)
    (none : day ≤ 105 → day ≥ 101 ∧ y > 37+5*(107-day)) :
    day ≥ 101 ∧ (day ≥ 106 ∨ (day-1 ≥ 100 ∧ 1248-y < 1211-5*(107-day))) := by
  by_cases h' : day ≤ 105
  · have z := none h'
    exact ⟨z.1, Or.inr (by omega)⟩
  · exact ⟨by omega, Or.inl (by omega)⟩

theorem approach (t x n : Int) (already : t ≥ 101)
    (expected : x < 1211-5*(107-t)) (speed : n ≤ 106) :
    max x 1136 + 5*(n-t+1) < 1211 := by omega

theorem landing (t n : Int) (atDoor : t ≥ 106) (gain : n ≥ t+1) : n ≥ 107 := by omega

theorem complete (h : Int) (probe : h ≥ 1211) (pre : h ≤ 1210+5) : h ≤ 1215 := by omega

theorem train (x u : Int) (p : x ≤ 2023) (d : u ≤ 4)
    (endX : Int) (m : endX ≤ x + u*(32+6)) : endX < 2212 := by omega

theorem move (i : Nat) (n : i ≤ 4) : 148*(1124+41*i)*1001 < 32*60*1000*100 := by omega

theorem motor (d cost : Int) (b : cost = max 93 (91+d)) :
    max 106 (104+d) - cost ≥ 13 ∧ cost ≥ 93 := by omega

theorem vertical (d s : Int) (lamp : 168 ≤ max 93 (91+d) + s) :
    181 ≤ max 106 (104+d) + s := by omega

theorem late (t q : Int) (b : t ≥ 137) (c : q ≥ 59) : t+q ≥ 196 := by omega

theorem restart (t q : Int) (b : t ≥ 101) (c : q ≥ 70) : t+26+q ≥ 197 := by omega

theorem shore (s w high : Int) (start : s ≥ 107) (release : w ≥ s)
    (height : high ≤ 1215+5*(w-s)) : w ≥ 110 ∨ high ≤ 1225 := by omega

theorem cold (s : Int) (early : s ≥ 107) : min (s+67) (110+64) ≥ 174 := by omega

theorem bypass (s : Int) (age : s ≥ 101) : s+40+min (185+259+8) 460 ≥ 593 := by omega

theorem close (t u v : Int) (n : t+u+min v 40 ≥ 174) :
    t+u+80+min 368 (v+328) ≥ 582 := by omega

theorem total (a b c d e : Int) (first : a ≥ 738) (between : b ≥ 148)
    (t : c ≥ 582) (east : d ≥ 755) (west : e ≥ 791) :
    1468 ≤ a+b+c ∧ 2223 ≤ a+b+c+min d e ∧ 2259 ≤ a+b+c+e := by omega

theorem values : 2223*17=37791 ∧ 2259*17=38403 ∧ 2887-2223=664 ∧ 2259<2357 := by decide

#print axioms lip
#print axioms downward
#print axioms roof
#print axioms earlyD
#print axioms costD
#print axioms terminal
#print axioms approach
#print axioms landing
#print axioms complete
#print axioms train
#print axioms move
#print axioms motor
#print axioms vertical
#print axioms late
#print axioms restart
#print axioms shore
#print axioms cold
#print axioms bypass
#print axioms close
#print axioms total
#print axioms values
end Tunnel
