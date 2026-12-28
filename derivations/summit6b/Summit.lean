import Init
namespace Summit

theorem split (s w : Int) (start : s ≥ 107) (height : w ≥ s)
    (h : w ≤ s+2 → s+67 < 181) (k : w ≥ s+3 → w+64 < 181) :
    s ≤ 113 ∧ w ≤ 116 := by omega

theorem signed (t s w : Int) (a : t ≥ 101) (b : s ≥ t) (c : w ≥ s)
    (d : w ≤ 116) : 0 ≤ s-t ∧ s-t ≤ 15 ∧ w-t ≤ 15 := by omega

theorem cap (u n : Int) (v : u ≤ 1124) (m : n ≤ 16) :
    179 * (u+41*n) < 3200*100 := by omega

theorem noCar (r up : Int) (contact : r ≥ 101) (cold : up ≥ r+15) :
    up+67 ≥ 183 := by omega

theorem strip (n x : Int) (a : n ≤ 9) (z : x*1000 ≤ 1216000+4001*n) :
    x ≤ 1216+4*n ∧ x ≤ 1252 := by omega

theorem gift (n g : Int) (a : 0 ≤ n) (h : n ≤ 9)
    (b : 1211 ≤ g) (c : g ≤ 1216+4*n) :
    ∃ j : Int, 0 ≤ j ∧ j ≤ n ∧ j ≤ 9 ∧
      ((j = 0 ∧ g ≤ 1216) ∨ (0 < j ∧ 1217+4*(j-1) ≤ g ∧ g ≤ 1216+4*j)) := by
  by_cases l : g ≤ 1216
  · exact ⟨0, by omega⟩
  · exact ⟨(g-1213)/4, by omega⟩

theorem noLedge (days h : Int) (s : days ≤ 9) (p : h ≤ 1216+4*days) :
    h+11 < 1264 ∧ h < 1269 := by omega

theorem extra (t h : Int) (h0 : t ≥ 0)
    (move : Int) (w : move ≤ 240) (k : (h-t-1)*60000 ≤ 1001*move) :
    h ≤ t+5 ∧ 0 ≤ t := by omega

theorem upper (h : Int) (q : h ≤ 1376) : h+5 ≤ 1381 := by omega

theorem column (x y : Int) (atLeast : 341 ≤ x) (probe : x ≤ 650)
    (low : 1299 ≤ y) (high : y ≤ 1375) :
    2328 ≤ 1984+x+8 ∧ 1984+x+8 < 2648 ∧
    1276*2 < 2*y+6 ∧ 2*y+11 < 1456*2 := by omega

theorem dated (t u v j : Int) (start : t ≥ 107+j) (cost : j+u+min v 40 ≥ 74) :
    t+u+min v 40 ≥ 181 := by omega

theorem late (u v : Int) (h : u ≥ 54) (c : v ≥ 20) :
    u+min v 40 ≥ 74 := by omega

theorem combined (t u v : Int) (n : t+u+min v 40 ≥ 181) :
    t+u+80+min (v+328) 368 ≥ 589 := by omega

theorem pre (a b c : Int) (h : a ≥ 738) (k : b ≥ 148)
    (j : c ≥ min 589 593) : 1475 ≤ a+b+c := by omega

theorem chapter (n : Int) (h : n ≥ 1475) :
    n+755 ≥ 2230 ∧ n+791 ≥ 2266 := by omega

theorem fixed : 2230*17=37910 ∧ 2266*17=38522 ∧ 2887-2230=657 ∧ 2266<2357 := by decide

#print axioms split
#print axioms signed
#print axioms cap
#print axioms noCar
#print axioms strip
#print axioms gift
#print axioms noLedge
#print axioms extra
#print axioms upper
#print axioms column
#print axioms dated
#print axioms late
#print axioms combined
#print axioms pre
#print axioms chapter
#print axioms fixed
end Summit
