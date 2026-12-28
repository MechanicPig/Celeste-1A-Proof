import Init
namespace Channel

-- Sufficient cuts supplied by the geometry; no assumption of a fastest input.
theorem pad (start : Int) (h : start ≤ 1021+5) :
    max start (1028+4+1) = 1033 := by omega

theorem doorSlot (x d : Int) (east : x = 1324 ∨ x = 1308) (dist : -3 ≤ d ∧ d ≤ 3) :
    x+d ≥ 1321 ∨ x+d ≤ 1311 := by omega

theorem aperture (old bump : Int) (clamp : old ≤ 1226) (step : bump ≤ 5) :
    old + bump < 1232 := by omega

theorem wash (f center : Int) (onScreen : f < -1212) (h : center ≤ f) : center < -1208 := by
  omega

theorem drop (before after : Int) (h : before ≥ 1124) (m : after ≥ before - 5) (k : after ≤ 1123) :
    1119 ≤ after ∧ after ≤ 1123 := by omega

theorem runway (day g cost : Int) (a : 104 ≤ day) (b : day ≤ 107) (c : cost ≤ 107)
    (d : cost ≥ day) (e : min g 1221 ≤ 1123 + 8*(cost-day+1)) :
    g ≤ 1123 + 8*(107-day+1) ∧ g ≤ 1155 ∧ 1 ≤ cost-day+1 ∧ cost-day+1 ≤ 4 := by omega

theorem under (first last : Int) (h : first ≤ 1614+7+5)
    (k : last ≤ max first 1620 + 11 + 5) : last < 1644 := by omega

theorem edge (first : Int) (h : first ≤ 1617) : max first 1620 + 11 + 5 < 1644 := by
  omega

theorem body (x v u n : Int) (pin : x ≤ 1614)
    (recharge : v ≤ 372) (move : (u-1)*60000 ≤ 1001*v) (credit : n ≤ 5) :
    x+u+n ≤ 1626 := by omega

theorem again (v u : Int) (past : 100*v ≤ 148*(372+41+1)+100) (move : (u-1)*60000 ≤ 1001*v) :
    u ≤ 11 := by omega

theorem mul (z : Nat) : 1201^2*z*100 ≤ 148*1000^2*z ∧
    1201^3*z*100 ≤ 179*1000^3*z := by
  constructor
  · rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right z (by decide)
  · rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right z (by decide)

theorem series (n : Nat) :
    (n+1) * (n+2) = n*(n+1) + 2*(n+1) := by
  rw [Nat.add_comm n 2, Nat.mul_add, Nat.mul_comm (n+1) 2, Nat.mul_comm (n+1) n, Nat.add_comm]

theorem roll (hi lo fixed : Int) (a : hi ≥ 25+26+57) (b : lo ≥ 26+82) (c : fixed ≥ 108) :
    min fixed (min hi lo)+40 ≥ 148 := by omega

theorem rollback (b re : Int) (a : b ≥ 104) (r : re ≥ 26) : b+40+re ≥ 148 := by omega

theorem tours (n coin extra : Int) (h : n = 3 ∨ n = 4 ∨ n ≥ 5)
    (c : coin ≥ n*37 - 2) (e : extra ≥ 0)
    (f : n = 3 → extra ≥ 38+1) (g : n = 4 → extra ≥ 2) :
    coin+extra ≥ 148 := by omega

theorem relay (t u v : Int) (fast : t+u+min v 40 ≥ 168) :
    t+40+u+40+min (v+40+288) 368 ≥ 576 := by omega

theorem branch (delivery fromDoor : Int) (base : delivery ≥ 77) (cost : fromDoor ≥ 460) :
    delivery+40+fromDoor ≥ 577 := by omega

theorem joint (before after : Int) (h : before ≥ 148) (k : after ≥ 576) :
    before + after ≥ 724 := by omega

theorem clock (a b c d : Int) (h : a ≥ 738) (k : b ≥ 724)
    (east : c ≥ 755) (west : d ≥ 791) :
    1462 ≤ a+b ∧ 2217 ≤ a+b+min c d ∧ 2253 ≤ a+b+d := by omega

theorem finite : 2217*17 = 37689 ∧ 2253*17 = 38301 ∧ 2887-2217=670 ∧ 2253 < 2357 := by decide

#print axioms pad
#print axioms doorSlot
#print axioms aperture
#print axioms wash
#print axioms drop
#print axioms runway
#print axioms under
#print axioms edge
#print axioms body
#print axioms again
#print axioms mul
#print axioms series
#print axioms roll
#print axioms rollback
#print axioms tours
#print axioms relay
#print axioms branch
#print axioms joint
#print axioms clock
#print axioms finite
end Channel
