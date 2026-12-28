import Init
namespace Notch
-- Prices at the same place with the end of the chapter (or 7)
-- supplying lower bounds and the common starting instant upper bounds.
theorem allowed (p a endDay : Int) (first : p-973 ≤ a-973)
    (last : 2887-p ≤ endDay-a) : 2887-endDay+a ≤ p ∧ p ≤ a := by omega
theorem needThree (p q r : Int)
    (left : p-973 ≤ 1003-973)
    (base1 : q-973 ≤ 1007-973) (base2 : 2887-q ≤ 2887-1007)
    (right : 2887-r ≤ 2890-1011) :
    p < q ∧ q = 1007 ∧ q < r := by omega
theorem shortLeg (a b : Int) (ha : a = 1011) (hb : b = 1180) :
    b-a < 1177-1007 := by omega
theorem width (l r : Int) (a : l ≤ 984) (b : 1177 ≤ r) :
    153 ≤ r-l-40 := by omega
theorem realWidth (l r : Int) (a : l ≤ 985) (b : 1176 ≤ r) :
    151 ≤ r-l-40 := by omega
-- An earliest pulse can be rejected by a later counterexample, and
-- there may be many possible arrivals per invoice.
theorem telescopes (a h r f p q : Int) (i : p-973 ≤ a-973)
    (j : 1177-p ≤ h-a) (k : q-1177 ≤ r-h) (l : 1438-q ≤ f-r) :
    1438-973 ≤ f-973 := by omega
theorem dominated (x y w : Int) (h : x ≤ y) : x+w ≤ y+w := by omega
theorem firstThreshold {I : Type} (U : I → Int) (early : Int)
    (seen : ∀ i, early ≥ U i) (h : Int) (later : early < h) :
    ∀ i, U i < h := by intro i; have := seen i; omega
theorem interceptionCheck :
    33-19 = 14 ∧ 597805 > 1660*360+180 ∧
    599755 > 1664*360+180 ∧ 600046 > 1664*360+180 ∧
    596803+1018 > 1660*360+180 ∧
    1127500-13*4001+4001+(4001-2829) > 1080500 := by decide
theorem inverseGuard (x v : Int) (a : x+5 < 17100) (bound : v ≤ x)
    (admitBound : 17100 ≤ v+5) : False := by omega
#print axioms allowed
#print axioms needThree
#print axioms shortLeg
#print axioms width
#print axioms realWidth
#print axioms telescopes
#print axioms dominated
#print axioms firstThreshold
#print axioms interceptionCheck
#print axioms inverseGuard
end Notch
