import Init
namespace Wafer

theorem shortSlot (g h : Int)
    (slot : 1856 ≤ g) (step : g ≤ h + 4) : 1850 < h := by omega

theorem noLanding (x y : Int)
    (side : 2536 ≤ x)
    (wall : x ≥ 2525 → y ≥ 1672)
    (bottom : y < 1672) : False := by omega

theorem noEarlyDrop (b F endY n : Int)
    (b0 : b ≤ 1000*F) (move : 1000*endY ≤ b + 4001*n)
    (hole : 115 ≤ endY) (bad : 1000*F + 4001*n < 115000) :
    False := by omega

theorem rightBound (x r n gain endX : Int)
    (pay : 72000 * (endX-x-7*n) ≤ gain)
    (short : gain ≤ r)
    (cut : r < 72000*(341-x-7*n))
    (success : 341 ≤ endX) : False := by omega

-- No uniqueness of the represented state is part of this argument.
inductive Carries (α : Type) (step : α → α → Prop) (mark : α → Prop) : α → Prop where
  | finish {s} : mark s → Carries α step mark s
  | move {s t} : step s t → Carries α step mark t → Carries α step mark s

theorem necessary {α : Type} (step : α → α → Prop) (finish chosen : α → Prop)
    (goal : ∀ s, finish s → chosen s)
    (edge : ∀ s t, step s t → chosen t → chosen s) {p}
    (path : Carries α step finish p) : chosen p := by
  induction path with
  | finish g => exact goal _ g
  | move e _ h => exact edge _ _ e h

theorem prefixAlive (k n : Nat) (live : Nat → Prop)
    (small : k ≤ 46) (covers : 48 ≤ n) (test : ∀ j, j ≤ n → live j) :
    live k := by apply test; omega

theorem layers (a b c d : Prop)
    (go : a) (ab : a → b) (bc : b → c) (cd : c → d) (reject : ¬d) : False :=
    reject (cd (bc (ab go)))

theorem tariff (west tower drop next fin : Int)
    (w : 256 ≤ west) (r : 56 ≤ tower) (d : 47 ≤ drop)
    (n : 10 ≤ next) (f : 29 ≤ fin) :
    668 ≤ west+30+tower+drop+next+fin+6*40 := by omega

#print axioms shortSlot
#print axioms noLanding
#print axioms noEarlyDrop
#print axioms rightBound
#print axioms necessary
#print axioms prefixAlive
#print axioms layers
#print axioms tariff
end Wafer
