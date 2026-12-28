import Init
namespace LowStone

-- Screens of post-P contacts, t = translation before the sweep,
-- d = amount moved in this one coherent solid update.
def Cross (h t d : Nat) : Prop :=
  160 + t + h ≤ 232 ∧ 232 < 160 + t + d + h

theorem upright {t d : Nat} (step : t+d ≤ 61 ∨ (t=61 ∧ d=3) ∨ 64 ≤ t)
    (h : Cross 11 t d) : t = 61 ∧ d = 3 := by
  unfold Cross at h
  omega

theorem small {t d : Nat} (step : t+d ≤ 66 ∨ (t=66 ∧ d=3) ∨ 69 ≤ t)
    (h : Cross 6 t d) : t = 66 ∧ d = 3 := by
  unfold Cross at h
  omega

theorem before {y h t d : Nat} (foot : y ≤ 232)
    (head : 160+t+h ≤ y) (contact : 232 < 160+t+d+h)
    (step : (t+d ≤ 61 ∨ (t=61 ∧ d=3) ∨ (t=64 ∧ d=2) ∨ (t=66 ∧ d=3) ∨ 69 ≤ t))
    (shape : h = 6 ∨ h = 11) : y = 232 := by
  omega

theorem spike {x h : Nat} (column : 92 < x ∧ x < 116)
    (shape : h = 6 ∨ h = 11) :
    x+4 > 80 ∧ x < 120+4 ∧ 232-2 > 229 ∧ 232-h < 232 := by omega

theorem noGround {fatal down grounded : Prop}
    (alive : ¬ fatal) (hit : down → fatal) (read : grounded → down) : ¬ grounded :=
  fun g => alive (hit (read g))

theorem loose : 160+60+11 ≤ 231 ∧ 232 < 160+60+3+11 ∧ 231-2 ≤ 229 := by omega

#print axioms upright
#print axioms small
#print axioms before
#print axioms spike
#print axioms noGround
#print axioms loose
end LowStone
