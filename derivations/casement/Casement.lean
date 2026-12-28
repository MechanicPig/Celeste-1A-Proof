import Init
namespace Casement
-- A code is the (reversed) list of integer pixel movements so far; a
-- read of a plate or gravity can depend on it and on the stage number.
abbrev Code := List Int
abbrev Pose := Code × Int
structure Rules where
  add : Code → Int → Int
  pix : Int → Int
  rem : Int → Int → Int
  addOrd : ∀ k a b, a ≤ b → add k a ≤ add k b
  pixOrd : ∀ a b, a ≤ b → pix a ≤ pix b
  remOrd : ∀ p a b, a ≤ b → rem p a ≤ rem p b

def tick (r : Rules) (s : Pose) : Pose :=
  let v := r.add s.1 s.2
  (r.pix v :: s.1, r.rem (r.pix v) v)
def fly (r : Rules) : Nat → Int → Pose
  | 0, x => ([],x)
  | n+1, x => tick r (fly r n x)

theorem layer (r : Rules) (l x h : Pose) (p : l.1 = x.1) (q : l.1 = h.1)
    (a : l.2 ≤ x.2) (b : x.2 ≤ h.2) (fixed : (tick r l).1 = (tick r h).1) :
    (tick r l).1 = (tick r x).1 ∧
    (tick r l).2 ≤ (tick r x).2 ∧ (tick r x).2 ≤ (tick r h).2 := by
  simp only [tick, List.cons.injEq, ←p, ←q] at fixed ⊢
  have la := r.addOrd l.1 _ _ a
  have ha := r.addOrd l.1 _ _ b
  have lp := r.pixOrd _ _ la
  have hp := r.pixOrd _ _ ha
  have edge := fixed.1
  have mid : r.pix (r.add l.1 l.2) = r.pix (r.add l.1 x.2) := by omega
  rw [←mid, ←edge]
  exact ⟨⟨rfl,True.intro⟩,r.remOrd _ _ _ la,r.remOrd _ _ _ ha⟩

theorem band (r : Rules) (l x h : Int) (a : l ≤ x) (b : x ≤ h) (n : Nat)
    (fixed : (fly r n l).1 = (fly r n h).1) :
    (fly r n l).1 = (fly r n x).1 ∧
    (fly r n l).2 ≤ (fly r n x).2 ∧ (fly r n x).2 ≤ (fly r n h).2 := by
  induction n with
  | zero => exact ⟨rfl,a,b⟩
  | succ n prev =>
    have e : (fly r n l).1 = (fly r n h).1 := (List.cons.inj fixed).2
    obtain ⟨px,al,bh⟩ := prev e
    exact layer r _ _ _ px e al bh fixed

-- Earlier reference-only donation to an exterior lift; corrected frame
-- cannot be before the ninth fast read in the hard tail.
theorem lateLip : 249831+3*1750000+8*4000000+11*10 < 37500000 := by decide
theorem needDrift : 30000 + (315+80)*1000+9 < (7*60000+14940) := by decide
theorem paid (n : Nat) (reload : 8 ≤ n) : 39 ≤ n+31 := by omega
theorem price (n : Nat) (lo : 31 ≤ n) (easy : Bool)
    (strict : easy = false → 31 < n)
    (hit : n ≤ if easy then 31 else 32) :
    7+n = if easy then 38 else 39 := by cases easy <;> simp_all <;> omega
theorem margin (x : Int) (l : -1056964608 ≤ x) (h : x ≤ 1056964608) :
    (-1056964608 ≤ x ∧ x ≤ -1042983285) ∨
    (-1042983284 ≤ x ∧ x ≤ 959549440) ∨
    (959549441 ≤ x ∧ x ≤ 1056964608) := by omega
theorem scale : 13981324+2002532725+97415168 = 2*1056964608+1 := by decide
theorem upper : 1048564656 - 1048564625 = 31 ∧
  1048609555-1048508890+1 = 100666 := by decide
#print axioms layer
#print axioms band
#print axioms lateLip
#print axioms needDrift
#print axioms paid
#print axioms price
#print axioms margin
#print axioms scale
#print axioms upper
end Casement
