import Init
namespace Elbow

-- Population cover on real executions; hidden coordinates may be kept in S.
-- 'old' and 'delta' denote concretizations, not tapes nor reachable sets.
-- pay t is the set of all continuing clients on day t, after pricing any exits.
theorem subtract {S : Type} (src old delta pay : Nat → S → Prop)
    (move : Nat → S → S → Prop)
    (root : ∀ x, pay 0 x → src 0 x)
    (inject : ∀ t x, src t x → old t x ∨ delta t x)
    (step : ∀ t y, pay (t+1) y → src (t+1) y ∨ ∃ x, pay t x ∧ move t x y)
    (closed : ∀ t x y, old t x → move t x y → old (t+1) y)
    (diff : ∀ t x y, delta t x → move t x y → old (t+1) y ∨ delta (t+1) y) :
    ∀ t x, pay t x → old t x ∨ delta t x := by
  intro t
  induction t with
  | zero => intro x hx; exact inject 0 x (root x hx)
  | succ t ih =>
      intro y hy
      rcases step t y hy with u | ⟨x,hx,xy⟩
      · exact inject (t+1) y u
      · rcases ih x hx with z | z
        · exact .inl (closed t x y z xy)
        · exact diff t x y z xy

-- Different keys are allowed to have different numbers of resource fields.
theorem upper {I : Type} (a b z : I → Nat)
    (dominates : ∀ i, a i ≤ b i) (holds : ∀ i, z i ≤ a i) :
    ∀ i, z i ≤ b i :=
  fun i => Nat.le_trans (holds i) (dominates i)

theorem absorb {S : Type} (old delta pay : Nat → S → Prop)
    (move : Nat → S → S → Prop)
    (covered : ∀ x, pay 117 x → old 117 x ∨ delta 117 x)
    (finished : ∀ x, ¬delta 117 x)
    (after : ∀ t y, t ≥ 117 → pay (t+1) y → ∃ x, pay t x ∧ move t x y)
    (closed : ∀ t x y, old t x → move t x y → old (t+1) y) :
    ∀ n x, pay (117+n) x → old (117+n) x := by
  intro n
  induction n with
  | zero =>
      intro x hx
      rcases covered x hx with ht | hf
      · exact ht
      · exact False.elim (finished x hf)
  | succ n ih =>
      intro y hy
      obtain ⟨x,hx,h⟩ := after (117+n) y (by omega) hy
      exact closed (117+n) x y (ih x hx) h

-- Before the D column, a high read loses at most five, otherwise eight.
theorem fall (g : Nat → Nat) (start : 1123 ≤ g 0)
    (high : ∀ i, i < 8 → 1084 ≤ g i → g i ≤ g (i+1) + 5)
    (general : ∀ i, i < 11 → g i ≤ g (i+1) + 8) :
    ∀ i, i ≤ 11 → 1058 < g i := by
  have early : ∀ i, i ≤ 8 → 1123 ≤ g i + 5*i := by
    intro i
    induction i with
    | zero => intro _; exact start
    | succ i ih =>
        intro il
        have hu := ih (by omega)
        have hd := high i (by omega) (by omega)
        omega
  have all : ∀ i, i ≤ 11 → 1147 ≤ g i + 8*i ∨ i ≤ 8 := by
    intro i
    induction i with
    | zero => intro _; exact .inr (by decide)
    | succ i ih =>
        intro il
        have h := ih (by omega)
        have hd := general i (by omega)
        by_cases h8 : i ≤ 8
        · have he := early i h8
          omega
        · omega
  intro i hi
  rcases all i hi with h | h
  · omega
  · have he := early i h
    omega

theorem high (h g t : Nat) (u : 1198 ≤ h) (v : 85 ≤ t)
    (d : h ≤ g + 8*(93-t)) : 1123 < g := by omega

theorem split (t u v k : Nat) (charge : 168 ≤ t + u + min v 40)
    (late : min 368 (v + 40 + 288) ≤ k) :
    708 ≤ 92 + 40 + t + u + 80 + k := by omega

theorem transfer (p a b : Nat) (fee : 132 ≤ p)
    (rest : 168 + 120 + 288 ≤ a ∨ 77 + 40 + 460 ≤ a)
    (middle : p+a ≤ b) : 708 ≤ b := by omega

theorem deep (p m : Nat) (history : (38 + 5*37 - 2 ≤ p ∨ 6*37 - 2 ≤ p))
    (suffix : p + 11 + 19 + 40 + 420 ≤ m) : 710 ≤ m := by omega

theorem chapter (a b c : Nat) (front : 663 ≤ a) (mid : 708 ≤ b)
    (tail : 710 ≤ c) : 2081 ≤ a+b+c := by omega

theorem check : 2081*17=35377 ∧ 2162*17=36754 ∧ 2887-2081=806 ∧
    3*(84083512+615136)<262825093 := by decide

#print axioms subtract
#print axioms upper
#print axioms absorb
#print axioms fall
#print axioms high
#print axioms split
#print axioms transfer
#print axioms deep
#print axioms chapter
#print axioms check
end Elbow
