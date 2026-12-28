import Init
namespace Mull

-- Coverage, not identification: the abstract path is allowed to have
-- witnesses which never have a matching concrete motion.
theorem backward {C : Type} (N : Nat) (q : Nat → C) (alive : Nat → C → Prop)
    (last : alive N (q N))
    (step : ∀ i, i < N → alive (i+1) (q (i+1)) → alive i (q i)) :
    ∀ i, i ≤ N → alive i (q i) := by
  have all : ∀ k, k ≤ N → alive (N-k) (q (N-k)) := by
    intro k
    induction k with
    | zero => intro _; simpa
    | succ k ih =>
      intro h
      apply step _ (by omega)
      rw [show N-(k+1)+1=N-k by omega]
      exact ih (by omega)
  intro i h
  have a := all (N-i) (by omega)
  rwa [show N-(N-i)=i by omega] at a

-- A real cheaper suffix, placed on the common clock, cannot disappear
-- from a refinement. No equal-value hypothesis on the concrete states.
theorem project {C A : Type} (R : C → A → Prop) (e : C → C → Prop)
    (step : Nat → A → A → Prop) (reached : Nat → A → Prop)
    (cover : ∀ t c d a, R c a → reached t a → e c d → ∃ b, step t a b ∧ R d b)
    (next : ∀ t a b, reached t a → step t a b → reached (t+1) b)
    (n : Nat) (p : Nat → C) (run : ∀ i, i < n → e (p i) (p (i+1)))
    (start : ∃ a, R (p 0) a ∧ reached 0 a) :
    ∀ i, i ≤ n → ∃ a, R (p i) a ∧ reached i a := by
  intro i
  induction i with
  | zero => exact fun _ => start
  | succ i ih =>
    intro h
    obtain ⟨a,ha,hu⟩ := ih (by omega)
    obtain ⟨b,hab,hb⟩ := cover _ _ _ _ ha hu (run i (by omega))
    exact ⟨b,hb,next _ _ _ hu hab⟩

theorem dominance (a b v v' : Nat) (faster : a < b)
    (replace : v' ≤ v) : a + v' < b + v := by omega
theorem earliest (a b n v : Nat) (early : a ≤ b)
    (denied : ¬ a+v ≤ n) : ¬ b+v ≤ n := by omega
theorem releases (d j k : Nat) (near : d ≤ 3)
    (first : 2 ≤ j) (also : 2 ≤ k) : d < j+k := by omega
theorem shallow (t : Nat) (drop : 22 ≤ t) (range : t ≤ 29) :
    2887+12*(29-t) < 3019 := by omega

-- Accept a claimed winner only if it was missing on all the
-- corresponding early/late reports, including U and non-standard routes.
theorem slat (t v : Nat)
    (old : t ≤ 22 → (70 ≤ t+v ∨ (19 ≤ t ∧ 50 < t-19+v)))
    (late : 23 ≤ t → t ≤ 29 → (46 < v ∨ (25 ≤ t ∧ 44 < v) ∨ (27 ≤ t ∧ 42 < v)))
    (later : 30 ≤ t → 40 ≤ v) : 110 ≤ t+40+v := by
  by_cases h : t ≤ 22
  · have := old h; omega
  by_cases u : t ≤ 29
  · have := late (by omega) u; omega
  · have := later (by omega); omega

theorem exact (A : Nat → Prop) (lower : ∀ t, A t → 110 ≤ t)
    (attain : A (17+40+53)) : A 110 ∧ ∀ n, A n → 2887 ≤ 2777+n := by
  constructor
  · exact attain
  intro n a
  have := lower n a
  omega

theorem terminal (v : Nat)
    (choice : 47 ≤ v ∨ 46 < v ∨ 59 ≤ v ∨ 65 ≤ v ∨ 74 ≤ v) :
    47 ≤ v := by omega

theorem global (fork e w : Nat) (pre : 1252 ≤ fork)
    (east : min (139+233+47) (min 435 484) ≤ e)
    (west : min (121+e) 567 ≤ w) :
    1671 ≤ fork+min e w ∧ 1792 ≤ fork+w ∧
    (2347 ≤ fork → 2887 ≤ fork+w) ∧ (2468 ≤ fork → 2887 ≤ fork+e) := by omega

theorem budget (b : Nat) (short : b+703 ≤ 1670 ∨ b+822 ≤ 1791) :
    b+20 ≤ 989 := by omega

theorem matched (a w b : Nat) (prior : a ≤ 2099)
    (detour : w+121 ≤ b) (price : 1979 ≤ w) : a < b := by omega

#print axioms backward
#print axioms project
#print axioms dominance
#print axioms earliest
#print axioms releases
#print axioms shallow
#print axioms slat
#print axioms exact
#print axioms terminal
#print axioms global
#print axioms budget
#print axioms matched
end Mull
