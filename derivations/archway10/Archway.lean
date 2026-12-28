import Init
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000
namespace Archway

/- A last block exists even if the same gate was crossed arbitrarily
   many times. The index is for completed player updates. -/
theorem lastBlock (inside : Nat → Prop) (n : Nat)
    (start : ¬ inside 0) (fin : inside n) :
    ∃ a, a < n ∧ ¬ inside a ∧ ∀ k, a < k → k ≤ n → inside k := by
  induction n with
  | zero => exact False.elim (start fin)
  | succ n ih =>
    by_cases h : inside n
    · obtain ⟨a,ha,hb,hc⟩ := ih h
      refine ⟨a,by omega,hb,?_⟩
      intro k l r
      by_cases t : k = n+1
      · rw [t]; exact fin
      · exact hc k l (by omega)
    · exact ⟨n,by omega,h,fun k l r => by
        have t : k = n+1 := by omega
        rw [t]; exact fin⟩

theorem ascent (k p : Nat) (outside : k < p) (left : 46 ≤ p-k-1) :
    47 ≤ p-k := by omega
theorem divider (g g' : Nat) (before : g ≤ 2266)
    (after : 2267 ≤ g') (step : g' ≤ g+5) :
    2267 ≤ g' ∧ g' ≤ 2271 := by omega
theorem overlap (all a b c : Nat) (cost : a + b + c ≤ all + 2)
    (fall : 16 ≤ b) (high : 46 ≤ c) : a + 60 ≤ all := by omega
theorem wet (all b c : Nat) (cost : b + c ≤ all + 1)
    (high : 46 ≤ c) : b + 45 ≤ all := by omega

-- The time from first touch (inclusive) through second touch includes
-- all respawn decrements even with the optimistic within-read ordering.
theorem oneUse (p q n : Nat) (starts : 1 ≤ p) (clock : p + 150 ≤ q+1)
    (far : q+47 ≤ n) (short : n ≤ 169) : False := by omega
theorem relaxedUse (q n : Nat) (clock : 123 ≤ q)
    (far : q+47 ≤ n) (short : n ≤ 169) : False := by omega

/- The resource bit distinguishes two future languages. At a first
   relevant credit the non-taking alternative is still permitted. -/
def pick (unused need : Bool) : Bool := unused && need
theorem lease (u n : Bool) :
    (pick u n = true ↔ u = true ∧ n = true) := by
  cases u <;> cases n <;> decide
theorem noDouble (u a b : Bool) (taken : pick u a = true) :
    pick (u && !(pick u a)) b = false := by
  rw [taken]; cases u <;> cases b <;> decide

-- A t-indexed projection may be reused without equating residual times.
theorem survives (goal : Nat) (bad keep : Nat → Prop)
    (direct : ∀ i, i < goal → ¬keep i → bad (i+1))
    (merge : ∀ i, i < goal → bad i → bad (i+1))
    (alarm : ¬bad goal) : ∀ i, i < goal → keep i := by
  intro i lim
  apply Classical.byContradiction
  intro miss
  have persists : ∀ j, i < j → j ≤ goal → bad j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro a b
      by_cases eq : i=j
      · subst j; exact direct i lim miss
      · exact merge j (by omega) (ih (by omega) (by omega))
  exact alarm (persists _ lim (Nat.le_refl _))

theorem fullChain (allowed : Nat → Prop) (k : Nat) (root : allowed 0)
    (step : ∀ i, i < k → allowed i → allowed (i+1))
    (last : ¬ allowed k) : False := by
  have h : ∀ i, i ≤ k → allowed i := by
    intro i
    induction i with
    | zero => exact fun _ => root
    | succ j ih =>
      intro hj
      exact step j (by omega) (ih (by omega))
  exact last (h _ (Nat.le_refl _))
theorem complementary {X : Type} (A B R : X → Prop)
    (left : ∀ x, R x → A x) (right : ∀ x, R x → B x) :
    ∀ x, R x → A x ∧ B x := fun x h => ⟨left x h, right x h⟩

/- Horizontal last-deposit accounting for any number of visits before
   the first E, before W. Side changes from within the band are weak. -/
def roof (h : Nat) : Nat :=
  if 2141000 ≤ h then max h (min 2161000 (h + if 2154000 ≤ h then 7000 else 1000))
  else h
def step (h : Nat) : Nat := roof (max 2134000 h) + 4001
def hmax : Nat → Nat
  | 0 => 2134000
  | n+1 => step (hmax n)
theorem mono (a b : Nat) (e : a ≤ b) : step a ≤ step b := by
  unfold step roof
  repeat' split
  all_goals omega
theorem stay (a : Nat) : a ≤ step a := by
  unfold step roof
  split <;> omega
theorem envelope (h : Nat → Nat) (n : Nat)
    (first : h 0 ≤ 2134000)
    (update : ∀ i, i < n → h (i+1) ≤ step (h i)) : h n ≤ hmax n := by
  induction n with
  | zero => exact first
  | succ n ih =>
    have u := ih (fun i hi => update i (by omega))
    exact Nat.le_trans (update n (by omega)) (mono _ _ u)
theorem extra (a b : Nat) (le : a ≤ b) : hmax a ≤ hmax b := by
  induction b with
  | zero =>
    have t : a=0 := by omega
    rw [t]
    exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (stay _)
theorem dryLimit : hmax 11 = 2185006 := by decide
theorem notLive (a n : Nat) (hi : 2187000 ≤ a) (t : a ≤ hmax n) :
    11 < n := by
  by_cases h : 11 < n
  · exact h
  · have w := extra n 11 (by omega)
    have s := dryLimit
    omega
theorem oldV : 1813+50+33+1 < 1899 := by decide

-- Ledger. Cases are necessary charges, not proposed routes.
theorem direct (cost : Nat)
    (groups : 170 ≤ cost ∨ (∃ n, 144 ≤ n ∧ 26+n ≤ cost)) :
    210 ≤ cost+40 := by omega
theorem detour (cost : Nat)
    (groups : 210 ≤ cost ∨ 80+178 ≤ cost ∨ 111+102 ≤ cost) :
    210 ≤ cost := by omega
theorem sixWords (cost : Nat)
    (cases : 203 ≤ cost ∨ 203 ≤ cost ∨ 232 ≤ cost ∨ 228 ≤ cost ∨
      255 ≤ cost ∨ 232 ≤ cost) : 413 ≤ cost+210 := by omega
theorem after (fee : Nat) (east : 413 ≤ fee) :
    917 ≤ fee+169+288+47 := by omega
theorem route (g : Nat) (arms :
    917 ≤ g ∨ 939 ≤ g ∨ 1044 ≤ g ∨ 1079 ≤ g ∨ 1050 ≤ g ∨ 1229 ≤ g ∨ 1032 ≤ g ∨
    962 ≤ g ∨ 1007 ≤ g ∨ 1112 ≤ g ∨ 1015 ≤ g ∨ 986 ≤ g ∨ 1165 ≤ g ∨ 968 ≤ g) :
    2568 ≤ 1651+g := by omega
theorem receipt (n : Nat) (t : n ≤ 2886) (bound : n ≥ 2568) :
    43656 ≤ 17*n ∧ n < 2887 ∧ 2887-n ≤ 319 := by omega
theorem oldCase : 228+174=402 ∧ 203+min (26+133+40) 210=402 := by decide

#print axioms lastBlock
#print axioms ascent
#print axioms divider
#print axioms overlap
#print axioms wet
#print axioms oneUse
#print axioms relaxedUse
#print axioms lease
#print axioms noDouble
#print axioms survives
#print axioms fullChain
#print axioms complementary
#print axioms mono
#print axioms stay
#print axioms envelope
#print axioms extra
#print axioms dryLimit
#print axioms notLive
#print axioms oldV
#print axioms direct
#print axioms detour
#print axioms sixWords
#print axioms after
#print axioms route
#print axioms receipt
#print axioms oldCase
end Archway
