import Init
namespace Passage

-- Fix one true, successful suffix, relabelled from its own insertion date.
-- N+1 updates: keys 0..N and then a success edge.  Earlier keys may
-- contain unrelated states: no backward-realizability hypothesis.
structure Coupling (N : Nat) (parent forward live : Nat → Prop)
    (hit : Prop) : Prop where
  seed : parent 0 → forward 0
  step : ∀ t, t < N → forward t → parent (t+1) → forward (t+1)
  terminal : forward N → hit
  last : forward N → live N
  prior : ∀ t, t < N → forward t → live (t+1) → live t

theorem reverseMask {N : Nat} {p f b : Nat → Prop} {hit : Prop}
    (c : Coupling N p f b hit) (previous : ∀ i, i ≤ N → p i) :
    hit ∧ (∀ i, i ≤ N → b i) := by
  have seen : ∀ i, i ≤ N → f i := by
    intro i
    induction i with
    | zero => exact fun w => c.seed (previous 0 w)
    | succ t ih =>
      intro h
      exact c.step t h (ih (by omega)) (previous (t+1) h)
  have back : ∀ j, j ≤ N → b (N-j) := by
    intro j
    induction j with
    | zero => simpa using fun (_ : 0 ≤ N) => c.last (seen N (by omega))
    | succ t ih =>
      intro h
      apply c.prior _ (by omega) (seen _ (by omega))
      rw [show N-(t+1)+1 = N-t by omega]
      exact ih (by omega)
  refine ⟨c.terminal (seen N (by omega)), ?_⟩
  intro i hi
  have h := back (N-i) (by omega)
  rwa [show N-(N-i) = i by omega] at h

theorem sieve (N : Nat) (f b : Nat → Nat → Prop) (hit : Nat → Prop)
    (start : ∀ t, t ≤ N → b 0 t)
    (steps : ∀ k, Coupling N (b k) (f k) (b (k+1)) (hit k)) :
    ∀ k, hit k := by
  have all : ∀ k t, t ≤ N → b k t := by
    intro k
    induction k with
    | zero => exact start
    | succ k ih => exact (reverseMask (steps k) ih).2
  exact fun k => (reverseMask (steps k) (all k)).1

-- A closed deadline and a feasible suffix. Nothing about the prices
-- at different entrances is needed.
theorem exactDate (g n : Nat) (possible : Nat → Prop)
    (p : 0 < n) (reject : ∀ t, g+t ≤ g+n-1 → ¬possible t)
    (can : possible n) : possible n ∧ ∀ t, possible t → n ≤ t := by
  refine ⟨can, ?_⟩
  intro t h
  have bound : ¬g+t ≤ g+n-1 := fun bad => reject t bad h
  omega

-- A replacement needs only one direction, not equal optimal remainders.
theorem replace (a b : Nat) (A B : Nat → Prop)
    (simulation : ∀ t, B t → ∃ r, A r ∧ r ≤ t)
    (cheaper : a < b) : ∀ t, B t → ∃ r, A r ∧ a+r < b+t := by
  intro t h
  obtain ⟨r,u,v⟩ := simulation t h
  exact ⟨r,u,by omega⟩

theorem tube (fast : Nat) (gap : Nat) (width : gap ≤ 6)
    (sweep : 4 ≤ fast) (free : fast ≤ gap) :
    gap-fast ≤ 2 ∧ 5*2418+667+500 < (15000:Nat) ∧
    6*15001 < (105000:Nat) ∧ 6*2418 < (15000:Nat) := by omega

theorem endPrice (a : Nat)
    (h : 38 ≤ a ∨ 59 ≤ a ∨ 65 ≤ a ∨ 74 ≤ a) :
    36 ≤ a-2 := by omega

theorem cleanE (v : Nat) (h :
    139+225+36 ≤ v ∨
    139+37+7*37 ≤ v ∨
    3*37+4*37+225 ≤ v) : 400 ≤ v := by omega

theorem fork (west : Bool) (total g tail : Nat)
    (entry : 1172 ≤ g) (cost : total ≥ g+tail)
    (east : west = false → 400 ≤ tail)
    (w : west = true → 111+400 ≤ tail ∨ 2*37+148+345 ≤ tail) :
    1572 ≤ total ∧ (west=true → 1683 ≤ total) ∧
      (west=true → 2376 ≤ g → 2887 ≤ total) ∧
      (west=false → 2487 ≤ g → 2887 ≤ total) := by
  cases west <;> simp_all <;> omega

#print axioms reverseMask
#print axioms sieve
#print axioms exactDate
#print axioms replace
#print axioms tube
#print axioms endPrice
#print axioms cleanE
#print axioms fork
end Passage
