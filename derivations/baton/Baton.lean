import Init
namespace Baton

-- Age in completed player reads.  Distinguish the two independent
-- resources: an attack that permits a kick and a surviving rise speed.
def high (s n : Nat) := s > 105000 + 14999*n
theorem tail (s n p cap : Nat)
    (source : (s=160000 ∧ p=15 ∧ cap=18) ∨ (s=185000 ∧ p=12 ∧ cap=22))
    (later : high s (n+1-p)) : n < cap := by
  unfold high at later
  rcases source with h|h <;> omega
-- Clock exclusion: only one writer enables a bank, and that same
-- transition retires the attack. A fresh dash resets the bank.
inductive Lease : Bool → Bool → Prop where
  | start : Lease false false
  | store : Lease false true
  | cast : Lease true false
  | lose {a b c d} : Lease a b → (c = true → a = true) →
                     (d = true → b = true) → Lease c d
theorem disjoint {a b} (v : Lease a b) : b = false ∨ a = false := by
  induction v with
  | start => simp
  | store => simp
  | cast => simp
  | @lose a b c d _ i j ih =>
    cases c <;> cases d <;> simp_all
theorem firstExit (g dx : Nat) (gap : g ≤ 6) (free : dx ≤ g) (fast : 4 ≤ dx) :
    g-dx ≤ 2 := by omega
theorem secondExit (g dx : Nat) (nearby : g ≤ 2 ∨ g ≤ 3) (free : dx ≤ g)
    (fast : 4 ≤ dx) : False := by omega
-- For reads 3..6, A = current absolute speed (rounded up in px/s);
-- a high bank is either blocked or cancelled. New >240 candidates
-- need a CJ against a wall at most two pixels away. They cannot
-- survive as free horizontal motion. Existing >280 cannot be renewed.
def follow (v w d x e : Nat) : Prop :=
    w ≤ max v 240 + 40 ∧ x ≤ w ∧
    (w > 240 → (∃ gap dx : Nat, gap ≤ 2 ∧ 4 ≤ dx ∧ dx ≤ gap) ∨ x=0) ∧
    (w ≤ 280 → e ≤ d-1)
inductive Tube : Nat → Nat → Nat → Prop where
  | two {v d} : v ≤ 240 → d ≤ 4 → Tube 2 v d
  | next {n v w d x e} : Tube n v d → follow v w d x e → Tube (n+1) x e
theorem confined {n v d : Nat} (r : Tube n v d) : v ≤ 240 ∧ d ≤ 6-n := by
  induction r with
  | two s t => exact ⟨s,t⟩
  | next _ step ih =>
    obtain ⟨h,k,l,u⟩ := step
    constructor
    · apply Nat.le_of_not_lt
      intro p
      rcases l (by omega) with ⟨_,_,h1,h2,h3⟩|no <;> omega
    · clear l
      have less := u (by omega)
      omega
theorem seed {v d s : Nat} (r : Tube 6 v d) (live : d=0 → s ≤ 280) :
    1201*v ≤ 289000 ∧ 1201*s ≤ 337000 := by
  have h := confined r
  have := live (by omega)
  omega
theorem corridor : 6*15001 < 105000 ∧ 5*2418+667+500 < 15000 ∧
     6*2418+500 < 16000 ∧ 3*15001 < 52500 ∧
     2*1000 < 2585 ∧ 2585 < 3*1000 := by decide
def price (n reload : Nat) := min (3*37) (min (n-2+40) reload)
theorem bill : price 57 95 + price (min 64 65) 104 + price (min 62 58) 112 +
    price 35 91 + price (min 60 54) 111 + min (51-2+40) (min 117 120) = 547 := by decide
theorem chapter (p m j k : Nat) (head : 547 ≤ p) (middle : 490 ≤ m)
    (link : 135 ≤ j) (endBill : 382 ≤ k) :
    1554 ≤ p+m+j+k ∧ (493 ≤ k → 1665 ≤ p+m+j+k) := by omega
theorem units : 1554*17=26418 ∧ 2887*17=49079 := by decide
end Baton
#print axioms Baton.tail
#print axioms Baton.disjoint
#print axioms Baton.firstExit
#print axioms Baton.secondExit
#print axioms Baton.confined
#print axioms Baton.seed
#print axioms Baton.corridor
#print axioms Baton.bill
#print axioms Baton.chapter
