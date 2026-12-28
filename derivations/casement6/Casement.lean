import Init
set_option maxHeartbeats 12000000
namespace Casement

-- A terminal label sees the maximum of all offered lower bounds.
-- No equality, or best explanation, of its parents is needed.
theorem merged (a b c : Nat) (h : max a b ≤ c) : a ≤ c ∧ b ≤ c := by omega
theorem carried (due : Nat → Nat) (i n : Nat)
    (s : ∀ j, j < n → due j ≤ due (j+1)) (h : i ≤ n) : due i ≤ due n := by
  induction n with
  | zero =>
    have e : i = 0 := by omega
    rw [e]; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : i = n+1
    · rw [e]; exact Nat.le_refl _
    · have h' : i ≤ n := by omega
      have a := ih (by intro j hj; exact s j (by omega)) h'
      have b := s n (by omega)
      omega
theorem invoice (due estimate : Nat → Nat) (i n cutoff stop : Nat)
    (s : ∀ j, j < n → due j ≤ due (j+1))
    (p : ∀ j, j ≤ n → estimate j ≤ due j)
    (last : due n ≤ stop) (budget : stop ≤ cutoff)
    (h : i ≤ n) : estimate i ≤ stop ∧ estimate i ≠ cutoff+1 := by
  have a := carried due i n s h
  have b := p i h
  omega
theorem noColour (flag : Nat → Prop) (n : Nat)
    (s : ∀ j, j < n → flag j → flag (j+1))
    (z : ¬flag n) : ∀ j, j ≤ n → ¬flag j := by
  induction n with
  | zero =>
    intro i h
    have e : i = 0 := by omega
    rw [e]
    exact z
  | succ n ih =>
    intro i h
    by_cases e : i = n+1
    · rw [e]; exact z
    · exact ih (by intro j hj; exact s j (by omega)) (fun hn => z (s n (by omega) hn)) i (by omega)
theorem window (root alarm n : Nat) (x : n ≤ root) (y : root ≤ alarm)
    (z : alarm ≤ n) : n = alarm := by omega
theorem pureWindow (n : Nat) (h : n = 121 ∨ n = 125) : 69 < n - 14 := by omega
theorem plate (x : Int) (h : 1663 ≤ x) (u : x ≤ 1666) :
    x + 4 > 1640 ∧ x - 4 < 1664 := by omega
theorem noPlate (x : Int) (h : 1668 ≤ x) : x - 4 ≥ 1664 := by omega
theorem atMostEight (k : Nat) (h : k = 10 ∨ k = 11) :
    k - 3 = 7 ∨ k - 3 = 8 := by omega
-- Speeds in 1/1000 player units.  Times 60000 turns displacement
-- into these units; allow 6 on every term for the float computations.
theorem reducedRise (speed : Int)
    (h : speed ≤ -105000 + 8*15001 ∨ speed ≤ -52500 + 7*15001 ∨
       speed ≤ -52500 + 7*15001 + 7501) : speed ≤ 60100 := by omega
theorem nineFloats (v : Nat → Int) (a : -52500 ≤ v 0)
    (h : ∀ i, i < 8 → v i + 14999 ≤ v (i+1)) :
    60000 < v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 - 9*6 := by
  have h0 : v 0 + 14999 ≤ v 1 := h 0 (by decide)
  have h1 : v 1 + 14999 ≤ v 2 := h 1 (by decide)
  have h2 : v 2 + 14999 ≤ v 3 := h 2 (by decide)
  have h3 : v 3 + 14999 ≤ v 4 := h 3 (by decide)
  have h4 : v 4 + 14999 ≤ v 5 := h 4 (by decide)
  have h5 : v 5 + 14999 ≤ v 6 := h 5 (by decide)
  have h6 : v 6 + 14999 ≤ v 7 := h 6 (by decide)
  have h7 : v 7 + 14999 ≤ v 8 := h 7 (by decide)
  omega
theorem twoEnds (a b : Int) (ha : -30000 ≤ a) (hb : b ≤ 30000) :
    b - a ≤ 60000 := by omega
theorem floorDay (u v : Int) (cap : u ≤ 60100)
    (branch : v ≤ 0 ∨ (u < 0 ∧ v ≤ u+15001) ∨ v ≤ u) : v ≤ 60100 := by omega
theorem lastThree (a b c : Int) (h : a ≤ 60100)
    (h' : b ≤ 0 ∨ b ≤ a+15001) (h'' : c ≤ 0 ∨ c ≤ b+15001) :
    a+b+c+3*6 < 240000 := by omega
theorem needFive (origin target : Int)
    (o : origin ≤ 30000) (t : -30000 ≤ target) :
    240000 ≤ 5*60000+target-origin := by omega
theorem noCut (s : Int) (u : s < 240000) (l : 240000 ≤ s) : False := by omega
theorem lostIfGrant : (3*60100+6*15001 : Int) > 240000 := by decide
theorem ticketA (t : Nat) (h : ¬ t ≤ 121) : 162 ≤ t+40 := by omega
theorem ticketW (t : Nat) (h : ¬ t ≤ 125) : 166 ≤ t+40 := by omega
theorem joint (f g : Nat) (h : (157 ≤ f ∧ 162 ≤ g) ∨
    (153 ≤ f ∧ 166 ≤ g) ∨ (153 ≤ f ∧ 170 ≤ g)) : 319 ≤ f+g := by omega
theorem prefixBill (a b c : Nat) (l : 627 ≤ a) (m : 319 ≤ b) (r : 743 ≤ c) :
    946 ≤ a+b ∧ 1689 ≤ a+b+c := by omega
theorem chapter (a b : Nat) (l : 1689 ≤ a) (h : 936 ≤ b ∨ 968 ≤ b) :
    2625 ≤ a+b := by omega
theorem west (a b : Nat) (l : 1689 ≤ a) (h : 968 ≤ b) :
    2657 ≤ a+b := by omega
theorem price : 2625 * 17 = 44625 ∧ 2657*17 = 45169 ∧
    2887*17 = 49079 ∧ 2887 - 2625 = 262 := by decide

#print axioms merged
#print axioms carried
#print axioms invoice
#print axioms noColour
#print axioms window
#print axioms pureWindow
#print axioms plate
#print axioms noPlate
#print axioms atMostEight
#print axioms reducedRise
#print axioms nineFloats
#print axioms twoEnds
#print axioms floorDay
#print axioms lastThree
#print axioms needFive
#print axioms noCut
#print axioms lostIfGrant
#print axioms ticketA
#print axioms ticketW
#print axioms joint
#print axioms prefixBill
#print axioms chapter
#print axioms west
#print axioms price
end Casement
