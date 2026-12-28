import Init
namespace Slalom

-- A retained region is a necessary condition for a cheap completion.
-- Replacing a prefix does not require equality of two optimal continuations.
theorem refine {W : Type} (cheap cut inner : W → Prop)
    (enter : ∀ w, cheap w → cut w)
    (step : ∀ w, cut w → cheap w → inner w) :
    ∀ w, cheap w → inner w :=
  fun w h => step w (enter w h) h

theorem finish {W : Type} (cheap region : W → Prop)
    (enter : ∀ w, cheap w → region w)
    (closed : ∀ w, region w → ¬ cheap w) :
    ∀ w, ¬ cheap w := fun w h => closed w (enter w h) h

theorem alternatives {A B C : Prop} (cases : A ∨ B)
    (left : A → C) (right : B → C) : C :=
  Or.elim cases left right

theorem tagReceipt {x y : Bool} (a : (x || y) = false) : x = false ∧ y = false := by
  cases x <;> cases y <;> simp_all

theorem passage {n j : Nat} (rest : Nat → Prop)
    (now : rest j) (hn : j ≤ n)
    (move : ∀ i, j ≤ i → i < n → rest i → rest (i+1)) : rest n := by
  induction n with
  | zero => have h : j = 0 := by omega
            exact h ▸ now
  | succ n ih =>
    by_cases h : j = n+1
    · exact h ▸ now
    · have aux : j ≤ n := by omega
      exact move n aux (by omega) (ih aux (fun i l r => move i l (by omega)))

theorem domination {history : Type} (limit tariff : Nat) (bucket : history → Prop)
    (cost : history → Nat) (cover : ∀ x, cost x ≤ limit → ∃ y, bucket y ∧ tariff ≤ cost x ∧ cost y + tariff ≤ cost x)
    (wall : ∀ y, bucket y → limit < cost y + tariff) : ∀ x, limit < cost x := by
  intro x
  by_cases h : cost x ≤ limit
  · obtain ⟨y,hb,_,hy⟩ := cover x h
    have := wall y hb
    omega
  · omega

theorem firstReset {p r : Nat} (hr : 26 ≤ r) : 12 + p + 14 ≤ r + p := by omega
theorem beforeAttack {i : Nat} (h : i < 7) : i ≤ 6 := by omega

-- Separate first service from first possible visibility.
theorem lowWindows {t : Nat} (p : 28 ≤ t) :
  (28 ≤ t ∧ t ≤ 37) ∨ (38 ≤ t ∧ t ≤ 48) ∨ 49 ≤ t := by omega
theorem lowN {g d l : Nat} (h : g ≤ 2764) (fall : d ≤ 7661) (west : l ≤ 1182) :
  g+3 ≤ 2767 ∧ d+901 ≤ 160*60 ∧ l+241 ≤ 250*6 := by omega
theorem nextN {g d l : Nat} (h : g ≤ 2766) (fall : d ≤ 9003) (west : l ≤ 1294) :
  g+3 ≤ 2769 ∧ d+901 ≤ 180*60 ∧ l+241 ≤ 265*6 := by omega
theorem upperWindows {t : Nat} (p : 64 ≤ t) :
  (64 ≤ t ∧ t ≤ 69) ∨ (70 ≤ t ∧ t ≤ 75) ∨ (76 ≤ t ∧ t ≤ 80) ∨ 81 ≤ t := by omega
theorem upperHeight {g c : Nat} (p : g+3 ≤ 2920-c) (h : c ≤ 2920) : c ≤ 2920-(g+3) := by omega
theorem firstUpper {t : Nat} (h : t ≤ 126) : t-1-64 ≤ 61 ∧ t-1-69 ≤ 56 := by omega
theorem lateSqueeze {p : Nat} (h : p ≥ 73) : (p ≤ 82 ∧ 73 ≤ p) ∨ 83 ≤ p := by omega
theorem unreachablePressure {y u h : Nat} (prior : y ≤ 229) (gap : u+h ≤ y) :
  u+3+h ≤ 232 := by omega
theorem noEarlyMotion {a s : Nat} (onset : a ≥ s+19) : a+15+1 ≥ s+35 := by omega

theorem transferHorizon {l d k a : Nat} (order : d ≤ l)
    (he : d+15 ≤ l+k) (ve : d+16 ≤ l+a) (hk : k ≥ 2) (ha : a ≥ 2)
    (escape : l < 120 ∨ l+k < 135 ∨ l+a < 143) : l ≤ 140 ∧ d ≤ 126 := by omega
theorem liftGuard : 2745000 + 9*4001 < 2782000 ∧
    2745000 + 21*4001 < 2840000 ∧
    4094341 < 4095000 ∧ 4094837 < 4095000 := by omega
theorem slit : 2731000 + 16 * 4001 < 2798000 ∧
    2737000 + 15 * 4001 < 2798000 ∧ 2744000 + 52690 < 2797000 := by omega
theorem radius : 3412 ≥ 3088+302+8 ∧ 3820+302+8 < 4144 := by omega

theorem noCar {l r k : Nat} (p : l ≥ 120) (q : l+k ≥ 135)
    (cold : r ≤ 104 → r ≤ k+89 → False) : l+r ≥ 225 := by
  by_cases h : l+r < 225
  · exact False.elim (cold (by omega) (by omega))
  · omega
theorem car {l r k a : Nat} (p : l ≥ 120) (q : l+k ≥ 135) (s : l+a ≥ 143)
    (priced : r ≤ 104 → r ≤ k+89 → r ≤ a+81 → False) : l+r ≥ 225 := by
  by_cases h : l+r < 225
  · exact False.elim (priced (by omega) (by omega) (by omega))
  · omega
theorem tariff {v : Nat} (choice : (225+80 ≤ v) ∨ (120+131+80 ≤ v) ∨ (337 ≤ v)) :
    305 ≤ v := by omega
theorem increase {east west : Nat}
    (a : east ≥ 936+8 ∨ east ≥ 1118 ∨ east ≥ 1071 ∨ east ≥ 1124+8 ∨ east ≥ 1232 ∨ east ≥ 1259 ∨ east ≥ 1122)
    (b : west ≥ 981+8 ∨ west ≥ 1163 ∨ west ≥ 1116 ∨ west ≥ 1034+8 ∨ west ≥ 1142 ∨ west ≥ 1169 ∨ west ≥ 1032) :
    1694 + east ≥ 2638 ∧ 1694 + west ≥ 2683 := by omega
theorem ticks : 2638*17=44846 ∧ 2683*17=45611 ∧ 2887-2638=249 := by omega

#print axioms refine
#print axioms finish
#print axioms alternatives
#print axioms tagReceipt
#print axioms passage
#print axioms domination
#print axioms firstReset
#print axioms beforeAttack
#print axioms lowWindows
#print axioms lowN
#print axioms nextN
#print axioms upperWindows
#print axioms upperHeight
#print axioms firstUpper
#print axioms lateSqueeze
#print axioms unreachablePressure
#print axioms noEarlyMotion
#print axioms transferHorizon
#print axioms liftGuard
#print axioms slit
#print axioms radius
#print axioms noCar
#print axioms car
#print axioms tariff
#print axioms increase
#print axioms ticks
end Slalom
