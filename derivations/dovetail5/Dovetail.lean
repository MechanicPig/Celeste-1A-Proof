import Init
set_option maxHeartbeats 10000000
namespace Dovetail

-- The predecessor need not be unique. Even an edge that contributes no
-- additional velocity credit carries the colour of its own predecessor.
theorem contaminated (red : Nat → Prop) (n : Nat)
    (next : ∀ i, i < n → red i → red (i+1))
    (clear : ¬ red n) : ∀ k, k ≤ n → ¬ red k := by
  induction n with
  | zero =>
    intro k h
    have hk : k = 0 := by omega
    exact hk.symm ▸ clear
  | succ n ih =>
    intro k h
    by_cases e : k = n+1
    · exact e.symm ▸ clear
    have no : ¬ red n := fun rn => clear (next n (by omega) rn)
    exact ih (fun i il => next i (by omega)) no k (by omega)

theorem aperture {g h : Nat} (size : h ≤ 11) (centre : 2048 < 2*g+h) :
    1019 ≤ g := by omega
theorem keepCast {f t : Int} (low : 1019 ≤ f) (short : t ≤ 4) :
    936 < f-9*t := by omega
theorem spring {x g : Int} (r : x+4>304) (l : x-4<320)
    (h : g ≤ 899) (solid : 896 ≤ g) :
    301 ≤ x ∧ x ≤ 323 ∧ 141 ≤ 1040-g ∧ 1040-g ≤ 144 := by omega
theorem shortX {x d a : Nat} (w : x ≤ 280) (speed : d ≤ 13) (plus : a ≤ 6) :
    x+d+a < 301 := by omega
theorem lastSupport : 899000+9*4001 < 936000 := by decide
theorem noTen {k m : Nat} (poss : k ≤ 5) (days : k+m ≤ 10) :
    899000+4001*k+3000*m < 936000 := by omega
theorem fromLow {h t : Nat} (cost : 78 ≤ t) (cold : t+35 ≤ h) :
    113 ≤ h := by omega
theorem mustKeep {t s u : Nat} (cost : 78 ≤ t) (pre : t+10 ≤ s) (post : s+29 ≤ u) :
    117 ≤ u := by omega
theorem springClock {t w : Nat} (old : 78 ≤ t) (body : t+37 ≤ w)
    (A : Prop) (attack : A → t+39 ≤ w) : 113 ≤ w ∧ (A → 117 ≤ w) := by
  constructor
  · omega
  · intro h
    have := attack h
    omega

theorem lease {c f p : Nat} (last : c ≤ 38) (earned : f ≤ c+9)
    (held : p ≤ f+14) : p ≤ 61 := by omega
theorem remaining {n t : Nat} (cap : n ≤ 97) (late : 66 ≤ t) :
    n-t < 32 := by omega
theorem upper {h : Nat} (low : h ≤ 899) : h + 23*5 < 1019 := by omega
theorem advance {n t l d : Nat} (start : l ≤ t) (segment : t+d ≤ n) :
    l+d ≤ n := by omega
theorem shift {endDay t j i : Nat} (first : 13 ≤ t) (short : endDay ≤ t+74)
    (paid : t+7+i ≤ j) (before : j ≤ endDay) :
    endDay-(t-13) ≤ 87 ∧ 20+i ≤ j-(t-13) ∧ endDay-(t-13)-(j-(t-13)) = endDay-j := by omega
theorem late {t n : Nat} (ceiling : n ≤ 116) (r : 42 ≤ t) :
    n ≤ t+74 := by omega
theorem lateR {t n : Nat} (ceiling : n ≤ 90) (r : 16 ≤ t) :
    n ≤ t+74 := by omega

-- The velocity and paid-history conditions themselves are numerical
-- certificates + inclusion obligations, not inferred by the kernel.
def obligation (A : Prop) (n : Nat) : Prop := 113 ≤ n ∧ (A → 117 ≤ n)
theorem hot {t n : Nat} (A : Prop) (door : 19 ≤ t)
    (one : 19 ≤ t → t ≤ 25 → obligation A n)
    (two : 26 ≤ t → t ≤ 43 → obligation A n)
    (beyond : 42 ≤ t → obligation A n) : obligation A n := by
  by_cases h : t ≤ 25
  · exact one door h
  by_cases k : t ≤ 43
  · exact two (by omega) k
  exact beyond (by omega)
theorem reborn {n : Nat} (A : Prop) (w : 87 ≤ n) (a : A → 91 ≤ n) :
    obligation A (26+n) := by
  constructor
  · omega
  · intro h
    have := a h
    omega
theorem other (A : Prop) : 157 ≤ 120+39-2 ∧ 157 ≤ 120+19+24-2 ∧
    157 ≤ 120+28+11-2 ∧ 157 ≤ 4*37+11-2 ∧ 157 ≤ 5*37-2 ∧
    obligation A 117 := by
  unfold obligation
  omega
theorem detour : 856+32*5 < 1019 ∧ 903+23*5 < 1019 ∧ 880+11*5 < 1019 := by decide
theorem joint {h u : Nat} (A : Prop) (before : obligation A h)
    (early : A → 160 ≤ u) (late : ¬ A → 164 ≤ u) :
    153 ≤ h+40 ∧ 317 ≤ h+40+u := by
  have h0 := before.1
  by_cases yes : A
  · have := before.2 yes
    have ht := early yes
    omega
  · have := late yes
    omega
theorem alternative {h u : Nat} (pre : 153 ≤ h) (post : 170 ≤ u) :
    317 ≤ h+u := by omega
theorem sum {a b c e : Nat} (west : Prop)
    (k : 627 ≤ a) (five : 317 ≤ b) (nine : 743 ≤ c)
    (suffix : 936 ≤ e) (w : west → 968 ≤ e) :
    2623 ≤ a+b+c+e ∧ (west → 2655 ≤ a+b+c+e) := by
  constructor
  · omega
  · intro r
    have := w r
    omega
theorem units : 2623*17=44591 ∧ 2655*17=45135 ∧ 2887-2623=264 := by decide

#print axioms contaminated
#print axioms aperture
#print axioms keepCast
#print axioms spring
#print axioms shortX
#print axioms lastSupport
#print axioms noTen
#print axioms fromLow
#print axioms mustKeep
#print axioms springClock
#print axioms lease
#print axioms remaining
#print axioms upper
#print axioms advance
#print axioms shift
#print axioms late
#print axioms lateR
#print axioms hot
#print axioms reborn
#print axioms other
#print axioms detour
#print axioms joint
#print axioms alternative
#print axioms sum
#print axioms units
end Dovetail
