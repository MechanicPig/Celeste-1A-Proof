import Init
set_option maxHeartbeats 4000000
namespace Towpath

/- Using two non-nested enclosures. The colour of a trajectory is sticky.
   The cut predicates concern the same observation, not equal values. -/
inductive Walk {α : Type} (edge : α → α → Prop) : Nat → α → α → Prop where
  | stop (z : α) : Walk edge 0 z z
  | step {x y z : α} {n : Nat} : edge x y → Walk edge n y z → Walk edge (n+1) x z

theorem advance {α β : Type} {A : α → α → Prop} {B : β → β → Prop}
    (keeps : α → β → Prop) (one : ∀ x a y, keeps x a → A x y → ∃ b, B a b ∧ keeps y b)
    {i : Nat} {x y : α} (xs : Walk A i x y) :
    ∀ a, keeps x a → ∃ b, Walk B i a b ∧ keeps y b := by
  induction xs with
  | stop x =>
    intro a h
    exact ⟨a, .stop _, h⟩
  | step h _ ih =>
    intro a k
    obtain ⟨v, e, c⟩ := one _ _ _ k h
    obtain ⟨b, w, s⟩ := ih _ c
    exact ⟨b, .step e w, s⟩

theorem sticky {β : Type} {B : β → β → Prop} (red : β → Prop)
    (moves : ∀ x y, B x y → red x → red y)
    {n : Nat} {x y : β} (way : Walk B n x y) : red x → red y := by
  induction way with
  | stop x => exact id
  | step m _ ih => exact fun a => ih (moves _ _ m a)

theorem needed {α β : Type} {A : α → α → Prop} {B : β → β → Prop}
    (keeps : α → β → Prop) (one : ∀ x a y, keeps x a → A x y → ∃ b, B a b ∧ keeps y b)
    (mask : α → Prop) (red : β → Prop)
    (moves : ∀ x y, B x y → red x → red y)
    (stamp : ∀ x a, keeps x a → ¬ mask x → red a)
    {x y : α} {i : Nat} (w : Walk A i x y)
    {a : β} (covered : keeps x a) (closed : ∀ b, Walk B i a b → keeps y b → ¬ red b) :
    mask x := by
  obtain ⟨b,h,k⟩ := advance keeps one w _ covered
  apply Classical.byContradiction
  intro d
  exact closed b h k (sticky red moves h (stamp _ _ covered d))

-- An interval may be forgotten only when it contains no actual history
-- compatible with the price question downstream.
theorem pullback {α β : Type} (reach : α → Prop) (cover : α → β → Prop)
    (drop : β → Prop) (necessary : α → Prop)
    (ask : ∀ a b, cover a b → drop b → necessary a)
    (refused : ∀ a, reach a → ¬ necessary a)
    (all : ∀ a, reach a → ∃ b, cover a b) :
    ∀ a, reach a → ∃ b, cover a b ∧ ¬ drop b := by
  intro a h
  obtain ⟨b,c⟩ := all a h
  exact ⟨b,c,fun d => refused _ h (ask _ _ c d)⟩

-- x in 9, x' in 9b. The left-hand bound is a bound on NEGATIVE speed.
-- A shipment increases that bound by three (sixths), or saturates high.
theorem back75 (x y phase clk t : Nat) (l lu s : Int)
    (left : max 36 (x-304) = 36) (height : y = 33 ∨ y = 34)
    (dash : phase = 4) (k : clk = 1) (h : t ≤ 75)
    (inflated : min (l + 3) 30000 ≤ lu) (tight : lu ≤ -3956)
    (same : -l ≤ s) :
    phase = 4 ∧ clk = 1 ∧ x ≤ 340 ∧ (y=33 ∨ y=34) ∧ s ≥ 3953 ∧ t ≤ 75 := by
  omega
theorem back76 (x y phase clk t : Nat) (l lu s : Int)
    (left : max 36 (x-304) ≤ 41) (low : y ≥ 33) (high : y ≤ 39)
    (dash : phase = 4) (k : clk ≤ 2) (h : t = 76)
    (inflated : min (l + 3) 30000 ≤ lu) (tight : lu ≤ -3596)
    (same : -l ≤ s) :
    phase = 4 ∧ clk ≤ 2 ∧ x ≤ 345 ∧ 33 ≤ y ∧ y ≤ 39 ∧ s ≥ 3593 ∧ t = 76 := by
  omega

-- Initial date u (after the transition), later opening at price v.
theorem calendar (u v n : Nat) (h : u ≤ v) (p : v + n ≤ 128) :
    (v+1-u) + n ≤ (128-u)+1 ∧ 1 ≤ v+1-u := by omega

theorem stationary (r t : Nat) (late : r > 81) (h : t ≤ 91) :
    t < r+10 := by omega

theorem guard (r t k : Nat) (h : 47 ≤ t) (later : t < k)
    (endMotor : r ≤ 38) : 10 ≤ k-r := by omega

theorem noClockHole (t k : Nat) (lo : 69 ≤ t) (hi : t ≤ 99)
    (stem : 43 ≤ k) :
    (t ≤ 86 ∧ t-k ≤ 43) ∨ (87 ≤ t ∧ t ≤ 91 ∧ t-k ≤ 48) ∨
    (92 ≤ t ∧ t-k ≤ 56) := by omega

-- Classify all activated departures. A,B,... designate the issuers,
-- not a guessed skill sequence. ss31 and ss33 share the same relative lens.
inductive Case (r d : Nat) : Nat → Prop where
  | a : 25 ≤ r → r ≤ 27 → d ≤ 52 → Case r d (max 69 (25+d))
  | b : 28 ≤ r → r ≤ 30 → d ≤ 49 → Case r d (max 69 (28+d))
  | s : 31 ≤ r → r ≤ 32 → d ≤ 44 → Case r d (max 69 (31+d))
  | u : 33 ≤ r → r ≤ 34 → d ≤ 44 → Case r d (max 69 (33+d))
  | j : 31 ≤ r → r ≤ 34 → 45 ≤ d → d ≤ 46 → Case r d (31+d)
  | f : 35 ≤ r → r ≤ 39 → d ≤ 42 → Case r d (max 69 (35+d))
  | g (b : Nat) : b ≤ r → r ≤ 39 → 78 ≤ b+d → b+d ≤ 86 →
    (b=25 ∧ r ≤ 27 ∨ b=28 ∧ r ≤ 30 ∨ b=31 ∧ r ≤ 34 ∨ b=35) →
    Case r d (b+d)
  | h (b : Nat) : b ≤ r → r ≤ 81 → b+d ≤ 86 →
    (b=40 ∧ r ≤ 47 ∨ b=48 ∧ r ≤ 56 ∨ b=57) → Case r d (max 69 (b+d))

theorem allDates (r d : Nat) (onset : 25 ≤ r) (active : r ≤ 81)
    (lo : 69 ≤ r+d) (hi : r+d ≤ 86) :
    ∃ p, Case r d p ∧ p ≤ r+d := by
  by_cases a : r ≤ 27
  · by_cases t : 25+d ≤ 77
    · exact ⟨_,.a (by omega) a (by omega),by omega⟩
    exact ⟨_,.g 25 (by omega) (by omega) (by omega) (by omega) (by omega),by omega⟩
  by_cases b : r ≤ 30
  · by_cases t : 28+d ≤ 77
    · exact ⟨_,.b (by omega) b (by omega),by omega⟩
    exact ⟨_,.g 28 (by omega) (by omega) (by omega) (by omega) (by omega),by omega⟩
  by_cases c : r ≤ 34
  · by_cases t : d ≤ 44
    · by_cases i : r ≤ 32
      · exact ⟨_,.s (by omega) i t,by omega⟩
      exact ⟨_,.u (by omega) c t,by omega⟩
    by_cases s : d ≤ 46
    · exact ⟨_,.j (by omega) c (by omega) s,by omega⟩
    exact ⟨_,.g 31 (by omega) (by omega) (by omega) (by omega) (by omega),by omega⟩
  by_cases f : r ≤ 39
  · by_cases t : 35+d ≤ 77
    · exact ⟨_,.f (by omega) f (by omega),by omega⟩
    exact ⟨_,.g 35 (by omega) f (by omega) (by omega) (by omega),by omega⟩
  by_cases g : r ≤ 47
  · exact ⟨_,.h 40 (by omega) active (by omega) (by omega),by omega⟩
  by_cases h : r ≤ 56
  · exact ⟨_,.h 48 (by omega) active (by omega) (by omega),by omega⟩
  exact ⟨_,.h 57 (by omega) active (by omega) (by omega),by omega⟩

theorem activePrice (r d n : Nat) (onset : 25 ≤ r) (active : r ≤ 81)
    (lo : 69 ≤ r+d) (hi : r+d ≤ 86)
    (cold : ∀ p, Case r d p → p+n ≤ 128 → False) :
    129 ≤ r+d+n := by
  obtain ⟨p,c,a⟩ := allDates r d onset active lo hi
  apply Classical.byContradiction
  intro short
  exact cold p c (by omega)

theorem corridor (t n : Nat) (lo : 69 ≤ t)
    (recent : t ≤ 86 → t+n ≥ 129) (old : 87 ≤ t → t ≤ 91 → 42 ≤ n)
    (wide : 92 ≤ t → t ≤ 99 → 42 ≤ n)
    (later : 100 ≤ t → 36 ≤ n) :
    129 ≤ t+n := by omega

theorem respawn (t n : Nat) (lo : 69 ≤ t)
    (cost : t ≤ 91 → n ≥ 26+40 ∨ n ≥ 14+26+25)
    (mid : 92 ≤ t → t ≤ 99 → n ≥ 26+25) (high : 100 ≤ t → n ≥ 26+8) :
    129 ≤ t+n := by omega

theorem detour (a b c d : Nat) (cam : 4*37 ≤ a) (first : 12 ≤ b)
    (rise : 20+12 ≤ c) (last : 26 ≤ d) :
    214 ≤ a+(b-2)+(c-2)+d := by omega

def walks : List Nat := [209,214,232,228,255,232]
def first : List Nat := [950,1124,1077,1132,1232,1259,1122]
def other : List Nat := [989,1163,1116,1042,1142,1169,1032]
theorem boot : (walks.all fun q => decide (419 ≤ q+210)) = true := by decide
theorem rate : (first.all fun v => decide (950 ≤ v)) = true := by decide
theorem west : (other.all fun v => decide (989 ≤ v)) = true := by decide
theorem result (x y total : Nat) (paid : x+y ≤ total) (entry : 1721 ≤ x)
    (suffix : ∃ v, (v ∈ first ∨ v ∈ other) ∧ v ≤ y) :
    2671 ≤ total := by
  obtain ⟨v,mem,low⟩ := suffix
  rcases mem with a|a
  · have h : 950 ≤ v := of_decide_eq_true (List.all_eq_true.mp rate _ a)
    omega
  have h : 989 ≤ v := of_decide_eq_true (List.all_eq_true.mp west _ a)
  omega
theorem price (x y : Nat) (entry : 1721 ≤ x)
    (suffix : ∃ v, v ∈ other ∧ v ≤ y) : 2710 ≤ x+y := by
  obtain ⟨v,mem,low⟩ := suffix
  have h : 989 ≤ v := of_decide_eq_true (List.all_eq_true.mp west _ mem)
  omega
theorem timing : 2671*17=45407 ∧ 2710*17=46070 ∧ 2887*17=49079 ∧ 2887-2671=216 :=
  by decide

#print axioms advance
#print axioms sticky
#print axioms needed
#print axioms pullback
#print axioms back75
#print axioms back76
#print axioms calendar
#print axioms stationary
#print axioms guard
#print axioms noClockHole
#print axioms allDates
#print axioms activePrice
#print axioms corridor
#print axioms respawn
#print axioms detour
#print axioms boot
#print axioms rate
#print axioms west
#print axioms result
#print axioms price
#print axioms timing
end Towpath
