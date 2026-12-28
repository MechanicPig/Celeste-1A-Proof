import Init
namespace Beam
set_option maxHeartbeats 3000000

-- Normalizing at read boundaries is different from rounding the position.
theorem clipped {stored real : Nat} (old : real ≤ stored ∨ real = 500) :
    real ≤ max stored 500 := by omega
theorem lazy {a b : Nat} (h : a ≤ max 500 b) : max a 500 ≤ max b 500 := by omega
theorem potential (c : Nat) :
    2 * max c 500 - 1000 = 2*c - 1000 := by omega
theorem atGate {p x g : Int} (floor : g ≤ p) (raw : x ≤ p) :
    max g x ≤ p := by omega

-- Only two kinds of observations can start a crumble timer.
theorem still {t a b u v : Nat} (top : a ≤ u) (side : b ≤ v)
    (wait : t < min (a+12) (b+59)) : t < u+12 ∧ t < v+59 := by omega
theorem dwell {u v : Nat} (n : 12 ≤ u) (d : 24 ≤ v) :
    12 ≤ u+1-1 ∧ 59 ≤ 3*(u+1)+v-1 := by omega

-- A first possible contact, not a forced rider observation. Any true
-- trigger goes in the union, including those at a later date.
theorem delay {i activations : Nat} (after : activations ≤ 6+1)
    (cost : i+7 ≤ activations ∨ i = 0) : i=0 := by omega
theorem through {first t day phase : Nat} (earliest : first ≤ t)
    (age : t+6 ≤ day) (move : phase ≤ day-t-6) (maxPhase : phase ≤ 30) :
    phase ≤ min 30 (day-(first+6)) := by omega
theorem post {first t day : Nat} (earliest : first ≤ t)
    (effect : t+7 ≤ day) (late : day ≤ 57) : t ≤ 50 ∧ first+6 < day := by omega
theorem noSlat {x next : Int} (east : 845 ≤ x) (forward : x ≤ next) :
    835 < next := by omega
theorem slow {vy v : Int} (rising : vy < -45000) (gravity : v ≤ vy+15001) :
    v < 0 := by omega
theorem pairCeiling {g foot : Int} (height : foot=6 ∨ foot=11)
    (ceiling : g+foot=488 ∨ 496≤g+foot) :
    g=477 ∨ 482≤g := by omega

-- Inverse transfer for each active phase. g = post-direct, b = post-follow.
-- Entry guard cond is before application of the refilling support cap.
theorem depush {h e p j : Int} (inc : 0 ≤ e) :
    (j ≤ max h (min (h+e) p)) ↔ (if j ≤ p then j-e else j) ≤ h := by
  split <;> omega
theorem paired {g cond cap lag low add last y : Int} :
    (cond ≤ g ∧ low ≤ min g cap + lag ∧ y ≤ min (min g cap + lag + add) last)
    ↔ (y ≤ last ∧ max low (y-add) - lag ≤ cap ∧
       max (max low (y-add) - lag) cond ≤ g) := by omega

theorem reverse {h e p w cond cap low add last y : Int} (inc : 0 ≤ e)
    (pos : 1 ≤ h) :
    let g := max h (min (h+e) p)
    let d := max low (y-add) - w
    let n := max d cond
    (cond ≤ g ∧ low ≤ min g cap + w ∧ y ≤ min (min g cap + w + add) last)
    ↔ (y ≤ last ∧ d ≤ cap ∧ max 1 (if n ≤ p then n-e else n) ≤ h) := by
  dsimp only
  rw [paired, depush inc]
  omega
theorem cover {S K : Type} (real : Nat → S) (key : Nat → K → Prop)
    (sim : S → K → Prop) (first : ∃ k, key 0 k ∧ sim (real 0) k)
    (step : ∀ t k, key t k → sim (real t) k →
      ∃ j, key (t+1) j ∧ sim (real (t+1)) j)
    (day : Nat) : ∃ k, key day k ∧ sim (real day) k := by
  induction day with
  | zero => exact first
  | succ t ih =>
    obtain ⟨k,h,p⟩ := ih
    exact step t k h p

theorem link {p3 p4 : Nat} (early : 111 ≤ p3) (free : 95 ≤ p4)
    (whenFirst : p3=111 → 96 ≤ p4) : 207 ≤ p3+p4 := by
  by_cases h : p3=111
  · specialize whenFirst h; omega
  · omega
theorem suffix {m total : Nat} (room : 65 ≤ m)
    (price : m+40 ≤ total ∨ 111 ≤ total) : 105 ≤ total := by omega
theorem trunk {a b c d e : Nat} (p : 104 ≤ a) (q : 119 ≤ b) (r : 207 ≤ c)
    (s : 105 ≤ d) (t : 118 ≤ e) : 653 ≤ a+b+c+d+e := by omega
theorem finish {a b u v : Nat} (ac : 653 ≤ a) (bc : 628 ≤ b)
    (cases : 157 ≤ u ∧ 506 ≤ v ∨ 159 ≤ u ∧ 627 ≤ v) : 1944 ≤ a+b+u+v := by omega
theorem western {h u v : Nat} (head : 1281 ≤ h) (fork : 159 ≤ u)
    (last : 627 ≤ v) : 2067 ≤ h+u+v := by omega
theorem arithmetic : 1944*17=33048 ∧ 2067*17=35139 ∧ 2887-1944=943 := by decide

#print axioms clipped
#print axioms lazy
#print axioms potential
#print axioms atGate
#print axioms still
#print axioms dwell
#print axioms delay
#print axioms through
#print axioms post
#print axioms noSlat
#print axioms slow
#print axioms pairCeiling
#print axioms depush
#print axioms paired
#print axioms reverse
#print axioms cover
#print axioms link
#print axioms suffix
#print axioms trunk
#print axioms finish
#print axioms western
#print axioms arithmetic
end Beam
