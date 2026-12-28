import Init
set_option maxHeartbeats 48000000
set_option maxRecDepth 16000
namespace Cleft

/- A proof receiver need not solve suffix equality.
A set of marked observations transmitted at each time is guaranteed to contain
the projected states of real successes if every omission propagates a debt.
The letter P is the assignment of a predecessor to a time-indexed projection. -/
theorem requiredProjection {S : Type} {P : S → Prop} {r : S → Prop}
    {moves : Nat → S} {fin : Nat}
    (absent : ∀ i, i < fin → ¬P (moves i) → r (moves (i+1)))
    (step : ∀ i, i < fin → r (moves i) → r (moves (i+1)))
    (settled : ¬r (moves fin)) :
    ∀ i, i < fin → P (moves i) := by
  intro i hi
  apply Classical.byContradiction
  intro gone
  have spread : ∀ j, i < j → j ≤ fin → r (moves j) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro l u
      by_cases w : j=i
      · subst j
        exact absent i hi gone
      · exact step j (by omega) (ih (by omega) (by omega))
  exact settled (spread fin hi (Nat.le_refl _))

/- The body may be an early passenger or may continue on the inert board.
A conceivable observation is not an obligatory activation. -/
theorem publish {S : Type} {seen boarded valid paid : S → Prop}
    (notice : ∀ s, boarded s → seen s)
    (take : ∀ s, seen s → paid s)
    (leave : ∀ s, ¬boarded s → valid s) (s : S) :
    (boarded s ∧ paid s) ∨ (¬boarded s ∧ valid s) := by
  by_cases h : boarded s
  · exact Or.inl ⟨h,take s (notice s h)⟩
  · exact Or.inr ⟨h,leave s h⟩

-- Unit 2^(-16); one unit of error per Normal update.
def U (k t : Nat) := 10485760 + 327680*k + t
theorem press (f f' k t : Nat) (h : f ≤ U k t)
    (dv : f' ≤ f+327681) (cap : f' ≤ 15728640) :
    f' ≤ U (min 16 (k+1)) (t+1) := by
  unfold U at *
  omega
theorem release (f f' k t : Nat) (h : f ≤ U k t)
    (dv : f' ≤ 10485760 ∨ f' + 327679 ≤ f) : f' ≤ U (k-1) (t+1) := by
  unfold U at *
  omega
theorem allowance (f k t : Nat) (h : f ≤ U k t) (time : t ≤ 132) :
    60*f ≤ 65536*(60*(160+5*k)+1) := by
  unfold U at *
  omega
theorem fifth (t : Nat) (p : t ≤ 5) :
    160 + t*5 ≤ 185 ∧ 160+t*5<240 := by omega

-- Last eastward passage: the measurements refer to one trajectory.
theorem crossing (d l : Nat) (one : d ≤ l) (finish : l ≤ 111) :
    d ≤ 118 := by omega
theorem neckDate (d l k : Nat) (start : d+15 ≤ l+k) (limit : l+k ≤ 126) :
    d ≤ 111 := by omega
theorem motorDate (d l a : Nat) (start : d+16 ≤ l+a) (limit : l+a ≤ 134) :
    d ≤ 118 := by omega
theorem lag (h n : Nat) (near : 2782000 ≤ 2764000 + n*4001)
    (first : n+10 ≤ h) : 15 ≤ h := by omega
theorem lateBase :
    2731000+16*4001 < 2798000 ∧
    2737000+15*4001 < 2798000 ∧
    2744000+52690 < 2797000 := by decide

-- With a late cold up-request at least one of the five reads would be
-- neither a request nor an up-read. Without a request all five are slow.
theorem seam (i j : Nat) (cut : i+j=4) (move : 1 ≤ i) :
    2781000+1+3170*i+4001*j < 2797000 ∧
    2781000+5*3170 < 2797000 := by omega
theorem gap (x : Nat) (cap : 1000*x ≤ 4096292) : x < 4098 := by omega
theorem buyFrom (n : Nat)
    (x : Nat → Nat)
    (pre : ∀ i, i+1<n → 1000*x i < 4095000)
    (last : 1000*x (n-1) ≤ 4096292)
    (rider : (∃ i, i+1<n ∧ 4095≤x i) ∨ 4098 ≤ x (n-1)) : False := by
  rcases rider with ⟨i,hi,tx⟩ | tail
  · have := pre i hi
    omega
  · have := gap _ last
    omega

-- Oriel describes a joint rejection window, not three independent prices.
theorem joint (l k a r : Nat) (has : Prop)
    (door : 112 ≤ l) (neck : 127 ≤ l+k) (step : has → 135 ≤ l+a)
    (upper : r ≤ 95 → r ≤ k+80 → (has → r ≤ a+72) → False) :
    208 ≤ l+r := by
  apply Classical.byContradiction
  intro denied
  exact upper (by omega) (by omega) (fun h => by have := step h; omega)
theorem alternate :
    288 ≤ 80+112+26+75 ∧ 288 ≤ 160+15+40+75 ∧
    288 ≤ 160+112+17 ∧ 288 ≤ 160+82+53 ∧
    288 ≤ 240+15+37 ∧ 288 ≤ 240+15+40+17 ∧ 288 ≤ 7*37+37 := by decide

theorem preFalling (g d : Nat) (h : g ≤ 2768) (time : d ≤ 14) :
    1000*g + 4001*d < 2840000 := by omega
theorem lowLeft : 2744000 + 4001*13 < 2798000 := by decide
theorem shoulder (n i : Nat) (cap : n ≤ 13) (next : 2 ≤ i)
    (delay : i + 12 ≤ n) : False := by omega
theorem spikeFloor {floor shifted : Prop} (hit : floor → ¬shifted)
    (motion : shifted) : ¬floor := by
  intro h
  exact hit h motion
theorem tiers (d : Nat) (earliest : 28 ≤ d) :
    (28 ≤ d ∧ d ≤ 29) ∨ (30 ≤ d ∧ d ≤ 36) ∨ 37 ≤ d := by omega
theorem coldFly (h : Nat) (base : 2760 ≤ h) (v : Nat) (fast : 800 ≤ v) :
    3890 < 3828+5*13 ∧ 78000000 < 6*16666*v ∧ 2760 ≤ h := by omega

theorem remote (x y p : Nat)
    (last : 2798000 ≤ y + 4001)
    (floor : y ≤ p) (weak : 2793999 ≤ p → 1000*x ≤ 4115759) :
    2793999 ≤ p ∧ x < 4127 := by omega
theorem staticLane (g : Nat) (h : g ≤ 2795) :
    g+2+11 ≤ 2808 ∧ g+11 < 2808 := by omega
theorem ceilingBand (l n h : Nat) (equation : l+n=134)
    (early : (120 ≤ l ∧ h ≤ 2764) ∨ (122 ≤ l ∧ h ≤ 2768))
    (touch : Nat) (op : 2782000 ≤ 1000*h+4001*touch) :
    n < touch+10 ∧ 1000*h+4001*n < 2840000 := by omega
theorem supplyDate (d : Nat) (cin : 64 ≤ d) :
    (64 ≤ d ∧ d ≤ 69) ∨ (70 ≤ d ∧ d ≤ 80) ∨ 81 ≤ d := by omega
theorem buyer (a b c d : Nat)
    (first : 1651 ≤ a)
    (word : (606 ≤ b ∧ 288 ≤ c) ∨ 939 ≤ b+c ∨ 1044 ≤ b+c ∨
            (791 ≤ b ∧ 288 ≤ c) ∨ 1050 ≤ b+c ∨ 1229 ≤ b+c ∨ 1032 ≤ b+c)
    (act : a+b+c ≤ d) : 2545 ≤ d := by omega
theorem viaWest (a b c : Nat)
    (arrival : 1651 ≤ a)
    (cover : 962 ≤ b ∨ 1007 ≤ b ∨ 1112 ≤ b ∨ 1015 ≤ b ∨ 986 ≤ b ∨ 1165 ≤ b ∨ 968 ≤ b)
    (result : a+b ≤ c) : 2613 ≤ c := by omega
theorem native : 2545*17=43265 ∧ 2613*17=44421 ∧ 2887-2545=342 ∧ 2887*17=49079 := by decide

#print axioms requiredProjection
#print axioms publish
#print axioms press
#print axioms release
#print axioms allowance
#print axioms fifth
#print axioms crossing
#print axioms neckDate
#print axioms motorDate
#print axioms lag
#print axioms lateBase
#print axioms seam
#print axioms gap
#print axioms buyFrom
#print axioms joint
#print axioms alternate
#print axioms preFalling
#print axioms lowLeft
#print axioms shoulder
#print axioms spikeFloor
#print axioms tiers
#print axioms coldFly
#print axioms remote
#print axioms staticLane
#print axioms ceilingBand
#print axioms supplyDate
#print axioms buyer
#print axioms viaWest
#print axioms native
end Cleft
