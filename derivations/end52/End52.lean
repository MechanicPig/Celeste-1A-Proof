/- End52, normal 1A clock. Pure kernel reductions; no external solver.
   Values represent NONNEGATIVE binary32 numbers in units of 2^(-149).
   Only a bounded range around [0,1] is used (no NaNs/overflow). For
   countdowns, negative results are clipped to zero: we test only >0.
   Engine/scheduling link and boundaries are specified in README.md. -/
import Init
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
namespace End52

def unit : Nat := 2^149

-- RN-even of a nonnegative rational to binary32, result in subnormal units.
-- For value n/d * 2^-149 the binade is floor(log2(floor(n/d))).
-- Subnormal spacing is 1; normal significand width is 24. At binade
-- boundaries rounding can carry to the first value of the next binade.
def rne (n d : Nat) : Nat :=
  let spacing := 2 ^ ((n/d).log2 - 23)
  let denom := d * spacing
  let k := n/denom
  let r := n%denom
  (if 2*r < denom ∨ (2*r = denom ∧ k%2 = 0) then k else k+1) * spacing
def lit (n d : Nat) := rne (n*unit) d
def dt := lit 166667 10000000
def dec (v : Nat) := rne (v - dt) 1
def rise (inc v : Nat) := min unit (rne (v+inc) 1)
def cameraInc := rne (dt*unit) (lit 65 100)
def wipeInc := rne (dt*unit) (lit 1 2)
def iterate (f : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | n+1 => f (iterate f v n)
def dash := iterate dec (lit 1 5)
def cam := iterate (rise cameraInc) 0
def wipe := iterate (rise wipeInc) 0
def revive := iterate dec (lit 3 5)

-- For every count strictly below the bound, not just the last sample.
theorem dashNeeds12 : ∀ n : Fin 12, 0 < dash n.val := by decide
theorem camNeeds39 : ∀ n : Fin 39, cam n.val < unit := by decide
theorem wipeNeeds30 : ∀ n : Fin 30, wipe n.val < unit := by decide
theorem reviveNeeds36 : ∀ n : Fin 36, 0 < revive n.val := by decide
theorem lastSamples :
    dash 12 = 0 ∧ cam 39 = unit ∧ wipe 30 = unit ∧ revive 36 = 0 := by decide

def Cost (name : Nat → Nat) (test : Nat → Bool) (paid : Nat) : Prop :=
  ∃ updates, updates ≤ paid ∧ test (name updates) = true
theorem cameraPaid {n : Nat} (h : Cost cam (· == unit) n) : 39 ≤ n := by
  obtain ⟨u, hu, fin⟩ := h
  have h' : cam u = unit := by simpa using fin
  by_cases good : 39 ≤ n
  · exact good
  · have hh : cam u < unit := camNeeds39 ⟨u, by omega⟩
    omega
theorem wipePaid {n : Nat} (h : Cost wipe (· == unit) n) : 30 ≤ n := by
  obtain ⟨u, hu, fin⟩ := h
  have h' : wipe u = unit := by simpa using fin
  by_cases good : 30 ≤ n
  · exact good
  · have hh : wipe u < unit := wipeNeeds30 ⟨u, by omega⟩
    omega
theorem revivePaid {n : Nat} (h : Cost revive (· == 0) n) : 36 ≤ n := by
  obtain ⟨u, hu, fin⟩ := h
  have h' : revive u = 0 := by simpa using fin
  by_cases good : 36 ≤ n
  · exact good
  · have hh : 0 < revive u := reviveNeeds36 ⟨u, by omega⟩
    omega
theorem dashPaid {n : Nat} (h : Cost dash (· == 0) n) : 12 ≤ n := by
  obtain ⟨u, hu, fin⟩ := h
  have h' : dash u = 0 := by simpa using fin
  by_cases good : 12 ≤ n
  · exact good
  · have hh : 0 < dash u := dashNeeds12 ⟨u, by omega⟩
    omega

-- Allow one common paid boundary update, even where the engine makes
-- these disjoint. Extra freezes, offsets, menu time or delayed callbacks
-- do not reduce the number of mandatory updates.
def Fits52 (a b : Nat) : Prop := a+b ≤ 52+1
theorem noPortalRoundTrip {a b}
    (ca : Cost cam (· == unit) a) (cb : Cost cam (· == unit) b) :
    ¬ Fits52 a b := by
  have := cameraPaid ca; have := cameraPaid cb; unfold Fits52; omega
theorem noDeathReloadAndRevive {a b}
    (wa : Cost wipe (· == unit) a) (rb : Cost revive (· == 0) b) :
    ¬ Fits52 a b := by
  have := wipePaid wa; have := revivePaid rb; unfold Fits52; omega
theorem noPortalAndExitWipe {a b}
    (ca : Cost cam (· == unit) a) (wb : Cost wipe (· == unit) b) :
    ¬ Fits52 a b := by
  have := cameraPaid ca; have := wipePaid wb; unfold Fits52; omega
theorem noTwoExitWipes {a b}
    (wa : Cost wipe (· == unit) a) (wb : Cost wipe (· == unit) b) :
    ¬ Fits52 a b := by
  have := wipePaid wa; have := wipePaid wb; unfold Fits52; omega

-- A physical ordinary dash chronology: each can occur only once its
-- cooldown has actually expired in the elapsed paid updates.
def Physical (prev H : Nat) : List Nat → Prop
  | [] => prev ≤ H
  | d::ds => prev ≤ d ∧ Cost dash (· == 0) (d-prev) ∧ Physical d H ds
def Spaced (prev H : Nat) : List Nat → Prop
  | [] => prev ≤ H
  | d::ds => prev+12 ≤ d ∧ Spaced d H ds
theorem spaced {ds : List Nat} {prev H : Nat} (h : Physical prev H ds) :
    Spaced prev H ds := by
  induction ds generalizing prev with
  | nil => exact h
  | cons d ds ih =>
    obtain ⟨hd,hc,tail⟩ := h
    exact ⟨by have := dashPaid hc; omega, ih tail⟩
theorem lengthBound {ds : List Nat} {prev H : Nat} (h : Spaced prev H ds) :
    prev + 12*ds.length ≤ H := by
  induction ds generalizing prev with
  | nil => simpa using h
  | cons d ds ih =>
    obtain ⟨hd,tail⟩ := h
    have := ih tail
    simp only [List.length_cons]; omega
def schedules (prev H : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | fuel+1 => [] :: ((List.range (H+1)).flatMap fun d =>
      if prev+12 ≤ d then (schedules d H fuel).map (d :: ·) else [])
theorem generated {ds : List Nat} {prev H fuel : Nat}
    (h : Spaced prev H ds) (hl : ds.length ≤ fuel) : ds ∈ schedules prev H fuel := by
  induction fuel generalizing prev ds with
  | zero =>
    cases ds with
    | nil => simp [schedules]
    | cons d ds => simp at hl
  | succ fuel ih =>
    cases ds with
    | nil => simp [schedules]
    | cons d ds =>
      obtain ⟨gap,tail⟩ := h
      have dh := lengthBound tail
      have dm : d ∈ List.range (H+1) := List.mem_range.mpr (by omega)
      have tl := ih tail (by simpa using hl)
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨d,dm,?_⟩
      simp [gap,tl]
def cover := schedules 0 52 4
theorem allDirectSchedules {ds} (h : Physical 0 52 ds) : ds ∈ cover := by
  have hs := spaced h
  have := lengthBound hs
  exact generated hs (by omega)

-- Count by final number of dashes, independently of any replay library.
-- Histograms checked again by exact binomial coefficients in check.py.
theorem histogram : (List.range 5).map (fun k => cover.countP (·.length == k)) =
    [1,41,435,969,70] := by decide
theorem coverSize : cover.length = 1516 := by decide

/- A complete short movement cut inside the 52-update problem. The
   post-launch chamber starts with integer X = 4019. This is NOT the room
   entrance. See the source-to-chamber argument and the two independent
   replay prefixes in README.md/chamber.json. -/
def maxProposal := rne (lit 432 1 * dt) unit
def maxSum := rne (maxProposal + lit 1 2) 1
-- Actor first rounds the displacement+remainder in binary32, then to
-- nearest *integer*. Either sign, including both tie choices.
def ActorMove (d : Int) : Prop :=
  d.natAbs * (2*unit) ≤ 2*maxSum + unit
theorem capEight {d : Int} (h : ActorMove d) : -8 ≤ d ∧ d ≤ 8 := by
  have lim : 2*maxSum + unit < 9 * (2*unit) := by decide
  have hd : d.natAbs < 9 := by
    by_cases hg : 9 ≤ d.natAbs
    · have bad := Nat.mul_le_mul_right (2*unit) hg
      unfold ActorMove at h
      omega
    · omega
  cases d with
  | ofNat k =>
    change k < 9 at hd
    change -8 ≤ (k:Int) ∧ (k:Int) ≤ 8
    omega
  | negSucc k => simp only [Int.natAbs_negSucc] at hd; omega

-- Conservative, *unrounded* accumulated displacement (millipixels).
-- A grounded/coyote dash cancel sets vy <= -52.5. On later airborne
-- updates even full gravity adds <=15.001 px/s to vy. Buffered jumps,
-- analog steering and grab may not be suppressed by a guessed tape.
def riseBound : Nat → Int
  | 0 => 2  -- initial fractional foot and readout allowance
  | n+1 => riseBound n - 874 + 251*(n:Int)
theorem noSecondSupport : ∀ k : Fin 7, riseBound (k.val+1) < -500 := by decide

-- Nondeterministically allow EVERY increment satisfying ActorMove,
-- including reversals, stationary frames and combinations no actual
-- player can realize. No equality of frozen poses or state hashing.
inductive Travel (origin : Int) : Nat → Int → Prop where
  | start : Travel origin 0 origin
  | step {n x d} : Travel origin n x → ActorMove d → Travel origin (n+1) (x+d)
theorem interval {origin n x} (h : Travel origin n x) :
    origin-8*(n:Int) ≤ x ∧ x ≤ origin+8*(n:Int) := by
  induction h with
  | start => simp
  | step _ hm ih => have := capEight hm; omega
theorem noSummitGoalInSeven {n x} (ht : Travel 4019 n x) (h7 : n ≤ 7) :
    3963 ≤ x ∧ x+4 < 4080 := by
  have := interval ht; omega
-- Start one paid update EARLIER, after DashBegin but BEFORE its direction
-- is sampled. Eight moves can at best touch the left boundary, not enter.
theorem noLaunchGoalInEight {n x} (ht : Travel 4012 n x) (h8 : n ≤ 8) :
    3948 ≤ x ∧ x+4 ≤ 4080 := by
  have := interval ht; omega

end End52
#print axioms End52.lastSamples
#print axioms End52.noPortalRoundTrip
#print axioms End52.noDeathReloadAndRevive
#print axioms End52.noTwoExitWipes
#print axioms End52.noPortalAndExitWipe
#print axioms End52.allDirectSchedules
#print axioms End52.histogram
#print axioms End52.coverSize
#print axioms End52.noSecondSupport
#print axioms End52.noSummitGoalInSeven
#print axioms End52.noLaunchGoalInEight
