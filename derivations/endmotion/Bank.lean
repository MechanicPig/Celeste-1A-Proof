/- Finite arithmetic portions for the end-room wall receipt / forced-flight
   proof. Source-to-abstraction relation remains a separate obligation. -/
import End52
namespace Bank
def ret := End52.iterate End52.dec (End52.lit 6 100)
theorem fourProbes : (∀ j : Fin 4, 0 < ret j.val) ∧ ret 4 = 0 := by decide

-- Millipixels above entry; prior primary V moves + up to one slat boost
-- even before the present H move. 4 mpx allowance exceeds the cumulative
-- rounding error in the first six actor updates.
def preHRise (n primary : Nat) := (n-1)*primary + n*667+4
theorem inSocket : (∀ j : Fin 5, preHRise (j.val+1) 2667 < 14500) ∧
    (∀ j : Fin 6, preHRise (j.val+1) 1751 < 14500) := by decide

-- Coordinates oriented toward the old stored speed. After the WSR check
-- retains a BLOCKED receipt, v cannot point away. A normal non-jump move
-- with nonnegative input/target cannot create away velocity from that.
def approach (v target step : Int) :=
  if v > target then max target (v-step) else min target (v+step)
theorem coastAwayNeedsAway {v target step : Int} (hv : 0 ≤ v) (hs : 0 ≤ step)
    (away : approach v target step < 0) : target < 0 := by
  unfold approach at away; split at away <;> omega
def beforeNextWSR (v oldDir refundDir : Int) (refund : Bool) :=
  if refund && oldDir == refundDir then 130*oldDir else v
theorem awayStillCancels (v d : Int) (r : Bool) (h : v < 0) :
    beforeNextWSR v (-1) d r < 0 := by unfold beforeNextWSR; split <;> omega
theorem jumpCleared (v a d : Int) (h : v < 0) :
    beforeNextWSR v a d false < 0 := by simp [beforeNextWSR,h]
theorem neutralCannotRefundToward (v : Int) (r : Bool) (h : v < 0) :
    beforeNextWSR v 0 (-1) r < 0 := by unfold beforeNextWSR; simp [h]

-- Clean middle x: no wall can be reached before update five (motionless
-- start, at most 10.834 air acceleration). At least the first six slat
-- boosts occur. Even a fully cut ordinary jump on update five cannot get
-- a ground/coyote/flat-dash snap before the paid cast on updates 12..14.
def earlyY : Nat → Int
  | 0 => 2 -- millipixels below entry (outward allowance)
  | n+1 => earlyY n - 1749 + 251*((n+1-5 : Nat):Int) -
           (if n < 6 then 665 else 0)
theorem noFirstImpulse :
    3*4*10834*16667 < (1500:Nat)*2*1000000 := by decide
theorem middleAbove : (∀ i : Fin 7, earlyY (i.val+7) < -14500) ∧
    (∀ i : Fin 3, earlyY (i.val+11) < -17500) := by decide

-- In millipixels with +Y downward. Initial sole relative to the upper
-- terrace is <=+.373, vy <=-59.998. Full gravity is an upper bound
-- even if the input prolongs the apex. No higher solid in this chamber.
def foot : Nat → Int
  | 0 => 373
  | n+1 => foot n - 748 + 251*(n:Int)
def vyHi (n : Nat) : Int := -59998 + 15001*(n:Int)
theorem releaseNoSupport : (∀ i : Fin 6, foot i.val < 500 ∧
    (vyHi i.val < 0 ∨ foot i.val < -500)) ∧ foot 6 < 500 := by decide
end Bank
#print axioms Bank.fourProbes
#print axioms Bank.inSocket
#print axioms Bank.coastAwayNeedsAway
#print axioms Bank.awayStillCancels
#print axioms Bank.jumpCleared
#print axioms Bank.neutralCannotRefundToward
#print axioms Bank.middleAbove
#print axioms Bank.releaseNoSupport
