/- Centre of the 12a -> end slit. Units below are positive binary32
   subnormal units (End52.unit=2^149) or integers as indicated. -/
import End52
namespace Center
abbrev u := End52.unit
abbrev dt := End52.dt
-- Each complete actor submove below has error strictly less than 2^-20
-- px relative to real v*dt, including float product, remainder sum and
-- remainder normalization. Reflected half-even ties have either owner.
def eps := u / 2^20
theorem onSlat : ∀ n : Fin 6,
  n.val*145*dt + 2*n.val*eps < 29*u/2 := by decide
theorem cleared : 29*u/2 + 12*eps < 6*145*dt := by decide
-- Absolute acceleration <= 10.834 px/s per active update before a kick.
-- Multiply both sides by 2000 to avoid any floor in a potentially
-- optimistic direction. Before update 6 |dx|<3.5; after it |dx|<4.5.
def x2000 (n : Nat) := 10834*n*(n+1)*dt + 2000*n*eps
theorem fourPixelProbeMisses : ∀ n : Fin 6, x2000 n.val < 7000*u := by decide
theorem stayInSlit : x2000 6 < 9000*u := by decide
-- The active attack can distinguish a wall at gap 4, but not gap 5.
theorem noEarlyProbe {x : Int} (l : 3897 ≤ x) (r : x ≤ 3903) :
    5 ≤ x-3892 ∧ 5 ≤ 3908-x := by omega
theorem noRemote {n : Nat} (h : n ≤ 17) :
    (3856:Int)<3900-2*(n:Int)-9 ∧ 3900+2*(n:Int)+9<3960 := by omega
theorem notFallingYet : ∀ n : Fin 18,
    (-105000:Int) + 15001*((n.val-11 : Nat):Int)<0 := by decide
-- From all initially clean positions, as long as no previous action
-- reset the old attack, the still-low body stayed in the 16px-wide
-- socket for the first six H moves. Subsequent natural motion can
-- be at most two integer pixels per update in either direction.
theorem noRemoteFromSocket (n : Fin 12) :
    (3856:Int)<3892-2*(n.val:Int)-9 ∧ 3908+2*(n.val:Int)+9<3960 := by
  have h:=n.isLt; omega
-- Integer displacement reached by maximum steering from rest. Lower
-- and upper roundoff envelopes lie strictly between the same half ties.
def shift (n : Nat) := [0,0,1,1,2,3,4][n]?.getD 4
def xmin2000 (n : Nat) : Int :=
  (10833*n*(n+1)*dt:Int) - (2000*n*eps:Int)
theorem exactFullSteer : ∀ i : Fin 7,
    (2000*(shift i.val:Int)-1000)*(u:Int)<xmin2000 i.val ∧
    x2000 i.val<(2000*shift i.val+1000)*u := by decide
def gap (x : Fin 17) := min x.val (16-x.val)
def first (x : Fin 17) :=
  if gap x≤4 then 1 else if gap x=5 then 3 else if gap x=6 then 5
  else if gap x=7 then 6 else 19
theorem earliest : ∀ x : Fin 17, ∀ j : Fin 6,
    (gap x≤4+shift j.val) ↔ first x≤j.val+1 := by decide
def tag (x : Fin 17) (k : Nat) :=
  if k≤first x then 0 else min k 7
def pulse (x : Fin 17) (k j : Nat) :=
  decide (first x≤j+1 ∧ j+1<k)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
theorem maskClasses : ∀ x : Fin 17, ∀ k l : Fin 19,
    (tag x k.val=tag x l.val) ↔
    (∀ j : Fin 6, pulse x k.val j.val=pulse x l.val j.val) := by decide
def countRow (n : Nat) : Nat := if h:n<17 then
  ((List.range 19).map (tag ⟨n,h⟩)).eraseDups.length else 0
theorem countClasses : ((List.range 17).map countRow).sum=91 := by decide
-- Source-to-physics bridge is in README. Distinguish whole-attempt
-- dominance from a claim that the more expensive route cannot beat a PB.
theorem discardPaidDuplicate {v w : Nat} (equalRemaining : v=w) :
    min (2834+v) (2840+w) = 2834+v := by omega
theorem jumpLock : (∀ i : Fin 7, (-105000:Int)+15001*i.val<0) ∧
    (∀ i : Fin 4, (-52500:Int)+15001*i.val<0) := by decide
theorem resetOption {lo hi n x : Int} (hx : (lo ≤ x ∧ x ≤ hi) ∨ x=n) :
    min lo n ≤ x ∧ x ≤ max hi n := by omega
end Center
#print axioms Center.cleared
#print axioms Center.fourPixelProbeMisses
#print axioms Center.exactFullSteer
#print axioms Center.maskClasses
#print axioms Center.countClasses
#print axioms Center.discardPaidDuplicate
#print axioms Center.resetOption
