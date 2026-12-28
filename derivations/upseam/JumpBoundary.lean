/- One binding, not the entire game. Import the existing binary32 timer
   semantics. The last sample of the portal has already been polled but
   there is no Player.Update before the next input sample.
   No repeats/debug/menus during the five controllable transfer samples. -/
import End52
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
namespace UpSeam
-- Independent of the key proof below: at unit rate, the stock attack
-- timer is only observed by its sign. It is written as 0, as 0.3f, or
-- decremented; the optional +0.15f is ONLY the disallowed SuperDashing.
-- A full frame counter includes sign tests both before and after decrement.
abbrev Age := Fin 19
def attack (a : Age) := End52.iterate End52.dec (End52.lit 3 10) a.val
def advanceAge (a : Age) : Age := ⟨min 18 (a.val+1), by omega⟩
theorem attackSigns : ∀ a : Age, (0 < attack a ↔ a.val < 18) := by decide
theorem attackTick : ∀ a : Age, End52.dec (attack a) = attack (advanceAge a) := by decide
theorem attackReset : attack 0 = End52.lit 3 10 ∧ attack 18 = 0 := by decide

abbrev Mask := Fin 4  -- neither, first, second, both
abbrev Life := Fin 6  -- number of positive samples incl. current one
abbrev Credit := Fin 5 -- remaining positive samples on a continued hold
def initialBuffer := End52.iterate End52.dec (End52.lit 8 100)
theorem positiveSamples : (∀ i : Fin 5, 0 < initialBuffer i.val) ∧
    initialBuffer 5 = 0 := by decide
def j (m : Mask) : Bool := m == 1 || m == 3
def k (m : Mask) : Bool := m == 2 || m == 3
def rising (old now : Mask) : Bool := (j now && !(j old)) || (k now && !(k old))
def step (old : Mask) (r : Life) (now : Mask) : Life :=
  if now = 0 then 0
  else if rising old now then 5 else ⟨r.val-1, by omega⟩
def credit (r : Life) : Credit := ⟨r.val-1, by omega⟩

-- Same old mask and projected life yield the same *unprojected* life
-- immediately on the next poll. Hence same Pressed, Check and Released
-- for the same raw next mask; subsequent identical consumption preserves
-- equality. This includes the boundary where life 1 and 0 coalesce.
theorem identicalNext : ∀ (m : Mask) (a b : Life) (n : Mask),
    credit a = credit b → step m a n = step m b n := by decide
def execute (old : Mask) (r : Life) : List Mask → Mask × Life
  | [] => (old,r)
  | m::xs => execute m (step old r m) xs
def tail (m : Mask) (c : Credit) : List Mask :=
  List.replicate c.val 0 ++ List.replicate (5-c.val) m
theorem tailFive : ∀ (m : Mask) (c : Credit), (tail m c).length=5 := by decide
-- No requirement on the keys or buffer on arrival at the start of the
-- five polls. The camera is already advancing at the same cost either way.
theorem allSettable : ∀ (old : Mask) (r : Life) (m : Mask) (c : Credit),
    (m = 0 → c = 0) →
    let z := execute old r (tail m c)
    z.1=m ∧ credit z.2=c := by decide

-- Exactly 16 distinct fixed-suffix interfaces for this isolated virtual
-- button, not 16 different best times. Two probes suffice to distinguish:
-- keep just J (or just K) held for the next five polls, with no consumer.
def readings (old : Mask) (r : Life) (m : Mask) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let u := step old r m
    (if u.val > 0 then 1 else 0) + readings m u m n
def probeCode (old : Mask) (r : Life) : Nat × Nat :=
  (readings old r 1 5, readings old r 2 5)
def signature (m : Mask) (c : Credit) : Nat × Nat :=
  (if j m then c.val else 5, if k m then c.val else 5)
theorem codeIsObservable : ∀ (m : Mask) (r : Life),
    probeCode m r = signature m (credit r) := by decide
theorem distinguishes : ∀ (m n : Mask) (a b : Credit),
    (m=0 → a=0) → (n=0 → b=0) → signature m a = signature n b → m=n ∧ a=b := by decide
theorem fourNotAlwaysEnough : ∀ a b c d : Mask,
    let z := execute 0 0 [a,b,c,d]
    ¬(z.1=1 ∧ credit z.2=0) := by decide
end UpSeam
#print axioms UpSeam.attackSigns
#print axioms UpSeam.attackTick
#print axioms UpSeam.attackReset
#print axioms UpSeam.positiveSamples
#print axioms UpSeam.identicalNext
#print axioms UpSeam.allSettable
#print axioms UpSeam.codeIsObservable
#print axioms UpSeam.distinguishes
#print axioms UpSeam.fourNotAlwaysEnough
