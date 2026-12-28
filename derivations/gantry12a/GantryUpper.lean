import Init
namespace GantryUpper

-- If a cheaper history is covered at one of the time-indexed gates,
-- it would have to be shorter than that gate's checked deadline.
theorem suffixCut (budget spent remaining reject : Int)
    (cut : spent + remaining ≤ budget-1)
    (paid : budget-1-spent ≤ reject)
    (openClock : reject < remaining) : False := by omega

theorem firstRise (s u : Int)
    (beg : s ≤ 2910) (gain : u ≤ s+5)
    (ending : 2911 ≤ u) : 2906 ≤ s ∧ u ≤ 2915 := by omega

theorem lowReturn (activation final lo : Int)
    (hot : 8 ≤ activation) (slow : activation + 7 ≤ lo)
    (limit : final ≤ 40) : final - lo ≤ 25 := by omega

theorem noReturnHigh (first second last : Int)
    (atHigh : 34 ≤ first) (drop : 7 ≤ second-first) (recover : second < last) :
    40 < last := by omega

theorem noReturnLower (first second last : Int)
    (atHeight : 32 ≤ first) (drop : 8 ≤ second-first) (recover : second < last) :
    40 < last := by omega

theorem spare (t j alpha : Int)
    (use : 9 ≤ t) (n : 1 ≤ j) (time : t+j=alpha) (window : alpha ≤ 40) :
    t ≤ 39 ∧ j ≤ 31 ∧ alpha ≤ 40 := by omega

theorem afterGate (t alpha beta : Int)
    (elapsed : t < alpha) (window : alpha ≤ 40) (fresh : alpha < beta)
    (lastLift : beta ≤ t+11) : 1 ≤ beta-1-t ∧ beta ≤ 50 ∧ beta-1-t ≤ 10 := by omega

theorem paidAgain (t refill beta : Int)
    (floor : 43 ≤ refill) (down : t+7 ≤ refill)
    (request : refill+3 ≤ beta) (lease : beta ≤ t+11) :
    beta ≥ 46 ∧ beta-1-refill ≤ 3 ∧ refill-t ≤ 8 := by omega

theorem farWall (start offset : Int)
    (origin : start ≥ 4095) (pre : offset ≤ 151) : start-offset>3924 := by omega

theorem noStack (start finish : Int)
    (high : start ≤ 4132) (spent : finish ≤ start - 38) :
    finish < 4101 := by omega

theorem lateEffect (r k a : Int) (short : r ≤ 76) (asc : k ≤ a)
    (cost : 51 ≤ r-a) : k+40 ≤ 65 := by omega

theorem twoClocks (l k r : Int)
    (g : l+k ≥ 95) (app : l ≥ 80)
    (post : r > 76 ∨ r-k ≥ 62) : l+r+80 ≥ 237 := by omega

theorem fourClocks (l k r : Int)
    (paid : l ≥ 11) (minimum : k ≥ 2)
    (post : r > 76 ∨ r-k ≥ 62) : 160+3+l+r ≥ 238 := by omega

theorem otherWords (b : Int)
    (paid : b ≥ 160+80 ∨ b ≥ 160+26+53 ∨ b ≥ 5*40+11+37 ∨
      b ≥ 6*40 ∨ b ≥ 7*37) : b ≥ 239 := by omega

theorem eastCost (b : Int) (total : 237 ≤ b)
    (q : Int) (arms : q ≥ 376+142+b+47 ∨ q ≥ 925 ∨ q ≥ 990 ∨ q ≥ 1032) :
    802 ≤ q := by omega

theorem westCost (b : Int) (total : 237 ≤ b)
    (q : Int) (arms : q ≥ 458+142+b+47 ∨ q ≥ 1007 ∨ q ≥ 926 ∨ q ≥ 968) :
    884 ≤ q := by omega

theorem totals : min (1531+802) (1531+884) = 2333 ∧ 1531+884 = 2415 ∧
    2415 < 2502 ∧ 2333*17 = 39661 ∧ 2415*17=41055 ∧ 2887-2333=554 := by decide

#print axioms suffixCut
#print axioms firstRise
#print axioms lowReturn
#print axioms noReturnHigh
#print axioms noReturnLower
#print axioms spare
#print axioms afterGate
#print axioms paidAgain
#print axioms farWall
#print axioms noStack
#print axioms lateEffect
#print axioms twoClocks
#print axioms fourClocks
#print axioms otherWords
#print axioms eastCost
#print axioms westCost
#print axioms totals
end GantryUpper
