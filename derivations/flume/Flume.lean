import Init
namespace Flume

-- The velocity-credit join is not required to be realizable.
-- The retention property required at an added boundary is one-sided.
theorem earliest (clock delta : Nat) (p : 62 ≤ clock)
    (a : clock = 62 → 2 ≤ delta) (b : clock = 63 → 1 ≤ delta) :
    64 ≤ clock+delta := by omega
theorem restart (mask approach reads : Nat) (m : 28 ≤ mask)
    (l : 38 ≤ reads ∨ (1 ≤ approach ∧ 37 ≤ reads)) :
    64 ≤ mask-2 + approach + reads := by omega
theorem brick (h : Nat) (b : h ≤ 1101000 + 4001 + 2*11001) :
    h < 1128000 := by omega
theorem drop (initial count : Nat) (y : initial ≥ 1134) (n : count ≤ 1) :
    1123000 + 7001*count < 1000*initial := by omega

-- When some uncollected following displacement d remains, it is
-- the sum with the ordinate that is bounded. These are not two
-- independently attainable maxima.
def slat (x height : Nat) :=
  max x (max (if height ≤ x+19000 then min (x+1000) (height+1000) else 0)
    (if height ≤ x+6000 then min (x+6000) (height+1000) else 0))
theorem higher (x y s : Nat) (h : x ≤ y) : slat x s ≤ slat y s := by
  unfold slat
  split <;> split <;> split <;> split <;> omega
theorem loan (x d y s : Nat) (h : x+d ≤ y) (cap : y+6000 ≤ s+1000) :
    slat x s + d ≤ slat y s := by
  unfold slat
  split <;> split <;> split <;> split <;> omega
theorem lowPlate (x d y : Nat) (h : x+d ≤ y) (clear : 1130000+d ≤ y) :
    slat x 1128000 + d ≤ y := by
  unfold slat
  split <;> split <;> omega
theorem settle (x d newD : Nat) (e : newD ≤ d) :
    x+(d-newD)+newD = x+d := by omega
-- First paid high plate witnessed enough prior base height. At a
-- later low placement the spent advantage can be forgotten.
theorem erased (early credit unpaid now base : Nat)
    (eligible : 1269000 ≤ early) (pre : early+credit ≤ base)
    (post : now ≤ 1248000) (remaining : unpaid ≤ credit) :
    now+unpaid ≤ base := by omega

-- The following table is *not* a native route. The phase integers
-- are derived from binary32 easing samples checked by the harness.
def lo (t : Nat) :=
  [0,0,0,1,1,2,2,3,4,5,6,8,9,11,12,14,16,18,20,22,24,26,28,31,33,36,38,40,43,45,48].getD (min 30 t) 48
def hi (t : Nat) := if t = 27 ∨ t = 29 then lo t+1 else lo t
def escrow (j i : Nat) := 1166 + hi i + hi (j+4) - lo (i-2)
theorem paidEarly : ((List.range 23).all (fun k =>
    (List.range ((k+1-8)+1)).all (fun i => decide (escrow (k+1) i + 11*5 < 1269)))) = true := by decide
theorem lag (j i : Nat) (day : j ≤ 18) (release : i ≤ j-8) : i ≤ 10 := by omega
theorem speed (lift : Nat) (cool : lift ≤ 80) : 160 + lift ≤ 240 := by omega
theorem hot (before time : Nat) (elapsed : 30 ≤ time) (used : before ≤ 10+14)
    (live : before ≤ time) : 290 ≤ 240 + 14*(time-before) := by omega
theorem afterSpring (d f s : Nat) (n : d+f+s ≤ 31) (q : f ≤ 10*d) :
    1336000 + f*4001 + s*3170 < 1451000 := by omega
theorem afterLowSpring (d f s : Nat) (n : d+f+s ≤ 36) (q : f ≤ 10*d) :
    1320000 + f*4001 + s*3170 < 1451000 := by omega

-- Split by attainable side height. These two tests are dual;
-- the latter one only uses a necessary inequality for a successor.
theorem noSplit (a b j : Nat) (p : j ≤ a) (s : b ≤ j) (gap : a < b) :
    False := by omega
theorem towerJoin (charged tail extra : Nat) (minCost : 124 ≤ charged + min 40 tail)
    (side : 335 ≤ extra) : 419 ≤ charged + min (tail+295) extra := by omega
theorem earlyGate (first leg : Nat) (p : 55 ≤ first)
    (q : 69 ≤ leg) : 124 ≤ first+leg := by omega
theorem lateGate (first leg : Nat) (p : 65 ≤ first)
    (q : 59 ≤ leg) : 124 ≤ first+leg := by omega
theorem west (n : Nat) (rise : 1416 ≤ 1379 + 5*n) : 8 ≤ n := by omega
theorem middle (first rest : Nat) (p : 64 ≤ first) (q : 124 ≤ rest) :
    603 ≤ first+80+rest+335 := by omega
theorem alternative : 603 ≤ 60+40+28-2+16+37+40+387 ∧
    603 ≤ 18+3*37-2+16+37+40+387 ∧ 603 ≤ 4*37-2+16+37+40+387 ∧
    603 ≤ 5*37-2+19+40+387 ∧ 603 ≤ 199+min (3*37+12+40+255) (4*37+259) := by decide
theorem sum (first mid east via : Nat) (m : 603 ≤ mid) (s : 592 ≤ first)
    (p : 447 ≤ east) (v : 568 ≤ via) :
    1784 ≤ min (first+mid+142+east) (first+mid+146+via) ∧
    1909 ≤ first+mid+146+via := by omega
theorem signGuard (p q r : Nat) (a : p < 1341) (b : q < 1784) (c : r < 1909) :
    p-15*37+20 ≤ 805 ∧ q-24*37+20 ≤ 915 ∧ r-26*37+20 ≤ 966 := by omega
-- The quantifier ranges only over successful suffixes of the
-- later arrival. Identity of these two sets is not an assumption.
theorem replace (A B : Nat → Prop) (a b : Nat)
    (early : a < b) (cover : ∀ s, B s → ∃ r, A r ∧ r ≤ s) :
    ∀ s, B s → ∃ r, A r ∧ a+r < b+s := by
  intro s hs
  obtain ⟨r, hr, h⟩ := cover s hs
  exact ⟨r, hr, by omega⟩
theorem toEast (g leg w b a : Nat)
    (charge : 1230 ≤ g ∧ 603 ≤ leg ∨ 1334 ≤ g ∧ 499 ≤ leg)
    (first : g+leg+146 ≤ w) (last : w+121 ≤ b)
    (offer : a ≤ 2099) : a < b := by omega
theorem notStrict : 1978+121 = 2099 := by decide
#print axioms earliest
#print axioms restart
#print axioms brick
#print axioms drop
#print axioms higher
#print axioms loan
#print axioms lowPlate
#print axioms settle
#print axioms erased
#print axioms paidEarly
#print axioms lag
#print axioms speed
#print axioms hot
#print axioms afterSpring
#print axioms afterLowSpring
#print axioms noSplit
#print axioms towerJoin
#print axioms earlyGate
#print axioms lateGate
#print axioms west
#print axioms middle
#print axioms alternative
#print axioms sum
#print axioms signGuard
#print axioms replace
#print axioms toEast
#print axioms notStrict
end Flume
