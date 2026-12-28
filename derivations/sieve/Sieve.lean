import Init
namespace Sieve

-- The only release of an unconstrained source is an old bank, the
-- initial velocity or the direction of an initial pending dash.
-- New large deposits in a closed slot cannot pay again in the slot.
inductive Hot (extra : Nat) : Nat → Prop
| initial : Hot extra 0
| bank {t : Nat} (live : t < 4) : Hot extra t
| launch {t : Nat} (issue : t ≤ 4) (ok : extra = 1) : Hot extra t
| impact {t k : Nat} (dir : k ≤ 4+extra) (age : t < k+4) : Hot extra t

theorem cooled {e t : Nat} (late : 8 + e ≤ t) (h : Hot e t) : False := by
  cases h <;> omega

theorem seals (h : Nat) (lower : 1019000 ≤ h)
    (short : h ≤ 974000 + 5000 + 8*4834 + 1000) : False := by omega

theorem gateBudget (a b c : Nat)
    (aa : a + 222 + 990 ≤ 2192) (bb : b + 557 + 259 + 469 ≤ 2192)
    (cc : c + 1113 + 222 ≤ 2192) :
    a+20 ≤ 1000 ∧ b+20 ≤ 986 ∧ c+20 ≤ 986 := by omega

theorem splits (a b c : Nat) (ha : a ≤ 1202) (hb : b ≤ 1217) (hc : c ≤ 1188) :
    a-222+20 ≤ 1000 ∧ b-259+28 ≤ 986 ∧ c-222+20 ≤ 986 := by omega

theorem motor (t calls : Nat) (hi : calls ≤ t+1) :
    min 30 (calls - 6 - 1) ≤ min 30 (t - 6) := by omega
-- Uniform form of the Bellman induction for all three charts.
def carry (x d top w : Nat) :=
  max x (min (x+d) top) + (if w = 0 then 0 else d)
def grant (z gate rise cap : Nat) :=
  if gate ≤ z then min (z+rise) cap else 0
theorem monotone {x y : Nat} (h : x ≤ y) (d top w g r c : Nat) :
    grant (carry x d top w) g r c ≤ grant (carry y d top w) g r c := by
  have k : carry x d top w ≤ carry y d top w := by unfold carry; omega
  unfold grant
  split <;> split <;> omega

structure Edge where
  src : Nat
  dst : Nat
  d : Nat
  top : Nat
  hook : Nat
  gate : Nat
  rise : Nat
  cap : Nat

def step (e : Edge) (x : Nat) : Nat :=
  grant (carry x e.d e.top e.hook) e.gate e.rise e.cap

inductive Flight (z : Nat) (legal : Nat → Edge → Prop) : Nat → Nat → Nat → Prop
| start (x) (h : x ≤ z) : Flight z legal 0 0 x
| later {n x : Nat} (e : Edge) (prev : Flight z legal n e.src x)
    (ok : legal n e) (y : Nat) (bound : y ≤ step e x) :
    Flight z legal (n+1) e.dst y

theorem enclose {z : Nat} {legal : Nat → Edge → Prop} (U : Nat → Nat → Nat)
    (base : z ≤ U 0 0)
    (arcs : ∀ t e, legal t e → step e (U t e.src) ≤ U (t+1) e.dst)
    {n i x : Nat} (h : Flight z legal n i x) : x ≤ U n i := by
  induction h with
  | start a ha => exact Nat.le_trans ha base
  | later e _ ok _ low ih =>
    exact Nat.le_trans low (Nat.le_trans (monotone ih _ _ _ _ _ _) (arcs _ e ok))

theorem kickoff (t fast slow : Nat) (tt : t ≤ 14)
    (count : fast+slow ≤ t) (paid : fast ≤ 10 ∨ fast+slow < t) :
    2744000 + fast*4001 + slow*3170 < 2797000 := by omega
-- A fresh request costs one non-rising read, not one slow read.
theorem request (t : Nat) (tt : t ≤ 14) :
    2744000 + (t-1)*4001 < 2797000 := by omega

theorem descent (n : Nat) (drop : 2751000 ≤ 2730000 + 3000 + n*4001) :
    5 ≤ n := by omega
theorem common (f l k q : Nat) (price : 24 ≤ l ∧ 23+q ≤ l)
    (top : 1000*f ≤ 2731000 + 4001*q)
    (terminal : 2797000 ≤ 1000*(f+1)+4001*k ∨ 15 ≤ k) :
    77 ≤ l + 38 + k := by omega
theorem localPrice (l r : Nat) (ls : 24 ≤ l) (rs : 39 ≤ r) (pair : 77 ≤ l+r) :
    157 ≤ min (min l 38 + min r 54 + 80) (min (4*40) (5*37)) := by omega
theorem upperChain (cut motor low rail : Nat)
    (c : 19 ≤ cut) (m : 19 ≤ motor) (b : 11 ≤ low) (r : 157 ≤ rail) :
    245 ≤ min (min (cut+motor+low-1+40) (28+23-2+40) + rail)
      (2*37+57+11+28-4+80) := by omega

theorem total (east rear west : Nat) (e : 155 ≤ east) (p : 245 ≤ rear)
    (w : 121 ≤ west) :
    let ee := min (east+rear+47) (min (east+296) 484)
    let ww := min (west+ee) (75+148+345)
    447 ≤ ee ∧ 568 ≤ ww ∧ 1827 ≤ 1259+ww ∧
    1702 ≤ min (1255+ee) (1259+ww) := by
  dsimp; omega
theorem strict (a b t u : Nat) (earlier : a < b) (sub : u ≤ t) :
    a+u < b+t := by omega
theorem special (t : Nat) :
    2087+t+375 = 2462+t ∧ 2462+447 = 2909 := by omega
#print axioms cooled
#print axioms seals
#print axioms gateBudget
#print axioms splits
#print axioms motor
#print axioms monotone
#print axioms enclose
#print axioms kickoff
#print axioms request
#print axioms descent
#print axioms common
#print axioms localPrice
#print axioms upperChain
#print axioms total
#print axioms strict
#print axioms special
end Sieve
