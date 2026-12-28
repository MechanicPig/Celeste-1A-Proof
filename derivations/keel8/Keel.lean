import Init
namespace Keel
set_option maxHeartbeats 420000000
set_option maxRecDepth 12000
-- All P motion units are 0.001 px. Brackets from independent atlas.
def pull (x c : Nat) := if x+500 ≥ c then max x c else x
def clip (x : Nat) :=
  if x ≥ 1858500 then pull x 1859000 else
  if x ≥ 1853500 then pull x 1854000 else
  if x ≥ 1850500 then pull x 1851000 else
  if x ≥ 1845500 then pull x 1846000 else
  if x ≥ 1842500 then pull x 1843000 else
  if x ≥ 1837500 then pull x 1838000 else
  if x ≥ 1810500 then pull x 1811000 else
  if x ≥ 1805500 then pull x 1806000 else
  if x ≥ 1802500 then pull x 1803000 else pull x 1798000

def walk (i : Nat) := if i ≤ 15 then 2667 else if i = 16 then 2417
    else if i = 17 then 2167 else if i = 18 then 1917 else 1751
def rate (p k t : Nat) :=
  if t < p then 1751 else if t = p then 0 else
  if t ≤ p+k then if t ≤ p+10 then 4001 else if t = p+11 then 2001 else 1751
  else walk (t-(p+k))

def cap (p k t : Nat) := if p=1 ∧ k=10 ∧ t=11 then 1824500 else 2000000
def edge (p k t x : Nat) :=
  let v := rate p k t
  min (cap p k t) (if v=0 then x else clip (x+v))
def course (p k : Nat) : Nat → Nat
| 0 => 1794500
| n+1 => edge p k (n+1) (course p k n)

-- Rate is an envelope. A simulated trajectory is not asserted to
-- attain it. h(p,k,t) is the applicable upper cap *if* it follows the
-- specified turn. Missing a legal turn would be a coverage defect.
def covered (p k : Nat) (f : Nat → Nat) (n : Nat) :=
  f 0 ≤ 1794500 ∧ ∀ d, d < n → ∀ x, f d ≤ x → f (d+1) ≤ edge p k (d+1) x
theorem majorize (p k : Nat) (f : Nat → Nat) (n : Nat)
    (h : covered p k f n) (i : Nat) (hi : i ≤ n) : f i ≤ course p k i := by
  induction i with
  | zero => exact h.1
  | succ i ih =>
    exact h.2 i hi _ (ih (by omega))

def trace (p k : Nat) :=
  decide (course p k 20 ≤ 1858345 ∧ course p k 21 ≤ 1861012 ∧ course p k 38 ≤ 1897839)
def tests (lo n : Nat) :=
  (List.range n).all fun i => (List.range 17).all fun j => trace (lo+i) (j+1)
theorem fastCheck : tests 1 10 = true := by decide
theorem centerCheck : tests 11 10 = true := by decide
theorem highCheck : tests 21 10 = true := by decide
theorem lastCheck : tests 31 9 = true := by decide

theorem tranche (lo n p k : Nat) (check : tests lo n = true)
    (l : lo ≤ p) (u : p < lo+n) (hok : 1 ≤ k) (lend : k ≤ 17) :
    trace p k = true := by
  have h := List.all_eq_true.mp check (p-lo) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp h (k-1) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le l, Nat.sub_add_cancel hok] at v

theorem dryBound (p k : Nat) (f : Nat → Nat) (rise : covered p k f 38)
    (start : 1 ≤ p) (fin : p ≤ 39) (age : 1 ≤ k) (last : k ≤ 17) :
    f 20 < 1858500 ∧ f 21 ≤ 1861012 ∧ f 38 < 1898500 := by
  have z : trace p k = true := by
    by_cases t : p < 11
    · exact tranche 1 10 p k fastCheck start (by omega) age last
    by_cases r : p < 21
    · exact tranche 11 10 p k centerCheck (by omega) (by omega) age last
    by_cases o : p < 31
    · exact tranche 21 10 p k highCheck (by omega) (by omega) age last
    exact tranche 31 9 p k lastCheck (by omega) (by omega) age last
  unfold trace at z
  have a := of_decide_eq_true z
  have h := majorize p k f 38 rise
  have w := h 20 (by decide)
  have b := h 21 (by decide)
  have c := h 38 (by decide)
  omega

def brake (n : Nat) :=
  let a := min 8 n
  (n-8)*2667 + max (751*a) (251*a*(a-1)/2)
def stop (n : Nat) := (if n=9 then 1861012 else 1862501) + brake n
theorem shelfCheck :
    ((List.range 10).all fun i => decide (stop i < 1871500)) = true ∧
    1872500 + 6*4001 < 1898500 ∧
    1794500+9*2830+21*2001+5000 < 1867500 ∧
    1794500+10*2830+21*2001+5000 < 1871500 ∧
    1794500+10*2830+29*2001+5000+4001 < 1898500 := by decide
theorem recovery (t n x : Nat) (first : 21 ≤ t) (last : t+n ≤ 30)
    (pressure : x ≤ stop n) : x < 1871500 := by
  have h := List.all_eq_true.mp shelfCheck.1 n (List.mem_range.mpr (by omega))
  exact Nat.lt_of_le_of_lt pressure (of_decide_eq_true h)

-- Horizontal reach after a small or old hot release.
def next (v : Nat × Nat) : Nat × Nat :=
  (max 325 (v.1+49),max 325 (max (v.2+49) ((1201*v.1+999)/1000+1)))
def sweep (n : Nat) (v : Nat × Nat) : Nat :=
  match n with
  | 0 => 0
  | i+1 =>
    let u := next v
    (max u.1 u.2 * 1000 / 60 + 1003)/1000+4 + sweep i u
theorem horizontalCheck :
    3097+sweep 11 (240,0) < 3268 ∧
    3107+sweep 10 (240,0) < 3268 ∧
    1802500 < 1804820 ∧ 15+29-1 > 42 := by decide

-- For last motor assistance H is the old one-sided bound.
def u48 : List Nat := [0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 31, 33, 36, 38, 41, 43, 46, 48]
def u56 : List Nat := [0, 0, 0, 1, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 16, 19, 21, 23, 26, 28, 31, 33, 36, 39, 42, 44, 47, 50, 53, 56]
def car (d : Nat) :=
  let p := d-15
  let r := min 42 (d+12)-15
  let y := max (1760+u48[p]!) (1752+u56[p]!)
  1000*(y+1+(if p>0 then 5 else 0)+u56[r]!) +
       (43-d)*(if p≤8 then 4001 else 5000)
theorem motorCheck :
    ((List.range 33).all fun i => decide (car (10+i) ≤ 1897033)) = true := by decide
theorem motor (j h : Nat) (lo : 10 ≤ j) (hi : j ≤ 42)
    (bound : h ≤ car j) : h < 1899000 := by
  have v := List.all_eq_true.mp motorCheck (j-10) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at v
  have z := of_decide_eq_true v
  omega

theorem priceCheck :
  28-2+23 ≥ 43 ∧
  1795000 + 25*4001 < 1899000 ∧ 3+26 ≥ 29 ∧
  362-23+29 ≥ 368 ∧ 361-35+43 ≥ 368 ∧
  8*37+36+28+23 ≥ 368 ∧ 360+15 ≥ 368 ∧
  362-18+21+3 ≥ 368 ∧ 7*40+20+44+23+1 ≥ 368 ∧
  5*37+4*40+23 ≥ 368 ∧ 69+56+43+120 = 288 := by decide

theorem cross (t u v later : Nat) (old : t+u+min v 40 ≥ 168)
    (cost : later ≥ min 368 (v+40+288)) : 576 ≤ t+u+80+later := by omega
theorem chapter (first mid tail : Nat) (front : 663 ≤ first)
    (routes : 699 ≤ mid) (fork : 710 ≤ tail) :
    2072 ≤ first + mid + tail := by omega

-- checks below
#print axioms majorize
#print axioms fastCheck
#print axioms centerCheck
#print axioms highCheck
#print axioms lastCheck
#print axioms tranche
#print axioms dryBound
#print axioms shelfCheck
#print axioms recovery
#print axioms horizontalCheck
#print axioms motorCheck
#print axioms motor
#print axioms priceCheck
#print axioms cross
#print axioms chapter
end Keel
