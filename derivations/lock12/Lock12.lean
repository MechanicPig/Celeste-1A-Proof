import Init
set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

namespace Lock12

-- A single supporting line for all first crossings; the constant is
-- not asserted reachable. Units are millipixels.
theorem clearEach {t h l f : Nat} (a : 40 ≤ t) (b : t ≤ l)
    (cap : h + 47*4001 ≤ 2767001 + t*4001)
    (rest : 1000*f ≤ max 2731000 h + (l-t)*4001) :
    40 ≤ l ∧ 1000*f + 47*4001 ≤ 2767001 + l*4001 := by
  omega

theorem low {t : Nat} (a : 40 ≤ t) : 2735001 + 47*4001 ≤ 2767001 + t*4001 := by omega

theorem fourteen {k g : Nat} (duration : k ≤ 14)
    (bound : g ≤ 4001 * min k 10 + 3170 * (k-10) ∨
             1 ≤ k ∧ g ≤ 4001*(k-1)) :
    g ≤ 4001*k ∧ g ≤ 52690 := by omega

theorem seam {l k f g : Nat} (a : 40 ≤ l)
    (bound : 1000*f + 47*4001 ≤ 2767001 + l*4001)
    (early : k ≤ 14 → g ≤ 4001*k ∧ g ≤ 52690)
    (land : 2797000 ≤ max 2744000 (1000*f + 1000) + g) : 55 ≤ l+k := by
  by_cases h : k ≤ 14
  · have := early h; omega
  · omega

theorem touch {m t : Nat} (a : 23 ≤ m) (b : m+15 ≤ t) :
    38 ≤ t := by omega
theorem down {u t : Nat} (a : 38 ≤ u) (b : u ≤ t)
    (cover : 2752 ≤ 2730 + 8*(t-u+1)) : 40 ≤ t := by omega
theorem carried {p t : Nat} (a : 37 ≤ p) (b : p ≤ t)
    (cover : 2776 ≤ 2730 + 14*(t-p+1)) : 40 ≤ t := by omega
theorem high {u t k : Nat} (a : 39 ≤ u) (b : u+15 ≤ t)
    (positive : 1 ≤ k) : 55 ≤ t+k := by omega

def add (x s : Nat) :=
  if s ≤ x+6000 then min (s+1000) (x+7000)
  else if s ≤ x+19000 then min (s+1000) (x+1000)
  else 0
def grants (x : Nat) : List Nat → Nat
  | [] => x
  | s::t => max (add x s) (grants x t)
def step (d x : Nat) := grants x [2944000,2976000,2984000,2992000] + d
def cap (h d : Nat) : Nat → Nat
  | 0 => h
  | n+1 => step d (cap h d n)

theorem mono {x y} (a : x ≤ y) (s : Nat) : add x s ≤ add y s := by
  unfold add; repeat' first | split | omega
theorem grow {x y} (a : x ≤ y) (l : List Nat) : grants x l ≤ grants y l := by
  induction l with
  | nil => exact a
  | cons s l ih => rw [grants,grants]; have := mono a s; omega
theorem taller (x : Nat) (l : List Nat) : x ≤ grants x l := by
  induction l with
  | nil => exact Nat.le_refl x
  | cons s l ih => rw [grants]; omega
inductive Can (h d : Nat) : Nat → Nat → Prop where
  | start {x} : x ≤ h → Can h d 0 x
  | move {i x y} : Can h d i x → y ≤ step d x → Can h d (i+1) y
theorem upper {h d t x} (p : Can h d t x) : x ≤ cap h d t := by
  induction p with
  | start a => exact a
  | move _ a ih =>
    rw [cap]
    exact Nat.le_trans a (Nat.add_le_add_right (grow ih _) _)
theorem ceiling {h d t u x} (p : Can h d t x) (n : t ≤ u) : x ≤ cap h d u := by
  induction n with
  | refl => exact upper p
  | @step k _ ih =>
    have := taller (cap h d k) [2944000,2976000,2984000,2992000]
    rw [cap]; unfold step; omega

-- (free prefix already paid, height ceiling, vertical step ceiling)
abbrev Supply := Nat × Nat × Nat
def rows : List Supply := [(0,2801001,4001),
  (9,2843000,4001),
  (10,2843000,4001),
  (11,2844000,4001),
  (12,2845000,4001),
  (13,2846000,4001),
  (14,2848000,4001),
  (15,2849000,4301),
  (16,2851000,4601),
  (17,2852000,4901),
  (18,2854000,5000),
  (19,2856000,5000),
  (20,2858000,5000),
  (21,2861000,5000),
  (22,2863000,5000),
  (23,2866000,5000),
  (24,2868000,5000),
  (25,2871000,5000),
  (26,2874000,5000),
  (27,2877000,5000),
  (28,2880000,5000),
  (29,2883000,5000),
  (30,2886000,5000),
  (31,2889000,5000),
  (32,2893000,5000),
  (33,2896000,5000),
  (34,2899000,5000),
  (35,2903000,5000),
  (36,2906000,5000)]
def pass (r : Supply) : Bool :=
  decide (cap r.2.1 r.2.2 (47-r.1) < 3019000)
theorem allCases : rows.all pass = true := by decide
theorem after {j h d t x} (s : (j,h,d) ∈ rows)
    (p : Can h d t x) (a : 3019000 ≤ x) : 48 ≤ j+t := by
  have h1 := List.all_eq_true.mp allCases (j,h,d) s
  simp only [pass, decide_eq_true_eq] at h1
  by_cases e : t ≤ 47-j
  · have := ceiling p e; omega
  · omega

theorem joint {l k r : Nat} (p : 55 ≤ l+k) (q : k+48 ≤ r) :
    183 ≤ l+r+80 := by omega
theorem alt {n : Nat}
    (h : 109+183 ≤ n ∨ 86+71+136 ≤ n ∨ 109+185 ≤ n ∨ 126+170 ≤ n) :
    292 ≤ n := by omega
theorem dark {t : Nat} (h : 3*37+5*37+104 ≤ t ∨ 3*37+7*37 ≤ t) :
    370 ≤ t := by omega
theorem westWall {t p k : Nat} (a : 2470 ≤ 2434+6*p) (b : k ≤ t-(p+7))
    (c : 19 ≤ k) : 32 ≤ t := by omega
theorem late {n : Nat} (h : 167+292+47 ≤ n ∨ 167+370 ≤ n ∨ 521 ≤ n) :
    506 ≤ n := by omega
theorem west {n : Nat} (h : 121+506 ≤ n ∨ 135+148+345 ≤ n) :
    627 ≤ n := by omega
theorem allPaid {d m e w : Nat} (a : 616 ≤ d) (b : 628 ≤ m)
    (c : d+m+157+506 ≤ e) (f : d+m+159+627 ≤ w) :
    1907 ≤ min e w ∧ 2030 ≤ w ∧ 32419 ≤ 17 * min e w ∧ 34510 ≤ 17*w ∧
    2887-1907=980 := by omega

#print axioms clearEach
#print axioms low
#print axioms fourteen
#print axioms seam
#print axioms touch
#print axioms down
#print axioms carried
#print axioms high
#print axioms mono
#print axioms grow
#print axioms taller
#print axioms upper
#print axioms ceiling
#print axioms allCases
#print axioms after
#print axioms joint
#print axioms alt
#print axioms dark
#print axioms westWall
#print axioms late
#print axioms west
#print axioms allPaid
end Lock12
