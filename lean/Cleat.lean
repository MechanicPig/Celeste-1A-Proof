import Jib

namespace Cleat

-- Stamina is rounded up to half units. A pending refund adds 55.
theorem escrow {s e n : Int} (p : s + e ≤ 55*n) (nonneg : 0 ≤ e) :
    (0 < s → 0 < n ∧ s-55 ≤ 55*(n-1)) ∧
    (s-55) + 55 ≤ 55*n ∧ (s+e) + 0 ≤ 55*n := by omega

theorem reset {s e : Int} (p : s ≤ 220) (r : e ≤ 55) :
    s+e ≤ 55*5 ∧ s ≤ 55*4 := by omega

-- The last jump from the shelf is at take. A launch from the lower
-- wall at pulse has to have lost all of its rise by take - 1.
structure Calendar where
  take : Nat
  pulse : Nat
  launch : 65 ≤ take ∧ take ≤ 67
  summit : 65 < take → 27000 ≤ (76-take)*1751 + 2*4001 + 1000
  drag : 58 ≤ pulse → 10500000 ≤ (take-1-pulse)*1500005

theorem expiry (p : Calendar) : p.take = 65 ∧ p.pulse ≤ 57 := by
  have := p.launch
  have := p.summit
  have := p.drag
  omega

-- A fast east velocity is >130. Between P54 and P62 the east wall
-- does not open before the horizontal move. An older high deposit
-- cannot be paid in this part of the shaft (see the reversal argument).
-- last = date of last fast write, or zero, even if already expired.
inductive Shaft (pulse : Nat) : Nat → Int → Bool → Nat → Prop where
  | enter {x : Int} : Shaft pulse 54 x false 0
  | advance {t last stamp : Nat} {x y : Int} {fast next : Bool}
      (prev : Shaft pulse t x fast last)
      (east : y ≤ 140)
      (air : next = true → x + 2 ≤ y)
      (grant : next = true → fast = true ∨ (t+1 ≤ pulse ∧ 138 ≤ x))
      (write : last < stamp → stamp = t+1 ∧ (fast = true ∨ t+1 ≤ pulse)) :
      Shaft pulse (t+1) y next stamp

theorem edge {pulse t m : Nat} {x : Int} {fast : Bool} (h : Shaft pulse t x fast m) :
    (fast = true → x = 140 ∧ t ≤ pulse) ∧ m ≤ pulse+1 := by
  induction h with
  | enter => simp
  | @advance t last stamp x y fast next prev east air grant write ih =>
    constructor
    · intro yes
      have rise := air yes
      rcases grant yes with old | new
      · have := ih.1 old
        omega
      · omega
    · by_cases later : last < stamp
      · obtain ⟨_, old | new⟩ := write later
        · have := ih.1 old
          omega
        · omega
      · omega

theorem spent {p : Calendar} {m : Nat} {x : Int} {f : Bool}
    (h : Shaft p.pulse 62 x f m) : f = false ∧ m+4 < 63 := by
  have a := expiry p
  have b := edge h
  cases f
  · exact ⟨rfl, by omega⟩
  · have := b.1 rfl
    omega

-- Ceiling after each of the eleven moves P65 to P75. The first
-- includes the ground jump; the remaining ten are free air moves.
inductive Coast : Nat → Int → Int → Prop where
  | ground {v : Int} (jump : v ≤ 171) : Coast 0 v v
  | air {i : Nat} {v w s : Int} (p : Coast i v s)
      (drive : w ≤ 90 ∨ w+4 ≤ v) : Coast (i+1) w (s+w)

def budget : Nat → Int
  | 0 => 171
  | i+1 => budget i + (171 - 4*((i:Int)+1))

theorem drag {i : Nat} {v s : Int} (p : Coast i v s) (n : i ≤ 10) :
    v ≤ 171-4*(i:Int) ∧ s ≤ budget i := by
  induction p with
  | ground jump =>
    rw [budget]
    omega
  | air p drive ih =>
    have prev := ih (by omega)
    rw [budget]
    omega

structure Trace where
  p : Calendar
  x : Int
  f : Bool
  m : Nat
  body : Shaft p.pulse 62 x f m
  y : Int
  exit : 175 ≤ y
  coast : p.take = 65 → f = false → m+4 < 63 →
    ∃ v s : Int, Coast 10 v s ∧ 60000 * (y-x-1) ≤ 1000 * (260+s) + 100

theorem reject (p : Trace) : False := by
  have w := spent p.body
  obtain ⟨v,s,h,r⟩ := p.coast (expiry p.p).1 w.1 w.2
  have cap := drag h (by decide)
  have val : budget 10 = 1661 := by decide
  have last := p.exit
  have east : p.x ≤ 140 := by
    have path := p.body
    cases path with
    | advance _ e => exact e
  omega

-- In room 4 first entry is billed at 521 after prepaying any actual
-- carrier rise. If exactly four predecessors suffice they are all
-- non-vertical dashes or ordinary moves, which is too little height.
theorem entry {foot grant : Nat} (h : foot ≤ 513) (v : grant ≤ 8)
    (wide : foot = 513 → grant < 8) : foot + 1 + grant ≤ 521 := by omega

theorem fifth {base count : Nat} (b : base ≤ 521)
    (cost : count ≤ 4 → 547000 ≤ 1000*base + (count+4)*3201) :
    5 ≤ count := by omega

-- Speeds in thousandths; a +40 requires a wall to the east. All the
-- active large-speed steps must actually occupy their columns.
structure Five (v : Int) where
  x : Nat → Int
  r : Nat → Int
  u : Nat → Int
  n : Nat
  h : Nat
  base : h ≤ 521
  tail : n ≤ 4 → 547000 ≤ 1000*h + (n+4)*3201
  west : 5 ≤ n → 908 ≤ x 0
  east : x 5 ≤ 932
  rem : ∀ i, i ≤ 5 → -500 ≤ r i ∧ r i ≤ 500
  step : ∀ i, i ≤ 4 → 5 ≤ n → Jib.Free (x i) (x (i+1)) (r i) (r (i+1)) (u i)
  power : 342000 < v → v ≤ u 4 + 41000
  prev : ∀ i, i < 4 → 5 ≤ n → 301000 < u (i+1) →
    x (i+1) ≤ (if i = 3 then 927 else 922) → u (i+1) ≤ u i

theorem width {v : Int} (p : Five v) : v ≤ 342000 := by
  apply Classical.byContradiction
  intro fast
  have n := fifth p.base p.tail
  have top := p.power (by omega)
  have e := p.east
  have w := p.west n
  have r5 := p.rem 5 (by decide)
  have r4 := p.rem 4 (by decide)
  have s4 : p.u 4-100 ≤ 60*((p.x 5-p.x 4)*1000 + p.r 5-p.r 4) :=
    p.step 4 (by decide) n (by omega)
  have t3 : p.u 4 ≤ p.u 3 :=
    p.prev 3 (by decide) n (by change 301000 < p.u 4; omega)
      (by change p.x 4 ≤ 927; omega)
  have r3 := p.rem 3 (by decide)
  have s3 : p.u 3-100 ≤ 60*((p.x 4-p.x 3)*1000 + p.r 4-p.r 3) :=
    p.step 3 (by decide) n (by omega)
  have t2 : p.u 3 ≤ p.u 2 :=
    p.prev 2 (by decide) n (by change 301000 < p.u 3; omega)
      (by change p.x 3 ≤ 922; omega)
  have r2 := p.rem 2 (by decide)
  have s2 : p.u 2-100 ≤ 60*((p.x 3-p.x 2)*1000 + p.r 3-p.r 2) :=
    p.step 2 (by decide) n (by omega)
  have t1 : p.u 2 ≤ p.u 1 :=
    p.prev 1 (by decide) n (by change 301000 < p.u 2; omega)
      (by change p.x 2 ≤ 922; omega)
  have r1 := p.rem 1 (by decide)
  have s1 : p.u 1-100 ≤ 60*((p.x 2-p.x 1)*1000 + p.r 2-p.r 1) :=
    p.step 1 (by decide) n (by omega)
  have t0 : p.u 1 ≤ p.u 0 :=
    p.prev 0 (by decide) n (by change 301000 < p.u 1; omega)
      (by change p.x 1 ≤ 922; omega)
  have r0 := p.rem 0 (by decide)
  have s0 : p.u 0-100 ≤ 60*((p.x 1-p.x 0)*1000 + p.r 1-p.r 0) :=
    p.step 0 (by decide) n (by omega)
  omega

def Port (j : Nat) : Prop := ∃ v : Int, Nonempty (Five v) ∧ (v ≤ 342000 → 77 ≤ j)

theorem late {j} (p : Port j) : 77 ≤ j := by
  obtain ⟨_, ⟨h⟩, rate⟩ := p
  exact rate (width h)

inductive Passage : Nat → Prop where
  | plain {i j : Nat} (first : 75 ≤ i)
      (high : i = 75 → j ≤ 82 → Nonempty Trace)
      (brim : i = 76 → 82 ≤ j)
      (narrow : i = 77 → 81 ≤ j)
      (old : 78 ≤ i → i ≤ 80 → 80 ≤ j)
      (wide : 81 ≤ i → i ≤ 83 → Port j)
      (free : 74 ≤ j) : Passage (i+j+80)
  | rebuild {i j : Nat} (pre : 122 ≤ i)
      (port : i ≤ 123 → Port j) (free : 74 ≤ j) : Passage (i+j+40)
  | back {i j : Nat} (pre : 124 ≤ i) (post : 114 ≤ j) : Passage (i+j)
  | elsewhere {i j : Nat} (pre : 115 ≤ i) (post : 128 ≤ j) : Passage (i+j)

theorem price {n} (h : Passage n) : 238 ≤ n := by
  cases h with
  | @plain i j first high brim narrow old wide free =>
    have b : i = 75 → 83 ≤ j := by
      intro e
      apply Classical.byContradiction
      intro q
      exact (high e (by omega)).elim reject
    have w : 81 ≤ i → i ≤ 83 → 77 ≤ j := fun x y => late (wide x y)
    clear high wide
    omega
  | @rebuild i j pre port free =>
    have a : i ≤ 123 → 77 ≤ j := fun x => late (port x)
    clear port
    omega
  | back pre post | elsewhere pre post => omega

theorem viaWest {t : Nat} (h : Shoal.Bill Passage 3 .west t) : 2743 ≤ t :=
  Shoal.total (by decide) price h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Shoal.Bill Passage 3 f t)
    {t : Nat} (w : feasible t) : 2695 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := Shoal.total (by decide) price h
    cases f <;> simp [Shoal.rate] at q <;> omega
  omega

theorem times : 2695*17=45815 ∧ 2743*17=46631 ∧ 2887-2695=192 ∧
    192*17=3264 := by decide

#print axioms escrow
#print axioms reset
#print axioms expiry
#print axioms edge
#print axioms spent
#print axioms drag
#print axioms reject
#print axioms entry
#print axioms fifth
#print axioms width
#print axioms late
#print axioms price
#print axioms viaWest
#print axioms chapter
#print axioms times
end Cleat
