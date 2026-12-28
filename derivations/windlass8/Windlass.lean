import Init
set_option maxHeartbeats 25000000
set_option maxRecDepth 9000
namespace Windlass

-- One of the eight half-spaces, on a common exact coordinate grid.
-- res is the free displacement rounding relation; no assumption that
-- the old box actually attains all of its endpoint values together.
theorem arcStep (k v b next d old : Nat)
    (res : next+v ≤ b+360*d+1) (cap : k*v+b ≤ old) :
    (k+1)*v+next ≤ old+360*d+1 := by
  rw [Nat.succ_mul]
  omega

theorem arcJoin (k x a b : Nat)
    (receipt : k*x ≤ a ∨ k*x ≤ b) : k*x ≤ max a b := by omega
theorem arcAxis (k y v b m : Nat) (h : k*v+b ≤ m)
    (a : 1 ≤ k) (l : m ≤ k*y) : v ≤ y := by
  have g : k*v ≤ k*y := by omega
  exact Nat.le_of_mul_le_mul_left g a
theorem arcFee (k b v u e m : Nat) (h : k*v+b ≤ m)
    (g : u ≤ v+e) : k*u+b ≤ m+k*e := by
  have a := Nat.mul_le_mul_left k g
  rw [Nat.mul_add] at a
  omega
theorem arcBrake (k b v u m : Nat) (h : k*v+b ≤ m)
    (g : u+25 ≤ v) : k*u+b+k*25 ≤ m := by
  have a := Nat.mul_le_mul_left k g
  rw [Nat.mul_add] at a
  omega
theorem arcSentinel (v m : Nat) (h : v ≤ m) :
    min m 65535 = 65535 ∨ v ≤ min m 65535 := by omega
theorem tiltWidth (a b d : Int) (r : -48 ≤ d ∧ d ≤ 48)
    (p : a≥0) (q : b≥0) :
    3600*d+b+5 ≥ -172800 ∧ -3600*d+a+5 ≥ -172800 := by omega
theorem tiltTrap : (3600*84-5)/10 > 30000 := by decide

-- A first activation is a price-paid skin, not a fresh chamber.
theorem firstOn (a b n : Nat) (r : a≤31 ∨ b≤31)
    (h : a≤31 ∨ b>31) (s : a≥20)
    (f : a≤n) : (20 ≤ a ∧ a ≤ 21) ∨ (22 ≤ a ∧ a ≤ 25) ∨
    (26 ≤ a ∧ a≤31 ∧ a≤n) := by omega

theorem stretch {a t n s : Nat} (lo : a≤t) (post : t+s≤n) :
    s≤n-a := by omega
theorem carrierRows (t e : Nat)
    (p : 20≤t ∧ t≤31) (h : t+e≤71) :
    (t≤21 ∧ e≤51) ∨ (22≤t ∧ t≤25 ∧ e≤49) ∨ (26≤t ∧ e≤45) := by omega
theorem releaseAfter (j w t : Nat)
    (delay : t+7≤w) (shift : w+3≤j) : t+10≤j ∧ w+12≤j+9 := by omega
theorem differentRails (a b : Int) (u : a≤3188) (e : 3233≤b)
    (p : b-a ≤ 3*14) : False := by omega
theorem foreignTime (v a b j p : Nat)
    (start : v+7≤p) (gap : p+3≤j)
    (d : b≤p+12) (e : b≤a) :
    v+10≤j ∧ b≤min a (j+9) := by omega
theorem afterLast (endH h carried ticks rate left : Nat)
    (r : endH≤h+carried+ticks*rate) (t : ticks≤left)
    (p : h+carried+left*rate<1899000) : endH<1899000 := by
  have := Nat.mul_le_mul_right rate t
  omega
theorem winchCold (v t c : Nat) (b : 72≤v) (w : 47≤t) (q : t+26≤c) :
    72≤min v c := by omega

-- Price shifting at the only terminal suffix. No comparison of
-- hypothetical states or assertion of equal optimal suffix times.
theorem reserve (a b c x : Nat) (floor : a≥1) (cross : b≥x)
    (lo : 23≤c) (ice : a≤12 → 43≤c) : 1+x+35≤a+b+c := by
  by_cases h : a≤12
  · have := ice h
    omega
  · omega
theorem lowWindow (g n : Nat) (start : g≤1548) (a : n≤3) :
    g+6+n*13 < 1667 := by omega
theorem highWindow (g n : Nat) (start : 1885≤g) (a : n≤3) :
    1856+8*n < g := by omega
theorem western (n g : Nat) (drop : 1844≤g) (h : n≤5) :
    1786+9*n < g := by omega
theorem absClock (n a : Nat) (closed : a≤1898000) (target : 1899000≤n)
    (h : n≤a) : False := by omega

-- Time-free cover of three stages. Finite C++ membership checks and
-- the containment of each real move are separate premises.
inductive Prefix {α : Type} (start : α → Prop) (run : α → α → Prop) : α → Prop where
  | boot {x} (p : start x) : Prefix start run x
  | more {x y} (p : Prefix start run x) (q : run x y) : Prefix start run y

theorem anyLength {α : Type} {start : α → Prop} {a b c : α → α → Prop}
    {gate mid late : α → Prop}
    (root : ∀ x, start x → gate x)
    (ab : ∀ x y, gate x → a x y → mid y)
    (bc : ∀ x y, mid x → b x y → late y)
    (ca : ∀ x y, late x → c x y → gate y)
    {u : α}
    (p : Prefix start (fun x y => ∃ v w, a x v ∧ b v w ∧ c w y) u) :
    gate u := by
  induction p with
  | boot h => exact root _ h
  | more _ h ih =>
    obtain ⟨v,w,e,f,g⟩ := h
    exact ca _ _ (bc _ _ (ab _ _ ih e) f) g

def band0 : List Nat := [1896540, 1895370, 1892369, 1890368, 1887367, 1885366, 1894029, 1892028, 1891027, 1888026, 1887025, 1885024, 1884023, 1887192, 1892542, 1895380, 1898000, 1895000, 1893000, 1891000, 1888000, 1886000, 1883000, 1880000, 1877000, 1874000, 1872000, 1869000, 1867000, 1869000, 1867000, 1864000, 1862000, 1859000, 1854000, 1878365, 1874364, 1872040, 1868870, 1866700, 1864530, 1862360, 1860190, 1858189, 1855188, 1853187, 1850186, 1848185, 1846184, 1844860, 1843690, 1842520, 1841350, 1840180, 1839010, 1838009, 1836008, 1835007, 1833006, 1832005, 1830004, 1829003, 1827002, 1823001]
theorem day0 : band0.all (fun e => decide (e < 1899000)) = true := by decide +kernel
theorem seen0 (d : Nat) (p : d∈band0) : d < 1899000 :=
    of_decide_eq_true (List.all_eq_true.mp day0 d p)
def band1 : List Nat := [1859700, 1858530, 1856360, 1855190, 1852189, 1850188, 1854019, 1852018, 1851017, 1848016, 1847015, 1845014, 1844013, 1843832, 1844522, 1843690, 1843000, 1839000, 1836000, 1833000, 1830000, 1827000, 1824000, 1821000, 1818000, 1843187, 1839186, 1836185, 1832184, 1829860, 1827690, 1825520, 1823350, 1822180, 1820010, 1818009, 1815008, 1813007, 1811006, 1809005, 1807004, 1805003, 1803002, 1801001]
theorem day1 : band1.all (fun e => decide (e < 1899000)) = true := by decide +kernel
theorem seen1 (d : Nat) (p : d∈band1) : d < 1899000 :=
    of_decide_eq_true (List.all_eq_true.mp day1 d p)
abbrev Edge := Nat × Nat × Nat
inductive Travel (es : List Edge) : Nat → Nat → Prop where
  | root : Travel es 0 0
  | buy {i j c f n : Nat} : Travel es i f → (i,j,c) ∈ es → f+c ≤ n → Travel es j n
def Prices (p : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (p e.2.1 ≤ p e.1 + e.2.2)
theorem paid {es : List Edge} (p : Nat → Nat) (z : p 0 = 0)
    (k : Prices p es = true) {i f : Nat} (walk : Travel es i f) : p i ≤ f := by
  unfold Prices at k
  induction walk with
  | root => exact Nat.le_of_eq z
  | @buy i j c a n _ h y ih =>
    have b : p j ≤ p i + c := of_decide_eq_true (List.all_eq_true.mp k (i,j,c) h)
    omega

def arrival : List Nat := [0, 226, 288, 354, 315, 263, 329, 329, 397, 329, 329, 395, 476, 356, 356, 385, 356, 300, 366, 366, 390, 377, 393, 457, 366, 337, 366, 366, 366, 366, 393, 366, 436, 517, 537, 598, 540, 555, 397, 417, 426, 481, 499, 440, 434, 520, 444, 512, 558, 566, 578, 554, 607, 596, 710, 566, 581, 522, 596, 493, 467, 568, 534, 621, 557, 510, 607, 634, 640, 635, 595, 648, 642, 563, 637, 615, 629, 575, 710, 598, 632, 656, 639]
def toll (i : Nat) : Nat := arrival.getD i 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 288),
  (0, 3, 354),
  (0, 4, 315),
  (1, 1, 0),
  (1, 5, 37),
  (2, 1, 0),
  (2, 6, 41),
  (2, 7, 41),
  (2, 8, 740),
  (2, 9, 41),
  (2, 10, 41),
  (3, 1, 0),
  (3, 11, 41),
  (3, 12, 122),
  (4, 1, 0),
  (4, 13, 41),
  (4, 14, 41),
  (4, 15, 70),
  (4, 16, 41),
  (5, 1, 0),
  (5, 17, 37),
  (6, 1, 0),
  (6, 18, 37),
  (6, 19, 37),
  (6, 13, 37),
  (7, 1, 0),
  (7, 13, 41),
  (7, 20, 61),
  (7, 21, 48),
  (8, 1, 0),
  (8, 13, 41),
  (8, 22, 41),
  (8, 23, 60),
  (8, 16, 41),
  (9, 1, 0),
  (9, 17, 37),
  (9, 24, 37),
  (9, 25, 37),
  (9, 26, 37),
  (9, 27, 37),
  (9, 13, 37),
  (9, 28, 37),
  (9, 29, 37),
  (9, 16, 37),
  (10, 1, 0),
  (10, 6, 37),
  (10, 13, 37),
  (10, 22, 737),
  (10, 30, 737),
  (10, 9, 37),
  (10, 31, 37),
  (11, 1, 0),
  (11, 13, 41),
  (11, 32, 41),
  (11, 21, 41),
  (12, 1, 0),
  (12, 33, 41),
  (12, 34, 61),
  (12, 35, 122),
  (12, 36, 64),
  (12, 37, 79),
  (13, 1, 0),
  (13, 6, 41),
  (13, 38, 41),
  (13, 8, 41),
  (13, 9, 41),
  (13, 16, 41),
  (14, 1, 0),
  (14, 13, 41),
  (14, 39, 61),
  (14, 21, 41),
  (15, 1, 0),
  (15, 13, 41),
  (15, 22, 41),
  (15, 40, 41),
  (15, 41, 96),
  (16, 1, 0),
  (16, 6, 37),
  (16, 13, 37),
  (16, 22, 37),
  (16, 30, 37),
  (16, 9, 37),
  (16, 31, 37),
  (17, 1, 0),
  (17, 5, 37),
  (17, 25, 37),
  (18, 1, 0),
  (18, 26, 37),
  (19, 1, 0),
  (19, 26, 37),
  (19, 18, 37),
  (19, 6, 37),
  (19, 28, 37),
  (19, 29, 37),
  (20, 1, 0),
  (20, 22, 41),
  (20, 42, 109),
  (21, 1, 0),
  (21, 13, 41),
  (21, 22, 41),
  (21, 43, 63),
  (21, 16, 41),
  (22, 1, 0),
  (22, 13, 41),
  (22, 44, 41),
  (22, 21, 41),
  (23, 1, 0),
  (23, 13, 41),
  (23, 22, 41),
  (23, 40, 41),
  (23, 45, 84),
  (24, 1, 0),
  (24, 25, 37),
  (24, 26, 37),
  (25, 1, 0),
  (25, 17, 37),
  (25, 24, 37),
  (26, 1, 0),
  (26, 24, 37),
  (26, 25, 37),
  (26, 18, 37),
  (26, 27, 37),
  (26, 19, 37),
  (27, 1, 0),
  (27, 17, 37),
  (27, 24, 37),
  (27, 25, 37),
  (27, 26, 37),
  (28, 1, 0),
  (28, 24, 37),
  (28, 25, 37),
  (28, 26, 37),
  (28, 27, 37),
  (28, 19, 37),
  (28, 29, 37),
  (28, 9, 37),
  (29, 1, 0),
  (29, 17, 37),
  (29, 24, 37),
  (29, 25, 37),
  (29, 27, 37),
  (29, 19, 37),
  (29, 6, 37),
  (29, 13, 37),
  (29, 28, 37),
  (29, 9, 37),
  (30, 1, 0),
  (30, 13, 41),
  (30, 22, 41),
  (30, 46, 51),
  (30, 16, 41),
  (31, 1, 0),
  (31, 24, 37),
  (31, 25, 37),
  (31, 26, 37),
  (31, 18, 37),
  (31, 27, 37),
  (31, 19, 37),
  (31, 6, 37),
  (31, 28, 37),
  (31, 29, 37),
  (31, 9, 37),
  (31, 16, 37),
  (32, 1, 0),
  (32, 22, 41),
  (32, 47, 76),
  (33, 1, 0),
  (33, 22, 41),
  (33, 48, 41),
  (34, 1, 0),
  (34, 49, 41),
  (34, 50, 41),
  (35, 1, 0),
  (35, 51, 41),
  (35, 52, 41),
  (35, 53, 41),
  (35, 54, 112),
  (35, 55, 41),
  (36, 1, 0),
  (36, 22, 41),
  (36, 49, 41),
  (36, 56, 41),
  (36, 57, 41),
  (36, 55, 41),
  (37, 1, 0),
  (37, 49, 41),
  (37, 51, 41),
  (37, 58, 41),
  (37, 53, 41),
  (38, 1, 0),
  (38, 13, 41),
  (38, 44, 55),
  (38, 21, 48),
  (39, 1, 0),
  (39, 22, 41),
  (39, 59, 76),
  (40, 1, 0),
  (40, 13, 41),
  (40, 22, 41),
  (40, 60, 41),
  (40, 16, 41),
  (41, 1, 0),
  (41, 22, 41),
  (41, 49, 87),
  (41, 61, 87),
  (41, 57, 41),
  (41, 55, 87),
  (42, 1, 0),
  (42, 62, 41),
  (42, 51, 61),
  (42, 63, 122),
  (42, 64, 64),
  (42, 55, 79),
  (43, 1, 0),
  (43, 13, 41),
  (43, 22, 41),
  (43, 40, 41),
  (43, 45, 84),
  (44, 1, 0),
  (44, 22, 41),
  (44, 65, 76),
  (45, 1, 0),
  (45, 22, 41),
  (45, 49, 46),
  (45, 66, 87),
  (45, 57, 41),
  (45, 55, 46),
  (46, 1, 0),
  (46, 13, 41),
  (46, 22, 41),
  (46, 40, 41),
  (46, 45, 76),
  (47, 1, 0),
  (47, 62, 41),
  (47, 51, 61),
  (47, 67, 122),
  (47, 64, 64),
  (47, 55, 79),
  (48, 1, 0),
  (48, 49, 41),
  (48, 51, 41),
  (48, 68, 82),
  (48, 53, 41),
  (48, 55, 41),
  (49, 1, 0),
  (49, 22, 41),
  (49, 52, 41),
  (50, 1, 0),
  (50, 49, 41),
  (50, 51, 41),
  (50, 69, 57),
  (50, 53, 41),
  (50, 55, 41),
  (51, 1, 0),
  (51, 49, 41),
  (51, 70, 41),
  (52, 1, 0),
  (52, 49, 41),
  (52, 51, 41),
  (52, 71, 41),
  (52, 53, 41),
  (52, 55, 41),
  (53, 1, 0),
  (53, 22, 41),
  (53, 49, 41),
  (53, 52, 41),
  (53, 57, 41),
  (53, 55, 41),
  (55, 1, 0),
  (55, 49, 41),
  (55, 51, 41),
  (55, 52, 41),
  (55, 53, 41),
  (56, 1, 0),
  (56, 49, 41),
  (56, 51, 41),
  (56, 72, 61),
  (56, 53, 41),
  (56, 55, 41),
  (57, 1, 0),
  (57, 13, 41),
  (57, 22, 41),
  (57, 40, 41),
  (57, 73, 41),
  (58, 1, 0),
  (58, 49, 41),
  (58, 51, 41),
  (58, 74, 41),
  (58, 53, 41),
  (58, 55, 41),
  (59, 1, 0),
  (59, 62, 41),
  (59, 51, 61),
  (59, 75, 122),
  (59, 64, 64),
  (59, 55, 79),
  (60, 1, 0),
  (60, 13, 41),
  (60, 22, 41),
  (60, 40, 41),
  (60, 45, 76),
  (61, 1, 0),
  (61, 49, 41),
  (61, 51, 41),
  (61, 76, 61),
  (61, 53, 41),
  (61, 55, 41),
  (62, 1, 0),
  (62, 22, 41),
  (62, 77, 41),
  (63, 1, 0),
  (63, 51, 41),
  (63, 52, 41),
  (63, 53, 41),
  (63, 78, 99),
  (63, 55, 41),
  (64, 1, 0),
  (64, 22, 41),
  (64, 49, 41),
  (64, 79, 41),
  (64, 57, 41),
  (64, 55, 41),
  (65, 1, 0),
  (65, 62, 41),
  (65, 51, 61),
  (65, 80, 122),
  (65, 64, 64),
  (65, 55, 79),
  (66, 1, 0),
  (66, 49, 41),
  (66, 51, 41),
  (66, 81, 49),
  (66, 53, 41),
  (66, 55, 41),
  (67, 1, 0),
  (67, 51, 41),
  (67, 52, 41),
  (67, 53, 41),
  (67, 78, 99),
  (67, 55, 41),
  (68, 1, 0),
  (68, 51, 41),
  (68, 52, 41),
  (68, 53, 41),
  (68, 78, 83),
  (68, 55, 41),
  (69, 1, 0),
  (69, 51, 41),
  (69, 52, 41),
  (69, 53, 41),
  (69, 78, 75),
  (69, 55, 41),
  (70, 1, 0),
  (70, 49, 41),
  (70, 51, 41),
  (70, 71, 57),
  (70, 53, 41),
  (70, 55, 41),
  (71, 1, 0),
  (71, 51, 41),
  (71, 52, 41),
  (71, 53, 41),
  (71, 78, 63),
  (71, 55, 41),
  (72, 1, 0),
  (72, 51, 41),
  (72, 52, 41),
  (72, 53, 41),
  (72, 78, 83),
  (72, 55, 41),
  (73, 1, 0),
  (73, 22, 41),
  (73, 49, 46),
  (73, 52, 46),
  (73, 57, 41),
  (73, 55, 46),
  (74, 1, 0),
  (74, 51, 41),
  (74, 52, 41),
  (74, 53, 41),
  (74, 78, 75),
  (74, 55, 41),
  (75, 1, 0),
  (75, 51, 41),
  (75, 52, 41),
  (75, 53, 41),
  (75, 78, 99),
  (75, 55, 41),
  (76, 1, 0),
  (76, 51, 41),
  (76, 52, 41),
  (76, 53, 41),
  (76, 78, 83),
  (76, 55, 41),
  (77, 1, 0),
  (77, 49, 41),
  (77, 51, 41),
  (77, 71, 82),
  (77, 53, 41),
  (77, 55, 41),
  (79, 1, 0),
  (79, 49, 41),
  (79, 51, 41),
  (79, 82, 41),
  (79, 53, 41),
  (79, 55, 41),
  (80, 1, 0),
  (80, 51, 41),
  (80, 52, 41),
  (80, 53, 41),
  (80, 78, 99),
  (80, 55, 41),
  (81, 1, 0),
  (81, 51, 41),
  (81, 52, 41),
  (81, 53, 41),
  (81, 78, 69),
  (81, 55, 41),
  (82, 1, 0),
  (82, 51, 41),
  (82, 52, 41),
  (82, 53, 41),
  (82, 78, 83),
  (82, 55, 41)]

theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem door {v t : Nat} (h : Travel routes v t) (j : v=54 ∨ v=78) : 710 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact a
theorem total (a b c d i : Nat) (via : Travel routes i c) (k : i=54 ∨ i=78)
    (first : 772≤a) (inlet : 157≤b) (tail : 882≤d) :
    2521 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem west (a b c d i : Nat) (via : Travel routes i c) (k : i=54 ∨ i=78)
    (first : 772≤a) (inlet : 157≤b) (tail : 950≤d) :
    2589 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem time : 2521*17=42857 ∧ 2589*17=44013 ∧ 2887-2521=366 := by decide

#print axioms arcStep
#print axioms arcJoin
#print axioms arcAxis
#print axioms arcFee
#print axioms arcBrake
#print axioms arcSentinel
#print axioms tiltWidth
#print axioms tiltTrap
#print axioms firstOn
#print axioms stretch
#print axioms carrierRows
#print axioms releaseAfter
#print axioms differentRails
#print axioms foreignTime
#print axioms afterLast
#print axioms winchCold
#print axioms reserve
#print axioms lowWindow
#print axioms highWindow
#print axioms western
#print axioms absClock
#print axioms anyLength
#print axioms day0
#print axioms seen0
#print axioms day1
#print axioms seen1
#print axioms paid
#print axioms fixedTable
#print axioms door
#print axioms total
#print axioms west
#print axioms time
end Windlass
