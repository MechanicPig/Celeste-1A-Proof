import Init
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192
namespace Gondola

-- Domination on one cut. A value functional on the entire input space
-- is NOT required; the related post-cuts need not be identical states.
theorem appraise {A B : Type} (p : A → Nat) (q : B → Nat)
    (f : A → B) (entry : ∀ a, q (f a) ≤ p a)
    (legal : A → Nat → Prop) (sim : B → Nat → Prop)
    (cont : ∀ a c, legal a c → sim (f a) c)
    (k : Nat) (neg : ∀ b c, q b + c < k → ¬sim b c) :
    ∀ a c, legal a c → k ≤ p a + c := by
  intro a c w
  have h := entry a
  have y := cont a c w
  have z : ¬ q (f a) + c < k := fun u => neg _ c u y
  omega
theorem universalTail (t y k a : Nat) (e : a ≤ t) (p : t + y < k) :
    a+y < k := by omega
theorem cone (a b : Nat) (ha : 89 ≤ a) (cheap : a+b < 169) :
    min a 94 - 89 + b ≤ 79 := by omega
theorem actorClock (a b t r : Nat) (ha : 89 ≤ a)
    (cheap : a + b < 169) (load : t + r ≤ b) :
    min a 94 - 89 + t ≤ 79 ∧
    r ≤ 79 - (min a 94 - 89 + t) := by omega
theorem ceilingAtRebuild (a b c : Nat) (ha : 89 ≤ a)
    (cheap : a+b < 169) (cost : 26+c ≤ b) : c ≤ 53 := by omega
theorem late (u n : Nat) (h : 40 ≤ u) (close : u+n ≤ 79) : n ≤ 39 := by omega
theorem crown (q : Nat) (h : q ≤ 1898000) : q < 1899000 := by omega
theorem split (s n : Nat) (cheap : s+n ≤ 79) (now : s ≤ 39) :
    40 ≤ 79-s ∧ n ≤ 79-s := by omega
theorem timelock (n t r : Nat) (sale : t+r ≤ n) (early : t ≥ 24) (cap : n ≤ 79) :
    r ≤ 55 := by omega

-- A crouched body may survive a step that a standing body could not.
-- Its next test does not acquire the reach of a standing body for free.
theorem band (y h : Int) (b : 134 ≤ y ∧ y ≤ 138) (body : h=6 ∨ h=11) :
    (1936-y+h > 1808 ↔ h=11) := by omega
theorem deathRight (y : Int) : (1936-y+2 < 1864 ↔ 75 ≤ y) := by omega
theorem deathLeft (y : Int) : (1936-y+2 < 1856 ↔ 83 ≤ y) := by omega
theorem touchRight (y : Int) : (1936-y < 1864 ↔ 73 ≤ y) := by omega
theorem touchLeft (y : Int) : (1936-y < 1856 ↔ 81 ≤ y) := by omega
theorem towers (x : Int) :
    (x+4 > 264 ∧ x-4 < 267 ↔ 261 ≤ x ∧ x ≤ 270) ∧
    (x+4 > 293 ∧ x-4 < 296 ↔ 290 ≤ x ∧ x ≤ 299) := by omega
theorem impossibleDown (d v : Int) (b : v ≤ d) (rise : d < 0)
    (move : 0 ≤ v) : False := by omega
theorem impossibleUp (u v : Int) (b : v ≤ u) (fall : u < 0)
    (move : 0 ≤ v) : False := by omega
theorem indexZero (x : Nat) (p : 3013 ≤ x ∧ x ≤ 3024) :
    max 3020 x = 3000 + max 20 ((x-2672)-168-160) := by omega
theorem wall (x : Int) (p : 3013 ≤ x ∧ x ≤ 3024) :
    2997 ≤ x-5 ∧ x+5 ≤ 3035 := by omega

abbrev Part := Nat × Nat × Nat × Nat × Nat
def Covers (p : Part) (side r d : Nat) : Bool :=
  decide (side=p.1 ∧ p.2.2.1 ≤ r ∧ r ≤ p.2.1 ∧ p.2.2.2.1 ≤ d ∧ d ≤ p.2.2.2.2)
def Entire (ps : List Part) : Bool :=
  (List.range 2).all fun k =>
    (List.range' 40 16).all fun r =>
      if k=1 ∧ r>43 then true else
        (List.range' 1 60).all fun d =>
          ps.any fun p => Covers p k r d
theorem application (ps : List Part) (check : Entire ps = true)
    (r k d : Nat) (side : k<2) (range : 40 ≤ r ∧ r ≤ 55)
    (smaller : k=1 → r ≤ 43) (scope : 1 ≤ d ∧ d ≤ 60) :
    ∃ p ∈ ps, Covers p k r d = true := by
  have h := List.all_eq_true.mp check k (List.mem_range.mpr side)
  have hr : r ∈ List.range' 40 16 := by
    simp only [List.mem_range'_1]; omega
  have hd : d ∈ List.range' 1 60 := by
    simp only [List.mem_range'_1]; omega
  have v := List.all_eq_true.mp h r hr
  have a : ¬(k = 1 ∧ r > 43) := by omega
  rw [if_neg a] at v
  exact List.any_eq_true.mp (List.all_eq_true.mp v d hd)
theorem splitFee (a b : Nat) (ha : 89 ≤ a)
    (early : min a 94 - 89 + b ≤ 79 → False) :
    89+80 ≤ a+b := by
  exact Nat.le_of_not_lt (fun low => early (cone a b ha low))
theorem reserve (a b : Nat) (joint : 169 ≤ a+b) :
    (89+40)+(80+40) ≤ (a+40)+(b+40) := by omega
abbrev Edge := Nat × Nat × Nat
inductive Travel (es : List Edge) : Nat → Nat → Prop where
  | root : Travel es 0 0
  | buy {i j c f n : Nat} : Travel es i f → (i,j,c) ∈ es → f+c ≤ n → Travel es j n
def Prices (p : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (p e.2.1 ≤ p e.1 + e.2.2)
theorem paid {es : List Edge} (p : Nat → Nat) (z : p 0 = 0)
    (k : Prices p es = true) {i f : Nat} (walk : Travel es i f) : p i ≤ f := by
  induction walk with
  | root => exact Nat.le_of_eq z
  | @buy i j c a n _ h y ih =>
    have b : p j ≤ p i + c := of_decide_eq_true (List.all_eq_true.mp k (i,j,c) h)
    omega

-- Both orderings of the first motor, all second-contact days. 60 means no second contact.
def windows : List Part := [
  (0, 55, 55, 1, 16),
  (0, 55, 55, 17, 22),
  (0, 55, 55, 23, 60),
  (0, 54, 53, 1, 15),
  (0, 54, 53, 16, 21),
  (0, 54, 53, 22, 60),
  (0, 52, 51, 1, 7),
  (0, 50, 50, 1, 7),
  (0, 52, 50, 8, 15),
  (0, 52, 50, 16, 60),
  (0, 49, 46, 1, 5),
  (0, 49, 46, 6, 60),
  (0, 45, 40, 1, 60),
  (1, 43, 40, 1, 60)]

theorem wholeSplit : Entire windows = true := by decide +kernel
theorem audited (r k d : Nat) (side : k<2) (range : 40 ≤ r ∧ r ≤ 55)
    (smaller : k=1 → r ≤ 43) (scope : 1 ≤ d ∧ d ≤ 60) :
    ∃ p ∈ windows, Covers p k r d = true :=
  application windows wholeSplit r k d side range smaller scope
def arrival : List Nat := [0, 226, 301, 384, 344, 263, 342, 342, 420, 379, 342, 425, 514, 379, 385, 414, 416, 300, 379, 379, 410, 390, 431, 480, 374, 337, 411, 416, 416, 416, 453, 379, 466, 426, 555, 575, 643, 578, 617, 420, 446, 455, 519, 540, 460, 472, 564, 504, 596, 489, 596, 637, 616, 658, 678, 658, 763, 637, 619, 619, 658, 576, 496, 606, 560, 581, 601, 669, 604, 548, 651, 725, 637, 718, 637, 673, 678, 719, 680, 660, 699, 705, 667, 601, 622, 642, 772, 645, 677, 700, 699, 706]
def toll (i : Nat) : Nat := arrival.getD i 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 301),
  (0, 3, 384),
  (0, 4, 344),
  (1, 1, 0),
  (1, 5, 37),
  (2, 1, 0),
  (2, 6, 41),
  (2, 7, 41),
  (2, 8, 740),
  (2, 9, 740),
  (2, 10, 41),
  (3, 1, 0),
  (3, 11, 41),
  (3, 12, 130),
  (4, 1, 0),
  (4, 13, 41),
  (4, 14, 41),
  (4, 15, 70),
  (4, 16, 740),
  (5, 1, 0),
  (5, 17, 37),
  (6, 1, 0),
  (6, 18, 37),
  (6, 19, 37),
  (6, 13, 37),
  (7, 1, 0),
  (7, 13, 41),
  (7, 20, 68),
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
  (11, 33, 41),
  (12, 1, 0),
  (12, 34, 41),
  (12, 35, 61),
  (12, 36, 129),
  (12, 37, 64),
  (12, 38, 103),
  (13, 1, 0),
  (13, 6, 41),
  (13, 39, 41),
  (13, 8, 41),
  (13, 9, 41),
  (13, 16, 41),
  (14, 1, 0),
  (14, 13, 41),
  (14, 40, 61),
  (14, 33, 41),
  (15, 1, 0),
  (15, 13, 41),
  (15, 22, 41),
  (15, 41, 41),
  (15, 42, 105),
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
  (20, 43, 130),
  (21, 1, 0),
  (21, 13, 41),
  (21, 22, 41),
  (21, 44, 70),
  (21, 16, 41),
  (22, 1, 0),
  (22, 13, 41),
  (22, 45, 41),
  (22, 33, 41),
  (23, 1, 0),
  (23, 13, 41),
  (23, 22, 41),
  (23, 41, 41),
  (23, 46, 84),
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
  (30, 47, 51),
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
  (32, 48, 130),
  (33, 1, 0),
  (33, 13, 41),
  (33, 22, 41),
  (33, 49, 63),
  (33, 16, 41),
  (34, 1, 0),
  (34, 22, 41),
  (34, 50, 41),
  (35, 1, 0),
  (35, 51, 740),
  (35, 52, 41),
  (36, 1, 0),
  (36, 53, 41),
  (36, 54, 41),
  (36, 55, 41),
  (36, 56, 120),
  (36, 57, 41),
  (37, 1, 0),
  (37, 22, 41),
  (37, 51, 740),
  (37, 58, 41),
  (37, 59, 41),
  (37, 57, 740),
  (38, 1, 0),
  (38, 51, 41),
  (38, 53, 41),
  (38, 60, 41),
  (38, 55, 41),
  (39, 1, 0),
  (39, 13, 41),
  (39, 45, 55),
  (39, 33, 48),
  (40, 1, 0),
  (40, 22, 41),
  (40, 61, 130),
  (41, 1, 0),
  (41, 13, 41),
  (41, 22, 41),
  (41, 62, 41),
  (41, 16, 41),
  (42, 1, 0),
  (42, 22, 41),
  (42, 51, 740),
  (42, 63, 87),
  (42, 64, 41),
  (42, 57, 740),
  (43, 1, 0),
  (43, 65, 41),
  (43, 66, 61),
  (43, 67, 129),
  (43, 68, 64),
  (43, 57, 103),
  (44, 1, 0),
  (44, 13, 41),
  (44, 22, 41),
  (44, 41, 41),
  (44, 46, 105),
  (45, 1, 0),
  (45, 22, 41),
  (45, 69, 76),
  (46, 1, 0),
  (46, 22, 41),
  (46, 51, 740),
  (46, 70, 87),
  (46, 64, 41),
  (46, 57, 740),
  (47, 1, 0),
  (47, 13, 41),
  (47, 22, 41),
  (47, 41, 41),
  (47, 46, 76),
  (48, 1, 0),
  (48, 65, 41),
  (48, 66, 61),
  (48, 71, 129),
  (48, 68, 64),
  (48, 57, 103),
  (49, 1, 0),
  (49, 13, 41),
  (49, 22, 41),
  (49, 41, 41),
  (49, 46, 84),
  (50, 1, 0),
  (50, 51, 41),
  (50, 72, 41),
  (50, 73, 122),
  (50, 74, 41),
  (50, 57, 41),
  (51, 1, 0),
  (51, 22, 41),
  (51, 54, 41),
  (52, 1, 0),
  (52, 51, 41),
  (52, 72, 41),
  (52, 75, 57),
  (52, 74, 41),
  (52, 57, 41),
  (53, 1, 0),
  (53, 51, 41),
  (53, 76, 41),
  (54, 1, 0),
  (54, 51, 41),
  (54, 72, 41),
  (54, 77, 41),
  (54, 74, 41),
  (54, 57, 41),
  (55, 1, 0),
  (55, 22, 41),
  (55, 51, 41),
  (55, 54, 41),
  (55, 59, 41),
  (55, 57, 41),
  (57, 1, 0),
  (57, 51, 41),
  (57, 53, 41),
  (57, 54, 41),
  (57, 55, 41),
  (58, 1, 0),
  (58, 51, 41),
  (58, 72, 41),
  (58, 78, 61),
  (58, 74, 41),
  (58, 57, 41),
  (59, 1, 0),
  (59, 13, 41),
  (59, 22, 41),
  (59, 41, 41),
  (59, 79, 41),
  (60, 1, 0),
  (60, 51, 41),
  (60, 72, 41),
  (60, 80, 41),
  (60, 74, 41),
  (60, 57, 41),
  (61, 1, 0),
  (61, 65, 41),
  (61, 66, 61),
  (61, 81, 129),
  (61, 68, 64),
  (61, 57, 103),
  (62, 1, 0),
  (62, 13, 41),
  (62, 22, 41),
  (62, 41, 41),
  (62, 46, 76),
  (63, 1, 0),
  (63, 51, 41),
  (63, 72, 41),
  (63, 82, 61),
  (63, 74, 41),
  (63, 57, 41),
  (64, 1, 0),
  (64, 13, 41),
  (64, 22, 41),
  (64, 41, 41),
  (64, 83, 41),
  (65, 1, 0),
  (65, 22, 41),
  (65, 84, 41),
  (66, 1, 0),
  (66, 51, 740),
  (66, 85, 41),
  (67, 1, 0),
  (67, 53, 41),
  (67, 54, 41),
  (67, 55, 41),
  (67, 86, 112),
  (67, 57, 41),
  (68, 1, 0),
  (68, 22, 41),
  (68, 51, 740),
  (68, 87, 41),
  (68, 59, 41),
  (68, 57, 740),
  (69, 1, 0),
  (69, 65, 41),
  (69, 66, 61),
  (69, 88, 129),
  (69, 68, 64),
  (69, 57, 103),
  (70, 1, 0),
  (70, 51, 41),
  (70, 72, 41),
  (70, 89, 49),
  (70, 74, 41),
  (70, 57, 41),
  (71, 1, 0),
  (71, 53, 41),
  (71, 54, 41),
  (71, 55, 41),
  (71, 86, 112),
  (71, 57, 41),
  (72, 1, 0),
  (72, 51, 740),
  (72, 76, 41),
  (73, 1, 0),
  (73, 53, 41),
  (73, 54, 41),
  (73, 55, 41),
  (73, 86, 83),
  (73, 57, 41),
  (74, 1, 0),
  (74, 22, 41),
  (74, 51, 740),
  (74, 54, 41),
  (74, 59, 41),
  (74, 57, 740),
  (75, 1, 0),
  (75, 53, 41),
  (75, 54, 41),
  (75, 55, 41),
  (75, 86, 99),
  (75, 57, 41),
  (76, 1, 0),
  (76, 51, 41),
  (76, 72, 41),
  (76, 77, 57),
  (76, 74, 41),
  (76, 57, 41),
  (77, 1, 0),
  (77, 53, 41),
  (77, 54, 41),
  (77, 55, 41),
  (77, 86, 63),
  (77, 57, 41),
  (78, 1, 0),
  (78, 53, 41),
  (78, 54, 41),
  (78, 55, 41),
  (78, 86, 112),
  (78, 57, 41),
  (79, 1, 0),
  (79, 22, 41),
  (79, 51, 740),
  (79, 54, 46),
  (79, 59, 41),
  (79, 57, 740),
  (80, 1, 0),
  (80, 53, 41),
  (80, 54, 41),
  (80, 55, 41),
  (80, 86, 75),
  (80, 57, 41),
  (81, 1, 0),
  (81, 53, 41),
  (81, 54, 41),
  (81, 55, 41),
  (81, 86, 112),
  (81, 57, 41),
  (82, 1, 0),
  (82, 53, 41),
  (82, 54, 41),
  (82, 55, 41),
  (82, 86, 112),
  (82, 57, 41),
  (83, 1, 0),
  (83, 22, 41),
  (83, 51, 740),
  (83, 54, 87),
  (83, 59, 41),
  (83, 57, 740),
  (84, 1, 0),
  (84, 51, 41),
  (84, 72, 41),
  (84, 77, 122),
  (84, 74, 41),
  (84, 57, 41),
  (85, 1, 0),
  (85, 51, 41),
  (85, 72, 41),
  (85, 90, 57),
  (85, 74, 41),
  (85, 57, 41),
  (87, 1, 0),
  (87, 51, 41),
  (87, 72, 41),
  (87, 91, 61),
  (87, 74, 41),
  (87, 57, 41),
  (88, 1, 0),
  (88, 53, 41),
  (88, 54, 41),
  (88, 55, 41),
  (88, 86, 112),
  (88, 57, 41),
  (89, 1, 0),
  (89, 53, 41),
  (89, 54, 41),
  (89, 55, 41),
  (89, 86, 83),
  (89, 57, 41),
  (90, 1, 0),
  (90, 53, 41),
  (90, 54, 41),
  (90, 55, 41),
  (90, 86, 99),
  (90, 57, 41),
  (91, 1, 0),
  (91, 53, 41),
  (91, 54, 41),
  (91, 55, 41),
  (91, 86, 112),
  (91, 57, 41)]

theorem fixed : Prices toll routes = true := by decide +kernel
theorem normal {t : Nat} (h : Travel routes 56 t) : 763 ≤ t :=
  paid toll (by rfl) fixed h
theorem other {t : Nat} (h : Travel routes 86 t) : 772 ≤ t :=
  paid toll (by rfl) fixed h
theorem bridge {v t : Nat} (h : Travel routes v t) (j : v=56 ∨ v=86) :
    763 ≤ t := by
  rcases j with rfl|rfl
  · exact normal h
  · have := other h
    omega
theorem chapter (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i=56 ∨ i=86) (east : b ≥ 944) :
    2653 ≤ k+a+b := by
  have := bridge walk last
  omega
theorem westBound (k a b i : Nat) (pre : k ≥ 946)
    (walk : Travel routes i a) (last : i=56 ∨ i=86) (west : b ≥ 989) :
    2698 ≤ k+a+b := by
  have := bridge walk last
  omega
theorem clock : 2653*17=45101 ∧ 2698*17=45866 ∧
    2887*17=49079 ∧ 2887-2653=234 := by decide

#print axioms appraise
#print axioms universalTail
#print axioms cone
#print axioms actorClock
#print axioms ceilingAtRebuild
#print axioms late
#print axioms crown
#print axioms split
#print axioms timelock
#print axioms band
#print axioms deathRight
#print axioms deathLeft
#print axioms touchRight
#print axioms touchLeft
#print axioms towers
#print axioms impossibleDown
#print axioms impossibleUp
#print axioms indexZero
#print axioms wall
#print axioms application
#print axioms splitFee
#print axioms reserve
#print axioms paid
#print axioms wholeSplit
#print axioms audited
#print axioms fixed
#print axioms normal
#print axioms other
#print axioms bridge
#print axioms chapter
#print axioms westBound
#print axioms clock
end Gondola
