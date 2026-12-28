import Init
set_option maxHeartbeats 24000000
set_option maxRecDepth 6000
namespace Ramp

-- Losing a correlation is admissible when covering whole continuations;
-- no pairwise equality of best suffixes occurs in either statement.
theorem transfer {X K : Type} (isCase : K → X → Prop) (cost : X → Nat)
    (fee : K → Nat) (x : X) (c : Nat)
    (all : ∀ k y, isCase k y → fee k ≤ cost y)
    (some : ∃ k, isCase k x ∧ c ≤ fee k) : c ≤ cost x := by
  obtain ⟨k,m,h⟩ := some
  exact Nat.le_trans h (all k x m)

inductive Tail {X : Type} (edge : X → X → Prop) (target : X → Prop) :
    X → List X → Prop where
  | done {s} : target s → Tail edge target s [s]
  | step {s v path} : edge s v → Tail edge target v path →
                       Tail edge target s (s :: path)
theorem allSupport {X : Type} {edge : X → X → Prop} {target : X → Prop}
    (red keep : X → Prop)
    (ifDropped : ∀ x, ¬ keep x → red x)
    (perm : ∀ x y, edge x y → red x → red y)
    (check : ∀ x, target x → ¬red x)
    {s : X} {path : List X} (history : Tail edge target s path) :
    ¬red s ∧ ∀ v ∈ path, keep v := by
  have test (v : X) (h : ¬red v) : keep v := by
    by_cases m : keep v
    · exact m
    · exact False.elim (h (ifDropped v m))
  induction history with
  | @done s h =>
    exact ⟨check s h, fun v j => by
       have e : v = s := List.mem_singleton.mp j
       rw [e]; exact test s (check s h)⟩
  | @step s v path h _ ih =>
    have u : ¬red s := fun w => ih.1 (perm s v h w)
    refine ⟨u, ?_⟩
    intro z l
    rcases List.mem_cons.mp l with rfl|t
    · exact test _ u
    · exact ih.2 _ t

-- Top is in ordinary downward coordinates. A body touching the wall
-- from the side overlaps a matching spike if its upper ray is free.
theorem cannotSlipBelow (foot ht roof : Int)
    (j : roof < foot) (k : foot < roof+56+ht)
    (freeHead : foot-ht < roof ∨ roof+56 ≤ foot-ht)
    (free4 : foot-ht+4 < roof ∨ roof+56 ≤ foot-ht+4) :
    foot-ht+3 < roof ∧ foot-ht-2 < roof ∧ foot-ht < roof ∧
    roof-3 < foot := by omega
theorem exactPush (y drop : Int) (p : y ≤ 160) (a : drop ≤ 3) :
    1888 - y - drop > 1704 := by omega
theorem squeeze (d h : Int) (p : d ≤ 24) (a : h ≤ 11) :
    1744-d-h > 1704 := by omega
theorem nearFrame (s f : Nat) (floor : 31 ≤ s) (clock : s+15 ≤ f) :
    46 ≤ f := by omega

-- Last crossing can be inside the body update. Count that update once.
theorem finishEarly {L t : Nat} (cross : 62 ≤ L) (D : L+21 ≤ t+1) : 82 ≤ t := by omega
theorem fallBack {s n : Nat} (early : 57 ≤ s) (b : s+24+1 ≤ n) : 82 ≤ n := by omega
theorem beforeGate {c b n : Nat} (D : c+21 ≤ n+1)
    (fee : n < 82) (body : b≤c) : b ≤ 61 := by omega
theorem segment (n L : Nat) (bounce : Prop)
    (dry : ¬bounce → 61 ≥ L → 82 ≤ n)
    (east : ¬bounce → L ≥ 62 → L+21 ≤ n+1)
    (wet : bounce → ∃ s, 57 ≤ s ∧ s+25 ≤ n) : 82 ≤ n := by
  by_cases h : bounce
  · obtain ⟨s,u,v⟩ := wet h
    exact fallBack u v
  · by_cases c : 61 ≥ L
    · exact dry h c
    · have d : 62 ≤ L := by omega
      exact finishEarly d (east h d)
theorem restart (n : Nat) (t : Nat) (credit : t+26 ≤ n) (days : 56 ≤ t) :
    82 ≤ n := by omega
theorem pressNorth (z k : Nat) (u : z ≤ 1755) (v : k ≤ 16) :
    z+9+5*k < 1851 := by omega
theorem below (z k : Nat) (u : z ≤ 1722) (v : k ≤ 15) :
    z+10+5*k < 1808 := by omega
theorem western (z e k : Nat) (u : z ≤ 1774) (v : e ≤ 4) (a : k ≤ 6) :
    z+2*e+5*k < 1837 := by omega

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

-- The concrete table below is generated afresh from the independent forward receipt.
def arrival : List Nat := [0, 226, 276, 334, 305, 263, 317, 317, 387, 317, 317, 375, 456, 346, 346, 375, 346, 300, 354, 354, 378, 365, 383, 447, 354, 337, 354, 354, 354, 354, 383, 354, 416, 497, 517, 578, 520, 535, 387, 407, 416, 471, 487, 428, 424, 510, 434, 492, 538, 551, 558, 576, 547, 677, 561, 512, 483, 457, 558, 524, 609, 500, 565, 614, 615, 605, 608, 565, 677, 622]
def toll (i : Nat) : Nat := arrival.getD i 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 276),
  (0, 3, 334),
  (0, 4, 305),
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
  (35, 34, 41),
  (35, 51, 41),
  (35, 52, 41),
  (35, 53, 99),
  (35, 37, 41),
  (36, 1, 0),
  (36, 22, 41),
  (36, 49, 41),
  (36, 54, 41),
  (36, 55, 41),
  (36, 37, 41),
  (37, 1, 0),
  (37, 49, 41),
  (37, 34, 41),
  (37, 51, 41),
  (37, 52, 41),
  (38, 1, 0),
  (38, 13, 41),
  (38, 44, 55),
  (38, 21, 48),
  (39, 1, 0),
  (39, 22, 41),
  (39, 56, 76),
  (40, 1, 0),
  (40, 13, 41),
  (40, 22, 41),
  (40, 57, 41),
  (40, 16, 41),
  (41, 1, 0),
  (41, 22, 41),
  (41, 49, 87),
  (41, 58, 87),
  (41, 55, 41),
  (41, 37, 87),
  (42, 1, 0),
  (42, 59, 41),
  (42, 34, 61),
  (42, 60, 122),
  (42, 52, 64),
  (42, 37, 79),
  (43, 1, 0),
  (43, 13, 41),
  (43, 22, 41),
  (43, 40, 41),
  (43, 45, 84),
  (44, 1, 0),
  (44, 22, 41),
  (44, 61, 76),
  (45, 1, 0),
  (45, 22, 41),
  (45, 49, 41),
  (45, 62, 55),
  (45, 55, 41),
  (45, 37, 41),
  (46, 1, 0),
  (46, 13, 41),
  (46, 22, 41),
  (46, 40, 41),
  (46, 45, 76),
  (47, 1, 0),
  (47, 59, 41),
  (47, 34, 61),
  (47, 63, 122),
  (47, 52, 64),
  (47, 37, 79),
  (48, 1, 0),
  (48, 49, 41),
  (48, 34, 41),
  (48, 64, 82),
  (48, 52, 41),
  (48, 37, 41),
  (49, 1, 0),
  (49, 22, 41),
  (49, 51, 41),
  (50, 1, 0),
  (50, 49, 41),
  (50, 34, 41),
  (50, 64, 57),
  (50, 52, 41),
  (50, 37, 41),
  (51, 1, 0),
  (51, 49, 41),
  (51, 34, 41),
  (51, 64, 41),
  (51, 52, 41),
  (51, 37, 41),
  (52, 1, 0),
  (52, 22, 41),
  (52, 49, 41),
  (52, 51, 41),
  (52, 55, 41),
  (52, 37, 41),
  (54, 1, 0),
  (54, 49, 41),
  (54, 34, 41),
  (54, 64, 61),
  (54, 52, 41),
  (54, 37, 41),
  (55, 1, 0),
  (55, 13, 41),
  (55, 22, 41),
  (55, 40, 41),
  (55, 52, 41),
  (56, 1, 0),
  (56, 59, 41),
  (56, 34, 61),
  (56, 65, 122),
  (56, 52, 64),
  (56, 37, 79),
  (57, 1, 0),
  (57, 13, 41),
  (57, 22, 41),
  (57, 40, 41),
  (57, 45, 76),
  (58, 1, 0),
  (58, 49, 41),
  (58, 34, 41),
  (58, 66, 50),
  (58, 52, 41),
  (58, 37, 41),
  (59, 1, 0),
  (59, 22, 41),
  (59, 67, 41),
  (60, 1, 0),
  (60, 34, 41),
  (60, 51, 41),
  (60, 52, 41),
  (60, 68, 83),
  (60, 37, 41),
  (61, 1, 0),
  (61, 59, 41),
  (61, 34, 61),
  (61, 69, 122),
  (61, 52, 64),
  (61, 37, 79),
  (62, 1, 0),
  (62, 49, 41),
  (62, 34, 41),
  (62, 66, 49),
  (62, 52, 41),
  (62, 37, 41),
  (63, 1, 0),
  (63, 34, 41),
  (63, 51, 41),
  (63, 52, 41),
  (63, 68, 99),
  (63, 37, 41),
  (64, 1, 0),
  (64, 34, 41),
  (64, 51, 41),
  (64, 52, 41),
  (64, 68, 63),
  (64, 37, 41),
  (65, 1, 0),
  (65, 34, 41),
  (65, 51, 41),
  (65, 52, 41),
  (65, 68, 99),
  (65, 37, 41),
  (66, 1, 0),
  (66, 34, 41),
  (66, 51, 41),
  (66, 52, 41),
  (66, 68, 69),
  (66, 37, 41),
  (67, 1, 0),
  (67, 49, 41),
  (67, 34, 41),
  (67, 64, 82),
  (67, 52, 41),
  (67, 37, 41),
  (69, 1, 0),
  (69, 34, 41),
  (69, 51, 41),
  (69, 52, 41),
  (69, 68, 83),
  (69, 37, 41)]

theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem door {v t : Nat} (h : Travel routes v t) (j : v=53 ∨ v=68) :
    677 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact a
theorem closing (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 872 ≤ d) : 2444 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem fork (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 940 ≤ d) : 2512 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem clock : 2444*17=41548 ∧ 2512*17=42704 ∧ 2887-2444=443 := by decide

#print axioms transfer
#print axioms allSupport
#print axioms cannotSlipBelow
#print axioms exactPush
#print axioms squeeze
#print axioms nearFrame
#print axioms finishEarly
#print axioms fallBack
#print axioms beforeGate
#print axioms segment
#print axioms restart
#print axioms pressNorth
#print axioms below
#print axioms western
#print axioms paid
#print axioms fixedTable
#print axioms door
#print axioms closing
#print axioms fork
#print axioms clock
end Ramp
