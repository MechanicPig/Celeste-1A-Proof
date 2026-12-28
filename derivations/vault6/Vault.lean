import Init
set_option maxHeartbeats 24000000
set_option maxRecDepth 7000
namespace Vault

/- The scalar trace certifies coverage and refusal at each tested horizon.
   These lemmas concern its logical use, not equality of concrete value functions. -/
theorem keepAtCut {α β : Type} {edge : α → β → Prop} {bad : β → Prop}
    {scope : α → Prop} (contains : ∀ a b, edge a b → bad b → scope a)
    (refined : ∀ a b, scope a → edge a b → ¬ bad b) :
    ∀ a b, edge a b → ¬ bad b := by
  intro a b e h
  exact refined a b (contains a b e h) e h

theorem noValueAssumption {α β : Type} {x : α} {cover : α → β → Prop}
    {ruin : α → Prop} {hit : β → Prop} (present : ∃ b, cover x b)
    (necessary : ∀ b, cover x b → ruin x → hit b)
    (rejected : ∀ b, cover x b → ¬hit b) : ¬ruin x := by
  obtain ⟨b,h⟩ := present
  exact fun u => rejected b h (necessary b h u)

theorem moveStart (h v : Nat) (move : 112 ≤ h)
    (wait : v ≤ h+9 → 122 ≤ v) : 122 ≤ v := by omega
theorem firstMotion : (8+18)*16667 < 500000 ∧
    2134+6+5<2212 ∧ 130000+205000<6*59940 := by decide
theorem motor (r d t : Nat) (rider : 122 ≤ r) (order : r+d≤t+1) :
    (109+d)+12 ≤ t := by omega
theorem ingress (d i p : Nat) (later : p ≤ d)
    (maximal : p+i ≤ 121 → False) : 122 ≤ d+i := by
  by_cases h : p+i ≤ 121
  · exact False.elim (maximal h)
  · omega

-- A warm lease of length L begun on a chargeable action m lasts at most
-- to m+L-1. Synthetic early dates are paid lower bounds, not real timestamps.
theorem lease (j d i M L m : Nat) (bound : m ≤ M) (still : d+i < m+L)
    (first : j ≤ d) :
    j+(d-j+i) < M+L := by omega
theorem absoluteExpiry (d j k T r L m a : Nat) (paid : T ≤ a)
    (seen : k+j+a < m+L) (last : m ≤ a+r) (tag : d=T+j) :
    d+k < T+r+L ∧ d ≤ a+j := by omega
theorem twoClocks (n b f r : Nat) (origin : n+b≤f)
    (cold : b=10 ∧ 214≤n ∨ b=12 ∧ 212≤n) (paid : f≤r) :
    224≤r := by omega
theorem rowWindow (n i v T : Nat) (late : n≤T+i+21) (p : 21≤v) :
    n≤T+i+v := by omega
theorem actualArm (d i j k T u v h n : Nat) (quote : 212≤n)
    (minFee : T+12≤h) (eta : h+i≤u) (steps : k≤v) (same : T+i=d+j)
    (refusal : n ≤ d+j+k) : 224≤u+v := by omega
theorem actualCold (d i j k T u v h : Nat) (minFee : T+10≤h)
    (eta : h+i≤u) (steps : k≤v) (same : T+i=d+j)
    (refusal : 214≤d+j+k) : 224≤u+v := by omega
theorem reload (u n k v : Nat) (first : 155≤u) (born : 27≤n)
    (east : 21≤k) (pay : n+k+26≤v) : 224≤u+v := by omega
theorem lateArrival (d i v : Nat) (h : 201≤d) (k : 2≤i) (r : 21≤v) :
    224≤d+i+v := by omega
theorem twoRooms (u c f s v : Nat) (a : 124 ≤ u) (b : 157 ≤ c)
    (x : 1 ≤ f) (y : 1 ≤ s) (z : 21 ≤ v) : 304≤u+c+f+s+v := by omega
theorem earlyLow (d e h u c v : Nat) (i : 105≤d) (k : 1≤e)
    (l : 1≤h) (s : 22≤u) (camera : 157≤c) (paid : 21≤v) :
    304≤d+e+h+u+c+v := by omega
theorem many (t x v : Nat) (d : 105≤t) (cams : 40+4*37≤x) (k : 15≤v) :
    304≤t+x+v := by omega
theorem pass (t c : Nat) (x : 224≤t) (y : 80≤c) : 304≤t+c := by omega
theorem wash (n : Nat) (passage : 36≤n) : 25<n ∧ 33<n := by omega
theorem noMotor (k : Nat) (a : k≤21) (n : Nat) (b : 8+n≤k+2) :
    n≤15 := by omega
-- Only a first crossing of 1291 or 1304 is queried; 1328 has no effect
-- below these targets. Values are milli-height ceilings, not binary floats.
def slat (y : Nat) : Nat :=
  if y < 1269000 then y else
  if y < 1282000 then max y (min 1289000 (y+1000))
  else max y (min 1289000 (y+7000))
theorem ordered (x y : Nat) (h : x ≤ y) : slat x ≤ slat y := by
  unfold slat
  repeat' split
  all_goals omega
def rise (start rate : Nat) : Nat → Nat
  | 0 => start
  | n+1 => slat (rise start rate n) + rate
theorem stairs (p q r d : Nat) (h : p ≤ q) : rise p r d ≤ rise q r d := by
  induction d with
  | zero => exact h
  | succ i ih => exact Nat.add_le_add_right (ordered _ _ ih) _
theorem upOne (p r d : Nat) : rise p r d ≤ rise p r (d+1) := by
  change rise p r d ≤ slat (rise p r d) + r
  unfold slat
  repeat' split
  all_goals omega
theorem later (p r i j : Nat) (h : i ≤ j) : rise p r i ≤ rise p r j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (upOne _ _ _)
theorem literalBody : rise 1211000 4001 21 = 1301003 ∧
    rise 1215000 5000 15 = 1299000 ∧ rise 1158000 4001 15 < 1291000 := by decide +kernel
theorem quietClock (p n : Nat) (h : p ≤ 1211000) (t : n ≤ 21) :
    rise p 4001 n < 1304000 := by
  have a := Nat.le_trans (stairs p 1211000 4001 n h) (later _ _ n 21 t)
  have x := literalBody.left
  omega

-- A low motor or a later transfer cannot buy an earlier upper-west exit.
def firstCaps : List (Nat × Nat) := [(102, 1137000), (103, 1137000), (106, 1137000), (109, 1137000), (103, 1170000), (107, 1170000), (104, 1190000), (107, 1200000), (109, 1211000), (109, 1200000), (106, 1142000), (106, 1196000), (110, 1138000), (110, 1158000), (110, 1188000), (110, 1198000), (110, 1208000), (110, 1211000), (111, 1138000), (111, 1158000), (111, 1188000), (111, 1198000), (111, 1208000), (111, 1211000), (113, 1138000), (113, 1158000), (113, 1188000), (113, 1198000), (113, 1208000), (113, 1211000), (115, 1138000), (115, 1158000), (115, 1188000), (115, 1198000), (115, 1208000), (115, 1211000), (119, 1211000)]

theorem allCaps : firstCaps.all (fun e => decide
    (rise e.2 4001 (127-e.1) < 1291000)) = true := by decide +kernel
theorem west (day cap t n H : Nat) (card : (day,cap) ∈ firstCaps)
    (a : day≤t) (b : H≤cap) (top : 1291000≤rise H 4001 n) :
    128 ≤ t+n := by
  have z : rise cap 4001 (127-day) < 1291000 :=
    of_decide_eq_true (List.all_eq_true.mp allCaps (day,cap) card)
  by_cases j : t+n≤127
  · have r : n≤127-day := by omega
    have e := Nat.le_trans (stairs _ _ 4001 n b) (later _ _ _ _ r)
    exact False.elim ((Nat.not_lt.mpr (Nat.le_trans top e)) z)
  · omega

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

-- Payment at every DFA node is recomputed from the forward ledger.
def arrival : List Nat := [0, 226, 276, 344, 305, 263, 317, 317, 387, 317, 317, 385, 466, 346, 346, 375, 346, 300, 354, 354, 378, 365, 383, 447, 354, 337, 354, 354, 354, 354, 383, 354, 426, 507, 527, 588, 530, 545, 387, 407, 416, 471, 487, 428, 424, 510, 434, 502, 548, 551, 568, 586, 547, 687, 571, 512, 483, 457, 558, 524, 609, 500, 597, 624, 625, 605, 619, 565, 688, 622]
def toll (i : Nat) : Nat := arrival.getD i 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 276),
  (0, 3, 344),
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
  (45, 62, 87),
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
  (58, 66, 61),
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
    687 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact Nat.le_trans (show 687 ≤ 688 by decide) a
theorem closing (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 872 ≤ d) : 2454 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem fork (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 940 ≤ d) : 2522 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem clock : 2454*17=41718 ∧ 2522*17=42874 ∧ 2887-2454=433 := by decide

#print axioms keepAtCut
#print axioms noValueAssumption
#print axioms moveStart
#print axioms firstMotion
#print axioms motor
#print axioms ingress
#print axioms lease
#print axioms absoluteExpiry
#print axioms twoClocks
#print axioms rowWindow
#print axioms actualArm
#print axioms actualCold
#print axioms reload
#print axioms lateArrival
#print axioms twoRooms
#print axioms earlyLow
#print axioms many
#print axioms pass
#print axioms wash
#print axioms noMotor
#print axioms ordered
#print axioms stairs
#print axioms upOne
#print axioms later
#print axioms literalBody
#print axioms quietClock
#print axioms allCaps
#print axioms west
#print axioms paid
#print axioms fixedTable
#print axioms door
#print axioms closing
#print axioms fork
#print axioms clock
end Vault
