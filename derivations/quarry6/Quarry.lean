import Init
set_option maxHeartbeats 24000000
set_option maxRecDepth 7000
namespace Quarry

/- Forward cover. An open history can be represented by a packet with
   an earlier date. A covered packet need not be a realizable history.
   Earlier calls strictly precede the call being bypassed at this phase. -/
inductive Lane {A : Type} (step : A → A → Nat → Prop) (r : A) : A → Nat → Prop where
  | here : Lane step r r 0
  | more {x y : A} {d k : Nat} : Lane step r x d → step x y k → Lane step r y (d+k)
theorem itinerary {A B : Type} {step : A → A → Nat → Prop} {r : A} {x : A} {t : Nat}
    {atDate : B → Nat → Prop} {cover : B → A → Prop}
    (start : ∃ z, atDate z 0 ∧ cover z r)
    (extend : ∀ z n a b k, atDate z n → cover z a → step a b k →
      ∃ p i, atDate p i ∧ i ≤ n+k ∧ cover p b)
    (w : Lane step r x t) : ∃ y j, atDate y j ∧ j ≤ t ∧ cover y x := by
  induction w with
  | here =>
    obtain ⟨z,h,u⟩ := start
    exact ⟨z,0,h,Nat.le_refl _,u⟩
  | @more a b d k _ e ih =>
    obtain ⟨z,n,m,v,c⟩ := ih
    obtain ⟨p,i,f,q,y⟩ := extend z n a b k m c e
    exact ⟨p,i,f,by omega,y⟩
theorem envelope {A B : Type} {old now united : B} {h : A} {owns : B → A → Prop}
    (ext : ∀ a, owns now a → owns united a)
    (d : ∀ a, owns now a → owns old a)
    (covered : owns now h) : owns old h ∧ owns united h := ⟨d _ covered,ext _ covered⟩
theorem sameDayOrEarlier (ticket old t : Nat) (p : ticket ≤ t) (q : old ≤ t) :
    max ticket old ≤ t := by omega
theorem consumer {A B : Type} {issue : B → A → Nat → Prop} {arrived : A → Nat → Prop}
    {t k h : Nat} {x : A}
    (window : arrived x t → ∃ b j, issue b x j ∧ j ≤ t)
    (price : ∀ b j, issue b x j → h ≤ j+k) (a : arrived x t) :
    h ≤ t+k := by
  obtain ⟨b,j,e,q⟩ := window a
  have u := price b j e
  omega
theorem filter {A : Type} {inScope bad : A → Prop}
    (omitted : ∀ x, ¬inScope x → ¬bad x)
    (last : ∀ x, inScope x → ¬bad x) : ∀ x, ¬bad x := by
  intro x
  by_cases h : inScope x
  · exact last x h
  · exact omitted x h

-- Horizontal purchases on the last eastern stretch after a powered WB.
theorem missingColumn (a b c : Nat) (paid : a≤18*4 ∨ a≤17*4+10 ∨ a≤15*5)
    (up : b≤2*5) (down : c≤2*4) : 2228+a+b+c < 2325 := by omega
theorem latestRay (m age t : Nat) (launch : m ≤ 10)
    (retains : age ≤ 17) (when : t ≤ m+age) : t≤27 ∧ t-9≤18 := by omega
theorem twoRequests (d : Nat) (young : d ≤ 14) : (d+10-9)*5≤75 := by omega
theorem echo (n e : Nat) (fast : e≤6) (ordinary : n≤20) :
    1215000+n*4001+e*1000 < 1304000 := by omega
theorem slope (n y : Nat) (h : y ≤ 1260000+4001*n) :
    (n≤16 → y<1325000) ∧ (n≤13 → y<1313000) ∧ (n≤12 → y<1309000) := by omega
theorem restore :
    1215000+4*4001+3*5000+4769+4302<1255994 ∧
    1201*(206+5*41)<525000 ∧ 1201*1201*240<350000000 := by decide
theorem noPickup :
    (8+18)*16667<500000 ∧ 2134+3+5+46+6<2212 ∧ 179*1535<46*5994 := by decide
theorem motor (r d t : Nat) (rider : 125 ≤ r) (chron : r+d ≤ t+1) :
    109+d+15 ≤ t := by omega
theorem expiry (t t' i m δ k n : Nat) (fee : t' ≤ t) (last : m ≤ t+δ)
    (power : t+i+k < m+n) : t'+i+k < t'+δ+n ∧ t'+i+k < t+δ+n := by omega
theorem coldAfter (c l : Nat) (latest : l ≤ 150) (late : 189 ≤ c) :
    l+33<c := by omega
theorem lateC (a b : Nat) (late : 189 ≤ a) (price : 29 ≤ b) : 218 ≤ a+b := by omega
theorem cutC (t c v : Nat) (future : t<c) (finish : t+v≤218)
    (tail : 189≤c → c+29≤t+v) : c≤189 ∧ 30≤218-t := by omega
theorem ignoreLate (t c v : Nat) (arrive : 196 ≤ t) (cut : t≤c)
    (late : 189≤c → c+29≤t+v) : 219≤t+v := by omega
theorem combined (t d v w : Nat)
    (a : (d+20≤t ∧ 147≤d ∧ 214≤d+v ∧ 175≤d+w) ∨
          (d+15≤t ∧ 153≤d ∧ 219≤d+v ∧ 185≤d+w)) :
    247≤80+t ∧ 314≤80+t+v ∧ 275≤80+t+w ∧ 248≤80+t+1 := by omega
theorem rebuilt (d v : Nat) (fee : 167 ≤ d) (steps : 26+27+21≤v) :
    314 ≤ 80+d+v := by omega
theorem lateRoom (t u v : Nat) (h : 225≤t) (a : 2≤u) (b : 21≤v) :
    314≤80+t+u+v := by omega
theorem shortWest (p a b v : Nat) (paid : 128≤p) (one : 1≤a) (two : 1≤b)
    (tail : 21≤v) (cold : p≤133 → a≤6 → b≤6 → 29≤v) :
    314≤p+157+a+b+v := by omega
theorem shortLow (p a b v : Nat) (paid : 106≤p) (one : 1≤a) (two : 2≤b)
    (tail : 21≤v) (ht : p<133 → 22≤b)
    (cold : p<133 → b≤28 → 29≤v) : 314≤p+157+a+b+v := by omega
theorem many : 128+40+4*37≥314 ∧ 105+40+5*37≥314 := by decide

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

theorem powerClock : rise 1158000 4001 33 < 1307000 ∧
    rise 1158000 4001 17 < 1243000 ∧ rise 1180000 4001 29 < 1307000 ∧
    rise 1180000 4001 13 < 1243000 ∧ rise 1211000 4001 17 < 1307000 ∧
    rise 1190000 5000 17 < 1307000 ∧ rise 1190000 5000 22 < 1328000 := by decide +kernel
theorem afterLow (p n : Nat) (h : p≤1211000) (days : n≤17) :
    rise p 4001 n < 1307000 := by
  have a := Nat.le_trans (stairs p 1211000 4001 n h) (later _ _ n 17 days)
  exact Nat.lt_of_le_of_lt a powerClock.2.2.2.2.1

def liftLater : List (Nat × Nat) := [(9, 1172000), (10, 1173000), (11, 1176000), (12, 1178000), (13, 1180000), (14, 1182000), (15, 1184000), (16, 1187000), (17, 1189000), (18, 1191000), (19, 1195000), (20, 1197000), (21, 1200000), (22, 1202000), (23, 1205000), (24, 1208000), (25, 1211000), (26, 1213000), (27, 1215000), (28, 1215000), (29, 1215000)]

theorem reactivation : liftLater.all (fun e => decide
    (rise e.2 5000 (29-e.1) < 1304000)) = true := by decide +kernel
theorem insufficient (d v p i : Nat) (a : (d,v)∈liftLater) (b : p≤v)
    (x : i+d≤29) : rise p 5000 i<1304000 := by
  have h : rise v 5000 (29-d)<1304000 :=
    of_decide_eq_true (List.all_eq_true.mp reactivation (d,v) a)
  have f : i≤29-d := by omega
  exact Nat.lt_of_le_of_lt (Nat.le_trans (stairs p v 5000 i b) (later _ _ _ _ f)) h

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

def arrival : List Nat := [0, 226, 288, 354, 315, 263, 329, 329, 397, 329, 329, 395, 476, 356, 356, 385, 356, 300, 366, 366, 390, 377, 393, 457, 366, 337, 366, 366, 366, 366, 393, 366, 436, 517, 537, 598, 540, 555, 397, 417, 426, 481, 499, 440, 434, 520, 444, 512, 558, 561, 578, 596, 557, 697, 581, 522, 493, 467, 568, 534, 621, 510, 607, 634, 635, 615, 629, 575, 698, 632]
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
theorem door {v t : Nat} (h : Travel routes v t) (j : v=53 ∨ v=68) : 697 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact Nat.le_trans (show 697 ≤ 698 by decide) a
theorem closing (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 882 ≤ d) : 2474 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem fork (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 950 ≤ d) : 2542 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem clock : 2474*17=42058 ∧ 2542*17=43214 ∧ 2887-2474=413 := by decide

#print axioms itinerary
#print axioms envelope
#print axioms sameDayOrEarlier
#print axioms consumer
#print axioms filter
#print axioms missingColumn
#print axioms latestRay
#print axioms twoRequests
#print axioms echo
#print axioms slope
#print axioms restore
#print axioms noPickup
#print axioms motor
#print axioms expiry
#print axioms coldAfter
#print axioms lateC
#print axioms cutC
#print axioms ignoreLate
#print axioms combined
#print axioms rebuilt
#print axioms lateRoom
#print axioms shortWest
#print axioms shortLow
#print axioms many
#print axioms ordered
#print axioms stairs
#print axioms upOne
#print axioms later
#print axioms powerClock
#print axioms afterLow
#print axioms reactivation
#print axioms insufficient
#print axioms paid
#print axioms fixedTable
#print axioms door
#print axioms closing
#print axioms fork
#print axioms clock
end Quarry
