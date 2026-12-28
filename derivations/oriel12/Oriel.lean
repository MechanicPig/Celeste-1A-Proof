import Init
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace Oriel

/- Concretization is a relation. No equality of wallets, views or values is used.
   The abstract dynamics may change with the absolute phase of the motor. -/
theorem invoices {S L : Type} {s : S} (ok : S → Nat → Prop)
    (rel : S → L → Prop) (minCost : L → Nat) (need : Nat)
    (h : ∀ l c, rel s l → ok s c → minCost l ≤ c)
    (cover : ∃ l, rel s l ∧ need ≤ minCost l) :
    ∀ c, ok s c → need ≤ c := by
  obtain ⟨l,r,b⟩ := cover
  exact fun c p => Nat.le_trans b (h l c r p)

theorem sameDay {S L : Type} (inBox : S → L → Prop) (reach : Nat → S → Prop)
    (read : Nat → L → Prop) (i : Nat) (init : ∀ x, reach i x → ∃ j, read i j ∧ inBox x j)
    (step : ∀ d, i ≤ d → (∀ x, reach d x → ∃ j, read d j ∧ inBox x j) →
      ∀ y, reach (d+1) y → ∃ k, read (d+1) k ∧ inBox y k) :
    ∀ n x, reach (i+n) x → ∃ j, read (i+n) j ∧ inBox x j := by
  intro n
  induction n with
  | zero => exact init
  | succ n ih => exact step (i+n) (by omega) ih

theorem laterSource {S : Type} (enter : Nat → S → Prop) (finish : S → Nat → Prop)
    (date toll : Nat) (x : S) (p : enter date x) (q : finish x toll)
    (c : ∀ d s t, enter d s → finish s t → 63 ≤ d+t) :
    73 ≤ 10+date+toll := by
  have v := c date x toll p q
  omega

theorem occupy (r k : Nat) (hyp : r ≤ k+80)
    (z : Nat) (renew : k+44 ≤ z) (a : Nat) (drop : z+8 ≤ a)
    (tail : a+30 ≤ r) : False := by omega
theorem chronology (r k a L : Nat) (bad : L+r ≤ 195)
    (early : 100 ≤ L) (lower : 115 ≤ L+k) (live : 123 ≤ L+a) :
    r ≤ 95 ∧ r ≤ k+80 ∧ r ≤ a+72 := by omega

-- At gamma a newly paid upward ray cannot use its future age in the preceding part.
def coast (t : Nat) : Nat := 3000*min 26 t + 2001*(t-26)
def spent (t : Nat) : Nat := 2801001 + 3000*t + 1001*min t 10
def height (q j : Nat) : Nat := 2801002 + coast q + 4001*j

theorem stored (m n : Nat) (v : 2869000 ≤ 2801001+3000*m) (p : 59 ≤ n) :
    82 ≤ m+n := by omega
theorem normal (m n : Nat) (v : 2869000 ≤ spent m) (p : 62 ≤ n) :
    82 ≤ m+n := by unfold spent at v; omega
theorem ray (q j n : Nat) (a : 1 ≤ j) (b : j ≤ 10) (z : 2869000 ≤ height q j)
    (c : 58 ≤ n) (d : 2 ≤ j → 59 ≤ n) (e : 5 ≤ j → 60 ≤ n)
    (f : 8 ≤ j → 61 ≤ n) : 82 ≤ q+1+j+n := by
  unfold height coast at z
  omega

-- Runway constraints after checking the geometry and sign of motion.
theorem noWestDeposit (x shift : Nat)
    (h : (x ≤ 4084 ∧ shift ≤ 14) ∨ (x ≤ 3916 ∧ shift ≤ 39)) :
    x+shift < 4100 := by omega
def crosses (v n : Nat) : Prop :=
    (23+1)*268435456+n*16384 < v*4473933*n
theorem sixCost : crosses 285 6 := by unfold crosses; decide
theorem sevenCost : crosses 210 7 := by unfold crosses; decide
theorem noRunway (v n x y : Nat) (c : crosses v n)
    (left : 4101 ≤ y) (right : x ≤ 4124) (west : y ≤ x)
    (move : v*4473933*n ≤ (x-y+1)*268435456+n*16384) : False := by
  have a : x-y+1 ≤ 24 := by omega
  have b := Nat.mul_le_mul_right 268435456 a
  unfold crosses at c
  omega

theorem ages (r t : Nat) (ok : r≤t+7) (j k : Nat) (a : t<j) (b : j+7≤k)
    (c : k≤r) : False := by omega
theorem oneImpulse (v w z : Nat) (h : v ≤ z) (c : w ≤ v+40) : w ≤ z+40 := by omega
theorem floorDrop : 9*4001+1000 < 38000 ∧ 5*5+3+7 < 41 := by decide
theorem holdTime (t d r : Nat) (a : r ≤ t+11+14)
    (n : t+26 ≤ d) : r < d := by omega

-- Active geometry uses exact day d, the incoming label is after the preceding slot.
theorem phase (a p t d : Nat) (valid : 3≤p) (late : p≤30)
    (slot : t=a+7+p) (i : d=p-2) :
    1≤d ∧ d≤28 ∧ t+1=a+10+d := by omega
theorem aperture (a r d rest : Nat) (elapsed : r=a+10+d+rest)
    (deny : 63≤d+rest) : a+73≤r := by omega
theorem noCar (a u r : Nat) (shape : a+36≤u) (v : u+37≤r) :
    a+73 ≤ r := by omega
theorem low (a u r : Nat) (slow : a+43≤u) (v : u+30≤r) : a+73≤r := by omega

theorem room (L k a r : Nat) (first : 100≤L) (h : 115≤L+k) (f : 123≤L+a)
    (cases : r≤95 → r≤k+80 → r≤a+72 → k+82≤r ∨ a+73≤r) :
    196≤L+r := by
  by_cases win : L+r ≤ 195
  · obtain ⟨i,j,p⟩ := chronology r k a L win first h f
    have alt := cases i j p
    omega
  · omega
theorem oldEntry (k a r : Nat) (h : 2≤k) (f : 2≤a)
    (cases : r≤95 → r≤k+80 → r≤a+72 → k+82≤r ∨ a+73≤r) :
    75 ≤ r := by
  by_cases small : r≤74
  · have alt := cases (by omega) (by omega) (by omega)
    omega
  · omega
theorem camera (x : Nat)
    (h : 196+80 ≤ x ∨ 160+3+40+75 ≤ x ∨ 160+100+17 ≤ x ∨
       100+26+75+80 ≤ x ∨ 277 ≤ x) : 276 ≤ x := by omega
theorem ledger (early k mid east : Nat)
    (a : 738≤early) (b : 157≤k) (c : 687≤mid) (d : 882≤east) :
    2464 ≤ early+k+mid+east := by omega
theorem detour (early k mid west : Nat)
    (a : 738≤early) (b : 157≤k) (c : 687≤mid) (d : 950≤west) :
    2532 ≤ early+k+mid+west := by omega
theorem time : 17*2464=41888 ∧ 17*2532=43044 ∧ 2887-2464=423 := by decide

def passive : List (Nat × Nat × Nat) := [
  (18, 2866, 25),
  (19, 2869, 26),
  (20, 2872, 27),
  (21, 2875, 28),
  (22, 2878, 29),
  (23, 2881, 30),
  (24, 2884, 31),
  (25, 2887, 32),
  (26, 2891, 33),
  (27, 2894, 34),
  (28, 2897, 35),
  (29, 2901, 36),
  (30, 2904, 37)]

theorem passiveDuty : passive.all (fun m => decide
    ((2911 - (m.2.1+4))*1000 > 4001*(35-m.2.2) ∨ 36 ≤ m.2.2)) = true := by decide +kernel
theorem firstDay (p b t d : Nat) (l : (p,b,t) ∈ passive)
    (h : (2911-(b+4))*1000 ≤ d*4001) : 36 ≤ t+d := by
  have c : (2911 - (b+4))*1000 > 4001*(35-t) ∨ 36 ≤ t :=
    of_decide_eq_true (List.all_eq_true.mp passiveDuty (p,b,t) l)
  omega

def sweep : List (Nat × Nat × Nat × Nat × Nat) := [
  (3, 10, 1, 34, 21),
  (5, 12, 1, 30, 21),
  (6, 13, 1, 30, 21),
  (7, 14, 2, 30, 21),
  (8, 15, 2, 30, 21),
  (9, 16, 2, 28, 20),
  (10, 17, 2, 26, 19),
  (11, 18, 2, 25, 18),
  (12, 19, 2, 24, 17),
  (13, 20, 3, 24, 17),
  (14, 21, 3, 24, 17),
  (15, 22, 3, 24, 17),
  (16, 23, 3, 24, 17),
  (17, 24, 4, 24, 17),
  (18, 25, 4, 24, 17),
  (19, 26, 4, 24, 17),
  (20, 27, 4, 24, 17),
  (21, 28, 5, 24, 17),
  (22, 29, 5, 24, 17),
  (23, 30, 5, 24, 17),
  (24, 31, 6, 24, 17),
  (25, 32, 6, 24, 17),
  (26, 33, 6, 24, 17),
  (27, 34, 7, 24, 17),
  (28, 35, 7, 24, 17),
  (29, 36, 7, 24, 17),
  (30, 37, 8, 24, 17)]

theorem allPulses : sweep.all (fun m =>
    match m with
    | (_,t,f,b,h) => decide (43 ≤ t+f+b ∧ 26 ≤ f+b ∧ 43 ≤ t+12+h ∧ 26 ≤ 12+h)) = true := by decide +kernel
theorem ramp (p t f b h y : Nat) (l : (p,t,f,b,h) ∈ sweep)
    (z : t+f+b≤y ∨ t+12+h≤y) : 43 ≤ y ∧ t+26≤y := by
  have c : 43 ≤ t+f+b ∧ 26 ≤ f+b ∧ 43 ≤ t+12+h ∧ 26 ≤ 12+h :=
    of_decide_eq_true (List.all_eq_true.mp allPulses (p,t,f,b,h) l)
  omega

def lanec : List (Nat × Nat) := [
  (1, 5),
  (6, 8),
  (9, 11),
  (12, 14),
  (15, 16),
  (17, 18),
  (19, 20),
  (21, 23),
  (24, 28)]

theorem assignc : (List.range 28).all (fun i => lanec.any
   (fun e => decide (e.1≤i+1 ∧ i+1≤e.2))) = true := by decide +kernel

def lanen : List (Nat × Nat) := [
  (1, 6),
  (7, 10),
  (11, 12),
  (13, 14),
  (15, 16),
  (17, 17),
  (18, 18),
  (19, 19),
  (20, 20),
  (21, 21),
  (22, 24),
  (25, 26),
  (27, 28)]

theorem assignn : (List.range 28).all (fun i => lanen.any
   (fun e => decide (e.1≤i+1 ∧ i+1≤e.2))) = true := by decide +kernel

def laneu : List (Nat × Nat) := [
  (1, 7),
  (8, 11),
  (12, 18),
  (19, 28)]

theorem assignu : (List.range 28).all (fun i => laneu.any
   (fun e => decide (e.1≤i+1 ∧ i+1≤e.2))) = true := by decide +kernel

def lanea : List (Nat × Nat) := [
  (1, 7),
  (8, 11),
  (12, 18),
  (19, 28)]

theorem assigna : (List.range 28).all (fun i => lanea.any
   (fun e => decide (e.1≤i+1 ∧ i+1≤e.2))) = true := by decide +kernel

theorem seven : [882,939,1044,1067,1050,1229,1032].all (fun c => decide (882≤c)) = true ∧
    [950,1007,1112,1003,986,1165,968].all (fun c => decide (950≤c)) = true := by decide +kernel

#print axioms invoices
#print axioms sameDay
#print axioms laterSource
#print axioms occupy
#print axioms chronology
#print axioms stored
#print axioms normal
#print axioms ray
#print axioms noWestDeposit
#print axioms sixCost
#print axioms sevenCost
#print axioms noRunway
#print axioms ages
#print axioms oneImpulse
#print axioms floorDrop
#print axioms holdTime
#print axioms phase
#print axioms aperture
#print axioms noCar
#print axioms low
#print axioms room
#print axioms oldEntry
#print axioms camera
#print axioms ledger
#print axioms detour
#print axioms time
#print axioms passiveDuty
#print axioms firstDay
#print axioms allPulses
#print axioms ramp
#print axioms assignc
#print axioms assignn
#print axioms assignu
#print axioms assigna
#print axioms seven
end Oriel
