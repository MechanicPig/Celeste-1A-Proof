import Init
namespace Relay
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

-- 60000 units = 1 pixel. Clamped positive ascent integrals.
def ju : List Nat := [0, 105002, 210004, 315006, 420008, 525010, 630012, 735014, 840016, 945018, 1050020, 1155022, 1260024, 1350026, 1425028, 1485030, 1530032, 1560034, 1582536, 1597538, 1605040]
def ru : List Nat := [0, 169708, 339416, 509124, 678832, 848540, 1018248, 1187956, 1357664, 1527372, 1697080, 1781935, 1851790, 1906645, 1946500, 1978855, 2003710, 2021065, 2030920, 2033275, 2033275]
def out : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 170002, 340004, 510006, 680008, 850010, 1020012, 1190014, 1360016, 1530018, 1614873, 1684728, 1739583, 1779438, 1811793, 1836648, 1854003, 1863858, 1866213, 1866213, 1866213], [0, 170002, 340004, 510006, 680008, 850010, 1020012, 1190014, 1360016, 1444871, 1514726, 1569581, 1609436, 1641791, 1666646, 1684001, 1693856, 1696211, 1696211, 1696211, 1696211], [0, 170002, 340004, 510006, 680008, 850010, 1020012, 1190014, 1274869, 1344724, 1399579, 1439434, 1471789, 1496644, 1513999, 1523854, 1526209, 1526209, 1526209, 1526209, 1526209], [0, 170002, 340004, 510006, 680008, 850010, 1020012, 1104867, 1174722, 1229577, 1269432, 1301787, 1326642, 1343997, 1353852, 1356207, 1356207, 1356207, 1356207, 1356207, 1356207], [0, 170002, 340004, 510006, 680008, 850010, 934865, 1004720, 1059575, 1099430, 1131785, 1156640, 1173995, 1183850, 1186205, 1186205, 1186205, 1186205, 1186205, 1186205, 1186205], [0, 170002, 340004, 510006, 680008, 764863, 834718, 889573, 929428, 961783, 986638, 1003993, 1013848, 1016203, 1016203, 1016203, 1016203, 1016203, 1016203, 1016203, 1016203], [0, 170002, 340004, 510006, 594861, 664716, 719571, 759426, 791781, 816636, 833991, 843846, 846201, 846201, 846201, 846201, 846201, 846201, 846201, 846201, 846201], [0, 170002, 340004, 424859, 494714, 549569, 589424, 621779, 646634, 663989, 673844, 676199, 676199, 676199, 676199, 676199, 676199, 676199, 676199, 676199, 676199], [0, 170002, 254857, 324712, 379567, 419422, 451777, 476632, 493987, 503842, 506197, 506197, 506197, 506197, 506197, 506197, 506197, 506197, 506197, 506197, 506197], [0, 84855, 154710, 209565, 249420, 281775, 306630, 323985, 333840, 336195, 336195, 336195, 336195, 336195, 336195, 336195, 336195, 336195, 336195, 336195, 336195], [0, 70002, 125004, 165006, 197508, 222510, 240012, 250014, 252516, 252516, 252516, 252516, 252516, 252516, 252516, 252516, 252516, 252516, 252516, 252516, 252516], [0, 55002, 95004, 127506, 152508, 170010, 180012, 182514, 182514, 182514, 182514, 182514, 182514, 182514, 182514, 182514, 182514, 182514, 182514, 182514, 182514], [0, 40002, 72504, 97506, 115008, 125010, 127512, 127512, 127512, 127512, 127512, 127512, 127512, 127512, 127512, 127512, 127512, 127512, 127512, 127512, 127512], [0, 31502, 55504, 72006, 81008, 82510, 82510, 82510, 82510, 82510, 82510, 82510, 82510, 82510, 82510, 82510, 82510, 82510, 82510, 82510, 82510], [0, 24502, 41504, 51006, 53008, 53008, 53008, 53008, 53008, 53008, 53008, 53008, 53008, 53008, 53008, 53008, 53008, 53008, 53008, 53008, 53008], [0, 17502, 27504, 30006, 30006, 30006, 30006, 30006, 30006, 30006, 30006, 30006, 30006, 30006, 30006, 30006, 30006, 30006, 30006, 30006, 30006], [0, 9502, 11504, 11504, 11504, 11504, 11504, 11504, 11504, 11504, 11504, 11504, 11504, 11504, 11504, 11504, 11504, 11504, 11504, 11504, 11504], [0, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def vert : List Nat := [0, 240002, 480004, 720006, 960008, 1200010, 1440012, 1680014, 1920016, 2160018, 2400020, 2520022, 2625024, 2715026, 2790028, 2850030, 2895032, 2925034, 2947536, 2962538, 2970040]
def walk : List Nat := [0, 170003, 335676, 497019, 654032, 806715, 955068, 1099091, 1238784, 1374147, 1505180, 1631883, 1754256, 1872299, 1986012, 2095395, 2200448, 2301171, 2397564, 2489627, 2579630, 2669633, 2759636, 2849639, 2939642, 3029645, 3119648, 3209651, 3299654, 3389657, 3479660, 3569663, 3659666, 3749669, 3839672, 3929675, 4019678]
def climb : List Nat := [0, 160002, 320004, 480006, 640008, 800010, 960012, 1120014, 1280016, 1440018, 1600020, 1760022, 1920024, 2080026, 2240028, 2400030, 2545032, 2675034, 2790036, 2890038, 2975040, 3045042, 3100044, 3140046, 3172548, 3197550, 3215052, 3225054, 3227556, 3227558, 3227560, 3227562, 3227564, 3227566, 3227568, 3227570, 3227572]
def plate (z a k b : Nat) :=
  (z + ju.getD a 0 + ru.getD k 0 + 30000) / 60000 * 60000 +
    (out.getD k []).getD b 0
def indexZ (l : Nat) :=
  if l = 0 then 68640060 else if l = 1 then 68668600 else 68670000
def checkRow (l a k b : Nat) : Bool :=
  let v := plate (indexZ l) a k b
  let n := a+1+k+b
  let base := if l = 0 then 55 else 53
  let early := if l = 1 then 55 else 54
  decide (v ≤ 72336207 ∧
    (75210000 ≤ v + 2895032 → l ≠ 0 ∧ early ≤ n+17) ∧
    (75210000 ≤ v + 2925034 → base ≤ n+18) ∧
    (75210000 ≤ v + 2947536 → base ≤ n+19) ∧
    (75210000 ≤ v + 2962538 → base ≤ n+20) ∧
    (75210000 ≤ v + 2970040 → base ≤ n+21))

def check (l : Nat) :=
  (List.range 20).all fun j =>
    (List.range 19).all fun i =>
      (List.range 21).all fun b => checkRow l (j+1) (i+1) b

-- Includes early b before a new dash is possible. Such extra
-- candidates must fail to reach the high threshold cheaply too.
theorem shortCheck : check 0 = true := by decide
theorem middleCheck : check 1 = true := by decide
theorem wideCheck : check 2 = true := by decide

theorem bound {l a k b : Nat} (lt : l ≤ 2) (pa : 1 ≤ a) (qa : a ≤ 20)
    (pk : 1 ≤ k) (qk : k ≤ 19) (qb : b ≤ 20) :
    checkRow l a k b = true := by
  have chk : check l = true := by
    by_cases h : l = 0
    · exact h.symm ▸ shortCheck
    by_cases j : l = 1
    · exact j.symm ▸ middleCheck
    have e : l = 2 := by omega
    exact e.symm ▸ wideCheck
  have h1 := List.all_eq_true.mp chk (a-1) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (k-1) (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 b (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel pa, Nat.sub_add_cancel pk] at h3
  exact h3

-- A landing with nonnegative vertical speed requires the last r reads
-- to be compatible with deceleration. Speed units are millipixels/sec.
def cap (k r : Nat) : Nat :=
  if k = 0 then min 105000 (15000*r)
  else if k = 1 then min 160000 (if r < 3 then 15000*r else 15000*r-5000)
  else if r < 7 then 15000*r else 160000
def sky (k len z corners drifts : Nat) : Nat :=
  z + corners*30000 + drifts*40002 +
    ((List.range len).map (fun r => cap k r + 3)).sum

theorem landCheck :
    sky 0 19 75240060 2 9 < 77250000 ∧
    sky 1 16 75240060 1 9 < 77250000 ∧
    sky 2 14 75330060 2 8 < 77250000 ∧
    sky 2 13 75450060 2 7 < 77250000 ∧
    sky 0 15 75400062 2 15 < 77250000 ∧
    sky 0 6 76440000 6 6 < 77250000 := by decide

def tail (w : Bool) (n : Nat) :=
  if w then n ≥ 17 ∨ sky 1 16 75240060 1 9 ≥ 77250000
  else n ≥ 20 ∨ sky 0 19 75240060 2 9 ≥ 77250000
theorem afterLip (w : Bool) (n : Nat) (t : tail w n) :
    (w = true → 17 ≤ n) ∧ (w = false → 20 ≤ n) := by
  have x := landCheck
  cases w <;> simp [tail] at t ⊢ <;> omega

def Lip (v u : Nat) : Prop :=
  75210000 ≤ v + vert.getD u 0
theorem loadCheck : ((List.range 21).all fun u =>
    decide ((u ≤ 15 → vert.getD u 0 ≤ 2850030) ∧
            (u = 16 → vert.getD u 0 = 2895032) ∧
            (u = 17 → vert.getD u 0 = 2925034) ∧
            (u = 18 → vert.getD u 0 = 2947536) ∧
            (u = 19 → vert.getD u 0 = 2962538) ∧
            (u = 20 → vert.getD u 0 = 2970040))) = true := by decide

theorem price (l a k b u : Nat) (lr : l ≤ 2)
    (q : checkRow l a k b = true) (vu : u ≤ 20)
    (p : Lip (plate (indexZ l) a k b) u) :
    let t := a+1+k+b+1+u
    16 ≤ u ∧ (if l = 0 then 55 else 53) ≤ t ∧
      (u = 16 → l ≠ 0 ∧ (if l = 1 then 55 else 54) ≤ t) := by
  have H := of_decide_eq_true (List.all_eq_true.mp loadCheck u (List.mem_range.mpr (by omega)))
  simp only [checkRow, decide_eq_true_eq] at q
  unfold Lip at p
  dsimp only
  have alt : u ≤ 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 ∨ u = 20 := by omega
  have f : l ≠ 0 → (if l = 0 then 55 else 53 : Nat) ≤ (if l = 1 then 55 else 54 : Nat) := by
    intro ne
    rw [if_neg ne]; split <;> omega
  rcases alt with h|h|h|h|h|h <;> omega

-- h starts with the hyper; a begins at the next jump. Clamping late
-- dates to the end of each positive-rise integral can only save time.
theorem across (h l a k b u n : Nat) (w : Bool)
    (grade : l = 0 ∧ h ≥ 11 ∨ l = 1 ∧ h ≥ 12 ∨ l = 2 ∧ h ≥ 13)
    (pa : 1 ≤ a) (qa : a ≤ 20) (pk : 1 ≤ k) (qk : k ≤ 19) (qb : b ≤ 20)
    (vu : u ≤ 20) (p : Lip (plate (indexZ l) a k b) u)
    (can : w = true → u ≤ 16) (dn : tail w n) :
    124 ≤ h+a+1+k+40+b+1+u+n ∧
    (h+a+1+k+40+b+1+u+n = 124 → w = true ∧ u = 16 ∧ n = 17) := by
  have lr : l ≤ 2 := by omega
  have x := price l a k b u lr (bound lr pa qa pk qk qb) vu p
  have y := afterLip w n dn
  rcases grade with ⟨rfl,hh⟩ | ⟨rfl,hh⟩ | ⟨rfl,hh⟩ <;>
    cases w <;> simp at x can y ⊢ <;> omega

-- Pure-up first, another up after entering the next room.
theorem horizontalCheck :
    1852*60000 + 30000 + (33*307680 + 31*40000 + 90000 + 34*3) <
      2004*60000 + 30000 + 4330*(33*34/2) := by decide

theorem twoUpCheck :
    1210*60000 + 345100 + 2160030 < 75210000 ∧
    1210*60000 + 345100 + 9*240002 < 75210000 ∧
    1210*60000 + 165010 + 10*240002 < 75210000 ∧
    1210*60000 + 2520022 < 75210000 ∧
    1210*60000 + 90003 + 2520022 < 75240060 ∧
    1210*60000 + 225009 + 2400020 < 75240060 ∧
    1210*60000 + 2625024 < 75240060 ∧
    sky 2 15 75240060 2 8 < 77250000 := by decide

theorem pure (h a k b u n : Nat) (k0 : 12 ≤ k)
    (go : h+a+(k-12) ≥ 43 ∨
        1852*60000 + 30000 + (33*307680+31*40000+90000+34*3) ≥
        2004*60000 + 30000 + 4330*(33*34/2))
    (up : u ≥ 10 ∨ 1210*60000+345100+9*240002 ≥ 75210000)
    (at10 : u = 10 → b ≥ 3 ∨ 1210*60000+165010+10*240002 ≥ 75210000)
    (at11 : u = 11 → b ≥ 1 ∨ 1210*60000+2520022 ≥ 75210000)
    (ct : u = 10 → n ≥ 14 ∨ sky 2 13 75450060 2 7 ≥ 77250000)
    (ct3 : u = 10 → b = 3 → n ≥ 16 ∨ sky 2 15 75240060 2 8 ≥ 77250000)
    (wider : u ≥ 11 → n ≥ 15 ∨ sky 2 14 75330060 2 8 ≥ 77250000)
    (tight : b+u = 12 → n ≥ 16 ∨ sky 2 15 75240060 2 8 ≥ 77250000) :
    h+a+1+k+40+b+1+u+n ≥ 125 := by
  have m := horizontalCheck
  have p := twoUpCheck
  have q := landCheck
  omega

-- Transfer from the pillar. j=0: correction, otherwise free a=9,10,11+.
def edgeX (j w : Nat) : Nat :=
  if j = 0 then 103950000 + (if w = 21 then 10860 else 0)
  else if j = 1 then 103899600 else if j = 2 then 104085600 else 104190000
def edgeY (j w : Nat) : Nat :=
  (if j = 0 then 64680060 else if j = 1 then 64545720 else
   if j = 2 then 64410720 else 64275720) + w*240000 - 3600000
def touch (j w r : Nat) :=
  (108750000 - (edgeX j w + walk.getD r 0) + 240001) / 240002
def top (j w r : Nat) := edgeY j w + climb.getD r 0
abbrev buy (t j w r : Nat) :=
  let q := min 10 (t-1-w-r)
  let d := q-touch j w r
  touch j w r ≤ q ∧
  (d = 0 ∧ top j w r ≥ 68130000 ∨ d ≥ 1 ∧ top j w r + (d-1)*40002 ≥ 67770000)
def test (j w r : Nat) :=
  decide ((j = 0 → 15 ≤ w) →
    (¬ buy 47 j w r ∧ (buy 48 j w r →
      min 10 (47-w-r) ≤ touch j w r + 1 ∧
      (top j w r > 68166000 → min 10 (47-w-r) = touch j w r ∧
        ((j = 0 ∧ w = 17 ∧ r = 21) ∨ r = 16 ∨ r = 17 ∨ r = 19)))))
theorem rowCheck : ((List.range 4).all fun j =>
    (List.range 11).all fun w =>
      (List.range 21).all fun r => test j (w+11) (r+16)) = true := by decide

theorem before (j w r t : Nat) (jx : j < 4) (lo : 11 ≤ w)
    (hi : w ≤ 21) (lr : 16 ≤ r) (hr : r ≤ 36) (cor : j = 0 → 15 ≤ w)
    (weak : t ≤ 47 → buy 47 j w r) (tight : t = 48 → buy 48 j w r) :
    48 ≤ t ∧ (t = 48 → top j w r > 68166000 →
      min 10 (47-w-r) = touch j w r ∧
        ((j = 0 ∧ w = 17 ∧ r = 21) ∨ r = 16 ∨ r = 17 ∨ r = 19)) := by
  have p := List.all_eq_true.mp rowCheck j (List.mem_range.mpr jx)
  have q := List.all_eq_true.mp p (w-11) (List.mem_range.mpr (by omega))
  have f := List.all_eq_true.mp q (r-16) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo, Nat.sub_add_cancel lr] at f
  unfold test at f
  have e := (of_decide_eq_true f) cor
  have lb : ¬ t ≤ 47 := fun x => e.1 (weak x)
  exact ⟨by omega, fun ht hy => (e.2 (tight ht)).2 hy⟩

theorem lattice (r m z : Nat) (pair : r = 16 ∨ r = 17 ∨ r = 19)
    (up : z ≤ 1040*60000+r*160000+m*7500+840)
    (dn : 1040*60000+r*160000+m*7500 ≤ z+840)
    (stand : z ≤ 68670000) : z ≤ 68668600 := by omega

theorem bridge (t h l a k b u n : Nat) (w : Bool)
    (lead : t ≥ 48)
    (grade : l = 0 ∧ h ≥ 11 ∨ l = 1 ∧ h ≥ 12 ∨ l = 2 ∧ (h ≥ 13 ∨ t ≥ 49 ∧ h ≥ 12))
    (pa : 1 ≤ a) (qa : a ≤ 20) (pk : 1 ≤ k) (qk : k ≤ 19) (qb : b ≤ 20)
    (vu : u ≤ 20) (p : Lip (plate (indexZ l) a k b) u)
    (can : w = true → u ≤ 16) (dn : tail w n) :
    172 ≤ t+h+a+1+k+40+b+1+u+n ∧
    (t+h+a+1+k+40+b+1+u+n = 172 → w = true ∧ u = 16 ∧ n = 17) := by
  have x := across (h+(t-48)) l a k b u n w (by omega) pa qa pk qk qb vu p can dn
  constructor
  · omega
  intro h0
  exact x.2 (by omega)

-- At the 6b gate. Row 1 covers v=32 and v=40; row 2 bounds v<=17.
def coastHeight (i b : Nat) : Nat :=
  let rows : List (List Nat) :=
    [[72300000,72317502,72327504,72330006,72330006],
     [72240000,72265002,72282504,72292506,72295008],
     [72300000,72309502,72311504,72311504,72311504]]
  (rows.getD i []).getD b 0
def coastPrice (i : Nat) := if i = 0 then 35 else if i = 1 then 40 else 38
def gateVote (i b u : Nat) :=
  decide (75210000 ≤ coastHeight i b + vert.getD u 0 →
    16 ≤ u ∧ (u = 16 → i = 0 ∧ coastPrice i ≤ b+1+u+17) ∧ coastPrice i ≤ b+1+u+20)
theorem gateCheck : ((List.range 3).all fun i =>
    (List.range 5).all fun b =>
      (List.range 21).all fun u => gateVote i b u) = true := by decide
theorem gate (i b u n : Nat) (w : Bool) (r : i < 3) (br : b < 5) (ur : u < 21)
    (hit : 75210000 ≤ coastHeight i b + vert.getD u 0)
    (can : w = true → u ≤ 16) (dn : tail w n) :
    coastPrice i ≤ b+1+u+n ∧ (w = true → i = 0) := by
  have e := List.all_eq_true.mp gateCheck i (List.mem_range.mpr r)
  have f := List.all_eq_true.mp e b (List.mem_range.mpr br)
  have z := List.all_eq_true.mp f u (List.mem_range.mpr ur)
  unfold gateVote at z
  have g := of_decide_eq_true z hit
  have h := afterLip w n dn
  cases w <;> simp at h can ⊢ <;> omega

#print axioms shortCheck
#print axioms middleCheck
#print axioms wideCheck
#print axioms bound
#print axioms landCheck
#print axioms afterLip
#print axioms loadCheck
#print axioms price
#print axioms across
#print axioms horizontalCheck
#print axioms twoUpCheck
#print axioms pure
#print axioms rowCheck
#print axioms before
#print axioms lattice
#print axioms bridge
#print axioms gateCheck
#print axioms gate
end Relay
