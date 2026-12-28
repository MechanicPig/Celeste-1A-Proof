import Init
namespace Causeway
set_option maxHeartbeats 240000000
set_option maxRecDepth 8192
-- All coordinates in 1/60000 pixel and velocities in 1/1000 px/s.
def door := 139470000   -- 2324.5
def far := 137070000    -- 2284.5
def near := 133170000   -- 2219.5
def lip := 130350000    -- 2172.5
def travel (n u : Nat) : Nat := n*(u+3) - 4330*n*(n-1)/2
def mult (v : Nat) := (6*v+4)/5 + 1
def pos (q d : Nat) := lip + q*240003 + travel d 325000 + (d-7)*37670
def vel (d : Nat) := 325000 - (d-1)*4330 + (if 8 ≤ d then 37670 else 0)
def fall (n v : Nat) := (min 11 n)*(v+3) + travel (n-11) (v-4330)

-- A horizontal correction off the first floor must END at or before 2220.5.
def slip (x u : Nat) := max x (min (x+240000) (near+60000-(u+3)))
def budget (x v s a : Nat) :=
  let t := s+a
  let n := 62-t
  let u := max v 325000
  let ed := slip x u + a*(u+3)
  let f := max v 170000
  let z := slip x f + fall a f
  let exit := f-(a-11)*4330
  let jump := mult exit + 33340
  decide (ed < door ∧
    (far ≤ ed → t ≥ 57 ∧ ed + n*(u+40003) < door) ∧
    (far ≤ z → t ≥ 57 ∧ (if a ≤ 10 then z+n*400003 < door else
       exit ≥ 273000 ∧ z+travel n jump < door)))

def row (origin ready q d : Nat) :=
  let x := pos q d
  let v := vel d
  let t := origin+q+d
  let s := t+1
  if t > 62 then true else
    decide (v ≤ 332360 ∧ x < door ∧
      (far ≤ x → t ≥ 57 ∧ x + (62-t)*(max v 325000 + 40003) < door)) &&
    if s < ready ∨ s > 62 then true else
      decide (min near x + min (62-s) 10 * (mult (max 170000 v)+3) +
          (62-s-10)*325003 < door) &&
      (List.range (62-s)).all fun l => budget x v s (l+1)
def test (origin ready : Nat) :=
  (List.range 28).all fun i =>
    (List.range 28).all fun j => row origin ready (i+1) (j+1)
theorem mainCheck : test 34 45 = true := by decide
theorem slowCheck : test 37 43 = true := by decide

def Rate (o r : Nat) := (o=34 ∧ r=45) ∨ (o=37 ∧ r=43)
theorem head (o r q d : Nat) (rate : Rate o r) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (lim : o+q+d ≤ 62) : row o r q d = true := by
  unfold Rate at rate
  have h : test o r = true := by
    rcases rate with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact mainCheck
    · exact slowCheck
  have v := List.all_eq_true.mp h (q-1) (List.mem_range.mpr (by omega))
  have w := List.all_eq_true.mp v (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hq, Nat.sub_add_cancel hd] at w
  exact w

theorem body (o r q d : Nat) (rate : Rate o r) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (lim : o+q+d ≤ 62) :
    pos q d < door ∧
    (far ≤ pos q d → 57 ≤ o+q+d ∧
      pos q d + (62-(o+q+d))*(max (vel d) 325000 + 40003) < door) := by
  have w := head o r q d rate hq hd lim
  simp only [row, if_neg (Nat.not_lt.mpr lim), Bool.and_eq_true, decide_eq_true_eq] at w
  exact w.1.2

theorem invoice (o r q d : Nat) (rate : Rate o r) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (ready : r ≤ o+q+d+1) (lim : o+q+d+1 ≤ 62) :
    let s := o+q+d+1
    min near (pos q d) + min (62-s) 10 * (mult (max 170000 (vel d))+3) +
        (62-s-10)*325003 < door ∧
    ∀ a, 1 ≤ a → s+a ≤ 62 → budget (pos q d) (vel d) s a = true := by
  have w := head o r q d rate hq hd (by omega)
  have he : ¬o+q+d > 62 := by omega
  have ne : ¬ (o+q+d+1 < r ∨ o+q+d+1 > 62) := by omega
  simp only [row, if_neg he, if_neg ne, Bool.and_eq_true, decide_eq_true_eq] at w
  refine ⟨w.2.1, ?_⟩
  intro a ha cap
  have x := List.all_eq_true.mp w.2.2 (a-1) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel ha] at x

-- Short-end impulse and alternative high platform clocks.
theorem stopCheck :
    near+6*400003+7*530003 < door ∧
    near+60000+5*400003+7*530003 < door ∧
    near+60000+12*480003 < door ∧
    near+13*480003 < door ∧
    lip+28*240003 < door := by decide

-- Interior vertical reach and reading the door at the correct time.
def j (n : Nat) := 2043*60000+30000+travel n 325000
def up (n : Nat) := 1288*60000+30000+n*105003+(n-14)*40002
theorem approachCheck :
    j 13 < 2108*60000+30000 ∧
    up 7 < 1302*60000-30000 ∧ up 8 ≥ 1302*60000 ∧
    up 10 < 1307*60000-30000 ∧ up 11 ≥ 1307*60000 ∧
    up 13 < 1313*60000-30000 ∧
    up 14 + 10*40002 < 1322*60000-30000 ∧
    up 16 + 5*40002 < 1322*60000-30000 ∧
    up 17 + 40002 < 1322*60000-30000 ∧
    up 18 < 1324*60000-30000 ∧
    up 19+40002 < 1328*60000-30000 := by decide

theorem lockCheck :
    1306*60000+30000+3*145005+30000 + 10*40002 < 1322*60000-30000 ∧
    1295*60000+30000+7*145005+30000 + 10*40002 < 1322*60000-30000 ∧
    1295*60000+30000+11*145005+30000 < 1328*60000-30000 ∧
    1306*60000+30000+7*145005+30000 < 1328*60000-30000 ∧
    3*200000 > 9*60000+9 ∧ 180001+40001 < 240000 := by decide


-- Extract the constraints that remain if the fast 6c class is required.
def strike (origin ready q d : Nat) :=
  let s := origin+q+d+1
  let u := max 170000 (vel d)
  let a := 57-s
  decide (ready ≤ s → s ≤ 46 →
    (min (near+60000-(u+3)) (pos q d+240000) + fall a u < far) ∧
    (pos q d + fall a u ≥ far → origin = 34 ∧ 8 ≤ d ∧ d ≤ 10))

theorem strikeCheck :
  ((List.range 12).all fun i => (List.range 12).all fun j =>
    strike 34 45 (i+1) (j+1) && strike 37 43 (i+1) (j+1)) = true := by decide

theorem sprintCheck :
    1332*60000 + 30000 < 1303*60000 + 30000 + 11*169703 ∧
    1330*60000 + 15003 < 1303*60000 + 30000 + 10*169703 ∧
    2176*60000+30000+travel 9 325000+2*37670+fall 11 (vel 9) < far ∧
    mult 294690 + 33340 < 376500+5*4330 ∧
    mult (vel 10) + 33340 < 400500+5*4330 ∧
    400500+3 < 8*60000 ∧
    1304*60000 + 5*105003 + 90003 < 1315*60000-30000 ∧
    1304*60000 + 6*105003 < 1316*60000-30000 := by decide

theorem receipt (o r q d : Nat) (rate : Rate o r)
    (hq : 1 ≤ q) (hd : 1 ≤ d) (ready : r ≤ o+q+d+1)
    (limit : o+q+d+1 ≤ 46)
    (reach : pos q d + fall (57-(o+q+d+1)) (max 170000 (vel d)) ≥ far) :
    o = 34 ∧ 8 ≤ d ∧ d ≤ 10 := by
  unfold Rate at rate
  have e := List.all_eq_true.mp strikeCheck (q-1) (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp e (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hq, Nat.sub_add_cancel hd, Bool.and_eq_true] at h
  rcases rate with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have z := h.1
    unfold strike at z
    exact (of_decide_eq_true z ready limit).2 reach
  · have z := h.2
    unfold strike at z
    exact (of_decide_eq_true z ready limit).2 reach

theorem schedules (q d s n r : Nat) (p : 8 ≤ d) (t : d ≤ 10)
    (h : 34+q+d+1 = s) (hq : q ≥ 1)
    (ready : 45 ≤ s) (limit : s ≤ 46)
    (bh : n ≥ 7) (time : d = n+r) (last : r ≥ 2)
    (falling : s = 45 → r ≥ 3)
    (touch : s = 46 → q = 2 → n = 7 →
       2176*60000+30000+travel 9 325000+2*37670+fall 11 (vel 9) ≥ far) :
    s = 46 ∧ q = 1 ∧ d = 10 := by
  have a := sprintCheck
  omega

-- Composition does not posit a global date 1022 on entering the pillar.
theorem bridge (b h t g : Nat) (first : 48 ≤ h-b) (prior : 172 ≤ t-b)
    (bodyCost : 63+40 ≤ g-t) : 275 ≤ g-b ∧ b+48 ≤ h := by omega

-- In the 6c underpass, y measures altitude, not signed room coordinates.
def high (k : Nat) := 1327*60000+29400+k*59999-k*(k+1)/2*15001-3*k
def low (k p n : Nat) :=
  let d := n-p-11
  min (1322*60000-30000) (high k) - d*(d+1)/2*15001-3*d
def pass (c k : Nat) :=
  let p := 9+c+k
  decide (p ≥ 18 → low k p 34 ≥ 1315*60000+30000 ∧ low k p 35 ≥ 1315*60000+30000)
theorem roofCheck :
    high 8 ≥ 1325*60000+30000 ∧ high 13 ≥ 1317*60000+30000 ∧
    ((List.range 14).all fun k => pass 0 k && pass 1 k &&
       decide (high k ≥ 1317*60000+30000 ∧
              (k ≤ 8 → high k ≥ 1325*60000+30000))) = true := by decide
theorem roof (c k p : Nat) (cj : c ≤ 1) (first : p = 9+c+k)
    (late : 18 ≤ p) (early : k ≤ 13) : low k p 35 ≥ 1315*60000+30000 := by
  have z := List.all_eq_true.mp roofCheck.2.2 k (List.mem_range.mpr (show k < 14 by omega))
  simp only [Bool.and_eq_true, pass, decide_eq_true_eq] at z
  rcases Nat.eq_zero_or_pos c with w|w
  · subst c; subst p; exact (z.1.1 late).2
  · have h : c = 1 := by omega
    subst c; subst p; exact (z.1.2 late).2

def rail := 2412*60000+30000
def need := 2476*60000+30000
def limitX := 2480*60000+30000
theorem retainCheck :
    4*430003 < 29*60000+30000 ∧
    6*376997-21*10834 > 32*60000+30000 ∧
    5*400003-15*4330 < 32*60000+30000 ∧
    (32*60000+30000+15-15*4330)/5+40000 ≤ 417020 ∧
    travel 6 (414020-4330) < 40*60000 ∧
    travel 6 (408350-4330) < 40*60000 ∧
    travel 5 (417020-4330) < 40*60000 ∧
    417023 < 8*60000 := by decide

theorem springCheck :
    rail+11*335053+60000 < need ∧ rail+10*375053+60000 < need ∧
    rail+12*335053 < limitX ∧ rail+10*375053+160003 < limitX ∧
    rail+11*(375053-4330) < limitX ∧
    rail+10*369383+60000 < need ∧ rail+9*382383+60000 < need ∧
    rail+11*369383 < limitX ∧ rail+10*382383 < limitX := by decide

-- An interface inequality, not the sum of two incompatible extrema.
theorem coupled (b t r f : Nat) (uplink : b + 172 ≤ t) (fee : t + 103 ≤ r)
    (onTime : t + 103 = r → r + 35 ≤ f)
    (tail : r + 34 ≤ f) :
    b + 310 ≤ f ∧ (b + 310 = f → b + 172 = t ∧ r ≤ b+276) := by omega

-- After the second spring: need X=2538 and a high foot to use the
-- standard first corner. Pay the acceleration lag even when p is late.
def startRun (r : Nat) :=
  let n := min 8 r
  10834*n*(n+1)/2 + (r-n)*90000 + 3*r
def runOut (m : Nat) :=
  let n := min m 6
  travel n 113140 + (m-n)*90003
def span (p n : Nat) :=
  startRun (p-1) + (min 10 (n-p))*169710 + runOut (n-p-10)
theorem landingCheck :
    rail+11*(375053-4330) = 148827953 ∧
    148827953 + 3421080 + 967 = 2537*60000+30000 ∧
    2480*60000+30000 + span 17 33 ≥ 2537*60000+30000 ∧
    1318*60000+30000+7*185003+10*169710+84857+12*84857 - 7499*66 <
      1385*60000-30000 ∧
    ((List.range 34).all fun n => (List.range 34).all fun p =>
      decide (9 ≤ p → p ≤ n → span p n ≤ 3421080)) = true := by decide

theorem firstCorner (p n x : Nat) (turn : p ≥ 9) (used : p ≤ n)
    (nose : x ≤ 148827953) (trigger : 2537*60000+30000 ≤ x + span p n) :
    34 ≤ n := by
  apply Nat.le_of_not_lt
  intro h
  have d := landingCheck.2.2.2.2
  have a := List.all_eq_true.mp d n (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a p (List.mem_range.mpr (by omega))
  have c := of_decide_eq_true b turn used
  omega

-- end-of-claims
#print axioms mainCheck
#print axioms slowCheck
#print axioms head
#print axioms body
#print axioms invoice
#print axioms stopCheck
#print axioms approachCheck
#print axioms lockCheck
#print axioms strikeCheck
#print axioms sprintCheck
#print axioms receipt
#print axioms schedules
#print axioms bridge
#print axioms roofCheck
#print axioms roof
#print axioms retainCheck
#print axioms springCheck
#print axioms coupled
#print axioms landingCheck
#print axioms firstCorner
end Causeway
