import Init
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000
namespace Arc
def board (x s : Nat) : Nat :=
  if s ≤ x+6000 then min (s+1000) (x+7000)
  else if s ≤ x+19000 then min (s+1000) (x+1000) else 0
def ledge (x : Nat) := if 2925000 ≤ x then min 2931000 (x+1000) else 0
def core (x : Nat) := max x (max (board x 2976000) (board x 2984000))
def wide (x d : Nat) := max (core x) (max (board x 2944000) (board x 2992000)) + d
def narrow (x d : Nat) := if x = 0 then 0 else max (core x) (ledge x) + d
def refund (x : Nat) := if 2992000 ≤ x then 2979000 else 0
theorem bmono {x y : Nat} (h : x ≤ y) (s : Nat) : board x s ≤ board y s := by
  unfold board; repeat' first | split | omega
theorem cmono {x y : Nat} (h : x ≤ y) : core x ≤ core y := by
  unfold core
  have a := bmono h 2976000; have b := bmono h 2984000; omega
theorem wmono {x y : Nat} (h : x ≤ y) (d : Nat) : wide x d ≤ wide y d := by
  unfold wide
  have a := bmono h 2944000; have b := bmono h 2992000
  have := cmono h; omega
theorem nmono {x y : Nat} (h : x ≤ y) (d : Nat) : narrow x d ≤ narrow y d := by
  have := cmono h
  unfold narrow ledge; repeat' first | split | omega
theorem every {x d : Nat} : x ≤ narrow x d := by
  unfold narrow core; split <;> omega

-- E = unrestricted climb; W = no visit to high portal on the right.
-- L follows the last high portal and the crossing of the lower beam.
abbrev Layer := Nat × Nat × Nat
def tick (x : Layer) (d : Nat) : Layer :=
 (wide x.1 d,narrow x.2.1 d,narrow (max x.2.2 (refund x.1)) d)
def le (x y : Layer) : Prop := x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2
theorem stronger {x y : Layer} (m : le x y) (d : Nat) : le (tick x d) (tick y d) := by
  unfold tick le
  have u : max x.2.2 (refund x.1) ≤ max y.2.2 (refund y.1) := by
    unfold le at m; unfold refund; repeat' first | split | omega
  exact ⟨wmono m.1 d,nmono m.2.1 d,nmono u d⟩

def run (x : Layer) : List Nat → Layer
 | [] => x
 | d::ds => run (tick x d) ds
def win (x : Layer) := max x.2.1 x.2.2
theorem waitLonger {x : Layer} (d : Nat) : win x ≤ win (tick x d) := by
  unfold win tick
  have a := every (x:=x.2.1) (d:=d)
  have b := every (x:=max x.2.2 (refund x.1)) (d:=d)
  dsimp only; omega
-- The base layer model is the pinned Sluice board/ledge envelope.
abbrev Pair := Layer × Layer
def cover (a b : Pair) := le a.1 b.1 ∧ le a.2 b.2
def again (s : Pair) : Layer :=
  if 2944000 ≤ s.1.1 then
     (max 2945000 s.2.1,max 2931000 s.2.2.1,s.2.2.2)
  else s.2
def grant (s : Pair) (d : Nat) := if 2976000 ≤ s.1.1 then 4001 else d
def rise (s : Pair) (d : Nat) : Pair :=
  let e := again s
  (tick s.1 (grant s d), if e.1 = 0 then e else tick e 4001)
def best (s : Pair) := max (win s.1) (win s.2)
def stack (s : Pair) : List Nat → Pair
 | [] => s
 | d::ds => stack (rise s d) ds
theorem monotone {x y : Layer} (p : le x y) {u v : Nat} (t : u ≤ v) :
    le (tick x u) (tick y v) := by
  have q := stronger p u
  unfold le tick at q ⊢
  dsimp only at q ⊢
  unfold wide narrow at q ⊢
  repeat' first | split at * | omega
theorem secondUse {x y : Pair} (p : cover x y) : le (again x) (again y) := by
  unfold cover le at p
  unfold le again
  repeat' first | split | dsimp only | omega
theorem reflex (v : Layer) : le v v := by unfold le; omega
theorem cont (v : Layer) (d : Nat) : le v (tick v d) := by
  have h := every (x:=v.2.1) (d:=d)
  have k := every (x:=max v.2.2 (refund v.1)) (d:=d)
  unfold le tick wide core
  dsimp only; omega
theorem follows {a b : Pair} (p : cover a b) {d : Nat} (u : d ≤ 4001) :
    cover (rise a d) (rise b d) := by
  have h : grant a d ≤ grant b d := by
    unfold grant
    unfold cover le at p
    repeat' first | split | omega
  have s := secondUse p
  unfold cover rise; dsimp only
  refine ⟨monotone p.1 h, ?_⟩
  split
  · split
    · exact s
    · have y := cont (again b) 4001
      unfold le at s y ⊢; omega
  · split
    · unfold le at s; omega
    · exact stronger s 4001

theorem noLoss {a : Pair} (d : Nat) : best a ≤ best (rise a d) := by
  have f := waitLonger (x:=a.1) (grant a d)
  have b := waitLonger (x:=again a) 4001
  have c : win a.2 ≤ win (again a) := by
    unfold win again; split <;> (try dsimp only) <;> omega
  unfold best rise; dsimp only; split <;> omega
theorem growing (a : Pair) (ds : List Nat) : best a ≤ best (stack a ds) := by
  induction ds generalizing a with
  | nil => exact Nat.le_refl _
  | cons d ds ih => exact Nat.le_trans (noLoss d) (ih _)

inductive Chain : Pair → List Nat → Pair → Prop where
 | halt {a ds} : Chain a ds a
 | move {a b c d ds} : d ≤ 4001 → cover b (rise a d) → Chain b ds c → Chain a (d::ds) c
theorem dominate {a b c : Pair} {ds : List Nat} (p : Chain a ds c) (m : cover a b) :
    best c ≤ best (stack b ds) := by
  induction p generalizing b with
  | halt =>
    apply Nat.le_trans _ (growing b _)
    unfold cover le at m; unfold best win; omega
  | @move a e c d ds limit step _ ih =>
    have w := follows m limit
    have x : cover e (rise b d) := by unfold cover le at step w ⊢; omega
    exact ih x

def base : Pair := ((2801001,2801001,0),(0,0,0))
def pulse (i j : Nat) :=
  if i=61 then (if j<10 then 4001 else if j<38 then 3000 else 2101)
  else if j=i then 1 else if i<j ∧ j≤i+10 then 4001 else 3000
def law (i : Nat) := (List.range 61).map (pulse i)
def pass (i : Nat) := decide (best (stack base (law i)) ≤ 3017008)
theorem rejectCold {a c : Pair} {i : Nat} (p : Chain a (law i) c) (m : cover a base)
    (paid : pass i = true) : best c < 3019000 := by
  have h : best (stack base (law i)) ≤ 3017008 := of_decide_eq_true paid
  have k := dominate p m
  omega
theorem lateCheck : wide (wide (wide (wide (wide (wide (wide (wide
    (wide (wide (wide 2920000 5000) 5000) 5000) 5000) 5000) 5000) 5000)
    5000) 5000) 5000) 5000 = 2990000 := by decide
theorem charge {V n price : Nat} (full : V+20*n ≤ price) (ready : 11 ≤ n) :
    V ≤ price-220 := by omega
theorem roll {u v a b price : Nat} (hit : u+20*a ≤ price) (clock : b ≤ 11)
    (next : b ≤ a+1) (speed : v ≤ u+49 ∨ v ≤ 325) :
    v+20*b ≤ max (price+69) 545 := by omega
theorem high {g h t : Nat} (window : 60 ≤ t) (latest : t ≤ 63)
    (baseH : (t = 60 → 2799 ≤ g) ∧ 2797 ≤ g)
    (drop : g ≤ h + 8*(64-t) + 6*(65-t) + 6) : 2730 < h := by omega
theorem shutter {l a k t f : Nat} (late : 64 ≤ t) (via : t ≤ l)
    (gap : t = 64 → 65 ≤ l)
    (h : 1000*f ≤ 2735001+4001*(l-t)) (trigger : k ≤ a)
    (fee : 15 ≤ k ∨ 2797000 ≤ 1000*f+4001*k) : 80 ≤ l+a := by omega
theorem ribbon {h x : Nat} (height : h ≤ 2743000) (i : x ≤ 14) :
    h+3170*x ≤ 2744000+3100*x := by omega
theorem nonnegative {x y v w : Nat} (a : x ≤ y) (b : v ≤ w) :
    x+(1000*v+59)/60+2 ≤ y+(1000*w+59)/60+2 := by omega
theorem shadowGate {t a l : Nat} (paid : l ≤ t)
    (success : 80 ≤ l+a) : 80 ≤ t+a := by omega
theorem short {l k a r : Nat} (init : 54 ≤ l) (low : 69 ≤ l+k) (drive : 80 ≤ l+a)
    (price : r ≤ 76 → k+62 ≤ r ∨ a+51 ≤ r) : 131 ≤ l+r := by omega
theorem rebuild {l r : Nat} (p : 54 ≤ l)
    (q : r ≤ 65 → 52 ≤ r) : 131 ≤ 26+l+r := by omega
theorem portal {t : Nat} (p : 80+131 ≤ t ∨ 160+3+11+37 ≤ t ∨ 160+54 ≤ t ∨
     160+26+37 ≤ t ∨ 185+26 ≤ t ∨ 222 ≤ t) : 211 ≤ t := by omega
theorem allRoutes {n : Nat} (p : 1371+min (344+102+40+211+47)
    (min (344+400) (min (166+582) 791)) ≤ n) : 2115 ≤ n := by omega
theorem billCheck : 2115*17 = 35955 ∧ 2887-2115 = 772 ∧ 2162 ≤ 2192 := by decide
theorem cold0Check : pass 0 = true := by decide
theorem cold1Check : pass 1 = true := by decide
theorem cold2Check : pass 2 = true := by decide
theorem cold3Check : pass 3 = true := by decide
theorem cold4Check : pass 4 = true := by decide
theorem cold5Check : pass 5 = true := by decide
theorem cold6Check : pass 6 = true := by decide
theorem cold7Check : pass 7 = true := by decide
theorem cold8Check : pass 8 = true := by decide
theorem cold9Check : pass 9 = true := by decide
theorem cold10Check : pass 10 = true := by decide
theorem cold11Check : pass 11 = true := by decide
theorem cold12Check : pass 12 = true := by decide
theorem cold13Check : pass 13 = true := by decide
theorem cold14Check : pass 14 = true := by decide
theorem cold15Check : pass 15 = true := by decide
theorem cold16Check : pass 16 = true := by decide
theorem cold17Check : pass 17 = true := by decide
theorem cold18Check : pass 18 = true := by decide
theorem cold19Check : pass 19 = true := by decide
theorem cold20Check : pass 20 = true := by decide
theorem cold21Check : pass 21 = true := by decide
theorem cold22Check : pass 22 = true := by decide
theorem cold23Check : pass 23 = true := by decide
theorem cold24Check : pass 24 = true := by decide
theorem cold25Check : pass 25 = true := by decide
theorem cold26Check : pass 26 = true := by decide
theorem cold27Check : pass 27 = true := by decide
theorem cold28Check : pass 28 = true := by decide
theorem cold29Check : pass 29 = true := by decide
theorem cold30Check : pass 30 = true := by decide
theorem cold31Check : pass 31 = true := by decide
theorem cold32Check : pass 32 = true := by decide
theorem cold33Check : pass 33 = true := by decide
theorem cold34Check : pass 34 = true := by decide
theorem cold35Check : pass 35 = true := by decide
theorem cold36Check : pass 36 = true := by decide
theorem cold37Check : pass 37 = true := by decide
theorem cold38Check : pass 38 = true := by decide
theorem cold39Check : pass 39 = true := by decide
theorem cold40Check : pass 40 = true := by decide
theorem cold41Check : pass 41 = true := by decide
theorem cold42Check : pass 42 = true := by decide
theorem cold43Check : pass 43 = true := by decide
theorem cold44Check : pass 44 = true := by decide
theorem cold45Check : pass 45 = true := by decide
theorem cold46Check : pass 46 = true := by decide
theorem cold47Check : pass 47 = true := by decide
theorem cold48Check : pass 48 = true := by decide
theorem cold49Check : pass 49 = true := by decide
theorem cold50Check : pass 50 = true := by decide
theorem cold51Check : pass 51 = true := by decide
theorem cold52Check : pass 52 = true := by decide
theorem cold53Check : pass 53 = true := by decide
theorem cold54Check : pass 54 = true := by decide
theorem cold55Check : pass 55 = true := by decide
theorem cold56Check : pass 56 = true := by decide
theorem cold57Check : pass 57 = true := by decide
theorem cold58Check : pass 58 = true := by decide
theorem cold59Check : pass 59 = true := by decide
theorem cold60Check : pass 60 = true := by decide
theorem cold61Check : pass 61 = true := by decide
def peaks : List Nat := [4004230, 3918660, 3997459, 4078968, 4074208, 4091415, 3992235, 3993285, 4023807, 4055106, 3980697, 4010671, 3996435, 4042204, 3951927, 4028002, 3952459, 4060056, 3941408, 3918238, 3955203, 3988599, 4022400, 4056704, 3905119, 4075092, 3929308, 4070849, 4056730, 4042611, 3958930, 4022725, 3891000, 4058418, 4093318, 3987871, 4003404, 3876955, 4052416, 4037997, 4013830, 4007371, 4073220, 3892002, 3973560, 3938690, 4024860, 4066216, 3989202, 3947744, 4047434, 3996700, 3948678, 3892008, 4021771, 3968684, 3907979]
theorem peaksCheck : peaks.length = 57 ∧ (peaks.all (fun h => decide (h < 4095000))) = true := by decide
#print axioms bmono
#print axioms cmono
#print axioms wmono
#print axioms nmono
#print axioms every
#print axioms stronger
#print axioms waitLonger
#print axioms monotone
#print axioms secondUse
#print axioms reflex
#print axioms cont
#print axioms follows
#print axioms noLoss
#print axioms growing
#print axioms dominate
#print axioms rejectCold
#print axioms lateCheck
#print axioms charge
#print axioms roll
#print axioms high
#print axioms shutter
#print axioms ribbon
#print axioms nonnegative
#print axioms shadowGate
#print axioms short
#print axioms rebuild
#print axioms portal
#print axioms allRoutes
#print axioms billCheck
#print axioms cold0Check
#print axioms cold1Check
#print axioms cold2Check
#print axioms cold3Check
#print axioms cold4Check
#print axioms cold5Check
#print axioms cold6Check
#print axioms cold7Check
#print axioms cold8Check
#print axioms cold9Check
#print axioms cold10Check
#print axioms cold11Check
#print axioms cold12Check
#print axioms cold13Check
#print axioms cold14Check
#print axioms cold15Check
#print axioms cold16Check
#print axioms cold17Check
#print axioms cold18Check
#print axioms cold19Check
#print axioms cold20Check
#print axioms cold21Check
#print axioms cold22Check
#print axioms cold23Check
#print axioms cold24Check
#print axioms cold25Check
#print axioms cold26Check
#print axioms cold27Check
#print axioms cold28Check
#print axioms cold29Check
#print axioms cold30Check
#print axioms cold31Check
#print axioms cold32Check
#print axioms cold33Check
#print axioms cold34Check
#print axioms cold35Check
#print axioms cold36Check
#print axioms cold37Check
#print axioms cold38Check
#print axioms cold39Check
#print axioms cold40Check
#print axioms cold41Check
#print axioms cold42Check
#print axioms cold43Check
#print axioms cold44Check
#print axioms cold45Check
#print axioms cold46Check
#print axioms cold47Check
#print axioms cold48Check
#print axioms cold49Check
#print axioms cold50Check
#print axioms cold51Check
#print axioms cold52Check
#print axioms cold53Check
#print axioms cold54Check
#print axioms cold55Check
#print axioms cold56Check
#print axioms cold57Check
#print axioms cold58Check
#print axioms cold59Check
#print axioms cold60Check
#print axioms cold61Check
#print axioms peaksCheck
end Arc
