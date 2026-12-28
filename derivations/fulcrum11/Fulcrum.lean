import Init
set_option maxRecDepth 5000
set_option maxHeartbeats 15000000
namespace Fulcrum

def key (clk heat mark : Nat) :=
  let i := 79 + clk - 1 + 12*mark + 96*heat
  if i < 145 then i else i+20

theorem keys {c t m : Nat} (cl : 1 ≤ c) (ch : c ≤ 12) (th : t ≤ 3) (mh : m ≤ 7) :
    79 ≤ key c t m ∧ key c t m < 484 ∧
      (key c t m < 145 ∨ 165 ≤ key c t m) := by
  unfold key
  dsimp only
  split <;> omega

theorem injective {c c' t t' m m' : Nat} (cl : 1 ≤ c) (ch : c ≤ 12) (mh : m ≤ 7)
    (cl' : 1 ≤ c') (ch' : c' ≤ 12) (mh' : m' ≤ 7)
    (eq : key c t m = key c' t' m') :
    c=c' ∧ m=m' ∧ t=t' := by
  unfold key at eq
  dsimp only at eq
  split at eq <;> split at eq <;> omega

theorem aligned {x wall d : Int} (small : d ≤ 5)
    (toward : 0 < d) (hit : 8*x - d < 8*wall) :
    8*x-1 < 8*wall := by omega

theorem excludeCombo {u v old wall drag a : Nat} (direct : u ≤ old)
    (fromWall : v ≤ wall) (floor : a ≤ 205 ∨ a+drag ≤ u+49 ∨ a+drag ≤ v) :
    a ≤ max 205 (max (old+49-drag) (wall-drag)) := by omega

theorem ledge {g n : Nat} (need : 2674 ≤ g + 5*n) (low : g ≤ 2618) :
    11 < n := by omega
theorem plate {t a b : Nat} (top : 60 ≤ a) (side : 51 ≤ b)
    (delay : a+11 ≤ t ∨ b+3*11 ≤ t) : 71 ≤ t := by omega
theorem plateReset {t a b : Nat} (top : 59 ≤ a) (side : 51 ≤ b)
    (delay : a+11 ≤ t ∨ b+3*11 ≤ t) : 70 ≤ t := by omega

-- Occupied intervals use local downward coordinates on the actual probe.
theorem band {r u f h : Int} (shift : 0 ≤ r) (extent : r ≤ u)
    (top : f > 144) (bottom : f-h < 176-u) :
    144-r < f ∧ f-h < 176-r := by omega

theorem phaseCover {v a : Nat} (touch : v ≤ a) (cap : a ≤ 130) :
    45+v ≤ 175 ∧ 105+v ≤ 235 ∧ 160+v ≤ 290 := by omega
theorem expires {v : Nat} (large : v ≤ 290) : v-4*14 ≤ 235 := by omega
theorem twoCasts {i j k : Nat} (ij : i+12 ≤ j) (jk : j+12 ≤ k) (window : k ≤ 20) :
    False := by omega
theorem heatCheck : 170*1201 ≤ 240000 ∧ 240*1201 ≤ 289000 ∧ 289 ≤ 325 := by decide

-- The two independent copies preserve a disjunction, not a rectangular equality.
theorem split {y v b r : Nat} (Y : y ≤ b) (V : v ≤ r) (joint : 235 < y → v ≤ 325) :
    (y ≤ 235 ∧ v ≤ r) ∨ (y ≤ b ∧ v ≤ min r 325) := by omega

abbrev Day := Nat × Nat × Nat
def step (q : Day) (b : Nat) := max b q.1 + q.2.1
def scheduled (h : Nat) : List Day → Bool
  | [] => true
  | u :: us => decide (step u h ≤ u.2.2) && scheduled u.2.2 us
inductive Run : Nat → List Day → List Nat → Prop where
 | stop (h) : Run h [] []
 | next {v h : Nat} {q : Day} {qs vs} :
     v ≤ step q h → Run v qs vs → Run h (q::qs) (v::vs)
inductive Safe : List Day → List Nat → Prop where
 | stop : Safe [] []
 | next {v : Nat} {q : Day} {qs vs} :
     v ≤ q.2.2 → Safe qs vs → Safe (q::qs) (v::vs)

theorem horizon {p h : Nat} {days actual} (trace : Run p days actual)
    (start : p ≤ h) (data : scheduled h days = true) : Safe days actual := by
  induction trace generalizing h with
  | stop => exact Safe.stop
  | @next v t q qs vs act tail ih =>
    have a := (Bool.and_eq_true _ _).mp data
    have m := of_decide_eq_true a.1
    unfold step at act m
    have b : v ≤ q.2.2 := by omega
    exact Safe.next b (ih b a.2)

theorem room {u : Nat} (coldOrHot :
    103 ≤ u ∨ 102 ≤ u ∨ 26+87 ≤ u ∨ 26+84 ≤ u) : 102 ≤ u := by omega
theorem branch {u n : Nat} (price : 102 ≤ u)
    (path : u+40+193 ≤ n ∨ 86+31+40+193 ≤ n) : 335 ≤ n := by omega
theorem chapter {d a b : Nat} (prefixPrice : 1371 ≤ d)
    (e : 344+335+47 ≤ a ∨ 344+400 ≤ a ∨ 166+582 ≤ a)
    (w : 163+628 ≤ b) :
    2097 ≤ d+min a b ∧ 2162 ≤ d+b := by omega
theorem msCheck : 2097*17 = 35649 ∧ 2887-2097=790 := by decide
def days : List Day := [(2561000, 4001, 2565001), (2565000, 4001, 2569002), (2566000, 4001, 2573003), (2566000, 4001, 2577004), (2567000, 4001, 2581005), (2568000, 4001, 2585006), (2569000, 4001, 2589007), (2571000, 4001, 2593008), (2572000, 5000, 2598008), (2574000, 5000, 2603008), (2575000, 5000, 2608008), (2577000, 5000, 2613008), (2579000, 5000, 2618008), (2581000, 5000, 2623008), (2584000, 5000, 2628008), (2586000, 5000, 2633008), (2589000, 5000, 2638008), (2591000, 5000, 2643008), (2594000, 5000, 2648008), (2597000, 5000, 2653008), (2600000, 5000, 2658008), (2603000, 5000, 2663008), (2606000, 5000, 2668008), (2609000, 5000, 2673008), (2612000, 5000, 2678008), (2616000, 5000, 2683008), (2619000, 5000, 2688008), (2622000, 5000, 2693008), (2626000, 5000, 2698008), (2629000, 5000, 2703008), (2629000, 5000, 2708008), (2629000, 5000, 2713008), (2629000, 5000, 2718008), (2629000, 5000, 2723008), (2629000, 5000, 2728008), (2629000, 5000, 2733008), (2629000, 5000, 2738008), (2629000, 5000, 2743008), (2629000, 5000, 2748008), (2629000, 5000, 2753008), (2629000, 5000, 2758008), (2629000, 5000, 2763008), (2629000, 5000, 2768008), (2629000, 5000, 2773008), (2629000, 5000, 2778008), (2629000, 5000, 2783008), (2629000, 5000, 2788008), (2629000, 5000, 2793008), (2629000, 5000, 2798008), (2629000, 5000, 2803008), (2629000, 5000, 2808008)]
theorem scheduleCheck : scheduled 0 days = true := by decide
theorem motion {vs : List Nat} (p : Run 0 days vs) : Safe days vs := horizon p (Nat.le_refl 0) scheduleCheck
def rises : List (Nat × Nat × Nat) := [(52, 2565000, 2565001), (53, 2569000, 2569002), (54, 2573000, 2573003), (55, 2577000, 2577004), (56, 2581000, 2581005), (57, 2585000, 2585006), (58, 2589000, 2589007), (59, 2593000, 2593008), (60, 2598000, 2598008), (61, 2603000, 2603008), (62, 2608000, 2608008), (63, 2613000, 2613008), (64, 2618000, 2618008), (65, 2623000, 2623008), (66, 2628000, 2628008), (67, 2633000, 2633008), (68, 2638000, 2638008), (69, 2643000, 2643008), (70, 2648000, 2648008), (71, 2653000, 2653008), (72, 2658000, 2658008), (73, 2658000, 2663008), (74, 2661000, 2668008), (75, 2666000, 2673008), (76, 2666000, 2678008), (77, 2666000, 2683008), (78, 2666000, 2688008), (79, 2666000, 2693008), (80, 2666000, 2698008), (81, 2666000, 2703008), (82, 2666000, 2708008), (83, 2666000, 2713008), (84, 2666000, 2718008), (85, 2666000, 2723008), (86, 2666000, 2728008), (87, 2666000, 2733008), (88, 2666000, 2738008), (89, 2666000, 2743008), (90, 2666000, 2748008), (91, 2666000, 2753008), (92, 2666000, 2758008), (93, 2666000, 2763008), (94, 2666000, 2768008), (95, 2666000, 2773008), (96, 2666000, 2778008), (97, 2666000, 2783008), (98, 2666000, 2788008), (99, 2666000, 2793008), (100, 2668000, 2798008), (101, 2671000, 2803008), (102, 2673000, 2808008), (52, 2565000, 2565001), (53, 2569000, 2569002), (54, 2573000, 2573003), (55, 2577000, 2577004), (56, 2581000, 2581005), (57, 2585000, 2585006), (58, 2589000, 2589007), (59, 2593000, 2593008), (60, 2598000, 2598008), (61, 2603000, 2603008), (62, 2608000, 2608008), (63, 2613000, 2613008), (64, 2618000, 2618008), (65, 2623000, 2623008), (66, 2628000, 2628008), (67, 2633000, 2633008), (68, 2638000, 2638008), (69, 2643000, 2643008), (70, 2648000, 2648008), (71, 2653000, 2653008), (72, 2658000, 2658008), (73, 2658000, 2663008), (74, 2658000, 2668008), (75, 2658000, 2673008), (76, 2658000, 2678008), (77, 2658000, 2683008), (78, 2658000, 2688008), (79, 2658000, 2693008), (80, 2658000, 2698008), (81, 2658000, 2703008), (82, 2658000, 2708008), (83, 2658000, 2713008)]
theorem dailyCheck : (rises.all fun v => decide (52 ≤ v.1 ∧ v.2.1 ≤ v.2.2)) = true := by decide
#print axioms keys
#print axioms injective
#print axioms aligned
#print axioms excludeCombo
#print axioms ledge
#print axioms plate
#print axioms plateReset
#print axioms band
#print axioms phaseCover
#print axioms expires
#print axioms twoCasts
#print axioms heatCheck
#print axioms split
#print axioms horizon
#print axioms room
#print axioms branch
#print axioms chapter
#print axioms msCheck
#print axioms scheduleCheck
#print axioms motion
#print axioms dailyCheck
end Fulcrum
