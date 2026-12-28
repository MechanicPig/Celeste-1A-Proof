import Init
set_option maxRecDepth 8192
set_option maxHeartbeats 50000000
namespace Cleft

-- Integer throat, independently of the preceding horizontal speed.
theorem throat {g h : Nat} (lo : g ≤ 2506) (hi : 2507 ≤ h)
    (gain : h ≤ g+5) : 2507 ≤ h ∧ h ≤ 2511 := by omega
theorem gateDays {n : Nat} (leg : 2520 ≤ 2506+5*n) : 3 ≤ n := by omega
theorem lip {n : Nat} (leg : 2674 ≤ 2619+5*n) : 11 ≤ n ∧ 10 ≤ n-1 := by omega
theorem precision {x y : Nat} (a : x ≤ 3719) (b : 3732 ≤ y)
    (main : Nat) (pre : y ≤ x+2+main) : 6 < main := by omega
theorem lastLanding {x : Nat} (prev : 3732 ≤ x + 5) : 3720 ≤ x := by omega
theorem offer {h u t : Nat} (relative : h ≤ t+5) (drop : u ≤ h+8) : u ≤ t+13 := by omega

-- C++ normal-address assignment. Low 79 keys and the 20
-- falling dash keys retain their own allocations.
def index (n heat flags : Nat) :=
    let j := 79 + n - 1 + 12*flags + 96*heat
    if 145 ≤ j then j+20 else j

theorem keys {n t m : Nat} (l : 1 ≤ n) (a : n ≤ 12) (h : t ≤ 1) (b : m ≤ 7) :
    79 ≤ index n t m ∧ index n t m < 296 ∧
    (index n t m < 145 ∨ 165 ≤ index n t m) := by
  unfold index
  dsimp only
  split <;> omega

theorem recover {n t m n' t' m' : Nat} (l : 1 ≤ n) (a : n ≤ 12) (b : m ≤ 7)
    (r : 1 ≤ n') (c : n' ≤ 12) (d : m' ≤ 7)
    (eq : index n t m = index n' t' m') :
    n = n' ∧ t = t' ∧ m = m' := by
  unfold index at eq
  dsimp only at eq
  split at eq <;> split at eq <;> omega

-- H may restart at the current bound as soon as an actor can matter.
abbrev Day := Nat × Nat × Nat
def price (p : Day) (b : Nat) := max b p.1 + p.2.1
def correct (h : Nat) : List Day → Bool
 | [] => true
 | q::t => decide (price q h ≤ q.2.2) && correct q.2.2 t
inductive Run : Nat → List Day → List Nat → Prop where
 | stop (h) : Run h [] []
 | next {b v : Nat} {q : Day} {qs vs} :
     v ≤ price q b → Run v qs vs → Run b (q::qs) (v::vs)
inductive Below : List Day → List Nat → Prop where
 | stop : Below [] []
 | next {v : Nat} {q : Day} {qs vs} :
     v ≤ q.2.2 → Below qs vs → Below (q::qs) (v::vs)

theorem bound {b c : Nat} {qs vs} (trace : Run b qs vs)
    (start : b ≤ c) (cert : correct c qs = true) : Below qs vs := by
  induction trace generalizing c with
  | stop => exact Below.stop
  | @next b v q qs vs act _ ih =>
    have test := (Bool.and_eq_true _ _).mp cert
    have high := of_decide_eq_true test.1
    unfold price at high act
    have cap : v ≤ q.2.2 := by omega
    exact Below.next cap (ih cap test.2)

theorem heatLimit {speed : Nat} (a : speed ≤ 130) :
    105+speed ≤ 235 ∧ 160+speed ≤ 290 := by omega
theorem firstEight {speed : Nat} (a : speed ≤ 79) : 160+speed < 240 := by omega

-- Logical meaning of a dated over-approximation. The coverage
-- premises are the controller obligations checked in the notes and code.
theorem switch {P : Nat → Prop} {cold : Nat → Prop} {warm : Nat → Nat → Prop}
    (cover : ∀ n, P n → cold n ∨ ∃ j, 49 ≤ j ∧ j ≤ n ∧ warm j n)
    {a b n : Nat} (base : ∀ d, cold d → a ≤ d)
    (hot : ∀ i d, 49 ≤ i → i ≤ d → d < b → ¬warm i d)
    (real : P n) : min a b ≤ n := by
  rcases cover n real with h|⟨i,lo,hi,t⟩
  · have := base n h
    omega
  · by_cases e : n < b
    · exact False.elim (hot i n lo hi e t)
    · omega

theorem room11 {d : Nat} (b : 97 ≤ d ∨ 86 ≤ d ∨ 28-2+75 ≤ d ∨ 28-2+73 ≤ d) :
    86 ≤ d := by omega

theorem lateArrival {d : Nat}
    (t : 6+80+31+40+183 ≤ d ∨ 3*37+31+40+183 ≤ d) : 340 ≤ d := by omega
theorem toEnd {n d : Nat} (low : 86 ≤ d)
    (way : d+40+183 ≤ n ∨ 340 ≤ n) : 309 ≤ n := by omega
theorem firstTape {d : Nat}
    (a : 2*37+23+32+80+4*37+225 ≤ d ∨ 5*37+4*37+225 ≤ d) : 558 ≤ d := by omega
theorem east {g : Nat} (body : 336+309+47 ≤ g ∨ 336+370 ≤ g ∨ 158+558 ≤ g) :
    692 ≤ g := by omega
theorem west {g : Nat} (body : 159+121+521 ≤ g ∨ 159+135+148+345 ≤ g) :
    787 ≤ g := by omega
theorem allPaths {g : Nat} (parts : 1344+692 ≤ g ∨ 1344+787 ≤ g) :
    2036 ≤ g := by omega
theorem remaining {x : Nat} (h : 2036 ≤ x) (u : x ≤ 2887) :
    x*17 ≥ 34612 ∧ 2887-x ≤ 851 := by omega

def layers : List Day := [(2561000, 4001, 2565001), (2565000, 4001, 2569002), (2566000, 4001, 2573003), (2566000, 4001, 2577004), (2567000, 4001, 2581005), (2568000, 4001, 2585006), (2569000, 4001, 2589007), (2571000, 4001, 2593008), (2572000, 5000, 2598008), (2574000, 5000, 2603008), (2575000, 5000, 2608008), (2577000, 5000, 2613008), (2579000, 5000, 2618008), (2581000, 5000, 2623008), (2584000, 5000, 2628008), (2586000, 5000, 2633008), (2589000, 5000, 2638008), (2591000, 5000, 2643008), (2594000, 5000, 2648008), (2597000, 5000, 2653008), (2600000, 5000, 2658008), (2603000, 5000, 2663008), (2606000, 5000, 2668008), (2609000, 5000, 2673008), (2612000, 5000, 2678008), (2616000, 5000, 2683008), (2619000, 5000, 2688008), (2622000, 5000, 2693008), (2626000, 5000, 2698008), (2629000, 5000, 2703008), (2629000, 5000, 2708008), (2629000, 5000, 2713008), (2629000, 5000, 2718008), (2629000, 5000, 2723008), (2629000, 5000, 2728008), (2629000, 5000, 2733008), (2629000, 5000, 2738008), (2629000, 5000, 2743008), (2629000, 5000, 2748008), (2629000, 5000, 2753008), (2629000, 5000, 2758008), (2629000, 5000, 2763008), (2629000, 5000, 2768008), (2629000, 5000, 2773008), (2629000, 5000, 2778008), (2629000, 5000, 2783008)]
theorem layerCheck : correct 0 layers = true := by decide
theorem motor {x : List Nat} (p : Run 0 layers x) : Below layers x := bound p (Nat.le_refl 0) layerCheck
def bills : List (Nat × Nat × Nat) := [(48, 2565000, 2565), (49, 2569000, 2569), (50, 2573000, 2573), (51, 2577000, 2577), (52, 2581000, 2581), (53, 2585000, 2585), (54, 2589000, 2589), (55, 2593000, 2593), (56, 2598000, 2598), (57, 2603000, 2603), (58, 2608000, 2608), (59, 2613000, 2613), (60, 2618000, 2618), (61, 2623000, 2623), (62, 2628000, 2628), (63, 2633000, 2633), (64, 2638000, 2638), (65, 2643000, 2643), (66, 2648000, 2648), (67, 2653000, 2653), (68, 2658000, 2658), (69, 2663000, 2663), (70, 2666000, 2668), (71, 2666000, 2673), (72, 2666000, 2678), (73, 2666000, 2683), (74, 2666000, 2688), (75, 2666000, 2693), (76, 2666000, 2698), (77, 2666000, 2703), (78, 2666000, 2708), (79, 2666000, 2713), (80, 2666000, 2718), (81, 2666000, 2723), (82, 2666000, 2728), (83, 2668000, 2733), (84, 2673000, 2738), (85, 2673000, 2743), (48, 2565000, 2565), (49, 2569000, 2569), (50, 2573000, 2573), (51, 2577000, 2577), (52, 2581000, 2581), (53, 2585000, 2585), (54, 2589000, 2589), (55, 2593000, 2593), (56, 2598000, 2598), (57, 2603000, 2603), (58, 2608000, 2608), (59, 2613000, 2613), (60, 2618000, 2618), (61, 2623000, 2623), (62, 2628000, 2628), (63, 2633000, 2633), (64, 2638000, 2638), (65, 2643000, 2643), (66, 2648000, 2648), (67, 2653000, 2653), (68, 2658000, 2658), (69, 2663000, 2663), (70, 2666000, 2668), (71, 2666000, 2673)]
theorem peakCheck : (bills.all fun v => decide (48 ≤ v.1 ∧ v.2.1 ≤ 1000*v.2.2)) = true := by decide
def speeds : List Nat := [0, 8, 18, 29, 39, 49, 59, 69, 79]
theorem speedCheck : (speeds.all fun s => decide (s ≤ 79)) = true := by decide
#print axioms throat
#print axioms gateDays
#print axioms lip
#print axioms precision
#print axioms lastLanding
#print axioms offer
#print axioms keys
#print axioms recover
#print axioms bound
#print axioms heatLimit
#print axioms firstEight
#print axioms switch
#print axioms room11
#print axioms lateArrival
#print axioms toEnd
#print axioms firstTape
#print axioms east
#print axioms west
#print axioms allPaths
#print axioms remaining
#print axioms layerCheck
#print axioms motor
#print axioms peakCheck
#print axioms speedCheck
end Cleft
