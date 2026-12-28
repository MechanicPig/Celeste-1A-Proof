import Init
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
namespace Ridge

-- Altitude in thousandths (positive upwards). The two rooms have the
-- same first-stroke displacement. t counts paid-body opportunities
-- since the earliest possible activation (not since entering the room).
def rail : List Nat :=
  [0,0,0,1,1,2,3,4,6,7,9,10,12,14,16,19,21,24,26,29,32,35,38,41,44,47,51,54,57,61,64]
def idx (t : Nat) := min 30 (t-3)
def slat (a s : Nat) :=
  max (if s ≤ a+19000 then min (a+1000) (s+2000) else a)
      (if s ≤ a+7000 then min (a+7000) (s+2000) else a)
def cloud (a : Nat) :=
  max a (max (max (slat a 2944000) (slat a 2976000))
             (max (slat a 2984000) (slat a 2992000)))
def roof (upper : Bool) := if upper then 3018000 else 2616000
def startAlt (upper : Bool) := if upper then 2801001 else 2521001
def advance (upper : Bool) (j i a : Nat) :=
  let p := rail.getD i 0
  let d := 1000*(p - rail.getD j 0)
  let top := (if upper then 2842000 else 2562000) + p*1000
  let z := max a (min (a+d) top) + d
  (if upper then cloud z else z) + (if i == 0 then 4001 else 5000)

-- Each column is an upper potential, not a representative of any
-- equivalence class. This check covers all admissible phase changes.
abbrev Table := List (List Nat)
def val (tab : Table) (t j : Nat) := (tab.getD t []).getD j 0
def good (u : Bool) (tab : Table) (n : Nat) :=
  decide (startAlt u ≤ val tab 0 0) &&
  (List.range (n+1)).all fun t =>
    (List.range (idx t+1)).all fun j =>
      decide (val tab t j < roof u) &&
      (List.range 3).all fun d =>
        if t < n ∧ j+d ≤ idx (t+1) then
          decide (advance u j (j+d) (val tab t j) ≤ val tab (t+1) (j+d))
        else true

theorem slatMono (s a b : Nat) (h : a ≤ b) : slat a s ≤ slat b s := by
  unfold slat
  split <;> split <;> split <;> split <;> omega
theorem mono (u : Bool) (j i a b : Nat) (h : a ≤ b) :
    advance u j i a ≤ advance u j i b := by
  have m : ∀ d g : Nat, max a (min (a+d) g)+d ≤ max b (min (b+d) g)+d := by
    intro d g; omega
  have l : ∀ x y, x ≤ y → cloud x ≤ cloud y := by
    intro x y e
    have p := slatMono 2944000 x y e
    have q := slatMono 2976000 x y e
    have r := slatMono 2984000 x y e
    have s := slatMono 2992000 x y e
    unfold cloud
    omega
  cases u
  · exact Nat.add_le_add_right (m _ _) _
  · exact Nat.add_le_add_right (l _ _ (m _ _)) _

inductive Reach (u : Bool) : Nat → Nat → Nat → Prop where
  | base {a} : a ≤ startAlt u → Reach u 0 0 a
  | step {t j a i b} : Reach u t j a → j ≤ i → i ≤ j+2 → i ≤ idx (t+1) →
      b ≤ advance u j i a → Reach u (t+1) i b

theorem verified {u : Bool} {tab : Table} {n t j a : Nat} (h : good u tab n = true)
    (w : Reach u t j a) (time : t ≤ n) : a < roof u := by
  have parts := Bool.and_eq_true _ _ |>.mp h
  have ok := List.all_eq_true.mp parts.2
  have bound : j ≤ idx t ∧ a ≤ val tab t j := by
    induction w with
    | base h => exact ⟨Nat.zero_le _,Nat.le_trans h (of_decide_eq_true parts.1)⟩
    | @step t j a i b _ lo hi cap e ih =>
      obtain ⟨L,H⟩ := ih (by omega)
      have row := List.all_eq_true.mp (ok t (List.mem_range.mpr (by omega)))
      have cell := Bool.and_eq_true _ _ |>.mp (row j (List.mem_range.mpr (by omega)))
      have edge := List.all_eq_true.mp cell.2 (i-j) (List.mem_range.mpr (by omega))
      rw [show j+(i-j) = i by omega, if_pos (by exact ⟨by omega,cap⟩)] at edge
      exact ⟨cap,Nat.le_trans (Nat.le_trans e (mono u j i a _ H)) (of_decide_eq_true edge)⟩
  have row := List.all_eq_true.mp (ok t (List.mem_range.mpr (by omega)))
  have cell := Bool.and_eq_true _ _ |>.mp (row j (List.mem_range.mpr (by omega)))
  exact Nat.lt_of_le_of_lt bound.2 (of_decide_eq_true cell.1)

-- TABLES
def east : Table := [
  [2521001],
  [2525002],
  [2529003],
  [2533004],
  [2537005,2538004],
  [2541006,2543004,2543004],
  [2545007,2548004,2548004,2550004],
  [2549008,2553004,2553004,2555004,2555004],
  [2553009,2558004,2558004,2560004,2560004,2562004],
  [2557010,2563004,2563004,2565004,2565004,2567004,2569004],
  [2561011,2568004,2568004,2570004,2570004,2572004,2574004,2575004],
  [2565012,2573004,2573004,2575004,2575004,2577004,2579004,2580004,2582004],
  [2569013,2578004,2578004,2580004,2580004,2582004,2584004,2585004,2587004,2588004],
  [2573014,2583004,2583004,2585004,2585004,2587004,2589004,2590004,2592004,2593004,2595004],
  [2577015,2588004,2588004,2590004,2590004,2592004,2594004,2595004,2597004,2598004,2600004,2601004],
  [2581016,2593004,2593004,2595004,2595004,2597004,2599004,2600004,2602004,2603004,2605004,2606004,2608004],
  [2585017,2598004,2598004,2600004,2600004,2602004,2604004,2605004,2607004,2608004,2610004,2611004,2613004,2615004]]
theorem eastOk : good false east 16 = true := by decide
theorem eastSteps {t j a : Nat} (w : Reach false t j a) (finish : roof false ≤ a) :
    17 ≤ t := by
  apply Nat.le_of_not_lt
  intro ht
  exact Nat.not_le_of_lt (verified eastOk w (by omega)) finish
#print axioms eastSteps

def upper : Table := [
  [2801001],
  [2805002],
  [2809003],
  [2813004],
  [2817005,2818004],
  [2821006,2823004,2823004],
  [2825007,2828004,2828004,2830004],
  [2829008,2833004,2833004,2835004,2835004],
  [2833009,2838004,2838004,2840004,2840004,2842004],
  [2837010,2843004,2843004,2845004,2845004,2847004,2849004],
  [2841011,2848004,2848004,2850004,2850004,2852004,2854004,2855004],
  [2845012,2853004,2853004,2855004,2855004,2857004,2859004,2860004,2862004],
  [2849013,2858004,2858004,2860004,2860004,2862004,2864004,2865004,2867004,2868004],
  [2853014,2863004,2863004,2865004,2865004,2867004,2869004,2870004,2872004,2873004,2875004],
  [2857015,2868004,2868004,2870004,2870004,2872004,2874004,2875004,2877004,2878004,2880004,2881004],
  [2861016,2873004,2873004,2875004,2875004,2877004,2879004,2880004,2882004,2883004,2885004,2886004,2888004],
  [2865017,2878004,2878004,2880004,2880004,2882004,2884004,2885004,2887004,2888004,2890004,2891004,2893004,2895004],
  [2869018,2883004,2883004,2885004,2885004,2887004,2889004,2890004,2892004,2893004,2895004,2896004,2898004,2900004,2902004],
  [2873019,2888004,2888004,2890004,2890004,2892004,2894004,2895004,2897004,2898004,2900004,2901004,2903004,2905004,2907004,2910004],
  [2877020,2893004,2893004,2895004,2895004,2897004,2899004,2900004,2902004,2903004,2905004,2906004,2908004,2910004,2912004,2915004,2917004],
  [2881021,2898004,2898004,2900004,2900004,2902004,2904004,2905004,2907004,2908004,2910004,2911004,2913004,2915004,2917004,2920004,2922004,2925004],
  [2885022,2903004,2903004,2905004,2905004,2907004,2909004,2910004,2912004,2913004,2915004,2916004,2918004,2920004,2922004,2925004,2927004,2931004,2933004],
  [2889023,2908004,2908004,2910004,2910004,2912004,2914004,2915004,2917004,2918004,2920004,2921004,2923004,2925004,2927004,2931004,2933004,2937004,2939004,2942004],
  [2893024,2913004,2913004,2915004,2915004,2917004,2919004,2920004,2922004,2923004,2925004,2926004,2928004,2931004,2933004,2937004,2939004,2949004,2951000,2951000,2951000],
  [2897025,2918004,2918004,2920004,2920004,2922004,2924004,2925004,2927004,2928004,2931004,2932004,2934004,2937004,2939004,2949004,2951000,2954004,2956004,2959004,2963000,2963000],
  [2901026,2923004,2923004,2925004,2925004,2927004,2929004,2931004,2933004,2934004,2937004,2938004,2940004,2949004,2951000,2954004,2956004,2959004,2961004,2965004,2969000,2972000,2981000],
  [2905027,2928004,2928004,2931004,2931004,2933004,2935004,2937004,2939004,2940004,2949004,2950004,2951000,2954004,2956004,2959004,2961004,2965004,2967004,2971004,2981000,2983000,2991000,2991000],
  [2909028,2934004,2934004,2937004,2937004,2939004,2941004,2949004,2951000,2951000,2954004,2955004,2957004,2959004,2961004,2965004,2967004,2971004,2973004,2983000,2991000,2991000,2999000,2999000,3002000],
  [2913029,2940004,2940004,2949004,2949004,2951000,2951000,2954004,2956004,2957004,2959004,2960004,2963004,2965004,2967004,2971004,2973004,2983000,2983000,2991000,2999000,2999000,3004000,3007000,3010000,3010000]]
theorem upperOk : good true upper 28 = true := by decide
theorem upperSteps {t j a : Nat} (w : Reach true t j a) (finish : roof true ≤ a) :
    29 ≤ t := by
  apply Nat.le_of_not_lt
  intro ht
  exact Nat.not_le_of_lt (verified upperOk w (by omega)) finish
#print axioms upperSteps

-- First ascent to either elevator. In 11 the spring is granted after
-- three slow reads plus the read that can first touch it.
theorem initial11 : 2434000+3*3170 < 2445000 ∧
    2464000+7*3170+7*4001 < 2517000 ∧
    2464000+7*3170+8*4001 ≤ 2521001 := by decide
theorem afterLip (d h : Nat) (foot : h ≤ 2619000) (v : 2674000 ≤ h+d*5000) :
    11 ≤ d ∧ 10 ≤ d-1 := by omega
theorem noTracker (t : Nat) (live : t ≤ 13) :
    3467+18*t < 3730 := by omega
theorem static12 : 2698000+16*3000 < 2749000 ∧
    2698000+11*3000+4*4001 < 2749000 ∧
    2698000+17*3000 < 2752000 ∧ 2698000+11*3000+5*4001 < 2752000 ∧
    22+3 < 17+12 ∧ 2730000+4*4001+3000 < 2751000 := by decide

-- Use ONE side height f = -ceil(Y), never take separate best optima.
theorem shared (f q k l r : Nat) (side : f*1000 ≤ 2731000+4001*q)
    (sensor : 2797000 ≤ max 2744000 ((f+1)*1000) + 4001*k)
    (low : 22 ≤ l) (climb : 21+q ≤ l) (rise : 29+k ≤ r) :
    65 ≤ l+r ∧ (2744 ≤ f → 67 ≤ l+r) := by omega

theorem tails (a b c : Nat)
    (climb : 46 ≤ a) (joint : 65 ≤ b+c) :
    225 ≤ a-2+40+(b+c-4+80) := by omega
theorem alternatives :
    46 ≤ 28+19 ∧ 37 ≤ 28+9 ∧ 43 ≤ 28+19 ∧
    141 ≤ 4*37 ∧ 225 ≤ 2*37+57+104 := by decide
theorem chapter (p m t e : Nat)
    (prefixPaid : 454 ≤ p) (middle : min (537+139) (539+74+102) ≤ m)
    (tail : 225 ≤ t) (terminal : 18 ≤ e) : 1373 ≤ p+m+t+e := by omega
theorem bills :
    1373*17 = 23341 ∧ 102+225+18 = 345 ∧ 139+225+18 = 382 ∧
    2505+382 = 2887 ∧ 2333+209+345 = 2887 ∧ 2394+148+345 = 2887 := by decide
end Ridge
#print axioms Ridge.verified
#print axioms Ridge.shared
#print axioms Ridge.chapter
