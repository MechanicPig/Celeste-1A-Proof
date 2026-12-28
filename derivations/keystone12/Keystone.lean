import Init
set_option maxRecDepth 5000
set_option maxHeartbeats 7000000
namespace Keystone

-- The two components may have different maxima. The larger raw
-- amplitude is never a lower bound on what can be spent.
structure Ledger where
  raw : Nat
  usable : Nat

def Covers (d : Ledger) (u : Nat) (ok : Prop) :=
  u ≤ d.raw ∧ (ok → u ≤ d.usable)

def ledgerJoin (d e : Ledger) : Ledger :=
  ⟨max d.raw e.raw, max d.usable e.usable⟩

theorem merge {u : Nat} {ok : Prop} {d e : Ledger}
    (h : Covers d u ok ∨ Covers e u ok) : Covers (ledgerJoin d e) u ok := by
  simp only [Covers,ledgerJoin] at *
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ <;> exact ⟨by omega, fun p => by have := h' p; omega⟩

theorem reject {d : Ledger} {u : Nat} {ok : Prop} (z : Covers d u ok)
    (cut : 205 < u → ¬ ok) : Covers ⟨d.raw,min d.usable 205⟩ u ok := by
  refine ⟨z.1,fun p => ?_⟩
  have := z.2 p
  have c : u ≤ 205 := Nat.le_of_not_gt (fun h => cut h p)
  exact Nat.le_min.mpr ⟨this, c⟩

theorem payable {u v w f : Nat} {d : Ledger} {ok : Prop}
    (covered : Covers d u ok) (same : ok → w ≤ max f (max (v+49) u))
    (elsewhere : ¬ok → w ≤ max f (v+49)) : w ≤ max f (max (v+49) d.usable) := by
  by_cases h : ok
  · have := covered.2 h; have := same h; omega
  · have := elsewhere h; omega

theorem eastAligned {x col d : Int} (probe : 0 < d) (cap : d ≤ 5)
    (hit : 8*col < 8*x+d) : 8*col < 8*x+1 := by omega

-- First physical movement; two direct updates and two through the
-- following pointer are paid for even if the actor order were to flip.
theorem firstMove {l h a b : Nat} (low : 23 ≤ l) (high : 39 ≤ h)
    (A : l+15 ≤ a) (B : h+15 ≤ b) : 38 ≤ a ∧ 53 < b := by omega
theorem shift {d s t w : Nat} (a : d ≤ 3) (b : s ≤ 3) (c : t ≤ 3) (e : w ≤ 3) :
    t+w ≤ 6 ∧ d+s+t+w ≤ 12 := by omega
theorem pointer {p q : Nat} (arm : 34 ≤ p) (later : p ≤ q) (elapsed : q-p ≤ 13) :
    q-p ≤ min (q-34) 13 := by omega

-- g is the integer foot coordinate at first horizontal contact.
-- In the sole difficult phase a 4 px corner at g=2785 is not available.
theorem lip {g next : Nat} (hi : g ≤ 2785)
    (motion : next ≤ g+3 ∨ (g < 2785 ∧ next ≤ g+4)) : next ≤ 2788 := by omega

def Eligible (k f : Nat) :=
  2 ≤ k ∧ (15 ≤ k ∨ 2797000 ≤ 1000*f + 4001*k)
def Finishes (t h l f : Nat) := t ≤ l ∧ 1000*f ≤ h + 4001*(l-t)

theorem sealedMouth {f k : Nat} (cap : f ≤ 2792)
    (rise : 15 ≤ k ∨ 2797000 ≤ 1000*f + 4001*k) : Eligible k f := by
  exact ⟨by omega,rise⟩

theorem earliest {t h l k f : Nat} (early : 54 ≤ t)
    (closed : h + 4001*68 < 2797000+4001*t)
    (continues : Finishes t h l f) (able : Eligible k f) : 69 ≤ l+k := by
  unfold Eligible at able
  unfold Finishes at continues
  omega
theorem sole {l k f : Nat} (seen : 66 ≤ l)
    (cap : l = 66 → f ≤ 2788) (able : Eligible k f) : 69 ≤ l+k := by
  unfold Eligible at able
  omega
theorem later {t l k f : Nat} (d : 54 ≤ t) (continues : Finishes t 2735001 l f)
    (able : Eligible k f) : 69 ≤ l+k := by
  apply earliest d _ continues able
  omega
theorem rawPre {t h l k f : Nat} (early : 54 ≤ t)
    (closed : h + 4001*64 < 2797000+4001*t)
    (continues : Finishes t h l f) (able : Eligible k f) : 65 ≤ l+k := by
  unfold Eligible at able
  unfold Finishes at continues
  omega

-- No extension of a short-window price to the return stroke.
theorem through {l k r : Nat} (first : 54 ≤ l) (head : 69 ≤ l+k)
    (tail : r ≤ 65 → k+51 ≤ r) : 120 ≤ l+r := by omega
theorem second {l k r : Nat} (first : 54 ≤ l) (head : 15 ≤ k)
    (tail : r ≤ 65 → k+51 ≤ r) : 120 ≤ l+26+r := by omega
theorem restart {l k r : Nat} (first : 46 ≤ l) (head : 1 ≤ k)
    (tail : r ≤ 65 → k+51 ≤ r) : 120 ≤ 26+l+r := by omega
theorem both {l k r : Nat} (first : 46 ≤ l) (head : 15 ≤ k)
    (tail : r ≤ 65 → k+51 ≤ r) : 120 ≤ 52+l+r := by omega
theorem pillar {t : Nat} (high : 2749 ≤ 2698+5*t) : 11 ≤ t := by omega
theorem entry {n : Nat} (doors : 120+80 ≤ n ∨ 160+11+37 ≤ n ∨ 160+54 ≤ n ∨
    160+26+37 ≤ n ∨ 185+26 ≤ n ∨ 222 ≤ n) : 200 ≤ n := by omega
theorem east {n a : Nat} (through12 : 200 ≤ a)
    (path : 344+102+40+a+47 ≤ n ∨ 344+86+31+40+a+47 ≤ n ∨ 344+400 ≤ n ∨ 166+582 ≤ n) :
    733 ≤ n := by omega
theorem chapter {n pre tail : Nat} (first : 1371 ≤ pre)
    (branch : 733 ≤ tail ∨ 791 ≤ tail) (sum : pre+tail ≤ n) : 2104 ≤ n := by omega
theorem rangeCheck : 2104*17 = 35768 ∧ 2887-2104 = 783 ∧ 2162 ≤ 2192 := by decide

def sealedOn (n : Nat) (p : Nat × Nat) : Bool :=
  decide (54 ≤ p.1 ∧ p.2 + 4001*n < 2797000+4001*p.1)
def invoice (f : Nat) (p : Nat × Nat) : Nat :=
  let t := p.1
  let base := t+(1000*f-p.2+4000)/4001
  if t == 66 && f > 2788 then max 67 base else base
def cost (f : Nat) (cs : List (Nat × Nat)) :=
  cs.foldl (fun a b => min a (invoice f b)) 200
theorem addShared {u v d : Nat} (q : u ≤ v) : u+d ≤ v+d := by omega
theorem membership {n t h : Nat} {xs : List (Nat × Nat)} (w : (t,h) ∈ xs)
    (test : xs.all (sealedOn n) = true) : 54 ≤ t ∧ h + 4001*n < 2797000+4001*t := by
  have k := List.all_eq_true.mp test (t,h) w
  exact of_decide_eq_true k
def earlier : List (Nat × Nat) := [(61, 2747501), (62, 2770501), (63, 2772501), (64, 2774501), (65, 2778003), (67, 2791501), (68, 2791501)]
def priorWide : List (Nat × Nat) := [(55, 2759011), (56, 2761505), (57, 2764501), (58, 2766501), (59, 2768501), (60, 2770841), (61, 2776501), (62, 2781501), (63, 2784501), (64, 2786847), (65, 2789501), (66, 2791501), (67, 2791501), (68, 2791501)]

theorem earlyCheck : earlier.all (sealedOn 68) = true := by decide
theorem weakerCheck : priorWide.all (sealedOn 64) = true := by decide
theorem certify {l k f t h : Nat} (able : Eligible k f)
    (inList : (t,h) ∈ earlier) (path : Finishes t h l f) : 69 ≤ l+k :=
  let a := membership inList earlyCheck
  earliest a.1 a.2 path able
theorem wider {l k f t h : Nat} (able : Eligible k f)
    (inList : (t,h) ∈ priorWide) (path : Finishes t h l f) : 65 ≤ l+k :=
  let a := membership inList weakerCheck
  rawPre a.1 a.2 path able
def all : List (Nat × Nat) := (54,2735001)::(66,2789501)::(69,2792000)::earlier
def small : List (Nat × Nat) := [(54,2735001),(62,2770501),(66,2789501)]
def store (v : Nat × Nat × Nat) : Bool :=
  let f := v.1
  decide (cost f all = v.2.1 ∧ cost f small = v.2.1 ∧ 69 ≤ v.2.1 + v.2.2)
theorem span0Check : ([(2680, 54, 15), (2681, 54, 15), (2682, 54, 15), (2683, 54, 15), (2684, 54, 15), (2685, 54, 15), (2686, 54, 15), (2687, 54, 15), (2688, 54, 15), (2689, 54, 15), (2690, 54, 15), (2691, 54, 15), (2692, 54, 15), (2693, 54, 15), (2694, 54, 15)] : List (Nat × Nat × Nat)).all store = true := by decide
theorem span15Check : ([(2695, 54, 15), (2696, 54, 15), (2697, 54, 15), (2698, 54, 15), (2699, 54, 15), (2700, 54, 15), (2701, 54, 15), (2702, 54, 15), (2703, 54, 15), (2704, 54, 15), (2705, 54, 15), (2706, 54, 15), (2707, 54, 15), (2708, 54, 15), (2709, 54, 15)] : List (Nat × Nat × Nat)).all store = true := by decide
theorem span30Check : ([(2710, 54, 15), (2711, 54, 15), (2712, 54, 15), (2713, 54, 15), (2714, 54, 15), (2715, 54, 15), (2716, 54, 15), (2717, 54, 15), (2718, 54, 15), (2719, 54, 15), (2720, 54, 15), (2721, 54, 15), (2722, 54, 15), (2723, 54, 15), (2724, 54, 15)] : List (Nat × Nat × Nat)).all store = true := by decide
theorem span45Check : ([(2725, 54, 15), (2726, 54, 15), (2727, 54, 15), (2728, 54, 15), (2729, 54, 15), (2730, 54, 15), (2731, 54, 15), (2732, 54, 15), (2733, 54, 15), (2734, 54, 15), (2735, 54, 15), (2736, 55, 15), (2737, 55, 15), (2738, 55, 15), (2739, 55, 15)] : List (Nat × Nat × Nat)).all store = true := by decide
theorem span60Check : ([(2740, 56, 15), (2741, 56, 15), (2742, 56, 15), (2743, 56, 15), (2744, 57, 15), (2745, 57, 14), (2746, 57, 14), (2747, 57, 14), (2748, 58, 13), (2749, 58, 13), (2750, 58, 13), (2751, 58, 12), (2752, 59, 12), (2753, 59, 12), (2754, 59, 11)] : List (Nat × Nat × Nat)).all store = true := by decide
theorem span75Check : ([(2755, 59, 11), (2756, 60, 11), (2757, 60, 10), (2758, 60, 10), (2759, 60, 10), (2760, 61, 10), (2761, 61, 9), (2762, 61, 9), (2763, 61, 9), (2764, 62, 9), (2765, 62, 8), (2766, 62, 8), (2767, 62, 8), (2768, 62, 8), (2769, 62, 7)] : List (Nat × Nat × Nat)).all store = true := by decide
theorem span90Check : ([(2770, 62, 7), (2771, 63, 7), (2772, 63, 7), (2773, 63, 6), (2774, 63, 6), (2775, 64, 6), (2776, 64, 6), (2777, 64, 5), (2778, 64, 5), (2779, 65, 5), (2780, 65, 5), (2781, 65, 4), (2782, 65, 4), (2783, 66, 4), (2784, 66, 4)] : List (Nat × Nat × Nat)).all store = true := by decide
theorem span105Check : ([(2785, 66, 3), (2786, 66, 3), (2787, 66, 3), (2788, 66, 3), (2789, 67, 2), (2790, 67, 2), (2791, 67, 2), (2792, 67, 2)] : List (Nat × Nat × Nat)).all store = true := by decide

theorem mustKeepCheck :
    cost 2720 (small.filter (fun p => p.1 != 54)) > cost 2720 all ∧
    cost 2768 (small.filter (fun p => p.1 != 62)) > cost 2768 all ∧
    cost 2787 (small.filter (fun p => p.1 != 66)) > cost 2787 all := by decide
theorem hiddenCheck : invoice 2791 (67,2791501) + 2 = 69 ∧
    cost 2791 small + 2 = 69 := by decide
#print axioms merge
#print axioms reject
#print axioms payable
#print axioms eastAligned
#print axioms firstMove
#print axioms shift
#print axioms pointer
#print axioms lip
#print axioms sealedMouth
#print axioms earliest
#print axioms sole
#print axioms later
#print axioms rawPre
#print axioms through
#print axioms second
#print axioms restart
#print axioms both
#print axioms pillar
#print axioms entry
#print axioms east
#print axioms chapter
#print axioms rangeCheck
#print axioms addShared
#print axioms membership
#print axioms earlyCheck
#print axioms weakerCheck
#print axioms certify
#print axioms wider
#print axioms span0Check
#print axioms span15Check
#print axioms span30Check
#print axioms span45Check
#print axioms span60Check
#print axioms span75Check
#print axioms span90Check
#print axioms span105Check
#print axioms mustKeepCheck
#print axioms hiddenCheck
end Keystone
