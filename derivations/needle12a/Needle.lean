import Init
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
namespace Needle

-- Day-indexed inclusion. No interchangeability of positions or suffix optimum.
inductive Path {σ : Type} (move : Nat → σ → σ → Prop)
    (start : Nat) (x : σ) : Nat → σ → Prop
| refl : Path move start x start x
| next {t u v} : Path move start x t u → move t u v → Path move start x (t+1) v

theorem transfer {σ δ : Type} {move : Nat → σ → σ → Prop} {live : Nat → δ → Prop}
    {rep : Nat → σ → δ → Prop} {s t : Nat} {x y : σ}
    (init : ∃ a, live s a ∧ rep s x a)
    (advance : ∀ n u v a, live n a → rep n u a → move n u v →
      ∃ b, live (n+1) b ∧ rep (n+1) v b)
    (h : Path move s x t y) : ∃ a, live t a ∧ rep t y a := by
  induction h with
  | refl => exact init
  | @next k u v _ step ih =>
    obtain ⟨a, ha, hu⟩ := ih
    exact advance k u v a ha hu step

theorem transfer_exclusion {σ δ : Type} {move : Nat → σ → σ → Prop}
    {live : Nat → δ → Prop} {rep : Nat → σ → δ → Prop} {s t : Nat} {x y : σ}
    (init : ∃ a, live s a ∧ rep s x a)
    (advance : ∀ n u v a, live n a → rep n u a → move n u v →
      ∃ b, live (n+1) b ∧ rep (n+1) v b)
    (none : ∀ a, live t a → ¬rep t y a) (h : Path move s x t y) : False := by
  obtain ⟨a,ha,hb⟩ := transfer init advance h
  exact none _ ha hb

-- A cold birth may have more time left. Count alone cannot preserve the
-- right to vertical lift; below the predicate also survives the join.
def Hot (last maxHold day left : Nat) : Prop :=
  0 < left ∧ day + left ≤ last + maxHold
theorem hot_merge {l t d a b : Nat} (agree : Hot l t d a ↔ Hot l t d b) :
    Hot l t d (max a b) ↔ Hot l t d a := by unfold Hot at *; omega
theorem hot_age {l t d a : Nat} (old : 1 < a) :
    Hot l t (d+1) (a-1) ↔ Hot l t d a := by unfold Hot; omega
theorem hot_pay {l t d a : Nat} (old : Hot l t d a) :
    d+1+a ≤ l+(t+1) := by unfold Hot at old; omega
theorem cap_half {v : Nat} (clip : v ≤ 130) : 105+v ≤ 2*118 := by omega
theorem charge_width :
  2100 + (1700*7 + 43*28) > 24*600 := by decide
theorem active_width : 6*210 + 250 > 24*60 ∧ 6*250 > 24*60 := by decide
theorem half_width : (5*325 - 11*10) > 24*60 ∧ 52500 > 3*15001 := by decide

-- A stored jump cannot remain young through a paid descent.
theorem lateAge {g₀ g k age : Nat} (a : 2944000 ≤ g₀) (b : g ≤ 2910000)
    (fall : g₀ ≤ 1000 + g + 4001*k) (enter : k+1 ≤ age) :
    9 ≤ k ∧ 15-age ≤ 5 := by omega
theorem coast {p : Nat} (k : p ≤ 10) : 2801001 + 3000*p < 2869000 := by omega
theorem coast_slow {p : Nat}
    (reach : 2869000 ≤ 2801001 + 30000 + 2001*(p-10)) : 29 ≤ p := by omega
theorem weak {t : Nat} (reach : 2869000 ≤ 2801001 + 3000*t + 10010) :
    20 ≤ t := by omega
theorem needs_press {t : Nat}
    (reach : 2869000 ≤ 2801002 + 3000*(t-1) + 10010) : 21 ≤ t := by omega
theorem not_UP {t : Nat}
    (reach : 2869000 ≤ 2801002 + 3000*(t-1)) : 24 ≤ t := by omega

def launch (p j : Nat) :=
  2801002 + 3000*min 10 p + 2001*(p-10) + 4001*j
def rayDate : List (Nat) := [29, 28, 27, 26, 25, 24, 23, 22, 21, 21]
def cold : List (Nat × Nat) := [(29, 61), (20, 70), (21, 69), (24, 66), (29, 62), (28, 62), (27, 64), (26, 64), (25, 65), (24, 66), (23, 67), (22, 68), (21, 70), (21, 70)]
def low : List (Nat × Nat × Nat) := [(46, 46, 46), (48, 45, 46), (49, 46, 46), (51, 48, 47), (52, 49, 48), (51, 47, 48), (50, 46, 48), (50, 45, 48), (51, 45, 48), (53, 48, 49), (54, 48, 50), (55, 49, 51), (56, 50, 52), (58, 53, 53), (59, 54, 54), (60, 55, 55), (61, 56, 56), (63, 58, 57), (64, 59, 58), (65, 60, 59), (67, 62, 60), (68, 63, 61), (69, 64, 62), (71, 66, 63), (72, 67, 64), (73, 68, 65), (75, 71, 66)]
def alt : List (Nat) := [299, 298, 326, 319, 297, 297, 312, 297, 352, 352, 352, 352, 322, 322, 322, 301, 301, 301, 301, 301, 371, 371, 371, 301, 301, 341, 301, 301, 301, 301, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333]
def east : List (Nat) := [926, 939, 1044, 1088, 1050, 1229, 1032]
def west : List (Nat) := [971, 1007, 1112, 1024, 986, 1165, 968]
theorem minray : ((List.range 10).all fun j =>
    ((List.range 30).all fun p => decide
      (launch p (j+1) < 2869000 ∨ rayDate.getD j 0 ≤ p+1+(j+1)))) = true := by
  decide +kernel
theorem cold_price : (cold.all fun r => decide (90 ≤ r.1+r.2)) = true := by decide +kernel
theorem cold_branch {k b r p q : Nat}
    (ordered : k ≤ b) (fee : (p,q) ∈ cold) (tape : b+p+q ≤ r) :
    k+90 ≤ r := by
  have : 90 ≤ p+q := of_decide_eq_true (List.all_eq_true.mp cold_price _ fee)
  omega

theorem renewal {k f a t : Nat}
    (high : k+44 ≤ f) (drop : f+9+1 ≤ a) (suffix : a+36 ≤ t) : k+90 ≤ t := by omega
theorem slots : (low.all fun r => decide (46 ≤ r.1 ∧ 45 ≤ r.2.1 ∧ 46 ≤ r.2.2)) = true := by
  decide +kernel
theorem low_return {a r x y z : Nat} (day : (x,y,z) ∈ low)
    (use : a+x+36 ≤ r ∨ a+y+37 ≤ r ∨ a+z+36 ≤ r) : a+82 ≤ r := by
  have : 46 ≤ x ∧ 45 ≤ y ∧ 46 ≤ z := of_decide_eq_true (List.all_eq_true.mp slots _ day)
  omega
theorem more_low {a r : Nat}
    (extra : a+50+36 ≤ r ∨ a+24+4+12+17+30 ≤ r ∨ a+24+4+16+24+21 ≤ r ∨
             a+43+4+7+1+30 ≤ r) : a+82 ≤ r := by omega
theorem calendar {d a r : Nat}
    (dated : d+10 ≤ r-a)
    (cell : 71 < d+(r-(a+10+d))) : a+82 ≤ r := by omega

def Window (k a r : Nat) : Prop :=
   104 < r ∨ k+90 ≤ r ∨ a+82 ≤ r
theorem direct {l k a r : Nat} (h : Window k a r)
    (one : 112 ≤ l) (two : 127 ≤ l+k) (three : 135 ≤ l+a) :
    297 ≤ l+r+80 := by unfold Window at h; omega
theorem fresh {k a r : Nat} (h : Window k a r) (one : 2 ≤ k) (two : 2 ≤ a) :
    84 ≤ r := by unfold Window at h; omega
theorem rebuild {l r : Nat} (one : 112 ≤ l) (two : 84 ≤ r) :
    297 ≤ l+80+26+r := by omega
theorem fee_alt : (alt.all fun r => decide (297 ≤ r)) = true := by decide +kernel
theorem detour {t : Nat} (different : 9*37 ≤ t ∨ ∃ r ∈ alt, r ≤ t) : 297 ≤ t := by
  rcases different with h | ⟨r,hr,ht⟩
  · omega
  · have : 297 ≤ r := of_decide_eq_true (List.all_eq_true.mp fee_alt _ hr)
    omega
theorem front : (east.all fun r => decide (926 ≤ r)) = true := by decide +kernel
theorem back : (west.all fun r => decide (968 ≤ r)) = true := by decide +kernel
theorem chapter {u v t : Nat} (prior : 1671 ≤ u) (paid : u+v ≤ t)
    (terminal : (∃ i ∈ east, i ≤ v) ∨ (∃ i ∈ west, i ≤ v)) :
    2597 ≤ t := by
  rcases terminal with ⟨i,hi,hv⟩|⟨i,hi,hv⟩
  · have : 926 ≤ i := of_decide_eq_true (List.all_eq_true.mp front _ hi)
    omega
  · have : 968 ≤ i := of_decide_eq_true (List.all_eq_true.mp back _ hi)
    omega
theorem west_fee {u v t : Nat} (prior : 1671 ≤ u) (paid : u+v ≤ t)
    (terminal : ∃ i ∈ west, i ≤ v) : 2639 ≤ t := by
  obtain ⟨i,hi,hv⟩ := terminal
  have : 968 ≤ i := of_decide_eq_true (List.all_eq_true.mp back _ hi)
  omega
theorem units : 2597*17=44149 ∧ 2639*17=44863 ∧ 2887-2597=290 := by decide

#print axioms transfer
#print axioms transfer_exclusion
#print axioms hot_merge
#print axioms hot_age
#print axioms hot_pay
#print axioms cap_half
#print axioms charge_width
#print axioms active_width
#print axioms half_width
#print axioms lateAge
#print axioms coast
#print axioms coast_slow
#print axioms weak
#print axioms needs_press
#print axioms not_UP
#print axioms minray
#print axioms cold_price
#print axioms cold_branch
#print axioms renewal
#print axioms slots
#print axioms low_return
#print axioms more_low
#print axioms calendar
#print axioms direct
#print axioms fresh
#print axioms rebuild
#print axioms fee_alt
#print axioms detour
#print axioms front
#print axioms back
#print axioms chapter
#print axioms west_fee
#print axioms units
end Needle
