import Init
namespace Quartet

-- Conditional integer ledger. One native paid tick is the unit; all
-- pixel premises here use thousandths. Not a formalization of Celeste.
def Gate (e x : Nat) : Prop :=
   (169 ≤ e ∧ x ≤ 1065) ∨ (170 ≤ e ∧ x ≤ 1066) ∨ 171 ≤ e

theorem rim (e x : Nat)
    (a : (171 ≤ e) ∨ (169 ≤ e ∧ (e = 169 → 1000*x ≤ 872000+193478+500)
       ∧ (e = 170 → 1000*x ≤ 872000+194408+500))) : Gate e x := by
  unfold Gate; omega

theorem first (a super free : Nat) (p : 82 ≤ a) (b : 19 ≤ super)
    (c : 12 ≤ free) : 124 ≤ a+super+free+11 := by omega

theorem funnel (e z : Nat)
    (h : (169 ≤ e ∧ 23 ≤ z) ∨ (170 ≤ e ∧ 21 ≤ z) ∨
         (171 ≤ e ∧ 20 ≤ z) ∨ (172 ≤ e ∧ 19 ≤ z)) :
    191 ≤ e+z ∧ (e = 169 → 192 ≤ e+z) := by omega

theorem firstDrive (d j s : Nat) (a : 5+d ≤ j) (b : j ≤ s+1)
    (c : 22 ≤ d) : 26 ≤ s := by omega

theorem lateDrive (s b e : Nat) (a : 35 ≤ s)
    (h : s+5 ≤ b) (t : b ≤ e) (q : e ≤ 45) : e-b+1 ≤ 6 := by omega

theorem wall3 (n s height : Nat) (s0 : 26 ≤ s) (target : 871500 ≤ height)
    (mid : n ≤ 45 → 26 ≤ s → s ≤ 34 → height ≤ 871089)
    (late : n ≤ 45 → 35 ≤ s → height ≤ 871006) :
    46 ≤ n := by
  by_cases early : n ≤ 45
  · by_cases middle : s ≤ 34
    · have h := mid early s0 middle; omega
    · have h := late early (by omega); omega
  · omega

theorem charges (r l : Nat)
    (z : (38 ≤ r ∧ 41 ≤ l) ∨ (45 ≤ r ∧ 34 ≤ l)) :
    79 ≤ r+l := by omega

theorem last (start one two three : Nat)
    (f : (start ≥ 25 ∧ one ≥ 14 ∧ two ≥ 6 ∧ three ≥ 27) ∨
         (start ≥ 23 ∧ one ≥ 15 ∧ two ≥ 6 ∧ three ≥ 28)) :
    74 ≤ start + one + two + three + 2 := by omega

theorem join (e z d f r l v : Nat)
    (front : 191 ≤ e+z) (drive : 46 ≤ d) (spring : 16 ≤ f)
    (together : 79 ≤ r+l) (endRun : 74 ≤ v) :
    406 ≤ e+z+d+f+r+l+v ∧ 566 ≤ e+z+d+f+r+l+v+4*40 := by omega

theorem equality (e z d f r l v : Nat)
    (front : 191 ≤ e+z ∧ (e = 169 → 192 ≤ e+z))
    (drive : 46 ≤ d) (spring : 16 ≤ f)
    (together : (38 ≤ r ∧ 41 ≤ l) ∨ (45 ≤ r ∧ 34 ≤ l))
    (endRun : 74 ≤ v) (eq : e+z+d+f+r+l+v ≤ 406) :
    e ≠ 169 ∧ e+z=191 ∧ d=46 ∧ f=16 ∧
    ((r=38 ∧ l=41) ∨ (r=45 ∧ l=34)) ∧ v=74 := by omega

theorem wall (h v : Nat)
    (cold : h ≤ 86406) (paid : v ≤ h) : v < 86500 := by omega

theorem noPair (u v a b : Nat) (x : u+a < 191)
    (p : u+b ≥ 191) (q : v+a ≥ 191) : a < b ∧ u < v := by omega

end Quartet
#print axioms Quartet.rim
#print axioms Quartet.first
#print axioms Quartet.funnel
#print axioms Quartet.firstDrive
#print axioms Quartet.lateDrive
#print axioms Quartet.wall3
#print axioms Quartet.charges
#print axioms Quartet.last
#print axioms Quartet.join
#print axioms Quartet.equality
#print axioms Quartet.wall
#print axioms Quartet.noPair
