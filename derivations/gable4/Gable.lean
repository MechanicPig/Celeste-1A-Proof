import Init
set_option maxHeartbeats 8000000
namespace Gable

/- A lift certificate does not assert that a candidate path with a late
  hit is physically realizable. It only transfers genuine prefixes. -/
inductive Path {A : Type} (r : A → A → Prop) : A → A → Prop where
  | refl {a} : Path r a a
  | more {a b c} : Path r a b → r b c → Path r a c

theorem toShadow {A : Type} {r : A → A → Prop} {used cold : A → Prop}
    (persistent : ∀ x y, r x y → used x → used y)
    (simulate : ∀ x y, r x y → cold x → ¬used y → cold y)
    {a b : A} (h : Path r a b) (base : cold a) (last : ¬used b) : cold b := by
  induction h with
  | refl => exact base
  | more _ link ih =>
    have prev := fun z => last (persistent _ _ link z)
    exact simulate _ _ link (ih prev) last

theorem discharge {A : Type} {r : A → A → Prop} {used cold goal : A → Prop}
    (persistent : ∀ x y, r x y → used x → used y)
    (simulate : ∀ x y, r x y → cold x → ¬used y → cold y)
    (frozen : ∀ x, cold x → ¬goal x)
    {a : A} (moving : ∀ x, Path r a x → used x → ¬goal x)
    (initial : cold a) {b : A} (h : Path r a b) : ¬goal b := by
  by_cases v : used b
  · exact moving b h v
  · exact frozen b (toShadow persistent simulate h initial v)

theorem noFalseErase {S T : Type} {r : S → S → Prop} {w : T → T → Prop}
    {marked : S → Prop} {cover : T → S → Prop}
    (shows : ∀ x y, r x y → ∀ b, cover b x → ∃ c, w b c ∧ cover c y)
    (tip : T → Prop) (good : S → Prop)
    (visible : ∀ x b, cover b x → marked x → good x → tip b)
    {a b s} (h : Path r a b) (init : cover s a)
    (audit : ∀ z, Path w s z → ¬tip z) (p : marked b) : ¬good b := by
  have rep : ∃ z, Path w s z ∧ cover z b := by
    clear p visible
    induction h with
    | refl => exact ⟨_,.refl,init⟩
    | more _ edge ih =>
      obtain ⟨u,ok,en⟩ := ih
      obtain ⟨v,e,vv⟩ := shows _ _ edge u en
      exact ⟨v,.more ok e,vv⟩
  obtain ⟨z,v,hz⟩ := rep
  exact fun hb => audit _ v (visible b z hz p hb)

theorem split {written live : Prop} (coverage : live → written) (verified : ¬written) :
    ¬live := fun h => verified (coverage h)

theorem tier (t : Nat) (a : 39 ≤ t) (b : t ≤ 62) :
    (39≤t ∧ t≤42) ∨ (43≤t ∧ t≤44) ∨ (45≤t ∧ t≤47) ∨
    (48≤t ∧ t≤50) ∨ (51≤t ∧ t≤62) := by omega

theorem keepCredit (x y u : Int) (hx : x ≤ u) (hy : y ≤ u) : max x y ≤ u := by omega
theorem keepTag (m a b : Nat) (hx : m ≤ a ∨ m ≤ b) : m ≤ max a b := by omega
theorem joinPending (p q u v : Nat) (a : p ≤ q) (b : u ≤ v) :
    16*p+u ≤ 16*q+v := by omega
theorem joinPhase (p q a b : Nat) (ha : a < 16) (hb : b < 16) (eq : p=q) :
    max (16*p+a) (16*q+b) = 16*p + max a b ∧ max a b < 16 := by omega

def phase (d s : Nat) : Nat := min 30 (d-s)
theorem span (t t0 l u e a : Nat) (s : l≤t0) (b : t0≤u)
    (j : e≤1) (k : a≤1) :
    phase t (u+3) ≤ phase t (t0+e+a+1) ∧ phase t (t0+e+a+1) ≤ phase t (l+1) := by
  unfold phase; omega

theorem gap (t t0 prev last a : Nat) (j : prev≤1) (k : last≤1) :
    phase t (t0+prev+a+1) ≤ phase (t+1) (t0+last+a+1) ∧
    phase (t+1) (t0+last+a+1) ≤ phase t (t0+prev+a+1) + 2 := by
  unfold phase; omega

theorem late (t0 d : Nat) (h : 39≤t0) (g : d≤74) :
    d < t0 + 1 + 30 + 30 + 1 := by omega
theorem noRear (t d : Nat) (h : 12≤t) (g : d≤75) : d < t+7+30+30+1 := by omega
theorem pre (t d b a : Nat) (h : d≤t+6) :
    phase d (t+7+b+a)=0 := by unfold phase; omega

/- Full proof by a local reverse bound on every edge at the test
   height, plus monotonicity. No assertion of exact attained height. -/
def lift (x n u : Int) := max x (min (x+n) u)
theorem liftMono (x y n u : Int) (g : x ≤ y) : lift x n u ≤ lift y n u := by
  unfold lift; omega

theorem feeArc (x y n u g c d h a b t : Int) (small : x < y)
    (hit : g ≤ lift x n u) (climb : h ≤ min (lift x n u) c + d)
    (test : g ≤ lift (y-1) n u → h ≤ min (lift (y-1) n u) c + d →
      min (min (lift (y-1) n u) c + d + a) b < t) :
    min (min (lift x n u) c + d + a) b < t := by
  have w := liftMono x (y-1) n u (by omega)
  have v := test (by omega) (by omega)
  omega

inductive EndIn {A : Type} (step : A → A → Prop) (accept : A → Prop) :
    Nat → A → Prop where
  | endNow {x t} : accept x → EndIn step accept t x
  | advance {x y t} : step x y → EndIn step accept t y → EndIn step accept (t+1) x

theorem blocks {A : Type} {step : A → A → Prop} {accept : A → Prop}
    (below : Nat → A → Prop) (pay : ∀ t x, below t x → ¬accept x)
    (stays : ∀ t x y, below (t+1) x → step x y → below t y)
    {n : Nat} {s} (out : EndIn step accept n s) : ¬below n s := by
  induction out with
  | endNow a => exact fun k => pay _ _ k a
  | advance p _ ih => exact fun k => ih (stays _ _ _ k p)

theorem flatOver (y z : Int) (h : y ≤ z-9) : y+8 < z := by omega
theorem higher (y z : Int) (h : y ≤ z-3) : y+3 ≤ z := by omega
theorem rising (v a : Int) (h : v ≤ -901) (c : a ≤ 901) : v+a ≤ 0 := by omega
theorem openTop (f p : Int) (h : p+8<f) (l : f < p+27) :
    (p ≤ f-7 ∧ f-7<p+16) ∨ (p ≤ f-11 ∧ f-11<p+16) := by omega

theorem wall (x n : Int) (lower : -1800≤x) (upper : x≤1800)
    (u : -1800 ≤ n+x ∧ n+x ≤ 1800) : -3600≤n ∧ n≤3600 := by omega
theorem aSixth (v p : Nat) (a : v≤9942) (b : p≤12084) : v ≤ 10*995 ∧ p ≤ 10*1209 := by omega
theorem waits (t : Nat) (elapsed : 105000 ≤ t*15001) : 7 ≤ t := by omega
theorem route (n : Nat) (a : 74<n) : 115 ≤ n+40 := by omega
theorem retreat (h s t : Nat) (a : 7≤h) (b : 3*37≤s) (c : h+s≤t+2) : 116≤t := by omega
theorem first (q : Nat) (h : 115≤q ∨ 122≤q ∨ 116≤q) : 115≤q := by omega
theorem join3 (q b : Nat) (h : 394≤q) (r : 115≤b) : 509≤q+b := by omega
theorem join6 (q b c : Nat) (h : 509≤q) (r : 113≤b) (u : 134≤c) : 756≤q+b+c := by omega
theorem join9 (q b c : Nat) (h : 756≤q) (r : 157≤b) (u : 697≤c) : 1610≤q+b+c := by omega
theorem chapter (q b : Nat) (h : 1610≤q) (r : 882≤b ∨ 950≤b) : 2492≤q+b := by omega
theorem west (q b : Nat) (h : 1610≤q) (r : 950≤b) : 2560≤q+b := by omega
theorem result (t : Nat) (h : t<2887 → 2492≤t) : 2492 ≤ t ∧ 42364 ≤ t*17 := by omega
theorem openGap : 2887-2492=395 ∧ 2887*17=49079 ∧ 2560*17=43520 := by decide

#print axioms toShadow
#print axioms discharge
#print axioms noFalseErase
#print axioms split
#print axioms tier
#print axioms keepCredit
#print axioms keepTag
#print axioms joinPending
#print axioms joinPhase
#print axioms span
#print axioms gap
#print axioms late
#print axioms noRear
#print axioms pre
#print axioms liftMono
#print axioms feeArc
#print axioms blocks
#print axioms flatOver
#print axioms higher
#print axioms rising
#print axioms openTop
#print axioms wall
#print axioms aSixth
#print axioms waits
#print axioms route
#print axioms retreat
#print axioms first
#print axioms join3
#print axioms join6
#print axioms join9
#print axioms chapter
#print axioms west
#print axioms result
#print axioms openGap
end Gable
