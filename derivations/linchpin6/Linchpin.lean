import Init
set_option maxHeartbeats 54000000
set_option maxRecDepth 16000
namespace Linchpin

/- Finite coaccessible slices. A projection bought against one calendar
   remains necessary under stricter deadlines for the same history. -/
theorem necessary (bad keep : Nat → Prop) (g : Nat)
    (lost : ∀ i, i < g → ¬keep i → bad (i+1))
    (merge : ∀ i, i < g → bad i → bad (i+1))
    (clean : ¬bad g) : ∀ i, i < g → keep i := by
  intro j fj
  apply Classical.byContradiction
  intro miss
  have h : ∀ i, j < i → i ≤ g → bad i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro a b
      by_cases e : i=j
      · rw [e]; exact lost j fj miss
      · exact merge i (by omega) (ih (by omega) (by omega))
  exact clean (h g fj (Nat.le_refl _))

theorem shorten (g u k : Nat) (h : k < g) (s : g ≤ u) (p : Nat → Prop)
    (earlier : ∀ i, i < u → p i) : p k := earlier k (by omega)

theorem reject (g b : Nat) (inScope : b ≤ g) (passed : Nat → Prop)
    (seed : passed b) (link : ∀ j, b ≤ j → j < g → passed j → passed (j+1))
    (final : ¬passed g) : False := by
  have path : ∀ t, b ≤ t → t ≤ g → passed t := by
    intro t
    induction t with
    | zero =>
      intro h _
      have e : b=0 := by omega
      exact e ▸ seed
    | succ t ih =>
      intro a c
      by_cases e : b=t+1
      · exact e ▸ seed
      · exact link t (by omega) (by omega) (ih (by omega) (by omega))
  exact final (path g inScope (Nat.le_refl _))

theorem lastStep (above : Nat → Prop) (n : Nat)
    (low : ¬above 0) (high : above n) :
    ∃ s, 0 < s ∧ s ≤ n ∧ ¬above (s-1) ∧ (∀ k, s ≤ k → k ≤ n → above k) := by
  induction n with
  | zero => exact False.elim (low high)
  | succ n ih =>
    by_cases h : above n
    · obtain ⟨s,a,b,c,d⟩ := ih h
      refine ⟨s,a,by omega,c,?_⟩
      intro k p q
      by_cases e : k=n+1
      · rw [e]; exact high
      · exact d k p (by omega)
    · refine ⟨n+1,by omega,by omega,h,?_⟩
      intro k p q
      have e : k=n+1 := by omega
      rw [e]; exact high

/- Terminal pure-vertical demand. Even allowing every possible issue date,
   no bounded prefix of a priced word for the shaft can suffice. -/
def lip (x : Nat) : Nat :=
  if 970500 ≤ x then max 971000 x
  else if 965500 ≤ x then max 966000 x
  else x
def vel (v i a : Nat) : Nat :=
  max 120 (max (v-14*i) (if a=1 then 160-14*(i-3) else 0))
def step (v i a : Nat) : Nat := (1000*vel v i a+59)/60 + 1
def pay (v i a j : Nat) : Nat :=
  if i=j then 0
  else if j < i ∧ i ≤ j+10 then max (step v i a) 4001
  else step v i a
def cost (h v a j : Nat) : Nat → Nat
  | 0 => h
  | t+1 => lip (cost h v a j t + pay v t a j)
theorem mono (x y : Nat) (le : x ≤ y) : lip x ≤ lip y := by
  unfold lip
  repeat' split
  all_goals omega
theorem closed (x : Nat) : x ≤ lip x := by
  unfold lip
  split
  · omega
  · split <;> omega
theorem fits (p : Nat → Nat) (h v a j n : Nat)
    (init : p 0 ≤ h)
    (iter : ∀ t, t < n → p (t+1) ≤ lip (p t + pay v t a j)) :
    p n ≤ cost h v a j n := by
  induction n with
  | zero => exact init
  | succ t ih =>
    have e := ih (fun i lt => iter i (by omega))
    exact Nat.le_trans (iter t (by omega)) (mono _ _ (Nat.add_le_add_right e _))
theorem append (h v a j k n : Nat) (le : k ≤ n) :
    cost h v a j k ≤ cost h v a j n := by
  induction n with
  | zero =>
    have z : k=0 := by omega
    rw [z]; exact Nat.le_refl _
  | succ n ih =>
    by_cases u : k=n+1
    · rw [u]; exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)) (closed _)
abbrev Band := Nat × Nat × Nat × Nat
def safe (b : Band) : Bool :=
  let (s,h,v,a) := b
  (List.range (108-s)).all fun j => decide (cost h v a j (108-s) < 1018500)
def bands : List Band :=
  [(79,939010,165,1),(80,940501,151,1),(80,939010,207,1),
   (81,940501,193,1),(86,940501,235,1),(79,939009,185,0),
   (80,940501,185,1),(82,936979,248,1),(83,941334,234,1)]
theorem calibration : bands.all safe = true := by decide +kernel
theorem noLiveRay (p : Nat → Nat) (s h v a j n : Nat) (member : (s,h,v,a) ∈ bands)
    (init : p 0 ≤ h) (iter : ∀ t, t < n → p (t+1) ≤ lip (p t + pay v t a j))
    (cast : j < n) (gain : 1018500 ≤ p n) : 109 ≤ s+n := by
  by_cases z : s+n ≤ 108
  · have e : safe (s,h,v,a) = true := List.all_eq_true.mp calibration _ member
    change ((List.range (108-s)).all fun l => decide (cost h v a l (108-s) < 1018500)) = true at e
    have q := of_decide_eq_true (List.all_eq_true.mp e j (List.mem_range.mpr (by omega)))
    have r := Nat.le_trans (fits p h v a j n init iter) (append h v a j n (108-s) (by omega))
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans gain r)) q)
  · omega

/- The higher the speed of the counted terminal reads, the earlier
   the *same* actor has to reserve that dash. A scalar independent
   minimum may be obtained at a different inlet. -/
theorem lateTurn (n t : Nat) (early : n ≤ 108) (r : 34 ≤ t) :
    n + 13 ≤ 87+t ∧ n ≤ 74+t := by omega
theorem springDays (k : Nat) (high : 936500 ≤ 903000+4001*k)
    (request : k=9 → 936500 ≤ 903000 + max (4001*(k-1)) (3085*k)) :
    10 ≤ k := by omega
theorem beforeEnd (n : Nat) (rise : n ≤ 10*4001+7*4835+1000) :
    936500+n < 1018500 := by omega
theorem lowBounce (k : Nat) (few : k ≤ 9) :
    899000+4001*k < 936500 ∧ 899000+2668+8*4001 < 936500 ∧
    899000+10*2668 < 936500 ∧ 29000 > 1000+2668*k := by omega
theorem coldAges (l d u k : Nat) (elbow : 70 ≤ l+d+k) (short : l+d+k = 70 → l+d+u ≤ 75)
    (atFloor : l+d+k+9 ≤ 79) :
    l+d+u ≤ 75 := by
  apply short; omega
theorem envelopeFirst (k : Nat) (t : 0 < k) (start : k ≤ 9) :
    899000+4001*k < 936500 ∧ 899000+4001*k < 935500 := by omega
theorem shaftAge (d s : Nat) (notEarly : d+9 < s) (arm : 70 ≤ d) :
    79 ≤ s ∧ (s=79 → d=70) := by omega
theorem noFreeMove (t r : Nat) (pay : t+r+2 ≥ 120+31) : t+r ≥ 149 := by omega
theorem otherReturns (n : Nat) (h : 37*4+3 ≤ n+2 ∨ 37*5 ≤ n+2 ∨ 155 ≤ n) :
    149 ≤ n := by omega
theorem westbound (n : Nat) (time : n ≤ 13) :
    (1292+16+7*n)*12000+179*(2*327*n+41*n*(n+1)) < 1644*12000 := by
  have a : n+1 ≤ 14 := by omega
  have b := Nat.mul_le_mul time a
  have c : 41*n*(n+1) ≤ 41*(13*14) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ b
  omega
theorem farTurn (n a b : Nat) (age : a ≥ 38) (more : b ≥ 14)
    (charge : a + b + 3*40 ≤ n+2) : 170 ≤ n := by omega
theorem costOther (n : Nat)
    (r : 104+26+40 ≤ n ∨ 25+26+79+40 ≤ n ∨
         104+40+26 ≤ n ∨ 3*37+61 ≤ n+2 ∨ 4*37+38 ≤ n+2 ∨ 37*5 ≤ n+2) :
    170 ≤ n := by omega
theorem inlet (w : Bool) (p q : Nat)
    (five : (if w then 145 else 149) ≤ p)
    (body : (if w then 124 else 120)+40 ≤ q ∨ 170 ≤ q) :
    309 ≤ p+q ∧ 160 ≤ q := by
  cases w <;> simp_all <;> omega
theorem avoidSeparating :
    min (145+164) (149+160) = (min 145 149 + min 164 160)+4 := by decide
theorem examples : 825+164=989 ∧ 989+203=1192 ∧ 993+166=1159 ∧
    818+175=825+168 ∧ 2920=2887+33 := by decide

/- External lower bounds on the preceding and subsequent *same*
   history. The first 6 is not assumed to be the first cheap 6. -/
theorem link (f p q m n : Nat) (first : 627 ≤ f) (price : 309 ≤ p+q)
    (tail : 722 ≤ m) (paid : f+p+q+m ≤ n) : 1658 ≤ n := by omega
theorem chapter (f p q m j n : Nat) (first : 627 ≤ f) (cost : 309 ≤ p+q)
    (tail : 722 ≤ m) (east : 917 ≤ j) (bill : f+p+q+m+j ≤ n) :
    2575 ≤ n ∧ 43775 ≤ 17*n := by omega
theorem otherChapter (a b d : Nat)
    (early : 1658 ≤ a) (visit : 962 ≤ b) (known : a+b ≤ d) :
    2620 ≤ d ∧ 44540 ≤ 17*d := by omega
theorem residual : 2887-2575=312 ∧ 2575 < 2887 := by decide

#print axioms necessary
#print axioms shorten
#print axioms reject
#print axioms lastStep
#print axioms mono
#print axioms closed
#print axioms fits
#print axioms append
#print axioms calibration
#print axioms noLiveRay
#print axioms lateTurn
#print axioms springDays
#print axioms beforeEnd
#print axioms lowBounce
#print axioms coldAges
#print axioms envelopeFirst
#print axioms shaftAge
#print axioms noFreeMove
#print axioms otherReturns
#print axioms westbound
#print axioms farTurn
#print axioms costOther
#print axioms inlet
#print axioms avoidSeparating
#print axioms examples
#print axioms link
#print axioms chapter
#print axioms otherChapter
#print axioms residual
end Linchpin
