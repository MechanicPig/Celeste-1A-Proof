import Init

/- Independent check of the shorter horizontal domain argument.
   No assumption of an exact game-state quotient. The date calendars,
   the physical cuts and the conversion from gameplay remain premises. -/
namespace Shadow
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def A (d : Nat) : Prop :=
  d ≤ 43 ∨ (69 ≤ d ∧ d ≤ 119) ∨ (129 ≤ d ∧ d ≤ 163) ∨ (169 ≤ d ∧ d ≤ 180)
def B (d : Nat) : Prop :=
  d ≤ 43 ∨ (84 ≤ d ∧ d ≤ 106) ∨ (145 ≤ d ∧ d ≤ 155) ∨ (165 ≤ d ∧ d ≤ 175)
def C (d : Nat) : Prop := d ≤ 43 ∨ (88 ≤ d ∧ d ≤ 182)
instance (d : Nat) : Decidable (A d) := by unfold A; infer_instance
instance (d : Nat) : Decidable (B d) := by unfold B; infer_instance
instance (d : Nat) : Decidable (C d) := by unfold C; infer_instance

def a15 : List Nat := [15, 16, 17, 18, 19, 20, 21, 22, 9, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 6, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 24, 25, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 21, 22, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 18, 19, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 16, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 10, 11, 12, 12, 12, 12, 12, 12, 12, 6, 6, 6, 7, 8, 9, 9, 9, 9, 9, 9, 9, 3, 3, 3, 4, 5, 6, 6, 6, 6, 6, 6, 6, 0, 0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
def b15 : List Nat := [12, 12, 12, 12, 12, 12, 12, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 5, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def a16 : List Nat := [27, 28, 29, 30, 31, 32, 33, 34, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 16, 16, 16, 16, 16, 8, 8, 9, 10, 11, 12, 12, 12, 12, 12, 12, 12, 4, 4, 5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 0, 0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
def b16 : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 4, 4, 4, 4, 5, 6, 7, 8, 8, 8, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def c16 : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def atDay (p : List Nat) (d : Nat) : Nat := p.getD d 0
def turn (d z : Nat) := (d+z)%219

def Valid (f : Nat → Prop) (p : List Nat) (rate cap : Nat) : Prop :=
  ∀ d, d < 219 →
    atDay p d ≤ cap ∧
    atDay p (turn d 1) ≤ atDay p d + 1 ∧
    (f d → rate + atDay p (turn d 12) ≤ atDay p d + 12)

def test (f : Nat → Prop) [DecidablePred f] (p : List Nat) (rate cap : Nat) : Bool :=
  (List.range 219).all fun d =>
    decide (atDay p d ≤ cap ∧
            atDay p (turn d 1) ≤ atDay p d + 1 ∧
            (f d → rate + atDay p (turn d 12) ≤ atDay p d + 12))

theorem readPhase (f : Nat → Prop) [DecidablePred f] (p : List Nat) (rate cap : Nat)
    (h : test f p rate cap = true) : Valid f p rate cap := by
  intro d hd
  exact of_decide_eq_true (List.all_eq_true.mp h d (List.mem_range.mpr hd))

theorem phaseA15 : Valid A a15 15 25 := readPhase A a15 15 25 (by decide +kernel)
theorem phaseB15 : Valid B b15 15 12 := readPhase B b15 15 12 (by decide +kernel)
theorem phaseA16 : Valid A a16 16 34 := readPhase A a16 16 34 (by decide +kernel)
theorem phaseB16 : Valid B b16 16 16 := readPhase B b16 16 16 (by decide +kernel)
theorem phaseC16 : Valid C c16 16 32 := readPhase C c16 16 32 (by decide +kernel)

/- d: arbitrary first phase; n includes 12 reads from the last request.
   Empty visits keep their carry. Extra waits between cycles may be
   dropped before embedding the interior word. -/
inductive Meter (f : Nat → Prop) : Nat → Nat → Nat → Prop where
  | done (d : Nat) : Meter f d 0 0
  | wait {d n j : Nat} (tail : Meter f (turn d 1) n j) : Meter f d (n+1) j
  | buy {d n j : Nat} (allowed : f d) (tail : Meter f (turn d 12) n j) :
      Meter f d (n+12) (j+1)

theorem amortize {f : Nat → Prop} {p : List Nat} {r cap d n j : Nat}
    (check : Valid f p r cap) (path : Meter f d n j) (hd : d < 219) :
    r*j ≤ n + atDay p d := by
  induction path with
  | done => simp
  | @wait d n j tail ih =>
    have x := ih (Nat.mod_lt _ (by decide : 0 < 219))
    have t := (check d hd).2.1
    omega
  | @buy d n j ok tail ih =>
    have x := ih (Nat.mod_lt _ (by decide : 0 < 219))
    have t := (check d hd).2.2 ok
    rw [Nat.mul_succ]
    omega

def Visit (f : Nat → Prop) (n j c s : Nat) : Prop :=
  ∃ d u a b, d < 219 ∧ Meter f d u a ∧ b ≤ 4 ∧ j = a+b ∧ c+u+12*b ≤ n+s

theorem payment {f : Nat → Prop} {p : List Nat} {r cap n j c s : Nat}
    (check : Valid f p r cap) (price : r = 15 ∨ r = 16)
    (v : Visit f n j c s) : r*j+c ≤ n+s+(cap + 4*(r-12)) := by
  obtain ⟨d,u,a,b,h,t,q,split,paid⟩ := v
  have z := amortize check t h
  have m := (check d h).1
  rcases price with e|e <;> subst r <;> omega

theorem phaseCosts (n j c s : Nat) :
    (Visit A n j c s → 15*j+c ≤ n+s+37 ∧ 16*j+c ≤ n+s+50) ∧
    (Visit B n j c s → 15*j+c ≤ n+s+24 ∧ 16*j+c ≤ n+s+32) ∧
    (Visit C n j c s → 16*j+c ≤ n+s+48) := by
  constructor
  · intro v
    exact ⟨payment phaseA15 (Or.inl rfl) v, payment phaseA16 (Or.inr rfl) v⟩
  constructor
  · intro v
    exact ⟨payment phaseB15 (Or.inl rfl) v, payment phaseB16 (Or.inr rfl) v⟩
  · intro v
    exact payment phaseC16 (Or.inr rfl) v

theorem static (n j c s : Nat) (pay : 12*j+c ≤ n+s) :
    (j ≤ 5 → 15*j+c ≤ n+s+15 ∧ 16*j+c ≤ n+s+20) ∧
    (j ≤ 16 → 15*j+c ≤ n+s+48) := by omega

/- Telescoping charges. n is activity, j is request count, c and s the
   input and output cooldown, b the sum of subsidies. -/
inductive Invoice (r : Nat) : Nat → Nat → Nat → Nat → Nat → Prop where
  | stop (c : Nat) : Invoice r 0 0 c c 0
  | step {n j c s b x k u a : Nat} (fee : r*j+c ≤ n+s+b)
         (later : Invoice r x k s u a) : Invoice r (n+x) (j+k) c u (b+a)

theorem balance {r n j c s b : Nat} (walk : Invoice r n j c s b) :
    r*j+c ≤ n+s+b := by
  induction walk with
  | stop => simp
  | step fee _ ih =>
    rw [Nat.mul_add]
    omega

theorem surge {n j s b a h : Nat} (walk : Invoice 16 n j 0 s b)
    (enough : 66 ≤ j) (adj : a ≤ h+1) (bound : s ≤ 11) (mass : b ≤ 50*a+32*h)
    (span : 65*12+1 ≤ n) : 1031 ≤ n+40*(a+h) := by
  have pay := balance walk
  by_cases num : a+h ≤ 6 <;> omega

/- Sorted order 1,2,3,3b,4,5,5a,5z,6,6a,6z,6zb,7zb.
   Keep the relaxed 6 -> 5a, including its earlier hot start. -/
def lead : List Nat := [230, 230, 230, 230, 230, 230, 193, 230, 223, 230, 230, 230, 230]
def credit : List Nat := [15, 15, 15, 15, 15, 37, 24, 15, 15, 15, 15, 48, 15]
def stopCost : List Nat := [299, 262, 225, 151, 188, 114, 151, 151, 77, 40, 114, 114, 151]
def price : List Nat := [157, 135, 113, 69, 91, 47, 60, 69, 47, 25, 58, 36, 58]
def edges : List (Nat × Nat × Nat) := [(0, 1, 37), (1, 0, 37), (1, 2, 37), (2, 1, 37), (2, 4, 37), (3, 4, 37), (3, 5, 37), (4, 2, 37), (4, 3, 37), (5, 3, 37), (5, 4, 37), (5, 6, 37), (5, 7, 37), (5, 8, 37), (6, 5, 37), (7, 2, 37), (7, 3, 37), (7, 4, 37), (7, 5, 37), (8, 5, 37), (8, 6, 37), (8, 9, 37), (8, 10, 37), (8, 11, 37), (9, 6, 37), (9, 8, 37), (10, 3, 37), (10, 4, 37), (10, 5, 37), (10, 7, 37), (10, 8, 37), (10, 11, 37), (10, 12, 37), (11, 2, 37), (11, 3, 37), (11, 4, 37), (11, 7, 37), (11, 8, 37), (11, 10, 37), (11, 12, 37), (12, 2, 37), (12, 3, 37), (12, 4, 37), (12, 5, 37), (12, 7, 37), (12, 10, 37), (12, 11, 37)]

theorem ghost : (8,6,37) ∈ edges ∧ lead.getD 6 0 = 193 := by decide

theorem roomTable :
    ((List.range 13).all fun i =>
      decide (253 ≤ lead.getD i 0 + price.getD i 0 ∧
              price.getD i 0 + credit.getD i 0 ≤ stopCost.getD i 0)) = true :=
  by decide +kernel

theorem roomEdge :
    (edges.all fun e =>
      decide (price.getD e.1 0 + credit.getD e.1 0 ≤
              e.2.2 + price.getD e.2.1 0)) = true := by decide +kernel

inductive Ticket : Nat → Nat → Nat → Nat → Nat → Prop where
  | motorA {n j c s : Nat} (v : Visit A n j c s) : Ticket 37 n j c s
  | motorB {n j c s : Nat} (v : Visit B n j c s) : Ticket 24 n j c s
  | ordinary {n j c s : Nat} (p : 12*j+c ≤ n+s) (q : j ≤ 5) : Ticket 15 n j c s
  | script {n j c s : Nat} (p : 12*j+c ≤ n+s) (q : j ≤ 16) : Ticket 48 n j c s

theorem useTicket {b n j c s : Nat} (t : Ticket b n j c s) : 15*j+c ≤ n+s+b := by
  cases t with
  | motorA v => exact ((phaseCosts _ _ _ _).1 v).1
  | motorB v => exact ((phaseCosts _ _ _ _).2.1 v).1
  | ordinary p q => exact ((static _ _ _ _ p).1 q).1
  | script p q => exact (static _ _ _ _ p).2 q

inductive Path : Nat → Nat → Nat → Nat → Nat → Prop where
  | last {i n j c s : Nat} (hi : i < 13)
      (t : Ticket (credit.getD i 0) n j c s) : Path i (n + stopCost.getD i 0) j c s
  | next {i v d n j c s x k u : Nat} (arc : (i,v,d) ∈ edges)
      (t : Ticket (credit.getD i 0) n j c s) (tail : Path v x k s u) :
      Path i (n+d+x) (j+k) c u

theorem pathCost {i n j c s : Nat} (tr : Path i n j c s) :
    15*j + c + price.getD i 0 ≤ n+s := by
  induction tr with
  | @last i n j c s hi t =>
    have z := (of_decide_eq_true (List.all_eq_true.mp roomTable i (List.mem_range.mpr hi))).2
    have unit := useTicket t
    omega
  | @next i v d n j c s x k u arc t _ ih =>
    have z : price.getD i 0 + credit.getD i 0 ≤ d + price.getD v 0 :=
      of_decide_eq_true (List.all_eq_true.mp roomEdge (i,v,d) arc)
    have unit := useTicket t
    omega

theorem six {i n j s : Nat} (tr : Path i n j 0 s) (hi : i < 13)
    (enough : 68 ≤ j) (bound : s ≤ 11) : 1262 ≤ lead.getD i 0 + n := by
  have z := (of_decide_eq_true (List.all_eq_true.mp roomTable i (List.mem_range.mpr hi))).1
  have p := pathCost tr
  omega

theorem oneCar {n j s b : Nat} (walk : Invoice 16 n j 0 s b)
    (enough : 68 ≤ j) (bound : s ≤ 11) (mass : b ≤ 48+4*20) :
    1093 ≤ n+144 := by
  have p := balance walk
  omega

theorem horizon (k z r d n : Nat) (before : 946 ≤ k) (advance : k+23 ≤ z)
    (bill : z + r + d + n + 491 ≤ 2886+5)
    (cases : (200 ≤ r ∧ 223 ≤ d) ∨ (40+5*37 ≤ r ∧ 200 ≤ d)) : n ≤ 1008 :=
  by omega

theorem margins :
    (2886-627-513-491-40-195=1020) ∧ (1020 < 1031) ∧
    (2886-780-359-491=1256) ∧ (1256 < 1262) ∧
    (2886+5-969-120-223-491=1088) ∧ (1088 < 1093) := by decide

/- Even completely unconstrained warmth after the first six blocks
   is safe here. A block of twelve contains at most one NEW request;
   if present, upper-bound it at the last read. -/
def step (a x : Nat) := (100001*x+99999)/100000 + a
def mult (x : Nat) := (1201*x+999)/1000

def days (a x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => step a (days a x i)

theorem stepOrder (a : Nat) {x y : Nat} (h : x ≤ y) : step a x ≤ step a y := by
  unfold step
  omega
theorem multOrder {x y : Nat} (h : x ≤ y) : mult x ≤ mult y := by
  unfold mult
  omega
theorem commute {a : Nat} (h : 52 ≤ a) (x : Nat) :
    step a (mult x) ≤ mult (step a x) := by
  unfold step mult
  omega

theorem daysOrder {a x y : Nat} (h : x ≤ y) (n : Nat) : days a x n ≤ days a y n := by
  induction n with
  | zero => exact h
  | succ _ ih => exact stepOrder a ih

theorem last {a : Nat} (h : 52 ≤ a) (x j k : Nat) :
    days a (mult (days a x j)) k ≤ mult (days a x (j+k)) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (stepOrder a ih) (commute h _)

inductive Block (a x : Nat) : Nat → Prop where
  | no {y : Nat} (bound : y ≤ days a x 12) : Block a x y
  | one {y j k : Nat} (count : j+k=12) (bound : y ≤ days a (mult (days a x j)) k) :
      Block a x y

theorem blockUpper {a x y : Nat} (h : 52 ≤ a) (b : Block a x y) :
    y ≤ mult (days a x 12) := by
  cases b with
  | no bound => unfold mult; omega
  | @one j k count bound =>
    have enough := last h x j k
    rw [count] at enough
    exact Nat.le_trans bound enough

def ceiling (a x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => mult (days a (ceiling a x i) 12)

inductive Run (a x : Nat) : Nat → Nat → Prop where
  | seed {s : Nat} (h : s ≤ x) : Run a x 0 s
  | next {n y z : Nat} (r : Run a x n y) (b : Block a y z) : Run a x (n+1) z

theorem paid {a x n y : Nat} (h : 52 ≤ a) (r : Run a x n y) :
    y ≤ ceiling a x n := by
  induction r with
  | seed smaller => exact smaller
  | next _ b ih =>
    exact Nat.le_trans (blockUpper h b) (multOrder (daysOrder ih 12))

theorem ceilingOrder {a x y : Nat} (h : x ≤ y) (n : Nat) :
    ceiling a x n ≤ ceiling a y n := by
  induction n with
  | zero => exact h
  | succ _ ih => exact multOrder (daysOrder ih 12)

theorem amount : ceiling 360 (ceiling 52 14000 6) 78 = 121931535777 := by decide +kernel

theorem primary {x y : Nat} (cold : Run 52 14000 6 x) (hot : Run 360 x 78 y) :
    4473933*y + 256*268435456 < 2147483647*268435456 := by
  have credit := paid (by decide) cold
  have terminal := Nat.le_trans (paid (by decide) hot) (ceilingOrder credit 78)
  rw [amount] at terminal
  omega

/- Direction-free end-room reserve. Every read before F4 is bounded
   either by a 3-pixel rise, or by 4 from the board and below. -/
def height : Nat → Nat
  | 0 => 3033
  | n+1 => max (min 3048 (height n) + 4) (height n+3)

inductive Ascent : Nat → Nat → Prop where
  | ready {g : Nat} (bound : g ≤ 3033) : Ascent 0 g
  | read {g t y : Nat} (old : Ascent t g) (delta : y ≤ g+3 ∨ (g ≤ 3048 ∧ y ≤ g+4)) :
      Ascent (t+1) y

theorem rise {t g : Nat} (a : Ascent t g) : g ≤ height t := by
  induction a with
  | ready bound => exact bound
  | read _ delta ih =>
    rw [height]
    omega

theorem noCrest {g x : Nat} (a : Ascent 12 g)
    (late : x ≤ g+5 ∨ (g ≤ 3048 ∧ x ≤ g+6)) : x < 3080 := by
  have cap : height 12 = 3073 := by decide +kernel
  have stop := rise a
  omega

#print axioms readPhase
#print axioms phaseA15
#print axioms phaseB15
#print axioms phaseA16
#print axioms phaseB16
#print axioms phaseC16
#print axioms amortize
#print axioms payment
#print axioms phaseCosts
#print axioms static
#print axioms balance
#print axioms surge
#print axioms ghost
#print axioms roomTable
#print axioms roomEdge
#print axioms useTicket
#print axioms pathCost
#print axioms six
#print axioms oneCar
#print axioms horizon
#print axioms margins
#print axioms stepOrder
#print axioms multOrder
#print axioms commute
#print axioms daysOrder
#print axioms last
#print axioms blockUpper
#print axioms paid
#print axioms ceilingOrder
#print axioms amount
#print axioms primary
#print axioms rise
#print axioms noCrest
end Shadow
