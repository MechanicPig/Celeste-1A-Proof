import Init
set_option maxHeartbeats 10000000
set_option maxRecDepth 250000
namespace PassGraph
-- Within the first five direct visits the best possible calendar
-- before the claimed earliest action. Test each number of paid casts.
structure Offer where
  n : Nat
  delay : Nat
  slow : Nat
  required : Nat
  reload : Nat
  price : Nat
def test (o : Offer) : Bool :=
  let requests := (o.n - o.delay + 11) / 12
  let a := (List.range (requests+1)).all fun d =>
    let fast := min (10*d) (o.n+1-o.delay-2*d)
    let gain := if o.slow == 5000 then 5000*o.n else
      o.slow*(o.n-d-fast) + 4001*fast
    decide (gain < o.required)
  a && decide (o.price ≤ o.n+1-2+40+o.reload ∧ o.price ≤ 3*37)
def offers : List Offer := [⟨38,0,3000,138000,0,77⟩,⟨38,0,3000,138000,0,77⟩,⟨39,11,3170,135000,0,78⟩,⟨37,0,3170,135000,28,78⟩,⟨46,11,3000,162000,0,85⟩,⟨45,0,3000,162000,28,85⟩,⟨25,11,3335,89000,0,64⟩,⟨24,0,3335,89000,28,64⟩,⟨45,11,3335,162000,0,84⟩,⟨44,0,3335,162000,28,84⟩,⟨27,0,5000,137000,0,66⟩,⟨27,0,5000,137000,28,66⟩]
theorem calendars : offers.all test = true := by decide

-- The entries are (largest positive difference, operator fee).
def bounds : List (Nat × Nat) := [(0,0),(0,0),(37,37),(40,40),(65,65),(68,68),(26,28),(1,1),(0,0),(0,0),(37,37),(54,65),(0,0),(0,0),(0,0)]
theorem envelope : bounds.all (fun p => decide (p.1 ≤ p.2)) = true := by decide
inductive Route : Nat → Nat → Prop where
  | start {p g : Nat} : p ≤ g → Route p g
  | step {p g p' m c : Nat} : Route p g → (m,c) ∈ bounds →
      p' ≤ p+m → Route p' (g+c)
  | cheap {p g p' c : Nat} : Route p g → p' ≤ p → Route p' (g+c)
theorem potentials {p g : Nat} (run : Route p g) : p ≤ g := by
  induction run with
  | start h => exact h
  | @step a g b m c _ h _ ih =>
    have h1 := List.all_eq_true.mp envelope (m,c) h
    have h2 : m ≤ c := by simpa using h1
    omega
  | cheap _ _ _ => omega
theorem fiveColumns (prev next x : Int) (h : prev < x) (k : x ≤ next)
    (move : next ≤ prev+5) : x ≤ next ∧ next ≤ x+4 := by omega
theorem gallery (low high : Int) (h : -1058 ≤ low) (k : high ≤ -1144) :
    86 ≤ low - high := by omega

theorem join (before p paid turn after : Nat)
    (prefixCost : 77+78+85+64+84+66 ≤ before) (run : Route p paid)
    (fork : (537 ≤ p ∧ 136 ≤ turn) ∨ (539 ≤ p ∧ 74+99 ≤ turn))
    (upper : 54+min 98 111+13 ≤ after) :
    1292 ≤ before+paid+turn+after := by
  have h := potentials run
  rcases fork with l|l <;> omega
theorem scale : 1292 * 17 = 21964 ∧ 1292 < 2887 := by decide
end PassGraph
#print axioms PassGraph.calendars
#print axioms PassGraph.potentials
#print axioms PassGraph.join
