import Init
set_option maxHeartbeats 2300000
namespace Truss

/- The objects X can be concrete states with an arbitrary free suffix
   language. The classifier need not preserve the value of that
   language, only the safety of *one lower bound*. -/
theorem menu {X A : Type} (ordinary : X → Nat → Prop) (fee : A → Nat)
    (adm : X → A → Prop) (target : Nat)
    (priced : ∀ s a c, adm s a → ordinary s c → fee a ≤ c)
    (s : X) (c k : Nat) (fin : ordinary s c)
    (cover : ∃ a, adm s a ∧ target ≤ k + fee a) : target ≤ k+c := by
  obtain ⟨a,r,h⟩ := cover
  exact Nat.le_trans h (Nat.add_le_add_left (priced s a c r fin) k)
theorem replaceCover {X : Type} (i j : X → Prop) (f : X → Nat → Prop)
    (a b : Nat) (k : ∀ x, j x → i x) (p : ∀ x t, i x → f x t → a ≤ t)
    (q : b ≤ a) : ∀ x t, j x → f x t → b ≤ t := by
  intro x t z r
  exact Nat.le_trans q (p x t (k x z) r)
theorem useSameBudget (u v x y : Nat) (h : u≤x) (j : v≤y)
    (n : Nat) (t : n≤u+v) : n≤x+y := by omega
theorem removeTie (u v x : Nat) (h : u ≤ v) : u+x ≤ v+x := by omega
theorem finiteProjection {X Y : Type} (m : X → Y) (can : X → Nat → Prop)
    (price : Y → Nat) (sound : ∀ x n, can x n → price (m x) ≤ n)
    (x y : X) (same : m x = m y) (n : Nat) (ok : can x n) : price (m y) ≤ n := by
  rw [←same]
  exact sound x n ok

-- Sticky red, including all source vertices and mixed descendants.
inductive Path {X : Type} (edge : X → X → Prop) (sink : X → Prop) : X → List X → Prop
  | endHere (x : X) (q : sink x) : Path edge sink x [x]
  | thenStep (x y : X) (t : List X) (h : edge x y) (p : Path edge sink y t) :
      Path edge sink x (x :: t)
theorem exclusion {X : Type} (edge : X → X → Prop) (sink hit : X → Prop)
    (spread : ∀ x y, edge x y → hit x → hit y)
    (reject : ∀ x, hit x → ¬ sink x)
    {x t} (path : Path edge sink x t) : ¬hit x := by
  induction path with
  | endHere x q => exact fun r => reject x r q
  | thenStep x y _ h _ ih => exact fun r => ih (spread x y h r)
theorem filterSafe {X : Type} (edge : X → X → Prop) (sink hit keep : X → Prop)
    (spread : ∀ x y, edge x y → hit x → hit y)
    (reject : ∀ x, hit x → ¬ sink x)
    (mark : ∀ x, ¬keep x → hit x)
    {x t} (p : Path edge sink x t) : ∀ z ∈ t, keep z := by
  have step : ∀ y s, Path edge sink y s → keep y := by
    intro y s q
    exact Classical.byContradiction (fun lose =>
      exclusion edge sink hit spread reject q (mark y lose))
  induction p with
  | endHere a q => simpa using step a _ (.endHere a q)
  | thenStep a b t h q ih =>
    intro z href
    rcases List.mem_cons.mp href with rfl|hs
    · exact step _ _ (.thenStep _ _ _ h q)
    · exact ih _ hs

-- Last low crossing and upward crown
theorem coverD (g : Nat) (a : g≤2731000+16*4001 ∨ g≤2737000+15*4001 ∨
    g≤2744000+52690) : g < 2798000 := by omega
theorem deadlineD (d l a : Nat) (h : l+a ≤ 122) (k : d+16 ≤ l+a) : d≤106 := by omega
theorem lateFoot (g t : Nat) (left : 103≤t) (right : t≤106) (b : g≤2730+14*(107-t)) :
    g+11+6≤2803 := by omega
theorem wing (p u : Nat) (a : p≤106) (b : 69≤u) : p ≤ u+37 := by omega
theorem xGap (t : Nat) (b : t≤311) : 3820+t+8<4144 ∧ 3088+t+8≤3412 := by omega
theorem oldOrder (t u y : Nat) (a : t≤u) (b : 2≤y)
    (c : u+y≤122) : t+y≤122 ∧ t≤120 := by omega
theorem lastPoint (p a : Nat) (h : 103 ≤ p) (t : p+a≤122) : a≤19 := by omega
theorem heldTicket (x y : Nat) (p : 108≤x) (a : x+y≤122) : y≤14 := by omega
theorem plateau (v u : Nat) (c : u≤750*6) (d : v≤u) : v≤4500 := by omega
theorem expired (n : Nat) (h : n≥27) : n>7+16+3 := by omega
def allowance (p : Nat) : Nat := 3000*min 26 p+2001*(p-26)
theorem charged (p : Nat) (h : 2911000 ≤ 2801001+allowance p) : 42≤p := by
  unfold allowance at h
  omega
theorem ordinary (p : Nat) (h : 2911000≤2801001+3000*p+1001*min 10 p) : 34≤p := by omega
theorem north (a t : Nat) (e : 1≤a) (m : a≤10)
    (h : 2911000≤2801002+allowance t+4001*a) :
    (a≤5 → 38≤t+a+1) ∧ (a≤7 → 36≤t+a+1) ∧ 35≤t+a+1 := by
  unfold allowance at h
  omega
theorem stage (t n : Nat)
    (h : (34≤t ∧ 38≤n) ∨ (42≤t ∧ 33≤n) ∨ (38≤t ∧ 34≤n) ∨
      (36≤t ∧ 36≤n) ∨ (35≤t ∧ 37≤n)) : 72≤t+n := by omega
theorem drop (n : Nat) (h : n≤9) :
    (49*n+16*45)*4473933 + 268435456 < 22*268435456 := by omega
theorem comeBack (p t : Nat) (h : 44≤p) (k : p+8≤t) : 49<t := by omega
theorem earlyClimb (p t : Nat) (a : 39≤p) (b : t≤49) (c : p<t) : t-p-1≤9 := by omega
theorem lateCar (r t : Nat) (a : r≤85) (b : t+21≤r) : t≤64 := by omega
theorem shift (l a k r : Nat)
    (p : 115 ≤ l+k) (act : 123 ≤ l+a) (ord : k ≤ a) (short : l+r≤185) :
    let w := max k (124-l)
    k≤w ∧ w≤k+9 ∧ w≤a+1 ∧ r≤w+61 := by omega
theorem repay (t a p w : Nat) (z : w≤a+1) (e : a+7+p≤t) (b : 3≤p) :
    9+w≤t ∧ p+6+w≤t := by omega
theorem tower (r w k t : Nat) (z : w≤k+9) (h : r≤w+61)
    (a : t+21≤r) : t≤w+40 ∧ t≤k+49 := by omega
theorem combined (l r k : Nat) (h : 115≤l+k) (v : k+72≤r) : 187≤l+r := by omega
theorem offset (l r w : Nat) (h : 124≤l+w) (v : w+62≤r) : 186≤l+r := by omega
theorem lower (l r : Nat) (high : 100≤l) (z : r≥86 ∨ 186≤l+r ∨ 26+64≤r) :
    266≤l+r+80 := by omega
theorem loop (n : Nat) (h : 160+3+40+64≤n ∨ 160+100+7≤n ∨ 277≤n) :
    266≤n := by omega
theorem pricing (v : Nat) (h : v≥266) :
    872≤390+169+v+47 ∧ 940≤458+169+v+47 := by omega
theorem direct (t : Nat) (h : 872≤t ∨ 939≤t ∨ 1044≤t ∨ 1057≤t ∨
    1050≤t ∨ 1229≤t ∨ 1032≤t) : 2431≤1559+t := by omega
theorem firstWest (t : Nat) (h : 940≤t ∨ 1007≤t ∨ 1112≤t ∨ 993≤t ∨
    986≤t ∨ 1165≤t ∨ 968≤t) : 2499≤1559+t := by omega
theorem result (t : Nat) (h : 2431≤t ∨ 2499≤t) : 41327≤t*17 := by omega
theorem gap : 2887-2431=456 ∧ 2499*17=42483 ∧ 2887*17=49079 := by decide

#print axioms menu
#print axioms replaceCover
#print axioms useSameBudget
#print axioms removeTie
#print axioms finiteProjection
#print axioms exclusion
#print axioms filterSafe
#print axioms coverD
#print axioms deadlineD
#print axioms lateFoot
#print axioms wing
#print axioms xGap
#print axioms oldOrder
#print axioms lastPoint
#print axioms heldTicket
#print axioms plateau
#print axioms expired
#print axioms charged
#print axioms ordinary
#print axioms north
#print axioms stage
#print axioms drop
#print axioms comeBack
#print axioms earlyClimb
#print axioms lateCar
#print axioms shift
#print axioms repay
#print axioms tower
#print axioms combined
#print axioms offset
#print axioms lower
#print axioms loop
#print axioms pricing
#print axioms direct
#print axioms firstWest
#print axioms result
#print axioms gap
end Truss
