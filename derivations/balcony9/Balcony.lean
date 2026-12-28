import Init
set_option maxHeartbeats 2000000
namespace Balcony

/- Sufficient inequality on an abstract cut. Coverage and terminal
   acceptance are hypotheses: these lemmas are not a C# semantics. -/
theorem handover {X : Type} (eligible : X → Nat → Prop)
    (endings : X → Nat → Prop) (T : Nat)
    (covers : ∀ x t, eligible x t → ∃ d, d ≤ t ∧ ∀ n, endings x n → T ≤ d+n)
    (x : X) (t n : Nat) (p : eligible x t) (f : endings x n) : T ≤ t+n := by
  obtain ⟨d,b,c⟩ := covers x t p
  exact Nat.le_trans (c n f) (Nat.add_le_add_right b n)
theorem sameCompleteState {X : Type} (suffixes : X → Nat → Prop) (x y : X)
    {a b t : Nat} (c : a ≤ b) (e : x=y) (p : suffixes y t) :
    ∃ u, suffixes x u ∧ a+u ≤ b+t := by
  subst y
  exact ⟨t,p,Nat.add_le_add_right c t⟩
theorem distinguish {X V U : Type} (obs : X → V) (run : X → U → Prop)
    (x y : X) (w : U) (eq : obs x=obs y) (hit : run x w) (miss : ¬run y w) :
    ¬ (∀ a b, obs a=obs b → ∀ s, run a s → run b s) := by
  intro H
  exact miss (H x y eq w hit)

-- Every accepting continuation may use its own witness. One sticky bit
-- is enough to challenge a support on all the vertices of each such path.
inductive Trail {X : Type} (edge : X → X → Prop) (finish : X → Prop) : X → List X → Prop
  | done (a : X) (h : finish a) : Trail edge finish a [a]
  | step (a b : X) (v : List X) (e : edge a b) (h : Trail edge finish b v) :
    Trail edge finish a (a :: v)
theorem quarantine {X : Type} (edge : X → X → Prop) (finish hot : X → Prop)
    (spread : ∀ a b, edge a b → hot a → hot b)
    (clean : ∀ a, hot a → ¬finish a)
    {a v} (ok : Trail edge finish a v) : ¬hot a := by
  induction ok with
  | done x h => exact fun b => clean x b h
  | step x y _ e _ ih => exact fun b => ih (spread x y e b)
theorem audit {X : Type} (edge : X → X → Prop) (finish hot keep : X → Prop)
    (infect : ∀ a, ¬keep a → hot a) (spread : ∀ a b, edge a b → hot a → hot b)
    (clean : ∀ a, hot a → ¬finish a)
    {a v} (ok : Trail edge finish a v) : ∀ x ∈ v, keep x := by
  have root : ∀ c t, Trail edge finish c t → keep c := by
    intro c t h
    exact Classical.byContradiction (fun lost => quarantine edge finish hot spread clean h (infect c lost))
  induction ok with
  | done x h =>
    simpa using root x _ (.done x h)
  | step x y t e h ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact root _ _ (.step _ _ _ e h)
    · exact ih b hb

theorem joins (p q x : Nat) (h : x ≤ p ∨ x ≤ q) : x ≤ max p q := by omega
theorem clockClass (t r n l : Nat) (h : l ≤ r) (d : l+n≤t) (z : r+n≤t) :
    t-(l+n) ≥ t-(r+n) ∧ l+n ≤ t := by omega
theorem grouped (r k first T : Nat) (a : first ≤ r)
    (early : r=first → T < first+k)
    (late : first < r → T ≤ first+k) : T < r+k := by
  by_cases c : first=r
  · have := early c.symm; omega
  · have := late (by omega); omega
theorem lipRise (start finish : Int) (last : start ≤ 2018)
    (paid : finish ≤ max start 2016 + 5)
    (escaped : 2019 ≤ finish) : 2019 ≤ finish ∧ finish ≤ 2023 := by omega
theorem shortCase (t k : Nat) (a : 43 ≤ k) (b : t≤71) : t-k≤28 := by omega
theorem broadCase (t k : Nat) (a : 43 ≤ k) (b : t≤74) : t-k≤31 := by omega
theorem resetCase (t k : Nat) (a : 43 ≤ k) (b : t≤76) : t-k≤33 := by omega
theorem expired (tick : Nat) (h : 12 ≤ tick) : 10 < tick := by omega
theorem noSprint (start dx : Nat) (a : start ≤ 220) (b : dx ≤ 11) :
    start + dx < 333 := by omega
theorem hotCeil (v : Nat) (h : v ≤ 10999) : (v+3)*1201 < 2297*6000 := by omega
theorem stair (t n : Nat) (x : 69 ≤ t)
    (a : t ≤ 71 → 42 ≤ n) (b : t ≤ 74 → 39 ≤ n) (c : 36 ≤ n) :
    111 ≤ t+n := by omega
theorem lateExposure (r : Nat) (h : 19 ≤ r) : 29 ≤ r+10 ∧ 30 ≤ r+11 := by omega
theorem finalTwelve (p : Nat) (h : 29 ≤ p) : 41-p ≤ 12 := by omega
theorem blindPocket (g : Nat) (hm : 2135 ≤ min (g+1) 2126) : False := by omega
theorem above (g : Nat) (hm : 2135 ≤ g+1) : 2120+13 < g := by omega
theorem chip (r : Nat) (h : 22 ≤ r) : 34 ≤ r+12 := by omega
theorem aboveChip (g : Nat) (h : 2147 ≤ g+1) : 2136+9 < g := by omega
theorem resetBand (t s : Nat) (h : t ≥ 69)
    (late : 77 ≤ t → 8 ≤ s)
    (early : t ≤ 76 → 18 ≤ s ∨ 3+14 ≤ s) : 111 ≤ t+26+s := by omega
theorem resetFirst (t : Nat) (h : t ≥ 51) :
    111 ≤ 26+t+36-2 ∧ 111 ≤ 52+t+8 := by omega
theorem fourCold (d : Nat) (h : 12 ≤ d) : 191 ≤ 181+d-2 := by omega
theorem fourOther (t : Nat) (h : 69 ≤ t) : 218 ≤ 40+t-2+3*37 := by omega
theorem six (n : Nat) (h : 6 ≤ n) : 222 ≤ n*37 := by omega
theorem through (c : Nat) (h : 191+199 ≤ c ∨ 218+174 ≤ c ∨ 222+174 ≤ c) : 390 ≤ c := by omega
theorem early (c d : Nat) (h : 390 ≤ c) (p : 473 ≤ d) : 863 ≤ c+d := by omega
theorem east (k : Nat) (h : 863 ≤ k ∨ 925 ≤ k ∨ 1030 ≤ k ∨ 1048 ≤ k ∨
    1050 ≤ k ∨ 1229 ≤ k ∨ 1032 ≤ k) : 2422 ≤ 1559+k := by omega
theorem west (k : Nat) (h : 931 ≤ k) : 2490 ≤ 1559+k := by omega
theorem claim (t : Nat) (h : 2422 ≤ t ∨ 2490 ≤ t) :
    41174 ≤ t*17 := by omega
theorem gap : 2887-2422=465 ∧ 2887*17=49079 := by decide

#print axioms handover
#print axioms sameCompleteState
#print axioms distinguish
#print axioms quarantine
#print axioms audit
#print axioms joins
#print axioms clockClass
#print axioms grouped
#print axioms lipRise
#print axioms shortCase
#print axioms broadCase
#print axioms resetCase
#print axioms expired
#print axioms noSprint
#print axioms hotCeil
#print axioms stair
#print axioms lateExposure
#print axioms finalTwelve
#print axioms blindPocket
#print axioms above
#print axioms chip
#print axioms aboveChip
#print axioms resetBand
#print axioms resetFirst
#print axioms fourCold
#print axioms fourOther
#print axioms six
#print axioms through
#print axioms early
#print axioms east
#print axioms west
#print axioms claim
#print axioms gap
end Balcony
