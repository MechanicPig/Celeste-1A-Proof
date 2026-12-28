import Init
namespace Delta

def profile (z y h : Int) : Prop := z < y ∧ y-h < z+24

theorem strip (z y h : Int) (hh : h > 0) :
    profile z y h ↔ ∃ i, z ≤ i ∧ i < z+24 ∧ y-h ≤ i ∧ i < y := by
  unfold profile
  constructor
  · intro h1
    exact ⟨max z (y-h),by omega⟩
  · intro h1
    obtain ⟨i,h2⟩ := h1
    omega

theorem sameSlice {z z' l r : Int}
    (agree : ∀ y h : Int, l ≤ y → y ≤ r → h = 6 ∨ h = 11 →
      (profile z y h ↔ profile z' y h))
    (y h : Int) (a : y ≥ l) (b : y ≤ r) (c : h = 6 ∨ h = 11)
    (base : Prop) :
    (base ∨ profile z y h) ↔ (base ∨ profile z' y h) := by
  rw [agree y h a b c]

theorem shadow (lo hi : Int)
    (x : Int) (actual : lo ≤ x ∧ x ≤ hi ∨ x = 0) :
    min lo 0 ≤ x ∧ x ≤ max hi 0 := by omega

theorem lastPin (g day k : Int)
    (late : day ≥ 80) (start : g ≤ 2731000)
    (receive : 2797000 ≤ max (2744000+52690) (g+4001*(k-day+1))) : 95 ≤ k := by
  omega

theorem squeeze (d g u : Int) (day : d ≥ 69)
    (atFloor : g ≤ 2694000) (rise : u ≤ g+4001*(80-d)) :
    u < 2752000 := by omega

theorem tooHigh (d g n price : Int) (late : 76 ≤ d) (time : d ≤ 79)
    (start : (d ≤ 77 ∧ g ≥ 2799) ∨ (d = 78 ∧ g ≥ 2798) ∨ (d = 79 ∧ g ≥ 2797))
    (dur : n = 80-d) (fall : price ≤ 8*n+6*(n+1)+6) : 2730 < g-price := by omega

-- A suffix may change the state partition at every step.
theorem cover {X Y : Type} (step : X → X → Prop) (rel : X → Y → Prop)
    (openAt : Nat → Y → Prop)
    (safe : ∀ k a b z, step a b → rel a z → openAt k z →
            ∃ t, rel b t ∧ openAt (k+1) t)
    (s : Nat → X)
    (first : ∃ z, rel (s 0) z ∧ openAt 0 z)
    (n : Nat) (path : ∀ k, k < n → step (s k) (s (k+1))) :
    ∃ z, rel (s n) z ∧ openAt n z := by
  induction n with
  | zero => exact first
  | succ k ih =>
    obtain ⟨z,matchz,pathz⟩ := ih (fun i h => path i (by omega))
    exact safe k _ _ _ (path k (by omega)) matchz pathz

theorem residual (t k a : Int)
    (paid : t+k ≥ 94) (rise : t+a ≥ 95)
    (r : Int) (either : r-k ≥ 62 ∨ r-a ≥ 51) : t+r ≥ 146 := by omega

theorem boundary (h y : Int) (lift : y ≤ 2797008)
    (foot : h*1000 ≤ y) : h < 2798 := by omega

theorem alternatives (l r k tax : Int)
    (body : tax + l + k ≥ 95)
    (stance : r - k ≥ 51 ∨ r ≥ 66 ∧ tax + l ≥ 80) :
    tax+l+r+80 ≥ 226 := by omega

theorem route (b : Int)
    (paid : b ≥ 226 ∨ b ≥ 160+3+11+53 ∨ b ≥ 160+80 ∨
      b ≥ 160+26+53 ∨ b ≥ 5*37+11+37 ∨ b ≥ 6*37+14) :
    b ≥ 226 := by omega

theorem earlyWest (t : Int)
    (words : t ≥ 163+121+174+415 ∨ t ≥ 298+111+102+415 ∨
      t ≥ 298+232+111+102+225) : t ≥ 873 := by omega

theorem allWords (t f : Int)
    (trunk : 1531 ≤ f) (branches : t ≥ 376+415 ∨ t ≥ 873 ∨ t ≥ 376+549 ∨
     t ≥ 362+111+102+415 ∨ t ≥ 362+232+111+102+225) :
    f+t ≥ 2322 := by omega

theorem price : 2322*17=39474 ∧ 2404*17=40868 ∧ 2887-2322=565 ∧ 2404 < 2502 :=
  by decide

#print axioms strip
#print axioms sameSlice
#print axioms shadow
#print axioms lastPin
#print axioms squeeze
#print axioms tooHigh
#print axioms cover
#print axioms residual
#print axioms boundary
#print axioms alternatives
#print axioms route
#print axioms earlyWest
#print axioms allWords
#print axioms price
end Delta
