import Init
namespace Shuttle

-- s,h,b are integer milli-pixels. The three pre-motion cases may be
-- chosen independently of the actual character input.
def slab (s h b : Int) : Prop :=
  h ≥ b ∨ (b ≤ s+1000 ∧ h ≥ s-19000 ∧ h+1000 ≥ b) ∨
           (b ≤ s+1000 ∧ h ≥ s-6000 ∧ h+7000 ≥ b)

def back (s b : Int) : Int :=
  if b > s+1000 then b
  else min b (min (max (s-19000) (b-1000)) (max (s-6000) (b-7000)))

theorem exactSlab (s h b : Int) : slab s h b ↔ h ≥ back s b := by
  unfold slab back
  split <;> omega

theorem exactDrop (s h b : Int) :
    (h ≥ b ∨ (h ≥ -s-3000 ∧ b ≤ 1000-s)) ↔
     h ≥ (if b ≤ 1000-s then min b (-s-3000) else b) := by
  split <;> omega

theorem takeAny (xs : List Int) (h b : Int) :
    (xs.foldl min b ≤ h) ↔ (b ≤ h ∨ ∃ a ∈ xs, a ≤ h) := by
  induction xs generalizing b with
  | nil => simp
  | cons y xs ih =>
    simp only [List.foldl_cons,ih,List.mem_cons]
    constructor
    · intro z
      rcases z with m | ⟨a,mem,ge⟩
      · by_cases be : b ≤ h
        · exact Or.inl be
        · exact Or.inr ⟨y,Or.inl rfl,by omega⟩
      · exact Or.inr ⟨a,Or.inr mem,ge⟩
    · intro z
      rcases z with le | ⟨a,mem,ge⟩
      · exact Or.inl (by omega)
      · rcases mem with eq|rest
        · exact Or.inl (by omega)
        · exact Or.inr ⟨a,rest,ge⟩

-- For any real run embedded in a layered controller, a price in the
-- backwards table cannot be avoided. A read may straddle adjacent cuts.
theorem suffix {α : Type} (next : α → α → Prop) (pass : α → Prop)
    (p : Nat → α → Prop)
    (zero : ∀ x, pass x → p 0 x)
    (step : ∀ k x y, next x y → p k y → p (k+1) x)
    (w : Nat → α) (n : Nat) (ok : ∀ j, j<n → next (w j) (w (j+1)))
    (out : pass (w n)) : p n (w 0) := by
  induction n generalizing w with
  | zero => exact zero _ out
  | succ i ih =>
    apply step i (w 0) (w 1) (ok 0 (by omega))
    exact ih (fun k => w (k+1)) (fun j a => ok _ (by omega)) out

theorem itinerary (up drop finish x y n : Nat)
    (east : up ≤ x+1) (overhang : x+drop ≤ y+1) (well : y+finish ≤ n)
    (u : drop ≥ 16) (v : finish ≥ 38) : n ≥ up+52 := by omega

theorem dry (n : Nat) (arrival : n ≥ 159 ∨ n ≥ 26+133) :
    n+40 ≥ 199 := by omega

theorem after9 (a b c : Nat)
    (route : a ≥ 177 ∧ b ≥ 199 ∨ a ≥ 204 ∧ b ≥ 174)
    (later : c ≥ 102+40+211+47 ∨ c ≥ 86+31+40+211+47 ∨ c ≥ 475) :
    a+b+c ≥ 776 := by omega

theorem chapter (n t : Nat) (base : 1531 ≤ n)
    (later : t ≥ 776 ∨ t ≥ 177+623 ∨ t ≥ 791) :
    2307 ≤ n+t := by omega

theorem tally : 2307*17=39219 ∧ 2322*17=39474 ∧ 2887-2307=580 ∧ 2322<2502 := by decide

#print axioms exactSlab
#print axioms exactDrop
#print axioms takeAny
#print axioms suffix
#print axioms itinerary
#print axioms dry
#print axioms after9
#print axioms chapter
#print axioms tally
end Shuttle
