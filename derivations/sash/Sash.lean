import Init
namespace Sash
-- direction, address and input boundary must be synchronized.
def pays (armed : Bool) (d t : Nat) : Prop :=
    1 ≤ t ∧ t ≤ d ∧ (t = 1 ↔ armed = true)
theorem immediate (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 1) :
    ∀ t, pays true a t ↔ pays true b t := by
  intro t
  simp [pays]
  omega

theorem expired : ∀ t, ¬ pays false 1 t := by
  intro t
  simp [pays]
  omega

theorem separating (a b : Nat) (p : a < b) (q : 1 < b) :
    pays false b b ∧ ¬ pays false a b := by
  simp [pays]
  omega

-- Speed after all non-resetting choices expressed in millipixels/sec.
theorem saturates (velocity drift : Nat) (large : 161000 ≤ velocity) (drag : drift ≤ 10834) :
    (velocity-drift) > 150000 := by omega
theorem tube (t : Nat) (fourMore : t ≤ 1+4) :
    2418*t+500 < 19000 := by omega
theorem angle (t : Nat) (active : t ≤ 16) :
    2418*t+500 < 40000 := by omega

-- After first contact the stored magnitude has no reader except a
-- release. While checked it is blocked or canceled; otherwise it dies.
theorem masked {V C : Type} (read : V → C) (remaining : Nat)
    (exposed : Nat → Prop) (p : ∀ t, t < remaining → ¬ exposed t)
    (q : V → Nat → C) (a b : V)
    (before : ∀ t, t < remaining → ¬ exposed t → q a t = q b t)
    (after : ∀ t, remaining ≤ t → q a t = read a ∧ q b t = read b)
    (gone : read a = read b) : ∀ t, q a t = q b t := by
  intro t
  by_cases ht : t < remaining
  · exact before t ht (p t ht)
  · obtain ⟨u,v⟩ := after t (by omega)
    rw [u,v,gone]

def dominates (p q : Nat → Prop) := ∀ c, q c → ∃ d, p d ∧ d ≤ c
theorem compose (a b c : Nat → Prop) (ab : dominates a b) (bc : dominates b c) :
    dominates a c := by
  intro k h
  obtain ⟨u,hu,hp⟩ := bc k h
  obtain ⟨v,hv,hq⟩ := ab u hu
  exact ⟨v,hv,Nat.le_trans hq hp⟩

theorem discard (p q : Nat → Prop) (safe : dominates p q)
    (a b : Nat) (old : a < b) :
    ∀ t, q t → ∃ u, p u ∧ a+u < b+t := by
  intro t h
  obtain ⟨u,g,r⟩ := safe t h
  exact ⟨u,g,by omega⟩

theorem prices (a b w : Nat) (d : a ≤ 2099) (west : w+121 ≤ b)
    (cond : 1979 ≤ w) : a < b := by omega

theorem cut (a b w : Nat) (d : a ≤ 2099) (west : w+121 ≤ b) (early : 1968+31+40 ≤ w) :
    a+61 ≤ b := by omega

theorem count : 1036 + (6*2*12+2*11*3) + 40 + 43 + 56 + 34 = 1419 := by decide
#print axioms immediate
#print axioms expired
#print axioms separating
#print axioms saturates
#print axioms tube
#print axioms angle
#print axioms masked
#print axioms compose
#print axioms discard
#print axioms prices
#print axioms cut
#print axioms count
end Sash
