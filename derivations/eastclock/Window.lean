import Init
namespace Window
-- Abstract interface for one quiet inlet: a continuation can see
-- positivity only on the subset of player reads in Reach. Marking
-- *possible* reads, not the reads in a selected input suffix.
def live (k t : Nat) : Prop := k + t < 18
def observation (reach : Nat → Prop) (k t : Nat) : Prop := reach t ∧ live k t
def same (reach : Nat → Prop) (j k : Nat) : Prop :=
  ∀ t, observation reach j t ↔ observation reach k t

theorem interval (reach : Nat → Prop) {a b c : Nat}
    (ab : a ≤ b) (bc : b ≤ c) (ac : same reach a c) :
    same reach a b ∧ same reach b c := by
  have aux {i j : Nat} (le : i ≤ j) (t : Nat) :
      observation reach j t → observation reach i t := by
    rintro ⟨h,r⟩
    exact ⟨h, Nat.lt_of_le_of_lt (Nat.add_le_add_right le t) r⟩
  constructor
  · exact fun t => ⟨fun h => aux bc t ((ac t).mp h),aux ab t⟩
  · exact fun t => ⟨fun h => (ac t).mp (aux ab t h),aux bc t⟩

theorem invisible {reach : Nat → Prop} {a b : Nat} (ab : a ≤ b)
    (blocked : ∀ t, a+t < 18 → 18 ≤ b+t → ¬ reach t) : same reach a b := by
  intro t
  unfold observation live
  constructor
  · rintro ⟨h, s⟩
    exact ⟨h,Nat.lt_of_not_le (fun v => blocked _ s v h)⟩
  · rintro ⟨h, s⟩
    exact ⟨h,by omega⟩

theorem separate {reach : Nat → Prop} {a b t : Nat}
    (when : reach t) (before : a+t < 18) (after : 18 ≤ b+t) : ¬same reach a b :=
  fun e => Nat.not_lt_of_le after ((e t).mp ⟨when,before⟩).2

-- General suffix argument, allowing zero-priced samples and reads
-- that kill the old timer. The relation K includes the reset case.
theorem substitute {S : Type} (reach : Nat → Prop) (a b : Nat)
    (K : Nat → S → S → Prop) (endAt : S → Prop) (step : S → Nat → Nat → S → Prop)
    (final : ∀ t x y, K t x y → endAt y → endAt x)
    (cover : ∀ t x y c n z, K t x y → step y c n z →
        (observation reach a t ↔ observation reach b t) →
        ∃ q, step x c n q ∧ K n q z)
    (win : S → Nat → Nat → Prop)
    (stop : ∀ x, endAt x → win x 0 0)
    (add : ∀ x c n y g m, step x c n y → win y g m → win x (c+g) (m+1))
    (view : ∀ x g m, win x g m →
       (endAt x ∧ m=0 ∧ g=0) ∨
       ∃ c n y h j, step x c n y ∧ win y h j ∧ g=c+h ∧ m=j+1)
    (eq : same reach a b) (t g m : Nat)
    : ∀ p q, K t p q → win q g m → win p g m := by
  induction m generalizing t g with
  | zero =>
    intro p q h v
    rcases view _ _ _ v with ⟨fin,_,rfl⟩|⟨_,_,_,_,_,_,_,_,j⟩
    · exact stop _ (final _ _ _ h fin)
    · omega
  | succ m ih =>
    intro p q h v
    rcases view _ _ _ v with ⟨_,bad,_⟩|⟨c,n,z,u,j,e,r,rfl,mj⟩
    · omega
    · obtain ⟨s,hs,join⟩ := cover t p q c n z h e (eq t)
      have jj : j = m := by omega
      subst j
      exact add _ _ _ _ _ _ hs (ih n u s z join r)

theorem margin (t : Nat) (h : t ≤ 16) : t*(1751+667)+500 < 40000 := by omega
theorem pair : 2097+490=2587 ∧ 14+3<18 ∧ 18≤14+4 ∧ 3816+1<3818 := by decide
end Window
#print axioms Window.interval
#print axioms Window.invisible
#print axioms Window.separate
#print axioms Window.substitute
#print axioms Window.margin
#print axioms Window.pair
