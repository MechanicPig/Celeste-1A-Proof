import Init
namespace EastClock
-- Old, *unpaid* speed bank on the wall-facing side only. Use a
-- dimensionless timer: number of further sign/clearance checks.
-- A successful suffix may take arbitrary pauses between checks.
structure Bank where
  life : Nat
  amount : Nat
  deriving DecidableEq
def none : Bank := ⟨0,0⟩
def poll (b : Bank) (away blocked : Bool) : Nat × Bank :=
  if b.life == 0 || away then (0,none)
  else if blocked then (0, if b.life ≤ 1 then none else ⟨b.life-1,b.amount⟩)
  else (b.amount,none)
def write (b : Bank) (hit : Nat) : Bank :=
  if 0 < b.life then b else if hit = 0 then none else ⟨4,hit⟩
-- An arbitrary number of rewrites in an indefinitely closed shaft.
-- Before each read the bank either faces a blocked wall or is cancelled.
def safe (a b : Bool) : Prop := a = true ∨ b = true
theorem noPay (p : Bank) (a b : Bool) (ok : safe a b) :
    (poll p a b).1 = 0 := by
  rcases ok with e|e
  · simp [poll,e]
  · simp [poll,e]; split <;> rfl
theorem expired (p : Bank) (a : Bool) (weak : p.life ≤ 1) :
    poll p a true = (0,none) := by simp [poll,weak]
-- Same positive life, arbitrary amounts. For n blocked-or-cancelled
-- reads the *observed* release coincides. After those reads the entire
-- bank is equal, even though an intermediate write may be suppressed.
theorem one (p q : Bank) (a b : Bool) (h : Nat) (ok : safe a b) (same : p.life = q.life) :
    let u := write (poll p a b).2 h
    let v := write (poll q a b).2 h
    u = v ∨ (u.life = v.life ∧ u.life + 1 ≤ p.life) := by
  simp only [poll,same]
  split
  · exact Or.inl rfl
  · have eq : b = true := by rcases ok with e|e <;> simp_all
    rw [eq]
    simp only [if_true]
    split
    · exact Or.inl rfl
    · right
      simp only [write]
      simp [show 0 < q.life - 1 by omega]
      omega
def rolls : Bank → List (Bool × Bool × Nat) → List Nat × Bank
  | p, [] => ([],p)
  | p, (a,b,h)::xs =>
      let out := poll p a b
      let later := rolls (write out.2 h) xs
      (out.1::later.1,later.2)
theorem align (xs : List (Bool × Bool × Nat)) (u v : Bank)
    (same : u.life = v.life) (time : u.life ≤ xs.length)
    (valid : ∀ e ∈ xs, safe e.1 e.2.1)
    (empty : u.life = 0 → u = v) :
    rolls u xs = rolls v xs := by
  induction xs generalizing u v with
  | nil => simp at time; rw [empty time]
  | cons e xs ih =>
    obtain ⟨a,b,h⟩ := e
    have ok : safe a b := valid (a,b,h) (by simp)
    have rest : ∀ e ∈ xs, safe e.1 e.2.1 := fun e he => valid _ (by simp [he])
    simp only [List.length_cons] at time
    simp only [rolls,noPay u a b ok,noPay v a b ok]
    rcases one u v a b h ok same with eq|⟨eq,sm⟩
    · rw [eq]
    · have k := ih (write (poll u a b).2 h) (write (poll v a b).2 h) eq (by omega) rest
      have z : (write (poll u a b).2 h).life = 0 → write (poll u a b).2 h = write (poll v a b).2 h := by
        intro zz
        have nullBank (p : Bank) (z : (write p h).life = 0) : write p h = none := by
          by_cases pos : 0 < p.life
          · rw [write,if_pos pos] at z
            omega
          · by_cases zero : h = 0
            · simp [write,pos,zero]
            · simp [write,pos,zero] at z
        rw [nullBank _ zz,nullBank _ (eq ▸ zz)]
      rw [k z]
-- Vertical: start on or above plate, U and no intervening collision.
theorem top (h n inches : Nat) (form : (h=11 ∧ n=7) ∨ (h=6 ∧ n=8))
    (rise : 4*n ≤ inches+1) : 64 < 2*inches+h := by
  rcases form with _|_ <;> omega
theorem room : 510 = 17*2*(7+8) ∧ 550 = 510+17*2+2*3 ∧
    500+4*(1751+667) < 11000 ∧ 6*15001 < 105000 := by decide
-- The transfer premise must be established for the correct state bucket.
theorem remove (A B : Nat → Prop) (a w e : Nat) (pref : a ≤ 2102)
    (cross : w + 111 ≤ e) (threshold : 1992 ≤ w ∨ a+1 ≤ w+111)
    (sim : ∀ t, B t → ∃ r, A r ∧ r ≤ t) {t} (late : B t) :
    ∃ r, A r ∧ a+r < e+t := by
  obtain ⟨r,h,v⟩ := sim t late
  exact ⟨r,h,by omega⟩
theorem earlier (g w : Nat) (from9 : 1857 ≤ g ∧ g+135 ≤ w)
    : 1992 ≤ w := by omega
theorem fork (g w : Nat) (inlet : 1933 ≤ g)
    (route : g+21-2+40 ≤ w ∨ g+2*37 ≤ w ∨ g+28+38 ≤ w) : 1992 ≤ w := by omega
theorem strict (w a e : Nat) (reach : w+111 ≤ e) (fee : a ≤ 2102) (gate : w ≥ 2126) :
    a+135 ≤ e := by omega
end EastClock
#print axioms EastClock.noPay
#print axioms EastClock.expired
#print axioms EastClock.align
#print axioms EastClock.top
#print axioms EastClock.room
#print axioms EastClock.remove
#print axioms EastClock.fork
#print axioms EastClock.earlier
#print axioms EastClock.strict
