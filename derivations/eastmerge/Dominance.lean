import Init
namespace EastMerge

-- Abstract simulation of finite *successful* continuations only.
-- Zero cost labels (a freeze/input sample) are allowed: induction is
-- on the trace, not the number of paid samples.
inductive Wins {S : Type} (edge : S → Nat → S → Prop) (goal : S → Prop) :
    S → Nat → Prop where
  | stop {s} : goal s → Wins edge goal s 0
  | add {s d n s'} : edge s d s' → Wins edge goal s' n → Wins edge goal s (d+n)

theorem couple {S T : Type} {early : S → Nat → S → Prop} {late : T → Nat → T → Prop}
    {winE : S → Prop} {winW : T → Prop}
    (sim : S → T → Prop)
    (terminal : ∀ x y, sim x y → winW y → winE x)
    (step : ∀ x y d y', sim x y → late y d y' →
       ∃ x' c, early x c x' ∧ c ≤ d ∧ sim x' y')
    {x y t} (start : sim x y) (run : Wins late winW y t) :
    ∃ r, Wins early winE x r ∧ r ≤ t := by
  induction run generalizing x with
  | stop g => exact ⟨0, .stop (terminal _ _ start g), Nat.le_refl 0⟩
  | add edge _ ih =>
    obtain ⟨u,c,go,hc,h⟩ := step _ _ _ _ start edge
    obtain ⟨m,last,hm⟩ := ih h
    exact ⟨c+m, .add go last, Nat.add_le_add hc hm⟩

-- On the suffix *after the last E*, drop E from the western
-- step relation.  A backwards closed set containing the target
-- contains every intermediate state of every successful suffix.
theorem confined {T : Type} {noE : T → Nat → T → Prop}
    {goal zone : T → Prop}
    (done : ∀ s, goal s → zone s)
    (pred : ∀ u i v, noE u i v → zone v → zone u)
    {y t} (run : Wins noE goal y t) :
    zone y ∧ Wins (fun u i v => noE u i v ∧ zone u ∧ zone v) goal y t := by
  induction run with
  | stop g => exact ⟨done _ g, .stop g⟩
  | add e _ ih =>
    have hz := pred _ _ _ e ih.1
    exact ⟨hz, .add ⟨e,hz,ih.1⟩ ih.2⟩

theorem lastDoor {S T : Type} {early : S → Nat → S → Prop}
    {noE : T → Nat → T → Prop} {winE : S → Prop} {winW zone : T → Prop}
    (done : ∀ s, winW s → zone s)
    (pred : ∀ u i v, noE u i v → zone v → zone u)
    (sim : S → T → Prop)
    (terminal : ∀ x y, sim x y → winW y → winE x)
    (step : ∀ x y d y', sim x y → noE y d y' → zone y → zone y' →
       ∃ x' c, early x c x' ∧ c ≤ d ∧ sim x' y')
    {a b : Nat} (cheaper : a < b)
    {x y t} (start : sim x y) (run : Wins noE winW y t) :
    ∃ r, Wins early winE x r ∧ a+r < b+t := by
  obtain ⟨r,ok,le⟩ := couple sim terminal
    (fun u v d v' h e => step u v d v' h e.1 e.2.1 e.2.2)
    start (confined done pred run).2
  exact ⟨r,ok,Nat.add_lt_add_of_lt_of_le cheaper le⟩

theorem lateCone (g t : Nat) (start : 2523 ≤ g) (improves : g+t < 2887) :
    t ≤ 363 ∧ t < 9+2*37+281 ∧ t < 3*37+281 ∧
    t < 102+37+281 ∧ t < 102+57+6*37 := by omega

-- No assumption of equal optimal remaining time, or even of an
-- actual improving continuation from the expensive start.
theorem eliminate (A B : Nat → Prop) (a b : Nat)
    (fast : a ≤ 2087) (slow : 2523 ≤ b)
    (transfer : ∀ t, B t → t ≤ 363 → ∃ r, A r ∧ r ≤ t)
    {t} (movie : B t) (improves : b+t < 2887) :
    ∃ r, A r ∧ a+r < b+t := by
  obtain ⟨r,good,loss⟩ := transfer t movie (lateCone _ _ slow improves).1
  exact ⟨r,good,by omega⟩

theorem priceTest (fast g : Nat) (a : fast ≤ 2087)
    (w : 1968 + 3*40 ≤ g) : fast < g := by omega
-- j, k are the integer gains at the preceding and current update.
theorem aperture (h n j k : Nat)
    (pose : (h = 11 ∧ n = 7) ∨ (h = 6 ∧ n = 8))
    (before : j ≤ 4*(n-1)+1) (atDoor : 4*n ≤ k+1 ∧ k ≤ 4*n+1) :
    2*j+h ≤ 64 ∧ 64 < 2*k+h ∧ 2160+k < 2197 := by
  rcases pose with a|a <;> omega
theorem examples :
    2072 + 815 = 2887 ∧ 2438 + 815 = 3253 ∧
    2548 + 815 = 3363 ∧ 2548 - 2072 = 476 := by decide
end EastMerge
#print axioms EastMerge.couple
#print axioms EastMerge.lastDoor
#print axioms EastMerge.lateCone
#print axioms EastMerge.aperture
#print axioms EastMerge.eliminate
