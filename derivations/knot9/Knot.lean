import Init
set_option maxHeartbeats 1000000
namespace Knot

-- The graph has a zero-price arc to 1, not a free arc to its
-- former position. Bound all finite walks using a potential.
theorem walks (fee pot : Nat → Nat) (n : Nat)
    (ok : ∀ i, i < n → pot i ≤ fee i + pot (i+1)) :
    ∀ f : Nat → Nat, f 0 = 0 →
      (∀ i, i < n → f (i+1) = f i + fee i) →
      pot 0 ≤ f n + pot n := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro f z add
    have a := ih (fun t h => ok t (by omega)) f z (fun t h => add t (by omega))
    have b := ok n (by omega)
    have c := add n (by omega)
    omega

theorem travel (f n : Nat) (cam : f ≥ 37*n) (enough : n≥3) : f≥111 := by omega
theorem timeline (a b c d e f g : Nat)
    (ha : a≥90) (hb : b≥15) (hc : c≥24) (hd : d≥29) (he : e≥90) (hf : f≥29)
    (hg : g≥15) : a+b+c+d+e+f+g-14 ≥ 278 := by omega

theorem east : min (203+210) (min (203+210) (min (232+210)
    (min (228+210) (min (255+210) (232+210))))) = 413 := by decide
theorem west : 163+121+174=458 := by decide
theorem early : 203+185+111+102=601 ∧ 163+135+111+102=511 := by decide
theorem cassette (n : Nat)
    (h : n≥278+111 ∨ n≥37+74+259+18 ∨ n≥37+297+47) :
    n≥381 := by omega
theorem afterFirst (n : Nat)
    (h : n≥278+259 ∨ n≥111+102+71+74+47) :
    179+74+n≥658 := by omega
theorem firstFlight (f tail final : Nat) (a : f≥278) (b : tail≥225)
    (c : final≥18) : f+tail+final≥521 := by omega

-- s early Z suppressed, T ordinary first 11:E. Cases are logical,
-- not statements that any of these lower bounds can be achieved.
def paid (n a b : Nat) : Prop :=
    n≥a+523 ∨ n≥a+705 ∨ n≥a+658 ∨
    n≥b+523 ∨ n≥b+631 ∨ n≥b+658 ∨ n≥b+521
theorem eastern (n a b : Nat)
    (e : a≥413) (z : b≥601) (p : paid n a b) : n≥936 := by
  unfold paid at p
  omega
theorem western (n a b : Nat)
    (e : a≥458) (z : b≥511) (p : paid n a b) : n≥981 := by
  unfold paid at p
  omega
theorem chapter (before after : Nat) (h : before≥1694)
    (f : after≥936 ∨ after≥981) : before+after≥2630 := by omega
theorem margin (before after : Nat) (h : before≥1694) (v : after≥981) :
    before+after≥2675 ∧ 2675*17=45475 := by omega
theorem dead (before rest : Nat) (p : before≥1694) (h : rest>1192) :
    before+rest>2886 := by omega
theorem opportunity (m : Nat) :
    min (936+m) 1032-936=min m 96 ∧ min (936+m) 939-936=min m 3 := by omega
theorem ordinary : 936+257=1193 ∧ 1694+1193=2887 := by decide

#print axioms walks
#print axioms travel
#print axioms timeline
#print axioms east
#print axioms west
#print axioms early
#print axioms cassette
#print axioms afterFirst
#print axioms firstFlight
#print axioms eastern
#print axioms western
#print axioms chapter
#print axioms margin
#print axioms dead
#print axioms opportunity
#print axioms ordinary
end Knot
