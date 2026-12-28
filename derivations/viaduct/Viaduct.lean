import Init
namespace Viaduct

-- A closed forward certificate needs only containment, not equal values.
theorem forward {S : Type} (actual : Nat → S) (covers : Nat → S → Prop)
    (n : Nat) (init : covers 0 (actual 0))
    (step : ∀ i, i < n → covers i (actual i) → covers (i+1) (actual (i+1))) :
    ∀ i, i ≤ n → covers i (actual i) := by
  intro i bound
  induction i with
  | zero => exact init
  | succ i ih => exact step i bound (ih (by omega))

-- Pointwise join, even when there is no single simultaneous witness.
theorem envelope (a b c : Nat → Nat)
    (h : (∀ i, a i ≤ b i) ∨ (∀ i, a i ≤ c i)) :
    ∀ i, a i ≤ max (b i) (c i) := by
  intro j
  rcases h with q|q
  · exact Nat.le_trans (q j) (Nat.le_max_left _ _)
  · exact Nat.le_trans (q j) (Nat.le_max_right _ _)

-- Upper velocity prices in milli-pixels; e actual integer displacement.
theorem inverse (u e : Nat) (raw : 1000000*u ≤ 1201*(60000*(e+1)+10)+999999) :
    u ≤ 73*(e+1) := by omega

-- A previous positive retention survived the sign check. Even a full
-- reverse hyper (325) cannot pay for a 7-column opposite main step.
theorem reversal (u e : Nat) (cap : u ≤ 325)
    (sweep : 60000*e ≤ 1000*u+60200) : e ≤ 6 := by omega

-- At the next sign check a negative speed vetoes a positive offer,
-- unless a timer refunds first. Nonpositive moveX cannot reverse it.
theorem veto (v refund k : Int) (left : v < 0) (positive : 0 < k)
    (hx : refund = v ∨ refund ≤ -130) :
    refund < 0 ∧ 0 < k := by omega

-- A concrete solution of the strict end budget has bounded actor reads.
theorem guard (paid actor rooms : Nat) (cheap : paid < 1664)
    (path : 19 ≤ rooms) (live : actor + 37*rooms ≤ paid + 20) :
    actor ≤ 980 := by omega

theorem passage {a b c n : Nat}
    (prefixFee : (60 ≤ a ∨ 28+34 ≤ a+2))
    (tunnel : 16 ≤ b ∨ 28 ≤ b+2) (post : 37 ≤ c)
    (disjoint : a+40+b+c+40 ≤ n) : 193 ≤ n := by omega

theorem route (n : Nat) (branches : 193 ≤ n ∨ 3*37+16+37+40 ≤ n+2 ∨
    3*37+28+37+40 ≤ n+2 ∨ 4*37+19+40 ≤ n+2) : 193 ≤ n := by omega

-- At r=3 the late-car line would be false. Split off the stationary
-- contacts before using it, then apply the native pulse invoices.
theorem startCar (r h : Nat) (range : h ≤ 1191+3*r)
    (a : r = 4 → h ≤ 1199) (b : r = 5 → h ≤ 1201)
    (early : r < 4 → h ≤ 1197) :
    (r < 4 ∧ h ≤ 1211) ∨ (4 ≤ r ∧ h ≤ 1180+5*r) := by omega

def plate (z s u : Nat) :=
  max (if s ≤ z + 19000 then min (z+1000) (s+2000) + u else 0)
      (if s ≤ z + 7000 then min (z+7000) (s+2000) + min 4001 u else 0)
def step (h u : Nat) := max (h+u) (max (plate h 1128000 u)
  (max (plate h 1288000 u) (plate h 1328000 u)))

theorem addDebt (h d b u : Nat) (pay : h+d ≤ b)
    (limit : d ≤ 55000) (low : 1185000 ≤ b) (high : b ≤ 1283000) :
    step h u + d ≤ step b u := by
  have upper (s : Nat) (enough : 1288000 ≤ s) :
      plate h s u + d ≤ max (b+u) (plate b s u) := by
    unfold plate
    split <;> split <;> split <;> split <;> omega
  have lower : plate h 1128000 u + d ≤ b+u := by
    unfold plate
    split <;> split <;> omega
  have one := upper 1288000 (by decide)
  have two := upper 1328000 (by decide)
  unfold step
  omega

theorem bridge {x y j : Nat} (north south : Nat → Nat)
    (left : j ≤ north x) (right : ∀ t, y ≤ t → south t ≤ j)
    (reject : ∀ i, i < 52 → north i < south (51-i)) :
    52 ≤ x+y := by
  by_cases a : x+y ≤ 51
  · have p := reject x (by omega)
    have q := right (51-x) (by omega)
    omega
  · omega

theorem total {op mid coil tail : Nat} (head : 557 ≤ op)
    (body : 193+80+52+231 ≤ mid ∨ 193+111+259 ≤ mid)
    (last : 139 ≤ coil) (remaining : 412 ≤ tail ∨ 531 ≤ tail) :
    1664 ≤ op+mid+coil+tail := by omega
theorem figures : 1664*17 = 28288 ∧ 557+193=750 ∧ 557+556=1113 ∧
    1113+139=1252 ∧ 1252+531=1783 ∧ 1981+119>2099 ∧ 1664<2887 := by decide
end Viaduct

#print axioms Viaduct.forward
#print axioms Viaduct.envelope
#print axioms Viaduct.inverse
#print axioms Viaduct.reversal
#print axioms Viaduct.veto
#print axioms Viaduct.guard
#print axioms Viaduct.passage
#print axioms Viaduct.route
#print axioms Viaduct.startCar
#print axioms Viaduct.addDebt
#print axioms Viaduct.bridge
#print axioms Viaduct.total
#print axioms Viaduct.figures
