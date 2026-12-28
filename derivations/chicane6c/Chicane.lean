import Init
namespace Chicane

structure Offer where
  date : Int
  loG : Int
  hiG : Int
  east : Int
  wallet : Int

def Accept (t : Offer) (day g x speed : Int) : Prop :=
  t.date ≤ day ∧ t.loG ≤ g ∧ g ≤ t.hiG ∧ x ≤ t.east ∧ speed ≤ t.wallet

-- Only the one-sided coverage implication is needed.
theorem ticket (t : Offer) (day g x speed v : Int)
    (fits : Accept t day g x speed)
    (suffix : t.loG ≤ g → g ≤ t.hiG → x ≤ t.east → speed ≤ t.wallet →
        204 ≤ t.date + v) : 204 ≤ day + v := by
  obtain ⟨price, low, high, pos, carry⟩ := fits
  have ok := suffix low high pos carry
  omega

theorem activate (day first d j v : Int)
    (start : first ≤ d) (atGate : day ≥ d)
    (cheap : day + v ≤ 203) (atCall : j = d-first+1) (next : v ≥ 1) :
    1 ≤ j ∧ j ≤ 203-first ∧ j + v - 1 ≤ 203-first := by omega

theorem calendar (n t day eft : Int) (early : t ≤ day)
    (exclusion : ∀ k, 0 ≤ k → k ≤ n → t + k + eft ≥ 204)
    (side : day > t+n → 204 ≤ day+eft) : 204 ≤ day+eft := by
  by_cases cut : day ≤ t+n
  · have valid := exclusion (day-t) (by omega) (by omega)
    omega
  · exact side (by omega)

theorem lastAffordable (t actual localDay v : Int) (before : t ≤ actual)
    (c : 21 ≤ v) (late : 182-t < localDay) : 204 ≤ actual + localDay + v := by omega

theorem decay (passed expiry a : Int)
    (pass : passed ≥ 33) (old : expiry ≤ 24)
    (slope : a ≤ 291-14*(passed-expiry)) : a ≤ 165 := by omega

theorem grip (r high : Int) (age : r ≤ 12)
    (press : high ≤ 1215000+r*4001) : high < 1264000 := by omega

theorem lastCharge (high s n : Int)
    (reset : 1 ≤ s) (ago : s ≤ 6) (days : n ≤ 12)
    (rise : high ≤ 1208000+2001+5000*(s-1)+4001*(n+1-s)) :
    high < 1264000 := by omega

theorem farCarry (high n : Int) (days : n ≤ 12)
    (touched : high ≤ 1158000 + 32000 + n*5000) : high < 1264000 := by omega

theorem lastThree (x t : Int) (low : 10 ≤ t) (age : t ≤ 12)
    (distance : x ≤ 2228+(13-t)*14) : x ≤ 2273 := by omega

theorem noStart (h k : Int) (needRise : 1255994 ≤ h)
    (steps : k ≤ 8) (start : h ≤ 1215000+k*5000) : False := by omega

theorem hotStep (h a b : Int) (rate : h ≤ 1215000+5000*a+4001*b)
    (window : a+b ≤ 9) :
    (1255994 ≤ h → 5 ≤ a) ∧ (1258995 ≤ h → 8 ≤ a) := by omega

theorem warmX (v m : Int)
    (first : m ≤ 5)
    (bound : 1000*v ≤ 1201*(325+41*m)) : v < 650 := by omega

theorem warmTwo (v m : Int)
    (first : m ≤ 2)
    (bound : 100*v ≤ 148*(325+41*m)) : v < 650 := by omega

theorem crossC (old cur : Int)
    (gap : old ≤ 1370) (step : cur ≤ old+5) (exitCond : 1371 ≤ cur) :
    1371 ≤ cur ∧ cur ≤ 1375 := by omega

theorem lateDelivery (e a c : Int) (toGate : 146 ≤ e) (settle : 26 ≤ a)
    (vertical : 34 ≤ c) : 204 ≤ e+a+c := by omega

theorem direct (t u v : Int) (ticketed : 204 ≤ t + u + v) :
    284 ≤ t+40+u+40+v := by omega

theorem detours (a b c : Int)
    (fare : 101 ≤ a) (v : 21 ≤ c)
    (extra : (4*37 ≤ b) ∨ (14+3*37 ≤ b) ∨ (112+3*37 ≤ a+b)) :
    284 ≤ a+40+b+c := by omega

inductive Walk (α : Type) (edge : α → α → Int → Prop) : α → α → Int → Prop where
  | init (s) : Walk α edge s s 0
  | last {s t v x y} : Walk α edge s t x → edge t v y → Walk α edge s v (x+y)

theorem lower {α : Type} (f : α → Int) (edge : α → α → Int → Prop)
    (directed : ∀ a b c, edge a b c → f b ≤ f a + c)
    (s t : α) (n : Int) (w : Walk α edge s t n) : f t ≤ f s + n := by
  induction w with
  | init => omega
  | last _ e p =>
    have ok := directed _ _ _ e
    omega

theorem total (first k vend east west : Int)
    (a : 738 ≤ first) (b : 157 ≤ k) (c : 654 ≤ vend)
    (d : 802 ≤ east) (e : 884 ≤ west) :
    2351 ≤ first+k+vend+east ∧ 2433 ≤ first+k+vend+west := by omega

#print axioms ticket
#print axioms activate
#print axioms calendar
#print axioms lastAffordable
#print axioms decay
#print axioms grip
#print axioms lastCharge
#print axioms farCarry
#print axioms lastThree
#print axioms noStart
#print axioms hotStep
#print axioms warmX
#print axioms warmTwo
#print axioms crossC
#print axioms lateDelivery
#print axioms direct
#print axioms detours
#print axioms lower
#print axioms total
end Chicane
