import Init
namespace Portcullis

-- Conditional cover of the two altitude recurrences. A key is a
-- dash age together with stock; neither is inferred from the height.
structure Arc where
  src : Nat
  dst : Nat
  gate : Nat
  gain : Nat
  cap : Nat
def pay (e : Arc) (u : Nat) := min (u + e.gain) e.cap
theorem mono {x y : Nat} (e : Arc) (h : x ≤ y) :
    pay e x ≤ pay e y := by unfold pay; omega

-- Inverting a saturated threshold test; even 1/1000 below the lower
-- end fails. Does not assume any true state in the relaxed set.
theorem inverse (e : Arc) (x y : Nat) :
    (e.gate ≤ x ∧ y ≤ pay e x) ↔ y ≤ e.cap ∧ max e.gate (y-e.gain) ≤ x := by
  unfold pay; omega

inductive Path (source : Nat → Nat → Nat → Prop)
    (edge : Nat → Arc → Prop) : Nat → Nat → Nat → Prop where
| start (t i x) (h : source t i x) : Path source edge t i x
| move {t x : Nat} (e : Arc) (prev : Path source edge t e.src x) (ok : edge t e)
    (en : e.gate ≤ x) (y : Nat) (bound : y ≤ pay e x) : Path source edge (t+1) e.dst y

theorem cover {s : Nat → Nat → Nat → Prop} {edges : Nat → Arc → Prop}
    (U : Nat → Nat → Nat)
    (base : ∀ t i x, s t i x → x ≤ U t i)
    (step : ∀ t e, edges t e → e.gate ≤ U t e.src → pay e (U t e.src) ≤ U (t+1) e.dst)
    {t i h} (p : Path s edges t i h) : h ≤ U t i := by
  induction p with
  | start a b c ok => exact base a b c ok
  | move e _ ok en _ bound ih =>
    exact Nat.le_trans bound (Nat.le_trans (mono e ih) (step _ e ok (Nat.le_trans en ih)))

-- The trigger date is not a free ride. Masking the room is an
-- alternative route, not an extra charge on an ordinary visit.
theorem coldRock (sensor update calls : Nat) (a : 20 ≤ sensor) (b : update ≤ 31)
    (c : calls + sensor ≤ update) : calls < 12 := by omega
theorem ramp (t u : Nat) (h : 41 ≤ t + u) : 42 ≤ t + u + 1 := by omega
theorem reset (n : Nat) (h : 16 ≤ n) : 42 ≤ 28+n-2 := by omega

-- Dry 8b has a short independent contradiction. Once east of the
-- tooth, first ground stock above the cut costs height 1872. Prior
-- to it, at most ten fast rises, including an inherited dash.
theorem preFast (n : Nat) (h : n ≤ 10) :
    1795000 + n*4001 < 1868000 := by omega
theorem noRefill (n k h : Nat) (t : n ≤ 30) (a : k ≤ 10)
    (b : h ≤ 1795000 + 3000*n + 1001*k) : h < 1899000 := by omega
theorem firstRefill (n k : Nat) (a : k ≤ 10)
    (b : 1872000 ≤ 1795000 + 3000*n + 1001*k) : 23 ≤ n := by omega
theorem noFreeCast (n t h : Nat) (a : 23 ≤ n) (b : n+t ≤ 30)
    (q : h ≤ 1873000 + max (3000*t) (4001*(t-1))) : h < 1899000 := by omega
theorem notch (e v : Nat) (enter : 3 ≤ e) (vertical : 31 ≤ v) :
    33 ≤ e+v-1 := by omega

-- Use even the 80-unit waveform for either shorter car. Two
-- INDEPENDENT phases: an old pointer may be on a different car.
def rail (i : Nat) := [0,0,0,1,2,3,4,5,7,9,11,13,15,18,21,23,
  26,30,33,36,40,44,47,51,55,59,63,68,72,76,80].getD (min 30 i) 80
def upper (j : Nat) := 1766 + rail (j-15) + rail (min 32 (j+12) - 15) + 5*(33-j)
theorem car : ((List.range 23).all (fun i => decide (upper (10+i) ≤ 1886))) = true := by decide
theorem paid (h : Nat) (b : h ≤ 1886) : h < 1899 := by omega

-- The formal movie prefix through g=1777, with entirely free suffix.
theorem westFar (t : Nat) (a : t ≤ 5) : 3191 + t*19 < 3292 := by omega
theorem right (j n : Nat) (h : 1 ≤ j) (s : n ≤ 15) (k : j ≤ n) :
    1780 + 3*j + 6 + 30 + 5*(n-j+1) ≤ 1894 := by omega
theorem left (j n : Nat) (h : 6 ≤ j) (s : n ≤ 15) (k : j ≤ n) :
    1814 + 30 + 5*(n-j+1) ≤ 1894 := by omega
theorem neither (n : Nat) (h : n ≤ 15) : 1782 + 30 + 5*n ≤ 1894 := by omega

theorem cut (j w b : Nat) (a : 16 ≤ j)
    (y : 1777 + min (j+40) (min (2*37) (28+38)) + 146 ≤ w) (z : w + 121 ≤ b) :
    1979 ≤ w ∧ 2100 ≤ b := by omega

-- Strict replacement, not merely equality of optimistic prices.
theorem subsume (a b : Nat) (fast : a ≤ 2099) (slow : 2100 ≤ b)
    (fastOK slowOK : Nat → Prop)
    (sim : ∀ s, slowOK s → ∃ r, fastOK r ∧ r ≤ s)
    (s : Nat) (ok : slowOK s) : ∃ r, fastOK r ∧ a+r < b+s := by
  obtain ⟨r,hr,pr⟩ := sim s ok
  exact ⟨r,hr,by omega⟩

theorem through (u v alt tail : Nat) (a : 52 ≤ u+min 31 v)
    (b : 327 ≤ alt) (c : 255 ≤ tail) :
    387 ≤ u + 40 + min alt (v+40+tail) := by omega
theorem stockBill (a b c : Nat) (h : 60 ≤ a) (i : 42 ≤ b) (j : 33 ≤ c) :
    255 ≤ a+b+c+120 := by omega
theorem detours (r l : Nat) (cost : 327 ≤ r) (direct : 387 ≤ l) :
    580 ≤ 193+min l (min (3*37+min r (160+12+55+28+23)) (4*37+259)) := by omega
theorem whole (early mid east west : Nat) (a : 592 ≤ early) (b : 580 ≤ mid)
    (c : 447 ≤ east) (d : 568 ≤ west) :
    1761 ≤ min (early+mid+142+east) (early+mid+146+west) ∧
    1886 ≤ early+mid+146+west := by omega
theorem tape (a b w : Nat) (h : a < 1318) (q : b < 1761) (r : w < 1886) :
    a-15*37+20 ≤ 782 ∧ b-24*37+20 ≤ 892 ∧ w-25*37+20 ≤ 980 := by omega
#print axioms mono
#print axioms inverse
#print axioms cover
#print axioms coldRock
#print axioms ramp
#print axioms reset
#print axioms preFast
#print axioms noRefill
#print axioms firstRefill
#print axioms noFreeCast
#print axioms notch
#print axioms car
#print axioms paid
#print axioms westFar
#print axioms right
#print axioms left
#print axioms neither
#print axioms cut
#print axioms subsume
#print axioms through
#print axioms stockBill
#print axioms detours
#print axioms whole
#print axioms tape
end Portcullis
