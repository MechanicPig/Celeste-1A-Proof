import Init
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
namespace Fuse

-- c=52 (no horizontal lift), c=360 (unrestricted).
def f (c x : Nat) := (100001*x+99999)/100000+c
def m (x : Nat) := (1201*x+999)/1000
def many (c : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => f c (many c n x)
theorem fm {a b c : Nat} (h : a ≤ b) : f c a ≤ f c b := by unfold f; omega
theorem mm {a b : Nat} (h : a ≤ b) : m a ≤ m b := by unfold m; omega
theorem delay (x c : Nat) (h : c ≥ 52) :
    f c (m x) ≤ m (f c x) := by unfold f m; omega
theorem positive (x c : Nat) : x ≤ f c x := by unfold f; omega
theorem free (x : Nat) : x ≤ m x := by unfold m; omega
theorem widen {x y i j c : Nat} (h : x ≤ y) (s : i ≤ j) :
    many c i x ≤ many c j y := by
  induction j generalizing i with
  | zero =>
    have z : i = 0 := by omega
    rw [z]; exact h
  | succ k ih =>
    rw [many]
    cases i with
    | zero => exact Nat.le_trans (ih (i:=0) (by omega)) (positive _ _)
    | succ k => rw [many]; exact fm (ih (by omega))

-- At most one new award in this slice. No alignment between real casts
-- and the boundary of a slice is assumed.
inductive Slice (c s : Nat) : Nat → Bool → Nat → Prop
 | start {x : Nat} : x ≤ s → Slice c s 0 false x
 | raw {i x y : Nat} {b : Bool} :
   Slice c s i b x → y ≤ f c x → Slice c s (i+1) b y
 | take {i x y : Nat} :
   Slice c s i false x → y ≤ m (f c x) → Slice c s (i+1) true y

theorem toll {c i s x : Nat} {b : Bool} (sc : Slice c s i b x) (h : 52 ≤ c) :
   x ≤ if b then m (many c i s) else many c i s := by
  induction sc with
  | start z => simpa only [many, Bool.false_eq_true, ↓reduceIte] using z
  | @raw i x y b u z ih =>
    cases b <;> simp only [many, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    · exact Nat.le_trans z (fm ih)
    · exact Nat.le_trans z (Nat.le_trans (fm ih) (delay _ _ h))
  | take _ z ih =>
    simp only [many, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    exact Nat.le_trans z (mm (fm ih))

def pay (s c h : Nat) : Nat → Nat
 | 0 => m (many c h s)
 | k+1 => m (many c 12 (pay s c h k))
inductive Span (s c h : Nat) : Nat → Nat → Prop
 | first {x i : Nat} {b : Bool} :
   Slice c s i b x → i ≤ h → Span s c h 0 x
 | more {k i x y : Nat} {b : Bool} :
   Span s c h k x → Slice c x i b y → i ≤ 12 → Span s c h (k+1) y

theorem paid {c h i x y z : Nat} {b : Bool} (hh : 52 ≤ c) (w : x ≤ z)
    (u : Slice c x i b y) (a : i ≤ h) :
    y ≤ m (many c h z) := by
  refine Nat.le_trans (toll u hh) ?_
  cases b
  · exact Nat.le_trans (widen w a) (free _)
  · exact mm (widen w a)
theorem regular {s c h k x : Nat} (p : Span s c h k x) (hc : 52 ≤ c) :
    x ≤ pay s c h k := by
  induction p with
  | first u a => exact paid hc (Nat.le_refl _) u a
  | more _ u a ih => exact paid hc ih u a
theorem widePay {s t c h k : Nat} (l : s ≤ t) : pay s c h k ≤ pay t c h k := by
  induction k with
  | zero => exact mm (widen l (Nat.le_refl _))
  | succ i ih => exact mm (widen ih (Nat.le_refl _))

def signed (x : Nat) : Prop := 4473933*x+256*268435456 < 2147483647*268435456
theorem extend {x y : Nat} (qx : x ≤ y) (qy : signed y) : signed x := by
  unfold signed at *; omega
theorem twoPart {s h k j v y : Nat}
    (c : Span s 52 h k v) (u : Span v 360 12 j y)
    (ht : signed (pay (pay s 52 h k) 360 12 j)) : signed y :=
  extend (Nat.le_trans (regular u (by decide)) (widePay (regular c (by decide)))) ht

-- Input date accounting: the first two cameras in the short case
-- are *inside* the bill g6b, not a further reserve after that bill.
theorem stillCold (t u : Nat) (a : 148 ≤ t) (b : 101 ≤ u) :
    192 ≤ (t+u+40)-74 := by omega
theorem westCar {n c v d g : Nat} (full : g ≤ 2502) (hc : 259 ≤ c)
  (fee : 738 ≤ v) (hd : 477 ≤ d) (limit : n+v+c+d ≤ g+28) :
    n ≤ 1056 := by omega
theorem longWay {n v d g : Nat} (full : g ≤ 2502)
  (fee : 738 ≤ v) (hd : 477 ≤ d) (limit : n+v+9*37+d ≤ g+28) :
    n ≤ 982 := by omega
theorem atMostThree (a b : Nat) (q : a+b ≤ 8) (w : 5 ≤ b) : a ≤ 3 := by omega
theorem lowerCash (a b : Nat) (idle : 20 ≤ a) (h : b+a ≤ 2502+20) :
    b ≤ 2502 := by omega
theorem firstSix :
    many 52 6 900 = 1218 ∧ 1218 ≤ 1250 ∧ 337 ≤ 1250 := by decide

theorem s0p0b0Check : pay 900 52 12 (0) = 1845 := by decide
theorem s0p0b1Check : pay 900 52 12 (0+1) = 2980 := by rw [pay,s0p0b0Check]; decide
theorem s0p0b2Check : pay 900 52 12 (1+1) = 4343 := by rw [pay,s0p0b1Check]; decide
theorem s0p0b3Check : pay 900 52 12 (2+1) = 5980 := by rw [pay,s0p0b2Check]; decide
theorem s0p0b4Check : pay 900 52 12 (3+1) = 7946 := by rw [pay,s0p0b3Check]; decide
theorem s0p0b5Check : pay 900 52 12 (4+1) = 10307 := by rw [pay,s0p0b4Check]; decide
theorem s0p0b6Check : pay 900 52 12 (5+1) = 13143 := by rw [pay,s0p0b5Check]; decide
theorem s0p0b7Check : pay 900 52 12 (6+1) = 16549 := by rw [pay,s0p0b6Check]; decide
theorem s0p0b8Check : pay 900 52 12 (7+1) = 20640 := by rw [pay,s0p0b7Check]; decide
theorem s0p0b9Check : pay 900 52 12 (8+1) = 25553 := by rw [pay,s0p0b8Check]; decide
theorem s0p0b10Check : pay 900 52 12 (9+1) = 31453 := by rw [pay,s0p0b9Check]; decide
theorem s0p0b11Check : pay 900 52 12 (10+1) = 38539 := by rw [pay,s0p0b10Check]; decide
theorem s0p0b12Check : pay 900 52 12 (11+1) = 47050 := by rw [pay,s0p0b11Check]; decide
theorem s0p0b13Check : pay 900 52 12 (12+1) = 57271 := by rw [pay,s0p0b12Check]; decide
theorem s0p0b14Check : pay 900 52 12 (13+1) = 69547 := by rw [pay,s0p0b13Check]; decide
theorem s0p0b15Check : pay 900 52 12 (14+1) = 84290 := by rw [pay,s0p0b14Check]; decide
theorem s0p0b16Check : pay 900 52 12 (15+1) = 101997 := by rw [pay,s0p0b15Check]; decide
theorem s0p0b17Check : pay 900 52 12 (16+1) = 123277 := by rw [pay,s0p0b16Check]; decide
theorem s0p0b18Check : pay 900 52 12 (17+1) = 148834 := by rw [pay,s0p0b17Check]; decide
theorem s0p0b19Check : pay 900 52 12 (18+1) = 179528 := by rw [pay,s0p0b18Check]; decide
theorem s0p0b20Check : pay 900 52 12 (19+1) = 216392 := by rw [pay,s0p0b19Check]; decide
theorem s0p0b21Check : pay 900 52 12 (20+1) = 260680 := by rw [pay,s0p0b20Check]; decide
theorem s0p0b22Check : pay 900 52 12 (21+1) = 313870 := by rw [pay,s0p0b21Check]; decide
theorem s0p0b23Check : pay 900 52 12 (22+1) = 377765 := by rw [pay,s0p0b22Check]; decide
theorem s0p0b24Check : pay 900 52 12 (23+1) = 454503 := by rw [pay,s0p0b23Check]; decide
theorem s0p0b25Check : pay 900 52 12 (24+1) = 546680 := by rw [pay,s0p0b24Check]; decide
theorem s0p0b26Check : pay 900 52 12 (25+1) = 657399 := by rw [pay,s0p0b25Check]; decide
theorem s0p0b27Check : pay 900 52 12 (26+1) = 790387 := by rw [pay,s0p0b26Check]; decide
theorem s0p0b28Check : pay 900 52 12 (27+1) = 950120 := by rw [pay,s0p0b27Check]; decide
theorem s0p0b29Check : pay 900 52 12 (28+1) = 1141988 := by rw [pay,s0p0b28Check]; decide
theorem s0p0b30Check : pay 900 52 12 (29+1) = 1372450 := by rw [pay,s0p0b29Check]; decide
theorem s0p0b31Check : pay 900 52 12 (30+1) = 1649264 := by rw [pay,s0p0b30Check]; decide
theorem s0p0b32Check : pay 900 52 12 (31+1) = 1981761 := by rw [pay,s0p0b31Check]; decide
theorem s0p0b33Check : pay 900 52 12 (32+1) = 2381133 := by rw [pay,s0p0b32Check]; decide
theorem s0p0b34Check : pay 900 52 12 (33+1) = 2860837 := by rw [pay,s0p0b33Check]; decide
theorem s0p0b35Check : pay 900 52 12 (34+1) = 3437033 := by rw [pay,s0p0b34Check]; decide
theorem s0p0b36Check : pay 900 52 12 (35+1) = 4129131 := by rw [pay,s0p0b35Check]; decide
theorem s0p0b37Check : pay 900 52 12 (36+1) = 4960442 := by rw [pay,s0p0b36Check]; decide
theorem s0p0b38Check : pay 900 52 12 (37+1) = 5958961 := by rw [pay,s0p0b37Check]; decide
theorem s0p0b39Check : pay 900 52 12 (38+1) = 7158327 := by rw [pay,s0p0b38Check]; decide
theorem s0p0b40Check : pay 900 52 12 (39+1) = 8598938 := by rw [pay,s0p0b39Check]; decide
theorem s0p0b41Check : pay 900 52 12 (40+1) = 10329319 := by rw [pay,s0p0b40Check]; decide
theorem s0p0b42Check : pay 900 52 12 (41+1) = 12407761 := by rw [pay,s0p0b41Check]; decide
theorem s0p0b43Check : pay 900 52 12 (42+1) = 14904272 := by rw [pay,s0p0b42Check]; decide
theorem s0p0b44Check : pay 900 52 12 (43+1) = 17902942 := by rw [pay,s0p0b43Check]; decide
theorem s0p0b45Check : pay 900 52 12 (44+1) = 21504777 := by rw [pay,s0p0b44Check]; decide
theorem s0p0b46Check : pay 900 52 12 (45+1) = 25831100 := by rw [pay,s0p0b45Check]; decide
theorem s0p0b47Check : pay 900 52 12 (46+1) = 31027634 := by rw [pay,s0p0b46Check]; decide
theorem s0p0b48Check : pay 900 52 12 (47+1) = 37269420 := by rw [pay,s0p0b47Check]; decide
theorem s0p0b49Check : pay 900 52 12 (48+1) = 44766699 := by rw [pay,s0p0b48Check]; decide
theorem s0p0b50Check : pay 900 52 12 (49+1) = 53772012 := by rw [pay,s0p0b49Check]; decide
theorem s0p0b51Check : pay 900 52 12 (50+1) = 64588690 := by rw [pay,s0p0b50Check]; decide
theorem s0p0b52Check : pay 900 52 12 (51+1) = 77581077 := by rw [pay,s0p0b51Check]; decide
theorem s0p0b53Check : pay 900 52 12 (52+1) = 93186807 := by rw [pay,s0p0b52Check]; decide
theorem s0p0b54Check : pay 900 52 12 (53+1) = 111931537 := by rw [pay,s0p0b53Check]; decide
theorem s0p0b55Check : pay 900 52 12 (54+1) = 134446667 := by rw [pay,s0p0b54Check]; decide
theorem s0p0b56Check : pay 900 52 12 (55+1) = 161490581 := by rw [pay,s0p0b55Check]; decide
theorem s0p0b57Check : pay 900 52 12 (56+1) = 193974220 := by rw [pay,s0p0b56Check]; decide
theorem s0p0b58Check : pay 900 52 12 (57+1) = 232991747 := by rw [pay,s0p0b57Check]; decide
theorem s0p0b59Check : pay 900 52 12 (58+1) = 279857428 := by rw [pay,s0p0b58Check]; decide
theorem s0p0b60Check : pay 900 52 12 (59+1) = 336149860 := by rw [pay,s0p0b59Check]; decide
theorem s0p0b61Check : pay 900 52 12 (60+1) = 403765185 := by rw [pay,s0p0b60Check]; decide
theorem s0p0b62Check : pay 900 52 12 (61+1) = 484980936 := by rw [pay,s0p0b61Check]; decide
theorem s0p0b63Check : pay 900 52 12 (62+1) = 582532762 := by rw [pay,s0p0b62Check]; decide
theorem s0p0b64Check : pay 900 52 12 (63+1) = 699706561 := by rw [pay,s0p0b63Check]; decide
theorem s0p0b65Check : pay 900 52 12 (64+1) = 840449185 := by rw [pay,s0p0b64Check]; decide
theorem s0p0b66Check : pay 900 52 12 (65+1) = 1009501360 := by rw [pay,s0p0b65Check]; decide
theorem s0p0b67Check : pay 900 52 12 (66+1) = 1212557389 := by rw [pay,s0p0b66Check]; decide
theorem s0p0b68Check : pay 900 52 12 (67+1) = 1456456944 := by rw [pay,s0p0b67Check]; decide
theorem s0p0b69Check : pay 900 52 12 (68+1) = 1749415464 := by rw [pay,s0p0b68Check]; decide
theorem s0p0b70Check : pay 900 52 12 (69+1) = 2101300870 := by rw [pay,s0p0b69Check]; decide
theorem s0p0b71Check : pay 900 52 12 (70+1) = 2523965959 := by rw [pay,s0p0b70Check]; decide
theorem s0p0b72Check : pay 900 52 12 (71+1) = 3031647647 := by rw [pay,s0p0b71Check]; decide
theorem s0p0b73Check : pay 900 52 12 (72+1) = 3641446525 := by rw [pay,s0p0b72Check]; decide
theorem s0p0b74Check : pay 900 52 12 (73+1) = 4373902868 := by rw [pay,s0p0b73Check]; decide
theorem s0p0b75Check : pay 900 52 12 (74+1) = 5253688503 := by rw [pay,s0p0b74Check]; decide
theorem s0p0b76Check : pay 900 52 12 (75+1) = 6310437852 := by rw [pay,s0p0b75Check]; decide
theorem s0p0b77Check : pay 900 52 12 (76+1) = 7579746129 := by rw [pay,s0p0b76Check]; decide
theorem s0p0b78Check : pay 900 52 12 (77+1) = 9104368312 := by rw [pay,s0p0b77Check]; decide
theorem s0p0b79Check : pay 900 52 12 (78+1) = 10935659293 := by rw [pay,s0p0b78Check]; decide
theorem s0p0b80Check : pay 900 52 12 (79+1) = 13135303702 := by rw [pay,s0p0b79Check]; decide
theorem s0p0b81Check : pay 900 52 12 (80+1) = 15777393667 := by rw [pay,s0p0b80Check]; decide
theorem s0p0b82Check : pay 900 52 12 (81+1) = 18950924514 := by rw [pay,s0p0b81Check]; decide
theorem s0p0b83Check : pay 900 52 12 (82+1) = 22762792457 := by rw [pay,s0p0b82Check]; decide
theorem s0p0b84Check : pay 900 52 12 (83+1) = 27341395252 := by rw [pay,s0p0b83Check]; decide
theorem s0p0b85Check : pay 900 52 12 (84+1) = 32840957114 := by rw [pay,s0p0b84Check]; decide
theorem s0p0b86Check : pay 900 52 12 (85+1) = 39446723549 := by rw [pay,s0p0b85Check]; decide
theorem s0p0b87Check : pay 900 52 12 (86+1) = 47381201114 := by rw [pay,s0p0b86Check]; decide
theorem s0p0b88Check : pay 900 52 12 (87+1) = 56911652250 := by rw [pay,s0p0b87Check]; decide
theorem s0p0b89Check : pay 900 52 12 (88+1) = 68359097668 := by rw [pay,s0p0b88Check]; decide
theorem s0p0b90Check : pay 900 52 12 (89+1) = 82109129510 := by rw [pay,s0p0b89Check]; decide
theorem s0p0b91Check : pay 900 52 12 (90+1) = 98624899517 := by rw [pay,s0p0b90Check]; decide
theorem sector0 {x : Nat} (q : Span 900 52 12 91 x) :
    signed x := by
  have t := regular q (by decide)
  rw [s0p0b91Check] at t
  exact extend t (by unfold signed; decide)
theorem s1p0b0Check : pay 1250 52 8 (0) = 2011 := by decide
theorem s1p0b1Check : pay 1250 52 8 (0+1) = 3180 := by rw [pay,s1p0b0Check]; decide
theorem s1p0b2Check : pay 1250 52 8 (1+1) = 4584 := by rw [pay,s1p0b1Check]; decide
theorem s1p0b3Check : pay 1250 52 8 (2+1) = 6270 := by rw [pay,s1p0b2Check]; decide
theorem s1p0b4Check : pay 1250 52 8 (3+1) = 8295 := by rw [pay,s1p0b3Check]; decide
theorem s1p0b5Check : pay 1250 52 8 (4+1) = 10727 := by rw [pay,s1p0b4Check]; decide
theorem s1p0b6Check : pay 1250 52 8 (5+1) = 13647 := by rw [pay,s1p0b5Check]; decide
theorem s1p0b7Check : pay 1250 52 8 (6+1) = 17154 := by rw [pay,s1p0b6Check]; decide
theorem s1p0b8Check : pay 1250 52 8 (7+1) = 21366 := by rw [pay,s1p0b7Check]; decide
theorem s1p0b9Check : pay 1250 52 8 (8+1) = 26425 := by rw [pay,s1p0b8Check]; decide
theorem s1p0b10Check : pay 1250 52 8 (9+1) = 32501 := by rw [pay,s1p0b9Check]; decide
theorem s1p0b11Check : pay 1250 52 8 (10+1) = 39798 := by rw [pay,s1p0b10Check]; decide
theorem s1p0b12Check : pay 1250 52 8 (11+1) = 48562 := by rw [pay,s1p0b11Check]; decide
theorem s1p0b13Check : pay 1250 52 8 (12+1) = 59087 := by rw [pay,s1p0b12Check]; decide
theorem s1p0b14Check : pay 1250 52 8 (13+1) = 71728 := by rw [pay,s1p0b13Check]; decide
theorem s1p0b15Check : pay 1250 52 8 (14+1) = 86910 := by rw [pay,s1p0b14Check]; decide
theorem s1p0b16Check : pay 1250 52 8 (15+1) = 105143 := by rw [pay,s1p0b15Check]; decide
theorem s1p0b17Check : pay 1250 52 8 (16+1) = 127055 := by rw [pay,s1p0b16Check]; decide
theorem s1p0b18Check : pay 1250 52 8 (17+1) = 153372 := by rw [pay,s1p0b17Check]; decide
theorem s1p0b19Check : pay 1250 52 8 (18+1) = 184979 := by rw [pay,s1p0b18Check]; decide
theorem s1p0b20Check : pay 1250 52 8 (19+1) = 222939 := by rw [pay,s1p0b19Check]; decide
theorem s1p0b21Check : pay 1250 52 8 (20+1) = 268543 := by rw [pay,s1p0b20Check]; decide
theorem s1p0b22Check : pay 1250 52 8 (21+1) = 323313 := by rw [pay,s1p0b21Check]; decide
theorem s1p0b23Check : pay 1250 52 8 (22+1) = 389106 := by rw [pay,s1p0b22Check]; decide
theorem s1p0b24Check : pay 1250 52 8 (23+1) = 468124 := by rw [pay,s1p0b23Check]; decide
theorem s1p0b25Check : pay 1250 52 8 (24+1) = 563039 := by rw [pay,s1p0b24Check]; decide
theorem s1p0b26Check : pay 1250 52 8 (25+1) = 677046 := by rw [pay,s1p0b25Check]; decide
theorem s1p0b27Check : pay 1250 52 8 (26+1) = 813983 := by rw [pay,s1p0b26Check]; decide
theorem s1p0b28Check : pay 1250 52 8 (27+1) = 978473 := by rw [pay,s1p0b27Check]; decide
theorem s1p0b29Check : pay 1250 52 8 (28+1) = 1176040 := by rw [pay,s1p0b28Check]; decide
theorem s1p0b30Check : pay 1250 52 8 (29+1) = 1413347 := by rw [pay,s1p0b29Check]; decide
theorem s1p0b31Check : pay 1250 52 8 (30+1) = 1698396 := by rw [pay,s1p0b30Check]; decide
theorem s1p0b32Check : pay 1250 52 8 (31+1) = 2040769 := by rw [pay,s1p0b31Check]; decide
theorem s1p0b33Check : pay 1250 52 8 (32+1) = 2452016 := by rw [pay,s1p0b32Check]; decide
theorem s1p0b34Check : pay 1250 52 8 (33+1) = 2945981 := by rw [pay,s1p0b33Check]; decide
theorem s1p0b35Check : pay 1250 52 8 (34+1) = 3539305 := by rw [pay,s1p0b34Check]; decide
theorem s1p0b36Check : pay 1250 52 8 (35+1) = 4251974 := by rw [pay,s1p0b35Check]; decide
theorem s1p0b37Check : pay 1250 52 8 (36+1) = 5107990 := by rw [pay,s1p0b36Check]; decide
theorem s1p0b38Check : pay 1250 52 8 (37+1) = 6136195 := by rw [pay,s1p0b37Check]; decide
theorem s1p0b39Check : pay 1250 52 8 (38+1) = 7371214 := by rw [pay,s1p0b38Check]; decide
theorem s1p0b40Check : pay 1250 52 8 (39+1) = 8854644 := by rw [pay,s1p0b39Check]; decide
theorem s1p0b41Check : pay 1250 52 8 (40+1) = 10636460 := by rw [pay,s1p0b40Check]; decide
theorem s1p0b42Check : pay 1250 52 8 (41+1) = 12776680 := by rw [pay,s1p0b41Check]; decide
theorem s1p0b43Check : pay 1250 52 8 (42+1) = 15347387 := by rw [pay,s1p0b42Check]; decide
theorem s1p0b44Check : pay 1250 52 8 (43+1) = 18435181 := by rw [pay,s1p0b43Check]; decide
theorem s1p0b45Check : pay 1250 52 8 (44+1) = 22144069 := by rw [pay,s1p0b44Check]; decide
theorem s1p0b46Check : pay 1250 52 8 (45+1) = 26598976 := by rw [pay,s1p0b45Check]; decide
theorem s1p0b47Check : pay 1250 52 8 (46+1) = 31949963 := by rw [pay,s1p0b46Check]; decide
theorem s1p0b48Check : pay 1250 52 8 (47+1) = 38377267 := by rw [pay,s1p0b47Check]; decide
theorem s1p0b49Check : pay 1250 52 8 (48+1) = 46097382 := by rw [pay,s1p0b48Check]; decide
theorem s1p0b50Check : pay 1250 52 8 (49+1) = 55370357 := by rw [pay,s1p0b49Check]; decide
theorem s1p0b51Check : pay 1250 52 8 (50+1) = 66508533 := by rw [pay,s1p0b50Check]; decide
theorem s1p0b52Check : pay 1250 52 8 (51+1) = 79887096 := by rw [pay,s1p0b51Check]; decide
theorem s1p0b53Check : pay 1250 52 8 (52+1) = 95956667 := by rw [pay,s1p0b52Check]; decide
theorem s1p0b54Check : pay 1250 52 8 (53+1) = 115258543 := by rw [pay,s1p0b53Check]; decide
theorem s1p0b55Check : pay 1250 52 8 (54+1) = 138442877 := by rw [pay,s1p0b54Check]; decide
theorem s1p0b56Check : pay 1250 52 8 (55+1) = 166290606 := by rw [pay,s1p0b55Check]; decide
theorem s1p0b57Check : pay 1250 52 8 (56+1) = 199739742 := by rw [pay,s1p0b56Check]; decide
theorem s1p0b58Check : pay 1250 52 8 (57+1) = 239916975 := by rw [pay,s1p0b57Check]; decide
theorem s1p0b59Check : pay 1250 52 8 (58+1) = 288175626 := by rw [pay,s1p0b58Check]; decide
theorem s1p0b60Check : pay 1250 52 8 (59+1) = 346141216 := by rw [pay,s1p0b59Check]; decide
theorem s1p0b61Check : pay 1250 52 8 (60+1) = 415766245 := by rw [pay,s1p0b60Check]; decide
theorem s1p0b62Check : pay 1250 52 8 (61+1) = 499395939 := by rw [pay,s1p0b61Check]; decide
theorem s1p0b63Check : pay 1250 52 8 (62+1) = 599847259 := by rw [pay,s1p0b62Check]; decide
theorem s1p0b64Check : pay 1250 52 8 (63+1) = 720503769 := by rw [pay,s1p0b63Check]; decide
theorem s1p0b65Check : pay 1250 52 8 (64+1) = 865429629 := by rw [pay,s1p0b64Check]; decide
theorem s1p0b66Check : pay 1250 52 8 (65+1) = 1039506474 := by rw [pay,s1p0b65Check]; decide
theorem s1p0b67Check : pay 1250 52 8 (66+1) = 1248597856 := by rw [pay,s1p0b66Check]; decide
theorem s1p0b68Check : pay 1250 52 8 (67+1) = 1499746740 := by rw [pay,s1p0b67Check]; decide
theorem s1p0b69Check : pay 1250 52 8 (68+1) = 1801412747 := by rw [pay,s1p0b68Check]; decide
theorem s1p0b70Check : pay 1250 52 8 (69+1) = 2163757101 := by rw [pay,s1p0b69Check]; decide
theorem s1p0b71Check : pay 1250 52 8 (70+1) = 2598984893 := by rw [pay,s1p0b70Check]; decide
theorem s1p0b72Check : pay 1250 52 8 (71+1) = 3121756200 := by rw [pay,s1p0b71Check]; decide
theorem s1p0b73Check : pay 1250 52 8 (72+1) = 3749679886 := by rw [pay,s1p0b72Check]; decide
theorem s1p0b74Check : pay 1250 52 8 (73+1) = 4503906733 := by rw [pay,s1p0b73Check]; decide
theorem s1p0b75Check : pay 1250 52 8 (74+1) = 5409841883 := by rw [pay,s1p0b74Check]; decide
theorem s1p0b76Check : pay 1250 52 8 (75+1) = 6498000568 := by rw [pay,s1p0b75Check]; decide
theorem s1p0b77Check : pay 1250 52 8 (76+1) = 7805035983 := by rw [pay,s1p0b76Check]; decide
theorem s1p0b78Check : pay 1250 52 8 (77+1) = 9374973897 := by rw [pay,s1p0b77Check]; decide
theorem s1p0b79Check : pay 1250 52 8 (78+1) = 11260695604 := by rw [pay,s1p0b78Check]; decide
theorem s1p0b80Check : pay 1250 52 8 (79+1) = 13525719158 := by rw [pay,s1p0b79Check]; decide
theorem s1p0b81Check : pay 1250 52 8 (80+1) = 16246338900 := by rw [pay,s1p0b80Check]; decide
theorem s1p0b82Check : pay 1250 52 8 (81+1) = 19514195328 := by rw [pay,s1p0b81Check]; decide
theorem s1p0b83Check : pay 1250 52 8 (82+1) = 23439361884 := by rw [pay,s1p0b82Check]; decide
theorem s1p0b84Check : pay 1250 52 8 (83+1) = 28154052646 := by rw [pay,s1p0b83Check]; decide
theorem s1p0b85Check : pay 1250 52 8 (84+1) = 33817075770 := by rw [pay,s1p0b84Check]; decide
theorem s1p0b86Check : pay 1250 52 8 (85+1) = 40619182742 := by rw [pay,s1p0b85Check]; decide
theorem s1p0b87Check : pay 1250 52 8 (86+1) = 48789493590 := by rw [pay,s1p0b86Check]; decide
theorem s1p0b88Check : pay 1250 52 8 (87+1) = 58603214486 := by rw [pay,s1p0b87Check]; decide
theorem s1p0b89Check : pay 1250 52 8 (88+1) = 70390907715 := by rw [pay,s1p0b88Check]; decide
theorem sector1 {x : Nat} (q : Span 1250 52 8 89 x) :
    signed x := by
  have t := regular q (by decide)
  rw [s1p0b89Check] at t
  exact extend t (by unfold signed; decide)
theorem s2p0b0Check : pay 7000 52 9 (0) = 8980 := by decide
theorem s2p0b1Check : pay 7000 52 9 (0+1) = 11549 := by rw [pay,s2p0b0Check]; decide
theorem s2p0b2Check : pay 7000 52 9 (1+1) = 14635 := by rw [pay,s2p0b1Check]; decide
theorem s2p0b3Check : pay 7000 52 9 (2+1) = 18341 := by rw [pay,s2p0b2Check]; decide
theorem s2p0b4Check : pay 7000 52 9 (3+1) = 22792 := by rw [pay,s2p0b3Check]; decide
theorem s2p0b5Check : pay 7000 52 9 (4+1) = 28138 := by rw [pay,s2p0b4Check]; decide
theorem s2p0b6Check : pay 7000 52 9 (5+1) = 34558 := by rw [pay,s2p0b5Check]; decide
theorem s2p0b7Check : pay 7000 52 9 (6+1) = 42268 := by rw [pay,s2p0b6Check]; decide
theorem s2p0b8Check : pay 7000 52 9 (7+1) = 51528 := by rw [pay,s2p0b7Check]; decide
theorem s2p0b9Check : pay 7000 52 9 (8+1) = 62649 := by rw [pay,s2p0b8Check]; decide
theorem s2p0b10Check : pay 7000 52 9 (9+1) = 76006 := by rw [pay,s2p0b9Check]; decide
theorem s2p0b11Check : pay 7000 52 9 (10+1) = 92048 := by rw [pay,s2p0b10Check]; decide
theorem s2p0b12Check : pay 7000 52 9 (11+1) = 111314 := by rw [pay,s2p0b11Check]; decide
theorem s2p0b13Check : pay 7000 52 9 (12+1) = 134467 := by rw [pay,s2p0b12Check]; decide
theorem s2p0b14Check : pay 7000 52 9 (13+1) = 162274 := by rw [pay,s2p0b13Check]; decide
theorem s2p0b15Check : pay 7000 52 9 (14+1) = 195670 := by rw [pay,s2p0b14Check]; decide
theorem s2p0b16Check : pay 7000 52 9 (15+1) = 235778 := by rw [pay,s2p0b15Check]; decide
theorem s2p0b17Check : pay 7000 52 9 (16+1) = 283963 := by rw [pay,s2p0b16Check]; decide
theorem s2p0b18Check : pay 7000 52 9 (17+1) = 341833 := by rw [pay,s2p0b17Check]; decide
theorem s2p0b19Check : pay 7000 52 9 (18+1) = 411349 := by rw [pay,s2p0b18Check]; decide
theorem s2p0b20Check : pay 7000 52 9 (19+1) = 494852 := by rw [pay,s2p0b19Check]; decide
theorem s2p0b21Check : pay 7000 52 9 (20+1) = 595139 := by rw [pay,s2p0b20Check]; decide
theorem s2p0b22Check : pay 7000 52 9 (21+1) = 715598 := by rw [pay,s2p0b21Check]; decide
theorem s2p0b23Check : pay 7000 52 9 (22+1) = 860298 := by rw [pay,s2p0b22Check]; decide
theorem s2p0b24Check : pay 7000 52 9 (23+1) = 1034098 := by rw [pay,s2p0b23Check]; decide
theorem s2p0b25Check : pay 7000 52 9 (24+1) = 1242860 := by rw [pay,s2p0b24Check]; decide
theorem s2p0b26Check : pay 7000 52 9 (25+1) = 1493612 := by rw [pay,s2p0b25Check]; decide
theorem s2p0b27Check : pay 7000 52 9 (26+1) = 1794794 := by rw [pay,s2p0b26Check]; decide
theorem s2p0b28Check : pay 7000 52 9 (27+1) = 2156557 := by rw [pay,s2p0b27Check]; decide
theorem s2p0b29Check : pay 7000 52 9 (28+1) = 2591092 := by rw [pay,s2p0b28Check]; decide
theorem s2p0b30Check : pay 7000 52 9 (29+1) = 3113026 := by rw [pay,s2p0b29Check]; decide
theorem s2p0b31Check : pay 7000 52 9 (30+1) = 3739955 := by rw [pay,s2p0b30Check]; decide
theorem s2p0b32Check : pay 7000 52 9 (31+1) = 4492984 := by rw [pay,s2p0b31Check]; decide
theorem s2p0b33Check : pay 7000 52 9 (32+1) = 5397472 := by rw [pay,s2p0b32Check]; decide
theorem s2p0b34Check : pay 7000 52 9 (33+1) = 6483892 := by rw [pay,s2p0b33Check]; decide
theorem s2p0b35Check : pay 7000 52 9 (34+1) = 7788841 := by rw [pay,s2p0b34Check]; decide
theorem s2p0b36Check : pay 7000 52 9 (35+1) = 9356272 := by rw [pay,s2p0b35Check]; decide
theorem s2p0b37Check : pay 7000 52 9 (36+1) = 11238987 := by rw [pay,s2p0b36Check]; decide
theorem s2p0b38Check : pay 7000 52 9 (37+1) = 13500402 := by rw [pay,s2p0b37Check]; decide
theorem s2p0b39Check : pay 7000 52 9 (38+1) = 16216693 := by rw [pay,s2p0b38Check]; decide
theorem s2p0b40Check : pay 7000 52 9 (39+1) = 19479347 := by rw [pay,s2p0b39Check]; decide
theorem s2p0b41Check : pay 7000 52 9 (40+1) = 23398256 := by rw [pay,s2p0b40Check]; decide
theorem s2p0b42Check : pay 7000 52 9 (41+1) = 28105434 := by rw [pay,s2p0b41Check]; decide
theorem s2p0b43Check : pay 7000 52 9 (42+1) = 33759440 := by rw [pay,s2p0b42Check]; decide
theorem s2p0b44Check : pay 7000 52 9 (43+1) = 40550709 := by rw [pay,s2p0b43Check]; decide
theorem s2p0b45Check : pay 7000 52 9 (44+1) = 48708003 := by rw [pay,s2p0b44Check]; decide
theorem s2p0b46Check : pay 7000 52 9 (45+1) = 58506095 := by rw [pay,s2p0b45Check]; decide
theorem s2p0b47Check : pay 7000 52 9 (46+1) = 70275015 := by rw [pay,s2p0b46Check]; decide
theorem s2p0b48Check : pay 7000 52 9 (47+1) = 84411175 := by rw [pay,s2p0b47Check]; decide
theorem s2p0b49Check : pay 7000 52 9 (48+1) = 101390749 := by rw [pay,s2p0b48Check]; decide
theorem s2p0b50Check : pay 7000 52 9 (49+1) = 121785657 := by rw [pay,s2p0b49Check]; decide
theorem s2p0b51Check : pay 7000 52 9 (50+1) = 146282878 := by rw [pay,s2p0b50Check]; decide
theorem s2p0b52Check : pay 7000 52 9 (51+1) = 175707571 := by rw [pay,s2p0b51Check]; decide
theorem s2p0b53Check : pay 7000 52 9 (52+1) = 211050879 := by rw [pay,s2p0b52Check]; decide
theorem s2p0b54Check : pay 7000 52 9 (53+1) = 253503279 := by rw [pay,s2p0b53Check]; decide
theorem s2p0b55Check : pay 7000 52 9 (54+1) = 304494737 := by rw [pay,s2p0b54Check]; decide
theorem s2p0b56Check : pay 7000 52 9 (55+1) = 365742826 := by rw [pay,s2p0b55Check]; decide
theorem s2p0b57Check : pay 7000 52 9 (56+1) = 439310603 := by rw [pay,s2p0b56Check]; decide
theorem s2p0b58Check : pay 7000 52 9 (57+1) = 527676110 := by rw [pay,s2p0b57Check]; decide
theorem s2p0b59Check : pay 7000 52 9 (58+1) = 633815819 := by rw [pay,s2p0b58Check]; decide
theorem s2p0b60Check : pay 7000 52 9 (59+1) = 761304906 := by rw [pay,s2p0b59Check]; decide
theorem s2p0b61Check : pay 7000 52 9 (60+1) = 914437675 := by rw [pay,s2p0b60Check]; decide
theorem s2p0b62Check : pay 7000 52 9 (61+1) = 1098372201 := by rw [pay,s2p0b61Check]; decide
theorem s2p0b63Check : pay 7000 52 9 (62+1) = 1319304076 := by rw [pay,s2p0b62Check]; decide
theorem s2p0b64Check : pay 7000 52 9 (63+1) = 1584675102 := by rw [pay,s2p0b63Check]; decide
theorem s2p0b65Check : pay 7000 52 9 (64+1) = 1903423951 := by rw [pay,s2p0b64Check]; decide
theorem s2p0b66Check : pay 7000 52 9 (65+1) = 2286287260 := by rw [pay,s2p0b65Check]; decide
theorem s2p0b67Check : pay 7000 52 9 (66+1) = 2746161275 := by rw [pay,s2p0b66Check]; decide
theorem s2p0b68Check : pay 7000 52 9 (67+1) = 3298536246 := by rw [pay,s2p0b67Check]; decide
theorem s2p0b69Check : pay 7000 52 9 (68+1) = 3962018201 := by rw [pay,s2p0b68Check]; decide
theorem s2p0b70Check : pay 7000 52 9 (69+1) = 4758955654 := by rw [pay,s2p0b69Check]; decide
theorem s2p0b71Check : pay 7000 52 9 (70+1) = 5716192395 := by rw [pay,s2p0b70Check]; decide
theorem s2p0b72Check : pay 7000 52 9 (71+1) = 6865971687 := by rw [pay,s2p0b71Check]; decide
theorem s2p0b73Check : pay 7000 52 9 (72+1) = 8247022332 := by rw [pay,s2p0b72Check]; decide
theorem s2p0b74Check : pay 7000 52 9 (73+1) = 9905863205 := by rw [pay,s2p0b73Check]; decide
theorem s2p0b75Check : pay 7000 52 9 (74+1) = 11898370177 := by rw [pay,s2p0b74Check]; decide
theorem s2p0b76Check : pay 7000 52 9 (75+1) = 14291658227 := by rw [pay,s2p0b75Check]; decide
theorem s2p0b77Check : pay 7000 52 9 (76+1) = 17166342116 := by rw [pay,s2p0b76Check]; decide
theorem s2p0b78Check : pay 7000 52 9 (77+1) = 20619251789 := by rw [pay,s2p0b77Check]; decide
theorem s2p0b79Check : pay 7000 52 9 (78+1) = 24766693965 := by rw [pay,s2p0b78Check]; decide
theorem s2p0b80Check : pay 7000 52 9 (79+1) = 29748369780 := by rw [pay,s2p0b79Check]; decide
theorem s2p0b81Check : pay 7000 52 9 (80+1) = 35732080433 := by rw [pay,s2p0b80Check]; decide
theorem s2p0b82Check : pay 7000 52 9 (81+1) = 42919379347 := by rw [pay,s2p0b81Check]; decide
theorem s2p0b83Check : pay 7000 52 9 (82+1) = 51552361234 := by rw [pay,s2p0b82Check]; decide
theorem s2p0b84Check : pay 7000 52 9 (83+1) = 61921816735 := by rw [pay,s2p0b83Check]; decide
theorem s2p0b85Check : pay 7000 52 9 (84+1) = 74377027319 := by rw [pay,s2p0b84Check]; decide
theorem sector2 {x : Nat} (q : Span 7000 52 9 85 x) :
    signed x := by
  have t := regular q (by decide)
  rw [s2p0b85Check] at t
  exact extend t (by unfold signed; decide)
theorem s3p0b0Check : pay 1250 360 10 (0) = 5837 := by decide
theorem s3p0b1Check : pay 1250 360 10 (0+1) = 12213 := by rw [pay,s3p0b0Check]; decide
theorem s3p0b2Check : pay 1250 360 10 (1+1) = 19871 := by rw [pay,s3p0b1Check]; decide
theorem s3p0b3Check : pay 1250 360 10 (2+1) = 29068 := by rw [pay,s3p0b2Check]; decide
theorem s3p0b4Check : pay 1250 360 10 (3+1) = 40114 := by rw [pay,s3p0b3Check]; decide
theorem s3p0b5Check : pay 1250 360 10 (4+1) = 53380 := by rw [pay,s3p0b4Check]; decide
theorem s3p0b6Check : pay 1250 360 10 (5+1) = 69313 := by rw [pay,s3p0b5Check]; decide
theorem s3p0b7Check : pay 1250 360 10 (6+1) = 88448 := by rw [pay,s3p0b6Check]; decide
theorem s3p0b8Check : pay 1250 360 10 (7+1) = 111429 := by rw [pay,s3p0b7Check]; decide
theorem s3p0b9Check : pay 1250 360 10 (8+1) = 139044 := by rw [pay,s3p0b8Check]; decide
theorem s3p0b10Check : pay 1250 360 10 (9+1) = 172209 := by rw [pay,s3p0b9Check]; decide
theorem s3p0b11Check : pay 1250 360 10 (10+1) = 212041 := by rw [pay,s3p0b10Check]; decide
theorem s3p0b12Check : pay 1250 360 10 (11+1) = 259893 := by rw [pay,s3p0b11Check]; decide
theorem s3p0b13Check : pay 1250 360 10 (12+1) = 317364 := by rw [pay,s3p0b12Check]; decide
theorem s3p0b14Check : pay 1250 360 10 (13+1) = 386401 := by rw [pay,s3p0b13Check]; decide
theorem s3p0b15Check : pay 1250 360 10 (14+1) = 469314 := by rw [pay,s3p0b14Check]; decide
theorem s3p0b16Check : pay 1250 360 10 (15+1) = 568907 := by rw [pay,s3p0b15Check]; decide
theorem s3p0b17Check : pay 1250 360 10 (16+1) = 688533 := by rw [pay,s3p0b16Check]; decide
theorem s3p0b18Check : pay 1250 360 10 (17+1) = 832218 := by rw [pay,s3p0b17Check]; decide
theorem s3p0b19Check : pay 1250 360 10 (18+1) = 1004812 := by rw [pay,s3p0b18Check]; decide
theorem s3p0b20Check : pay 1250 360 10 (19+1) = 1212127 := by rw [pay,s3p0b19Check]; decide
theorem s3p0b21Check : pay 1250 360 10 (20+1) = 1461141 := by rw [pay,s3p0b20Check]; decide
theorem s3p0b22Check : pay 1250 360 10 (21+1) = 1760235 := by rw [pay,s3p0b21Check]; decide
theorem s3p0b23Check : pay 1250 360 10 (22+1) = 2119490 := by rw [pay,s3p0b22Check]; decide
theorem s3p0b24Check : pay 1250 360 10 (23+1) = 2551013 := by rw [pay,s3p0b23Check]; decide
theorem s3p0b25Check : pay 1250 360 10 (24+1) = 3069330 := by rw [pay,s3p0b24Check]; decide
theorem s3p0b26Check : pay 1250 360 10 (25+1) = 3691901 := by rw [pay,s3p0b25Check]; decide
theorem s3p0b27Check : pay 1250 360 10 (26+1) = 4439695 := by rw [pay,s3p0b26Check]; decide
theorem s3p0b28Check : pay 1250 360 10 (27+1) = 5337911 := by rw [pay,s3p0b27Check]; decide
theorem s3p0b29Check : pay 1250 360 10 (28+1) = 6416798 := by rw [pay,s3p0b28Check]; decide
theorem s3p0b30Check : pay 1250 360 10 (29+1) = 7712700 := by rw [pay,s3p0b29Check]; decide
theorem s3p0b31Check : pay 1250 360 10 (30+1) = 9269266 := by rw [pay,s3p0b30Check]; decide
theorem s3p0b32Check : pay 1250 360 10 (31+1) = 11138918 := by rw [pay,s3p0b31Check]; decide
theorem s3p0b33Check : pay 1250 360 10 (32+1) = 13384643 := by rw [pay,s3p0b32Check]; decide
theorem s3p0b34Check : pay 1250 360 10 (33+1) = 16082076 := by rw [pay,s3p0b33Check]; decide
theorem s3p0b35Check : pay 1250 360 10 (34+1) = 19322082 := by rw [pay,s3p0b34Check]; decide
theorem s3p0b36Check : pay 1250 360 10 (35+1) = 23213805 := by rw [pay,s3p0b35Check]; decide
theorem s3p0b37Check : pay 1250 360 10 (36+1) = 27888327 := by rw [pay,s3p0b36Check]; decide
theorem s3p0b38Check : pay 1250 360 10 (37+1) = 33503090 := by rw [pay,s3p0b37Check]; decide
theorem s3p0b39Check : pay 1250 360 10 (38+1) = 40247242 := by rw [pay,s3p0b38Check]; decide
theorem s3p0b40Check : pay 1250 360 10 (39+1) = 48347934 := by rw [pay,s3p0b39Check]; decide
theorem s3p0b41Check : pay 1250 360 10 (40+1) = 58078033 := by rw [pay,s3p0b40Check]; decide
theorem s3p0b42Check : pay 1250 360 10 (41+1) = 69765280 := by rw [pay,s3p0b41Check]; decide
theorem s3p0b43Check : pay 1250 360 10 (42+1) = 83803350 := by rw [pay,s3p0b42Check]; decide
theorem s3p0b44Check : pay 1250 360 10 (43+1) = 100665104 := by rw [pay,s3p0b43Check]; decide
theorem s3p0b45Check : pay 1250 360 10 (44+1) = 120918492 := by rw [pay,s3p0b44Check]; decide
theorem s3p0b46Check : pay 1250 360 10 (45+1) = 145245736 := by rw [pay,s3p0b45Check]; decide
theorem s3p0b47Check : pay 1250 360 10 (46+1) = 174466258 := by rw [pay,s3p0b46Check]; decide
theorem s3p0b48Check : pay 1250 360 10 (47+1) = 209564314 := by rw [pay,s3p0b47Check]; decide
theorem s3p0b49Check : pay 1250 360 10 (48+1) = 251722137 := by rw [pay,s3p0b48Check]; decide
theorem s3p0b50Check : pay 1250 360 10 (49+1) = 302359765 := by rw [pay,s3p0b49Check]; decide
theorem s3p0b51Check : pay 1250 360 10 (50+1) = 363182848 := by rw [pay,s3p0b50Check]; decide
theorem s3p0b52Check : pay 1250 360 10 (51+1) = 436240142 := by rw [pay,s3p0b51Check]; decide
theorem s3p0b53Check : pay 1250 360 10 (52+1) = 523992479 := by rw [pay,s3p0b52Check]; decide
theorem s3p0b54Check : pay 1250 360 10 (53+1) = 629395687 := by rw [pay,s3p0b53Check]; decide
theorem s3p0b55Check : pay 1250 360 10 (54+1) = 756000131 := by rw [pay,s3p0b54Check]; decide
theorem s3p0b56Check : pay 1250 360 10 (55+1) = 908070315 := by rw [pay,s3p0b55Check]; decide
theorem s3p0b57Check : pay 1250 360 10 (56+1) = 1090728522 := by rw [pay,s3p0b56Check]; decide
theorem s3p0b58Check : pay 1250 360 10 (57+1) = 1310127356 := by rw [pay,s3p0b57Check]; decide
theorem s3p0b59Check : pay 1250 360 10 (58+1) = 1573656977 := by rw [pay,s3p0b58Check]; decide
theorem s3p0b60Check : pay 1250 360 10 (59+1) = 1890194034 := by rw [pay,s3p0b59Check]; decide
theorem s3p0b61Check : pay 1250 360 10 (60+1) = 2270400661 := by rw [pay,s3p0b60Check]; decide
theorem s3p0b62Check : pay 1250 360 10 (61+1) = 2727083619 := by rw [pay,s3p0b61Check]; decide
theorem s3p0b63Check : pay 1250 360 10 (62+1) = 3275625671 := by rw [pay,s3p0b62Check]; decide
theorem s3p0b64Check : pay 1250 360 10 (63+1) = 3934503735 := by rw [pay,s3p0b63Check]; decide
theorem s3p0b65Check : pay 1250 360 10 (64+1) = 4725911256 := by rw [pay,s3p0b64Check]; decide
theorem s3p0b66Check : pay 1250 360 10 (65+1) = 5676505751 := by rw [pay,s3p0b65Check]; decide
theorem s3p0b67Check : pay 1250 360 10 (66+1) = 6818306747 := by rw [pay,s3p0b66Check]; decide
theorem s3p0b68Check : pay 1250 360 10 (67+1) = 8189774308 := by rw [pay,s3p0b67Check]; decide
theorem s3p0b69Check : pay 1250 360 10 (68+1) = 9837104515 := by rw [pay,s3p0b68Check]; decide
theorem s3p0b70Check : pay 1250 360 10 (69+1) = 11815785518 := by rw [pay,s3p0b69Check]; decide
theorem s3p0b71Check : pay 1250 360 10 (70+1) = 14192466588 := by rw [pay,s3p0b70Check]; decide
theorem s3p0b72Check : pay 1250 360 10 (71+1) = 17047203099 := by rw [pay,s3p0b71Check]; decide
theorem s3p0b73Check : pay 1250 360 10 (72+1) = 20476153096 := by rw [pay,s3p0b72Check]; decide
theorem s3p0b74Check : pay 1250 360 10 (73+1) = 24594816248 := by rw [pay,s3p0b73Check]; decide
theorem s3p0b75Check : pay 1250 360 10 (74+1) = 29541924311 := by rw [pay,s3p0b74Check]; decide
theorem s3p0b76Check : pay 1250 360 10 (75+1) = 35484114110 := by rw [pay,s3p0b75Check]; decide
theorem s3p0b77Check : pay 1250 360 10 (76+1) = 42621540495 := by rw [pay,s3p0b76Check]; decide
theorem s3p0b78Check : pay 1250 360 10 (77+1) = 51194618286 := by rw [pay,s3p0b77Check]; decide
theorem s3p0b79Check : pay 1250 360 10 (78+1) = 61492120333 := by rw [pay,s3p0b78Check]; decide
theorem s3p0b80Check : pay 1250 360 10 (79+1) = 73860904447 := by rw [pay,s3p0b79Check]; decide
theorem s3p0b81Check : pay 1250 360 10 (80+1) = 88717596856 := by rw [pay,s3p0b80Check]; decide
theorem s3p0b82Check : pay 1250 360 10 (81+1) = 106562625702 := by rw [pay,s3p0b81Check]; decide
theorem s3p0b83Check : pay 1250 360 10 (82+1) = 127997077314 := by rw [pay,s3p0b82Check]; decide
theorem sector3 {x : Nat} (q : Span 1250 360 10 83 x) :
    signed x := by
  have t := regular q (by decide)
  rw [s3p0b83Check] at t
  exact extend t (by unfold signed; decide)
theorem s4p0b0Check : pay 7000 52 12 (0) = 9171 := by decide
theorem s4p0b1Check : pay 7000 52 12 (0+1) = 11779 := by rw [pay,s4p0b0Check]; decide
theorem s4p0b2Check : pay 7000 52 12 (1+1) = 14911 := by rw [pay,s4p0b1Check]; decide
theorem s4p0b3Check : pay 7000 52 12 (2+1) = 18672 := by rw [pay,s4p0b2Check]; decide
theorem s4p0b4Check : pay 7000 52 12 (3+1) = 23189 := by rw [pay,s4p0b3Check]; decide
theorem s4p0b5Check : pay 7000 52 12 (4+1) = 28614 := by rw [pay,s4p0b4Check]; decide
theorem s4p0b6Check : pay 7000 52 12 (5+1) = 35130 := by rw [pay,s4p0b5Check]; decide
theorem s4p0b7Check : pay 7000 52 12 (6+1) = 42955 := by rw [pay,s4p0b6Check]; decide
theorem s4p0b8Check : pay 7000 52 12 (7+1) = 52353 := by rw [pay,s4p0b7Check]; decide
theorem s4p0b9Check : pay 7000 52 12 (8+1) = 63640 := by rw [pay,s4p0b8Check]; decide
theorem s4p0b10Check : pay 7000 52 12 (9+1) = 77196 := by rw [pay,s4p0b9Check]; decide
theorem s4p0b11Check : pay 7000 52 12 (10+1) = 93477 := by rw [pay,s4p0b10Check]; decide
theorem s4p0b12Check : pay 7000 52 12 (11+1) = 113030 := by rw [pay,s4p0b11Check]; decide
theorem s4p0b13Check : pay 7000 52 12 (12+1) = 136528 := by rw [pay,s4p0b12Check]; decide
theorem s4p0b14Check : pay 7000 52 12 (13+1) = 164749 := by rw [pay,s4p0b13Check]; decide
theorem s4p0b15Check : pay 7000 52 12 (14+1) = 198642 := by rw [pay,s4p0b14Check]; decide
theorem s4p1b0Check : pay 198642 360 12 (0) = 243796 := by decide
theorem s4p1b1Check : pay 198642 360 12 (0+1) = 298031 := by rw [pay,s4p1b0Check]; decide
theorem s4p1b2Check : pay 198642 360 12 (1+1) = 363174 := by rw [pay,s4p1b1Check]; decide
theorem s4p1b3Check : pay 198642 360 12 (2+1) = 441418 := by rw [pay,s4p1b2Check]; decide
theorem s4p1b4Check : pay 198642 360 12 (3+1) = 535404 := by rw [pay,s4p1b3Check]; decide
theorem s4p1b5Check : pay 198642 360 12 (4+1) = 648295 := by rw [pay,s4p1b4Check]; decide
theorem s4p1b6Check : pay 198642 360 12 (5+1) = 783892 := by rw [pay,s4p1b5Check]; decide
theorem s4p1b7Check : pay 198642 360 12 (6+1) = 946758 := by rw [pay,s4p1b6Check]; decide
theorem s4p1b8Check : pay 198642 360 12 (7+1) = 1142389 := by rw [pay,s4p1b7Check]; decide
theorem s4p1b9Check : pay 198642 360 12 (8+1) = 1377371 := by rw [pay,s4p1b8Check]; decide
theorem s4p1b10Check : pay 198642 360 12 (9+1) = 1659613 := by rw [pay,s4p1b9Check]; decide
theorem s4p1b11Check : pay 198642 360 12 (10+1) = 1998629 := by rw [pay,s4p1b10Check]; decide
theorem s4p1b12Check : pay 198642 360 12 (11+1) = 2405840 := by rw [pay,s4p1b11Check]; decide
theorem s4p1b13Check : pay 198642 360 12 (12+1) = 2894963 := by rw [pay,s4p1b12Check]; decide
theorem s4p1b14Check : pay 198642 360 12 (13+1) = 3482457 := by rw [pay,s4p1b13Check]; decide
theorem s4p1b15Check : pay 198642 360 12 (14+1) = 4188124 := by rw [pay,s4p1b14Check]; decide
theorem s4p1b16Check : pay 198642 360 12 (15+1) = 5035731 := by rw [pay,s4p1b15Check]; decide
theorem s4p1b17Check : pay 198642 360 12 (16+1) = 6053837 := by rw [pay,s4p1b16Check]; decide
theorem s4p1b18Check : pay 198642 360 12 (17+1) = 7276726 := by rw [pay,s4p1b17Check]; decide
theorem s4p1b19Check : pay 198642 360 12 (18+1) = 8745589 := by rw [pay,s4p1b18Check]; decide
theorem s4p1b20Check : pay 198642 360 12 (19+1) = 10509909 := by rw [pay,s4p1b19Check]; decide
theorem s4p1b21Check : pay 198642 360 12 (20+1) = 12629117 := by rw [pay,s4p1b20Check]; decide
theorem s4p1b22Check : pay 198642 360 12 (21+1) = 15174589 := by rw [pay,s4p1b21Check]; decide
theorem s4p1b23Check : pay 198642 360 12 (22+1) = 18232061 := by rw [pay,s4p1b22Check]; decide
theorem s4p1b24Check : pay 198642 360 12 (23+1) = 21904531 := by rw [pay,s4p1b23Check]; decide
theorem s4p1b25Check : pay 198642 360 12 (24+1) = 26315701 := by rw [pay,s4p1b24Check]; decide
theorem s4p1b26Check : pay 198642 360 12 (25+1) = 31614150 := by rw [pay,s4p1b25Check]; decide
theorem s4p1b27Check : pay 198642 360 12 (26+1) = 37978352 := by rw [pay,s4p1b26Check]; decide
theorem s4p1b28Check : pay 198642 360 12 (27+1) = 45622666 := by rw [pay,s4p1b27Check]; decide
theorem s4p1b29Check : pay 198642 360 12 (28+1) = 54804597 := by rw [pay,s4p1b28Check]; decide
theorem s4p1b30Check : pay 198642 360 12 (29+1) = 65833422 := by rw [pay,s4p1b29Check]; decide
theorem s4p1b31Check : pay 198642 360 12 (30+1) = 79080626 := by rw [pay,s4p1b30Check]; decide
theorem s4p1b32Check : pay 198642 360 12 (31+1) = 94992421 := by rw [pay,s4p1b31Check]; decide
theorem s4p1b33Check : pay 198642 360 12 (32+1) = 114104785 := by rw [pay,s4p1b32Check]; decide
theorem s4p1b34Check : pay 198642 360 12 (33+1) = 137061494 := by rw [pay,s4p1b33Check]; decide
theorem s4p1b35Check : pay 198642 360 12 (34+1) = 164635802 := by rw [pay,s4p1b34Check]; decide
theorem s4p1b36Check : pay 198642 360 12 (35+1) = 197756524 := by rw [pay,s4p1b35Check]; decide
theorem s4p1b37Check : pay 198642 360 12 (36+1) = 237539281 := by rw [pay,s4p1b36Check]; decide
theorem s4p1b38Check : pay 198642 360 12 (37+1) = 285324108 := by rw [pay,s4p1b37Check]; decide
theorem s4p1b39Check : pay 198642 360 12 (38+1) = 342720574 := by rw [pay,s4p1b38Check]; decide
theorem s4p1b40Check : pay 198642 360 12 (39+1) = 411662003 := by rw [pay,s4p1b39Check]; decide
theorem s4p1b41Check : pay 198642 360 12 (40+1) = 494470592 := by rw [pay,s4p1b40Check]; decide
theorem s4p1b42Check : pay 198642 360 12 (41+1) = 593935644 := by rw [pay,s4p1b41Check]; decide
theorem s4p1b43Check : pay 198642 360 12 (42+1) = 713407506 := by rw [pay,s4p1b42Check]; decide
theorem s4p1b44Check : pay 198642 360 12 (43+1) = 856910433 := by rw [pay,s4p1b43Check]; decide
theorem s4p1b45Check : pay 198642 360 12 (44+1) = 1029278131 := by rw [pay,s4p1b44Check]; decide
theorem s4p1b46Check : pay 198642 360 12 (45+1) = 1236316578 := by rw [pay,s4p1b45Check]; decide
theorem s4p1b47Check : pay 198642 360 12 (46+1) = 1484999595 := by rw [pay,s4p1b46Check]; decide
theorem s4p1b48Check : pay 198642 360 12 (47+1) = 1783703740 := by rw [pay,s4p1b47Check]; decide
theorem s4p1b49Check : pay 198642 360 12 (48+1) = 2142490470 := by rw [pay,s4p1b48Check]; decide
theorem s4p1b50Check : pay 198642 360 12 (49+1) = 2573445043 := by rw [pay,s4p1b49Check]; decide
theorem s4p1b51Check : pay 198642 360 12 (50+1) = 3091083599 := by rw [pay,s4p1b50Check]; decide
theorem s4p1b52Check : pay 198642 360 12 (51+1) = 3712842111 := by rw [pay,s4p1b51Check]; decide
theorem s4p1b53Check : pay 198642 360 12 (52+1) = 4459663696 := by rw [pay,s4p1b52Check]; decide
theorem s4p1b54Check : pay 198642 360 12 (53+1) = 5356704057 := by rw [pay,s4p1b53Check]; decide
theorem s4p1b55Check : pay 198642 360 12 (54+1) = 6434178819 := by rw [pay,s4p1b54Check]; decide
theorem s4p1b56Check : pay 198642 360 12 (55+1) = 7728381303 := by rw [pay,s4p1b55Check]; decide
theorem s4p1b57Check : pay 198642 360 12 (56+1) = 9282905017 := by rw [pay,s4p1b56Check]; decide
theorem s4p1b58Check : pay 198642 360 12 (57+1) = 11150112046 := by rw [pay,s4p1b57Check]; decide
theorem s4p1b59Check : pay 198642 360 12 (58+1) = 13392896807 := by rw [pay,s4p1b58Check]; decide
theorem s4p1b60Check : pay 198642 360 12 (59+1) = 16086804552 := by rw [pay,s4p1b59Check]; decide
theorem s4p1b61Check : pay 198642 360 12 (60+1) = 19322576021 := by rw [pay,s4p1b60Check]; decide
theorem s4p1b62Check : pay 198642 360 12 (61+1) = 23209203922 := by rw [pay,s4p1b61Check]; decide
theorem s4p1b63Check : pay 198642 360 12 (62+1) = 27877604201 := by rw [pay,s4p1b62Check]; decide
theorem s4p1b64Check : pay 198642 360 12 (63+1) = 33485025782 := by rw [pay,s4p1b63Check]; decide
theorem s4p1b65Check : pay 198642 360 12 (64+1) = 40220347289 := by rw [pay,s4p1b64Check]; decide
theorem s4p1b66Check : pay 198642 360 12 (65+1) = 48310439164 := by rw [pay,s4p1b65Check]; decide
theorem s4p1b67Check : pay 198642 360 12 (66+1) = 58027805516 := by rw [pay,s4p1b66Check]; decide
theorem s4p1b68Check : pay 198642 360 12 (67+1) = 69699763048 := by rw [pay,s4p1b67Check]; decide
theorem s4p1b69Check : pay 198642 360 12 (68+1) = 83719466300 := by rw [pay,s4p1b68Check]; decide
theorem s4p1b70Check : pay 198642 360 12 (69+1) = 100559150536 := by rw [pay,s4p1b69Check]; decide
theorem s4p1b71Check : pay 198642 360 12 (70+1) = 120786038371 := by rw [pay,s4p1b70Check]; decide
theorem sector4 {x y : Nat} (p : Span 7000 52 12 15 y) (q : Span y 360 12 71 x) :
    signed x := by
  refine twoPart p q ?_
  rw [s4p0b15Check,s4p1b71Check]; unfold signed; decide
theorem s5p0b0Check : pay 7000 360 10 (0) = 12743 := by decide
theorem s5p0b1Check : pay 7000 360 10 (0+1) = 20508 := by rw [pay,s5p0b0Check]; decide
theorem s5p0b2Check : pay 7000 360 10 (1+1) = 29833 := by rw [pay,s5p0b1Check]; decide
theorem s5p0b3Check : pay 7000 360 10 (2+1) = 41033 := by rw [pay,s5p0b2Check]; decide
theorem s5p0b4Check : pay 7000 360 10 (3+1) = 54484 := by rw [pay,s5p0b3Check]; decide
theorem s5p0b5Check : pay 7000 360 10 (4+1) = 70639 := by rw [pay,s5p0b4Check]; decide
theorem s5p0b6Check : pay 7000 360 10 (5+1) = 90041 := by rw [pay,s5p0b5Check]; decide
theorem s5p0b7Check : pay 7000 360 10 (6+1) = 113342 := by rw [pay,s5p0b6Check]; decide
theorem s5p0b8Check : pay 7000 360 10 (7+1) = 141341 := by rw [pay,s5p0b7Check]; decide
theorem s5p0b9Check : pay 7000 360 10 (8+1) = 174968 := by rw [pay,s5p0b8Check]; decide
theorem s5p0b10Check : pay 7000 360 10 (9+1) = 215354 := by rw [pay,s5p0b9Check]; decide
theorem s5p0b11Check : pay 7000 360 10 (10+1) = 263872 := by rw [pay,s5p0b10Check]; decide
theorem s5p0b12Check : pay 7000 360 10 (11+1) = 322142 := by rw [pay,s5p0b11Check]; decide
theorem s5p0b13Check : pay 7000 360 10 (12+1) = 392139 := by rw [pay,s5p0b12Check]; decide
theorem s5p0b14Check : pay 7000 360 10 (13+1) = 476205 := by rw [pay,s5p0b13Check]; decide
theorem s5p0b15Check : pay 7000 360 10 (14+1) = 577183 := by rw [pay,s5p0b14Check]; decide
theorem s5p0b16Check : pay 7000 360 10 (15+1) = 698472 := by rw [pay,s5p0b15Check]; decide
theorem s5p0b17Check : pay 7000 360 10 (16+1) = 844163 := by rw [pay,s5p0b16Check]; decide
theorem s5p0b18Check : pay 7000 360 10 (17+1) = 1019158 := by rw [pay,s5p0b17Check]; decide
theorem s5p0b19Check : pay 7000 360 10 (18+1) = 1229356 := by rw [pay,s5p0b18Check]; decide
theorem s5p0b20Check : pay 7000 360 10 (19+1) = 1481833 := by rw [pay,s5p0b19Check]; decide
theorem s5p0b21Check : pay 7000 360 10 (20+1) = 1785086 := by rw [pay,s5p0b20Check]; decide
theorem s5p0b22Check : pay 7000 360 10 (21+1) = 2149337 := by rw [pay,s5p0b21Check]; decide
theorem s5p0b23Check : pay 7000 360 10 (22+1) = 2586860 := by rw [pay,s5p0b22Check]; decide
theorem s5p0b24Check : pay 7000 360 10 (23+1) = 3112382 := by rw [pay,s5p0b23Check]; decide
theorem s5p0b25Check : pay 7000 360 10 (24+1) = 3743621 := by rw [pay,s5p0b24Check]; decide
theorem s5p0b26Check : pay 7000 360 10 (25+1) = 4501825 := by rw [pay,s5p0b25Check]; decide
theorem s5p0b27Check : pay 7000 360 10 (26+1) = 5412544 := by rw [pay,s5p0b26Check]; decide
theorem s5p0b28Check : pay 7000 360 10 (27+1) = 6506447 := by rw [pay,s5p0b27Check]; decide
theorem s5p0b29Check : pay 7000 360 10 (28+1) = 7820383 := by rw [pay,s5p0b28Check]; decide
theorem s5p0b30Check : pay 7000 360 10 (29+1) = 9398607 := by rw [pay,s5p0b29Check]; decide
theorem s5p0b31Check : pay 7000 360 10 (30+1) = 11294280 := by rw [pay,s5p0b30Check]; decide
theorem s5p0b32Check : pay 7000 360 10 (31+1) = 13571248 := by rw [pay,s5p0b31Check]; decide
theorem s5p0b33Check : pay 7000 360 10 (32+1) = 16306218 := by rw [pay,s5p0b32Check]; decide
theorem s5p0b34Check : pay 7000 360 10 (33+1) = 19591320 := by rw [pay,s5p0b33Check]; decide
theorem s5p0b35Check : pay 7000 360 10 (34+1) = 23537189 := by rw [pay,s5p0b34Check]; decide
theorem s5p0b36Check : pay 7000 360 10 (35+1) = 28276754 := by rw [pay,s5p0b35Check]; decide
theorem s5p0b37Check : pay 7000 360 10 (36+1) = 33969649 := by rw [pay,s5p0b36Check]; decide
theorem s5p0b38Check : pay 7000 360 10 (37+1) = 40807637 := by rw [pay,s5p0b37Check]; decide
theorem s5p0b39Check : pay 7000 360 10 (38+1) = 49021055 := by rw [pay,s5p0b38Check]; decide
theorem s5p0b40Check : pay 7000 360 10 (39+1) = 58886552 := by rw [pay,s5p0b39Check]; decide
theorem s5p0b41Check : pay 7000 360 10 (40+1) = 70736426 := by rw [pay,s5p0b40Check]; decide
theorem s5p0b42Check : pay 7000 360 10 (41+1) = 84969840 := by rw [pay,s5p0b41Check]; decide
theorem s5p0b43Check : pay 7000 360 10 (42+1) = 102066217 := by rw [pay,s5p0b42Check]; decide
theorem s5p0b44Check : pay 7000 360 10 (43+1) = 122601430 := by rw [pay,s5p0b43Check]; decide
theorem s5p0b45Check : pay 7000 360 10 (44+1) = 147267190 := by rw [pay,s5p0b44Check]; decide
theorem s5p0b46Check : pay 7000 360 10 (45+1) = 176894313 := by rw [pay,s5p0b45Check]; decide
theorem s5p0b47Check : pay 7000 360 10 (46+1) = 212480764 := by rw [pay,s5p0b46Check]; decide
theorem s5p0b48Check : pay 7000 360 10 (47+1) = 255225217 := by rw [pay,s5p0b47Check]; decide
theorem s5p0b49Check : pay 7000 360 10 (48+1) = 306567468 := by rw [pay,s5p0b48Check]; decide
theorem s5p0b50Check : pay 7000 360 10 (49+1) = 368236907 := by rw [pay,s5p0b49Check]; decide
theorem s5p0b51Check : pay 7000 360 10 (50+1) = 442310794 := by rw [pay,s5p0b50Check]; decide
theorem s5p0b52Check : pay 7000 360 10 (51+1) = 531284211 := by rw [pay,s5p0b51Check]; decide
theorem s5p0b53Check : pay 7000 360 10 (52+1) = 638154108 := by rw [pay,s5p0b52Check]; decide
theorem s5p0b54Check : pay 7000 360 10 (53+1) = 766520256 := by rw [pay,s5p0b53Check]; decide
theorem s5p0b55Check : pay 7000 360 10 (54+1) = 920706501 := by rw [pay,s5p0b54Check]; decide
theorem s5p0b56Check : pay 7000 360 10 (55+1) = 1105906405 := by rw [pay,s5p0b55Check]; decide
theorem s5p0b57Check : pay 7000 360 10 (56+1) = 1328358182 := by rw [pay,s5p0b56Check]; decide
theorem s5p0b58Check : pay 7000 360 10 (57+1) = 1595554825 := by rw [pay,s5p0b57Check]; decide
theorem s5p0b59Check : pay 7000 360 10 (58+1) = 1916496506 := by rw [pay,s5p0b58Check]; decide
theorem s5p0b60Check : pay 7000 360 10 (59+1) = 2301993720 := by rw [pay,s5p0b59Check]; decide
theorem s5p0b61Check : pay 7000 360 10 (60+1) = 2765031436 := by rw [pay,s5p0b60Check]; decide
theorem s5p0b62Check : pay 7000 360 10 (61+1) = 3321206469 := by rw [pay,s5p0b61Check]; decide
theorem s5p0b63Check : pay 7000 360 10 (62+1) = 3989252845 := by rw [pay,s5p0b62Check]; decide
theorem s5p0b64Check : pay 7000 360 10 (63+1) = 4791672825 := by rw [pay,s5p0b63Check]; decide
theorem s5p0b65Check : pay 7000 360 10 (64+1) = 5755494875 := by rw [pay,s5p0b64Check]; decide
theorem s5p0b66Check : pay 7000 360 10 (65+1) = 6913184069 := by rw [pay,s5p0b65Check]; decide
theorem s5p0b67Check : pay 7000 360 10 (66+1) = 8303735646 := by rw [pay,s5p0b66Check]; decide
theorem s5p0b68Check : pay 7000 360 10 (67+1) = 9973988508 := by rw [pay,s5p0b67Check]; decide
theorem s5p0b69Check : pay 7000 360 10 (68+1) = 11980202919 := by rw [pay,s5p0b68Check]; decide
theorem s5p0b70Check : pay 7000 360 10 (69+1) = 14389955585 := by rw [pay,s5p0b69Check]; decide
theorem s5p0b71Check : pay 7000 360 10 (70+1) = 17284415847 := by rw [pay,s5p0b70Check]; decide
theorem s5p0b72Check : pay 7000 360 10 (71+1) = 20761079797 := by rw [pay,s5p0b71Check]; decide
theorem s5p0b73Check : pay 7000 360 10 (72+1) = 24937054284 := by rw [pay,s5p0b72Check]; decide
theorem s5p0b74Check : pay 7000 360 10 (73+1) = 29953001521 := by rw [pay,s5p0b73Check]; decide
theorem s5p0b75Check : pay 7000 360 10 (74+1) = 35977877094 := by rw [pay,s5p0b74Check]; decide
theorem s5p0b76Check : pay 7000 360 10 (75+1) = 43214621002 := by rw [pay,s5p0b75Check]; decide
theorem s5p0b77Check : pay 7000 360 10 (76+1) = 51906993453 := by rw [pay,s5p0b76Check]; decide
theorem s5p0b78Check : pay 7000 360 10 (77+1) = 62347785581 := by rw [pay,s5p0b77Check]; decide
theorem s5p0b79Check : pay 7000 360 10 (78+1) = 74888681737 := by rw [pay,s5p0b78Check]; decide
theorem s5p0b80Check : pay 7000 360 10 (79+1) = 89952105512 := by rw [pay,s5p0b79Check]; decide
theorem s5p0b81Check : pay 7000 360 10 (80+1) = 108045448533 := by rw [pay,s5p0b80Check]; decide
theorem sector5 {x : Nat} (q : Span 7000 360 10 81 x) :
    signed x := by
  have t := regular q (by decide)
  rw [s5p0b81Check] at t
  exact extend t (by unfold signed; decide)
theorem s6p0b0Check : pay 7000 360 7 (0) = 11442 := by decide
theorem s6p0b1Check : pay 7000 360 7 (0+1) = 18945 := by rw [pay,s6p0b0Check]; decide
theorem s6p0b2Check : pay 7000 360 7 (1+1) = 27956 := by rw [pay,s6p0b1Check]; decide
theorem s6p0b3Check : pay 7000 360 7 (2+1) = 38778 := by rw [pay,s6p0b2Check]; decide
theorem s6p0b4Check : pay 7000 360 7 (3+1) = 51776 := by rw [pay,s6p0b3Check]; decide
theorem s6p0b5Check : pay 7000 360 7 (4+1) = 67386 := by rw [pay,s6p0b4Check]; decide
theorem s6p0b6Check : pay 7000 360 7 (5+1) = 86134 := by rw [pay,s6p0b5Check]; decide
theorem s6p0b7Check : pay 7000 360 7 (6+1) = 108650 := by rw [pay,s6p0b6Check]; decide
theorem s6p0b8Check : pay 7000 360 7 (7+1) = 135706 := by rw [pay,s6p0b7Check]; decide
theorem s6p0b9Check : pay 7000 360 7 (8+1) = 168201 := by rw [pay,s6p0b8Check]; decide
theorem s6p0b10Check : pay 7000 360 7 (9+1) = 207227 := by rw [pay,s6p0b9Check]; decide
theorem s6p0b11Check : pay 7000 360 7 (10+1) = 254112 := by rw [pay,s6p0b10Check]; decide
theorem s6p0b12Check : pay 7000 360 7 (11+1) = 310421 := by rw [pay,s6p0b11Check]; decide
theorem s6p0b13Check : pay 7000 360 7 (12+1) = 378062 := by rw [pay,s6p0b12Check]; decide
theorem s6p0b14Check : pay 7000 360 7 (13+1) = 459299 := by rw [pay,s6p0b13Check]; decide
theorem s6p0b15Check : pay 7000 360 7 (14+1) = 556879 := by rw [pay,s6p0b14Check]; decide
theorem s6p0b16Check : pay 7000 360 7 (15+1) = 674087 := by rw [pay,s6p0b15Check]; decide
theorem s6p0b17Check : pay 7000 360 7 (16+1) = 814868 := by rw [pay,s6p0b16Check]; decide
theorem s6p0b18Check : pay 7000 360 7 (17+1) = 983975 := by rw [pay,s6p0b17Check]; decide
theorem s6p0b19Check : pay 7000 360 7 (18+1) = 1187087 := by rw [pay,s6p0b18Check]; decide
theorem s6p0b20Check : pay 7000 360 7 (19+1) = 1431053 := by rw [pay,s6p0b19Check]; decide
theorem s6p0b21Check : pay 7000 360 7 (20+1) = 1724100 := by rw [pay,s6p0b20Check]; decide
theorem s6p0b22Check : pay 7000 360 7 (21+1) = 2076092 := by rw [pay,s6p0b21Check]; decide
theorem s6p0b23Check : pay 7000 360 7 (22+1) = 2498878 := by rw [pay,s6p0b22Check]; decide
theorem s6p0b24Check : pay 7000 360 7 (23+1) = 3006712 := by rw [pay,s6p0b23Check]; decide
theorem s6p0b25Check : pay 7000 360 7 (24+1) = 3616697 := by rw [pay,s6p0b24Check]; decide
theorem s6p0b26Check : pay 7000 360 7 (25+1) = 4349375 := by rw [pay,s6p0b25Check]; decide
theorem s6p0b27Check : pay 7000 360 7 (26+1) = 5229422 := by rw [pay,s6p0b26Check]; decide
theorem s6p0b28Check : pay 7000 360 7 (27+1) = 6286488 := by rw [pay,s6p0b27Check]; decide
theorem s6p0b29Check : pay 7000 360 7 (28+1) = 7556169 := by rw [pay,s6p0b28Check]; decide
theorem s6p0b30Check : pay 7000 360 7 (29+1) = 9081243 := by rw [pay,s6p0b29Check]; decide
theorem s6p0b31Check : pay 7000 360 7 (30+1) = 10913073 := by rw [pay,s6p0b30Check]; decide
theorem s6p0b32Check : pay 7000 360 7 (31+1) = 13113375 := by rw [pay,s6p0b31Check]; decide
theorem s6p0b33Check : pay 7000 360 7 (32+1) = 15756255 := by rw [pay,s6p0b32Check]; decide
theorem s6p0b34Check : pay 7000 360 7 (33+1) = 18930728 := by rw [pay,s6p0b33Check]; decide
theorem s6p0b35Check : pay 7000 360 7 (34+1) = 22743731 := by rw [pay,s6p0b34Check]; decide
theorem s6p0b36Check : pay 7000 360 7 (35+1) = 27323696 := by rw [pay,s6p0b35Check]; decide
theorem s6p0b37Check : pay 7000 360 7 (36+1) = 32824897 := by rw [pay,s6p0b36Check]; decide
theorem s6p0b38Check : pay 7000 360 7 (37+1) = 39432632 := by rw [pay,s6p0b37Check]; decide
theorem s6p0b39Check : pay 7000 360 7 (38+1) = 47369473 := by rw [pay,s6p0b38Check]; decide
theorem s6p0b40Check : pay 7000 360 7 (39+1) = 56902757 := by rw [pay,s6p0b39Check]; decide
theorem s6p0b41Check : pay 7000 360 7 (40+1) = 68353615 := by rw [pay,s6p0b40Check]; decide
theorem s6p0b42Check : pay 7000 360 7 (41+1) = 82107738 := by rw [pay,s6p0b41Check]; decide
theorem s6p0b43Check : pay 7000 360 7 (42+1) = 98628429 := by rw [pay,s6p0b42Check]; decide
theorem s6p0b44Check : pay 7000 360 7 (43+1) = 118472157 := by rw [pay,s6p0b43Check]; decide
theorem s6p0b45Check : pay 7000 360 7 (44+1) = 142307328 := by rw [pay,s6p0b44Check]; decide
theorem s6p0b46Check : pay 7000 360 7 (45+1) = 170936812 := by rw [pay,s6p0b45Check]; decide
theorem s6p0b47Check : pay 7000 360 7 (46+1) = 205324945 := by rw [pay,s6p0b46Check]; decide
theorem s6p0b48Check : pay 7000 360 7 (47+1) = 246630050 := by rw [pay,s6p0b47Check]; decide
theorem s6p0b49Check : pay 7000 360 7 (48+1) = 296243433 := by rw [pay,s6p0b48Check]; decide
theorem s6p0b50Check : pay 7000 360 7 (49+1) = 355836255 := by rw [pay,s6p0b49Check]; decide
theorem s6p0b51Check : pay 7000 360 7 (50+1) = 427415823 := by rw [pay,s6p0b50Check]; decide
theorem s6p0b52Check : pay 7000 360 7 (51+1) = 513393204 := by rw [pay,s6p0b51Check]; decide
theorem s6p0b53Check : pay 7000 360 7 (52+1) = 616664430 := by rw [pay,s6p0b52Check]; decide
theorem s6p0b54Check : pay 7000 360 7 (53+1) = 740708055 := by rw [pay,s6p0b53Check]; decide
theorem s6p0b55Check : pay 7000 360 7 (54+1) = 889702327 := by rw [pay,s6p0b54Check]; decide
theorem s6p0b56Check : pay 7000 360 7 (55+1) = 1068665923 := by rw [pay,s6p0b55Check]; decide
theorem s6p0b57Check : pay 7000 360 7 (56+1) = 1283626993 := by rw [pay,s6p0b56Check]; decide
theorem s6p0b58Check : pay 7000 360 7 (57+1) = 1541826221 := by rw [pay,s6p0b57Check]; decide
theorem s6p0b59Check : pay 7000 360 7 (58+1) = 1851960707 := by rw [pay,s6p0b58Check]; decide
theorem s6p0b60Check : pay 7000 360 7 (59+1) = 2224476924 := by rw [pay,s6p0b59Check]; decide
theorem s6p0b61Check : pay 7000 360 7 (60+1) = 2671922591 := by rw [pay,s6p0b60Check]; decide
theorem s6p0b62Check : pay 7000 360 7 (61+1) = 3209369327 := by rw [pay,s6p0b61Check]; decide
theorem s6p0b63Check : pay 7000 360 7 (62+1) = 3854920317 := by rw [pay,s6p0b62Check]; decide
theorem s6p0b64Check : pay 7000 360 7 (63+1) = 4630320099 := by rw [pay,s6p0b63Check]; decide
theorem s6p0b65Check : pay 7000 360 7 (64+1) = 5561686995 := by rw [pay,s6p0b64Check]; decide
theorem s6p0b66Check : pay 7000 360 7 (65+1) = 6680392871 := by rw [pay,s6p0b65Check]; decide
theorem sector6 {x : Nat} (q : Span 7000 360 7 66 x) :
    signed x := by
  have t := regular q (by decide)
  rw [s6p0b66Check] at t
  exact extend t (by unfold signed; decide)
theorem ordinary0 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 0 ≤ start) (d : 37 ≤ cam) (w : 1367 ≤ tail)
    (h : n+start+cam+tail ≤ t+6) :
    n ≤ 1104 ∧ n ≤ 1104 := by omega
theorem ordinary1 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 120 ≤ start) (d : 37 ≤ cam) (w : 1289 ≤ tail)
    (h : n+start+cam+tail ≤ t+20) :
    n ≤ 1076 ∧ n ≤ 1076 := by omega
theorem ordinary2 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 258 ≤ start) (d : 37 ≤ cam) (w : 1204 ≤ tail)
    (h : n+start+cam+tail ≤ t+26) :
    n ≤ 1029 ∧ n ≤ 1029 := by omega
theorem ordinary3 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 386 ≤ start) (d : 120 ≤ cam) (w : 990 ≤ tail)
    (h : n+start+cam+tail ≤ t+0) :
    n ≤ 1006 ∧ n ≤ 1006 := by omega
theorem ordinary4 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 738 ≤ start) (d : 259 ≤ cam) (w : 477 ≤ tail)
    (h : n+start+cam+tail ≤ t+28) :
    n ≤ 1056 ∧ n ≤ 1056 := by omega
theorem ordinary5 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 738 ≤ start) (d : 333 ≤ cam) (w : 477 ≤ tail)
    (h : n+start+cam+tail ≤ t+28) :
    n ≤ 982 ∧ n ≤ 982 := by omega
theorem ordinary6 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 1501 ≤ start) (d : 0 ≤ cam) (w : 222 ≤ tail)
    (h : n+start+cam+tail ≤ t+20) :
    n ≤ 799 ∧ n ≤ 799 := by omega
theorem late0 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 0 ≤ start) (d : 37 ≤ cam) (w : 1402 ≤ tail)
    (h : n+start+cam+tail ≤ t+6) :
    n ≤ 1069 ∧ n ≤ 1104 := by omega
theorem late1 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 120 ≤ start) (d : 37 ≤ cam) (w : 1324 ≤ tail)
    (h : n+start+cam+tail ≤ t+20) :
    n ≤ 1041 ∧ n ≤ 1076 := by omega
theorem late2 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 258 ≤ start) (d : 37 ≤ cam) (w : 1239 ≤ tail)
    (h : n+start+cam+tail ≤ t+26) :
    n ≤ 994 ∧ n ≤ 1029 := by omega
theorem late3 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 386 ≤ start) (d : 120 ≤ cam) (w : 1025 ≤ tail)
    (h : n+start+cam+tail ≤ t+0) :
    n ≤ 971 ∧ n ≤ 1006 := by omega
theorem late4 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 738 ≤ start) (d : 259 ≤ cam) (w : 512 ≤ tail)
    (h : n+start+cam+tail ≤ t+28) :
    n ≤ 1021 ∧ n ≤ 1056 := by omega
theorem late5 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 738 ≤ start) (d : 333 ≤ cam) (w : 512 ≤ tail)
    (h : n+start+cam+tail ≤ t+28) :
    n ≤ 947 ∧ n ≤ 982 := by omega
theorem late6 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 1501 ≤ start) (d : 0 ≤ cam) (w : 407 ≤ tail)
    (h : n+start+cam+tail ≤ t+20) :
    n ≤ 614 ∧ n ≤ 799 := by omega
theorem early0 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 0 ≤ start) (d : 37 ≤ cam) (w : 1411 ≤ tail)
    (h : n+start+cam+tail ≤ t+6) :
    n ≤ 1060 ∧ n ≤ 1104 := by omega
theorem early1 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 120 ≤ start) (d : 37 ≤ cam) (w : 1333 ≤ tail)
    (h : n+start+cam+tail ≤ t+20) :
    n ≤ 1032 ∧ n ≤ 1076 := by omega
theorem early2 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 258 ≤ start) (d : 37 ≤ cam) (w : 1248 ≤ tail)
    (h : n+start+cam+tail ≤ t+26) :
    n ≤ 985 ∧ n ≤ 1029 := by omega
theorem early3 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 386 ≤ start) (d : 120 ≤ cam) (w : 1034 ≤ tail)
    (h : n+start+cam+tail ≤ t+0) :
    n ≤ 962 ∧ n ≤ 1006 := by omega
theorem early4 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 738 ≤ start) (d : 259 ≤ cam) (w : 521 ≤ tail)
    (h : n+start+cam+tail ≤ t+28) :
    n ≤ 1012 ∧ n ≤ 1056 := by omega
theorem early5 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 738 ≤ start) (d : 333 ≤ cam) (w : 521 ≤ tail)
    (h : n+start+cam+tail ≤ t+28) :
    n ≤ 938 ∧ n ≤ 982 := by omega
theorem early6 (t start cam tail n : Nat)
    (a : t ≤ 2502) (l : 1501 ≤ start) (d : 0 ≤ cam) (w : 521 ≤ tail)
    (h : n+start+cam+tail ≤ t+20) :
    n ≤ 500 ∧ n ≤ 799 := by omega

theorem widthsCheck :
    12+12*91 = 1104 ∧
    8+12*89 = 1076 ∧
    9+12*85 = 1029 ∧
    10+12*83 = 1006 ∧
    12+12*15+12+12*71 = 1056 ∧
    10+12*81 = 982 ∧
    7+12*66 = 799 := by decide
#print axioms fm
#print axioms mm
#print axioms delay
#print axioms positive
#print axioms free
#print axioms widen
#print axioms toll
#print axioms paid
#print axioms regular
#print axioms widePay
#print axioms extend
#print axioms twoPart
#print axioms stillCold
#print axioms westCar
#print axioms longWay
#print axioms atMostThree
#print axioms lowerCash
#print axioms firstSix
#print axioms s0p0b0Check
#print axioms s0p0b1Check
#print axioms s0p0b2Check
#print axioms s0p0b3Check
#print axioms s0p0b4Check
#print axioms s0p0b5Check
#print axioms s0p0b6Check
#print axioms s0p0b7Check
#print axioms s0p0b8Check
#print axioms s0p0b9Check
#print axioms s0p0b10Check
#print axioms s0p0b11Check
#print axioms s0p0b12Check
#print axioms s0p0b13Check
#print axioms s0p0b14Check
#print axioms s0p0b15Check
#print axioms s0p0b16Check
#print axioms s0p0b17Check
#print axioms s0p0b18Check
#print axioms s0p0b19Check
#print axioms s0p0b20Check
#print axioms s0p0b21Check
#print axioms s0p0b22Check
#print axioms s0p0b23Check
#print axioms s0p0b24Check
#print axioms s0p0b25Check
#print axioms s0p0b26Check
#print axioms s0p0b27Check
#print axioms s0p0b28Check
#print axioms s0p0b29Check
#print axioms s0p0b30Check
#print axioms s0p0b31Check
#print axioms s0p0b32Check
#print axioms s0p0b33Check
#print axioms s0p0b34Check
#print axioms s0p0b35Check
#print axioms s0p0b36Check
#print axioms s0p0b37Check
#print axioms s0p0b38Check
#print axioms s0p0b39Check
#print axioms s0p0b40Check
#print axioms s0p0b41Check
#print axioms s0p0b42Check
#print axioms s0p0b43Check
#print axioms s0p0b44Check
#print axioms s0p0b45Check
#print axioms s0p0b46Check
#print axioms s0p0b47Check
#print axioms s0p0b48Check
#print axioms s0p0b49Check
#print axioms s0p0b50Check
#print axioms s0p0b51Check
#print axioms s0p0b52Check
#print axioms s0p0b53Check
#print axioms s0p0b54Check
#print axioms s0p0b55Check
#print axioms s0p0b56Check
#print axioms s0p0b57Check
#print axioms s0p0b58Check
#print axioms s0p0b59Check
#print axioms s0p0b60Check
#print axioms s0p0b61Check
#print axioms s0p0b62Check
#print axioms s0p0b63Check
#print axioms s0p0b64Check
#print axioms s0p0b65Check
#print axioms s0p0b66Check
#print axioms s0p0b67Check
#print axioms s0p0b68Check
#print axioms s0p0b69Check
#print axioms s0p0b70Check
#print axioms s0p0b71Check
#print axioms s0p0b72Check
#print axioms s0p0b73Check
#print axioms s0p0b74Check
#print axioms s0p0b75Check
#print axioms s0p0b76Check
#print axioms s0p0b77Check
#print axioms s0p0b78Check
#print axioms s0p0b79Check
#print axioms s0p0b80Check
#print axioms s0p0b81Check
#print axioms s0p0b82Check
#print axioms s0p0b83Check
#print axioms s0p0b84Check
#print axioms s0p0b85Check
#print axioms s0p0b86Check
#print axioms s0p0b87Check
#print axioms s0p0b88Check
#print axioms s0p0b89Check
#print axioms s0p0b90Check
#print axioms s0p0b91Check
#print axioms sector0
#print axioms s1p0b0Check
#print axioms s1p0b1Check
#print axioms s1p0b2Check
#print axioms s1p0b3Check
#print axioms s1p0b4Check
#print axioms s1p0b5Check
#print axioms s1p0b6Check
#print axioms s1p0b7Check
#print axioms s1p0b8Check
#print axioms s1p0b9Check
#print axioms s1p0b10Check
#print axioms s1p0b11Check
#print axioms s1p0b12Check
#print axioms s1p0b13Check
#print axioms s1p0b14Check
#print axioms s1p0b15Check
#print axioms s1p0b16Check
#print axioms s1p0b17Check
#print axioms s1p0b18Check
#print axioms s1p0b19Check
#print axioms s1p0b20Check
#print axioms s1p0b21Check
#print axioms s1p0b22Check
#print axioms s1p0b23Check
#print axioms s1p0b24Check
#print axioms s1p0b25Check
#print axioms s1p0b26Check
#print axioms s1p0b27Check
#print axioms s1p0b28Check
#print axioms s1p0b29Check
#print axioms s1p0b30Check
#print axioms s1p0b31Check
#print axioms s1p0b32Check
#print axioms s1p0b33Check
#print axioms s1p0b34Check
#print axioms s1p0b35Check
#print axioms s1p0b36Check
#print axioms s1p0b37Check
#print axioms s1p0b38Check
#print axioms s1p0b39Check
#print axioms s1p0b40Check
#print axioms s1p0b41Check
#print axioms s1p0b42Check
#print axioms s1p0b43Check
#print axioms s1p0b44Check
#print axioms s1p0b45Check
#print axioms s1p0b46Check
#print axioms s1p0b47Check
#print axioms s1p0b48Check
#print axioms s1p0b49Check
#print axioms s1p0b50Check
#print axioms s1p0b51Check
#print axioms s1p0b52Check
#print axioms s1p0b53Check
#print axioms s1p0b54Check
#print axioms s1p0b55Check
#print axioms s1p0b56Check
#print axioms s1p0b57Check
#print axioms s1p0b58Check
#print axioms s1p0b59Check
#print axioms s1p0b60Check
#print axioms s1p0b61Check
#print axioms s1p0b62Check
#print axioms s1p0b63Check
#print axioms s1p0b64Check
#print axioms s1p0b65Check
#print axioms s1p0b66Check
#print axioms s1p0b67Check
#print axioms s1p0b68Check
#print axioms s1p0b69Check
#print axioms s1p0b70Check
#print axioms s1p0b71Check
#print axioms s1p0b72Check
#print axioms s1p0b73Check
#print axioms s1p0b74Check
#print axioms s1p0b75Check
#print axioms s1p0b76Check
#print axioms s1p0b77Check
#print axioms s1p0b78Check
#print axioms s1p0b79Check
#print axioms s1p0b80Check
#print axioms s1p0b81Check
#print axioms s1p0b82Check
#print axioms s1p0b83Check
#print axioms s1p0b84Check
#print axioms s1p0b85Check
#print axioms s1p0b86Check
#print axioms s1p0b87Check
#print axioms s1p0b88Check
#print axioms s1p0b89Check
#print axioms sector1
#print axioms s2p0b0Check
#print axioms s2p0b1Check
#print axioms s2p0b2Check
#print axioms s2p0b3Check
#print axioms s2p0b4Check
#print axioms s2p0b5Check
#print axioms s2p0b6Check
#print axioms s2p0b7Check
#print axioms s2p0b8Check
#print axioms s2p0b9Check
#print axioms s2p0b10Check
#print axioms s2p0b11Check
#print axioms s2p0b12Check
#print axioms s2p0b13Check
#print axioms s2p0b14Check
#print axioms s2p0b15Check
#print axioms s2p0b16Check
#print axioms s2p0b17Check
#print axioms s2p0b18Check
#print axioms s2p0b19Check
#print axioms s2p0b20Check
#print axioms s2p0b21Check
#print axioms s2p0b22Check
#print axioms s2p0b23Check
#print axioms s2p0b24Check
#print axioms s2p0b25Check
#print axioms s2p0b26Check
#print axioms s2p0b27Check
#print axioms s2p0b28Check
#print axioms s2p0b29Check
#print axioms s2p0b30Check
#print axioms s2p0b31Check
#print axioms s2p0b32Check
#print axioms s2p0b33Check
#print axioms s2p0b34Check
#print axioms s2p0b35Check
#print axioms s2p0b36Check
#print axioms s2p0b37Check
#print axioms s2p0b38Check
#print axioms s2p0b39Check
#print axioms s2p0b40Check
#print axioms s2p0b41Check
#print axioms s2p0b42Check
#print axioms s2p0b43Check
#print axioms s2p0b44Check
#print axioms s2p0b45Check
#print axioms s2p0b46Check
#print axioms s2p0b47Check
#print axioms s2p0b48Check
#print axioms s2p0b49Check
#print axioms s2p0b50Check
#print axioms s2p0b51Check
#print axioms s2p0b52Check
#print axioms s2p0b53Check
#print axioms s2p0b54Check
#print axioms s2p0b55Check
#print axioms s2p0b56Check
#print axioms s2p0b57Check
#print axioms s2p0b58Check
#print axioms s2p0b59Check
#print axioms s2p0b60Check
#print axioms s2p0b61Check
#print axioms s2p0b62Check
#print axioms s2p0b63Check
#print axioms s2p0b64Check
#print axioms s2p0b65Check
#print axioms s2p0b66Check
#print axioms s2p0b67Check
#print axioms s2p0b68Check
#print axioms s2p0b69Check
#print axioms s2p0b70Check
#print axioms s2p0b71Check
#print axioms s2p0b72Check
#print axioms s2p0b73Check
#print axioms s2p0b74Check
#print axioms s2p0b75Check
#print axioms s2p0b76Check
#print axioms s2p0b77Check
#print axioms s2p0b78Check
#print axioms s2p0b79Check
#print axioms s2p0b80Check
#print axioms s2p0b81Check
#print axioms s2p0b82Check
#print axioms s2p0b83Check
#print axioms s2p0b84Check
#print axioms s2p0b85Check
#print axioms sector2
#print axioms s3p0b0Check
#print axioms s3p0b1Check
#print axioms s3p0b2Check
#print axioms s3p0b3Check
#print axioms s3p0b4Check
#print axioms s3p0b5Check
#print axioms s3p0b6Check
#print axioms s3p0b7Check
#print axioms s3p0b8Check
#print axioms s3p0b9Check
#print axioms s3p0b10Check
#print axioms s3p0b11Check
#print axioms s3p0b12Check
#print axioms s3p0b13Check
#print axioms s3p0b14Check
#print axioms s3p0b15Check
#print axioms s3p0b16Check
#print axioms s3p0b17Check
#print axioms s3p0b18Check
#print axioms s3p0b19Check
#print axioms s3p0b20Check
#print axioms s3p0b21Check
#print axioms s3p0b22Check
#print axioms s3p0b23Check
#print axioms s3p0b24Check
#print axioms s3p0b25Check
#print axioms s3p0b26Check
#print axioms s3p0b27Check
#print axioms s3p0b28Check
#print axioms s3p0b29Check
#print axioms s3p0b30Check
#print axioms s3p0b31Check
#print axioms s3p0b32Check
#print axioms s3p0b33Check
#print axioms s3p0b34Check
#print axioms s3p0b35Check
#print axioms s3p0b36Check
#print axioms s3p0b37Check
#print axioms s3p0b38Check
#print axioms s3p0b39Check
#print axioms s3p0b40Check
#print axioms s3p0b41Check
#print axioms s3p0b42Check
#print axioms s3p0b43Check
#print axioms s3p0b44Check
#print axioms s3p0b45Check
#print axioms s3p0b46Check
#print axioms s3p0b47Check
#print axioms s3p0b48Check
#print axioms s3p0b49Check
#print axioms s3p0b50Check
#print axioms s3p0b51Check
#print axioms s3p0b52Check
#print axioms s3p0b53Check
#print axioms s3p0b54Check
#print axioms s3p0b55Check
#print axioms s3p0b56Check
#print axioms s3p0b57Check
#print axioms s3p0b58Check
#print axioms s3p0b59Check
#print axioms s3p0b60Check
#print axioms s3p0b61Check
#print axioms s3p0b62Check
#print axioms s3p0b63Check
#print axioms s3p0b64Check
#print axioms s3p0b65Check
#print axioms s3p0b66Check
#print axioms s3p0b67Check
#print axioms s3p0b68Check
#print axioms s3p0b69Check
#print axioms s3p0b70Check
#print axioms s3p0b71Check
#print axioms s3p0b72Check
#print axioms s3p0b73Check
#print axioms s3p0b74Check
#print axioms s3p0b75Check
#print axioms s3p0b76Check
#print axioms s3p0b77Check
#print axioms s3p0b78Check
#print axioms s3p0b79Check
#print axioms s3p0b80Check
#print axioms s3p0b81Check
#print axioms s3p0b82Check
#print axioms s3p0b83Check
#print axioms sector3
#print axioms s4p0b0Check
#print axioms s4p0b1Check
#print axioms s4p0b2Check
#print axioms s4p0b3Check
#print axioms s4p0b4Check
#print axioms s4p0b5Check
#print axioms s4p0b6Check
#print axioms s4p0b7Check
#print axioms s4p0b8Check
#print axioms s4p0b9Check
#print axioms s4p0b10Check
#print axioms s4p0b11Check
#print axioms s4p0b12Check
#print axioms s4p0b13Check
#print axioms s4p0b14Check
#print axioms s4p0b15Check
#print axioms s4p1b0Check
#print axioms s4p1b1Check
#print axioms s4p1b2Check
#print axioms s4p1b3Check
#print axioms s4p1b4Check
#print axioms s4p1b5Check
#print axioms s4p1b6Check
#print axioms s4p1b7Check
#print axioms s4p1b8Check
#print axioms s4p1b9Check
#print axioms s4p1b10Check
#print axioms s4p1b11Check
#print axioms s4p1b12Check
#print axioms s4p1b13Check
#print axioms s4p1b14Check
#print axioms s4p1b15Check
#print axioms s4p1b16Check
#print axioms s4p1b17Check
#print axioms s4p1b18Check
#print axioms s4p1b19Check
#print axioms s4p1b20Check
#print axioms s4p1b21Check
#print axioms s4p1b22Check
#print axioms s4p1b23Check
#print axioms s4p1b24Check
#print axioms s4p1b25Check
#print axioms s4p1b26Check
#print axioms s4p1b27Check
#print axioms s4p1b28Check
#print axioms s4p1b29Check
#print axioms s4p1b30Check
#print axioms s4p1b31Check
#print axioms s4p1b32Check
#print axioms s4p1b33Check
#print axioms s4p1b34Check
#print axioms s4p1b35Check
#print axioms s4p1b36Check
#print axioms s4p1b37Check
#print axioms s4p1b38Check
#print axioms s4p1b39Check
#print axioms s4p1b40Check
#print axioms s4p1b41Check
#print axioms s4p1b42Check
#print axioms s4p1b43Check
#print axioms s4p1b44Check
#print axioms s4p1b45Check
#print axioms s4p1b46Check
#print axioms s4p1b47Check
#print axioms s4p1b48Check
#print axioms s4p1b49Check
#print axioms s4p1b50Check
#print axioms s4p1b51Check
#print axioms s4p1b52Check
#print axioms s4p1b53Check
#print axioms s4p1b54Check
#print axioms s4p1b55Check
#print axioms s4p1b56Check
#print axioms s4p1b57Check
#print axioms s4p1b58Check
#print axioms s4p1b59Check
#print axioms s4p1b60Check
#print axioms s4p1b61Check
#print axioms s4p1b62Check
#print axioms s4p1b63Check
#print axioms s4p1b64Check
#print axioms s4p1b65Check
#print axioms s4p1b66Check
#print axioms s4p1b67Check
#print axioms s4p1b68Check
#print axioms s4p1b69Check
#print axioms s4p1b70Check
#print axioms s4p1b71Check
#print axioms sector4
#print axioms s5p0b0Check
#print axioms s5p0b1Check
#print axioms s5p0b2Check
#print axioms s5p0b3Check
#print axioms s5p0b4Check
#print axioms s5p0b5Check
#print axioms s5p0b6Check
#print axioms s5p0b7Check
#print axioms s5p0b8Check
#print axioms s5p0b9Check
#print axioms s5p0b10Check
#print axioms s5p0b11Check
#print axioms s5p0b12Check
#print axioms s5p0b13Check
#print axioms s5p0b14Check
#print axioms s5p0b15Check
#print axioms s5p0b16Check
#print axioms s5p0b17Check
#print axioms s5p0b18Check
#print axioms s5p0b19Check
#print axioms s5p0b20Check
#print axioms s5p0b21Check
#print axioms s5p0b22Check
#print axioms s5p0b23Check
#print axioms s5p0b24Check
#print axioms s5p0b25Check
#print axioms s5p0b26Check
#print axioms s5p0b27Check
#print axioms s5p0b28Check
#print axioms s5p0b29Check
#print axioms s5p0b30Check
#print axioms s5p0b31Check
#print axioms s5p0b32Check
#print axioms s5p0b33Check
#print axioms s5p0b34Check
#print axioms s5p0b35Check
#print axioms s5p0b36Check
#print axioms s5p0b37Check
#print axioms s5p0b38Check
#print axioms s5p0b39Check
#print axioms s5p0b40Check
#print axioms s5p0b41Check
#print axioms s5p0b42Check
#print axioms s5p0b43Check
#print axioms s5p0b44Check
#print axioms s5p0b45Check
#print axioms s5p0b46Check
#print axioms s5p0b47Check
#print axioms s5p0b48Check
#print axioms s5p0b49Check
#print axioms s5p0b50Check
#print axioms s5p0b51Check
#print axioms s5p0b52Check
#print axioms s5p0b53Check
#print axioms s5p0b54Check
#print axioms s5p0b55Check
#print axioms s5p0b56Check
#print axioms s5p0b57Check
#print axioms s5p0b58Check
#print axioms s5p0b59Check
#print axioms s5p0b60Check
#print axioms s5p0b61Check
#print axioms s5p0b62Check
#print axioms s5p0b63Check
#print axioms s5p0b64Check
#print axioms s5p0b65Check
#print axioms s5p0b66Check
#print axioms s5p0b67Check
#print axioms s5p0b68Check
#print axioms s5p0b69Check
#print axioms s5p0b70Check
#print axioms s5p0b71Check
#print axioms s5p0b72Check
#print axioms s5p0b73Check
#print axioms s5p0b74Check
#print axioms s5p0b75Check
#print axioms s5p0b76Check
#print axioms s5p0b77Check
#print axioms s5p0b78Check
#print axioms s5p0b79Check
#print axioms s5p0b80Check
#print axioms s5p0b81Check
#print axioms sector5
#print axioms s6p0b0Check
#print axioms s6p0b1Check
#print axioms s6p0b2Check
#print axioms s6p0b3Check
#print axioms s6p0b4Check
#print axioms s6p0b5Check
#print axioms s6p0b6Check
#print axioms s6p0b7Check
#print axioms s6p0b8Check
#print axioms s6p0b9Check
#print axioms s6p0b10Check
#print axioms s6p0b11Check
#print axioms s6p0b12Check
#print axioms s6p0b13Check
#print axioms s6p0b14Check
#print axioms s6p0b15Check
#print axioms s6p0b16Check
#print axioms s6p0b17Check
#print axioms s6p0b18Check
#print axioms s6p0b19Check
#print axioms s6p0b20Check
#print axioms s6p0b21Check
#print axioms s6p0b22Check
#print axioms s6p0b23Check
#print axioms s6p0b24Check
#print axioms s6p0b25Check
#print axioms s6p0b26Check
#print axioms s6p0b27Check
#print axioms s6p0b28Check
#print axioms s6p0b29Check
#print axioms s6p0b30Check
#print axioms s6p0b31Check
#print axioms s6p0b32Check
#print axioms s6p0b33Check
#print axioms s6p0b34Check
#print axioms s6p0b35Check
#print axioms s6p0b36Check
#print axioms s6p0b37Check
#print axioms s6p0b38Check
#print axioms s6p0b39Check
#print axioms s6p0b40Check
#print axioms s6p0b41Check
#print axioms s6p0b42Check
#print axioms s6p0b43Check
#print axioms s6p0b44Check
#print axioms s6p0b45Check
#print axioms s6p0b46Check
#print axioms s6p0b47Check
#print axioms s6p0b48Check
#print axioms s6p0b49Check
#print axioms s6p0b50Check
#print axioms s6p0b51Check
#print axioms s6p0b52Check
#print axioms s6p0b53Check
#print axioms s6p0b54Check
#print axioms s6p0b55Check
#print axioms s6p0b56Check
#print axioms s6p0b57Check
#print axioms s6p0b58Check
#print axioms s6p0b59Check
#print axioms s6p0b60Check
#print axioms s6p0b61Check
#print axioms s6p0b62Check
#print axioms s6p0b63Check
#print axioms s6p0b64Check
#print axioms s6p0b65Check
#print axioms s6p0b66Check
#print axioms sector6
#print axioms ordinary0
#print axioms ordinary1
#print axioms ordinary2
#print axioms ordinary3
#print axioms ordinary4
#print axioms ordinary5
#print axioms ordinary6
#print axioms late0
#print axioms late1
#print axioms late2
#print axioms late3
#print axioms late4
#print axioms late5
#print axioms late6
#print axioms early0
#print axioms early1
#print axioms early2
#print axioms early3
#print axioms early4
#print axioms early5
#print axioms early6
#print axioms widthsCheck
end Fuse
