import Init
set_option maxHeartbeats 40000000
set_option maxRecDepth 10000
namespace Tumbler

def grow (x : Nat) : Nat := (100001*x+99999)/100000+400
def put (x : Nat) : Nat := (1201*x+999)/1000
def step (q : Bool) (x : Nat) := if q then put (grow x) else grow x
def growMany : Nat → Nat → Nat
 | 0, x => x
 | j+1, x => grow (growMany j x)
theorem gmono {x y : Nat} (h : x ≤ y) : grow x ≤ grow y := by unfold grow;omega
theorem pmono {x y : Nat} (h : x ≤ y) : put x ≤ put y := by unfold put;omega
theorem over (x : Nat) : x ≤ grow x := by unfold grow;omega
theorem extra (x : Nat) : x ≤ put x := by unfold put;omega
theorem delay (x : Nat) : grow (put x) ≤ put (grow x) := by unfold put grow;omega
theorem mono {x y i j : Nat} (h : x ≤ y) (w : i ≤ j) :
    growMany i x ≤ growMany j y := by
  induction j generalizing i with
  | zero =>
    have iq : i = 0 := by omega
    rw [iq]; exact h
  | succ j ih =>
    rw [growMany]
    cases i with
    | zero => exact Nat.le_trans (ih (i:=0) (by omega)) (over _)
    | succ i =>
      rw [growMany]
      exact gmono (ih (by omega))
theorem joinGrowth (k j x : Nat) :
    growMany (k+j) x = growMany j (growMany k x) := by
  induction j with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc, growMany, growMany, ih]
theorem inc (x y : Nat) (q : Bool) (h : x ≤ y) : step q x ≤ step q y := by
  cases q <;> unfold step grow put <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

-- The last 12 letters since an earlier prefix contain only the
-- final request. If no request concludes the suffix, use 'plain'.
inductive Run (seed : Nat) : Nat → Nat → Prop
 | start (s : Nat) (h : s ≤ seed) : Run seed 0 s
 | plain {i x y : Nat} : Run seed i x → y ≤ grow x → Run seed (i+1) y
 | cast {i k x y : Nat} : Run seed i x → k = min 12 (i+k) →
     1 ≤ k → y ≤ put (growMany k x) → Run seed (i+k) y

theorem append {s t x : Nat} (w : Run s t x) (i : Nat) :
    Run s (t+i) (growMany i x) := by
  induction i with
  | zero => exact w
  | succ i ih => exact Run.plain ih (Nat.le_refl _)
def owns (s d a : Nat) := ∀ {t x : Nat}, Run s t x → t ≤ d → x ≤ a
theorem fresh (s : Nat) : owns s 0 s := by
  intro t x w ok
  cases w with
  | start _ b => exact b
  | plain _ _ => omega
  | cast _ _ _ _ => omega
theorem twelve {s d a : Nat} (p : owns s d a)
    {t x : Nat} (q : Run s t x) (b : t ≤ d + 12) :
    x ≤ put (growMany (t-d) a) := by
  induction q with
  | start x h =>
    rw [Nat.zero_sub,growMany]
    exact Nat.le_trans (p (Run.start x h) (Nat.zero_le _)) (extra a)
  | @plain i x y w h ih =>
    by_cases u : i+1 ≤ d
    · rw [Nat.sub_eq_zero_of_le u,growMany]
      exact Nat.le_trans (p (Run.plain w h) u) (extra a)
    · have e : i+1-d = (i-d)+1 := by omega
      rw [e,growMany]
      exact Nat.le_trans h (Nat.le_trans (gmono (ih (by omega))) (delay _))
  | @cast i k x y w cost live h ih =>
    by_cases u : i+k ≤ d
    · rw [Nat.sub_eq_zero_of_le u,growMany]
      exact Nat.le_trans (p (Run.cast w cost live h) u) (extra a)
    · have n : i ≤ d := by omega
      have a0 := p (append w (d-i)) (by omega)
      have e : k = (d-i)+(i+k-d) := by omega
      refine Nat.le_trans h (pmono ?_)
      conv => lhs; rw [e,joinGrowth]
      exact mono a0 (Nat.le_refl _)
theorem advance {s d a : Nat} (p : owns s d a)
    (n : Nat) (h : n ≤ 12) : owns s (d+n) (put (growMany n a)) := by
  intro t x q e
  have k := twelve p q (by omega)
  exact Nat.le_trans k (pmono (mono (Nat.le_refl _) (by omega)))
def fee (s h : Nat) : Nat → Nat
 | 0 => put (growMany h s)
 | k+1 => put (growMany 12 (fee s h k))
theorem paidFee (s h k : Nat) (v : h ≤ 12) :
    owns s (h+12*k) (fee s h k) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,fee]
    have z : owns s (0+h) (put (growMany h s)) := advance (fresh s) h v
    rwa [Nat.zero_add] at z
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,fee]
    exact advance ih 12 (by omega)
theorem seed900_0Check : fee 900 4 (0) = 3008 := by decide
theorem seed900_1Check : fee 900 4 (0+1) = 9392 := by rw [fee,seed900_0Check]; decide
theorem seed900_2Check : fee 900 4 (1+1) = 17060 := by rw [fee,seed900_1Check]; decide
theorem seed900_3Check : fee 900 4 (2+1) = 26269 := by rw [fee,seed900_2Check]; decide
theorem seed900_4Check : fee 900 4 (3+1) = 37329 := by rw [fee,seed900_3Check]; decide
theorem seed900_5Check : fee 900 4 (4+1) = 50612 := by rw [fee,seed900_4Check]; decide
theorem seed900_6Check : fee 900 4 (5+1) = 66565 := by rw [fee,seed900_5Check]; decide
theorem seed900_7Check : fee 900 4 (6+1) = 85724 := by rw [fee,seed900_6Check]; decide
theorem seed900_8Check : fee 900 4 (7+1) = 108734 := by rw [fee,seed900_7Check]; decide
theorem seed900_9Check : fee 900 4 (8+1) = 136384 := by rw [fee,seed900_8Check]; decide
theorem seed900_10Check : fee 900 4 (9+1) = 169591 := by rw [fee,seed900_9Check]; decide
theorem seed900_11Check : fee 900 4 (10+1) = 209473 := by rw [fee,seed900_10Check]; decide
theorem seed900_12Check : fee 900 4 (11+1) = 257386 := by rw [fee,seed900_11Check]; decide
theorem seed900_13Check : fee 900 4 (12+1) = 314929 := by rw [fee,seed900_12Check]; decide
theorem seed900_14Check : fee 900 4 (13+1) = 384053 := by rw [fee,seed900_13Check]; decide
theorem seed900_15Check : fee 900 4 (14+1) = 467071 := by rw [fee,seed900_14Check]; decide
theorem seed900_16Check : fee 900 4 (15+1) = 566790 := by rw [fee,seed900_15Check]; decide
theorem seed900_17Check : fee 900 4 (16+1) = 686567 := by rw [fee,seed900_16Check]; decide
theorem seed900_18Check : fee 900 4 (17+1) = 830433 := by rw [fee,seed900_17Check]; decide
theorem seed900_19Check : fee 900 4 (18+1) = 1003245 := by rw [fee,seed900_18Check]; decide
theorem seed900_20Check : fee 900 4 (19+1) = 1210821 := by rw [fee,seed900_19Check]; decide
theorem seed900_21Check : fee 900 4 (20+1) = 1460149 := by rw [fee,seed900_20Check]; decide
theorem seed900_22Check : fee 900 4 (21+1) = 1759620 := by rw [fee,seed900_21Check]; decide
theorem seed900_23Check : fee 900 4 (22+1) = 2119328 := by rw [fee,seed900_22Check]; decide
theorem seed900_24Check : fee 900 4 (23+1) = 2551395 := by rw [fee,seed900_23Check]; decide
theorem seed900_25Check : fee 900 4 (24+1) = 3070365 := by rw [fee,seed900_24Check]; decide
theorem seed900_26Check : fee 900 4 (25+1) = 3693720 := by rw [fee,seed900_25Check]; decide
theorem seed900_27Check : fee 900 4 (26+1) = 4442456 := by rw [fee,seed900_26Check]; decide
theorem seed900_28Check : fee 900 4 (27+1) = 5341803 := by rw [fee,seed900_27Check]; decide
theorem seed900_29Check : fee 900 4 (28+1) = 6422049 := by rw [fee,seed900_28Check]; decide
theorem seed900_30Check : fee 900 4 (29+1) = 7719583 := by rw [fee,seed900_29Check]; decide
theorem seed900_31Check : fee 900 4 (30+1) = 9278109 := by rw [fee,seed900_30Check]; decide
theorem seed900_32Check : fee 900 4 (31+1) = 11150115 := by rw [fee,seed900_31Check]; decide
theorem seed900_33Check : fee 900 4 (32+1) = 13398668 := by rw [fee,seed900_32Check]; decide
theorem seed900_34Check : fee 900 4 (33+1) = 16099508 := by rw [fee,seed900_33Check]; decide
theorem seed900_35Check : fee 900 4 (34+1) = 19343608 := by rw [fee,seed900_34Check]; decide
theorem seed900_36Check : fee 900 4 (35+1) = 23240234 := by rw [fee,seed900_35Check]; decide
theorem seed900_37Check : fee 900 4 (36+1) = 27920644 := by rw [fee,seed900_36Check]; decide
theorem seed900_38Check : fee 900 4 (37+1) = 33542494 := by rw [fee,seed900_37Check]; decide
theorem seed900_39Check : fee 900 4 (38+1) = 40295143 := by rw [fee,seed900_38Check]; decide
theorem seed900_40Check : fee 900 4 (39+1) = 48406046 := by rw [fee,seed900_39Check]; decide
theorem seed900_41Check : fee 900 4 (40+1) = 58148416 := by rw [fee,seed900_40Check]; decide
theorem seed900_42Check : fee 900 4 (41+1) = 69850401 := by rw [fee,seed900_41Check]; decide
theorem seed900_43Check : fee 900 4 (42+1) = 83906171 := by rw [fee,seed900_42Check]; decide
theorem seed900_44Check : fee 900 4 (43+1) = 100789183 := by rw [fee,seed900_43Check]; decide
theorem seed900_45Check : fee 900 4 (44+1) = 121068106 := by rw [fee,seed900_44Check]; decide
theorem seed900_46Check : fee 900 4 (45+1) = 145426014 := by rw [fee,seed900_45Check]; decide
theorem seed900_47Check : fee 900 4 (46+1) = 174683378 := by rw [fee,seed900_46Check]; decide
theorem seed900_48Check : fee 900 4 (47+1) = 209825685 := by rw [fee,seed900_47Check]; decide
theorem seed900_49Check : fee 900 4 (48+1) = 252036664 := by rw [fee,seed900_48Check]; decide
theorem seed900_50Check : fee 900 4 (49+1) = 302738131 := by rw [fee,seed900_49Check]; decide
theorem seed900_51Check : fee 900 4 (50+1) = 363637900 := by rw [fee,seed900_50Check]; decide
theorem seed900_52Check : fee 900 4 (51+1) = 436787300 := by rw [fee,seed900_51Check]; decide
theorem seed900_53Check : fee 900 4 (52+1) = 524650275 := by rw [fee,seed900_52Check]; decide
theorem seed900_54Check : fee 900 4 (53+1) = 630186369 := by rw [fee,seed900_53Check]; decide
theorem seed900_55Check : fee 900 4 (54+1) = 756950430 := by rw [fee,seed900_54Check]; decide
theorem seed900_56Check : fee 900 4 (55+1) = 909212337 := by rw [fee,seed900_55Check]; decide
theorem seed900_57Check : fee 900 4 (56+1) = 1092100833 := by rw [fee,seed900_56Check]; decide
theorem seed900_58Check : fee 900 4 (57+1) = 1311776277 := by rw [fee,seed900_57Check]; decide
theorem seed900_59Check : fee 900 4 (58+1) = 1575638145 := by rw [fee,seed900_58Check]; decide
theorem seed900_60Check : fee 900 4 (59+1) = 1892574278 := by rw [fee,seed900_59Check]; decide
theorem seed900_61Check : fee 900 4 (60+1) = 2273260253 := by rw [fee,seed900_60Check]; decide
theorem seed900_62Check : fee 900 4 (61+1) = 2730518976 := by rw [fee,seed900_61Check]; decide
theorem seed900_63Check : fee 900 4 (62+1) = 3279752608 := by rw [fee,seed900_62Check]; decide
theorem seed900_64Check : fee 900 4 (63+1) = 3939461359 := by rw [fee,seed900_63Check]; decide
theorem seed900_65Check : fee 900 4 (64+1) = 4731866652 := by rw [fee,seed900_64Check]; decide
theorem seed900_66Check : fee 900 4 (65+1) = 5683659617 := by rw [fee,seed900_65Check]; decide
theorem seed900_67Check : fee 900 4 (66+1) = 6826900147 := by rw [fee,seed900_66Check]; decide
theorem seed900_68Check : fee 900 4 (67+1) = 8200096797 := by rw [fee,seed900_67Check]; decide
theorem seed900_69Check : fee 900 4 (68+1) = 9849503889 := by rw [fee,seed900_68Check]; decide
theorem seed900_70Check : fee 900 4 (69+1) = 11830679530 := by rw [fee,seed900_69Check]; decide
theorem seed900_71Check : fee 900 4 (70+1) = 14210357019 := by rw [fee,seed900_70Check]; decide
theorem seed900_72Check : fee 900 4 (71+1) = 17068692661 := by rw [fee,seed900_71Check]; decide
theorem seed900_73Check : fee 900 4 (72+1) = 20501965734 := by rw [fee,seed900_72Check]; decide
theorem seed900_74Check : fee 900 4 (73+1) = 24625821525 := by rw [fee,seed900_73Check]; decide
theorem seed900_75Check : fee 900 4 (74+1) = 29579166694 := by rw [fee,seed900_74Check]; decide
theorem seed900_76Check : fee 900 4 (75+1) = 35528848157 := by rw [fee,seed900_75Check]; decide
theorem seed900_77Check : fee 900 4 (76+1) = 42675273109 := by rw [fee,seed900_76Check]; decide
theorem seed900_78Check : fee 900 4 (77+1) = 51259159476 := by rw [fee,seed900_77Check]; decide
theorem seed900_79Check : fee 900 4 (78+1) = 61569644179 := by rw [fee,seed900_78Check]; decide
theorem seed900_80Check : fee 900 4 (79+1) = 73954022337 := by rw [fee,seed900_79Check]; decide
theorem seed900_81Check : fee 900 4 (80+1) = 88829445441 := by rw [fee,seed900_80Check]; decide
theorem seed900_82Check : fee 900 4 (81+1) = 106696972552 := by rw [fee,seed900_81Check]; decide
theorem seed900_83Check : fee 900 4 (82+1) = 128158447822 := by rw [fee,seed900_82Check]; decide
theorem seed7000_0Check : fee 7000 2 (0) = 9371 := by decide
theorem seed7000_1Check : fee 7000 2 (0+1) = 17034 := by rw [fee,seed7000_0Check]; decide
theorem seed7000_2Check : fee 7000 2 (1+1) = 26238 := by rw [fee,seed7000_1Check]; decide
theorem seed7000_3Check : fee 7000 2 (2+1) = 37292 := by rw [fee,seed7000_2Check]; decide
theorem seed7000_4Check : fee 7000 2 (3+1) = 50567 := by rw [fee,seed7000_3Check]; decide
theorem seed7000_5Check : fee 7000 2 (4+1) = 66511 := by rw [fee,seed7000_4Check]; decide
theorem seed7000_6Check : fee 7000 2 (5+1) = 85659 := by rw [fee,seed7000_5Check]; decide
theorem seed7000_7Check : fee 7000 2 (6+1) = 108656 := by rw [fee,seed7000_6Check]; decide
theorem seed7000_8Check : fee 7000 2 (7+1) = 136290 := by rw [fee,seed7000_7Check]; decide
theorem seed7000_9Check : fee 7000 2 (8+1) = 169478 := by rw [fee,seed7000_8Check]; decide
theorem seed7000_10Check : fee 7000 2 (9+1) = 209337 := by rw [fee,seed7000_9Check]; decide
theorem seed7000_11Check : fee 7000 2 (10+1) = 257222 := by rw [fee,seed7000_10Check]; decide
theorem seed7000_12Check : fee 7000 2 (11+1) = 314732 := by rw [fee,seed7000_11Check]; decide
theorem seed7000_13Check : fee 7000 2 (12+1) = 383816 := by rw [fee,seed7000_12Check]; decide
theorem seed7000_14Check : fee 7000 2 (13+1) = 466786 := by rw [fee,seed7000_13Check]; decide
theorem seed7000_15Check : fee 7000 2 (14+1) = 566447 := by rw [fee,seed7000_14Check]; decide
theorem seed7000_16Check : fee 7000 2 (15+1) = 686155 := by rw [fee,seed7000_15Check]; decide
theorem seed7000_17Check : fee 7000 2 (16+1) = 829938 := by rw [fee,seed7000_16Check]; decide
theorem seed7000_18Check : fee 7000 2 (17+1) = 1002651 := by rw [fee,seed7000_17Check]; decide
theorem seed7000_19Check : fee 7000 2 (18+1) = 1210108 := by rw [fee,seed7000_18Check]; decide
theorem seed7000_20Check : fee 7000 2 (19+1) = 1459292 := by rw [fee,seed7000_19Check]; decide
theorem seed7000_21Check : fee 7000 2 (20+1) = 1758591 := by rw [fee,seed7000_20Check]; decide
theorem seed7000_22Check : fee 7000 2 (21+1) = 2118093 := by rw [fee,seed7000_21Check]; decide
theorem seed7000_23Check : fee 7000 2 (22+1) = 2549912 := by rw [fee,seed7000_22Check]; decide
theorem seed7000_24Check : fee 7000 2 (23+1) = 3068584 := by rw [fee,seed7000_23Check]; decide
theorem seed7000_25Check : fee 7000 2 (24+1) = 3691581 := by rw [fee,seed7000_24Check]; decide
theorem seed7000_26Check : fee 7000 2 (25+1) = 4439887 := by rw [fee,seed7000_25Check]; decide
theorem seed7000_27Check : fee 7000 2 (26+1) = 5338718 := by rw [fee,seed7000_26Check]; decide
theorem seed7000_28Check : fee 7000 2 (27+1) = 6418344 := by rw [fee,seed7000_27Check]; decide
theorem seed7000_29Check : fee 7000 2 (28+1) = 7715133 := by rw [fee,seed7000_28Check]; decide
theorem seed7000_30Check : fee 7000 2 (29+1) = 9272764 := by rw [fee,seed7000_29Check]; decide
theorem seed7000_31Check : fee 7000 2 (30+1) = 11143695 := by rw [fee,seed7000_30Check]; decide
theorem seed7000_32Check : fee 7000 2 (31+1) = 13390957 := by rw [fee,seed7000_31Check]; decide
theorem seed7000_33Check : fee 7000 2 (32+1) = 16090236 := by rw [fee,seed7000_32Check]; decide
theorem seed7000_34Check : fee 7000 2 (33+1) = 19332459 := by rw [fee,seed7000_33Check]; decide
theorem seed7000_35Check : fee 7000 2 (34+1) = 23226844 := by rw [fee,seed7000_34Check]; decide
theorem seed7000_36Check : fee 7000 2 (35+1) = 27904563 := by rw [fee,seed7000_35Check]; decide
theorem seed7000_37Check : fee 7000 2 (36+1) = 33523181 := by rw [fee,seed7000_36Check]; decide
theorem seed7000_38Check : fee 7000 2 (37+1) = 40271948 := by rw [fee,seed7000_37Check]; decide
theorem seed7000_39Check : fee 7000 2 (38+1) = 48378183 := by rw [fee,seed7000_38Check]; decide
theorem seed7000_40Check : fee 7000 2 (39+1) = 58114938 := by rw [fee,seed7000_39Check]; decide
theorem seed7000_41Check : fee 7000 2 (40+1) = 69810194 := by rw [fee,seed7000_40Check]; decide
theorem seed7000_42Check : fee 7000 2 (41+1) = 83857882 := by rw [fee,seed7000_41Check]; decide
theorem seed7000_43Check : fee 7000 2 (42+1) = 100731173 := by rw [fee,seed7000_42Check]; decide
theorem seed7000_44Check : fee 7000 2 (43+1) = 120998431 := by rw [fee,seed7000_43Check]; decide
theorem seed7000_45Check : fee 7000 2 (44+1) = 145342333 := by rw [fee,seed7000_44Check]; decide
theorem seed7000_46Check : fee 7000 2 (45+1) = 174582862 := by rw [fee,seed7000_45Check]; decide
theorem seed7000_47Check : fee 7000 2 (46+1) = 209704951 := by rw [fee,seed7000_46Check]; decide
theorem seed7000_48Check : fee 7000 2 (47+1) = 251891648 := by rw [fee,seed7000_47Check]; decide
theorem seed7000_49Check : fee 7000 2 (48+1) = 302563949 := by rw [fee,seed7000_48Check]; decide
theorem seed7000_50Check : fee 7000 2 (49+1) = 363428680 := by rw [fee,seed7000_49Check]; decide
theorem seed7000_51Check : fee 7000 2 (50+1) = 436535998 := by rw [fee,seed7000_50Check]; decide
theorem seed7000_52Check : fee 7000 2 (51+1) = 524348422 := by rw [fee,seed7000_51Check]; decide
theorem seed7000_53Check : fee 7000 2 (52+1) = 629823799 := by rw [fee,seed7000_52Check]; decide
theorem seed7000_54Check : fee 7000 2 (53+1) = 756514929 := by rw [fee,seed7000_53Check]; decide
theorem seed7000_55Check : fee 7000 2 (54+1) = 908689237 := by rw [fee,seed7000_54Check]; decide
theorem seed7000_56Check : fee 7000 2 (55+1) = 1091472513 := by rw [fee,seed7000_55Check]; decide
theorem seed7000_57Check : fee 7000 2 (56+1) = 1311021571 := by rw [fee,seed7000_56Check]; decide
theorem seed7000_58Check : fee 7000 2 (57+1) = 1574731635 := by rw [fee,seed7000_57Check]; decide
theorem seed7000_59Check : fee 7000 2 (58+1) = 1891485429 := by rw [fee,seed7000_58Check]; decide
theorem seed7000_60Check : fee 7000 2 (59+1) = 2271952389 := by rw [fee,seed7000_59Check]; decide
theorem seed7000_61Check : fee 7000 2 (60+1) = 2728948043 := by rw [fee,seed7000_60Check]; decide
theorem seed7000_62Check : fee 7000 2 (61+1) = 3277865690 := by rw [fee,seed7000_61Check]; decide
theorem seed7000_63Check : fee 7000 2 (62+1) = 3937194896 := by rw [fee,seed7000_62Check]; decide
theorem seed7000_64Check : fee 7000 2 (63+1) = 4729144302 := by rw [fee,seed7000_63Check]; decide
theorem seed7000_65Check : fee 7000 2 (64+1) = 5680389680 := by rw [fee,seed7000_64Check]; decide
theorem seed7000_66Check : fee 7000 2 (65+1) = 6822972482 := by rw [fee,seed7000_65Check]; decide
theorem seed7000_67Check : fee 7000 2 (66+1) = 8195379105 := by rw [fee,seed7000_66Check]; decide
theorem seed7000_68Check : fee 7000 2 (67+1) = 9843837261 := by rw [fee,seed7000_67Check]; decide
theorem seed7000_69Check : fee 7000 2 (68+1) = 11823873098 := by rw [fee,seed7000_68Check]; decide
theorem seed7000_70Check : fee 7000 2 (69+1) = 14202181514 := by rw [fee,seed7000_69Check]; decide
theorem seed7000_71Check : fee 7000 2 (70+1) = 17058872702 := by rw [fee,seed7000_70Check]; decide
theorem seed7000_72Check : fee 7000 2 (71+1) = 20490170547 := by rw [fee,seed7000_71Check]; decide
theorem seed7000_73Check : fee 7000 2 (72+1) = 24611653806 := by rw [fee,seed7000_72Check]; decide
theorem seed7000_74Check : fee 7000 2 (73+1) = 29562149220 := by rw [fee,seed7000_73Check]; decide
theorem seed7000_75Check : fee 7000 2 (74+1) = 35508407721 := by rw [fee,seed7000_74Check]; decide
theorem seed7000_76Check : fee 7000 2 (75+1) = 42650721199 := by rw [fee,seed7000_75Check]; decide
theorem seed7000_77Check : fee 7000 2 (76+1) = 51229669094 := by rw [fee,seed7000_76Check]; decide
theorem seed7000_78Check : fee 7000 2 (77+1) = 61534221980 := by rw [fee,seed7000_77Check]; decide
theorem seed7000_79Check : fee 7000 2 (78+1) = 73911475171 := by rw [fee,seed7000_78Check]; decide
theorem seed7000_80Check : fee 7000 2 (79+1) = 88778340161 := by rw [fee,seed7000_79Check]; decide
theorem seed7000_81Check : fee 7000 2 (80+1) = 106635587745 := by rw [fee,seed7000_80Check]; decide
theorem seed7000_82Check : fee 7000 2 (81+1) = 128084715820 := by rw [fee,seed7000_81Check]; decide

theorem amountCheck :
    fee 900 4 83 = 128158447822 ∧ fee 7000 2 82 = 128084715820 :=
    ⟨seed900_83Check,seed7000_82Check⟩
theorem verified {s t x : Nat} (w : Run s t x)
    (k : (s = 900 ∧ t ≤ 1000) ∨ (s = 7000 ∧ t ≤ 986)) :
    4473933 * x + 256 * 268435456 < 2147483647 * 268435456 := by
  rcases k with ⟨k,h⟩ | ⟨k,h⟩
  · subst s
    have v := paidFee 900 4 83 (by decide) w h
    rw [amountCheck.1] at v
    omega
  · subst s
    have v := paidFee 7000 2 82 (by decide) w h
    rw [amountCheck.2] at v
    omega

def safe (s : Nat) : Bool := decide (4473933 * s + 256 * 268435456 < 2147483647 * 268435456)
def budget (t h c f e : Nat) := t + 20 + e - (h+c+f)
theorem cap (t h c f e n : Nat) (a : n+h+c+f ≤ t+20+e) :
    n ≤ budget t h c f e := by unfold budget;omega
theorem paid {g g₂ g₃ g₄ g₆ g₉ u : Nat}
    (b : g ≤ 2357)
    (d2 : 95 ≤ g₂) (d3 : 199 ≤ g₃) (d4 : 297 ≤ g₄)
    (d6 : 663 ≤ g₆) (d9 : 1371 ≤ g₉)
    (h2 : g₂ + 377 + 990 ≤ g) (h3 : g₃ + 299 + 990 ≤ g)
    (h4 : g₄ + 214 + 990 ≤ g) (h6 : g₆ + 990 ≤ g)
    (h9 : g₉ + 477 ≤ g) (last : u + g₉ + 222 ≤ g + 20) :
    g₂ + 26 - 37 ≤ 979 ∧ g₃ + 20 - g₂ - 37 ≤ 956 ∧
    g₄ + 26 - g₃ - 37 ≤ 943 ∧ g₆ + 20 - g₄ - 111 ≤ 979 ∧
    g₉ + 28 - g₆ - 259 ≤ 986 ∧ u ≤ 784 := by omega
theorem cut (a b c d : Nat)
    (h : a + b + c + d ≤ 2357 + 28) (ha : 663 ≤ a)
    (hc : 259 ≤ c) (hd : 477 ≤ d) : b ≤ 986 := by omega
theorem gapCheck : 2378 ≥ 2357 ∧ 2387 ≥ 2357 ∧ 2400 ≥ 2357 ∧
    2364 ≥ 2357 ∧ 2357 ≥ 2357 ∧ 2559 ≥ 2357 := by decide
theorem dangerCheck :
    safe 128158447822 ∧ safe 128084715820 ∧
    ¬safe 130095226166 ∧ ¬safe 129699397571 := by decide
theorem ordinaryCheck :
    budget 2357 0 37 1367 6 ≤ 1000 ∧
    budget 2357 95 37 1289 0 ≤ 986 ∧
    budget 2357 199 37 1204 6 ≤ 986 ∧
    budget 2357 297 111 990 0 ≤ 986 ∧
    budget 2357 663 259 477 8 ≤ 986 ∧
    budget 2357 1371 0 222 0 ≤ 986 := by decide
theorem lateCheck :
    budget 2357 0 37 1402 6 ≤ 1000 ∧
    budget 2357 95 37 1324 0 ≤ 986 ∧
    budget 2357 199 37 1239 6 ≤ 986 ∧
    budget 2357 297 111 1025 0 ≤ 986 ∧
    budget 2357 663 259 512 8 ≤ 986 ∧
    budget 2357 1371 0 407 0 ≤ 986 := by decide
theorem earlyCheck :
    budget 2357 0 37 1411 6 ≤ 1000 ∧
    budget 2357 95 37 1333 0 ≤ 986 ∧
    budget 2357 199 37 1248 6 ≤ 986 ∧
    budget 2357 297 111 1034 0 ≤ 986 ∧
    budget 2357 663 259 521 8 ≤ 986 ∧
    budget 2357 1371 0 521 0 ≤ 986 := by decide
#print axioms gmono
#print axioms pmono
#print axioms over
#print axioms extra
#print axioms delay
#print axioms mono
#print axioms joinGrowth
#print axioms inc
#print axioms append
#print axioms fresh
#print axioms twelve
#print axioms advance
#print axioms paidFee
#print axioms seed900_0Check
#print axioms seed900_1Check
#print axioms seed900_2Check
#print axioms seed900_3Check
#print axioms seed900_4Check
#print axioms seed900_5Check
#print axioms seed900_6Check
#print axioms seed900_7Check
#print axioms seed900_8Check
#print axioms seed900_9Check
#print axioms seed900_10Check
#print axioms seed900_11Check
#print axioms seed900_12Check
#print axioms seed900_13Check
#print axioms seed900_14Check
#print axioms seed900_15Check
#print axioms seed900_16Check
#print axioms seed900_17Check
#print axioms seed900_18Check
#print axioms seed900_19Check
#print axioms seed900_20Check
#print axioms seed900_21Check
#print axioms seed900_22Check
#print axioms seed900_23Check
#print axioms seed900_24Check
#print axioms seed900_25Check
#print axioms seed900_26Check
#print axioms seed900_27Check
#print axioms seed900_28Check
#print axioms seed900_29Check
#print axioms seed900_30Check
#print axioms seed900_31Check
#print axioms seed900_32Check
#print axioms seed900_33Check
#print axioms seed900_34Check
#print axioms seed900_35Check
#print axioms seed900_36Check
#print axioms seed900_37Check
#print axioms seed900_38Check
#print axioms seed900_39Check
#print axioms seed900_40Check
#print axioms seed900_41Check
#print axioms seed900_42Check
#print axioms seed900_43Check
#print axioms seed900_44Check
#print axioms seed900_45Check
#print axioms seed900_46Check
#print axioms seed900_47Check
#print axioms seed900_48Check
#print axioms seed900_49Check
#print axioms seed900_50Check
#print axioms seed900_51Check
#print axioms seed900_52Check
#print axioms seed900_53Check
#print axioms seed900_54Check
#print axioms seed900_55Check
#print axioms seed900_56Check
#print axioms seed900_57Check
#print axioms seed900_58Check
#print axioms seed900_59Check
#print axioms seed900_60Check
#print axioms seed900_61Check
#print axioms seed900_62Check
#print axioms seed900_63Check
#print axioms seed900_64Check
#print axioms seed900_65Check
#print axioms seed900_66Check
#print axioms seed900_67Check
#print axioms seed900_68Check
#print axioms seed900_69Check
#print axioms seed900_70Check
#print axioms seed900_71Check
#print axioms seed900_72Check
#print axioms seed900_73Check
#print axioms seed900_74Check
#print axioms seed900_75Check
#print axioms seed900_76Check
#print axioms seed900_77Check
#print axioms seed900_78Check
#print axioms seed900_79Check
#print axioms seed900_80Check
#print axioms seed900_81Check
#print axioms seed900_82Check
#print axioms seed900_83Check
#print axioms seed7000_0Check
#print axioms seed7000_1Check
#print axioms seed7000_2Check
#print axioms seed7000_3Check
#print axioms seed7000_4Check
#print axioms seed7000_5Check
#print axioms seed7000_6Check
#print axioms seed7000_7Check
#print axioms seed7000_8Check
#print axioms seed7000_9Check
#print axioms seed7000_10Check
#print axioms seed7000_11Check
#print axioms seed7000_12Check
#print axioms seed7000_13Check
#print axioms seed7000_14Check
#print axioms seed7000_15Check
#print axioms seed7000_16Check
#print axioms seed7000_17Check
#print axioms seed7000_18Check
#print axioms seed7000_19Check
#print axioms seed7000_20Check
#print axioms seed7000_21Check
#print axioms seed7000_22Check
#print axioms seed7000_23Check
#print axioms seed7000_24Check
#print axioms seed7000_25Check
#print axioms seed7000_26Check
#print axioms seed7000_27Check
#print axioms seed7000_28Check
#print axioms seed7000_29Check
#print axioms seed7000_30Check
#print axioms seed7000_31Check
#print axioms seed7000_32Check
#print axioms seed7000_33Check
#print axioms seed7000_34Check
#print axioms seed7000_35Check
#print axioms seed7000_36Check
#print axioms seed7000_37Check
#print axioms seed7000_38Check
#print axioms seed7000_39Check
#print axioms seed7000_40Check
#print axioms seed7000_41Check
#print axioms seed7000_42Check
#print axioms seed7000_43Check
#print axioms seed7000_44Check
#print axioms seed7000_45Check
#print axioms seed7000_46Check
#print axioms seed7000_47Check
#print axioms seed7000_48Check
#print axioms seed7000_49Check
#print axioms seed7000_50Check
#print axioms seed7000_51Check
#print axioms seed7000_52Check
#print axioms seed7000_53Check
#print axioms seed7000_54Check
#print axioms seed7000_55Check
#print axioms seed7000_56Check
#print axioms seed7000_57Check
#print axioms seed7000_58Check
#print axioms seed7000_59Check
#print axioms seed7000_60Check
#print axioms seed7000_61Check
#print axioms seed7000_62Check
#print axioms seed7000_63Check
#print axioms seed7000_64Check
#print axioms seed7000_65Check
#print axioms seed7000_66Check
#print axioms seed7000_67Check
#print axioms seed7000_68Check
#print axioms seed7000_69Check
#print axioms seed7000_70Check
#print axioms seed7000_71Check
#print axioms seed7000_72Check
#print axioms seed7000_73Check
#print axioms seed7000_74Check
#print axioms seed7000_75Check
#print axioms seed7000_76Check
#print axioms seed7000_77Check
#print axioms seed7000_78Check
#print axioms seed7000_79Check
#print axioms seed7000_80Check
#print axioms seed7000_81Check
#print axioms seed7000_82Check
#print axioms amountCheck
#print axioms verified
#print axioms cap
#print axioms paid
#print axioms cut
#print axioms gapCheck
#print axioms dangerCheck
#print axioms ordinaryCheck
#print axioms lateCheck
#print axioms earlyCheck
end Tumbler
