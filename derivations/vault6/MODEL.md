# vault6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Vault.lean](Vault.lean)

- [Rules.lean](#src-rules-lean)
- [Steps.lean](#src-steps-lean)
- [va_change.py](#src-va-change-py)
- [va_check.py](#src-va-check-py)
- [va_contact.py](#src-va-contact-py)
- [va_filter.py](#src-va-filter-py)
- [va_finish.py](#src-va-finish-py)
- [va_hour.py](#src-va-hour-py)
- [va_lean.py](#src-va-lean-py)
- [va_next.py](#src-va-next-py)
- [va_prices.py](#src-va-prices-py)
- [va_source.py](#src-va-source-py)
- [va_spawn.py](#src-va-spawn-py)
- [va_tests.py](#src-va-tests-py)
- [vault_ask.py](#src-vault-ask-py)
- [vault_door.py](#src-vault-door-py)
- [vault_dye.py](#src-vault-dye-py)
- [vault_feed.py](#src-vault-feed-py)
- [vault_jump.py](#src-vault-jump-py)
- [vault_late.py](#src-vault-late-py)
- [vault_lower.py](#src-vault-lower-py)
- [vault_mill.py](#src-vault-mill-py)
- [vault_origin.py](#src-vault-origin-py)
- [vault_slope.py](#src-vault-slope-py)
- [vault_transfer.py](#src-vault-transfer-py)
- [vault_wake.py](#src-vault-wake-py)
- [vc_high.py](#src-vc-high-py)
- [vc_market.py](#src-vc-market-py)
- [vc_spine.py](#src-vc-spine-py)
- [vc_trial.py](#src-vc-trial-py)
- [verify_vault.py](#src-verify-vault-py)

<a id="src-rules-lean"></a>
## Rules.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 24000000
set_option maxRecDepth 7000
namespace Vault

/- The scalar trace certifies coverage and refusal at each tested horizon.
   These lemmas concern its logical use, not equality of concrete value functions. -/
theorem keepAtCut {α β : Type} {edge : α → β → Prop} {bad : β → Prop}
    {scope : α → Prop} (contains : ∀ a b, edge a b → bad b → scope a)
    (refined : ∀ a b, scope a → edge a b → ¬ bad b) :
    ∀ a b, edge a b → ¬ bad b := by
  intro a b e h
  exact refined a b (contains a b e h) e h

theorem noValueAssumption {α β : Type} {x : α} {cover : α → β → Prop}
    {ruin : α → Prop} {hit : β → Prop} (present : ∃ b, cover x b)
    (necessary : ∀ b, cover x b → ruin x → hit b)
    (rejected : ∀ b, cover x b → ¬hit b) : ¬ruin x := by
  obtain ⟨b,h⟩ := present
  exact fun u => rejected b h (necessary b h u)

theorem moveStart (h v : Nat) (move : 112 ≤ h)
    (wait : v ≤ h+9 → 122 ≤ v) : 122 ≤ v := by omega
theorem firstMotion : (8+18)*16667 < 500000 ∧
    2134+6+5<2212 ∧ 130000+205000<6*59940 := by decide
theorem motor (r d t : Nat) (rider : 122 ≤ r) (order : r+d≤t+1) :
    (109+d)+12 ≤ t := by omega
theorem ingress (d i p : Nat) (later : p ≤ d)
    (maximal : p+i ≤ 121 → False) : 122 ≤ d+i := by
  by_cases h : p+i ≤ 121
  · exact False.elim (maximal h)
  · omega

-- A warm lease of length L begun on a chargeable action m lasts at most
-- to m+L-1. Synthetic early dates are paid lower bounds, not real timestamps.
theorem lease (j d i M L m : Nat) (bound : m ≤ M) (still : d+i < m+L)
    (first : j ≤ d) :
    j+(d-j+i) < M+L := by omega
theorem absoluteExpiry (d j k T r L m a : Nat) (paid : T ≤ a)
    (seen : k+j+a < m+L) (last : m ≤ a+r) (tag : d=T+j) :
    d+k < T+r+L ∧ d ≤ a+j := by omega
theorem twoClocks (n b f r : Nat) (origin : n+b≤f)
    (cold : b=10 ∧ 214≤n ∨ b=12 ∧ 212≤n) (paid : f≤r) :
    224≤r := by omega
theorem rowWindow (n i v T : Nat) (late : n≤T+i+21) (p : 21≤v) :
    n≤T+i+v := by omega
theorem actualArm (d i j k T u v h n : Nat) (quote : 212≤n)
    (minFee : T+12≤h) (eta : h+i≤u) (steps : k≤v) (same : T+i=d+j)
    (refusal : n ≤ d+j+k) : 224≤u+v := by omega
theorem actualCold (d i j k T u v h : Nat) (minFee : T+10≤h)
    (eta : h+i≤u) (steps : k≤v) (same : T+i=d+j)
    (refusal : 214≤d+j+k) : 224≤u+v := by omega
theorem reload (u n k v : Nat) (first : 155≤u) (born : 27≤n)
    (east : 21≤k) (pay : n+k+26≤v) : 224≤u+v := by omega
theorem lateArrival (d i v : Nat) (h : 201≤d) (k : 2≤i) (r : 21≤v) :
    224≤d+i+v := by omega
theorem twoRooms (u c f s v : Nat) (a : 124 ≤ u) (b : 157 ≤ c)
    (x : 1 ≤ f) (y : 1 ≤ s) (z : 21 ≤ v) : 304≤u+c+f+s+v := by omega
theorem earlyLow (d e h u c v : Nat) (i : 105≤d) (k : 1≤e)
    (l : 1≤h) (s : 22≤u) (camera : 157≤c) (paid : 21≤v) :
    304≤d+e+h+u+c+v := by omega
theorem many (t x v : Nat) (d : 105≤t) (cams : 40+4*37≤x) (k : 15≤v) :
    304≤t+x+v := by omega
theorem pass (t c : Nat) (x : 224≤t) (y : 80≤c) : 304≤t+c := by omega
theorem wash (n : Nat) (passage : 36≤n) : 25<n ∧ 33<n := by omega
theorem noMotor (k : Nat) (a : k≤21) (n : Nat) (b : 8+n≤k+2) :
    n≤15 := by omega
-- Only a first crossing of 1291 or 1304 is queried; 1328 has no effect
-- below these targets. Values are milli-height ceilings, not binary floats.
def slat (y : Nat) : Nat :=
  if y < 1269000 then y else
  if y < 1282000 then max y (min 1289000 (y+1000))
  else max y (min 1289000 (y+7000))
theorem ordered (x y : Nat) (h : x ≤ y) : slat x ≤ slat y := by
  unfold slat
  repeat' split
  all_goals omega
def rise (start rate : Nat) : Nat → Nat
  | 0 => start
  | n+1 => slat (rise start rate n) + rate
theorem stairs (p q r d : Nat) (h : p ≤ q) : rise p r d ≤ rise q r d := by
  induction d with
  | zero => exact h
  | succ i ih => exact Nat.add_le_add_right (ordered _ _ ih) _
theorem upOne (p r d : Nat) : rise p r d ≤ rise p r (d+1) := by
  change rise p r d ≤ slat (rise p r d) + r
  unfold slat
  repeat' split
  all_goals omega
theorem later (p r i j : Nat) (h : i ≤ j) : rise p r i ≤ rise p r j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (upOne _ _ _)
theorem literalBody : rise 1211000 4001 21 = 1301003 ∧
    rise 1215000 5000 15 = 1299000 ∧ rise 1158000 4001 15 < 1291000 := by decide +kernel
theorem quietClock (p n : Nat) (h : p ≤ 1211000) (t : n ≤ 21) :
    rise p 4001 n < 1304000 := by
  have a := Nat.le_trans (stairs p 1211000 4001 n h) (later _ _ n 21 t)
  have x := literalBody.left
  omega
~~~~~~

<a id="src-steps-lean"></a>
## Steps.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 24000000
set_option maxRecDepth 7000
namespace Vault

/- The scalar trace certifies coverage and refusal at each tested horizon.
   These lemmas concern its logical use, not equality of concrete value functions. -/
theorem keepAtCut {α β : Type} {edge : α → β → Prop} {bad : β → Prop}
    {scope : α → Prop} (contains : ∀ a b, edge a b → bad b → scope a)
    (refined : ∀ a b, scope a → edge a b → ¬ bad b) :
    ∀ a b, edge a b → ¬ bad b := by
  intro a b e h
  exact refined a b (contains a b e h) e h

theorem noValueAssumption {α β : Type} {x : α} {cover : α → β → Prop}
    {ruin : α → Prop} {hit : β → Prop} (present : ∃ b, cover x b)
    (necessary : ∀ b, cover x b → ruin x → hit b)
    (rejected : ∀ b, cover x b → ¬hit b) : ¬ruin x := by
  obtain ⟨b,h⟩ := present
  exact fun u => rejected b h (necessary b h u)

theorem moveStart (h v : Nat) (move : 112 ≤ h)
    (wait : v ≤ h+9 → 122 ≤ v) : 122 ≤ v := by omega
theorem firstMotion : (8+18)*16667 < 500000 ∧
    2134+6+5<2212 ∧ 130000+205000<6*59940 := by decide
theorem motor (r d t : Nat) (rider : 122 ≤ r) (order : r+d≤t+1) :
    (109+d)+12 ≤ t := by omega
theorem ingress (d i p : Nat) (later : p ≤ d)
    (maximal : p+i ≤ 121 → False) : 122 ≤ d+i := by
  by_cases h : p+i ≤ 121
  · exact False.elim (maximal h)
  · omega

-- A warm lease of length L begun on a chargeable action m lasts at most
-- to m+L-1. Synthetic early dates are paid lower bounds, not real timestamps.
theorem lease (j d i M L m : Nat) (bound : m ≤ M) (still : d+i < m+L)
    (first : j ≤ d) :
    j+(d-j+i) < M+L := by omega
theorem absoluteExpiry (d j k T r L m a : Nat) (paid : T ≤ a)
    (seen : k+j+a < m+L) (last : m ≤ a+r) (tag : d=T+j) :
    d+k < T+r+L ∧ d ≤ a+j := by omega
theorem twoClocks (n b f r : Nat) (origin : n+b≤f)
    (cold : b=10 ∧ 214≤n ∨ b=12 ∧ 212≤n) (paid : f≤r) :
    224≤r := by omega
theorem rowWindow (n i v T : Nat) (late : n≤T+i+21) (p : 21≤v) :
    n≤T+i+v := by omega
theorem actualArm (d i j k T u v h n : Nat) (quote : 212≤n)
    (minFee : T+12≤h) (eta : h+i≤u) (steps : k≤v) (same : T+i=d+j)
    (refusal : n ≤ d+j+k) : 224≤u+v := by omega
theorem actualCold (d i j k T u v h : Nat) (minFee : T+10≤h)
    (eta : h+i≤u) (steps : k≤v) (same : T+i=d+j)
    (refusal : 214≤d+j+k) : 224≤u+v := by omega
theorem reload (u n k v : Nat) (first : 155≤u) (born : 27≤n)
    (east : 21≤k) (pay : n+k+26≤v) : 224≤u+v := by omega
theorem lateArrival (d i v : Nat) (h : 201≤d) (k : 2≤i) (r : 21≤v) :
    224≤d+i+v := by omega
theorem twoRooms (u c f s v : Nat) (a : 124 ≤ u) (b : 157 ≤ c)
    (x : 1 ≤ f) (y : 1 ≤ s) (z : 21 ≤ v) : 304≤u+c+f+s+v := by omega
theorem earlyLow (d e h u c v : Nat) (i : 105≤d) (k : 1≤e)
    (l : 1≤h) (s : 22≤u) (camera : 157≤c) (paid : 21≤v) :
    304≤d+e+h+u+c+v := by omega
theorem many (t x v : Nat) (d : 105≤t) (cams : 40+4*37≤x) (k : 15≤v) :
    304≤t+x+v := by omega
theorem pass (t c : Nat) (x : 224≤t) (y : 80≤c) : 304≤t+c := by omega
theorem wash (n : Nat) (passage : 36≤n) : 25<n ∧ 33<n := by omega
theorem noMotor (k : Nat) (a : k≤21) (n : Nat) (b : 8+n≤k+2) :
    n≤15 := by omega
-- Only a first crossing of 1291 or 1304 is queried; 1328 has no effect
-- below these targets. Values are milli-height ceilings, not binary floats.
def slat (y : Nat) : Nat :=
  if y < 1269000 then y else
  if y < 1282000 then max y (min 1289000 (y+1000))
  else max y (min 1289000 (y+7000))
theorem ordered (x y : Nat) (h : x ≤ y) : slat x ≤ slat y := by
  unfold slat
  repeat' split
  all_goals omega
def rise (start rate : Nat) : Nat → Nat
  | 0 => start
  | n+1 => slat (rise start rate n) + rate
theorem stairs (p q r d : Nat) (h : p ≤ q) : rise p r d ≤ rise q r d := by
  induction d with
  | zero => exact h
  | succ i ih => exact Nat.add_le_add_right (ordered _ _ ih) _
theorem upOne (p r d : Nat) : rise p r d ≤ rise p r (d+1) := by
  change rise p r d ≤ slat (rise p r d) + r
  unfold slat
  repeat' split
  all_goals omega
theorem later (p r i j : Nat) (h : i ≤ j) : rise p r i ≤ rise p r j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (upOne _ _ _)
theorem literalBody : rise 1211000 4001 21 = 1301003 ∧
    rise 1215000 5000 15 = 1299000 ∧ rise 1158000 4001 15 < 1291000 := by decide +kernel
theorem quietClock (p n : Nat) (h : p ≤ 1211000) (t : n ≤ 21) :
    rise p 4001 n < 1304000 := by
  have a := Nat.le_trans (stairs p 1211000 4001 n h) (later _ _ n 21 t)
  have x := literalBody.left
  omega

-- A low motor or a later transfer cannot buy an earlier upper-west exit.
def firstCaps : List (Nat × Nat) := [(102, 1137000), (103, 1137000), (106, 1137000), (109, 1137000), (103, 1170000), (107, 1170000), (104, 1190000), (107, 1200000), (109, 1211000), (109, 1200000), (106, 1142000), (106, 1196000), (110, 1138000), (110, 1158000), (110, 1188000), (110, 1198000), (110, 1208000), (110, 1211000), (111, 1138000), (111, 1158000), (111, 1188000), (111, 1198000), (111, 1208000), (111, 1211000), (113, 1138000), (113, 1158000), (113, 1188000), (113, 1198000), (113, 1208000), (113, 1211000), (115, 1138000), (115, 1158000), (115, 1188000), (115, 1198000), (115, 1208000), (115, 1211000), (119, 1211000)]

theorem allCaps : firstCaps.all (fun e => decide
    (rise e.2 4001 (127-e.1) < 1291000)) = true := by decide +kernel
theorem west (day cap t n H : Nat) (card : (day,cap) ∈ firstCaps)
    (a : day≤t) (b : H≤cap) (top : 1291000≤rise H 4001 n) :
    128 ≤ t+n := by
  have z : rise cap 4001 (127-day) < 1291000 :=
    of_decide_eq_true (List.all_eq_true.mp allCaps (day,cap) card)
  by_cases j : t+n≤127
  · have r : n≤127-day := by omega
    have e := Nat.le_trans (stairs _ _ 4001 n b) (later _ _ _ _ r)
    exact False.elim ((Nat.not_lt.mpr (Nat.le_trans top e)) z)
  · omega

abbrev Edge := Nat × Nat × Nat
inductive Travel (es : List Edge) : Nat → Nat → Prop where
  | root : Travel es 0 0
  | buy {i j c f n : Nat} : Travel es i f → (i,j,c) ∈ es → f+c ≤ n → Travel es j n
def Prices (p : Nat → Nat) (es : List Edge) : Bool :=
  es.all fun e => decide (p e.2.1 ≤ p e.1 + e.2.2)
theorem paid {es : List Edge} (p : Nat → Nat) (z : p 0 = 0)
    (k : Prices p es = true) {i f : Nat} (walk : Travel es i f) : p i ≤ f := by
  unfold Prices at k
  induction walk with
  | root => exact Nat.le_of_eq z
  | @buy i j c a n _ h y ih =>
    have b : p j ≤ p i + c := of_decide_eq_true (List.all_eq_true.mp k (i,j,c) h)
    omega

-- Payment at every DFA node is recomputed from the forward ledger.
def arrival : List Nat := [0, 226, 276, 344, 305, 263, 317, 317, 387, 317, 317, 385, 466, 346, 346, 375, 346, 300, 354, 354, 378, 365, 383, 447, 354, 337, 354, 354, 354, 354, 383, 354, 426, 507, 527, 588, 530, 545, 387, 407, 416, 471, 487, 428, 424, 510, 434, 502, 548, 551, 568, 586, 547, 687, 571, 512, 483, 457, 558, 524, 609, 500, 597, 624, 625, 605, 619, 565, 688, 622]
def toll (i : Nat) : Nat := arrival.getD i 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 276),
  (0, 3, 344),
  (0, 4, 305),
  (1, 1, 0),
  (1, 5, 37),
  (2, 1, 0),
  (2, 6, 41),
  (2, 7, 41),
  (2, 8, 740),
  (2, 9, 41),
  (2, 10, 41),
  (3, 1, 0),
  (3, 11, 41),
  (3, 12, 122),
  (4, 1, 0),
  (4, 13, 41),
  (4, 14, 41),
  (4, 15, 70),
  (4, 16, 41),
  (5, 1, 0),
  (5, 17, 37),
  (6, 1, 0),
  (6, 18, 37),
  (6, 19, 37),
  (6, 13, 37),
  (7, 1, 0),
  (7, 13, 41),
  (7, 20, 61),
  (7, 21, 48),
  (8, 1, 0),
  (8, 13, 41),
  (8, 22, 41),
  (8, 23, 60),
  (8, 16, 41),
  (9, 1, 0),
  (9, 17, 37),
  (9, 24, 37),
  (9, 25, 37),
  (9, 26, 37),
  (9, 27, 37),
  (9, 13, 37),
  (9, 28, 37),
  (9, 29, 37),
  (9, 16, 37),
  (10, 1, 0),
  (10, 6, 37),
  (10, 13, 37),
  (10, 22, 737),
  (10, 30, 737),
  (10, 9, 37),
  (10, 31, 37),
  (11, 1, 0),
  (11, 13, 41),
  (11, 32, 41),
  (11, 21, 41),
  (12, 1, 0),
  (12, 33, 41),
  (12, 34, 61),
  (12, 35, 122),
  (12, 36, 64),
  (12, 37, 79),
  (13, 1, 0),
  (13, 6, 41),
  (13, 38, 41),
  (13, 8, 41),
  (13, 9, 41),
  (13, 16, 41),
  (14, 1, 0),
  (14, 13, 41),
  (14, 39, 61),
  (14, 21, 41),
  (15, 1, 0),
  (15, 13, 41),
  (15, 22, 41),
  (15, 40, 41),
  (15, 41, 96),
  (16, 1, 0),
  (16, 6, 37),
  (16, 13, 37),
  (16, 22, 37),
  (16, 30, 37),
  (16, 9, 37),
  (16, 31, 37),
  (17, 1, 0),
  (17, 5, 37),
  (17, 25, 37),
  (18, 1, 0),
  (18, 26, 37),
  (19, 1, 0),
  (19, 26, 37),
  (19, 18, 37),
  (19, 6, 37),
  (19, 28, 37),
  (19, 29, 37),
  (20, 1, 0),
  (20, 22, 41),
  (20, 42, 109),
  (21, 1, 0),
  (21, 13, 41),
  (21, 22, 41),
  (21, 43, 63),
  (21, 16, 41),
  (22, 1, 0),
  (22, 13, 41),
  (22, 44, 41),
  (22, 21, 41),
  (23, 1, 0),
  (23, 13, 41),
  (23, 22, 41),
  (23, 40, 41),
  (23, 45, 84),
  (24, 1, 0),
  (24, 25, 37),
  (24, 26, 37),
  (25, 1, 0),
  (25, 17, 37),
  (25, 24, 37),
  (26, 1, 0),
  (26, 24, 37),
  (26, 25, 37),
  (26, 18, 37),
  (26, 27, 37),
  (26, 19, 37),
  (27, 1, 0),
  (27, 17, 37),
  (27, 24, 37),
  (27, 25, 37),
  (27, 26, 37),
  (28, 1, 0),
  (28, 24, 37),
  (28, 25, 37),
  (28, 26, 37),
  (28, 27, 37),
  (28, 19, 37),
  (28, 29, 37),
  (28, 9, 37),
  (29, 1, 0),
  (29, 17, 37),
  (29, 24, 37),
  (29, 25, 37),
  (29, 27, 37),
  (29, 19, 37),
  (29, 6, 37),
  (29, 13, 37),
  (29, 28, 37),
  (29, 9, 37),
  (30, 1, 0),
  (30, 13, 41),
  (30, 22, 41),
  (30, 46, 51),
  (30, 16, 41),
  (31, 1, 0),
  (31, 24, 37),
  (31, 25, 37),
  (31, 26, 37),
  (31, 18, 37),
  (31, 27, 37),
  (31, 19, 37),
  (31, 6, 37),
  (31, 28, 37),
  (31, 29, 37),
  (31, 9, 37),
  (31, 16, 37),
  (32, 1, 0),
  (32, 22, 41),
  (32, 47, 76),
  (33, 1, 0),
  (33, 22, 41),
  (33, 48, 41),
  (34, 1, 0),
  (34, 49, 41),
  (34, 50, 41),
  (35, 1, 0),
  (35, 34, 41),
  (35, 51, 41),
  (35, 52, 41),
  (35, 53, 99),
  (35, 37, 41),
  (36, 1, 0),
  (36, 22, 41),
  (36, 49, 41),
  (36, 54, 41),
  (36, 55, 41),
  (36, 37, 41),
  (37, 1, 0),
  (37, 49, 41),
  (37, 34, 41),
  (37, 51, 41),
  (37, 52, 41),
  (38, 1, 0),
  (38, 13, 41),
  (38, 44, 55),
  (38, 21, 48),
  (39, 1, 0),
  (39, 22, 41),
  (39, 56, 76),
  (40, 1, 0),
  (40, 13, 41),
  (40, 22, 41),
  (40, 57, 41),
  (40, 16, 41),
  (41, 1, 0),
  (41, 22, 41),
  (41, 49, 87),
  (41, 58, 87),
  (41, 55, 41),
  (41, 37, 87),
  (42, 1, 0),
  (42, 59, 41),
  (42, 34, 61),
  (42, 60, 122),
  (42, 52, 64),
  (42, 37, 79),
  (43, 1, 0),
  (43, 13, 41),
  (43, 22, 41),
  (43, 40, 41),
  (43, 45, 84),
  (44, 1, 0),
  (44, 22, 41),
  (44, 61, 76),
  (45, 1, 0),
  (45, 22, 41),
  (45, 49, 41),
  (45, 62, 87),
  (45, 55, 41),
  (45, 37, 41),
  (46, 1, 0),
  (46, 13, 41),
  (46, 22, 41),
  (46, 40, 41),
  (46, 45, 76),
  (47, 1, 0),
  (47, 59, 41),
  (47, 34, 61),
  (47, 63, 122),
  (47, 52, 64),
  (47, 37, 79),
  (48, 1, 0),
  (48, 49, 41),
  (48, 34, 41),
  (48, 64, 82),
  (48, 52, 41),
  (48, 37, 41),
  (49, 1, 0),
  (49, 22, 41),
  (49, 51, 41),
  (50, 1, 0),
  (50, 49, 41),
  (50, 34, 41),
  (50, 64, 57),
  (50, 52, 41),
  (50, 37, 41),
  (51, 1, 0),
  (51, 49, 41),
  (51, 34, 41),
  (51, 64, 41),
  (51, 52, 41),
  (51, 37, 41),
  (52, 1, 0),
  (52, 22, 41),
  (52, 49, 41),
  (52, 51, 41),
  (52, 55, 41),
  (52, 37, 41),
  (54, 1, 0),
  (54, 49, 41),
  (54, 34, 41),
  (54, 64, 61),
  (54, 52, 41),
  (54, 37, 41),
  (55, 1, 0),
  (55, 13, 41),
  (55, 22, 41),
  (55, 40, 41),
  (55, 52, 41),
  (56, 1, 0),
  (56, 59, 41),
  (56, 34, 61),
  (56, 65, 122),
  (56, 52, 64),
  (56, 37, 79),
  (57, 1, 0),
  (57, 13, 41),
  (57, 22, 41),
  (57, 40, 41),
  (57, 45, 76),
  (58, 1, 0),
  (58, 49, 41),
  (58, 34, 41),
  (58, 66, 61),
  (58, 52, 41),
  (58, 37, 41),
  (59, 1, 0),
  (59, 22, 41),
  (59, 67, 41),
  (60, 1, 0),
  (60, 34, 41),
  (60, 51, 41),
  (60, 52, 41),
  (60, 68, 83),
  (60, 37, 41),
  (61, 1, 0),
  (61, 59, 41),
  (61, 34, 61),
  (61, 69, 122),
  (61, 52, 64),
  (61, 37, 79),
  (62, 1, 0),
  (62, 49, 41),
  (62, 34, 41),
  (62, 66, 49),
  (62, 52, 41),
  (62, 37, 41),
  (63, 1, 0),
  (63, 34, 41),
  (63, 51, 41),
  (63, 52, 41),
  (63, 68, 99),
  (63, 37, 41),
  (64, 1, 0),
  (64, 34, 41),
  (64, 51, 41),
  (64, 52, 41),
  (64, 68, 63),
  (64, 37, 41),
  (65, 1, 0),
  (65, 34, 41),
  (65, 51, 41),
  (65, 52, 41),
  (65, 68, 99),
  (65, 37, 41),
  (66, 1, 0),
  (66, 34, 41),
  (66, 51, 41),
  (66, 52, 41),
  (66, 68, 69),
  (66, 37, 41),
  (67, 1, 0),
  (67, 49, 41),
  (67, 34, 41),
  (67, 64, 82),
  (67, 52, 41),
  (67, 37, 41),
  (69, 1, 0),
  (69, 34, 41),
  (69, 51, 41),
  (69, 52, 41),
  (69, 68, 83),
  (69, 37, 41)]

theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem door {v t : Nat} (h : Travel routes v t) (j : v=53 ∨ v=68) :
    687 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact Nat.le_trans (show 687 ≤ 688 by decide) a
theorem closing (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 872 ≤ d) : 2454 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem fork (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 940 ≤ d) : 2522 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem clock : 2454*17=41718 ∧ 2522*17=42874 ∧ 2887-2454=433 := by decide
~~~~~~

<a id="src-va-change-py"></a>
## va_change.py

[回到本节](README.md)

~~~~~~python
"""Voluntary partitions around the three cuts of 6c.
The ordinary key's low 34 bits, its brick bit and its inlet bit are fixed."""
from va_hour import *
def groupsZ(i):
    return {'o':'arcD6+arcY8+arcM','p':'arcD7+arcY9+arcF10+arcF11',
            'r':'arcVA+arcA78','a':'arcCA','b':'arcCB'}[i]
def stagesZ(s,sty):
    if sty==0:return s
    if sty==1:return tiltQ(s,2)
    pos=s.index('    if(mode&4)key|=')
    if sty in (2,3,4,5):
        s=between(s,'    if(mode&4)key|=','    if(day<=6)key|=',r'''    int w=max<int>(a.r,a.wr[0]);
    key|=K(a.leg+2*a.i1)<<34;
    key|=K(a.d>=0)<<36;
    key|=K(min(15,int(a.clk)))<<37;
    key|=K(a.high)<<41;
    if(STYLE==2){
        key|=K(a.jump>0||a.half>0)<<45;
        if(w>730)key|=K(min(63,(w-730)/138+1))<<46;
        key|=K(a.wr[2]>560)<<52;
        key|=K(a.u>0)<<53;
        key|=K(bool(a.attack))<<54;
        if(w>820||x>=180)key|=K(a.ay/1050)<<55;
    }
    if(STYLE==3){
        key|=K(max(int(a.jump),int(a.half)))<<45;
        key|=K(min(127,(max(w,0)+43)/66))<<49;
        key|=K(a.ay/935)<<56;
        key|=K(bool(a.attack))<<58;key|=K(a.wr[1]>500)<<59;
        key|=K(a.ax/935)<<60;
    }
    if(STYLE==4){
        key|=K(max(int(a.jump),int(a.half)))<<45;
        key|=K(min(255,(max(w,0)+21)/29))<<49;
        key|=K(a.ay/481)<<57;
        key|=K(a.ax/960)<<60;
    }
    if(STYLE==5){
        key|=K(max(int(a.jump),int(a.half)))<<45;
        key|=K(min(255,(max(w,0)+21)/40))<<49;
        key|=K(a.u>0?min(31,int(a.u)/480):0)<<57;
    }
'''.replace('STYLE',str(sty)))
    else:raise KeyError(sty)
    return s
def plumZ(code):
    group,j,st=code.split('.')
    k=groupsZ(group)
    n,m,s,g,f=warmQ(k+'.'+j+'.67.0')
    return n,m,stagesZ(s,int(st)),g,f
if __name__=='__main__':
    for k in sys.argv[1:]:launchV(k,plumZ)
~~~~~~

<a id="src-va-check-py"></a>
## va_check.py

[回到本节](README.md)

~~~~~~python
"""Scalar, reverse-order audit. A reverse suggestion may omit anything only
if its removal cannot erase an accepting derivation (taint every bad source)."""
from va_filter import *
from vault_wake import *
QA=VLT/'audit'
KCASE={
    'rise0': ('dirt',0,0,'escape0b','@g'),
    'rise1': ('vault',0,0,'escape1b','rise0'),
    'rise2': ('midgate',0,0,'escape2b','rise1'),
    'rise3': ('sky',1,1,'gliss0b','rise2'),
    'rise4': ('braid',2,1,'gliss1b','rise3'),
    'rise5': ('light6',3,2,None,'rise4')}
def initialR(w):
    if w in KCASE:
        cls,style,version,projection,prior=KCASE[w]
        if version:s=pinK(cls,104,style)
        else:s=doorSource(cls,104,[])
        if version>=2:s=bounceK(s)
        return 104,64,redH(s),pfm.tu.across(),projection,prior
    if w in ('choke0','choke1'):
        i=int(w[-1])
        s=wakeQ(105,112,121,67,2*i)
        return 16,67,redH(s),pw.corridorP(),None if i else 'channelb','choke0'if i else None
    raise KeyError(w)

def readMaskQ(k,spec,tag,folder,data,record):
    if not k:return '-'
    if k.startswith('@'):
        raw=pfm.green/(k[1:]+'.bin')
        need(k=='@g' and sh(raw)==cert('ridge6c')['closure']['stamps']['g.bin'],'import')
        data[k]=[sh(raw),104]
        return raw
    path=QA/(k+'.gz');t=folder/(k+'.mask')
    if record and k==spec and not path.exists():
        path.write_bytes(gzip.compress((VP/(tag+'.bin')).read_bytes(),compresslevel=4,mtime=0))
    v=gzip.decompress(path.read_bytes())
    t.write_bytes(v)
    data[k]=[sh(path),sh(t),sum(cnt for cnt,_,_ in pagesH(v))]
    if k!=spec:
        evidence=read(QA/(k+'.entry.json'))
        need(evidence['masks'][k]==data[k] and evidence['summary']['terminal']>0,'chain')
    return t
def auditR(w,act='read',formula=initialR,recheck=None,seconds=535):
    need(act in ('read','mark','check','probe')and (act=='probe')==(recheck is not None),'action')
    record=act=='mark'
    QA.mkdir(exist_ok=True)
    lock=QA/(w+'.entry.json')
    need(not record or not lock.exists(),'sealed '+w)
    t0=time.monotonic()
    n,mode,prog,grid,tag,prior,*more=formula(w)
    seed,check=more or (None,None)
    depositH(QA/(w+'.cpp'),prog.encode(),record)
    dest=QA/(w+'.out')
    masks={}
    with tempfile.TemporaryDirectory(dir=VP)as path:
        d=Path(path)
        gridfile=d/'grid'
        gridfile.write_bytes(grid.encode())
        take=lambda a:readMaskQ(a,w,tag,d,masks,record)
        extra=seed(d,act)if seed else {}
        args=[gridfile,str(n),str(mode),'0',take(w if tag else None),take(prior)]
        try:
            if act=='read':r=dest.read_bytes().decode()
            else:
                bench=chan.hall.compile(d,prog)
                if recheck:return recheck(bench,args)
                r=wsl(bench,*args,timeout=seconds)
            if check:extra.update(check(w,d,r,act))
        except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as ex:
            issue=VP/('reject-'+w+'-'+str(time.time_ns())+'.log')
            issue.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(issue.name,str(ex.stderr)[:216],str(ex.stdout)[-101:])
            raise
    item=decodeP(w,n,prog,mode,prior,masks,prog,grid,r,bool(tag))
    need(bool(tag)==bool(item['summary']['terminal'])==bool(item['summary']['support'])and
            item['peak']>0,'scope '+w)
    if extra:item['extra']=extra
    item.pop('src')
    if tag and record:need(stripH(w,r)==stripH(tag,(VP/(tag+'.out')).read_text()),'reverse agreement')
    depositH(dest,r.encode(),record)
    keep(lock,item,record)
    if act!='read':print(w,round(time.monotonic()-t0,2),item['peak'],item['summary'],flush=True)
    return item
def checkRowsR(argv,formula=initialR):
    action,*labels=argv
    for w in labels:auditR(w,action,formula)
if __name__=='__main__':checkRowsR(sys.argv[1:])
~~~~~~

<a id="src-va-contact-py"></a>
## va_contact.py

[回到本节](README.md)

~~~~~~python
"""Keep enough state at 6b→6c to challenge the current suffix.
These fees are relative to the old Chicane clocks. Dates do not
assume independence, or that a warm entry strips the old jump."""
from vc_market import *
from vault_jump import *
def upperQ(group,goal,mode):
    if group in ('CA','CB'):
        T,which={'CA':(135,1),'CB':(119,2)}[group]
        z=cc.spot6b(goal-T-22,mode,which)
    elif group=='VA':
        T=150
        z=u.hot_set(0,goal-T-22,mode)
    else:T,z=u.timedU(group,goal,mode)
    need(z.ticks==goal-T-22,'gap')
    return T,z
def facetQ(src,T,mode=0):
    code=r'''struct Invoice{int t,x,g,q; Sky a;};
static_assert(sizeof(Invoice)==64&&sizeof(Sky)==48);
ofstream book;
#include <unordered_map>
unordered_map<K,Invoice> claims;
long long issued=0;
long long paid=0;
void drain(){
    for(auto &p:claims){
        Invoice &a=p.second;
        book.write((const char*)&a,sizeof a);
        paid++;
    }
    claims.clear();
}
void early(int x,int y,int q,Sky a){
    req(x>=213&&x<330&&y>=30&&y<=112,"uncovered");
    int xx=max(12,x-208), g=1408-y;
    auto roundUp=[](int u,int k){return min(HI,u+k);};
    a.r=roundUp(a.r,XS);a.l=roundUp(a.l,XS);
    a.u=min(290*YS,int(a.u)+YS);a.d=min(240*YS,int(a.d)+YS);
    a.grace=a.ground=0;a.charged=1;a.zeroX();a.zeroY();a.either();a.hop=1;
    int hang=a.kick;
    req(hang<=14,"jump family");
    if(hang){
        a.jump=max(int(a.jump),min(11,hang));a.half=max(int(a.half),min(11,hang));
        a.high=max(int(a.high),hang);a.kick=0;
    }
    ++issued;
    K key=K(xx)+(K(y)<<8)+(K(q)<<16)+(K(a.mark)<<20);
    if(dash(q))key|=K(a.clk)<<21;
    key|=K((a.r<0?1:a.l<0?2:0))<<27;
    key|=K((a.u<0?1:a.d<0?2:0))<<29;
    key|=K(bool(a.wr[0])+2*bool(a.wl[0]))<<31;
    if(REFINE>0){
        key|=K(a.clk)<<34;key|=K(min(15,(max(0,int(a.u))+1199)/1200))<<38;
        key|=K(min(31,(max(0,int(a.r))+239)/240))<<42;
        key|=K(a.high)<<47;key|=K(a.jump)<<51;
    }
    Invoice &p=claims[key];
    if(p.t){
        req(p.x==xx&&p.g==g&&p.q==q&&p.t==day+FEE&&p.a.mark==a.mark&&
           (!dash(q)||p.a.clk==a.clk),"mixed tag");
        int16_t *dest=&p.a.r;
        (void)dest;
        p.a.join(a);
    }else p=Invoice{day+FEE,xx,g,q,a};
}
'''.replace('FEE',str(T)).replace('REFINE',str(mode))
    s=redH(src)
    # redH deliberately has no Sky::join. Use a separate fieldwise maximum.
    code=code.replace('''        int16_t *dest=&p.a.r;
        (void)dest;
        p.a.join(a);''','''        auto u=bit_cast<array<int16_t,24>>(p.a),v=bit_cast<array<int16_t,24>>(a);
        for(int j=0;j<16;j++)u[j]=max(u[j],v[j]);
        auto c=bit_cast<array<uint8_t,48>>(u),b=bit_cast<array<uint8_t,48>>(a);
        for(int j=32;j<48;j++)c[j]=max(c[j],b[j]);
        p.a=bit_cast<Sky>(c);''')
    s=between(s,'void early(int x,int y,int q,Sky a){','void census(',code)
    s=mx.overlay(s,[('    Tank u,v;src=&u;dst=&v;launch();', '''    book.open(string(argv[1])+".arm",ios::binary);req(book.good(),"open fees");
    Tank u,v;src=&u;dst=&v;launch();'''),('        swap(src,dst);','        drain();swap(src,dst);'),('    cout<<"Cleared "', '''    book.close();req(book.good(),"close fees");
    cout<<"Invoice "<<issued<<" "<<paid<<endl;
    cout<<"Cleared "''')])
    return s
def poseQ(k,goal,m,style):
    T,z=upperQ(k,goal,m)
    s=bounceK(slopeV(z.source))
    return T,z.ticks,facetQ(s,T,style)
def benchQ(code):
    tag,k,goal,m,style=code.split(':')
    m=int(m)
    T,n,s=poseQ(k,int(goal),m,int(style))
    out=trialsH(tag,n,m,s,arms=True,folder=VP,footprint=cc.sillmap(),timeout=535)
    print(out.splitlines()[-2],flush=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:benchQ(arg)
~~~~~~

<a id="src-va-filter-py"></a>
## va_filter.py

[回到本节](README.md)

~~~~~~python
"""Bound jumps before the pair of stair faces. The added keys are
merely partition refinements; a collision creates a bigger hull."""
from va_next import *
def tiltQ(src,op):
    a=['',r'''
    if(x>=172&&y<128){
        int res=max<int>(a.r,a.wr[0]);
        if(res>650){
            key|=K(min(63,(res-650)/150+1))<<42;
            key|=K(min(7,int(a.clk)/2))<<49;
            key|=K(a.ay/1350)<<55;
        }
        key|=K(a.u>0?1:a.d>0?2:0)<<53;
        key|=K(a.leg+2*a.i1)<<58;
        key|=K(a.wr[3]>650?4:a.wr[2]>650?3:a.wr[1]>650?2:a.wr[0]>650?1:0)<<38;
    }
''',r'''
    if(x>=74&&x<=171&&y<=128){
        key|=K(a.d>=0)<<58;
        key|=K(a.leg+2*a.i1)<<55;
        if(a.r>900)key|=K(min(31,1+(a.r-900)/420))<<38;
        if(a.high)key|=K(a.high)<<50;
    }''',r'''
    if(x>=170&&x<=260&&y<=98){
        key|=K(a.high)<<32;
        key|=K(a.jump)<<49;
        key|=K(min(7,int(a.clk+1)/2))<<59;
    }
''']
    if op:
        src=chan.inject(src,'    if(mode&2)key|=', ''.join(a[:op+1])+'\n    if(mode&2)key|=')
    return src
def strongerQ(code):
    p,j,m,h,r=code.split('.')
    n,mode,s,g,f=supplierQ('.'.join((p,j,m,h,'0')))
    return n,mode,tiltQ(s,int(r)),g,f
if __name__=='__main__':
    for k in sys.argv[1:]:launchV(k,strongerQ)
~~~~~~

<a id="src-va-finish-py"></a>
## va_finish.py

[回到本节](README.md)

~~~~~~python
"""Read exactly the authenticated sets. A consumed invoice has the
same day and all old properties, including signed bounds and grant age."""
from va_spawn import *
from va_change import groupsZ,stagesZ
import numpy as np
def clockZ(group):
    return 214 if group in 'ab'else 212
def firstZ(group):
    return dict(a=157,b=147,o=153,p=154,r=165)[group]
def labelZ(group):
    return {'o':'plum8','p':'plum9','r':'plumr','a':'pluma','b':'plumb'}[group]
def cartZ(group,start,j):
    def send(d,act):
        seen=[];first=300;total=0
        file=d/'grid.arm'
        with open(file,'wb')as out:
            for w in groupsZ(group).split('+'):
                item=read(QA/(w+'.entry.json'))
                raw,cap=getShelf(w)
                info=item['extra']
                need(item['summary']['terminal']==0 and info['stock']==cap and
                     info['N']==cap[0]and info['limit']>=j,'coverage '+w)
                a=np.frombuffer(raw,dtype='<i4').reshape(-1,16)
                days=a[:,0]
                need((days[:-1]<=days[1:]).all()and days[0]>=start and
                     days[-1]<=info['limit']-22,'chronology')
                first=min(first,int(days[0]))
                take=int(days.searchsorted(j-22,side='right'))
                out.write(raw[:64*take])
                total+=take
                seen.append([w,int(days[0]),int(days[-1]),take,cap[-1]])
            need(first==start and total>0,'initial day '+group)
        return dict(origins=seen,begin=first,aggregate=[total,sh(file)],limit=j)
    return send
def finalAccount(group,stage,closing=False,J=None,base=None):
    start=firstZ(group)
    j=J or clockZ(group)
    names=groupsZ(group).split('+')
    last=max(latestQ(w)for w in names)
    s=stagesZ(taperQ(sendQ(start,j-22,67,int(last!=0)),start,last),stage)
    prefix=base or labelZ(group)
    tag=None if closing else prefix+(''if group in'op'and stage==0 else str(stage))+'b'
    prior=prefix+'flow'+str(stage-1) if stage else None
    return j-start-1,67,redH(s),hb.harbor_grid(),tag,prior,cartZ(group,start,j),None
LAST={'o':2,'p':2,'a':2,'b':0,'r':0}
def groupsR(w):
    for g0 in LAST:
        pref=labelZ(g0)+'flow'
        if w.startswith(pref):
            level=int(w[len(pref):])
            need(level<=LAST[g0],'later')
            return finalAccount(g0,level,level==LAST[g0])
    raise KeyError(w)
if __name__=='__main__':checkRowsR(sys.argv[1:],groupsR)
~~~~~~

<a id="src-va-hour-py"></a>
## va_hour.py

[回到本节](README.md)

~~~~~~python
"""Do not restart the loan at the first BODY in 6c. A late new jump exists
but its speed may no longer use V. Real moves before/after the door share
one total budget with respect to the last possible warm jump."""
from va_source import *
def latestQ(group):
    return {'arcCA':0,'arcCB':0,'arcM':136,'arcD6':144,'arcD7':147,'arcF10':147,
            'arcF11':147,'arcVA':150,'arcA78':150,'arcY8':144,'arcY9':147}[group]
def taperQ(s,f,last):
    need(f>last,'seam clock')
    if last:
        s=chan.inject(s,'inline int lease(int extra){return day<=0+extra?heat:0;}',
            f'inline int lease(int extra){{return day+{f}<={last}-1+extra?heat:0;}}')
    return s
def warmQ(code):
    p,j,m,r=code.split('.')
    f,l,to=scopesQ(p,int(j))
    d=max(latestQ(v.split('_')[0])+int(v.partition('_')[2]or 0) for v in p.split('+'))
    m=int(m)
    s=sendQ(f,l,m,int(bool(d)))
    s=taperQ(s,f,d)
    return int(j)-f-1,m,tiltQ(s,int(r)),hb.harbor_grid(),to
if __name__=='__main__':
    for k in sys.argv[1:]:launchV(k,warmQ)
~~~~~~

<a id="src-va-lean-py"></a>
## va_lean.py

[回到本节](README.md)

~~~~~~python
from va_prices import *
def proofZ(write=False):
    pr=othersZ()['dfa']['proof']
    need(pr['term']==[[53,4],[68,-1]]and len(pr['pay'])==70 and len(pr['edges'])==351,'graph')
    s=(VLT/'Rules.lean').read_text(encoding='utf8')
    s+='\n-- A low motor or a later transfer cannot buy an earlier upper-west exit.\n'
    s+='def firstCaps : List (Nat × Nat) := '+str([(d,max(1137,h+1)*1000)for d,l,h,x,v in pricesV()])+'\n'
    s+='''
theorem allCaps : firstCaps.all (fun e => decide
    (rise e.2 4001 (127-e.1) < 1291000)) = true := by decide +kernel
theorem west (day cap t n H : Nat) (card : (day,cap) ∈ firstCaps)
    (a : day≤t) (b : H≤cap) (top : 1291000≤rise H 4001 n) :
    128 ≤ t+n := by
  have z : rise cap 4001 (127-day) < 1291000 :=
    of_decide_eq_true (List.all_eq_true.mp allCaps (day,cap) card)
  by_cases j : t+n≤127
  · have r : n≤127-day := by omega
    have e := Nat.le_trans (stairs _ _ 4001 n b) (later _ _ _ _ r)
    exact False.elim ((Nat.not_lt.mpr (Nat.le_trans top e)) z)
  · omega

'''
    core=(RAM/'Rules.lean').read_text(encoding='utf8')
    s+=core[core.index('abbrev Edge :='):]
    s+='\n-- Payment at every DFA node is recomputed from the forward ledger.\n'
    s+='def arrival : List Nat := '+str(pr['pay'])+'\n'
    s+='def toll (i : Nat) : Nat := arrival.getD i 0\n'
    s+='def routes : List Edge := [\n  '+',\n  '.join(str(tuple(a))for a in pr['edges'])+']\n'
    s+='''
theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem door {v t : Nat} (h : Travel routes v t) (j : v=53 ∨ v=68) :
    687 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact Nat.le_trans (show 687 ≤ 688 by decide) a
theorem closing (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 872 ≤ d) : 2454 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem fork (a b c d i : Nat) (via : Travel routes i c) (k : i=53 ∨ i=68)
    (fr : 738 ≤ a) (fir : 157 ≤ b) (z : 940 ≤ d) : 2522 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem clock : 2454*17=41718 ∧ 2522*17=42874 ∧ 2887-2454=433 := by decide
'''
    output=VLT/'Steps.lean'
    if write:output.write_bytes(s.encode())
    need(output.read_bytes()==s.encode(),'graph and program')
    return chan.panes.proofs(write,VLT,'Steps.lean','Vault')
if __name__=='__main__':print(len(proofZ(sys.argv[1:]==['write'])))
~~~~~~

<a id="src-va-next-py"></a>
## va_next.py

[回到本节](README.md)

~~~~~~python
"""Unshifted relative clocks. Tariff J tests T+i+v<J for each
account, using its own dates of origin, paid-prefix vouchers and heat."""
from va_contact import *
from vault_transfer import viewV
def stockQ(path):
    import contextlib,io
    with contextlib.redirect_stdout(io.StringIO()):return viewV(path)
def scopesQ(pairs,J):
    keys=[]
    for arg in pairs.split('+'):
        k,_,fee=arg.partition('_')
        a=stockQ(k)
        ex=int(fee or 0)
        keys.append([k,ex,int(a['t'].min())+ex,int(a['t'].max())+ex,len(a)])
    first=min(p[2] for p in keys)
    last=J-22
    def launch(t):
        with open(t/'grid.arm','wb')as f:
            for k,ex,lo,hi,n in keys:
                need(first<=lo<=last and hi>=last,'missing '+k)
                a=stockQ(k)
                need(n==len(a)and not any(a['t'][1:]<a['t'][:-1]),'date '+k)
                cut=a['t'].searchsorted(last-ex,side='right')
                if ex:
                    a=a[:cut].copy();a['t']+=ex
                f.write(a[:cut].tobytes())
    return first,last,launch
def sendQ(first,last,mode,h,refine=0):
    n=last-first+21
    z=mar.issue6c([(first,1304,1310,12,550),(last,1304,1320,12,550)],first+n+1,mode,h)
    s=z.source
    s=between(s,'void issue(){','void drive(){',r'''struct Invoice{int t,x,g,q;Sky a;};
static_assert(sizeof(Invoice)==64&&sizeof(Sky)==48);
vector<Invoice> stock[220];
void issue(){
    for(auto &p:stock[day+FIRST-1]){
        blank=false;
        req(p.x>=12&&p.x<=121&&p.g>=1296&&p.g<=1378,"label geometry");
        req(!rock(p.x,1472-p.g),"entry");
        bank(p.x,1472-p.g,p.q,p.a);
    }
}
'''.replace('FIRST',str(first)))
    s=chan.inject(s,'    Tank u,v;src=&u;dst=&v;launch();',r'''    ifstream book(string(argv[1])+".arm",ios::binary);
    req(book.good(),"invoice file");Invoice w{};
    while(book.read((char*)&w,sizeof w)){
        req(w.t>=FIRST&&w.t<=LAST,"date");
        stock[w.t].push_back(w);
    }
    req(book.eof()&&!book.gcount()&&!stock[FIRST].empty(),"read");
    Tank u,v;src=&u;dst=&v;launch();'''.replace('FIRST',str(first)).replace('LAST',str(last)))
    s=spikeVc(bounceK(slopeV(s)),False)
    if refine:
        s=chan.inject(s,'    int flags=mode;',r'''    if(x>=60&&x<174&&y<=165){
        key|=K(a.i1+2*a.leg)<<49;
        key|=K(a.u>0?1:a.d>0?2:0)<<52;
        key|=K(int(a.high))<<54;
        key|=K(min(15,max(0,int(a.r))/360))<<58;
    }
    int flags=mode;''')
    return compactY(s)
def supplierQ(word):
    p,j,m,h,ref=word.split('.')
    j,m,h,ref=map(int,(j,m,h,ref))
    f,l,to=scopesQ(p,j)
    return j-f-1,m,sendQ(f,l,m,h,ref),hb.harbor_grid(),to
if __name__=='__main__':
    for w in sys.argv[1:]:launchV(w,supplierQ)
~~~~~~

<a id="src-va-prices-py"></a>
## va_prices.py

[回到本节](README.md)

~~~~~~python
"""Combine common-clock packet accounts, restarts, detours, and the full
room automaton. The proof does NOT apply any savings to 6c→7z or →6b."""
from va_finish import *
def outletsZ():
    q=pf.profileCreditP()
    closure=cert('ridge6c')['closure']
    receipt=read(pfm.green/'g.entry.json')
    need(receipt['scenario']==['6a',110,64] and sh(pfm.green/'g.bin')==
         closure['stamps']['g.bin']and 104<110-5,'unconditional d')
    # The real H slots start eight later. Their first two motion samples
    # give neither integer translation nor an early V boarding via WallJump.
    need(q['firstH']==[8,18] and sum(q['firstH'])*16667<500000 and
         2134+6+5<2212 and 130+205<6*59.94,'order')
    riders=[112,122]
    need(all(x-y==2 for x,y in zip(riders,q['riders'])),'joint deadlines')
    entries=[]
    for w,k in SHOPS.items():
        lim=214 if k in ('CA','CB')else 217
        T,z=upperQ(k,lim,67);cold=k in ('CA','CB')
        cut=214 if cold else 212
        zeta=10 if cold else 12
        need(lim>=cut and T+z.ticks==lim-22,'enough time')
        paid=T+zeta
        need(cut+zeta==224 and paid>=129,'tariff')
        if w in ('arcCA','arcCB'):
            need(paid==dict(arcCA=145,arcCB=129)[w],'no change to cold')
        elif w=='arcVA':need(T==150,'continued ordinary')
        else:
            base=q['thermal']
            key=k+'m67'
            fee,old_rem,old_n,first=q['hot'][key]
            need(fee==T+10 and T+old_rem==latestQ(w) and T+old_n==182 and first>=163 and base==[185,155],'old')
        entries.append([w,k,T,z.ticks,zeta,paid,cut,latestQ(w)])
    drows=cc.bill_gate6()['arms']
    need(all(t+12==122+d-1 for d,t,*_ in drows)and
       [d for d,*rest in drows]==list(range(9,30)),'every age')
    receipts=[]
    for k in 'abopr':
        names=groupsZ(k).split('+')
        last=max(latestQ(w)for w in names)
        f=firstZ(k);j=clockZ(k)
        need(f>last and j+int(k not in'ab')*2==214,'calendar')
        receipts.append([k,names,f,j,last,max(0,last+11-f),max(0,last+14-f)])
    need(sorted(w for k,b,*rest in receipts for w in b)==sorted(SHOPS),'all')
    need(city['6c']['spawns']==[[2336,-1304]],'rebirth')
    return dict(untouched=closure['rows'][5],earliest=105,calendar=q['firstH'],
       rider=riders,start=entries,contacts=[[d,t,t+12]for d,t,*_ in drows],joint=receipts)
def waveZ(start,n,speed=4001):
    x=[1000*start]
    for _ in range(n):x.append(pf.plus(x[-1],[1288,1328])+speed)
    return x
def aroundZ():
    paths=pf.firstPathsP()
    need([w[0] for w in paths['words']]==[['6a','6b','6c'],['s0','6b','6c']],'alts')
    need(122+7>127,'no V motion before the western s0 cut')
    all_t=[]
    for d,l,h,x,p in pricesV():
        n=max(0,127-d)
        paid=waveZ(max(1137,h+1),n)
        need(paid[-1]<1291000,'s0 timing')
        all_t.append([d,h,n,paid[-1]])
    # Give the H pose no later than its first theoretical appearance.
    fromH=waveZ(1158,127-112)
    need(fromH[-1]<1291000,'post H')
    # On returning out of 6a: d=9 is first physically active V.
    # Even if one grants the first pickup at the entry & two extra moves,
    # at most 15 body moves can remain of a proposed 21 at last activity.
    quiet=waveZ(1211,21)
    active=waveZ(1215,15,5000)
    need(quiet[-1]<1304000 and active[-1]<1304000 and 21-8+2<=15,'u')
    # 26 is the reset component; 40 ordinary and 37 discounted cameras.
    alternatives={
      'east_late':201+2+21,
      'reset_6c':155+26+27+21,
      'fresh_paths':105+40+4*37+15,
      'early_west':105+157+1+1+22+21,
      'later_west':124+157+1+1+21,
      's0':128+157+1+1+21,
      'reset_s0':105+26+157+21}
    need(min(alternatives[k]for k in ('east_late','reset_6c'))>=224 and
         min(v for k,v in alternatives.items()if k not in ('east_late','reset_6c'))>=304,'alternatives')
    return dict(covered=paths,via6a=[quiet,active],toS0=all_t,afterH=fromH,tariff=alternatives)
def othersZ():
    b,p=baseVault()
    need(b.duel(p)['proof']['result']==[677,677,677],'parent')
    v=detourX()
    need(v['eastern']['toll']==21 and v['red'][1]<1837 and v['west'],'8')
    bodies={k:[x['type']for x in city[k]['entities']]for k in ['7z','8z','8zb']}
    need('dashBlock'not in bodies['8z']+bodies['8zb']and 'zipMover'not in bodies['8zb'],'wash')
    need(36>25 and 47>33,'ages')
    def rules(u=304,s=21,w=47):
        left=b.bump(p,dict(upper=u,slowSlat=s))
        return left+([(tuple('7z 8z 8zb 8'.split()),'coverRed',w)]if w else[])
    trace=b.duel(rules());pr=trace['proof']
    need(b.check_turn(pr)==pr['stats'] and pr['result']==[687,687,688],'dual')
    cuts={}
    for k,n in [('upper_only',(304,10,0)),('early_only',(294,21,47)),
                ('omit_wash',(304,10,47)),('omit_red',(304,21,0)),('joint',(304,21,47))]:
        cuts[k]=b.menu(b.build(rules(*n)))[:3]
    need([cuts[w][0][0]for w in cuts]==[677,677,677,683,687],'counter-prices')
    return dict(rollback=cuts,body=bodies,dfa=trace)
def totalZ():
    d=othersZ()
    prev=parentVault();r=prev['bill'];q=d['dfa']['proof']['result'][0]
    need(r['after9']==[872,940] and r['first9']==1572,'fork')
    f=r['first6']+r['toK']+q
    a,w=[f+i for i in r['after9']]
    need((f,a,w)==(1582,2454,2522)and w<=cert('flintlock')['goal'],'guard')
    trace=[[x,y,p+(q-677)*int(x=='6'),t,k-(q-677)*int(x=='6')]for x,y,p,t,k in prev['official']]
    need([sum(t[i]for t in trace)for i in (2,3,4)]==[a,2887,433],'sum')
    paid=read(ROOT/'fork1/race_resume/result.json')
    need(paid['paid_game_ticks']==2887 and paid['native_ticks_100ns']==170000*2887 and
      all(paid[k]for k in ('recorded_from_start','completed','valid')),'native')
    bill=dict(r,mid=f-r['first6'],first9=f,fork=[f+i for i in r['segment']],lower=a,
         west=w,ms=17*a,westMs=17*w,gap=2887-a)
    return dict(**d,official=trace,prior=r,arms=prev['arms'],bill=bill)
if __name__=='__main__':
    print(aroundZ()['tariff'])
    print(totalZ()['bill'])
    print(outletsZ()['joint'])
~~~~~~

<a id="src-va-source-py"></a>
## va_source.py

[回到本节](README.md)

~~~~~~python
"""Reconstruct each account in the order-independent interval calculus.
The packed collection is a proposal. Check the individual contributors,
not just that the merged totals match a pilot computation."""
from va_check import *
SHOPS={'arcCA':'CA','arcCB':'CB','arcM':'M2','arcVA':'VA','arcA78':'A780',
       **{'arc'+k:k for k in ('D6','D7')},
       'arcY8':'Y8800','arcY9':'Y9800','arcF10':'F10650','arcF11':'F11650'}
def verifySale(src):
    guard=r'''    // Every contribution is subordinate in every field to one
    // authenticated proposal with exactly the same date and discrete tag.
    auto it=claims.find(key);
    req(it!=claims.end(),"missing packet");
    auto p=it->second;
    req(p.t==day+FEE&&p.x==xx&&p.g==g&&p.q==q&&a.mark==p.a.mark&&
        (!dash(q)||p.a.clk==a.clk),"improper account");
    auto sA=bit_cast<array<int16_t,24>>(a),sB=bit_cast<array<int16_t,24>>(p.a);
    for(int k=0;k<16;k++)req(sA[k]<=sB[k],"short bound");
    auto uA=bit_cast<array<uint8_t,48>>(a),uB=bit_cast<array<uint8_t,48>>(p.a);
    for(int k=32;k<48;k++)req(uA[k]<=uB[k],"short clock");
}
'''
    T=re.findall(r'p\.t==day\+(\d+)',src)
    need(len(T)==1,'time shift')
    s=between(src,'    Invoice &p=claims[key];','void census(',guard.replace('FEE',T[0]))
    fields=s[s.index('    K key=K(xx)'):s.index('    // Every contribution')]
    openplan=r'''vector<Invoice> offers[220];
void install(){
    claims.clear();
    for(auto &w:offers[day]){
        const int xx=w.x,y=1408-w.g,q=w.q;
        const Sky a=w.a;
FIELDS
        req(claims.emplace(key,w).second,"duplicate");
        ++paid;
    }
}
'''.replace('FIELDS',fields)
    s=between(s,'void drain(){','void early(int x,int y,int q,Sky a){',openplan)
    s=chan.inject(s,'    book.open(string(argv[1])+".arm",ios::binary);req(book.good(),"open fees");',
                r'''    ifstream inv(string(argv[1])+".arm",ios::binary);req(inv.good(),"open fees");
    Invoice w{};
    while(inv.read((char*)&w,sizeof w)){
        int rel=w.t-FEE;
        req(rel>=1&&rel<=stopAt,"clock range");
        offers[rel].push_back(w);
    }
    req(inv.eof()&&!inv.gcount(),"read");'''.replace('FEE',T[0]))
    s=mx.overlay(s,[('        drain();swap(src,dst);','        swap(src,dst);'),
        ('        req(!history,"no history");','        install();req(!history,"no history");'),
        ('    book.close();req(book.good(),"close fees");','')])
    return s
def getShelf(w,record=False):
    z=QA/(w+'.stock.gz')
    if record and not z.exists():
        z.write_bytes(gzip.compress((VP/(w+'.arm')).read_bytes(),compresslevel=5,mtime=0))
    raw=gzip.decompress(z.read_bytes())
    need(len(raw)%64==0 and len(raw)>0,'whole stock')
    cap=[len(raw)//64,sh(z),digestH(raw)]
    return raw,cap
def linesQ(w):
    kind=SHOPS[w]
    j=214 if kind in ('CA','CB')else 217
    T,n,src=poseQ(kind,j,67,0)
    prog=verifySale(src)
    def send(d,a):
        raw,cap=getShelf(w,a=='mark')
        (d/'grid.arm').write_bytes(raw)
        return dict(stock=cap,T=T,limit=j,group=kind)
    def check(w,d,r,a):
        hits=r.splitlines()[-2].split()
        need(len(hits)==3 and hits[0]=='Invoice','count row')
        I,N=map(int,hits[1:]);need(I>=N>0 and 64*N==(d/'grid.arm').stat().st_size,'invoices')
        if a=='mark':
            need(r==(VP/(w+'.out')).read_bytes().decode(),'uncorrupted totals')
        return dict(issues=I,N=N)
    return n,67,prog,cc.sillmap(),None,None,send,check
if __name__=='__main__':checkRowsR(sys.argv[1:],linesQ)
~~~~~~

<a id="src-va-spawn-py"></a>
## va_spawn.py

[回到本节](README.md)

~~~~~~python
"""A first attempt reaching the east upper pocket after any rebuild
pays a minimum body cost; the last crossing still pays Chicane."""
from va_hour import *
def bodyR(n=26):
    s=hb.port6a(n,555,1350,67,0).source
    s=between(s,'constexpr char entryType=', '#ifndef PROFILE', r'''constexpr char entryType='R';
void launch(){
    Sky a{};a.fresh(240*XS);a.vy(0);a.freeX();a.freeY();
    a.either();a.clk=12;a.charged=1;a.grace=5;
    src->put(address(16,168,N,a,0),a,0);
}
''')
    s=between(s,'    const int g=1472-y;', '    trans[2]++;', '''    int g=1472-y;
    if(max(g+1,1337)+5*(stopAt-day)<1371)return;
    census(0,x);census(1,g-1255);
    if(x>=172)census(2,g-1255);
''')
    s=chan.inject(s,'    if(y<=21){', '    if(y<=21||(x>=172&&y<=101)){')
    return slopeV(bounceK(s))
def bornR(w):
    need(w=='restart','reset')
    return 26,67,redH(bodyR()),hb.harbor_grid(),None,None
if __name__=='__main__':checkRowsR(sys.argv[1:],bornR)
~~~~~~

<a id="src-va-tests-py"></a>
## va_tests.py

[回到本节](README.md)

~~~~~~python
"""Proof challenges: a real floor/wall overlap, an unnecessary branch,
a forged packet with one field too small and a shortened lens.
Only the simulator consumes player controls; real gameplay is suspended."""
from va_lean import *

def rowsProbe():
    h=g.sim.compress(g.sim.expand(g.join(g.ROW))[:2984])
    table=[('initial',[]),('flat',['4,L,X']),('low',['4,L,Z'])]
    for k,d in [('flat','X'),('low','Z')]:
        for n in [4,5]:
            for name,jump in [('plain','J'),('grip','G,J')]:
                table.append((k+str(n)+name,[f'{n},L,{d}','1,L,'+jump]))
    table+=[('up',['5,U,X','1,R,J'])]
    return h,table
def floorZ(act='read'):
    f=VLT/'runup.json'
    h,cases=rowsProbe()
    if act!='read':
        rs=g.runs([dict(inputs=h+end,stop_on_room=False,time=True,player=True)for k,end in cases])
        d={}
        for r,(k,a) in zip(rs,cases,strict=True):
            p=r['player']
            need(r['room']=='12a'and bool(p)and r['stop']=='done'and r['ok']and not r['warnings'],'sanity')
            d[k]=dict(extra=a,pos=r['frames'][-1][1:],t=r['times'][-1]//170000,
                     on=p['onGround'],hold=p['wallSpeedRetained'],wsr=p['wallSpeedRetentionTimer'],
                     grace=p['jumpGraceTimer'],stamina=p['Stamina'])
        keep(f,d,act=='mark')
    d=read(f)
    need([(k,t['extra'])for k,t in d.items()]==cases,'buttons')
    x,y=tuple(round(v)for v in d['flat']['pos'][:2])
    need(d['initial']['t']==2777 and (x,y)==(3924,-2976)and atW(x,-y,11)and not atW(x-1,-y,11),'wall')
    for k,u,v in [('flat',260,105),('low',325,52.5)]:
        a=d[k]
        need(a['on'] and a['t']==2778 and a['grace']==0.1 and a['pos'][4]=='Dash','floor')
        for n in [4,5]:
            plain,grip=[d[k+str(n)+j]for j in ['plain','grip']]
            need({t:z for t,z in plain.items()if t!='extra'}=={t:z for t,z in grip.items()if t!='extra'},'grip')
            need(grip['hold']==(-u if n==4 else -240)and grip['pos'][2:5]==[0,-v,'Normal']and
                 grip['t']==2775+n and grip['stamina']==110,'priority')
    need(d['up']['pos'][2:4]==[170,-160],'up is not flat')
    return dict(input=digestH(json.dumps(h).encode()),cases=len(d),file=sh(f),
            positions=[x,y],paths=[sh(g.START),sh(g.EXE)])
def undercutZ(key,act):
    dest=VLT/(key+'.json')
    if act!='read':
        if key=='tap':
            w='rise5';n,m,ref,grid,_,prev=initialR(w)
            code=redH(pinK('light6',104,3))
            need(bounceK(code)==ref,'single change')
            prep=None
        elif key=='wrong':
            w='arcCB';n,m,code,grid,_,prev,prep,_=linesQ(w)
        elif key=='erase':
            w='plumaflow1';n,m,code,grid,_,prev,prep,_=groupsR(w)
        else:raise KeyError(key)
        with tempfile.TemporaryDirectory(dir=VP)as path:
            d=Path(path)
            f=d/'grid';f.write_bytes(grid.encode())
            if prep:prep(d,'check')
            anchor=readMaskQ(prev,w,None,d,{},False)
            old='';before=0
            if key=='wrong':
                # Decrease the signed X upper in each record of the very first transfer day.
                # The discrete index has three sign classes; separate of >0 away from 0.
                file=d/'grid.arm';old=sh(file);buf=bytearray(file.read_bytes())
                row=np.frombuffer(buf,dtype='<i2').reshape(-1,32)
                shift=(row[:,0]==147)&(row[:,8]>1)
                before=int(shift.sum())
                need(before>0,'negative test')
                row[shift,8]-=1
                file.write_bytes(buf)
                need(sh(file)!=old,'corruption')
            # 'erase': leave the prior coverage intact, but deny the new support file.
            cmd=chan.hall.compile(d,code)
            try:wsl(cmd,f,str(n),str(m),'0','-',anchor,timeout=490)
            except subprocess.CalledProcessError as err:
                lines=err.stdout.splitlines()
                t=dict(code=err.returncode,why=err.stderr.strip(),src=digestH(code.encode()),
                  start=old,mutations=before,days=len(lines),out=lines[-1],detail=digestH(err.stdout.encode()))
                keep(dest,t,act=='mark')
            else:raise ValueError('ablation not detected: '+key)
    t=read(dest)
    if key=='wrong':
        need(t['why']=='short bound'and t['code']==4 and t['days']==27,'numeric coverage')
    else:
        day={'erase':56,'tap':104}[key]
        need(t['code']==5 and t['days']==day-1 and t['why']==f'failed clearance {day} 0 1','acceptance')
    return [key,t['why'],t['days'],sh(dest)]
def checkZ(kind,act='read'):
    need(act in ('mark','check','read'),'mode')
    return floorZ(act) if kind=='floor' else undercutZ(kind,act)
if __name__=='__main__':
    for k in sys.argv[2:]:print(k,checkZ(k,sys.argv[1]),flush=True)
~~~~~~

<a id="src-vault-ask-py"></a>
## vault_ask.py

[回到本节](README.md)

~~~~~~python
"""Solve purchased slots only. A sleeve is an optional untrusted proposal."""
from vault_dye import *
def sliceV(s,lo,hi,late=0):
    s=chan.inject(s,'if(pay.day-101<=stopAt){',f'if(pay.day-101<=stopAt&&pay.day>={lo}&&pay.day<={hi})'+'{')
    if not late:
        pat=re.findall(r'if\(day<min\((\d+),stopAt\)\)',s)
        need(len(pat)==1,'window')
        s=chan.inject(s,f'if(day<min({pat[0]},stopAt))',f'if(day<min({hi-101},stopAt))')
    return s
def sailV(code):
    a,b,who,arm,n,m,st=code.split('.')
    lo,hi,n,m,st=map(int,(a,b,n,m,st))
    z=staticV(arm,n,m,st if arm[0]=='M'else 0)
    s=sliceV(inletV(z,123,False),lo,hi)
    def send(t):
        (t/'grid.arm').write_bytes((VP/(who+'.arm')).read_bytes())
    return n-102,m,compactY(s),pw.corridorP(),send
def sailD(code):
    n,m,s,grid,f=sailV(code)
    return n,m,dyeV(s),grid,f
if __name__=='__main__':
    for arg in sys.argv[1:]:launchV(arg,sailD if arg.partition(':')[0].endswith('b')else sailV)
~~~~~~

<a id="src-vault-door-py"></a>
## vault_door.py

[回到本节](README.md)

~~~~~~python
"""Cost from actual K, with old first contacts as a superset."""
from vault_origin import *
def chaseK(name):
    tag,sty,dates,src,*opts=name.split(':')
    dates=int(dates)
    s=doorSource(sty,dates,opts)
    prev=pfm.green/(src+'.bin') if len(src)==1 else VP/(src+'.bin')
    return trialsH(tag,dates,64,compactY(s),prior=prev,lens=tag.endswith('b'),hist=tag.endswith('h'),
          folder=VP,footprint=pfm.tu.across(),timeout=532)
def doorSource(sty,dates,opts):
    s=pfm.lienP(pfm.stream(dates,sty).source)
    if opts:raise KeyError(opts)
    return s
if __name__=='__main__':
    for k in sys.argv[1:]:chaseK(k)
~~~~~~

<a id="src-vault-dye-py"></a>
## vault_dye.py

[回到本节](README.md)

~~~~~~python
"""Pressure as a function of the handoff, not of the piece of room.
Colour every buyer separately on the first micro-step. Only proposes a filter."""
from vault_mill import *
def dyeV(s):
    s=mx.overlay(s,[
      ('Layer *here;int stage=0;', '''Layer *here;int stage=0;
Arcs meters[204];bool measuring=false;'''),
      ('    if(recordArcs)here->edge[stage].link.push_back(to);','''    if(recordArcs)here->edge[stage].link.push_back(to);
    if(measuring)meters[day].link.push_back(to);'''),
      ('void finishArcs(size_t end){','''void finishArcs(size_t end){
    vector<vector<char>> invoices(stopAt+1);'''),
      ('            yes=z.edge[j].back(yes);','''            if(!j&&meters[t].started)invoices[t]=meters[t].back(yes);
            yes=z.edge[j].back(yes);'''),
      ('    req(storeLens.good(),"write");','''    req(storeLens.good(),"write");
    for(int j=1;j<=stopAt;j++){
        auto &v=invoices[j];
        cout<<"I "<<j+101<<' '<<v.size()<<' '<<count(v.begin(),v.end(),1)<<' ';
        for(unsigned i=0;i<v.size();i++)if(v[i])cout<<i<<',';
        cout<<endl;
    }'''),
      ('    for(auto &p:fees[day+101]){','''    measuring=true;
    for(auto &p:fees[day+101]){
        meters[day].open();'''),
      ('        bank(x,y,p.q,p.a);\n    }','''        bank(x,y,p.q,p.a);
    }
    meters[day].open();measuring=false;''')])
    return s
def costV(k):
    n,m,s,g,f=millV(k)
    return n,m,dyeV(s),g,f
def getV(name,agent='ferry'):
    lines=(VP/(name+'.out')).read_text().splitlines()
    dct={};count=0
    for l in lines:
        if l[0]!='I':continue
        p=l.split()
        t,n,r=map(int,p[1:4])
        ids=[int(i)for i in p[4].rstrip(',').split(',')]if r else []
        need(len(ids)==r and (not ids or 0<=ids[0]<=ids[-1]<n),'invoice')
        count+=r
        dct[t]=n,ids
    need(dct and list(dct)==list(range(102,max(dct)+1)),'time coverage')
    need(max(dct)<=123 or all(z[0]==0 for k,z in dct.items()if k>123),'gift')
    return dct
def detailV(name,agent='ferry'):
    import contextlib,io
    import numpy as np
    d=getV(name)
    with contextlib.redirect_stdout(io.StringIO()):a=viewV(agent)
    out=[]
    for t,(n,ix)in d.items():
        b=a[a['t']==t]
        need(len(b)==n,'size')
        if not ix:continue
        b=b[ix]
        out.append(b)
        top=lambda k:tuple(map(int,(min(b[k]),max(b[k]))))
        print(t,len(b),top('g'),top('x'),(top('r')[0]//6,top('r')[1]//6),
             top('u')[1]//60,dict((int(k),int(sum(b['q']==k)))for k in set(b['q'])))
    return np.hstack(out)if out else a[:0]
if __name__=='__main__':
    for arg in sys.argv[1:]:
        tag,*p=arg.split(':')
        if p:
            launchV(arg,costV)
        detailV(tag,p[0].split('.')[0] if p else 'ferry')
~~~~~~

<a id="src-vault-feed-py"></a>
## vault_feed.py

[回到本节](README.md)

~~~~~~python
"""Consumer in room 6b. Day 1 buys P_103. Each carrier introduced once.
Paired H/V measurement is a stationary pre-trigger price, not a vehicle simulation.
"""
from vault_transfer import *
def inletV(s,last=123,gift=True):
    # Preserve arbitrary late possibilities with the piece from emergencyP.
    # last denotes end of dense deliveries; > last body moves start one day later.
    s=chan.inject(s,'void purchase();',r'''struct Pass{int day,x,g,q; Sky a;};
static_assert(sizeof(Pass)==64&&sizeof(Sky)==48);
vector<Pass> fees[143];
unsigned loaded=0,exposed=0;
void purchase();''')
    old=s[s.index('void purchase(){'):s.index('#ifndef PROFILE')]
    shift=old[old.index('        Sky a{};'):]
    need(shift.count('bank(x,y,')==12,'post-sweep launcher')
    late='' if not gift else f'''    if(day=={last+2-102}){{
      const int p[]={{0,1128,1210,63,1124}};
      for(int x=52;x<=63;x++)for(int y=126;y<=208;y++){{
        blank=false;
        if(rock(x,y))continue;
'''+shift
    body=r'''void purchase(){
    for(auto &p:fees[day+101]){
        blank=false;
        ++exposed;
        int x=p.x-1960,y=1336-p.g;
        req(!rock(x,y),"arrival");
        bank(x,y,p.q,p.a);
    }
'''
    if not gift:body+='}\n'
    s=between(s,'void purchase(){','#ifndef PROFILE',body+late)
    pat=re.findall('if\\(day<\\d+\\)firstTab.put',s)
    need(len(pat)==1,'clock ownership')
    cutoff=min(last+2-int(not gift)-102,200)
    s=mx.overlay(s,[(pat[0],f'if(day<min({cutoff},stopAt))firstTab.put'),
       ('    Tank u,v;src=&u;dst=&v;launch();',r'''    ifstream file(string(argv[1])+".arm",ios::binary);
    req(file.good(),"missing tickets");
    Pass pay{};
    while(file.read((char*)&pay,sizeof pay)){
        req(pay.day>=102&&pay.day<=HORIZON&&pay.g>=1128&&pay.g<=1210&&pay.x>=2012&&pay.x<=2023,"owner");
        if(pay.day-101<=stopAt){fees[pay.day].push_back(pay);loaded++;}
    }
    req(file.eof()&&!file.gcount()&&loaded>0,"length");
    Tank u,v;src=&u;dst=&v;launch();'''.replace('HORIZON',str(last)))])
    return s
def staticV(which,n,mode,style=0):
    if which[0]=='M':
        lim=int(which[1:])
        s=pw.freeP(pe.pairP(mode,n,style).source)
        s=mx.overlay(s,[('if(vx||(hx&&day<8)){',f'if(vx||(hx&&day<{lim-102}))'+'{'),
                ('!reach(7-day,132)',f'!reach({lim-103}-day,132)'),
                ('int k=frames<=12?148:179;','if(frames>18)return true;\n        int k=frames<=12?148:179;')])
        return s
    if which in ('A','B'):
        s=pw.bothP(which,n,mode).source
        return s
    raise KeyError(which)
def buyV(code):
    who,goal,n,m,sty=code.split('.')
    n,m,sty=map(int,(n,m,sty))
    s=staticV(goal,n,m,sty)
    last=123
    s=inletV(s,last,n>last+1)
    def send(t):
        src=VP/(who+'.arm')
        with open(t/'grid.arm','wb')as file:file.write(src.read_bytes())
    return n-102,m,compactY(s),pw.corridorP(),send
if __name__=='__main__':
    for k in sys.argv[1:]:launchV(k,buyV)
~~~~~~

<a id="src-vault-jump-py"></a>
## vault_jump.py

[回到本节](README.md)

~~~~~~python
"""Priority of a grounded dash jump, and exact age separation on flight."""
from vault_slope import *
def bounceK(s):
    return chan.inject(s,'''        for(int k:{0,1}){
            int sign=k?-1:1;
            if(belted(q)){''','''        for(int k:{0,1}){
            if(a.ground&&(q==F||q==R))break;
            int sign=k?-1:1;
            if(belted(q)){''')
def poleK(kind=0):
    return '''if(x>=85&&y>=165){
        flags|=1+2+128;
        if(a.d>0)flags|=4;
        if(x<150)key|=K(a.leg+2*a.i1)<<55;
        if(channel>=900)flags|=8+16+32;
    }
    if(y<=191&&x>=116){
        flags|=1+2+8;
        if(y<=165||channel>1250)flags|=4+128+256;
        if(channel>780)flags|=16+32;
        if(channel>=1350)key|=K(min(63,(channel-1350)/54+1))<<49;
    }'''+(['','''
    if(x<=147&&y>=167){
        flags|=1+2+4+8+128+256+32;
        key|=K(bool(a.i1))<<57;
        key|=K(a.d>0?min(31,(a.d+599)/600):0)<<49;
    }
    if(x>=160&&y<=137){
        key|=K((a.u>0?1:a.d>0?2:0))<<58;
        key|=K(a.ay/1201)<<60;
        if(x>=211&&x<=263)flags|=16+256+32;
    }'''][min(kind,1)])
def angularK(s,lvl=1):
    c='    if((flags&1)||ph==1)'
    return chan.inject(s,c,r'''    if(y<=125&&x>=136){
        if(channel>950){
            key|=K(1+min(127,(channel-950)/22))<<49;
            key|=K(a.ay/900)<<56;
            key|=K(bool(a.i1))<<59;
        }
        flags|=16+32+128+2;
    }
    if(y>=156&&x<=152){
        flags|=1+2+4+8+32+128;
        key|=K(a.d>0?min(31,(a.d+599)/600):0)<<49;
        key|=K(a.leg+2*a.i1)<<55;
        key|=K(channel>780?min(31,(channel-780)/75+1):0)<<57;
    }
'''+c)
def checkout(style,n,tone):
    for i in (0,1):pfm.su.rules['pole'+str(i)]=poleK(i)
    if tone>=4:
        s=angularK(pinK(style,n,0),tone-3)
    else:s=pinK(style,n,tone)
    return bounceK(s)
def laneK(arg):
    who,k,n,m,prior=arg.split(':');n=int(n);tone=int(m)
    prev=pfm.green/(prior+'.bin') if len(prior)==1 else VP/(prior+'.bin')
    s=checkout(k,n,tone)
    return trialsH(who,n,64,compactY(s),prior=prev,lens=who.endswith('b'),hist=who.endswith('h'),
        folder=VP,footprint=pfm.tu.across(),timeout=538)
if __name__=='__main__':
    for a in sys.argv[1:]:laneK(a)
~~~~~~

<a id="src-vault-late-py"></a>
## vault_late.py

[回到本节](README.md)

~~~~~~python
"""Late 6a transfers: cumulative upper cover, no early time inference."""
from pathlib import Path
import sys,json,tempfile,subprocess,hashlib,time
VLT=Path(__file__).resolve().parent
VP=VLT/'tmp'
sys.path.insert(0,str(VLT.parent/'arcade6'))
import bridge8 as b
def runL(n,save=False):
    mod=b.wrap()
    mod=b.change(mod,'static bool send(int x,int f,int q,A p){','''struct Cut{int x,v,s;};
Cut caps[84];
static bool send(int x,int f,int q,A p){''')
    mod=b.change(mod,'        o.writes[key].grow(p);','''        o.writes[key].grow(p);
        require(h>=1128,"bottom");
        auto &u=caps[h-1128];
        u.x=max(u.x,a);u.v=max({u.v,int(p.r),int(p.l)});
        u.s=max({u.s,int(p.sr),int(p.sl)});''')
    mod=b.change(mod,'<<g.start.arc<<endl;', '''<<g.start.arc<<endl;
        if(o.read>=123)for(int j=0;j<=82;j++){
            auto &u=caps[j];
            cout<<"c "<<o.read<<' '<<1128+j<<' '<<u.x<<' '<<u.v<<' '<<u.s<<'\\n';
        }''')
    with tempfile.TemporaryDirectory(dir=VP) as path:
        t=Path(path)
        a,g,s=b.build(t,b.source(),b.landscape(),mod)
        start=time.monotonic()
        try:r=b.wsl(a,g,str(n),t/'unused',timeout=466)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as x:
            (VP/('late-'+str(time.time_ns())+'.log')).write_text(str(x.stderr)+'\n'+str(x.stdout),encoding='utf8')
            raise
    head,*lines=r.splitlines()
    rows=[list(map(int,l.split()))for l in lines if l[:1].isdigit()]
    cap=[list(map(int,l.split()[1:]))for l in lines if l.startswith('c ')]
    old=b.read(VLT.parent/'tunnel6a'/'wide.json')
    b.need(rows==old['rows'][:n]and len(rows)==n and head==f'{n} 20090 20090','same proof')
    b.need([[d,h]for d,h,*_ in cap]==[[d,h]for d in range(123,n+1)for h in range(1128,1211)],'columns')
    b.need(max(max(t[3:])for t in cap)==rows[-1][8]and max(t[2]for t in cap)==rows[-1][5],'cumulative')
    print(round(time.monotonic()-start),head,rows[-1][5:9])
    out=dict(src=s,head=head,rows=rows,envelope=cap)
    f=VLT/'late.json'
    b.need(not save or not f.exists(),'original')
    b.record(f,out,save)
    for low,high in [(1128,1137),(1138,1167),(1168,1187),(1188,1197),(1198,1207),(1208,1210)]:
        print(low,high,*map(max,zip(*(t[2:]for t in cap if low<=t[1]<=high))))
if __name__=='__main__':runL(136,sys.argv[1:]==['mark'])
~~~~~~

<a id="src-vault-lower-py"></a>
## vault_lower.py

[回到本节](README.md)

~~~~~~python
"""Static lower 6b with the late v(g) groups. Do not charge an early
takeoff date if the first physical entry arrives later."""
from vault_feed import *
from vault_slope import *
def tariffL():
    lst=pricesV()[:-1]
    d=read(VLT/'late.json')['envelope']
    need([v[1]for v in d if v[0]==136]==list(range(1128,1211)),'final cap')
    for l,h in [(1128,1137),(1138,1157),(1158,1167),(1168,1177),(1178,1187),
                       (1188,1197),(1198,1207),(1208,1210)]:
        x,v,r=map(max,zip(*(u[2:] for u in d if l<=u[1]<=h)))
        lst.append([119,l,h,x,max(v,r)+1])
    return lst
def resM(s,ab,style):
    if style==1:
        s=mx.overlay(s,[('||(g>=1324&&stopAt-day>=4)',''),
            ('    if(g>=1324||x>=365)return;',r'''    if(g>=1324||x>=365)return;
    auto reach=[&](int rem,int x1){
        if(rem<1)return false;
        if(rem>18)return true;
        int v=max({325*XS,int(a.r),int(a.wr[0])});
        int k=rem<=12?148:179;
        return v>=HI||1LL*(x1-x-6*rem)*72000<=1LL*k*rem*(2*v+246*(rem+1));
    };
    if(!reach(stopAt-day,TAR))return;'''.replace('TAR','204'if ab=='A'else'252'))])
    return s
def issueL(code):
    ab,n,m,style=code.split('.')
    n,m,style=map(int,(n,m,style))
    z=pw.plateP(tariffL(),ab if ab in ('A','B')else 'B',n,m,False)
    s=pw.freeP(z.source)
    if ab=='E':
        s=mx.overlay(s,[('            census(9,g-1000);','            census(9,g-1000);early(x,y,q,a);return;'),
                      ('    if(bc){','    if(false){')])
    s=resM(s,ab,style)
    s=slopeV(s)
    return n-102,m,compactY(s),pw.corridorP()
if __name__=='__main__':
    for k in sys.argv[1:]:launchV(k,issueL)
~~~~~~

<a id="src-vault-mill-py"></a>
## vault_mill.py

[回到本节](README.md)

~~~~~~python
"""Individual visibility of the two apertures, separate maintenance pressure."""
from vault_feed import *
def millV(code):
    who,arm,n,m,st=code.split('.')
    n,m,st=map(int,(n,m,st))
    last=123
    s=staticV(arm,n,m,(st if arm[0]=='M' else 0))
    gift=n>124
    if arm[0]=='M':
        if int(arm[1:])<=110:s=chan.inject(s,'if(vx||(hx&&day<8)){','if(vx){')
    else:
        # Count arrival at the opening, not admission to an arbitrary high point.
        # Early high contacts must pay a separate egress. This is a study.
        if arm=='A':
            s=chan.inject(s,'||(g>=1324&&stopAt-day>=4)','')
            ss='g>=1324'
        if arm=='B':ss='g>=1324'
        if st>=1:gift=False
        s=chan.inject(s,'    if(g>=1324||x>=365)return;','''    if(g>=1324||x>=365)return;
    auto right=[&](int frames,int cx){
        if(frames>18)return true;
        if(frames<1)return false;
        int u=max({325*XS,int(a.r),int(a.wr[0])});
        int k=frames<=12?148:179;
        return u>=HI||1LL*(cx-x-6*frames)*72000<=1LL*k*frames*(2*u+246*(frames+1));
    };
    if(!right(stopAt-day,COL))return;'''.replace('COL',str(204 if arm=='A'else 252)))
    s=inletV(s,last,gift)
    def send(t):
        src=VP/(who+'.arm')
        (t/'grid.arm').write_bytes(src.read_bytes())
    return n-102,m,compactY(s),pw.corridorP(),send
if __name__=='__main__':
    for q in sys.argv[1:]:launchV(q,millV)
~~~~~~

<a id="src-vault-origin-py"></a>
## vault_origin.py

[回到本节](README.md)

~~~~~~python
"""Late cuts in 6c and other fees on entering 6b."""
from pathlib import Path
import sys
VLT=Path(__file__).resolve().parent
sys.path.insert(0,str(VLT.parent/'ramp8'))
from verify_ramp import *
import chicane_bill as cc, cove6 as co, marina as mar, harbor6 as hb, port_finance as pf, port_wings as pw
import wash_rules as wr, port_final as pfm, port_curve as pc, port_threshold as pe
VP=VLT/'tmp'
VP.mkdir(exist_ok=True)
def parentVault():
    need(sh(RAM/'certificate.json')=='af2743c3cc8e09a31527786925939af81270c409e8cfe7fd413eafc526ba4697','prior')
    return cert('ramp8')
def baseVault():
    b,_=baseRamp()
    spec=rulesX()['dfa']['rules']
    need(json.loads(json.dumps(spec))==parentVault()['dfa']['rules'],'bills')
    return b,spec
def launchV(name,formula,tempo=508):
    label,key,*prior=name.split(':')
    n,m,s,g,*extra=formula(key)
    return trialsH(label,n,m,s,prior=VP/(prior[0]+'.bin')if prior else None,extra=extra[0]if extra else None,
          folder=VP,footprint=g,lens=label.endswith('b'),hist=label.endswith('h'),timeout=tempo)
if __name__=='__main__':
    for key,plan in [('cove',co.cove(24)),('bank',hb.port6a(55,600,1375,0,0,14,1299))]:
        z=plan.source;(VP/(key+'.cpp')).write_bytes(z.encode())
        print(plan.tag,len(z),len(redH(z)))
~~~~~~

<a id="src-vault-slope-py"></a>
## vault_slope.py

[回到本节](README.md)

~~~~~~python
"""The fall is only slowed by WallSlide close to a face; no wall means no
target below 160. Retain the actual posture of the falling action."""
from vault_door import *
def slopeV(s,features=7):
    c='        b.u=max(min(-20*YS+1,int(p.u)+901),int(p.u)-899);'
    if features&1:
        s=chan.inject(s,c,'''        const auto&m=at(x,y);
        const int v=m.can1[0]||m.can1[1]?20:160;
        b.u=max(min(-v*YS+1,int(p.u)+901),int(p.u)-899);''')
    if features&2:
        s=mx.overlay(s,[('void pose(int x,int f,int q,Sky a){','''bool graceNow;
void pose(int x,int f,int q,Sky a){'''),
          ('        bool grace=gr||b.grace;', '        bool grace=gr||b.grace;graceNow=grace;'),
          ('    else if(a.d>0&&!a.ground)a.leg=1;', '''    else if(a.d>0&&!a.ground){
        a.leg=1;
        if(a.u<0&&!graceNow)a.tall();
    }''')])
    if features&4 and 'if(s.u<=0)continue;'not in s:
        t='            if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;'
        s=chan.inject(s,t,t+'\n            if(s.u<=0|| (abs(d)==5&&(s.r<-1||s.l<-1)))continue;')
    return s
def focusK(s,sty):
    lens=''
    if sty in (1,2,3,4,5,6):
        lens='''if(x<=150&&y>=159){
        key|=K(a.leg+2*a.i1)<<55;
        key|=K(a.d>0?min(31,(a.d-1)/540+1):0)<<49;
    }'''
    if sty>=2:
        lens+='''
    if(x<=130&&y>=150){
        flags|=1+2+4+8+32+128+256;
        key|=K(a.r>600?min(31,(a.r-600)/48+1):0)<<57;
    }'''
    if sty>=3:
        lens+='''if(x<=160&&y>=155)flags|=16+1024+2048;'''
    if lens:
        p='    if((flags&1)||ph==1)'
        s=chan.inject(s,p,'    '+lens+'\n'+p)
    return s
def pinK(sty,n,tone=0,opt=7):
    return focusK(slopeV(doorSource(sty,n,[]),opt),tone)
def chaseTall(k):
    tag,sty,dates,src,tone,*opts=k.split(':')
    dates=int(dates)
    s=pinK(sty,dates,int(tone),*map(int,opts))
    prev=pfm.green/(src+'.bin') if len(src)==1 else VP/(src+'.bin')
    return trialsH(tag,dates,64,compactY(s),prior=prev,lens=tag.endswith('b'),hist=tag.endswith('h'),
          folder=VP,footprint=pfm.tu.across(),timeout=532)
if __name__=='__main__':
    for k in sys.argv[1:]:chaseTall(k)
~~~~~~

<a id="src-vault-transfer-py"></a>
## vault_transfer.py

[回到本节](README.md)

~~~~~~python
"""Emit the full reachable post-vouchers for room 6a, not just a speed peak.
Portal projection applies the room's exact X clamp and the previous unconditional
conjunctive cap on the true labelled day. Query order is immaterial to replay.
"""
from vault_origin import *
import struct
def pricesV():
    rows=cert('portico6')['margins']['offers']
    need(list(map(tuple,rows))==list(map(tuple,pfm.finalRows())),'delivery table')
    return rows
def shipV(s,minimum=102,kind=0):
    vals=',\n'.join('{%d,%d,%d,%d,%d}'%tuple(v)for v in pricesV())
    wall=r'''struct Pass{int day,x,g,q; Sky a;};
static_assert(sizeof(Pass)==64&&sizeof(Sky)==48);
ofstream send;
long long sold=0;
void early(int x,int y,int q,Sky a){
    constexpr int rate[][5]={
'''+vals+r'''};
    const int h=1248-y;
    int v=-1;
    for(auto &j:rate)if(day>=j[0]&&j[1]<=h&&h<=j[2]&&x+1600<=j[3])v=max(v,j[4]*XS);
    if(v<0)return;
    req(h>=1128&&h<=1210&&x>=405&&x<=423,"admission");
    // Keep both axes signed. Pay an entire pixel/s of rounding on
    // both sides even if only one particular remainder tie needs it.
    auto roundOut=[&](int n,int k,int cap){return min(cap,n>=HI?HI:n+k);};
    a.r=roundOut(a.r,XS,v);a.l=roundOut(a.l,XS,v);
    if(a.r+a.l<0)return;
    a.u=roundOut(a.u,YS,(q<=C?170:240)*YS);
    a.d=roundOut(a.d,YS,240*YS);
    if(a.u+a.d<0)return;
    for(int i=0;i<4;i++){
        a.wr[i]=cl(a.wr[i],v);a.wl[i]=cl(a.wl[i],v);
    }
    a.grace=a.ground=a.kick=0;a.charged=1;a.zeroX();a.zeroY();a.either();
    a.hop=1;
    Pass p{day,max(2012,x+1600),h,q,a};
    send.write((const char*)&p,sizeof p);sold++;
}
'''
    if kind:
        wall=wall.replace('a.hop=1;', 'a.hop=1;')
    raw=redH(s)
    raw=between(raw,'void early(int x,int y,int q,Sky a){','void census(',wall)
    raw=mx.overlay(raw,[
        ('    Tank u,v;src=&u;dst=&v;launch();','''    send.open(string(argv[1])+".arm",ios::binary);req(send.good(),"open fees");
    Tank u,v;src=&u;dst=&v;launch();'''),
        ('    cout<<"Cleared "', '''    send.close();req(send.good(),"fees");
    cout<<"Delivery "<<sold<<endl;
    cout<<"Cleared "''')])
    return raw
def shipperV(rule,n=123):
    need(n<=123,'validity')
    return shipV(pfm.lienP(pfm.stream(n,rule).source))
def shipTrialV(tag,kind,n=123,prev='b'):
    src=shipperV(kind,n)
    return trialsH(tag,n,64,src,arms=True,prior=pfm.green/(prev+'.bin'),folder=VP,
                   footprint=pfm.tu.across(),timeout=520)
def viewV(tag):
    p=VP/(tag+'.arm')
    data=p.read_bytes()
    import numpy as np
    dt=np.dtype([('t','i4'),('x','i4'),('g','i4'),('q','i4')]+[(t,'i2')for t in
        'r l u d ax bx ay by ra rb rc rd la lb lc ld'.split()]+[(t,'u1')for t in
        'clk grace mark attack jump half high refund hop ground charged leg kick extra i1 i2'.split()])
    a=np.frombuffer(data,dtype=dt)
    print(tag,len(a),p.stat().st_size//1024,'KiB')
    if len(a):
        print('day,labels,true upper,high135,modeB,upOld',flush=True)
        for t in range(102,124):
            w=a[a['t']==t]
            if len(w): print(t,len(w),max(w['r'])//6,max(w[w['g']>=1188]['r'],default=-6)//6,
                    max(w[w['q']==4]['r'],default=-6)//6,max(w[w['u']>=120*60]['r'],default=-6)//6)
    return a
if __name__=='__main__':
    for arg in sys.argv[1:]:
        tag,*x=arg.split(':')
        if x:shipTrialV(tag,x[0],int(x[1]),x[2])
        viewV(tag)
~~~~~~

<a id="src-vault-wake-py"></a>
## vault_wake.py

[回到本节](README.md)

~~~~~~python
"""Price H and V separately at the two deadlines."""
from vault_lower import *
from vault_jump import *
def billboardQ(s,a):
    if a==0:return s
    ty={1:'''if(x>=64){key|=K(a.d>=0)<<58;key|=K(min(31,max(0,int(a.r)+179)/180))<<48;}''',
        2:'''if(x>=57){
        key|=K(bool(a.i1))<<59;
        key|=K(a.d>=0)<<58;
        key|=K(min(12,int(a.clk)))<<38;
        key|=K(min(63,max(0,int(a.r)+99)/100))<<48;
        key|=K(min(7,(int(a.grace))))<<55;
    }''',3:'''if(x>=52){
        key|=K(bool(a.i1))<<59;key|=K(a.d>=0)<<58;
        key|=K(min(12,int(a.clk)))<<38;
        key|=K(min(127,max(0,int(a.r)+47)/48))<<48;
        key|=K(min(7,(int(a.grace))))<<55;
        key|=K(min(7,(max(0,int(a.d))+1799)/1800))<<34;
        key|=K(a.ax/900)<<43;
        key|=K(a.ay/900)<<60;
    }'''}[a]
    return chan.inject(s,'    if(day<=6)key|=', '    '+ty+'\n    if(day<=6)key|=')
def wakeQ(start,lim,n,m,sty,source=0,found='M'):
    # Pair asks H<lim or V<=n, plus the height emergency of the previous sweep.
    # Omit the west-tail risk only through 128.
    cards=tariffL()
    cards=[[max(d,start),l,h,x,p]for d,l,h,x,p in cards if d<n]
    need(102<=start<=112 and n<=128,'timing')
    s=pw.freeP(pw.pressZ(cards,'M',n,m,0).source)
    s=chan.inject(s,'    if(vx){',f'    if(vx||(hx&&day<{lim-start}))'+'{')
    s=chan.inject(s,'    if(g>=1324||x>=365)return;',f'''    if(g>=1324){{early(x,y,q,a);return;}}
    if(x>=365)return;
    auto reach=[&](int t,int cx){{
        if(t<1)return false;
        if(t>18)return true;
        int v=max({{325*XS,int(a.r),int(a.wr[0])}});
        int k=t<=12?148:179;
        return v>=HI||1LL*(cx-x-6*t)*72000<=1LL*k*t*(2*v+246*(t+1));
    }};
    if(!reach(stopAt-day,252)&&!reach({lim-start-1}-day,132))return;''')
    return billboardQ(bounceK(slopeV(s)),sty)
def wakeSet(code):
    d,h,t,m,l=map(int,code.split('.'))
    return t-d,m,compactY(wakeQ(d,h,t,m,l)),pw.corridorP()
if __name__=='__main__':
    for w in sys.argv[1:]:launchV(w,wakeSet)
~~~~~~

<a id="src-vc-high-py"></a>
## vc_high.py

[回到本节](README.md)

~~~~~~python
"""Price after last entry in the elevated chamber (Chicane `3)."""
from vault_origin import *
def highVc(key):
    phase,n,m,top,cap=map(int,key.split('.'))
    s=co.cove(n,m).source
    if phase:
        s=mx.overlay(s,[
          ('a.u=290*YS;a.d=240*YS;',f'a.u={top}*YS;a.d=240*YS;'),
          ('a.r=30000;a.l=30000;a.grace=5;',f'a.r={cap};a.l=30000;a.grace=5;'),
          ('a.wr[i]=30000,a.wl[i]=30000;',f'a.wr[i]={cap},a.wl[i]=30000;')])
    if phase>=2:
        s=mx.overlay(s,[
          ('a.u='+str(top)+'*YS;a.d=240*YS;',f'''a.u={top}*YS;a.d=240*YS;
        if(y==97){{a.r=min<int>(a.r,241*XS);for(auto &w:a.wr)w=min<int>(w,241*XS);}}'''),
          ('a.kick=11;\n        a.u=', 'a.kick=0;\n        a.u=')])
    if phase>=3:
        s=chan.inject(s,'for(int c:{0,1}){','for(int c:{0}){')
    s=compactY(s)
    return n,m,s,co.stamp6()
if __name__=='__main__':
    for k in sys.argv[1:]:launchV(k,highVc)
~~~~~~

<a id="src-vc-market-py"></a>
## vc_market.py

[回到本节](README.md)

~~~~~~python
"""Counterfactual: activation price unchanged, what if the last throat
requires contiguous credible rising motion? No credit for late suppliers yet."""
from vc_spine import *
from vault_slope import *
import unpack6 as u
def allHot(day=204):
    return u.pool6('M2m67-D6m67-D7m67-Y8800m67-Y9800m67-F10650m67-F11650m67-A780m67',day)
def fmV(name):
    kind,day,mode,bits=name.split('.')
    j,m,b=map(int,(day,mode,bits))
    if kind=='H':
        rows=allHot()
        z,gr=u.futureW(rows,j,m,2)
        need(rows[0][0]==153 and len(rows)==202078,'colours')
        s=z.source
        if b&8:
            s=chan.inject(s,'if(q==D||q==S)a.u=0;','if(q==D||q==S)a.u=q==D?0:-169*YS;')
        g=gr()
    else:
        r=cert('chicane6c')['offers']['slots'][kind]
        z=mar.issue6c(r,j,m,int(kind in ('paid','old')))
        s=z.source
        g=hb.harbor_grid()
        if b&8:s=chan.inject(s,'b.u=0;b.d=170*YS;b.mark=1;','b.u=-169*YS;b.d=170*YS;b.mark=1;').replace('b.d=240*YS;\n            bank(x,y,D,b);','b.u=0;b.d=240*YS;\n            bank(x,y,D,b);')
    if b&16:s=spikeVc(s,False)
    s=slopeV(s,b&7)
    if b&32:
        s=chan.inject(s,'    int flags=mode;', r'''    if(x>=72&&x<=178&&y<=135){
        key|=K(a.i1+2*a.leg)<<49;
        key|=K(a.u>0?1:a.d>0?2:0)<<52;
    }
    int flags=mode;''')
    return z.ticks,m,compactY(s),g
if __name__=='__main__':
    for k in sys.argv[1:]:launchV(k,fmV)
~~~~~~

<a id="src-vc-spine-py"></a>
## vc_spine.py

[回到本节](README.md)

~~~~~~python
"""6c. Price the compulsory low passage between faces using real hurt boxes.
The two ceiling spikes are down, the lower one on the first column is up."""
from vc_trial import *
def spikeVc(s,S=True,half=0):
    s=chan.inject(s,'    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}',r'''    if(m.poison||(x>=85&&x<=107&&y==104)){if(a.u<=0)return;a.d=cl(a.d,0);}
    auto down=[&](int y0){
        if(y<=y0+2||y>=y0+14)return;
        if(a.d<=0){
            a.leg=0;
            if(y<y0+9)a.i1=0;
        }else if(!a.i1||y<y0+9)a.u=cl(a.u,0);
    };
    if(x>=85&&x<=107)down(56);
    if(x>=157&&x<=171)down(96);
    if(!a.i1&&!a.leg)return;''')
    if S:s=mx.overlay(s,[('b.u=0;b.d=170*YS;b.mark=1;', 'b.u=-169*YS;b.d=170*YS;b.mark=1;'),
                         ('b.d=240*YS;\n            bank(x,y,D,b);','b.u=0;b.d=240*YS;\n            bank(x,y,D,b);')])
    return s
def spineVc(key):
    step,code=key.split(':')if ':'in key else key.split('/',1)
    n,m,s,g=groupV(code)
    if int(step):s=spikeVc(s,int(step)>1)
    return n,m,s,g
if __name__=='__main__':
    for k in sys.argv[1:]:launchV(k,spineVc)
~~~~~~

<a id="src-vc-trial-py"></a>
## vc_trial.py

[回到本节](README.md)

~~~~~~python
"""Calibrate the price of the ordinary eastwards trial over the low or high passage."""
from vault_origin import *
def groupV(code):
    heat,speed,x,lo,hi,n,mode=map(int,code.split('.'))
    z=mar.issue6c([(0,lo,hi,x,speed)],n+1,mode,heat)
    s=compactY(z.source)
    return n,mode,s,hb.harbor_grid()
if __name__=='__main__':
    for arg in sys.argv[1:]:launchV(arg,groupV)
~~~~~~

<a id="src-verify-vault-py"></a>
## verify_vault.py

[回到本节](README.md)

~~~~~~python
"""Offline Vault. Inputs are the unchanged game, closed proofs and
checked proposals, not a hand-entered room price or a known fastest input."""
from va_tests import *
import argparse
ZTEST=['floor','wrong','erase','tap']
ZSEEDS=dict(arcCA=5130,arcCB=9690,arcM=12750,arcVA=5760,arcA78=6750,
            arcD6=30600,arcD7=53550,arcY8=30600,arcY9=53550,
            arcF10=291150,arcF11=312450)
def scheduledZ():
    c={w:initialR for w in list(KCASE)+['choke0','choke1']}
    c.update({w:linesQ for w in SHOPS})
    c.update({labelZ(g0)+'flow'+str(stage):groupsR for g0,m in LAST.items()for stage in range(m+1)})
    c['restart']=bornR
    need(len(c)==31 and set(ZSEEDS)==set(SHOPS),'group coverage')
    return c
def tableZ(w,act='read'):
    return auditR(w,act,scheduledZ()[w])
def closuresZ():
    plan=scheduledZ()
    need({t.name.split('.')[0]for t in QA.glob('*.entry.json')}==set(plan),'job coverage')
    allx={};total=0;chains={};turn=0;reported=0;offers=0
    for w,job in plan.items():
        q=auditR(w,'read',job)
        a=stripH(w,(QA/(w+'.out')).read_text(encoding='ascii'))
        summary=q['summary']
        need(len(a)==q['n']and all(v[0]==i and len(v)==20 and min(v)>=0 for i,v in enumerate(a,1)),w+' shape')
        need(all(x[4]==y[1]for x,y in zip(a,a[1:])),'unbroken '+w)
        roots=a[0][1]
        need(roots==(18375 if w in KCASE else ZSEEDS.get(w,1)),w+' roots')
        need(q['peak']==max(max(r[1:5])for r in a) and summary['Cleared']>=roots,'peak '+w)
        if w.startswith('choke'):need(not max(v[14]for v in a),'slab')
        if w in SHOPS:
            need(not summary['terminal']and not summary['red']and not summary['tainted'],'transfer')
            reported+=q['extra']['issues'];offers+=q['extra']['N']
        if summary['terminal']:
            need(q['masks'][w][2]==summary['support']>0,'pressure set')
            chains[w]=False
        else:need(not summary['support']and not summary['red']and not summary['tainted'],'closed')
        p=q['prior']
        if p and p!='@g':
            need(p in chains and w!=p and allx[p]['n']==q['n']and
                  allx[p]['masks'][p]==q['masks'][p],'coverage chain')
            chains[p]=True
        total+=summary['Cleared']
        turn+=summary['support']
        allx[w]=dict(roots=roots,**q)
    need(len(chains)==12 and all(chains.values()),'last layer')
    receipt=0
    for name,level in LAST.items():
        sequence=[allx[labelZ(name)+'flow'+str(i)]['extra']for i in range(level+1)]
        need(sequence==[sequence[0]]*(level+1),'identical sources')
        receipt+=sequence[0]['aggregate'][0]
    need((total,reported,offers)==(14979967130,33070534,2622186)and 0<receipt<=offers,'ledger sums')
    return dict(items=allx,peak=max(x['peak']for x in allx.values()),pressure=turn,cleared=total,
         transfers=reported,packets=offers,consumed=receipt)

def lateZ():
    wide=read(P/'tunnel6a'/'wide.json');post=read(VLT/'late.json')
    need(len(post['rows'])==136 and post['rows']==wide['rows'][:136]and post['head']=='136 20090 20090','second domain')
    e=post['envelope']
    need([z[:2] for z in e]==[[t,j]for t in range(123,137)for j in range(1128,1211)],'late dates')
    cap=tariffL()
    need(cap[:36]==pricesV()[:36]and pricesV()[-1]==[119,1128,1210,2023,1124],'late exception')
    for t,h,x,v,s in e:
        need(2012<=x<=2023 and min(v,s)>=0 and max(v,s)<=1123 and
             any(d==119 and l<=h<=u and x<=X and max(v,s)+1<=M for d,l,u,X,M in cap),'height range')
    return dict(rate=cap,wide=sh(P/'tunnel6a'/'wide.json'),tall=sh(VLT/'late.json'))
def boardZ():
    cold=city['6c']
    traps=sorted([[p['type'],p['x']-2320,1472+p['y'],p['width']]for p in cold['entities']
       if p['type'].startswith('spikes')])
    need(traps==[['spikesDown',88,56,16],['spikesDown',160,96,8],['spikesUp',88,104,16]],'positions')
    checks=0
    for _,x0,y0,b in traps[:2]:
        for h in (6,11):
            for x in range(x0-7,x0+b+8):
                for y in range(y0-4,y0+20):
                    hit=x+4>x0 and x-4<x0+b and y-2>y0 and y-h<y0+3
                    need(hit==(x0-3<=x<=x0+b+3 and y0+3<=y<=y0+(8 if h==6 else 13)),'hurtbox')
                    checks+=1
    need(city['6c']['spawns']==[[2336,-1304]],'6c spawn')
    return dict(traps=traps,hurt=checks,maps={k:digestH(json.dumps(city[k],sort_keys=True).encode())
       for k in ('6a','6b','6c','7z','8z','8zb','8')})
def inputsZ():
    parentVault()
    refs={k:sh(P/k/'certificate.json')for k in ['ramp8','ridge6c','portico6','chicane6c',
         'wash6b','turn9','tunnel6a','flintlock','arcade6','flume','anchor8','wafer8',
         'iris1','capstan','isthmus','chute7','aqueduct','sluice6','tidelock','channel6']}
    need(refs['portico6']==cert('ramp8')['parents']['portico6']and
         cert('flintlock')['goal']==2886 and refs['ridge6c']=='7a3efbbc7c9220f2b20972f6ad576dde1c372d60c9f451934fe3e60c2d28d725','reference')
    return refs
def solutionsZ(write=False):
    f=VLT/'certificate.json'
    need(not write or not f.exists(),'already committed')
    parents=inputsZ()
    geometry=boardZ()
    late=lateZ()
    finance=totalZ()
    arms=outletsZ();alt=aroundZ()
    graph=proofZ()
    need(len(graph)==34,'conditional statements')
    negatives={k:checkZ(k)for k in ZTEST}
    audit=closuresZ()
    refs={p.name:sh(p) for p in sorted(VLT.iterdir()) if p.suffix in ('.json','.py','.lean','.log')and p!=f}
    pack=dict(parents=parents,board=geometry,rate=late,feeds=arms,loops=alt,logic=graph,controls=negatives,
              files=refs,ledger=audit,gameAdvanced=False,**finance)
    keep(f,pack,write)
    print(sh(f),len(graph),len(audit['items']),audit['pressure'],audit['consumed'],audit['cleared'])
    print(pack['bill'])
    return pack
if __name__=='__main__':
    p=argparse.ArgumentParser()
    q=p.add_mutually_exclusive_group()
    q.add_argument('--job',choices=list(scheduledZ()))
    q.add_argument('--probe',choices=ZTEST)
    q.add_argument('--write',action='store_true')
    a=p.parse_args()
    if a.job:tableZ(a.job,'check')
    elif a.probe:print(checkZ(a.probe,'check'))
    else:solutionsZ(a.write)
~~~~~~
